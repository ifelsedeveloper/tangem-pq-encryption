import PQ.Demand
import PQ.Witness

/-!
Authorization for the concrete Demand interface. A transcript records calls in
their actual order, including failures. The consumer may choose each next call
after observing all previous answers. No independence of calls is assumed.

The oracle comparison concerns API answers only. It does not expose a Gate,
the memory of a computation or its execution time to the caller.
-/
namespace TangemPQ.Authorization
open OneAccount Sphincs Demand

/-- The witness relation of the original masked FORS proposal. -/
def relation (w : Witness.Ideal) (s : Slot) (m : Message) (a : Reply) : Prop :=
  Card.approved w.account m a = true ∧
  ∃ p, select w.selector w.account.pqKey m = some p ∧ s = p.slot s.tree

/-- The ordinary witness-PRF guarantee for false statements cannot be
    invoked for a selected slot of a signable message. No log or knowledge
    of a reply is required for this existential statement. -/
theorem selected_has_witness (w : Witness.Ideal) (m : Message) (plan : Plan)
    (selected : select w.selector w.account.pqKey m = some plan)
    (signable : ∃ a, Card.approved w.account m a = true) (j : Tree) :
    ∃ msg a, relation w (plan.slot j) msg a := by
  obtain ⟨a, ok⟩ := signable
  exact ⟨m, a, ok, plan, selected, rfl⟩

structure Call where
  message : Message
  phone : Option PhoneShare
  reply : Option Reply

abbrev Answer := Option ByteArray
abbrev Signer := Message → Answer

def answers : Gate → List Call → List Answer
  | _, [] => []
  | g, q :: qs =>
    let result := request g q.message q.phone q.reply
    result.2 :: answers result.1 qs

-- A distinct phone value matching the enrolled tag is a separate event.
-- Nowhere do we assume KMAC is injective.
def TagCollision (g : Gate) (phone : PhoneShare) (qs : List Call) : Prop :=
  ∃ q ∈ qs, ∃ x, q.phone = some x ∧ phoneMatches g x = true ∧ x ≠ phone

def allowed (a : Account) (phone : PhoneShare) (used : Nat) (q : Call) : Bool :=
  decide (used < limit) && decide (q.phone = some phone) &&
    q.reply.any (Card.approved a q.message)

private theorem allowed_iff (a : Account) (phone : PhoneShare) (n : Nat) (q : Call) :
    allowed a phone n q = true ↔ n < limit ∧ q.phone = some phone ∧
      ∃ r, q.reply = some r ∧ Card.approved a q.message r = true := by
  rcases q with ⟨m, x, _ | r⟩ <;> simp [allowed, and_assoc]

structure Transcript where
  replies : List Answer
  signed : List Message

def respond (a : Account) (phone : PhoneShare) (oracle : Signer) (used : Nat)
    (q : Call) : Answer :=
  if allowed a phone used q then
    (oracle q.message).bind fun sig =>
      if verify (bytes a.pqKey) (bytes q.message) sig then some sig else none
  else none

-- Ideal comparison for a compromised app with a protected Gate. The simulator
-- needs only the public enrollment, the app share and a standard signing oracle.
-- Count a signing query even when the signer fails or its result is rejected.
def simulate (a : Account) (phone : PhoneShare) (oracle : Signer) :
    Nat → List Call → Transcript
  | _, [] => ⟨[], []⟩
  | used, q :: qs =>
    let rest := simulate a phone oracle (if used < limit then used + 1 else used) qs
    ⟨respond a phone oracle used q :: rest.replies,
      if allowed a phone used q then q.message :: rest.signed else rest.signed⟩

theorem fixed_account {initial g : Gate} (h : SameEnrollment initial g) :
    g.account = initial.account := by
  unfold SameEnrollment at h
  rw [h]

private theorem fixed_tag {initial g : Gate} (h : SameEnrollment initial g) (x : PhoneShare) :
    phoneMatches g x = phoneMatches initial x := by
  unfold SameEnrollment at h
  rw [h]
  rfl

theorem simulation (b : Binding) (seed : Seed) (phone : PhoneShare)
    (g : Gate) (qs : List Call) (reg : SameEnrollment (enroll b seed phone) g)
    (clean : ¬ TagCollision g phone qs) :
    answers g qs =
      (simulate g.account phone (sign (keygen (seedBytes seed))) g.used qs).replies := by
  induction qs generalizing g with
  | nil => rfl
  | cons q qs ih =>
    let next := (request g q.message q.phone q.reply).1
    have step : SameEnrollment g next := preserved _ _ _ _ _ (Demand.fresh g)
    have count : next.used = if g.used < limit then g.used + 1 else g.used := by
      unfold next request
      split <;> rfl
    have tail : ¬ TagCollision next phone qs := by
      rintro ⟨c, mem, x, hx, tag, ne⟩
      rw [fixed_tag step] at tag
      exact clean ⟨c, List.mem_cons_of_mem _ mem, x, hx, tag, ne⟩
    have eq := ih next (preserved _ _ _ _ _ reg) tail
    rw [fixed_account step, count] at eq
    rw [answers, simulate, respond]
    by_cases ok : allowed g.account phone g.used q = true
    · simp only [ite_eq_left ok, List.cons.injEq]
      obtain ⟨room, hx, r, hr, valid⟩ := (allowed_iff _ _ _ _).mp ok
      refine ⟨?_, eq⟩
      rw [hx, hr, same_bytes b seed phone g q.message r reg room valid, fixed_account reg]
      rfl
    · simp only [ite_eq_right ok, List.cons.injEq]
      refine ⟨?_, eq⟩
      cases h : (request g q.message q.phone q.reply).2 with
      | none => rfl
      | some sig =>
        obtain ⟨room, ⟨x, r, hx, hr, tag, good⟩, _⟩ := accepted _ _ _ _ _ h
        have same : x = phone := Classical.byContradiction fun ne =>
          clean ⟨q, List.mem_cons_self, x, hx, tag, ne⟩
        subst x
        exact False.elim (ok ((allowed_iff _ _ _ _).mpr ⟨room, hx, r, hr, good⟩))

theorem oracle_budget (a : Account) (phone : PhoneShare) (oracle : Signer)
    (used : Nat) (qs : List Call) :
    (simulate a phone oracle used qs).signed.length ≤ limit - used := by
  induction qs generalizing used with
  | nil => simp [simulate]
  | cons q qs ih =>
    rw [simulate]
    by_cases h : allowed a phone used q = true
    · have room := ((allowed_iff _ _ _ _).mp h).1
      simp only [ite_eq_left h, ite_eq_left room, List.length_cons]
      have := ih (used+1)
      omega
    · simp only [ite_eq_right h]
      apply Nat.le_trans (ih _)
      split <;> omega

def ValidReply (a : Account) (qs : List Call) (m : Message) : Prop :=
  ∃ q ∈ qs, q.message = m ∧ ∃ r, q.reply = some r ∧ Card.approved a m r = true

theorem queried (a : Account) (phone : PhoneShare) (oracle : Signer)
    (used : Nat) (qs : List Call) (m : Message)
    (mem : m ∈ (simulate a phone oracle used qs).signed) :
    ValidReply a qs m := by
  induction qs generalizing used with
  | nil => simp [simulate] at mem
  | cons q qs ih =>
    have tail (n : Nat) (h : m ∈ (simulate a phone oracle n qs).signed) :
        ValidReply a (q :: qs) m := by
      obtain ⟨c, hc, eq, r⟩ := ih n h
      exact ⟨c, List.mem_cons_of_mem _ hc, eq, r⟩
    rw [simulate] at mem
    by_cases h : allowed a phone used q = true
    · simp only [ite_eq_left h, List.mem_cons] at mem
      rcases mem with eq | later
      · subst m
        exact ⟨q, List.mem_cons_self, rfl, ((allowed_iff _ _ _ _).mp h).2.2⟩
      · exact tail _ later
    · simp only [ite_eq_right h] at mem
      exact tail _ mem

-- The card log is complete for the registered key and this account domain.
-- A message and its 32-byte card digest have distinct freshness conditions.
structure Trial where
  cardLog : List Message
  calls : List Call
  target : Message
  signature : ByteArray

def Valid (g : Gate) (t : Trial) : Prop :=
  verify (bytes g.account.pqKey) (bytes t.target) t.signature = true

def FreshCardReply (a : Account) (t : Trial) : Prop :=
  ValidReply a t.calls t.target ∧
  Card.digest a.toPublicAccount t.target ∉ t.cardLog.map (Card.digest a.toPublicAccount)

def ReusedDigest (a : Account) (t : Trial) : Prop :=
  ∃ old ∈ t.cardLog, old ≠ t.target ∧
    Card.digest a.toPublicAccount old = Card.digest a.toPublicAccount t.target

private theorem digest_cases (a : Account) (t : Trial)
    (ok : ValidReply a t.calls t.target) (missing : t.target ∉ t.cardLog) :
    FreshCardReply a t ∨ ReusedDigest a t := by
  by_cases old : Card.digest a.toPublicAccount t.target ∈
      t.cardLog.map (Card.digest a.toPublicAccount)
  · obtain ⟨previous, mem, same⟩ := List.mem_map.mp old
    exact .inr ⟨previous, mem, fun eq => missing (eq ▸ mem), same⟩
  · exact .inl ⟨ok, old⟩

/-- For an actual successful request only the card and digest premises are
    required. No hypothesis about the phone tag or PQ security is used. -/
theorem api_card_required (g : Gate) (t : Trial) (q : Call)
    (mem : q ∈ t.calls) (target : q.message = t.target)
    (issued : (request g q.message q.phone q.reply).2 = some t.signature)
    (card : ¬ FreshCardReply g.account t) (binding : ¬ ReusedDigest g.account t) :
    t.target ∈ t.cardLog := by
  obtain ⟨_, ⟨_, r, _, hr, _, ok⟩, _⟩ := accepted _ _ _ _ _ issued
  rw [target] at ok
  apply Classical.byContradiction
  intro absent
  exact (digest_cases g.account t ⟨q, mem, target, r, hr, ok⟩ absent).elim card binding

def comparison (g : Gate) (seed : Seed) (phone : PhoneShare) (t : Trial) :=
  simulate g.account phone (sign (keygen (seedBytes seed))) g.used t.calls

/-- An arbitrary accepted signature is allowed as the final result. No premise
    says it came from request. This is a union of events, not an estimate of
    their probabilities. The simulation only covers observations of the API. -/
theorem security_cases (b : Binding) (seed : Seed) (phone : PhoneShare) (g : Gate)
    (reg : SameEnrollment (enroll b seed phone) g) (t : Trial)
    (ok : Valid g t) (unapproved : t.target ∉ t.cardLog) :
    TagCollision g phone t.calls ∨
    (answers g t.calls = (comparison g seed phone t).replies ∧
      ((Valid g t ∧ t.target ∉ (comparison g seed phone t).signed) ∨
       FreshCardReply g.account t ∨ ReusedDigest g.account t)) := by
  by_cases bad : TagCollision g phone t.calls
  · exact .inl bad
  refine .inr ⟨simulation b seed phone g t.calls reg bad, ?_⟩
  by_cases asked : t.target ∈ (comparison g seed phone t).signed
  · exact .inr (digest_cases g.account t (queried _ _ _ _ _ _ asked) unapproved)
  · exact .inl ⟨ok, asked⟩

/-- Per-execution implication for a protected API, with every exceptional
    event made explicit. Its premises are not enforced by the verifier. -/
theorem card_required (b : Binding) (seed : Seed) (phone : PhoneShare) (g : Gate)
    (reg : SameEnrollment (enroll b seed phone) g) (t : Trial) (ok : Valid g t)
    (tag : ¬ TagCollision g phone t.calls)
    (pq : ¬ (Valid g t ∧ t.target ∉ (comparison g seed phone t).signed))
    (card : ¬ FreshCardReply g.account t) (binding : ¬ ReusedDigest g.account t) :
    t.target ∈ t.cardLog := by
  apply Classical.byContradiction
  intro absent
  rcases security_cases b seed phone g reg t ok absent with h | ⟨_, h | h | h⟩
  · exact tag h
  · exact pq h
  · exact card h
  · exact binding h

/-- Verification alone cannot authenticate a history. This logical result
    changes no signature and says nothing about computing one on a fresh input. -/
theorem verifier_cannot_attest_log (g : Gate) (t : Trial) (ok : Valid g t) :
    ¬ ∀ u : Trial, Valid g u → u.target ∈ u.cardLog := by
  intro all
  have empty := all { t with cardLog := [] } ok
  exact List.not_mem_nil empty

end TangemPQ.Authorization
