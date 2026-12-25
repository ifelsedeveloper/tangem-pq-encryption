import PQ.Authorization

/-!
One honest enrollment, an isolated Demand gate and a completely untrusted app.
The app has the whole phone share and can interleave arbitrary raw card requests
with gate calls. Only the two interfaces are observable. The final bytes need
not have been returned by the gate. Fix the coins of each party for one run.
-/
namespace TangemPQ.Isolated
open OneAccount Sphincs Demand Authorization

abbrev Digest := Bytes 32
abbrev CardAPI (S : Type) := S → Digest → S × Option Reply

inductive Program where
  | finish (target : Message) (signature : ByteArray)
  | card (input : Digest) (next : Option Reply → Program)
  | gate (call : Call) (next : Answer → Program)

-- Every finite strategy, including ones that ignore the mobile SDK completely.
abbrev App := Account → PhoneShare → Program

structure View where
  target : Message
  signature : ByteArray
  issued : List (Digest × Reply) := []
  calls : List Call := []
  replies : List Answer := []

-- The log belongs to the experiment. No field in a gate call can write it.
def View.withCard (v : View) (d : Digest) (r : Option Reply) : View :=
  {v with issued := match r with
    | some sig => (d, sig) :: v.issued
    | none => v.issued}

def View.withGate (v : View) (q : Call) (r : Answer) : View :=
  {v with calls := q :: v.calls, replies := r :: v.replies}

variable {S G : Type}

def play (serve : G → Call → G × Answer) (card : CardAPI S) (g : G) (s : S) :
    Program → View
  | .finish m sig => ⟨m, sig, [], [], []⟩
  | .card d k =>
    let step := card s d
    (play serve card g step.1 (k step.2)).withCard d step.2
  | .gate q k =>
    let step := serve g q
    (play serve card step.1 s (k step.2)).withGate q step.2

def realStep (g : Gate) (q : Call) := request g q.message q.phone q.reply

/-- Unconditional API invariant for every successful call in the interaction.
    The key and domain are those pinned before the first instruction. -/
theorem gate_requires_approval (card : CardAPI S) (s : S) (g : Gate) (p : Program)
    (q : Call) (sig : ByteArray)
    (seen : (q, some sig) ∈ (play realStep card g s p).calls.zip
      (play realStep card g s p).replies) :
    (∃ r, q.reply = some r ∧ Card.approved g.account q.message r = true) ∧
      verify (bytes g.account.pqKey) (bytes q.message) sig = true := by
  induction p generalizing g s with
  | finish => exact False.elim (List.not_mem_nil seen)
  | card d k ih => exact ih (card s d).2 (card s d).1 g seen
  | gate c k ih =>
    rcases List.mem_cons.mp seen with h | later
    · obtain ⟨rfl, hsig⟩ := Prod.mk.inj h
      obtain ⟨_, ⟨_, r, _, hr, _, valid⟩, ok⟩ := accepted _ _ _ _ _ hsig.symm
      exact ⟨⟨r, hr, valid⟩, ok⟩
    · have keep : SameEnrollment g (realStep g c).1 :=
        preserved _ _ _ _ _ (Demand.fresh g)
      rw [← fixed_account keep]
      exact ih (realStep g c).2 s (realStep g c).1 later

-- The only private interface needed by this service is an ordinary signer.
-- Its entire mutable state is the public count of calls, including failures.
def modelStep (a : Account) (phone : PhoneShare) (oracle : Signer)
    (used : Nat) (q : Call) : Nat × Answer :=
  (if used < limit then used + 1 else used, respond a phone oracle used q)

def TagClash (a : Account) (phone : PhoneShare) (calls : List Call) : Prop :=
  ∃ q ∈ calls, ∃ x, q.phone = some x ∧ sameTag a phone x = true ∧ x ≠ phone

abbrev standard (seed : Seed) : Signer := sign (keygen (seedBytes seed))

/-- The exception is measured on the public simulation's branch. No assumption
    about matching choices by the app in the two executions is needed. -/
theorem adaptive_simulation (b : Binding) (seed : Seed) (phone : PhoneShare)
    (card : CardAPI S) (s : S) (g : Gate) (p : Program)
    (reg : SameEnrollment (enroll b seed phone) g)
    (clean : ¬ TagClash (enroll b seed phone).account phone
      (play (modelStep (enroll b seed phone).account phone (standard seed)) card g.used s p).calls) :
    play realStep card g s p =
      play (modelStep (enroll b seed phone).account phone (standard seed)) card g.used s p := by
  induction p generalizing g s with
  | finish => rfl
  | card d k ih =>
    rw [play, play]
    exact congrArg (fun v : View => v.withCard d (card s d).2)
      (ih (card s d).2 (card s d).1 g reg clean)
  | gate q k ih =>
    let a := (enroll b seed phone).account
    let serve := modelStep a phone (standard seed)
    let rest := play serve card (serve g.used q).1 s (k (serve g.used q).2)
    change ¬ TagClash a phone (q :: rest.calls) at clean
    have head : ¬ TagCollision g phone [q] := by
      rintro ⟨c, hc, x, hx, tag, ne⟩
      rw [registered_tag b seed phone reg, fixed_account reg] at tag
      exact clean ⟨c, List.mem_cons.mpr (.inl (List.mem_singleton.mp hc)), x, hx, tag, ne⟩
    have answer : (realStep g q).2 = (serve g.used q).2 := by
      have eq := simulation b seed phone g [q] reg head
      rw [fixed_account reg] at eq
      exact (List.cons.inj eq).1
    have count : (realStep g q).1.used = (serve g.used q).1 := by
      unfold realStep request serve modelStep
      split <;> rfl
    have tail : ¬ TagClash a phone rest.calls := by
      rintro ⟨c, hc, h⟩
      exact clean ⟨c, List.mem_cons_of_mem _ hc, h⟩
    have eq := ih (serve g.used q).2 s (realStep g q).1 (preserved _ _ _ _ _ reg)
    rw [count] at eq
    simp only [play, answer, eq tail]
    <;> rfl

def Accepted (a : Account) (v : View) : Prop :=
  verify (bytes a.pqKey) (bytes v.target) v.signature = true

-- A public experiment with no card, no signing oracle and no gate secrets.
def offline (p : Program) : View :=
  play (fun (_ : Unit) _ => ((), none)) (fun (_ : Unit) _ => ((), none)) () () p

def AnyApproval (a : Account) (v : View) : Prop :=
  ∃ m, ValidReply a v.calls m

/-- Until a valid ECDSA response is supplied, all gate outputs are forced
    to be refusals when the card never answers. No phone tag premise. -/
theorem offline_simulation (card : CardAPI S) (s : S) (g : Gate) (p : Program)
    (empty : (play realStep card g s p).issued = [])
    (clean : ¬ AnyApproval g.account (offline p)) :
    play realStep card g s p = offline p := by
  induction p generalizing g s with
  | finish => rfl
  | card d k ih =>
    cases h : (card s d).2 with
    | some r => simp [play, View.withCard, h] at empty
    | none =>
      simp only [play, h, View.withCard] at empty
      have eq := ih none (card s d).1 g empty clean
      simp only [play, h, eq]
      rfl
  | gate q k ih =>
    have deny : (realStep g q).2 = none := by
      cases h : (realStep g q).2 with
      | none => rfl
      | some sig =>
        obtain ⟨_, ⟨_, r, _, hr, _, ok⟩, _⟩ := accepted _ _ _ _ _ h
        exact False.elim (clean ⟨q.message, q, List.mem_cons_self, rfl, r, hr, ok⟩)
    have keep : SameEnrollment g (realStep g q).1 :=
      preserved _ _ _ _ _ (Demand.fresh g)
    have tail : ¬ AnyApproval (realStep g q).1.account (offline (k none)) := by
      rw [fixed_account keep]
      rintro ⟨m, c, hc, valid⟩
      exact clean ⟨m, c, List.mem_cons_of_mem _ hc, valid⟩
    simp only [play, deny, View.withGate] at empty
    have eq := ih none s (realStep g q).1 empty tail
    simp only [play, deny, eq]
    rfl

/-- The two events on the right involve only public data and the compromised
    phone share. Neither is evaluated on the execution with the real gate. -/
theorem no_card_cases (card : CardAPI S) (s : S) (g : Gate) (p : Program)
    (empty : (play realStep card g s p).issued = [])
    (ok : Accepted g.account (play realStep card g s p)) :
    AnyApproval g.account (offline p) ∨ Accepted g.account (offline p) := by
  by_cases hit : AnyApproval g.account (offline p)
  · exact .inl hit
  · rw [offline_simulation card s g p empty hit] at ok
    exact .inr ok

-- Read off the exact calls to the standard signer from the public transcript.
-- Do not run that signer a second time to compute the log.
def schedule (a : Account) (phone : PhoneShare) : Nat → List Call → List Message
  | _, [] => []
  | used, q :: qs =>
    let tail := schedule a phone (if used < limit then used + 1 else used) qs
    if allowed a phone used q then q.message :: tail else tail

theorem schedule_eq (a : Account) (phone : PhoneShare) (oracle : Signer)
    (used : Nat) (qs : List Call) :
    schedule a phone used qs = (simulate a phone oracle used qs).signed := by
  induction qs generalizing used with
  | nil => rfl
  | cons q qs ih => simp only [schedule, TangemPQ.Authorization.simulate, ih]

theorem schedule_budget (a : Account) (phone : PhoneShare) (v : View) :
    (schedule a phone 0 v.calls).length ≤ limit := by
  rw [schedule_eq a phone (fun _ => none)]
  exact oracle_budget a phone _ 0 v.calls

-- The two experiments share the enrollment and the initial card state.
-- The app's coins can be fixed in the app argument.
structure Setup (S : Type) where
  binding : Binding
  seed : Seed
  phone : PhoneShare
  initial : S

def Setup.gate (e : Setup S) := enroll e.binding e.seed e.phone
def Setup.account (e : Setup S) := e.gate.account

def actual (card : CardAPI S) (app : App) (e : Setup S) : View :=
  play realStep card e.gate e.initial (app e.account e.phone)

-- The simulator itself has no access to the PQ seed, secret cache or gate.
def simulateApp (a : Account) (phone : PhoneShare) (oracle : Signer)
    (card : CardAPI S) (s : S) (app : App) : View :=
  play (modelStep a phone oracle) card 0 s (app a phone)

def comparisonRun (card : CardAPI S) (app : App) (e : Setup S) : View :=
  simulateApp e.account e.phone (standard e.seed) card e.initial app

-- A raw call alone does not count. The card interface must have returned a
-- valid signature for this exact digest under the original pinned public key.
def CardIssued (a : Account) (v : View) : Prop :=
  ∃ r, (Card.digest a.toPublicAccount v.target, r) ∈ v.issued ∧
    Card.approved a v.target r = true

-- Freshness is by message for leanSPHINCS and by exact input for signHash.
-- This latter event is specific to the pinned card and the domain digest.
def FreshPQ (a : Account) (phone : PhoneShare) (v : View) : Prop :=
  Accepted a v ∧ v.target ∉ schedule a phone 0 v.calls

def FreshApproval (a : Account) (v : View) : Prop :=
  ValidReply a v.calls v.target ∧ ¬ CardIssued a v

/-- All three exceptional events are on the simulated run. The card log is
    generated by the experiment, including successful off-chain requests. -/
theorem security_cases (card : CardAPI S) (app : App) (e : Setup S)
    (ok : Accepted e.account (actual card app e))
    (absent : ¬ CardIssued e.account (actual card app e)) :
    TagClash e.account e.phone (comparisonRun card app e).calls ∨
    FreshPQ e.account e.phone (comparisonRun card app e) ∨
    FreshApproval e.account (comparisonRun card app e) := by
  by_cases bad : TagClash e.account e.phone (comparisonRun card app e).calls
  · exact .inl bad
  have eq : actual card app e = comparisonRun card app e :=
    adaptive_simulation e.binding e.seed e.phone card e.initial e.gate
      (app e.account e.phone) (Demand.fresh _) bad
  rw [eq] at ok absent
  let v := comparisonRun card app e
  by_cases asked : v.target ∈ schedule e.account e.phone 0 v.calls
  · rw [schedule_eq e.account e.phone (standard e.seed)] at asked
    exact .inr (.inr ⟨queried _ _ _ _ _ _ asked, absent⟩)
  · exact .inr (.inl ⟨ok, asked⟩)

/-- The app can return any bytes. None of the premises asserts that it used
    the gate to obtain them, or supplies a log from outside the experiment. -/
theorem card_required (card : CardAPI S) (app : App) (e : Setup S)
    (ok : Accepted e.account (actual card app e))
    (tag : ¬ TagClash e.account e.phone (comparisonRun card app e).calls)
    (pq : ¬ FreshPQ e.account e.phone (comparisonRun card app e))
    (auth : ¬ FreshApproval e.account (comparisonRun card app e)) :
    CardIssued e.account (actual card app e) := by
  apply Classical.byContradiction
  intro absent
  rcases security_cases card app e ok absent with h | h | h
  · exact tag h
  · exact pq h
  · exact auth h

-- Finite experiments. Repeating samples allows integer weights. No presumed
-- independence or numerical hardness estimate enters the inequalities.
variable {C : Type}

open Classical in
noncomputable def hits {α : Type} (samples : List α) (event : α → Prop) : Nat :=
  samples.countP fun x => decide (event x)

private theorem split_hits {α : Type} (samples : List α) (event left right : α → Prop)
    (cover : ∀ x, event x → left x ∨ right x) :
    hits samples event ≤ hits samples left + hits samples right := by
  classical
  unfold hits
  induction samples with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases h : event x
    · rcases cover x h with l | r
      · rw [ite_eq_left h, ite_eq_left l]
        omega
      · rw [ite_eq_left h, ite_eq_left r]
        omega
    · rw [ite_eq_right h]
      omega

/-- No card response since enrollment. Both right-hand experiments use
    only the compromised phone, public enrollment and application coins. -/
theorem offline_bound (card : CardAPI S) (app : C → App) (samples : List (Setup S × C)) :
    let real := fun (x : Setup S × C) => actual card (app x.2) x.1
    let pub := fun (x : Setup S × C) => offline (app x.2 x.1.account x.1.phone)
    hits samples (fun x => (real x).issued = [] ∧ Accepted x.1.account (real x)) ≤
      hits samples (fun x => AnyApproval x.1.account (pub x)) +
      hits samples (fun x => Accepted x.1.account (pub x)) := by
  apply split_hits
  rintro ⟨e, coins⟩ ⟨empty, ok⟩
  exact no_card_cases card e.initial e.gate (app coins e.account e.phone) empty ok

/-- Even after adaptive calls to both interfaces, only ordinary signing
    queries in the model are needed for the right-hand side. -/
theorem fresh_bound (card : CardAPI S) (app : C → App) (samples : List (Setup S × C)) :
    let real := fun (x : Setup S × C) => actual card (app x.2) x.1
    let model := fun (x : Setup S × C) => comparisonRun card (app x.2) x.1
    hits samples (fun x => Accepted x.1.account (real x) ∧ ¬ CardIssued x.1.account (real x)) ≤
      hits samples (fun x => TagClash x.1.account x.1.phone (model x).calls) +
      hits samples (fun x => FreshPQ x.1.account x.1.phone (model x)) +
      hits samples (fun x => FreshApproval x.1.account (model x)) := by
  dsimp only
  rw [Nat.add_assoc]
  refine Nat.le_trans (split_hits _ _ _ (fun x =>
    FreshPQ x.1.account x.1.phone (comparisonRun card (app x.2) x.1) ∨
    FreshApproval x.1.account (comparisonRun card (app x.2) x.1)) ?_) (Nat.add_le_add_left ?_ _)
  · rintro ⟨e, coins⟩ ⟨ok, absent⟩
    exact security_cases card (app coins) e ok absent
  · exact split_hits _ _ _ _ (fun _ h => h)

end TangemPQ.Isolated
