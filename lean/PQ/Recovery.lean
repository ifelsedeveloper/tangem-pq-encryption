import PQ.Demand

/-!
Optional recovery profile for NEW accounts. This is a specification of a
protected card-to-Gate operation, not a feature claim about retail firmware.
The app sees neither the private derivation input nor the resulting seed.
Each physical card has its own persistent, non-rollback allowance. Issuing
a Gate consumes the allowance before releasing the new state exactly once.
-/
namespace TangemPQ.Recovery
open OneAccount Sphincs Demand

structure Profile where
  binding : Binding
  keyIndex : Fin (2^31)

-- A dedicated reproducible secret shared by the backup set. It is not the
-- card's signing private key or an ECDSA reply visible to the application.
abbrev Material := BitVec 256

def derive (p : Profile) (material : Material) : Seed :=
  let b := p.binding
  let context := be 32 b.chainId.toNat ++ be 20 b.sender.toNat ++
    bytes b.cardKey ++ be 4 p.keyIndex.val
  let out := Sponge.kmac256 (be 32 material.toNat) context
    "Tangem/leanSPHINCS:160-v1/Standard/recovery/v1".toUTF8 32
  BitVec.ofNat 256 (integer out)

inductive Kit where
  | two
  | three

-- The profile and pinned PK are authenticated metadata on the cards.
-- Material models an internal derivation capability, not a readable file.
structure Reserve where
  private mk ::
  profile : Profile
  pk : PublicKey
  private material : Material
  left : Nat

def Reserve.account (c : Reserve) : Account :=
  let b := c.profile.binding
  ⟨⟨b.chainId, b.sender, c.pk⟩, b.cardKey⟩

/-- One-time personalization of all cards, before issuing even the first
    phone. The original Demand enrollment with a random seed is unchanged. -/
def provision (p : Profile) (material : Material) (kit : Kit) : List Reserve :=
  let pk := (keygen (seedBytes (derive p material))).pk
  let card := fun n => Reserve.mk p pk material n
  match kit with
  | .two => [card (limit - limit/2), card (limit/2)]
  | .three => [card (limit - 2*(limit/3)), card (limit/3), card (limit/3)]

def matchesKey (expected actual : PublicKey) : Bool :=
  (List.finRange 40).all fun i => actual i == expected i

theorem matchesKey_iff (expected actual : PublicKey) :
    matchesKey expected actual = true ↔ actual = expected := by
  simp [matchesKey, List.all_eq_true, funext_iff]

private def candidate (c : Reserve) (phone : PhoneShare) (quota : Nat) : Gate :=
  enrollReserved c.profile.binding (derive c.profile c.material) phone quota

/-- Inside the protected boundary. First installation and recovery are the
    same operation. The new phone share is fresh and independent each time.
    No old phone, old share, counter snapshot or caller-supplied PK is used. -/
def activate (c : Reserve) (phone : PhoneShare) (quota : Nat) : Option (Reserve × Gate) :=
  if 0 < quota ∧ quota ≤ c.left ∧ quota ≤ limit then
    let g := candidate c phone quota
    if matchesKey c.pk g.account.pqKey then some ({c with left := c.left - quota}, g)
    else none
  else none

private theorem issued {c c' : Reserve} {phone : PhoneShare} {quota : Nat} {g : Gate}
    (ok : activate c phone quota = some (c', g)) :
    0 < quota ∧ quota ≤ c.left ∧ quota ≤ limit ∧
    g.account.pqKey = c.pk ∧ c' = {c with left := c.left - quota} ∧
    g = candidate c phone quota := by
  simp only [activate] at ok
  split at ok
  · rename_i room
    split at ok
    · rename_i check
      cases ok
      exact ⟨room.1, room.2.1, room.2.2, (matchesKey_iff _ _).mp check, rfl, rfl⟩
    · cases ok
  · cases ok

theorem same_account {c c' : Reserve} {phone : PhoneShare} {quota : Nat} {g : Gate}
    (ok : activate c phone quota = some (c', g)) :
    g.account = c.account ∧ c'.account = c.account := by
  obtain ⟨_, _, _, pk, rfl, rfl⟩ := issued ok
  refine ⟨?_, rfl⟩
  unfold Reserve.account
  rw [← pk]
  rfl

theorem reserved {c c' : Reserve} {phone : PhoneShare} {quota : Nat} {g : Gate}
    (ok : activate c phone quota = some (c', g)) :
    0 < quota ∧ c'.left + quota = c.left ∧ limit - g.used = quota := by
  obtain ⟨pos, enough, bounded, _, rfl, rfl⟩ := issued ok
  change 0 < quota ∧ c.left - quota + quota = c.left ∧ limit - (limit - quota) = quota
  omega

def Provisioned (p : Profile) (material : Material) (c : Reserve) : Prop :=
  c.profile = p ∧ c.material = material ∧ c.pk = (keygen (seedBytes (derive p material))).pk

theorem kit_member (p : Profile) (material : Material) (kit : Kit) (c : Reserve)
    (mem : c ∈ provision p material kit) : Provisioned p material c := by
  cases kit <;> simp only [provision, List.mem_cons, List.not_mem_nil, or_false] at mem
  · rcases mem with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · rcases mem with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem available {p : Profile} {material : Material} {c : Reserve}
    (ready : Provisioned p material c) (phone : PhoneShare) (quota : Nat)
    (room : 0 < quota ∧ quota ≤ c.left ∧ quota ≤ limit) :
    (activate c phone quota).isSome = true := by
  have pk : (candidate c phone quota).account.pqKey = c.pk := by
    change (keygen (seedBytes (derive c.profile c.material))).pk = c.pk
    rw [ready.1, ready.2.1, ready.2.2]
  simp only [activate, ite_eq_left room, (matchesKey_iff _ _).mpr pk, ↓reduceIte]
  rfl

theorem restored {p : Profile} {material : Material} {c c' : Reserve}
    {phone : PhoneShare} {quota : Nat} {g : Gate}
    (ready : Provisioned p material c) (ok : activate c phone quota = some (c', g)) :
    Provisioned p material c' ∧ SameEnrollment (enroll p.binding (derive p material) phone) g := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := issued ok
  refine ⟨ready, ?_⟩
  unfold candidate
  rw [ready.1, ready.2.1]
  rfl

/-- Two installations with independent phone shares, including after any
    prior calls that preserved their enrollments, agree on the exact bytes. -/
theorem same_signature (p : Profile) (material : Material) (x y : PhoneShare)
    (old new : Gate) (m : Message) (r : Reply)
    (first : SameEnrollment (enroll p.binding (derive p material) x) old)
    (second : SameEnrollment (enroll p.binding (derive p material) y) new)
    (room : old.used < limit) (room' : new.used < limit)
    (valid : Card.approved old.account m r = true) :
    (request old m (some x) (some r)).2 = (request new m (some y) (some r)).2 := by
  have eq : old.account = new.account := by
    unfold SameEnrollment at first second
    rw [first, second]
    rfl
  have valid' := valid
  rw [eq] at valid'
  rw [same_bytes _ _ _ _ _ _ first room valid, same_bytes _ _ _ _ _ _ second room' valid']

-- Ghost accounting for *all* copies of one key. No global service is used.
-- A phone that is lost remains in the list with its entire unused allowance.
structure World where
  cards : List Reserve
  phones : List Gate
  charged : Nat

def total (w : World) : Nat :=
  (w.cards.map Reserve.left).sum + (w.phones.map fun g => limit - g.used).sum + w.charged

inductive Step : World → World → Prop where
  | issue {c c' : Reserve} {phone : PhoneShare} {n : Nat} {g : Gate}
      (before after : List Reserve) (gs : List Gate) (paid : Nat)
      (ok : activate c phone n = some (c', g)) :
      Step ⟨before ++ c :: after, gs, paid⟩ ⟨before ++ c' :: after, g :: gs, paid⟩
  | call (cs : List Reserve) (before after : List Gate) (paid : Nat)
      (g : Gate) (m : Message) (x : Option PhoneShare) (a : Option Reply) :
      Step ⟨cs, before ++ g :: after, paid⟩
        ⟨cs, before ++ (request g m x a).1 :: after, if g.used < limit then paid + 1 else paid⟩

theorem conserved {w w' : World} (h : Step w w') : total w' = total w := by
  cases h with
  | issue _ _ _ _ ok =>
    obtain ⟨_, card, gate⟩ := reserved ok
    simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  | call cs before after paid g m x a =>
    simp only [total, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    by_cases room : g.used < limit
    · rw [spent _ _ _ _ room, ite_eq_left room]
      omega
    · rw [exhausted _ _ _ _ (Nat.le_of_not_lt room), ite_eq_right room]

inductive Reachable (p : Profile) (material : Material) : World → Prop where
  | start (kit : Kit) : Reachable p material ⟨provision p material kit, [], 0⟩
  | next {w w' : World} :
      Reachable p material w → Step w w' → Reachable p material w'

variable {p : Profile} {material : Material} {w : World}

theorem global_budget (run : Reachable p material w) :
    total w = limit ∧ w.charged ≤ limit := by
  have exactTotal : total w = limit := by
    induction run with
    | start kit =>
      cases kit <;> simp only [total, provision, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] <;> omega
    | next _ step ih => exact (conserved step).trans ih
  refine ⟨exactTotal, ?_⟩
  unfold total at exactTotal
  omega

def account (profile : Profile) (secret : Material) : Account :=
  let b := profile.binding
  ⟨⟨b.chainId, b.sender, (keygen (seedBytes (derive profile secret))).pk⟩, b.cardKey⟩

theorem pinned (run : Reachable p material w) :
    (∀ c ∈ w.cards, Provisioned p material c) ∧
    (∀ g ∈ w.phones, g.account = account p material) := by
  induction run with
  | start kit => exact ⟨kit_member _ _ kit, fun _ mem => False.elim (List.not_mem_nil mem)⟩
  | next _ step ih =>
    obtain ⟨cards, phones⟩ := ih
    cases step with
    | @issue c c' x n g before after gs paid ok =>
      simp only [List.mem_append, List.mem_cons] at cards ⊢
      have ready := cards c (.inr (.inl rfl))
      constructor
      · rintro d (l | rfl | r)
        · exact cards d (.inl l)
        · exact (restored ready ok).1
        · exact cards d (.inr (.inr r))
      · rintro h (rfl | mem)
        · rw [(same_account ok).1]
          unfold Reserve.account
          rw [ready.1, ready.2.2]
          rfl
        · exact phones h mem
    | call cs before after paid g m x a =>
      refine ⟨cards, ?_⟩
      simp only [List.mem_append, List.mem_cons] at phones ⊢
      rintro h (l | rfl | r)
      · exact phones h (.inl l)
      · have kept := preserved _ _ m x a (fresh g)
        unfold SameEnrollment at kept
        rw [kept]
        exact phones g (.inr (.inl rfl))
      · exact phones h (.inr (.inr r))

/-- Every active installation, even an old phone that returns, still needs a
    valid response to the message under the original account's card key. -/
theorem approval_required (run : Reachable p material w) {g : Gate} (mem : g ∈ w.phones)
    {m : Message} {x : Option PhoneShare} {a : Option Reply} {sig : ByteArray}
    (ok : (request g m x a).2 = some sig) :
    (∃ r, a = some r ∧ Card.approved (account p material) m r = true) ∧
    verify (bytes (account p material).pqKey) (bytes m) sig = true := by
  rw [← (pinned run).2 g mem]
  obtain ⟨_, ⟨_, r, _, hr, _, good⟩, verified⟩ := accepted _ _ _ _ _ ok
  exact ⟨⟨r, hr, good⟩, verified⟩

end TangemPQ.Recovery
