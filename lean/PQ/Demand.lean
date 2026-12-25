import PQ.Card

/-!
Online model for one fixed Standard key. The app supplies only its independent
32-byte share, a message and the card reply. The trusted operation owns the
other share, the binding, the top tree and the request counter. The simulator
sees both shares in one process. It must NEVER run in the untrusted app.
This is a different trust assumption from an offline constrained WitnessPRF.
-/
namespace TangemPQ.Demand
open OneAccount Sphincs

abbrev PhoneShare := BitVec 256
abbrev Seed := BitVec 256

def limit : Nat := 130687

structure Binding where
  chainId : BitVec 256
  sender : Address
  cardKey : Bytes 33

structure Gate where
  private mk ::
  account : Account
  private cache : RootCache
  private gateShare : Sponge.SeedPart
  private phoneTag : ByteArray
  used : Nat

def seedBytes (s : Seed) : Bytes 32 := fixed 32 (be 32 s.toNat)

private def part (v : BitVec 256) := Sponge.packSeed (seedBytes v)

private def tag (a : Account) (phone : PhoneShare) : ByteArray :=
  Sponge.kmac256 (be 32 phone.toNat)
    (Card.domain a.toPublicAccount ++ bytes a.cardKey) "Tangem/FORS/phone/v1".toUTF8 32

/-- Trusted setup. Both arguments must be fresh independent random values.
    The registrar pins the card and derives the PK. No message is known yet. -/
def enroll (binding : Binding) (seed : Seed) (phone : PhoneShare) : Gate :=
  let cache := (keygen (seedBytes seed)).toRootCache
  let account : Account := {
    chainId := binding.chainId, sender := binding.sender,
    pqKey := cache.pk, cardKey := binding.cardKey
  }
  ⟨account, cache, Sponge.maskSeed (part seed) (part phone), tag account phone, 0⟩

-- A trusted registrar can issue less than a full key's lifetime to a new
-- installation. No operation on an existing Gate can reset its counter.
def enrollReserved (binding : Binding) (seed : Seed) (phone : PhoneShare) (quota : Nat) : Gate :=
  {enroll binding seed phone with used := limit - quota}

def phoneMatches (g : Gate) (phone : PhoneShare) : Bool :=
  tag g.account phone == g.phoneTag

-- With the enrolled phone share exposed, the tag comparison is public.
def sameTag (a : Account) (phone candidate : PhoneShare) : Bool :=
  tag a candidate == tag a phone

-- Do not release any intermediate signing material, even to an authorized caller.
private def checked (pk : PublicKey) (m : Message) (sig : ByteArray) : Option ByteArray :=
  if verify (bytes pk) (bytes m) sig then some sig else none

private def complete (g : Gate) (m : Message) (phone : PhoneShare) (reply : Reply) :
    Option ByteArray :=
  if phoneMatches g phone && Card.approved g.account m reply then
    (signShared g.cache g.gateShare (part phone) m).bind (checked g.account.pqKey m)
  else none

/-- Thread the returned gate through ALL calls, including errors and retries.
    A deployment must reserve the counter atomically before doing any work.
    This pure state transition cannot prevent copies or rollback. -/
def request (g : Gate) (m : Message) (phone : Option PhoneShare) (reply : Option Reply) :
    Gate × Option ByteArray :=
  if g.used < limit then
    ({g with used := g.used + 1}, do
      let x ← phone
      let a ← reply
      complete g m x a)
  else (g, none)

theorem spent (g : Gate) (m : Message) (x : Option PhoneShare) (a : Option Reply)
    (room : g.used < limit) :
    (request g m x a).1.used = g.used + 1 := by
  simp [request, room]

theorem exhausted (g : Gate) (m : Message) (x : Option PhoneShare) (a : Option Reply)
    (full : limit ≤ g.used) : request g m x a = (g, none) := by
  simp [request, Nat.not_lt.mpr full]

/-- The gate may have spent requests but must retain the exact enrollment. -/
def SameEnrollment (initial g : Gate) : Prop :=
  g = {initial with used := g.used}

theorem fresh (g : Gate) : SameEnrollment g g := rfl

theorem registered_tag (b : Binding) (seed : Seed) (phone : PhoneShare)
    {g : Gate} (reg : SameEnrollment (enroll b seed phone) g) (x : PhoneShare) :
    phoneMatches g x = sameTag g.account phone x := by
  unfold SameEnrollment at reg
  rw [reg]
  rfl

theorem preserved (initial g : Gate) (m : Message) (x : Option PhoneShare)
    (a : Option Reply) (h : SameEnrollment initial g) :
    SameEnrollment initial (request g m x a).1 := by
  unfold SameEnrollment at *
  rw [h]
  unfold request
  split <;> rfl

-- A statement about the encoded seed inputs, not about tag collisions.
theorem original_seed_iff (b : Binding) (seed : Seed) (phone x : PhoneShare) :
    Sponge.maskSeed (enroll b seed phone).gateShare (part x) = part seed ↔
      part x = part phone :=
  Sponge.maskSeed_iff (part seed) (part phone) (part x)

/-- Success implies both checks ran, budget was available and the actual
    returned bytes verified. This is a property of the API, not unforgeability. -/
theorem accepted (g : Gate) (m : Message) (phone : Option PhoneShare)
    (reply : Option Reply) (sig : ByteArray)
    (ok : (request g m phone reply).2 = some sig) :
    g.used < limit ∧ (∃ x a, phone = some x ∧ reply = some a ∧
      phoneMatches g x = true ∧ Card.approved g.account m a = true) ∧
      verify (bytes g.account.pqKey) (bytes m) sig = true := by
  by_cases room : g.used < limit
  · cases phone with
    | none => simp [request, room] at ok
    | some x =>
      cases reply with
      | none => simp [request, room] at ok
      | some a =>
        simp only [request, room, ↓reduceIte] at ok
        change complete g m x a = some sig at ok
        unfold complete at ok
        split at ok
        · rename_i checks
          rw [Bool.and_eq_true] at checks
          obtain ⟨tx, ta⟩ := checks
          refine ⟨room, ⟨x, a, rfl, rfl, tx, ta⟩, ?_⟩
          obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp ok
          unfold checked at hs
          split at hs
          · cases hs
            assumption
          · cases hs
        · cases ok
  · simp [request, room] at ok

/-- For any state reached after enrollment, while budget remains, the correct
    inputs produce exactly the reference result with the same final check. -/
theorem same_bytes (b : Binding) (seed : Seed) (phone : PhoneShare)
    (g : Gate) (m : Message) (a : Reply)
    (valid : SameEnrollment (enroll b seed phone) g) (room : g.used < limit)
    (ok : Card.approved g.account m a = true) :
    (request g m (some phone) (some a)).2 =
      (sign (keygen (seedBytes seed)) m).bind (checked (keygen (seedBytes seed)).pk m) := by
  unfold SameEnrollment at valid
  have tx : phoneMatches g phone = true := by
    rw [valid]
    simp [phoneMatches, enroll]
  simp only [request, room, ↓reduceIte]
  change complete g m phone a = _
  simp only [complete, tx, ok, Bool.and_self, ↓reduceIte]
  rw [valid]
  change (signShared (keygen (seedBytes seed)).toRootCache
    (Sponge.maskSeed (Sponge.packSeed (seedBytes seed)) (part phone)) (part phone) m).bind _ = _
  rw [signShared_eq_sign]
  rfl

end TangemPQ.Demand
