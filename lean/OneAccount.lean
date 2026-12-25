import Std

/-!
One sender, one fixed leanSPHINCS public key, one native signature.
Conditional correctness model of offline witness-gated FORS openings.
No implementation or security assumption about witness PRFs is hidden here:
the exact required input/output contract is `Provisioned` below.
-/
namespace TangemPQ.OneAccount

-- Draft profile: 20-byte nodes, 17 FORS trees of height 10, three WOTS+C
-- layers with a 4-byte counter and authentication paths of heights 5, 5, 20.
def forsBytes := 17 * (1 + 10) * 20
def layerBytes (height : Nat) := 4 + (40 + height) * 20
def signatureBytes := 20 + forsBytes + layerBytes 5 + layerBytes 5 + layerBytes 20

theorem draft_size : signatureBytes = 6772 := by decide

abbrev Bytes (n : Nat) := Fin n → UInt8
abbrev PublicKey := Bytes 40
abbrev Message := Bytes 40
abbrev Signature := Bytes signatureBytes
abbrev Address := BitVec 160

abbrev Node := BitVec 160
abbrev Reply := Bytes 64  -- raw (r,s), verified against the pinned card key
abbrev Tree := Fin 17
abbrev Forest := Fin (2^20) -- dense index into the retained forests, not a wire address

theorem masked_table_size : 2^20 * 17 * 2^10 * 20 = 340 * 2^30 := by decide

structure PublicAccount where
  chainId : BitVec 256
  sender : Address
  pqKey : PublicKey

-- Only the local enrollment carries the compressed ECDSA key.
structure Account extends PublicAccount where
  cardKey : Bytes 33

-- Public transaction input. The host must derive the canonical 40-byte
-- signing hash from the full frame transaction, not accept a caller's digest.
structure Tx where
  chainId : BitVec 256
  sender : Address
  nonce : Nat
  frames : List UInt8

def inScope (a : PublicAccount) (next : Nat) (tx : Tx) : Bool :=
  tx.chainId == a.chainId && tx.sender == a.sender && tx.nonce == next

abbrev NativeVerify := PublicKey → Message → Signature → Bool

def accept (hashTx : Tx → Message) (verify : NativeVerify) (a : PublicAccount)
    (next : Nat) (tx : Tx) (s : Signature) : Bool :=
  inScope a next tx && verify a.pqKey (hashTx tx) s

theorem accepted_scope (hashTx : Tx → Message) (verify : NativeVerify)
    (a : PublicAccount) (next : Nat) (tx : Tx) (s : Signature)
    (ok : accept hashTx verify a next tx s = true) :
    tx.chainId = a.chainId ∧ tx.sender = a.sender ∧ tx.nonce = next := by
  simp only [accept, inScope, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2⟩

structure Slot where
  forest : Forest
  tree : Tree
  leaf : Fin 1024
  deriving DecidableEq

structure Plan where
  randomizer : Node
  forest : Forest
  leaf : Tree → Fin 1024

def Plan.slot (p : Plan) (j : Tree) : Slot := ⟨p.forest, j, p.leaf j⟩

-- A fixed selection schedule, not caller-supplied entropy. The concrete
-- randomizer, H_msg, domain encoding and secp256k1 verifier are parameters.
structure Rules where
  plan : PublicKey → Message → Plan
  digest : PublicAccount → Message → Bytes 32
  ecdsa : Bytes 33 → Bytes 32 → Reply → Bool

def approved (r : Rules) (a : Account) (m : Message) (sig : Reply) :=
  r.ecdsa a.cardKey (r.digest a.toPublicAccount m) sig

def authorizedSlot (r : Rules) (a : Account) (s : Slot) (m : Message) (sig : Reply) :=
  approved r a m sig && decide (s = (r.plan a.pqKey m).slot s.tree)

-- Non-secret authentication material. No WOTS signing seed is given to the phone.
structure Cache where
  path : Slot → Fin 10 → Node
  upper : Forest → Bytes (layerBytes 5 + layerBytes 5 + layerBytes 20)

structure Parts where
  randomizer : Node
  fors : Tree → Node × (Fin 10 → Node)
  upper : Bytes (layerBytes 5 + layerBytes 5 + layerBytes 20)

def compose (p : Plan) (cache : Cache) (nodes : Tree → Node) : Parts :=
  ⟨p.randomizer, fun j => (nodes j, cache.path (p.slot j)), cache.upper p.forest⟩

structure Phone where
  account : Account
  cache : Cache
  masked : Slot → Node
  eval : Slot → Message → Reply → Option Node

-- `secret` and `pad` are specification variables, NEVER arguments to complete.
-- This contract only describes correctness of the witness-PRF interface.
structure Provisioned (r : Rules) (p : Phone) (secret pad : Slot → Node) : Prop where
  mask : ∀ s, p.masked s = secret s ^^^ pad s
  eval : ∀ s m sig, p.eval s m sig =
    if authorizedSlot r p.account s m sig then some (pad s) else none

def readNode (p : Phone) (s : Slot) (m : Message) (sig : Reply) : Option Node :=
  (p.eval s m sig).map (fun k => p.masked s ^^^ k)

def gather (nodes : Tree → Option Node) : Option (Tree → Node) :=
  if ok : ∀ j, (nodes j).isSome = true then
    some (fun j => (nodes j).get (ok j))
  else none

theorem gather_some (f : Tree → Node) :
    gather (fun j => some (f j)) = some f := by
  unfold gather
  split
  · rfl
  · rename_i h
    exact False.elim (h (fun _ => rfl))

theorem gather_none : gather (fun _ => none) = none := by
  unfold gather
  split
  · rename_i h
    exact False.elim (Bool.false_ne_true (h 0))
  · rfl

def complete (r : Rules) (p : Phone) (m : Message) (sig : Reply) : Option Parts :=
  let plan := r.plan p.account.pqKey m
  let nodes := fun j => readNode p (plan.slot j) m sig
  (gather nodes).map (compose plan p.cache)

def reference (plan : Plan) (cache : Cache) (secret : Slot → Node) : Parts :=
  compose plan cache (fun j => secret (plan.slot j))

variable {r : Rules} {p : Phone} {secret pad : Slot → Node}

theorem read_exact (h : Provisioned r p secret pad) (s : Slot) (m : Message)
    (sig : Reply) :
    readNode p s m sig =
      if authorizedSlot r p.account s m sig then some (secret s) else none := by
  unfold readNode
  rw [h.eval, h.mask]
  split
  · simp [BitVec.xor_assoc]
  · rfl

theorem outside_plan (h : Provisioned r p secret pad) (s : Slot) (m : Message)
    (sig : Reply) (outside : s ≠ (r.plan p.account.pqKey m).slot s.tree) :
    readNode p s m sig = none := by
  rw [read_exact h]
  simp [authorizedSlot, outside]

theorem complete_exact (h : Provisioned r p secret pad) (m : Message) (sig : Reply) :
    complete r p m sig =
      if approved r p.account m sig then
        some (reference (r.plan p.account.pqKey m) p.cache secret)
      else none := by
  have selected (j : Tree) :
      readNode p ((r.plan p.account.pqKey m).slot j) m sig =
        if approved r p.account m sig then
          some (secret ((r.plan p.account.pqKey m).slot j)) else none := by
    rw [read_exact h]
    simp [authorizedSlot, Plan.slot]
  cases ha : approved r p.account m sig <;>
    simp only [complete, selected, ha, Bool.false_eq_true, ↓reduceIte, gather_none,
      gather_some, Option.map_none, Option.map_some, reference]

/-- For a fixed plan, message and enrollment, valid card replies (including
randomized signatures) yield identical bytes under the same pure encoder.
This concerns the modeled output only, not device memory, logging or timing. -/
theorem reply_independent_output (h : Provisioned r p secret pad)
    (encode : Parts → Signature) (m : Message) (a b : Reply)
    (ha : approved r p.account m a = true) (hb : approved r p.account m b = true) :
    (complete r p m a).map encode = (complete r p m b).map encode := by
  rw [complete_exact h, complete_exact h, ha, hb]

-- Every node returned by the specified API is already present in the
-- corresponding output. This says nothing about inspecting `eval` itself.
def project (plan : Plan) (s : Slot) (out : Option Parts) : Option Node :=
  if s = plan.slot s.tree then out.map (fun parts => (parts.fors s.tree).1)
  else none

theorem node_from_output (h : Provisioned r p secret pad) (s : Slot)
    (m : Message) (sig : Reply) :
    readNode p s m sig =
      project (r.plan p.account.pqKey m) s (complete r p m sig) := by
  rw [read_exact h, complete_exact h]
  by_cases hs : s = (r.plan p.account.pqKey m).slot s.tree
  · unfold project authorizedSlot
    rw [ite_eq_left hs, decide_eq_true hs, Bool.and_true]
    split
    · exact congrArg (fun slot => some (secret slot)) hs
    · rfl
  · simp [project, authorizedSlot, hs]

-- This theorem transfers acceptance, it does not assume a custom verifier.
-- A real integration must supply the codec and prove or test `native`.
theorem native_result (h : Provisioned r p secret pad)
    (encode : Parts → Signature) (verify : NativeVerify) (m : Message) (sig : Reply)
    (native : verify p.account.pqKey m
      (encode (reference (r.plan p.account.pqKey m) p.cache secret)) = true) :
    (complete r p m sig).map (fun parts => verify p.account.pqKey m (encode parts)) =
      if approved r p.account m sig then some true else none := by
  rw [complete_exact h]
  split <;> simp_all

/-! ## What can be proved about the two factors

These are exact implications for the specified interface. They do not model
the representation of an evaluation key in the phone's memory. -/
namespace Authorization

/-- Exact assembly, with an arbitrary phone contribution but the original
account, selector, cache and Eval. This concerns equality to a specific
signature, NOT uniqueness of all signatures accepted by `NativeVerify`. -/
theorem both_inputs_iff (h : Provisioned r p secret pad) (table : Slot → Node)
    (m : Message) (a : Reply) :
    let plan := r.plan p.account.pqKey m
    complete r { p with masked := table } m a = some (reference plan p.cache secret) ↔
      approved r p.account m a = true ∧
      ∀ j, table (plan.slot j) = p.masked (plan.slot j) := by
  intro plan
  let alt := fun s => table s ^^^ pad s
  have h' : Provisioned r { p with masked := table } alt pad := by
    refine ⟨?_, h.eval⟩
    intro s
    simp [alt, BitVec.xor_assoc]
  have point (s : Slot) : alt s = secret s ↔ table s = p.masked s := by
    rw [h.mask]
    unfold alt
    bv_decide
  rw [complete_exact h']
  change (if approved r p.account m a then some (reference plan p.cache alt) else none) =
    some (reference plan p.cache secret) ↔ _
  cases ha : approved r p.account m a
  · simp
  · simp only [↓reduceIte, Option.some.injEq, true_and]
    constructor
    · intro eq j
      exact (point (plan.slot j)).mp (congrArg (fun parts : Parts => (parts.fors j).1) eq)
    · intro matchesTable
      have eq : (fun j => alt (plan.slot j)) = (fun j => secret (plan.slot j)) :=
        funext fun j => (point _).mpr (matchesTable j)
      exact congrArg (compose plan p.cache) eq

/-- With T and an authorized output, even the raw Eval answer can be
reproduced, not just the unmasked FORS node. -/
theorem eval_from_output (h : Provisioned r p secret pad) (s : Slot)
    (m : Message) (a : Reply) :
    p.eval s m a = (project (r.plan p.account.pqKey m) s (complete r p m a)).map
      (fun x => p.masked s ^^^ x) := by
  rw [← node_from_output h]
  unfold readNode
  cases p.eval s m a <;> simp [← BitVec.xor_assoc]

-- One fixed account. The next query can depend on the entire preceding
-- transcript. The result type may itself include that transcript.
inductive Queries (Result : Type) where
  | stop (result : Result)
  | ask (s : Slot) (m : Message) (a : Reply) (next : Option Node → Queries Result)

variable {Result : Type}

def run (oracle : Slot → Message → Reply → Option Node) : Queries Result → Result
  | .stop x => x
  | .ask s m a next => run oracle (next (oracle s m a))

def simulate (plan : Message → Plan) (masked : Slot → Node)
    (sign : Message → Reply → Option Parts) (s : Slot) (m : Message) (a : Reply) :=
  (project (plan m) s (sign m a)).map (fun x => masked s ^^^ x)

-- This oracle needs neither `eval` nor the witness-PRF master key.
def ideal (r : Rules) (account : Account) (cache : Cache) (nodes : Slot → Node)
    (m : Message) (a : Reply) : Option Parts :=
  if approved r account m a then
    some (reference (r.plan account.pqKey m) cache nodes)
  else none

theorem adaptive_simulation (h : Provisioned r p secret pad) (q : Queries Result) :
    run p.eval q =
      run (simulate (r.plan p.account.pqKey) p.masked (ideal r p.account p.cache secret)) q := by
  have eq : p.eval =
      simulate (r.plan p.account.pqKey) p.masked (ideal r p.account p.cache secret) := by
    funext s m a
    rw [eval_from_output h, complete_exact h]
    rfl
  exact congrArg (fun oracle => run oracle q) eq

/-- A finite transcript, including unsuccessful calls. `taps` is the card
log, `calls` the requests received by the honest phone. The last signature
may be produced by any means, not necessarily by calling `complete`. -/
structure Trial where
  taps : List Message
  calls : List (Message × Reply)
  target : Message
  result : Signature

-- Messages are arrays of bytes represented as functions. Use extensional
-- equality in the proof; no hash-collision or uniqueness premise.
open Classical in
noncomputable def untapped (t : Trial) : Bool := decide (t.target ∉ t.taps)

open Classical in
noncomputable def onTarget (t : Trial) : List (Message × Reply) :=
  t.calls.filter fun q => decide (q.1 = t.target)

noncomputable def cardEvent (r : Rules) (a : Account) (t : Trial) : Bool :=
  untapped t && (onTarget t).any (fun q => approved r a q.1 q.2)

noncomputable def issued (r : Rules) (p : Phone) (t : Trial) : Bool :=
  (onTarget t).any (fun q => (complete r p q.1 q.2).isSome)

noncomputable def missingCard (verify : NativeVerify) (a : Account) (t : Trial) :=
  verify a.pqKey t.target t.result && untapped t

noncomputable def missingPhone (r : Rules) (p : Phone) (verify : NativeVerify) (t : Trial) :=
  verify p.account.pqKey t.target t.result && !(issued r p t)

theorem issued_iff (h : Provisioned r p secret pad) (t : Trial) :
    issued r p t = (onTarget t).any (fun q => approved r p.account q.1 q.2) := by
  have eq : (fun q : Message × Reply => (complete r p q.1 q.2).isSome) =
      (fun q => approved r p.account q.1 q.2) := by
    funext q
    rw [complete_exact h]
    cases approved r p.account q.1 q.2 <;> rfl
  unfold issued
  rw [eq]

/-- Every accepted untapped target either had a valid card reply supplied
to the phone, or was never issued by the phone at all. Neither event's
probability is assumed small here. -/
theorem adaptive_bound (h : Provisioned r p secret pad) (verify : NativeVerify)
    (t : Trial) (won : missingCard verify p.account t = true) :
    cardEvent r p.account t = true ∨ missingPhone r p verify t = true := by
  simp only [missingCard, Bool.and_eq_true] at won
  obtain ⟨ok, fresh⟩ := won
  cases hs : issued r p t with
  | true =>
    left
    rw [cardEvent, fresh, ← issued_iff h, hs]
    rfl
  | false => exact .inr (by simp [missingPhone, ok, hs])

theorem finite_bound (h : Provisioned r p secret pad) (verify : NativeVerify)
    (trials : List Trial) :
    trials.countP (missingCard verify p.account) ≤
      trials.countP (cardEvent r p.account) + trials.countP (missingPhone r p verify) := by
  induction trials with
  | nil => simp
  | cons t ts ih =>
    have step := adaptive_bound h verify t
    simp only [List.countP_cons]
    cases ha : missingCard verify p.account t <;>
      cases hb : cardEvent r p.account t <;>
      cases hc : missingPhone r p verify t <;> simp_all <;> omega

end Authorization

/-! ## Limits of a security claim derived from correctness alone

The mask results keep the account, FORS openings, rules and cache fixed.
The last keeps the native verifier fixed. None of these results constructs a
signing algorithm, changes a verifier, or bounds computational advantage. -/
namespace SecurityBoundary

/-- Even if a setup experiment and its coins are specified externally,
every family of masks is compatible with the functional equations. This
is a mathematical realization of the interface, not a key generator. -/
theorem any_mask_family {Coins : Type} (rules : Rules) (account : Account)
    (cache : Cache) (nodes : Slot → Node) (masks : Coins → Slot → Node) :
    ∃ phones : Coins → Phone, ∀ ω,
      (phones ω).account = account ∧ (phones ω).cache = cache ∧
      Provisioned rules (phones ω) nodes (masks ω) := by
  let phones : Coins → Phone := fun ω => {
    account, cache
    masked := fun s => nodes s ^^^ masks ω s
    eval := fun s m a =>
      if authorizedSlot rules account s m a then some (masks ω s) else none
  }
  exact ⟨phones, fun _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩⟩

/-- Even with arbitrarily many setup coins, the equations do not imply
that the mask at a given slot can take two distinct values. -/
theorem mask_variation_not_implied (Coins : Type) (rules : Rules) (account : Account)
    (cache : Cache) (nodes : Slot → Node) (s : Slot) :
    ¬ ∀ (phones : Coins → Phone) (masks : Coins → Slot → Node),
      (∀ ω, (phones ω).account = account ∧ (phones ω).cache = cache ∧
        Provisioned rules (phones ω) nodes (masks ω)) →
      ∃ ω ω', masks ω s ≠ masks ω' s := by
  intro varies
  let masks := fun (_ : Coins) (_ : Slot) => (0 : Node)
  obtain ⟨phones, ok⟩ := any_mask_family rules account cache nodes masks
  obtain ⟨_, _, different⟩ := varies phones masks ok
  exact different rfl

open Authorization

/-- Trial records observations, not how its result was computed. Quantifying
over *all* records, rather than runs of bounded participants given their
respective views, makes either absolute guarantee equivalent to rejecting
every signature for the enrolled key. -/
theorem absolute_exclusion_iff (rules : Rules) (phone : Phone) (verify : NativeVerify) :
    ((∀ t, missingCard verify phone.account t = false) ∨
     (∀ t, missingPhone rules phone verify t = false)) ↔
    ∀ m sig, verify phone.account.pqKey m sig = false := by
  constructor
  · intro exclusion m sig
    let t : Trial := ⟨[], [], m, sig⟩
    rcases exclusion with noCard | noPhone
    · simpa [missingCard, untapped, t] using noCard t
    · simpa [missingPhone, issued, onTarget, t] using noPhone t
  · intro reject
    left
    intro t
    simp [missingCard, reject]

end SecurityBoundary

/-! ## Storage: new enrollment versus lossless conversion of an existing table -/
namespace Compact

abbrev Seed := BitVec 256
abbrev Expand := Seed → Slot → Node

/-- At enrollment choose T first. The reference openings X, public root
and cache must then be consistent with that choice. -/
def openings (expand : Expand) (key : Seed) (mask : Slot → Node) (s : Slot) :=
  expand key s ^^^ mask s

theorem new_enrollment (expand : Expand) (key : Seed)
    (access : ∀ s m a, p.eval s m a =
      if authorizedSlot r p.account s m a then some (pad s) else none) :
    Provisioned r { p with masked := expand key } (openings expand key pad) pad := by
  constructor
  · intro s
    simp [openings, BitVec.xor_assoc]
  · exact access

/-- Keeping the same openings and masks forces exact reproduction of T. -/
theorem same_table_iff (h : Provisioned r p secret pad) (expand : Expand) (key : Seed) :
    Provisioned r { p with masked := expand key } secret pad ↔ expand key = p.masked := by
  constructor
  · intro rebuilt
    funext s
    exact (rebuilt.mask s).trans (h.mask s).symm
  · intro eq
    rw [eq]
    exact h

private theorem covers_range (n : Nat) (xs : List Nat) (all : ∀ i < n, i ∈ xs) :
    n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn := all n (Nat.lt_succ_self n)
    have smaller := ih (xs.erase n) (fun i hi =>
      (List.mem_erase_of_ne (Nat.ne_of_lt hi)).mpr (all i (Nat.lt_succ_of_lt hi)))
    rw [List.length_erase_of_mem hn] at smaller
    have := List.length_pos_of_mem hn
    omega

-- Two independent 160-bit slots alone have more values than 256 seed bits.
-- This does not rule out a restricted family of tables, or extra storage.
theorem no_universal_seed (expand : Expand) :
    ¬ ∀ table : Slot → Node, ∃ key : Seed, expand key = table := by
  intro universal
  let lo : Slot := ⟨0, 0, 0⟩
  let hi : Slot := ⟨0, 0, 1⟩
  let index := fun t : Slot → Node => (t lo).toNat + 2^160 * (t hi).toNat
  let image := (List.range (2^256)).map fun n => index (expand (BitVec.ofNat 256 n))
  have bound := covers_range (2^160 * 2^160) image (by
    intro i lt
    let table := fun s : Slot =>
      if s = lo then BitVec.ofNat 160 i else BitVec.ofNat 160 (i / 2^160)
    obtain ⟨key, eq⟩ := universal table
    apply List.mem_map.mpr
    refine ⟨key.toNat, List.mem_range.mpr key.isLt, ?_⟩
    have ne : hi ≠ lo := by decide
    have quot : i / 2^160 < 2^160 := Nat.div_lt_of_lt_mul lt
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, eq, index, table, ne,
      ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt quot]
    exact Nat.mod_add_div i (2^160))
  simp only [image, List.length_map, List.length_range] at bound
  exact (by decide : ¬ (2^160 * 2^160 ≤ (2^256 : Nat))) bound

end Compact

end TangemPQ.OneAccount
