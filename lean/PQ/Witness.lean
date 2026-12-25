import PQ.Card

/-! A single-forest provisioning experiment, with a batched ideal WitnessPRF.
    `Ideal` contains the mask key: it models a trusted functionality, NOT a
    distributable evaluation key. Its state must not be given to a phone.
    All executable claims here concern correctness, not extractability. -/
namespace TangemPQ.Witness
open OneAccount Sphincs

structure Ideal where
  account : Account
  selector : Bytes 32
  maskKey : Bytes 32

def pad (w : Ideal) (s : Slot) : Node :=
  let label := Card.domain w.account.toPublicAccount ++ bytes w.account.cardKey ++
    be 4 s.forest.val ++ be 1 s.tree.val ++ be 2 s.leaf.val
  node (Sponge.kmac256 (bytes w.maskKey) label "Tangem/FORS/pad/v1".toUTF8 20)

-- Store actual masked values, not a closure over the reference key or mask key.
structure Share where
  forest : Forest
  masked : Vector (Vector Node 1024) 17
  auth : Tree → Fin 1024 → Fin 10 → Node
  upper : Bytes (layerBytes 5 + layerBytes 5 + layerBytes 20)

def setup (w : Ideal) (d : ForestData) : Share :=
  ⟨d.forest, Vector.ofFn (fun c => Vector.ofFn fun i =>
    d.opening c i ^^^ pad w ⟨d.forest, c, i⟩), d.auth, d.upper⟩

structure Grant where
  plan : Plan
  pads : Vector Node 17

private def grant (w : Ideal) (p : Plan) : Grant :=
  ⟨p, Vector.ofFn fun c => pad w (p.slot c)⟩

-- Neither the caller nor the card chooses R, the forest, or any of the leaves.
def issue (w : Ideal) (m : Message) (a : Reply) : Option Grant := do
  guard (Card.approved w.account m a)
  let p ← select w.selector w.account.pqKey m
  return grant w p

def eval (g : Grant) (s : Slot) : Option Node :=
  if s = g.plan.slot s.tree then some (g.pads.get s.tree) else none

def assemble (t : Share) (g : Grant) : Option Parts :=
  if t.forest = g.plan.forest then
    some ⟨g.plan.randomizer, fun c =>
      let i := g.plan.leaf c
      ((t.masked.get c).get i ^^^ g.pads.get c, t.auth c i), t.upper⟩
  else none

-- The phone takes a *result* from the ideal operation. It never sees `w`.
def finish (pk : PublicKey) (m : Message) (t : Share) (result : Option Grant) :
    Option ByteArray := do
  let g ← result
  let parts ← assemble t g
  let sig := encode parts
  guard (verify (bytes pk) (bytes m) sig)
  return sig

theorem issue_denied (w : Ideal) (m : Message) (a : Reply)
    (h : Card.approved w.account m a = false) :
    issue w m a = none := by
  simp [issue, h, guard]

theorem issue_allowed (w : Ideal) (m : Message) (a : Reply) (p : Plan)
    (ok : Card.approved w.account m a = true)
    (sel : select w.selector w.account.pqKey m = some p) :
    issue w m a = some (grant w p) := by
  simp [issue, ok, sel, guard]

private theorem getOfFn {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem eval_exact (w : Ideal) (p : Plan) (s : Slot) :
    eval (grant w p) s =
      if s = p.slot s.tree then some (pad w s) else none := by
  by_cases h : s = p.slot s.tree
  · simp only [eval, grant, ite_eq_left h, getOfFn]
    exact congrArg (fun x => some (pad w x)) h.symm
  · simp [eval, grant, h]

theorem assemble_exact (w : Ideal) (d : ForestData) (p : Plan)
    (hf : d.forest = p.forest) :
    assemble (setup w d) (grant w p) =
      some ⟨p.randomizer, fun c =>
        (d.opening c (p.leaf c), d.auth c (p.leaf c)), d.upper⟩ := by
  simp [assemble, setup, grant, hf, Plan.slot, getOfFn, BitVec.xor_assoc]

/-- Equality to the actual reference signer, conditional on successful
    selection and preprocessing. No premise about acceptance by Verify. -/
theorem same_bytes (w : Ideal) (key : ReferenceKey) (m : Message) (a : Reply)
    (p : Plan) (d : ForestData)
    (pk : w.account.pqKey = key.pk) (prf : w.selector = key.selector)
    (ok : Card.approved w.account m a = true)
    (sel : select key.selector key.pk m = some p)
    (pre : prepare key p.forest = some d) (hf : d.forest = p.forest) :
    ((issue w m a).bind (assemble (setup w d))).map encode = sign key m := by
  have selected : select w.selector w.account.pqKey m = some p := by rw [prf, pk, sel]
  rw [issue_allowed w m a p ok selected, Option.bind_some, assemble_exact w d p hf]
  simp [sign, sel, pre]

end TangemPQ.Witness
