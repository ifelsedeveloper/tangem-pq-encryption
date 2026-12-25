import PQ.Sponge
import OneAccount

/-! Executable leanSPHINCS:160-v1, Standard signing profile (b=10).
    Reference key generation and provisioning are NOT phone operations. -/
namespace TangemPQ.Sphincs
open Sponge OneAccount

def be (width n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [:width] do b := b.push (n >>> (8*(width-1-i))).toUInt8
  return b

def integer (b : ByteArray) : Nat := b.foldl (fun n x => 256*n + x.toNat) 0
def bytes {n : Nat} (b : Bytes n) : ByteArray := ⟨Array.ofFn b⟩
def fixed (n : Nat) (b : ByteArray) : Bytes n := fun i => b[i.val]!
def node (b : ByteArray) : Node := BitVec.ofNat 160 (integer b)
def wire (x : Node) := be 20 x.toNat
private def chunk (b : ByteArray) (i : Nat) := b.extract (20*i) (20*i+20)
private def frame := be 2 18 ++ "leanSPHINCS:160-v1".toUTF8

private structure Position where
  layer : Nat
  tree : Nat
  leaf : Nat

private def height (l : Nat) := if l == 2 then 20 else 5

private def position (idx l : Nat) : Position :=
  let e := idx >>> (5*l)
  ⟨l, e >>> height l, e % (2 ^ height l)⟩

-- Compressed address: layer[1], tree[8], type[1], keypair[4], two words[4].
private def addr (q : Position) (kind : Nat) (u v : Nat := 0) :=
  be 1 q.layer ++ be 8 q.tree ++ be 1 kind ++ be 4 q.leaf ++ be 4 u ++ be 4 v

private def th (p a x : ByteArray) := chunk (keccak256 (p ++ a ++ x)) 0
private abbrev Xof := ByteArray → Nat → ByteArray
private def expand (p a : ByteArray) (xof : Xof) (count : Nat) :=
  xof (p ++ a) (20*count)

private abbrev HashNode := Nat → Nat → ByteArray → ByteArray
private def treeHash (p : ByteArray) (q : Position) : HashNode :=
  fun z i => th p (addr {q with leaf := 0} 2 z i)
private def forsHash (p : ByteArray) (q : Position) (c : Nat) : HashNode :=
  fun z i => th p (addr q 3 z ((c <<< (10-z)) + i))

private abbrev Levels := Array (Array ByteArray)

private def merkle (hash : HashNode) (h : Nat) (leaf : Nat → ByteArray) : Levels := Id.run do
  let mut row := Array.ofFn (n := 2^h) (fun i => leaf i.val)
  let mut levels := #[row]
  for z in [1:h+1] do
    row := Array.ofFn (n := row.size/2) fun i =>
      hash z i.val (row[2*i.val]! ++ row[2*i.val+1]!)
    levels := levels.push row
  return levels

private def root (levels : Levels) := levels.back![0]!
private def sibling (levels : Levels) (idx z : Nat) := levels[z]![(idx >>> z) ^^^ 1]!

private def path (levels : Levels) (idx : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for z in [:levels.size-1] do out := out ++ sibling levels idx z
  return out

private def climb (hash : HashNode) (idx : Nat) (leaf auth : ByteArray)
    (start : Nat := 0) : ByteArray := Id.run do
  let mut x := leaf
  for i in [:auth.size/20] do
    let other := chunk auth i
    let j := idx >>> (start+i)
    x := hash (start+i+1) (j/2) (if j%2 == 0 then x ++ other else other ++ x)
  return x

private def chain (p : ByteArray) (q : Position) (i lo hi : Nat) (x : ByteArray) :
    ByteArray := Id.run do
  let mut y := x
  for j in [lo:hi] do y := th p (addr q 0 i j) y
  return y

private def wotsTree (p : ByteArray) (xof : Xof) (q : Position) (h : Nat) : Levels :=
  merkle (treeHash p q) h fun leaf => Id.run do
    let pos := {q with leaf}
    let starts := expand p (addr pos 5) xof 40
    let mut ends := ByteArray.empty
    for i in [:40] do ends := ends ++ chain p pos i 0 15 (chunk starts i)
    return th p (addr pos 1) ends

private def digits (p : ByteArray) (q : Position) (m counter : ByteArray) :
    Option (Array Nat) := do
  let h := keccak256 (p ++ addr q 7 ++ m ++ counter)
  let ds := Array.ofFn (n := 40) fun i =>
    (h[i.val/2]!.toNat >>> (4-4*(i.val%2))) % 16
  guard (ds.sum == 375)
  return ds

private def wotsSign (p : ByteArray) (xof : Xof) (q : Position) (m : ByteArray) :
    Option ByteArray := do
  for k in [:2^32] do
    let ctr := be 4 k
    if let some ds := digits p q m ctr then
      let starts := expand p (addr q 5) xof 40
      let mut out := ctr
      for i in [:40] do out := out ++ chain p q i 0 ds[i]! (chunk starts i)
      return out
  none

private def wotsRecover (p : ByteArray) (q : Position) (m sig : ByteArray) :
    Option ByteArray := do
  let ds ← digits p q m (sig.extract 0 4)
  let mut ends := ByteArray.empty
  for i in [:40] do
    ends := ends ++ chain p q i ds[i]! 15 (sig.extract (4+20*i) (24+20*i))
  return th p (addr q 1) ends

-- Cached once at registration. The selector is secret, so this cache must
-- remain inside the trusted operation. No reference seed or FORS tree here.
structure RootCache where
  private mk ::
  pk : PublicKey
  selector : Bytes 32
  private kept : Levels
  private surrogates : ByteArray

structure ReferenceKey extends RootCache where
  private mk ::
  private xof : Xof

def keygen (seed : Bytes 32) : ReferenceKey :=
  let s := bytes seed
  let tag := "leanSPHINCS".toUTF8 ++ be 9 10
  let material := shake256 (tag ++ addr ⟨0,0,0⟩ 9 ++ s) 52
  let p := chunk material 0
  let top : Position := ⟨2,0,0⟩
  let xof := seedXof (packSeed seed)
  let levels := wotsTree p xof top 10
  let extra := expand p (addr top 8) xof 10
  let pk := p ++ climb (treeHash p top) 0 (root levels) extra 10
  ⟨⟨fixed 40 pk, fixed 32 (material.extract 20 52), levels, extra⟩, xof⟩

-- H_msg keeps the FIPS 205 byte boundaries, not a packed 200-bit integer.
private def digest (pk m r : ByteArray) := keccak256 (r ++ pk ++ frame ++ m)
private def index (d : ByteArray) :=
  (integer (d.extract 22 26) % 2^25) * 32 + d[26]!.toNat % 32
private def indices (d : ByteArray) : Tree → Fin 1024 :=
  let bits := integer (d.extract 0 22)
  fun c => ⟨(bits >>> (176-10*(c.val+1))) % 1024, Nat.mod_lt _ (by decide)⟩

def select (selector : Bytes 32) (pk : PublicKey) (message : Message) : Option Plan := do
  let key := bytes pk
  let m := bytes message
  let r0 := integer (chunk (keccak256 (bytes selector ++ chunk key 0 ++ frame ++ m)) 0)
  for k in [:2^32] do
    let r := be 20 (r0+k)
    let d := digest key m r
    if h : index d < 2^20 then return ⟨node r, ⟨index d, h⟩, indices d⟩
  none

-- Material for one retained forest. Independent of the message and of the
-- choice of the 17 leaves. Only paths and upper signatures may be public.
structure ForestData where
  forest : Forest
  opening : Tree → Fin 1024 → Node
  auth : Tree → Fin 1024 → Fin 10 → Node
  upper : Bytes (layerBytes 5 + layerBytes 5 + layerBytes 20)

private abbrev ForsTree := ByteArray × Levels
private abbrev Upper := Bytes (layerBytes 5 + layerBytes 5 + layerBytes 20)

private def makeTree (key : RootCache) (xof : Xof) (f : Forest) (c : Tree) : ForsTree :=
  let p := chunk (bytes key.pk) 0
  let q := position f.val 0
  let xs := expand p (addr q 6 0 (c.val*1024)) xof 1024
  let hash := forsHash p q c.val
  (xs, merkle hash 10 fun i => hash 0 i (chunk xs i))

private def certify (key : RootCache) (xof : Xof) (f : Forest) (roots : Vector ByteArray 17) :
    Option Upper := do
  let p := chunk (bytes key.pk) 0
  let q := position f.val 0
  let mut m := th p (addr q 4) (roots.toList.foldl (· ++ ·) ByteArray.empty)
  let mut upper := ByteArray.empty
  for l in [:3] do
    let pos := position f.val l
    let sig ← wotsSign p xof pos m
    let levels := if l == 2 then key.kept else wotsTree p xof pos 5
    upper := upper ++ sig ++ path levels pos.leaf
    m := root levels
  upper := upper ++ key.surrogates
  guard (upper.size == 3012)
  return fixed 3012 upper

-- The reference provisioning path keeps all rows. Separate the two arrays
-- so the public authentication closure cannot retain the secret openings.
private def fullForest (f : Forest) (make : Tree → ForsTree)
    (cert : Vector ByteArray 17 → Option Upper) : Option ForestData :=
  let rows := Vector.ofFn make
  let openings := rows.map Prod.fst
  let paths := rows.map Prod.snd
  (cert (paths.map root)).map fun upper => {
    forest := f
    opening := fun c i => node (chunk openings[c.val] i.val)
    auth := fun c i z => node (sibling paths[c.val] i.val z.val)
    upper
  }

def prepare (key : ReferenceKey) (f : Forest) : Option ForestData :=
  fullForest f (makeTree key.toRootCache key.xof f) (certify key.toRootCache key.xof f)

def encode (parts : Parts) : ByteArray := Id.run do
  let mut out := wire parts.randomizer
  for c in List.finRange 17 do
    let (x, auth) := parts.fors c
    out := out ++ wire x
    for z in List.finRange 10 do out := out ++ wire (auth z)
  return out ++ bytes parts.upper

private def encodeSelected (plan : Plan) (data : ForestData) : ByteArray :=
  encode ⟨plan.randomizer, fun c =>
    (data.opening c (plan.leaf c), data.auth c (plan.leaf c)), data.upper⟩

def sign (key : ReferenceKey) (m : Message) : Option ByteArray := do
  let plan ← select key.selector key.pk m
  let data ← prepare key plan.forest
  return encode ⟨plan.randomizer, fun c =>
    (data.opening c (plan.leaf c), data.auth c (plan.leaf c)), data.upper⟩

-- A strict vector, rather than a path closure over a 2,047-node tree.
-- After this projection the row of 1,024 openings and its levels can be released.
private def takePath (tree : ForsTree) (i : Fin 1024) : ByteArray × Node × Vector Node 10 :=
  (root tree.2, node (chunk tree.1 i.val),
    Vector.ofFn (fun z => node (sibling tree.2 i.val z.val)))

private def selectedForest (plan : Plan) (make : Tree → ForsTree)
    (cert : Vector ByteArray 17 → Option Upper) : Option ByteArray :=
  let rows := Vector.ofFn (fun c => takePath (make c) (plan.leaf c))
  (cert (rows.map Prod.fst)).map fun upper =>
    encode ⟨plan.randomizer, fun c =>
      (rows[c.val].2.1, fun z => rows[c.val].2.2[z.val]), upper⟩

-- The proof is parametric in tree generation and certification. In particular
-- both paths propagate a failure of the upper signer identically.
private theorem selected_eq_full (plan : Plan) (make : Tree → ForsTree)
    (cert : Vector ByteArray 17 → Option Upper) :
    selectedForest plan make cert =
      (fullForest plan.forest make cert).map (encodeSelected plan) := by
  simp only [selectedForest, fullForest, Vector.map_ofFn, Option.map_map, Function.comp_def,
    encodeSelected, takePath, Vector.getElem_ofFn]

private def signWith (cache : RootCache) (xof : Xof) (m : Message) : Option ByteArray := do
  let plan ← select cache.selector cache.pk m
  selectedForest plan (makeTree cache xof plan.forest) (certify cache xof plan.forest)

/-- Same Standard signer, with just one transient FORS tree at a time. -/
def signOnDemand (key : ReferenceKey) (m : Message) : Option ByteArray :=
  signWith key.toRootCache key.xof m

theorem signOnDemand_eq_sign (key : ReferenceKey) (m : Message) :
    signOnDemand key m = sign key m := by
  unfold signOnDemand signWith sign
  apply Option.bind_congr
  intro plan _
  rw [selected_eq_full]
  unfold prepare
  cases fullForest plan.forest (makeTree key.toRootCache key.xof plan.forest)
    (certify key.toRootCache key.xof plan.forest) <;> rfl

-- Only the isolated operation has the cache and the first input. No call to
-- keygen, no seed reconstruction and no ReferenceKey in this signing path.
def signShared (cache : RootCache) (gate phone : SeedPart) (m : Message) :
    Option ByteArray :=
  signWith cache (sharedXof gate phone) m

theorem signShared_eq_sign (seed : Bytes 32) (phone : SeedPart) (m : Message) :
    signShared (keygen seed).toRootCache (maskSeed (packSeed seed) phone) phone m =
      sign (keygen seed) m := by
  unfold signShared
  rw [sharedXof_eq]
  exact signOnDemand_eq_sign (keygen seed) m

-- Verification derives the full 30-bit index from the signature; the
-- Standard signer's pruning policy must not restrict the public verifier.
private def recover (pk m sig : ByteArray) : Option ByteArray := do
  let p := chunk pk 0
  let d := digest pk m (chunk sig 0)
  let idx := index d
  let leaves := indices d
  let q := position idx 0
  let mut roots := ByteArray.empty
  let mut off := 20
  for c in List.finRange 17 do
    let i := (leaves c).val
    let hash := forsHash p q c.val
    let x := hash 0 i (sig.extract off (off+20))
    roots := roots ++ climb hash i x (sig.extract (off+20) (off+220))
    off := off+220
  let mut msg := th p (addr q 4) roots
  for l in [:3] do
    let pos := position idx l
    let leaf ← wotsRecover p pos msg (sig.extract off (off+804))
    let stop := off + 804 + height l * 20
    msg := climb (treeHash p pos) pos.leaf leaf (sig.extract (off+804) stop)
    off := stop
  guard (off == sig.size)
  return msg

def verify (pk m sig : ByteArray) : Bool :=
  pk.size == 40 && m.size == 40 && sig.size == signatureBytes &&
    recover pk m sig == some (chunk pk 1)

def nativeVerify : NativeVerify := fun pk m sig => verify (bytes pk) (bytes m) (bytes sig)

end TangemPQ.Sphincs
