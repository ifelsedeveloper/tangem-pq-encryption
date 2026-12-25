import Std

/-! Executable Keccak-f[1600] model. Lane bytes are little-endian; the
    leanSPHINCS address and integer encodings are separately big-endian. -/
namespace TangemPQ.Sponge

private structure Row where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  deriving Inhabited

private structure State where
  r0 : Row
  r1 : Row
  r2 : Row
  r3 : Row
  r4 : Row
  deriving Inhabited

-- All rotation distances below lie in 1..63, so the two shifted parts
-- have disjoint support. Handle the identity rotation separately.
@[inline] private def rot (x n : UInt64) :=
  if n % 64 == 0 then x else (x <<< n) ^^^ (x >>> (64 - n))

@[inline] private def add (x y : Row) : Row :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d, x.e ^^^ y.e⟩

@[inline] private def chi (a b c d e : UInt64) (rc : UInt64 := 0) : Row :=
  ⟨a ^^^ ((~~~b) &&& c) ^^^ rc, b ^^^ ((~~~c) &&& d), c ^^^ ((~~~d) &&& e),
   d ^^^ ((~~~e) &&& a), e ^^^ ((~~~a) &&& b)⟩

private def linear (s : State) : State :=
  let c := add (add s.r0 s.r1) (add (add s.r2 s.r3) s.r4)
  let delta : Row := ⟨c.e ^^^ rot c.b 1, c.a ^^^ rot c.c 1, c.b ^^^ rot c.d 1,
    c.c ^^^ rot c.e 1, c.d ^^^ rot c.a 1⟩
  let u := add s.r0 delta
  let v := add s.r1 delta
  let w := add s.r2 delta
  let x := add s.r3 delta
  let y := add s.r4 delta
  -- ρ and π route lane (x,y) to (y,2x+3y mod 5). ι affects lane (0,0).
  ⟨⟨u.a, (rot v.b 44), (rot w.c 43), (rot x.d 21), (rot y.e 14)⟩,
   ⟨(rot u.d 28), (rot v.e 20), (rot w.a 3), (rot x.b 45), (rot y.c 61)⟩,
   ⟨(rot u.b 1), (rot v.c 6), (rot w.d 25), (rot x.e 8), (rot y.a 18)⟩,
   ⟨(rot u.e 27), (rot v.a 36), (rot w.b 10), (rot x.c 15), (rot y.d 56)⟩,
   ⟨(rot u.c 62), (rot v.d 55), (rot w.e 39), (rot x.a 41), (rot y.b 2)⟩⟩

private def finishRow (r : Row) (rc : UInt64 := 0) : Row :=
  chi r.a r.b r.c r.d r.e rc

private def round (s : State) (rc : UInt64) : State :=
  let t := linear s
  ⟨finishRow t.r0 rc, finishRow t.r1, finishRow t.r2, finishRow t.r3, finishRow t.r4⟩

private def constants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def permute (s : State) := constants.foldl round s

private def lane (input : ByteArray) (offset : Nat) : UInt64 := Id.run do
  let mut word : UInt64 := 0
  for j in [:8] do
    word := word ||| (input[offset+j]!.toUInt64 <<< (8*j).toUInt64)
  return word

private def injectBlock (s : State) (input : ByteArray) (offset : Nat) : State :=
  let row := fun i => Row.mk (lane input i) (lane input (i+8)) (lane input (i+16))
    (lane input (i+24)) (lane input (i+32))
  ⟨add s.r0 (row offset), add s.r1 (row (offset+40)), add s.r2 (row (offset+80)),
    add s.r3 ⟨lane input (offset+120), lane input (offset+128), 0, 0, 0⟩, s.r4⟩

private def squeeze (s : State) (output : ByteArray) (limit : Nat) : ByteArray := Id.run do
  let mut out := output
  for row in #[s.r0, s.r1, s.r2, s.r3] do
    for word in #[row.a, row.b, row.c, row.d, row.e] do
      for i in [:8] do
        if out.size == limit then return out
        out := out.push (word >>> (8*i).toUInt64).toUInt8
  return out

-- All three functions use a 136-byte rate and a 512-bit capacity.
private def sponge (input : ByteArray) (suffix : UInt8) (n : Nat) : ByteArray := Id.run do
  let blocks := input.size / 136 + 1
  let mut padded := input.push suffix
  for _ in [padded.size:blocks*136] do padded := padded.push 0
  let last := padded.size - 1
  padded := padded.set! last (padded[last]! ||| 0x80)
  let mut s : State := default
  for i in [:blocks] do s := permute (injectBlock s padded (i*136))
  let mut out := ByteArray.empty
  for i in [:(n+135)/136] do
    if i != 0 then s := permute s
    out := squeeze s out (min n ((i+1)*136))
  return out

def keccak256 (input : ByteArray) : ByteArray := sponge input 0x01 32
def shake256 (input : ByteArray) (length : Nat) : ByteArray := sponge input 0x1f length

-- SP 800-185: bytepad(encode_string(N) || encode_string(S),136), then
-- bytepad(encode_string(K),136) || X || right_encode(L).
private def encodeLen (n : Nat) (right : Bool := false) : ByteArray := Id.run do
  let width := n.log2 / 8 + 1
  let mut out := ByteArray.empty
  if !right then out := out.push width.toUInt8
  for i in [:width] do out := out.push (n >>> (8 * (width-1-i))).toUInt8
  if right then out := out.push width.toUInt8
  return out

private def bytepad (x : ByteArray) : ByteArray := Id.run do
  let mut out := encodeLen 136 ++ x
  for _ in [:(136 - out.size % 136) % 136] do out := out.push 0
  return out

def kmac256 (key input custom : ByteArray) (length : Nat) : ByteArray :=
  let framed := fun (x : ByteArray) => encodeLen (8*x.size) ++ x
  let header := bytepad (framed "KMAC".toUTF8 ++ framed custom)
  sponge (header ++ bytepad (framed key) ++ input ++ encodeLen (8*length) true) 0x04 length

/-! Functional model of a two-input SHAKE256 circuit for leanSPHINCS expansion.
    Only the requested output bytes need to be opened. Nonlinear products
    require BOTH inputs to the ideal operation. These local operations model
    their truth table, not a private MPC protocol or a side-channel defense. -/
private abbrev PairState := State × State

-- The two halves of (~b & c) are computed by distributing the products.
-- The constant (including iota) is injected in the first half only.
@[inline] private def first (a b c d : UInt64) :=
  a ^^^ ((~~~b) &&& c) ^^^ ((~~~b) &&& d)
@[inline] private def second (a b c d : UInt64) :=
  a ^^^ (b &&& c) ^^^ (b &&& d)

private def leftRow (x y : Row) (rc : UInt64 := 0) : Row :=
  ⟨first x.a x.b x.c y.c ^^^ rc, first x.b x.c x.d y.d,
   first x.c x.d x.e y.e, first x.d x.e x.a y.a, first x.e x.a x.b y.b⟩

private def rightRow (x y : Row) : Row :=
  ⟨second y.a y.b x.c y.c, second y.b y.c x.d y.d,
   second y.c y.d x.e y.e, second y.d y.e x.a y.a, second y.e y.a x.b y.b⟩

private def pairRound (s : PairState) (rc : UInt64) : PairState :=
  let x := linear s.1
  let y := linear s.2
  (⟨leftRow x.r0 y.r0 rc, leftRow x.r1 y.r1, leftRow x.r2 y.r2,
    leftRow x.r3 y.r3, leftRow x.r4 y.r4⟩,
   ⟨rightRow x.r0 y.r0, rightRow x.r1 y.r1, rightRow x.r2 y.r2,
    rightRow x.r3 y.r3, rightRow x.r4 y.r4⟩)

-- This projection is for proofs only. Neither signing nor squeezing calls it.
private def joint (s : PairState) : State :=
  ⟨add s.1.r0 s.2.r0, add s.1.r1 s.2.r1, add s.1.r2 s.2.r2,
   add s.1.r3 s.2.r3, add s.1.r4 s.2.r4⟩

private theorem rot_xor (a b k : UInt64) :
    rot (a ^^^ b) k = rot a k ^^^ rot b k := by
  unfold rot
  split
  · rfl
  · rw [UInt64.shiftLeft_xor, UInt64.shiftRight_xor]
    ac_rfl

attribute [local irreducible] rot

private theorem linear_pair (x y : State) :
    linear (joint (x, y)) = joint (linear x, linear y) := by
  simp only [linear, joint, add, rot_xor]
  congr 2 <;> ac_rfl

private theorem row_pair (x y : Row) (rc : UInt64) :
    add (leftRow x y rc) (rightRow x y) = finishRow (add x y) rc := by
  unfold finishRow leftRow rightRow add chi first second
  congr 1 <;> apply UInt64.toBitVec_inj.mp <;> apply BitVec.eq_of_getElem_eq <;>
    intro i hi <;> simp only [UInt64.toBitVec_xor, UInt64.toBitVec_not, UInt64.toBitVec_and,
      BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not] <;> grind

private theorem round_pair (s : PairState) (rc : UInt64) :
    joint (pairRound s rc) = round (joint s) rc := by
  rcases s with ⟨x, y⟩
  unfold round
  rw [linear_pair]
  simp only [pairRound, joint, row_pair]

private def permutePair (s : PairState) := constants.foldl pairRound s

private theorem permute_pair (s : PairState) :
    joint (permutePair s) = permute (joint s) := by
  have loop (cs : List UInt64) (t : PairState) :
      joint (cs.foldl pairRound t) = cs.foldl round (joint t) := by
    induction cs generalizing t with
    | nil => rfl
    | cons c cs ih => rw [List.foldl_cons, List.foldl_cons, ih, round_pair]
  unfold permutePair permute
  rw [← Array.foldl_toList, ← Array.foldl_toList, loop]

-- Never join the capacity lanes. Keep the two states separate between blocks.
private def ratePair (s : PairState) : State :=
  let x := s.1
  let y := s.2
  ⟨add x.r0 y.r0, add x.r1 y.r1, add x.r2 y.r2,
   ⟨x.r3.a ^^^ y.r3.a, x.r3.b ^^^ y.r3.b, 0, 0, 0⟩, default⟩

private def rate (s : State) : State :=
  ⟨s.r0, s.r1, s.r2, ⟨s.r3.a, s.r3.b, 0, 0, 0⟩, default⟩

private def stream {α : Type} (step : α → α) (view : α → State) (n : Nat) :
    Nat → α → ByteArray → ByteArray
  | 0, _, out => out
  | remaining+1, s, out =>
    let next := step s
    stream step view n remaining next (squeeze (view next) out (min n (out.size+136)))

private theorem stream_pair (n k : Nat) (s : PairState) (out : ByteArray) :
    stream permutePair ratePair n k s out = stream permute rate n k (joint s) out := by
  induction k generalizing s out with
  | zero => rfl
  | succ k ih =>
    have view (z : PairState) : ratePair z = rate (joint z) := rfl
    rw [stream, stream, ih, view, permute_pair]

-- leanSPHINCS expands exactly PK.seed[20] || address[22] || seed[32].
-- The suffix sits at byte 2 of row 1. The 8 unused bytes of this row are zero.
structure SeedPart where
  private mk ::
  private packed : Row

def packSeed (seed : Fin 32 → UInt8) : SeedPart :=
  let b := ByteArray.mk (#[0, 0] ++ Array.ofFn seed ++ Array.replicate 6 0)
  ⟨⟨lane b 0, lane b 8, lane b 16, lane b 24, lane b 32⟩⟩

def maskSeed (seed phone : SeedPart) : SeedPart :=
  ⟨add seed.packed phone.packed⟩

theorem maskSeed_iff (s p x : SeedPart) :
    maskSeed (maskSeed s p) x = s ↔ x = p := by
  have cancel (t : SeedPart) : maskSeed (maskSeed s t) t = s := by
    cases s
    simp [maskSeed, add, UInt64.xor_assoc]
  constructor
  · intro h
    have e := h.trans (cancel p).symm
    rcases x with ⟨⟨_, _, _, _, _⟩⟩
    rcases p with ⟨⟨_, _, _, _, _⟩⟩
    simpa [maskSeed, add, SeedPart.mk.injEq, Row.mk.injEq, UInt64.xor_right_inj] using e
  · intro h
    rw [h, cancel]

private def baseBlock (header : ByteArray) : State :=
  let b := header ++ ByteArray.mk (Array.replicate 32 0) ++
    ByteArray.mk #[0x1f] ++ ByteArray.mk (Array.replicate 60 0) ++ ByteArray.mk #[0x80]
  injectBlock default b 0

private def insertPart (s : State) (k : SeedPart) : State :=
  {s with r1 := add s.r1 k.packed}

private def secondPart (k : SeedPart) : State :=
  let z : Row := ⟨0, 0, 0, 0, 0⟩
  ⟨z, k.packed, z, z, z⟩

private theorem input_pair (s : State) (k p : SeedPart) :
    joint (insertPart s (maskSeed k p), secondPart p) = insertPart s k := by
  simp only [joint, insertPart, maskSeed, secondPart, add]
  congr 2 <;> simp [UInt64.xor_assoc]

/-- Ordinary single-block SHAKE256 specialized to a 42-byte public prefix. -/
def seedXof (seed : SeedPart) (header : ByteArray) (n : Nat) : ByteArray :=
  if header.size == 42 then
    stream permute rate n ((n+135)/136) (insertPart (baseBlock header) seed) .empty
  else .empty

/-- Two-input evaluation in the trusted simulator. No clear seed is constructed. -/
def sharedXof (gate phone : SeedPart) (header : ByteArray) (n : Nat) : ByteArray :=
  if header.size == 42 then
    stream permutePair ratePair n ((n+135)/136)
      (insertPart (baseBlock header) gate, secondPart phone) .empty
  else .empty

theorem sharedXof_eq (seed phone : SeedPart) :
    sharedXof (maskSeed seed phone) phone = seedXof seed := by
  funext header n
  simp only [sharedXof, seedXof, stream_pair, input_pair]

end TangemPQ.Sponge
