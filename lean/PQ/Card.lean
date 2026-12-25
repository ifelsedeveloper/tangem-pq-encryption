import PQ.Sphincs

/-! Public-input secp256k1 verification model, not a card emulator.
    No private card key or signing routine. Affine arithmetic for readability. -/
namespace TangemPQ.Card
open OneAccount Sphincs

def domain (a : PublicAccount) : ByteArray :=
  "Tangem/FORS/v1".toUTF8 ++ be 32 a.chainId.toNat ++ be 20 a.sender.toNat ++ bytes a.pqKey

def digest (a : PublicAccount) (m : Message) : Bytes 32 :=
  fixed 32 (Sponge.keccak256 (domain a ++ bytes m))

private def p : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
private def n : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
private abbrev Point := Option (Nat × Nat)  -- none = infinity
private def generator : Point := some
  (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
   0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)

private def decode (key : Bytes 33) : Point := do
  let tag := (key 0).toNat
  guard (tag == 2 || tag == 3)
  let x := integer ((bytes key).extract 1 33)
  guard (x < p)
  let t := (x^3+7) % p
  let y := Nat.powMod t ((p+1)/4) p
  guard (y*y % p == t)
  let v := if y%2 == tag%2 then y else p-y
  guard (v < p)
  return (x,v)

private def sub (x y : Nat) := (x+p-y)%p

private def add : Point → Point → Point
  | none, b => b
  | a, none => a
  | some (x,y), some (u,v) =>
    if x == u && (y+v)%p == 0 then none else
    let (num,den) := if x == u then (3*x*x, 2*y) else (sub v y, sub u x)
    let slope := num * Nat.powMod den (p-2) p % p
    let a := sub (sub (slope*slope % p) x) u
    some (a, sub (slope * sub x a % p) y)

private def combination (u v : Nat) (q : Point) : Point := Id.run do
  let mut acc := none
  for i in [:256] do
    acc := add acc acc
    if u.testBit (255-i) then acc := add acc generator
    if v.testBit (255-i) then acc := add acc q
  return acc

-- SEC 1 §4.1.4. The SDK supplies raw r||s, not DER or a recovery byte.
def verify (key : Bytes 33) (d : Bytes 32) (reply : Reply) : Bool := Id.run do
  let some q := decode key | return false
  let b := bytes reply
  let r := integer (b.extract 0 32)
  let s := integer (b.extract 32 64)
  if r == 0 || r >= n || s == 0 || s >= n then return false
  let w := Nat.powMod s (n-2) n
  let some (x,_) := combination (integer (bytes d)*w % n) (r*w % n) (some q)
    | return false
  return x%n == r

def approved (a : Account) (m : Message) (reply : Reply) : Bool :=
  verify a.cardKey (digest a.toPublicAccount m) reply

end TangemPQ.Card
