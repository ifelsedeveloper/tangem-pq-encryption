import PQ.Demand

/-! Test-only pipe to the TypeScript adapter, with the public test-vector seed.
    Never pass real device data. Both inputs are visible to this process. -/
open TangemPQ TangemPQ.OneAccount TangemPQ.Sphincs

private def readFrame (s : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut result := ByteArray.empty
  for _ in [:n] do
    let chunk ← s.read (n-result.size).toUSize
    if chunk.isEmpty || chunk.size + result.size == n then return result ++ chunk
    result := result ++ chunk
  return result

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  if args == ["verify"] then
    let frame ← readFrame input (80 + signatureBytes)
    let ok := frame.size == 80 + signatureBytes &&
      verify (frame.extract 0 40) (frame.extract 40 80) (frame.extract 80 frame.size)
    output.write (be 1 (if ok then 1 else 0))
    return
  unless args == ["fixture"] do throw (IO.userError "Test fixture mode required")
  let header ← readFrame input 65
  unless header.size == 65 do throw (IO.userError "Incomplete enrollment")
  let binding : Demand.Binding := {
    chainId := 1
    sender := 0x1111111111111111111111111111111111111111
    cardKey := fixed 33 (header.extract 0 33)
  }
  let mut gate := Demand.enroll binding
    0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f
    (BitVec.ofNat 256 (integer (header.extract 33 65)))
  output.write (bytes gate.account.pqKey)
  output.flush
  for _ in [:Demand.limit] do
    let frame ← readFrame input 136
    if frame.isEmpty then return
    unless frame.size == 136 do throw (IO.userError "Incomplete fixture request")
    let (next, answer) := Demand.request gate (fixed 40 (frame.extract 0 40))
      (some (BitVec.ofNat 256 (integer (frame.extract 40 72))))
      (some (fixed 64 (frame.extract 72 136)))
    gate := next
    match answer with
    | none => output.write (be 1 0)
    | some sig => output.write ((be 1 1) ++ sig)
    output.flush
