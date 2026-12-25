import PQ.Isolated
import PQ.Recovery

open TangemPQ TangemPQ.Sphincs TangemPQ.Sponge TangemPQ.OneAccount

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAILED: {label}")
  IO.println s!"ok: {label}"

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

-- A stateful card declines the first request. The app branches on both
-- interfaces, including on an old approval submitted for a different message.
private def isolatedTests (gate : Demand.Gate) (phone : Demand.PhoneShare)
    (key : ReferenceKey) (m1 m2 : Message) (a1 a2 : Reply) (s1 s2 : ByteArray) : IO Unit := do
  let d1 := Card.digest gate.account.toPublicAccount m1
  let d2 := Card.digest gate.account.toPublicAccount m2
  let card : Isolated.CardAPI Nat := fun n d =>
    if n == 1 && bytes d == bytes d1 then (2, some a1)
    else if n == 2 && bytes d == bytes d2 then (3, some a2)
    else (n+1, none)
  let app : Isolated.App := fun a x =>
    let first := Card.digest a.toPublicAccount m1
    .card first fun denied =>
    .gate ⟨m1, some x, denied⟩ fun bad =>
    if bad.isSome then .finish m1 .empty else
    .card first fun reply =>
    .gate ⟨m1, some x, reply⟩ fun answer =>
    if answer.isNone then .finish m1 .empty else
    .gate ⟨m2, some x, reply⟩ fun stale =>
    if stale.isSome then .finish m2 .empty else
    .card (Card.digest a.toPublicAccount m2) fun fresh =>
    .gate ⟨m2, some x, fresh⟩ fun result => .finish m2 (result.getD .empty)
  let program := app gate.account phone
  let v := Isolated.play Isolated.realStep card gate 0 program
  let model := Isolated.simulateApp gate.account phone (sign key) card 0 app
  check "isolated: adaptive requests include refusals and a stale reply"
    (v.replies == [none, some s1, none, some s2] && v.replies == model.replies)
  let log := fun (t : Isolated.View) => t.issued.map fun (d, r) => (bytes d, bytes r)
  check "isolated: only actual raw card replies are logged"
    (log v == [(bytes d1, bytes a1), (bytes d2, bytes a2)] && log v == log model)
  check "isolated: only the two authorized messages reach the reference signer"
    ((Isolated.schedule gate.account phone 0 model.calls).map bytes == [bytes m1, bytes m2])
  check "isolated: both runs finish with the same verified Standard signature"
    (bytes v.target == bytes m2 && bytes v.target == bytes model.target &&
      v.signature == model.signature && verify (bytes key.pk) (bytes m2) v.signature)
  let absent : Isolated.CardAPI Unit := fun _ _ => ((), none)
  let noCard := Isolated.play Isolated.realStep absent gate () program
  let publicRun := Isolated.offline program
  check "isolated: no card responses reproduce the public refusal branch"
    (noCard.issued.isEmpty && noCard.replies == [none, none] &&
      noCard.replies == publicRun.replies && bytes noCard.target == bytes publicRun.target &&
      noCard.signature == publicRun.signature && noCard.signature.isEmpty)

-- Public software fixtures. The 32-byte value here models a protected card
-- input. No live NFC card or ordinary app-visible reply supplies this input.
private def recoveryTests (binding : Demand.Binding) (m : Message) (x : Demand.PhoneShare) :
    IO Unit := do
  let p : Recovery.Profile := ⟨binding, 3⟩
  let material : Recovery.Material :=
    0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f
  -- Independently computed with @noble/hashes kmac256.
  let seed := Recovery.derive p material
  check "recovery: dedicated card KDF matches independent vector"
    (seed == 0xbac51650f769cb4c6e94b31691ac236a541af958c26527745e85d79d2c29af45)
  let other : Recovery.Profile := {p with binding := {binding with chainId := 2}}
  check "recovery: separate network and account index"
    (seed != Recovery.derive other material && seed != Recovery.derive {p with keyIndex := 4} material)
  let [first, backup] := Recovery.provision p material .two
    | throw (IO.userError "Expected two card reserves")
  check "recovery: no zero or oversized reservation"
    ((Recovery.activate first x 0).isNone && (Recovery.activate backup x (backup.left+1)).isNone)
  let some (a, old) := Recovery.activate first x 2
    | throw (IO.userError "First activation failed")
  let reply := fixed 64 (be 64 0x29d6779e9af1523b2a63683a5d2a39d1a4d2bfd4c405be7190cc8d69b342c5b97f3a3ef2cea67afae602d0acea38564fa9939f2086c00193e7ec5bc53ffa70bc)
  let (old, sig) := Demand.request old m (some x) (some reply)
  -- Replacement phone receives only the backup card and a fresh local share.
  let y : Demand.PhoneShare :=
    0x211c4f7466a8a74e70fd43909c23c817fa9b6814703ea3e6e3dda4ec4d092a59
  let some (b, restored) := Recovery.activate backup y 3
    | throw (IO.userError "Backup activation failed")
  let pk := bytes restored.account.pqKey
  check "recovery: same pinned PK after phone loss"
    (pk == bytes old.account.pqKey &&
      pk == be 40 0xf44b86b9251bd427dc803a9bce5da128568c8acfcd3d3be5dadbf4506bbcd2a88e45f632d9174fa2 &&
      !Recovery.matchesKey backup.pk (fixed 40 (flipByte pk 39)))
  let (restored, wrong) := Demand.request restored m (some x) (some reply)
  let (restored, missing) := Demand.request restored m (some y) none
  check "recovery: old share and missing card reply both refused" (wrong.isNone && missing.isNone)
  let (restored, again) := Demand.request restored m (some y) (some reply)
  let some original := sig | throw (IO.userError "No original signature")
  check "recovery: identical verified 6772 bytes with a fresh phone share"
    (again == some original && original.size == 6772 && verify pk (bytes m) original)
  let (old, last) := Demand.request old m (some x) (some reply)
  check "recovery: both installations together consume exactly the two reservations"
    (last == some original && old.used == Demand.limit && restored.used == Demand.limit &&
      a.left + b.left + 5 == Demand.limit &&
      (Demand.request restored m (some y) (some reply)).2.isNone &&
      (Demand.request old m (some x) (some reply)).2.isNone)

-- No message is used at registration. The card fixtures below were generated
-- with noble/secp256k1 using a disposable test scalar of 32 repeated 0x5a bytes.
private def demandTests (key : ReferenceKey) (m1 m2 : Message) (sig1 : ByteArray) :
    IO Unit := do
  let binding : Demand.Binding := {
    chainId := 1
    sender := 0x1111111111111111111111111111111111111111
    cardKey := fixed 33 (be 33 0x029c5530e4385ebc41cdaf8257edf9a2baaf8506a4099103211e6ed7382103ed67)
  }
  let seed : Demand.Seed :=
    0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f
  let phone : Demand.PhoneShare :=
    0xa622ce4bd1dd827eca7ce7198404bcf17349fae14d4cf6ad8d53927a4015c091
  -- Exercise the independent, general-purpose SHAKE implementation at rate
  -- boundaries and at the actual WOTS and FORS output lengths.
  let header := bytes (n := 42) (fun i => (i.val*13+1).toUInt8)
  let secret := packSeed (Demand.seedBytes seed)
  let share := packSeed (Demand.seedBytes phone)
  let gatePart := maskSeed secret share
  for n in [0, 1, 135, 136, 137, 200, 800, 20480] do
    let expected := shake256 (header ++ bytes (Demand.seedBytes seed)) n
    check s!"two-input SHAKE256 matches ordinary SHAKE256, {n} bytes"
      (seedXof secret header n == expected && sharedXof gatePart share header n == expected)
  let gate := Demand.enroll binding seed phone
  check "registered Standard PK" (bytes gate.account.pqKey == bytes key.pk && gate.used == 0)
  let a1 := fixed 64 (be 64 0x971f47bc560e5e1931b37633a1bd2b709c807cf8313681bddd837d7fbd650d43214f7968b01c985f92b5adabb68350ed87b28f045edf6afd47d6c23ba85ef9a4)
  let a2 := fixed 64 (be 64 0x0def0f6409675126a3e2acd0e6cdff3d68799f793f056ba35cd3e4e392a660105ca82b0dadb2aba175fab748df2834730405d9736331b5e4b0e821085bc3c0a2)
  let some p1 := select key.selector key.pk m1 | throw (IO.userError "No plan 1")
  let some p2 := select key.selector key.pk m2 | throw (IO.userError "No plan 2")
  check "two distinct forests, no preselection at enrollment"
    (p1.forest.val == 658224 && p2.forest.val == 585803)
  let (g1, r1) := Demand.request gate m1 (some phone) (some a1)
  check "on demand: first signature equals Standard vector" (r1 == some sig1)
  let (g2, noPhone) := Demand.request g1 m2 none (some a2)
  check "on demand: no phone" noPhone.isNone
  let (g3, wrongPhone) := Demand.request g2 m2 (some (phone ^^^ 1)) (some a2)
  check "on demand: wrong phone share" wrongPhone.isNone
  let (g4, noCard) := Demand.request g3 m2 (some phone) none
  check "on demand: no card" noCard.isNone
  let (g5, wrongCard) := Demand.request g4 m2 (some phone) (some a1)
  check "on demand: old reply for new message" wrongCard.isNone
  let (g6, r2) := Demand.request g5 m2 (some phone) (some a2)
  let some sig2 := sign key m2 | throw (IO.userError "Reference signing failed")
  check "on demand: second forest matches Sign and Verify"
    (r2 == some sig2 && verify (bytes key.pk) (bytes m2) sig2)
  -- Digest of the second signature from the original full-forest implementation.
  check "second signature reference digest"
    (shake256 sig2 32 == be 32 0xa4d1392161bf8bba27af19367b850cf92471643d7d3c6fa1ccc87853720e4132)
  let (g7, repeated) := Demand.request g6 m1 (some phone) (some a1)
  check "on demand: failed and repeated requests all charged"
    (repeated == some sig1 && g7.used == 7)
  let calls : List TangemPQ.Authorization.Call := [
    ⟨m1, some phone, some a1⟩, ⟨m2, none, some a2⟩, ⟨m2, some (phone ^^^ 1), some a2⟩,
    ⟨m2, some phone, none⟩, ⟨m2, some phone, some a1⟩,
    ⟨m2, some phone, some a2⟩, ⟨m1, some phone, some a1⟩]
  let sim := TangemPQ.Authorization.simulate gate.account phone (sign key) gate.used calls
  check "the seven observed gate answers match the isolated oracle model"
    (sim.replies == [r1, noPhone, wrongPhone, noCard, wrongCard, r2, repeated])
  check "the reference signer receives only authorized messages, including repeats"
    (sim.signed.map bytes == [bytes m1, bytes m2, bytes m1])
  isolatedTests gate phone key m1 m2 a1 a2 sig1 sig2
  recoveryTests binding m1 phone
  let mut last := g7
  for _ in [g7.used:Demand.limit-1] do
    last := (Demand.request last m1 none none).1
  let (full, finalSig) := Demand.request last m2 (some phone) (some a2)
  let (stillFull, denied) := Demand.request full m2 (some phone) (some a2)
  check "on demand: last allowed request succeeds, then closed"
    (finalSig == some sig2 && full.used == Demand.limit &&
     stillFull.used == Demand.limit && denied.isNone)

def main : IO Unit := do
  check "Keccak-256 empty" (keccak256 .empty ==
    be 32 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470)
  check "SHAKE256 empty" (shake256 .empty 32 ==
    be 32 0x46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f)
  -- NIST KMAC256 sample #4.
  let k := bytes (n := 32) (fun i => (0x40+i.val).toUInt8)
  check "KMAC256" (kmac256 k (be 4 0x00010203) "My Tagged Application".toUTF8 64 ==
    be 64 0x20c570c31346f703c9ac36c61c03cb64c3970d0cfc787e9b79599d273a68d2f7f69d4cc3de9d104a351689f27cf6f5951f0103f33f4f24871024d9c27773a8dd)
  -- Public vectors from leansphincs 0.2.0, tests/vectors.rs (Standard).
  let key := keygen (fun i => (0x80+i.val).toUInt8)
  let msg : Message := fun i => (0xa0+i.val).toUInt8
  let pk := bytes key.pk
  check "Standard public key" (pk ==
    be 40 0x4b63438300850703518aa350eae47e8f786ec3f6759fa3bee2fadfab29a18c6a067d5ec9a48c4e48)
  let some sig := sign key msg | throw (IO.userError "Signing failed")
  check "Standard signature (SHAKE256 of all 6772 reference bytes)"
    (sig.size == 6772 && shake256 sig 32 ==
      be 32 0x61d35520260ceebe5bd63bc42d7e5f820aa269dfff1015b1d84350132e9478d5)
  let m := bytes msg
  check "native Verify" (verify pk m sig)
  check "reject changed message or PK" (!verify pk (flipByte m 0) sig && !verify (flipByte pk 39) m sig)
  check "reject truncated or extended signature"
    (!verify pk m (sig.extract 0 6771) && !verify pk m (sig.push 0))
  for i in [0, 20, 40, 3760, 4664, 5568, 6771] do
    check s!"reject changed byte {i}" (!verify pk m (flipByte sig i))
  let m2 := fixed 40 (be 40 0x6bc9)
  let some plan := select key.selector key.pk m2 | throw (IO.userError "No plan")
  check "randomizer carry" (plan.randomizer.toNat == 0x433b7409dd40fb6d951bd3dc7053af50a88e01ab)

  -- Disposable software fixture from noble/curves; no real card data.
  let account : Account := {
    chainId := 1
    sender := 0x1111111111111111111111111111111111111111
    pqKey := key.pk
    cardKey := fixed 33 (be 33 0x033dc3ec35c18a9f3a7a4c9a15c88f97fec7567d82abcd91e902ec6f022b614d2e)
  }
  let reply := fixed 64 (be 64 0x1d103ad281954d7b2ca6c33cedc82736712d376631f5f2089ff1fdbab45efa773aa0e4f2103617b2c22aec2a74ad99a32bfacc9b89cc27220874c320de9297a3)
  check "card digest matches viem"
    (bytes (Card.digest account.toPublicAccount msg) ==
      be 32 0xf7d7a8d1eaebf3e838beb3e8588f936eb884ba31e38610ca53dfdc9ad56f6c5a)
  let w : Witness.Ideal := ⟨account, key.selector, fixed 32 k⟩
  let some chosen := select key.selector key.pk msg | throw (IO.userError "No selection")
  let some d := prepare key chosen.forest | throw (IO.userError "No forest")
  let share := Witness.setup w d
  let some g := Witness.issue w msg reply | throw (IO.userError "ECDSA approval failed")
  check "card + phone: same 6772 bytes as Sign"
    (Witness.finish key.pk msg share (some g) == some sig)
  let slot := chosen.slot 0
  check "wrong leaf rejected"
    (Witness.eval g {slot with leaf := slot.leaf + 1}).isNone
  check "wrong forest rejected"
    (Witness.assemble {share with forest := share.forest + 1} g).isNone
  let wrong := share.masked.set 0 ((share.masked.get 0).set slot.leaf
    (((share.masked.get 0).get slot.leaf) ^^^ 1))
  check "changed phone contribution rejected by Verify"
    (Witness.finish key.pk msg {share with masked := wrong} (some g)).isNone
  check "no grant, no signature" (Witness.finish key.pk msg share none).isNone
  check "changed reply rejected" (Witness.issue w msg (fixed 64 (flipByte (bytes reply) 0))).isNone
  check "different message rejected" (Witness.issue w m2 reply).isNone
  let other := {account with chainId := 2}
  check "different network rejected" (Witness.issue {w with account := other} msg reply).isNone
  demandTests key msg m2 sig
