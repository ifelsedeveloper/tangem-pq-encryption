import Std

/-!
Joint is the proposed protocol. Split and Hybrid are comparison models.
Messages are typed values, not ABI encodings. `Scheme` assumes only correctness;
it does not assume that verification implies a particular device was present.
-/
namespace TangemPQ

structure Operation where
  chainId : BitVec 256
  account : BitVec 160
  nonce : BitVec 256
  target : BitVec 160
  value : BitVec 256
  data : List UInt8

structure Scheme (M : Type) where
  SK : Type
  PK : Type
  Sig : Type
  Coins : Type
  publicKey : SK → PK
  sign : SK → M → Coins → Sig
  verify : PK → M → Sig → Bool
  correct : ∀ sk m r, verify (publicKey sk) m (sign sk m r) = true

namespace Joint

abbrev Secret := BitVec 256
abbrev Digest := BitVec 384
abbrev Request := Operation × Digest

variable (card : Scheme Request)

/-- Two separate domains. No injectivity or cryptographic hardness axiom. -/
structure Hashes where
  commit : Secret → Digest
  finish : Secret → Request → card.Sig → Digest

structure Account where
  cardKey : card.PK
  phoneId : Digest

/-- Private prover inputs. The card secret key is NOT one of them. -/
structure Witness where
  reply : card.Sig
  phone : Secret

variable (h : Hashes card)

def relation (acct : Account card) (op : Operation) (tag : Digest)
    (w : Witness card) : Prop :=
  let req := (op, acct.phoneId)
  h.commit w.phone = acct.phoneId ∧
  card.verify acct.cardKey req w.reply = true ∧
  h.finish w.phone req w.reply = tag

/-- Interface only. Completeness is not knowledge soundness or zero knowledge.
The verifier must bind the ENTIRE public statement (acct, op, tag). -/
structure ProofSystem where
  Proof : Type
  Coins : Type
  prove : Account card → Operation → Digest → Witness card → Coins → Proof
  check : Account card → Operation → Digest → Proof → Bool
  complete : ∀ acct op tag w r, relation card h acct op tag w →
    check acct op tag (prove acct op tag w r) = true

variable (zk : ProofSystem card h)

structure Signature where
  tag : Digest
  proof : zk.Proof

/-- The phone gets a response, never a card key or a reusable card share. -/
def assemble (acct : Account card) (op : Operation) (a : card.Sig)
    (x : Secret) (r : zk.Coins) : Signature card h zk :=
  let t := h.finish x (op, acct.phoneId) a
  ⟨t, zk.prove acct op t ⟨a, x⟩ r⟩

def verify (acct : Account card) (op : Operation) (s : Signature card h zk) : Bool :=
  zk.check acct op s.tag s.proof

theorem correct (k : card.SK) (x : Secret) (op : Operation)
    (rc : card.Coins) (r : zk.Coins) :
    let acct : Account card := ⟨card.publicKey k, h.commit x⟩
    let a := card.sign k (op, acct.phoneId) rc
    verify card h zk acct op (assemble card h zk acct op a x r) = true := by
  intro acct a
  exact zk.complete acct op _ ⟨a, x⟩ r ⟨rfl, card.correct _ _ _, rfl⟩

/-- Exact limit of caching a reply: even with the phone secret and a free
choice of tag, it witnesses only requests for which the card check passes. -/
theorem usable_reply_iff (acct : Account card) (op : Operation)
    (a : card.Sig) (x : Secret) (registered : h.commit x = acct.phoneId) :
    (∃ t, relation card h acct op t ⟨a, x⟩) ↔
      card.verify acct.cardKey (op, acct.phoneId) a = true := by
  exact ⟨fun ⟨_, hw⟩ => hw.2.1, fun ha => ⟨_, registered, ha, rfl⟩⟩

/-- Conditional reduction on the output of a successful knowledge extractor.
`check = true` alone does NOT give a witness to the verifier. -/
theorem fresh_witness (acct : Account card) (op : Operation) (t : Digest)
    (w : Witness card) (history : List Request)
    (extracted : relation card h acct op t w)
    (fresh : (op, acct.phoneId) ∉ history) :
    h.commit w.phone = acct.phoneId ∧
    (card.verify acct.cardKey (op, acct.phoneId) w.reply = true ∧
      (op, acct.phoneId) ∉ history) :=
  ⟨extracted.1, extracted.2.1, fresh⟩

/-- The account, not the prover, supplies the expected nonce. -/
def acceptAt (acct : Account card) (next : Nat) (op : Operation)
    (s : Signature card h zk) : Bool :=
  (op.nonce.toNat == next) && verify card h zk acct op s

theorem no_replay_after_increment (acct : Account card) (next : Nat)
    (op : Operation) (s s' : Signature card h zk)
    (accepted : acceptAt card h zk acct next op s = true) :
    acceptAt card h zk acct (next + 1) op s' = false := by
  have hn : op.nonce.toNat = next := by
    simp [acceptAt] at accepted
    exact accepted.1
  simp [acceptAt, hn]

end Joint

namespace Split

abbrev Share := BitVec 256

/-- Both inputs are private, per-account shares. Neither is a public tx signature. -/
def seed (phone card : Share) : Share := phone ^^^ card

-- For either fixed share, every seed has exactly one matching other share.
-- Hence an independent uniform missing share gives a uniform seed.
theorem card_share_iff (phone card s : Share) :
    seed phone card = s ↔ card = phone ^^^ s := by
  unfold seed
  bv_decide

theorem phone_share_iff (phone card s : Share) :
    seed phone card = s ↔ phone = s ^^^ card := by
  unfold seed
  bv_decide

-- The card input must be reproducible. A changing transaction signature
-- cannot be used directly as the second share of a stable seed.
theorem stable_seed_iff (phone a b : Share) :
    seed phone a = seed phone b ↔ a = b := by
  rw [card_share_iff, ← (card_share_iff phone b (seed phone b)).mp rfl]

variable (pq : Scheme Operation) (keyGen : Share → pq.SK)

def sign (phone card : Share) (op : Operation) (r : pq.Coins) : pq.Sig :=
  pq.sign (keyGen (seed phone card)) op r

theorem correct (phone card : Share) (op : Operation) (r : pq.Coins) :
    pq.verify (pq.publicKey (keyGen (seed phone card))) op
      (sign pq keyGen phone card op r) = true :=
  pq.correct _ _ _

/-- Even for randomized signing, the two signers agree as functions of ALL
future operations and coins. No test of the resulting signature distinguishes
reconstruction on each tap from retaining the reconstructed key. -/
theorem same_signer_after_reconstruction (phone card : Share) :
    ∃ cached : pq.SK, sign pq keyGen phone card = pq.sign cached :=
  ⟨keyGen (seed phone card), rfl⟩

end Split

namespace Hybrid

variable (card : Scheme Operation) (pq : Scheme (Operation × card.Sig))

/-- A single account-level envelope, not a single standard PQ signature. -/
structure Envelope where
  cardSig : card.Sig
  pqSig : pq.Sig

def sign (c : card.SK) (p : pq.SK) (op : Operation)
    (rc : card.Coins) (rp : pq.Coins) : Envelope card pq :=
  let a := card.sign c op rc
  ⟨a, pq.sign p (op, a) rp⟩

def verify (ck : card.PK) (pk : pq.PK) (op : Operation)
    (e : Envelope card pq) : Bool :=
  card.verify ck op e.cardSig && pq.verify pk (op, e.cardSig) e.pqSig

theorem correct (c : card.SK) (p : pq.SK) (op : Operation)
    (rc : card.Coins) (rp : pq.Coins) :
    verify card pq (card.publicKey c) (pq.publicKey p) op
      (sign card pq c p op rc rp) = true := by
  simp [verify, sign, card.correct, pq.correct]

theorem verify_iff (ck : card.PK) (pk : pq.PK) (op : Operation)
    (e : Envelope card pq) :
    verify card pq ck pk op e = true ↔
      card.verify ck op e.cardSig = true ∧
      pq.verify pk (op, e.cardSig) e.pqSig = true := by
  simp [verify]

/-- Transcript-level event, not a claim about its probability. -/
def FreshValid {M : Type} (s : Scheme M) (key : s.PK) (history : List M)
    (m : M) (sig : s.Sig) : Prop :=
  s.verify key m sig = true ∧ m ∉ history

-- Each implication uses only the corresponding signer's history.
theorem card_projection (ck : card.PK) (pk : pq.PK) (op : Operation)
    (e : Envelope card pq) (history : List Operation)
    (accepted : verify card pq ck pk op e = true) (fresh : op ∉ history) :
    FreshValid card ck history op e.cardSig :=
  ⟨((verify_iff card pq ck pk op e).mp accepted).1, fresh⟩

theorem pq_projection (ck : card.PK) (pk : pq.PK) (op : Operation)
    (e : Envelope card pq) (history : List (Operation × card.Sig))
    (accepted : verify card pq ck pk op e = true)
    (fresh : (op, e.cardSig) ∉ history) :
    FreshValid pq pk history (op, e.cardSig) e.pqSig :=
  ⟨((verify_iff card pq ck pk op e).mp accepted).2, fresh⟩

/-- A new account nonce makes the PQ message fresh, regardless of the card
signature and even if the classical signer is no longer trusted. -/
theorem new_nonce_projection (ck : card.PK) (pk : pq.PK) (op : Operation)
    (e : Envelope card pq) (history : List (Operation × card.Sig))
    (accepted : verify card pq ck pk op e = true)
    (unused : ∀ m ∈ history, m.1.chainId = op.chainId →
      m.1.account = op.account → m.1.nonce ≠ op.nonce) :
    FreshValid pq pk history (op, e.cardSig) e.pqSig := by
  apply pq_projection card pq ck pk op e history accepted
  intro h
  exact unused (op, e.cardSig) h rfl rfl rfl

end Hybrid
end TangemPQ
