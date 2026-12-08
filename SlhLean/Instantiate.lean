/-
  The SLH-DSA-SHA2-128s tweakable hashes as concrete instances, and the proof that the FORS
  verifier is an INSTANTIATION of the abstract framework, in the form of a theorem
  of the form `… := fors_verify_correct_addr (hsh := …) (mk := …) …` that COMPILES. If it
  compiles, the instantiation is proved; the only non-trivial obligation it discharges is the
  index bound `idx t < 2^a`, supplied by `Encoding.base2bFn_lt` (a real lemma, not prose).

  FIPS 205 §11.2.1: F/H/T_ℓ(PK.seed, ADRS, M) = Trunc_n(SHA-256(PK.seed ‖ toByte(0,64−n) ‖ ADRS_c ‖ M)).
-/
import SlhLean.Sha256
import SlhLean.MerkleAddr
import SlhLean.ForsAddr
import SlhLean.WotsVector
import SlhLean.Encoding

namespace SlhLean.Inst

open SlhLean SlhLean.Sha256 SlhLean.Addr SlhLean.Encoding

/-- big-endian `nbytes`-byte encoding of `v`. -/
def beA (nbytes v : Nat) : ByteArray :=
  ⟨((List.range nbytes).map (fun i => (v >>> ((nbytes - 1 - i) * 8)).toUInt8)).toArray⟩

/-- n = 16 zero bytes helper, and the 48-byte `toByte(0, 64−n)` pad for n = 16. -/
def pad48 : ByteArray := ⟨Array.replicate 48 (0 : UInt8)⟩

/-- F: one n-byte input (n = 16). -/
def slhF (pkSeed ad m : ByteArray) : ByteArray :=
  (SlhLean.Sha256.hash (pkSeed ++ pad48 ++ ad ++ m)).extract 0 16
/-- H: two n-byte inputs. -/
def slhH (pkSeed ad l r : ByteArray) : ByteArray :=
  (SlhLean.Sha256.hash (pkSeed ++ pad48 ++ ad ++ l ++ r)).extract 0 16
/-- T_ℓ: a many-value input. -/
def slhT (pkSeed ad m : ByteArray) : ByteArray :=
  (SlhLean.Sha256.hash (pkSeed ++ pad48 ++ ad ++ m)).extract 0 16

/-- **FORS verifier = instantiation of the framework, for SLH-DSA-SHA2-128s (a = 12).**
    The subject is `forsPkFromSig` — the exact function the executable (`test/ForsTest.lean`) runs.
    With the concrete `slhH` as node hash and the FORS indices read by the shared `base2bFn`, an
    HONEST signature (`hleaf`/`hauth`) verifies to the genuine FORS public key. The index bound
    `< 2^12` is discharged by `base2bFn_lt`; `hleaf`/`hauth` (the signature really is honest) are
    hypotheses — the differential test is what checks the C signature satisfies them. -/
theorem fors_128s_correct
    (pkSeed md : ByteArray)
    (compress : (Nat → ByteArray) → ByteArray)
    (mk : Nat → Nat → Nat → ByteArray) (leaf : Nat → Nat → ByteArray)
    (leafVal : Nat → ByteArray) (auth : Nat → Nat → ByteArray)
    (hleaf : ∀ t, leafVal t = node (slhH pkSeed) (mk t) (leaf t) 0 (base2bFn md 12 t))
    (hauth : ∀ t, auth t = fun j =>
      node (slhH pkSeed) (mk t) (leaf t) j (sibPos (base2bFn md 12 t / 2 ^ j))) :
    forsPkFromSig compress (slhH pkSeed) mk 12 (fun t => base2bFn md 12 t) leafVal auth
      = forsPkAddr compress (slhH pkSeed) mk leaf 12 :=
  forsPkFromSig_correct compress (slhH pkSeed) mk leaf 12
    (fun t => base2bFn md 12 t) leafVal auth (fun t => base2bFn_lt md 12 t) hleaf hauth

/-! ### WOTS+ layer. -/

/-- WOTS+ chain-node address (type WOTS_HASH = 0): layer ‖ tree ‖ 0 ‖ keypair ‖ chain ‖ hash(pos). -/
def wotsAdrs (layer tree keypair chainIdx hash : Nat) : ByteArray :=
  beA 1 layer ++ beA 8 tree ++ beA 1 0 ++ beA 4 keypair ++ beA 4 chainIdx ++ beA 4 hash
/-- WOTS+ pk-compression address (type WOTS_PK = 1): layer ‖ tree ‖ 1 ‖ keypair ‖ zero. -/
def wotsPkAdrs (layer tree keypair : Nat) : ByteArray :=
  beA 1 layer ++ beA 8 tree ++ beA 1 1 ++ beA 4 keypair ++ beA 8 0

/-- The per-chunk, per-ABSOLUTE-position hash: chunk `chainIdx`, chain position `pos`. -/
def wotsF (pkSeed : ByteArray) (layer tree keypair : Nat) : Nat → Nat → ByteArray → ByteArray :=
  fun chainIdx pos x => slhF pkSeed (wotsAdrs layer tree keypair chainIdx pos) x

/-- The WOTS+ message digits: `len1 = 32` data nibbles of `dataSrc`, then the `len2 = 3`
    checksum nibbles of `csumSrc` (both via the shared `base2bFn`, `b = lg_w = 4`). -/
def wotsMsg (dataSrc csumSrc : ByteArray) (j : Nat) : Nat :=
  if j < 32 then base2bFn dataSrc 4 j else base2bFn csumSrc 4 (j - 32)

theorem wotsMsg_le (dataSrc csumSrc : ByteArray) : ∀ j, wotsMsg dataSrc csumSrc j ≤ 16 - 1 := by
  intro j; unfold wotsMsg; split
  · exact base2bFn_le15 dataSrc j
  · exact base2bFn_le15 csumSrc (j - 32)

/-- **WOTS+ verifier = instantiation of the framework, for SLH-DSA-SHA2-128s (w = 16).**
    The subject is `wotsPkFromSig … sig …` — the exact function the executable (`test/WotsTest.lean`)
    runs on the handed signature `sig`. With the concrete per-position `wotsF` and the digits read
    by the shared `base2bFn`, an HONEST signature (`hsig`) verifies to the genuine WOTS+ public key
    (then compressing both sides with `T` preserves equality). Every digit `≤ 15` is discharged by
    `wotsMsg_le`; `hsig` (the signature is honest) is the test-backed hypothesis. -/
theorem wots_128s_correct
    (pkSeed : ByteArray) (layer tree keypair : Nat)
    (sk : Nat → ByteArray) (dataSrc csumSrc : ByteArray) (sig : Nat → ByteArray)
    (compress : (Nat → ByteArray) → ByteArray)
    (hsig : ∀ j, sig j = wotsSig (wotsF pkSeed layer tree keypair) sk (wotsMsg dataSrc csumSrc) j) :
    compress (wotsPkFromSig (wotsF pkSeed layer tree keypair) sig (wotsMsg dataSrc csumSrc) 16)
      = compress (wotsPk (wotsF pkSeed layer tree keypair) sk 16) :=
  congrArg compress
    (wots_vector_correct_sig (wotsF pkSeed layer tree keypair) sk 16
      (wotsMsg dataSrc csumSrc) sig (wotsMsg_le dataSrc csumSrc) hsig)

end SlhLean.Inst
