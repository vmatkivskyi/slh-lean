/-
  Sanity for lemma B / theorem A on toy parameters: the model signer really produces a signature
  that the REAL verifier core accepts, and a changed message is rejected. Toy set (consistent with
  `Valid`): n 16, h 4, d 2, h′ 2, a 2, k 2, lg_w 4, m 3 — two hypertree layers of height 2.
  Secrets are arbitrary deterministic bytes (the PRF is not modelled).
-/
import SlhLean.VerifyCorrect

open SlhLean SlhLean.Verify SlhLean.VerifyCorrect SlhLean.Inst

def toy : Params := { n := 16, h := 4, d := 2, hp := 2, a := 2, k := 2, lgw := 4, m := 3 }
theorem toy_valid : toy.Valid := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

def sec (tag a b c e : Nat) : ByteArray := beA 16 (tag * 1000003 + a * 10007 + b * 101 + c * 7 + e)
def fskT : Nat → Nat → Nat → Nat → ByteArray := sec 1
def wskT : Nat → Nat → Nat → Nat → ByteArray := sec 2
def seedT : ByteArray := beA 16 0x5eed
def rootT : ByteArray := modelRoot toy sha256H seedT wskT
def msgT : ByteArray := "abc".toUTF8
def RT : ByteArray := beA 16 0xabcdef

def sigT : Fields := modelSign toy sha256H seedT rootT msgT RT fskT wskT

/- Compiled (`lake exe modelsigntest`), not `#eval`: the model signer is deliberately naive (it
    recomputes the layer message for every WOTS element), far too slow for the interpreter. -/
/-- Serialize fields in the FIPS 205 layout (`R ‖ SIG_FORS ‖ SIG_HT`), test-side. `parseSig` stays the
    only offset logic in the library; if this disagrees with it, the byte test below fails. -/
def serialize (P : Params) (F : Fields) : ByteArray :=
  let fors := concatUpTo (fun t => F.forsSk t ++ concatUpTo (fun j => F.forsAuth t j) P.a) P.k
  let ht := concatUpTo (fun j => concatUpTo (fun i => F.wotsSig j i) P.len
                                 ++ concatUpTo (fun z => F.xmssAuth j z) P.hp) P.d
  F.R ++ fors ++ ht

def sigBytesT : ByteArray := serialize toy sigT
def pkT : ByteArray := seedT ++ rootT

/-- `parseSig (serialize F)` agrees with `F` on every in-range index. -/
def roundTrip (P : Params) (F : Fields) (b : ByteArray) : Bool :=
  match parseSig P b with
  | none => false
  | some G =>
    G.R == F.R &&
    (List.range P.k).all (fun t => G.forsSk t == F.forsSk t &&
      (List.range P.a).all (fun j => G.forsAuth t j == F.forsAuth t j)) &&
    (List.range P.d).all (fun j =>
      (List.range P.len).all (fun i => G.wotsSig j i == F.wotsSig j i) &&
      (List.range P.hp).all (fun z => G.xmssAuth j z == F.xmssAuth j z))

def flipAt (b : ByteArray) (i : Nat) : ByteArray := if i < b.size then b.set! i (b.get! i ^^^ 1) else b

def main : IO Unit := do
  let ok := verifyCore toy sha256H seedT rootT msgT sigT
  let badMsg := verifyCore toy sha256H seedT rootT "abd".toUTF8 sigT
  let badR := verifyCore toy sha256H seedT rootT msgT { sigT with R := beA 16 0xabcdee }
  let badRoot := verifyCore toy sha256H seedT (beA 16 1) msgT sigT
  let many := (List.range 8).all fun i =>
    let m := ("msg-" ++ toString i).toUTF8
    let r := beA 16 (777 + i)
    verifyCore toy sha256H seedT rootT m (modelSign toy sha256H seedT rootT m r fskT wskT)
  IO.println s!"model signature accepted: {ok} (expect true)"
  IO.println s!"changed message: {badMsg} (expect false)"
  IO.println s!"changed R: {badR} (expect false)"
  IO.println s!"wrong PK.root: {badRoot} (expect false)"
  IO.println s!"8 messages x R values accepted: {many} (expect true)"
  -- BYTES: the serialized model signature through the full verifier (`verifyInternal`)
  let sizeOk := sigBytesT.size == toy.sigBytes
  let rt := roundTrip toy sigT sigBytesT
  let bytesOk := verifyInternal toy sha256H pkT msgT sigBytesT
  let mutAll := (List.range sigBytesT.size).all fun p => !(verifyInternal toy sha256H pkT msgT (flipAt sigBytesT p))
  let shortRej := !(verifyInternal toy sha256H pkT msgT (sigBytesT.extract 0 (sigBytesT.size - 1)))
  IO.println s!"serialized size {sigBytesT.size} = sigBytes {toy.sigBytes}: {sizeOk}"
  IO.println s!"parseSig (serialize F) agrees with F on all in-range indices: {rt}"
  IO.println s!"verifyInternal accepts the serialized model signature: {bytesOk} (expect true)"
  IO.println s!"one bit (bit 0) flipped in each of the {sigBytesT.size} signature bytes, each rejected: {mutAll}"
  IO.println s!"one byte short rejected: {shortRej}"
  let pass := ok && !badMsg && !badR && !badRoot && many && sizeOk && rt && bytesOk && mutAll && shortRej
  IO.println (if pass then "modelsigntest: PASS" else "modelsigntest: FAIL")
  if !pass then IO.Process.exit 1
