import SlhLean.Verify
import SlhLean.Hex
open SlhLean SlhLean.Verify

/- Compiled vector runner: reads a file of SLH-DSA sigVer cases (set given as 2nd argument: 128s | 128-24), one per line:
     <iface> <pkHex> <ctxHex> <msgHex> <sigHex> <exp>
   iface ∈ {int, ext}; empty byte fields are written "-"; exp ∈ {0,1}.
   Runs the LIBRARY verifier and reports SEPARATELY: valid accepted, invalid rejected, byte mutations
   of every valid vector rejected, parse errors (a garbage field must never pass as a "rejection"). Native-compiled,
   so ~100 full verifies run in a few seconds rather than minutes. -/

/-- `-` is the empty field; everything else goes through the project's one strict decoder. -/
def fh (s : String) : Option ByteArray :=
  if s == "-" then some ByteArray.empty else SlhLean.Hex.ofHex? s

/-- One parsed vector line. -/
structure Vec where
  ext : Bool
  pk : ByteArray
  ctx : ByteArray
  msg : ByteArray
  sig : ByteArray
  exp : Bool

def parseLine (ln : String) : Option Vec := do
  let f := ln.splitOn " " |>.filter (· ≠ "")
  if f.length ≠ 6 then none
  let iface := f[0]!
  if iface ≠ "int" ∧ iface ≠ "ext" then none
  if f[5]! ≠ "0" ∧ f[5]! ≠ "1" then none
  let pk ← fh f[1]!
  let ctx ← fh f[2]!
  let msg ← fh f[3]!
  let sig ← fh f[4]!
  some { ext := iface == "ext", pk, ctx, msg, sig, exp := f[5]! == "1" }

/-- Parameter set chosen on the command line (default SHA2-128s). -/
def paramsOf : String → Option Params
  | "128s" => some p128s
  | "128-24" => some p128_24
  | _ => none

def verifyVec (P : Params) (v : Vec) (sig msg : ByteArray) : Bool :=
  if v.ext then verifyExt P sha256H v.pk v.ctx msg sig else verifyInternal P sha256H v.pk msg sig

def flipByte (b : ByteArray) (i : Nat) : ByteArray :=
  if i < b.size then b.set! i (b.get! i ^^^ 1) else b

/-- Byte positions mutated in every VALID vector: R, FORS secret of tree 0, a FORS auth node, the first
    WOTS element of layer 0, and the last byte (top-layer XMSS auth). -/
def mutPositions (P : Params) (sz : Nat) : List Nat := [0, P.n, P.n + P.n + 5, P.n + P.forsBytes + 3, sz - 1]

def main (args : List String) : IO UInt32 := do
  let path := args.getD 0 ""
  let setName := args.getD 1 "128s"
  let some P := paramsOf setName
    | do IO.println s!"unknown parameter set {setName} (use 128s or 128-24)"; return 2
  IO.println s!"parameter set: SLH-DSA-SHA2-{setName}"
  let txt ← IO.FS.readFile path
  let lines := txt.splitOn "\n" |>.filter (fun l => l ≠ "")
  let mut acc := 0
  let mut accN := 0
  let mut rej := 0
  let mut rejN := 0
  let mut parseErr : List Nat := []
  let mut bad : List Nat := []
  let mut mutRej := 0
  let mut mutN := 0
  for (ln, i) in lines.zipIdx do
    match parseLine ln with
    | none => parseErr := parseErr ++ [i]
    | some v =>
      let got := verifyVec P v v.sig v.msg
      if v.exp then
        accN := accN + 1
        if got then acc := acc + 1 else bad := bad ++ [i]
        for p in mutPositions P v.sig.size do
          mutN := mutN + 1
          if !(verifyVec P v (flipByte v.sig p) v.msg) then mutRej := mutRej + 1 else bad := bad ++ [i]
        mutN := mutN + 1
        let m' := if v.msg.size == 0 then ByteArray.mk #[0] else flipByte v.msg 0
        if !(verifyVec P v v.sig m') then mutRej := mutRej + 1 else bad := bad ++ [i]
      else
        rejN := rejN + 1
        if !got then rej := rej + 1 else bad := bad ++ [i]
  IO.println s!"valid accepted: {acc} of {accN}"
  IO.println s!"invalid rejected: {rej} of {rejN}"
  IO.println s!"mutations of valid vectors rejected: {mutRej} of {mutN}"
  IO.println s!"parse errors: {parseErr.length}"
  if ¬ parseErr.isEmpty then IO.println s!"parse error line indices: {parseErr.take 20}"
  if ¬ bad.isEmpty then IO.println s!"mismatched line indices: {bad.take 20}"
  let ok := parseErr.isEmpty ∧ bad.isEmpty ∧ accN + rejN = lines.length
  IO.println (if ok then "slhverify: PASS" else "slhverify: FAIL")
  return (if ok then 0 else 1)
