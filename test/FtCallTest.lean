import SlhLean.Sha256
open SlhLean.Sha256

/- Differential test: Lean F and T vs the C reference (`slh-bench/tools/dump_ft.c`).
   F and T share the same tweakable-hash core as H:
     thash = Trunc16( SHA256( PK.seed ‖ toByte(0,48) ‖ ADRSc ‖ in1 [‖ in2] ) ).
   F has one n-byte input; T has a many-value input (len*n for WOTS pk, k*n for FORS roots).

   The address is NOT hand-written as a flat pattern: it is built by replaying the C setter
   sequence, INCLUDING `set_type_clear`, which writes the type at byte [9] and zeros [10..21].
   So a wrong offset, byte order, or a missed zeroing would break the match. Still a Lean=C check only; FIPS 205 §11.2 text is not the oracle here. -/

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n (0 : UInt8)⟩
def seq (start n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (start + i).toUInt8)).toArray⟩
/-- input filled by an affine byte pattern `a*i + b mod 256`, matching the C harness. -/
def affine (a b n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (a * i + b).toUInt8)).toArray⟩

/-- ADRSc setters, each mirroring `slh_adrs_*` in `slh_dsa.h`, operating on a 22-byte array. -/
def putLayer (ar : ByteArray) (v : Nat) : ByteArray := ar.set! 0 v.toUInt8
def putTree (ar : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut a := ar
  for i in [0:8] do a := a.set! (1 + i) (v >>> ((7 - i) * 8)).toUInt8
  return a
/-- The type-clear step, modeled EXPLICITLY: write type at [9], then zero [10..21]. -/
def setTypeClear (ar : ByteArray) (type : Nat) : ByteArray := Id.run do
  let mut a := ar.set! 9 type.toUInt8
  for i in [0:12] do a := a.set! (10 + i) (0 : UInt8)
  return a
def put32 (ar : ByteArray) (off v : Nat) : ByteArray := Id.run do
  let mut a := ar
  for i in [0:4] do a := a.set! (off + i) (v >>> ((3 - i) * 8)).toUInt8
  return a
def putKeypair (a : ByteArray) (v : Nat) := put32 a 10 v
def putChainHeight (a : ByteArray) (v : Nat) := put32 a 14 v
def putHashIndex (a : ByteArray) (v : Nat) := put32 a 18 v

def pk_seed := seq 0x00 16
def thash16 (adrs inp : ByteArray) : ByteArray :=
  (SlhLean.Sha256.hash (pk_seed ++ zeros 48 ++ adrs ++ inp)).extract 0 16

-- F, WOTS-chain address (type 0): layer, tree, type-clear(0), keypair, chain, hash.
def adrsFwots :=
  putHashIndex (putChainHeight (putKeypair (setTypeClear (putTree (putLayer (zeros 22) 0x05)
    0x0012345678abcdef) 0) 0x11223344) 0x00556677) 0x008899aa
def Fwots := thash16 adrsFwots (seq 0x40 16)

-- F, FORS-leaf address (type 3): layer 0, tree, type-clear(3), keypair, height 0, index.
def adrsFfors :=
  putHashIndex (putChainHeight (putKeypair (setTypeClear (putTree (putLayer (zeros 22) 0x00)
    0x0012345678abcdef) 3) 0x11223344) 0x00000000) 0x0000abcd
def Ffors := thash16 adrsFfors (seq 0x90 16)

-- T, WOTS pk (type 1), 560 bytes: layer, tree, type-clear(1), keypair (height/index left zero).
def adrsTwots :=
  putKeypair (setTypeClear (putTree (putLayer (zeros 22) 0x05) 0x0012345678abcdef) 1) 0x11223344
def Twots := thash16 adrsTwots (affine 7 1 560)

-- T, FORS roots (type 4), 224 bytes: layer 0, tree, type-clear(4), keypair.
def adrsTfors :=
  putKeypair (setTypeClear (putTree (putLayer (zeros 22) 0x00) 0x0012345678abcdef) 4) 0x11223344
def Tfors := thash16 adrsTfors (affine 13 5 224)

-- Address ENCODINGS match C (field offsets, byte order, type-clear zeroing):
#eval (toHex adrsFwots == "050012345678abcdef001122334400556677008899aa")
#eval (toHex adrsFfors == "000012345678abcdef0311223344000000000000abcd")
#eval (toHex adrsTwots == "050012345678abcdef01112233440000000000000000")
#eval (toHex adrsTfors == "000012345678abcdef04112233440000000000000000")
-- F and T outputs match C:
#eval (toHex Fwots == "4673143770ead11785ea6fb5307655ce")
#eval (toHex Ffors == "716812b6ae8bc52c69bfd00ed385b9a6")
#eval (toHex Twots == "83db84d349c3fea1d316d00faf2e1363")
#eval (toHex Tfors == "bb4d377af933f4533b0ee29fce50324c")
