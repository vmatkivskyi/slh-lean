import SlhLean.Sha256
open SlhLean.Sha256

def seq (start n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (start + i).toUInt8)).toArray⟩
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n (0 : UInt8)⟩
/-- big-endian `nbytes`-byte encoding of v. -/
def be (nbytes v : Nat) : ByteArray :=
  ⟨((List.range nbytes).map (fun i => (v >>> ((nbytes - 1 - i) * 8)).toUInt8)).toArray⟩

/-- Compressed ADRS (22 bytes), FIPS 205 §11.2 layout, built INDEPENDENTLY of C:
    [0]layer [1..8]tree(8 BE) [9]type [10..13]keypair [14..17]chain/height [18..21]hash/index. -/
def adrsc (layer tree type keypair chain index : Nat) : ByteArray :=
  be 1 layer ++ be 8 tree ++ be 1 type ++ be 4 keypair ++ be 4 chain ++ be 4 index

def adrsLean := adrsc 0x05 0x0012345678abcdef 0x02 0x11223344 0x00556677 0x008899aa
def pk_seed := seq 0x00 16
def l := seq 0x40 16
def r := seq 0x80 16
def Hout := (SlhLean.Sha256.hash (pk_seed ++ zeros 48 ++ adrsLean ++ l ++ r)).extract 0 16

-- (1) address ENCODING matches C (validates field offsets, byte order, multi-byte tree):
#eval (toHex adrsLean == "050012345678abcdef021122334400556677008899aa")
-- (2) H over the field-built address matches C:
#eval (toHex Hout == "0f8d555ac28867c208778fe667ce4b4e")
