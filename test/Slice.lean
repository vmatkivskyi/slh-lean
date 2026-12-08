import SlhLean.MerkleAddr
import SlhLean.Sha256
open SlhLean.Addr

def be4 (n : Nat) : ByteArray :=
  ByteArray.mk #[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

-- Adrs := ByteArray (the FULL address is an opaque byte string here). `mk` builds the within-tree
-- part (height ‖ index); the hypertree/FORS would prepend layer/tree/type. SHA-256 node hash, 16B.
def mkAddr (h idx : Nat) : ByteArray := be4 h ++ be4 idx
def shaH (adr l r : ByteArray) : ByteArray := (SlhLean.Sha256.hash (adr ++ l ++ r)).extract 0 16
def leaf16 (p : Nat) : ByteArray := (SlhLean.Sha256.hash (be4 p)).extract 0 16

#eval SlhLean.Sha256.toHex (node shaH mkAddr leaf16 1 0)
-- merkle_verify_correct COMPUTED (only shows the Lean signer/verifier agree — NOT FIPS validity):
#eval (node shaH mkAddr leaf16 2 0 ==
       computeRoot shaH mkAddr 2 0 3 (fun j => node shaH mkAddr leaf16 j (sibPos (3 / 2 ^ j)))
         (node shaH mkAddr leaf16 0 3))
