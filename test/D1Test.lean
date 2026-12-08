/-
  Edge case d = 1 (SLH-DSA-SHA2-128-24, SP 800-230 ipd): the tree-number field of the digest is
  0 bytes long. Expected values computed independently in Python from FIPS 205 Alg. 20 lines 8–13
  (md = 18 bytes, tree field 0 bytes -> idx_tree = 0, leaf field 3 bytes mod 2^22).
-/
import SlhLean.Verify
import SlhLean.Hex
open SlhLean.Verify SlhLean.Encoding

def dgFF : ByteArray := SlhLean.Hex.ofHex! "ffffffffffffffffffffffffffffffffffffffffff"
def dgSeq : ByteArray := SlhLean.Hex.ofHex! "01080f161d242b323940474e555c636a71787f868d"

#eval (p128_24.mdBytes, p128_24.treeBytes, p128_24.leafBytes, p128_24.treeBits) == (18, 0, 3, 0)
#eval idxTreeOf p128_24 dgFF == 0                    -- all-ones digest: nothing to read, still 0
#eval idxLeafOf p128_24 dgFF == 4194303              -- 2^22 - 1: mask drops the top 2 bits
#eval (List.range 6).map (fun t => base2bFn dgFF 24 t) == List.replicate 6 16777215
#eval idxTreeOf p128_24 dgSeq == 0
#eval idxLeafOf p128_24 dgSeq == 4163213
#eval (List.range 6).map (fun t => base2bFn dgSeq 24 t) == [67599, 1449252, 2830905, 4212558, 5594211, 6975864]
-- with d = 1 the single layer is the top tree, number 0, and its leaf is idx_leaf
#eval layerTree p128_24 (idxTreeOf p128_24 dgSeq) 0 == 0
#eval layerLeaf p128_24 (idxTreeOf p128_24 dgSeq) (idxLeafOf p128_24 dgSeq) 0 == 4163213
