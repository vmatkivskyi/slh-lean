import SlhLean.Hex
import SlhLean.WotsVector
import SlhLean.Instantiate
import SlhLean.Sha256
import SlhLean.Encoding
open SlhLean SlhLean.Sha256 SlhLean.Inst SlhLean.Encoding

/- WOTS+ layer vs C dump (`slh-bench/tools/dump_wots.c`), bottom-up step 2.

   Per-chunk public element = the PROVEN `SlhLean.wotsPkFromSig` (= `chain` from `WotsChain.lean`)
   with the concrete per-absolute-position hash `wotsF`. NOT a parallel reimplementation. The
   message digits include BOTH edges: digit 15 ⇒ zero chain steps ⇒ output = signature element. -/

def fromHex (s : String) : ByteArray := SlhLean.Hex.ofHex! s
def seq (start n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (start + i).toUInt8)).toArray⟩

def pk_seed := seq 0x00 16
def tree : Nat := 0x0012345678abcdef
def keypair : Nat := 0x1a7
def layer : Nat := 0x05
def len : Nat := 35
def nn : Nat := 16

-- message digits as dumped by C (include 15 and 0):
def dg : Array Nat := #[15,0,0,15,4,1,6,0,7,15,9,14,11,13,13,12,15,11,1,10,3,9,5,8,7,7,9,6,11,5,13,4,0,13,13]
def msgFn (j : Nat) : Nat := dg[j]!

def f := wotsF pk_seed layer tree keypair

def sig : ByteArray := fromHex "c473eace2a714e41eee6320148d133985bbd123f00f0c98ec4a4b7a6130b44573e892441c26222f8057617f1d4f8b73bff04a8486b9ae3a5858506f6a88e915ee730033910228f26a03fad9f80d46d49c0cb60de458f898854d474153dc73ff7f91b3dd275527d31d8cc27f507f621fdd5276fb31fcd6e022da03b912f6f1f3b2db6848f6d327d63410003da8473b0e2da2cc2c01b4fb216bb83eae6b9039e1c79e99f41e18f4cc1b22c5508afe33aa6e5fc968d927421eca97bbb6bca6ed92575280eca44967303dc3dfcd8d7d91680da1e97e1b451264f789f1638a90f682a4891ed511ab040719cd76556b3997a1ad7a6268b36c4da35a701c5505d102a4f45670cdee9f47ce83a7a6e719cfa89a7a2c48f3ea83e19a1fb6a805eaf0cd74531f499dfd21899ccad69f60f309058f7df6d6c4d0d7762932e3eb05a80866dab55b327dc01016c482cd102fa4f497bf53bba930131b596ed253dc802336ec3aef4b4951e0591aceb70e654bbb9808655bd6c80423f7ae52a6d69ac70765202a56b5b30ede6a4500971788798ae8fa87f874f5a98a07471d453bfb552c3ca77fe600b7b4059fee00bd34eba4c61339f3c38b56ca7faae036ac206326acd329051e44782278bab5c91ef012a15e6d691f2df7d3a8d11fd06d7b96ec8597845ec78fa43f863d6101f40962fa48294e8b233cd191420fac6096bc0f070e65ef739361cb9769fedeec7ea34eed7b9ceab6bdea29a49f4ba801fbceab72239c4f94e6a74a8627ffa6b39ddf09458f3ce66a9d7"

def tmp : ByteArray := fromHex "c473eace2a714e41eee6320148d1339878ddae7247e37793a119fd819be64c4fdb1a72f7e5b6485b6a3cc20ae1b53c2fff04a8486b9ae3a5858506f6a88e915e28bf1bcb399795156b5723158ced85a3ee7e38d9ddeee5a746afed360290f507179b77d5b159b5703231975249b043efdc6a02d285b55876aad2c559a4edf3979bfe86c53fbd1ec26c68e1915313e16eda2cc2c01b4fb216bb83eae6b9039e1c328fa659b3d47516a006c0027a93d95da64839aa5d735e6866b0e4d1c1943271d8a2947b7bffbdac9d0c00087a36189c02e275f7352f4c26aa3fa32467813f86af757d6b223f61c628d940375ec4bb45e72a00de5e439508823bd9c71cb8475b45670cdee9f47ce83a7a6e719cfa89a7bfa2d8130a7b62bdb5c5b927cb94d56add848d49a80338c03bbf45ee8b3b0c6e8feb6bfe05c27cddfa58cb3bd3e302b5db8d3e91c12a12ff0e1bb4dda2494744b6eb56d0967a87dfa4c461eab059c5038d8924d965b05af35ca61c739f6526cfd9beaf654f3b006cfce521a88eaca24bb920bafaf32fd73b924bfe752d6e44d57e83707cb2a34cf92cacdc738233ce4b2eb24de23be0c719fd73aed45227052af366483cf3a7fe43b6dcacd0a4237d61794df06d0fa17eb20ec1cb63501a8bc511fdb108ec14e421fb689bafc28f199765ebc7c3f686c74cf4b34857f9ef786d0a396877799d7966f5be8a8ee12f3b15079bf444915a9a5a90ab803734aeb26570b7a06843f593f8f9849a27b3d2c17e5d31ce2874eb672f98ad75a18266584f"

def chunkPk (j : Nat) : ByteArray :=
  wotsPkFromSig f (fun i => sig.extract (i * nn) (i * nn + nn)) msgFn 16 j
def tmpChunk (j : Nat) : ByteArray := tmp.extract (j * nn) (j * nn + nn)

def computedPk : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for j in [0:len] do b := b ++ chunkPk j
  return SlhLean.Inst.slhT pk_seed (wotsPkAdrs layer tree keypair) b

-- edge digit 15 (chunk 0): zero chain steps ⇒ public element == signature element:
#eval (toHex (chunkPk 0) == toHex (sig.extract 0 16))
#eval (toHex (chunkPk 0) == toHex (tmpChunk 0))
-- a 15-step chunk (digit 0, chunk 1):
#eval (toHex (chunkPk 1) == toHex (tmpChunk 1))
-- every chunk's recomputed public element matches C:
#eval (decide (∀ j ∈ List.range len, toHex (chunkPk j) == toHex (tmpChunk j)))
-- the compressed WOTS+ public key matches C:
#eval (toHex computedPk == "441d11d57271d7f36f38f4acbdd680cf")

/- ===== Checksum bridge (FIPS 205 Alg 8 lines 1-7), concrete check on this vector =====
   The 3 checksum nibbles the signer appends are `base2b` of the ≪4-shifted sum in two bytes.
   Here: those nibbles (a) equal the C checksum digits dg[32..34], and (b) equal the base-16
   digits of the checksum value — binding the executable checksum to the shared `base2bFn`.
   (The GENERAL lemma, for every csum < 2^12, is the next step toward Checksum.lean.) -/
def csum : Nat := Id.run do
  let mut s := 0
  for i in [0:32] do s := s + (15 - dg[i]!)
  return s
def csumField : ByteArray := ⟨#[((csum <<< 4) >>> 8).toUInt8, (csum <<< 4).toUInt8]⟩
#eval (csum < 4096)                                           -- bound csum < 2^12
#eval ([base2bFn csumField 4 0, base2bFn csumField 4 1, base2bFn csumField 4 2]
        == [dg[32]!, dg[33]!, dg[34]!])                       -- = C checksum digits
#eval ([base2bFn csumField 4 0, base2bFn csumField 4 1, base2bFn csumField 4 2]
        == [csum / 256, (csum / 16) % 16, csum % 16])         -- = base-16 digits of csum
