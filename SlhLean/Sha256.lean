/-
  SHA-256 (FIPS 180-4) as executable Lean 4 on UInt32/ByteArray — Step 0, checkpoint 1.
  Pure and computable (no `noncomputable`, no axioms needed). Gated by the NIST test vectors in
  `test/Sha256Test.lean`: do not build on this until "", "abc", and a multi-block message pass.
-/
namespace SlhLean.Sha256

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def ssig0 (x : UInt32) : UInt32 := rotr x 7  ^^^ rotr x 18 ^^^ (x >>> 3)
@[inline] def ssig1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
@[inline] def bsig0 (x : UInt32) : UInt32 := rotr x 2  ^^^ rotr x 13 ^^^ rotr x 22
@[inline] def bsig1 (x : UInt32) : UInt32 := rotr x 6  ^^^ rotr x 11 ^^^ rotr x 25
@[inline] def ch  (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def H0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Big-endian 32-bit word at byte offset `i`. -/
@[inline] def beWord (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 <<< 24 ||| b[i+1]!.toUInt32 <<< 16 |||
  b[i+2]!.toUInt32 <<< 8 ||| b[i+3]!.toUInt32

/-- FIPS 180-4 padding: append 0x80, zeros to 56 mod 64, then the 64-bit big-endian bit length. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let mut b := msg.push 0x80
  let zeros := (120 - (len + 1) % 64) % 64
  for _ in [0:zeros] do
    b := b.push 0
  let bitLen : UInt64 := len.toUInt64 * 8
  for i in [0:8] do
    b := b.push (bitLen >>> (((7 - i) * 8).toUInt64)).toUInt8
  return b

/-- SHA-256 digest (32 bytes). -/
def hash (msg : ByteArray) : ByteArray := Id.run do
  let b := pad msg
  let nBlocks := b.size / 64
  let mut H := H0
  for blk in [0:nBlocks] do
    let off := blk * 64
    let mut W : Array UInt32 := Array.replicate 64 (0 : UInt32)
    for t in [0:16] do
      W := W.set! t (beWord b (off + t * 4))
    for t in [16:64] do
      W := W.set! t (ssig1 (W[t-2]!) + W[t-7]! + ssig0 (W[t-15]!) + W[t-16]!)
    let mut a := H[0]!; let mut bb := H[1]!; let mut c := H[2]!; let mut d := H[3]!
    let mut e := H[4]!; let mut f := H[5]!; let mut g := H[6]!; let mut h := H[7]!
    for t in [0:64] do
      let t1 := h + bsig1 e + ch e f g + K[t]! + W[t]!
      let t2 := bsig0 a + maj a bb c
      h := g; g := f; f := e; e := d + t1; d := c; c := bb; bb := a; a := t1 + t2
    H := H.set! 0 (H[0]! + a) |>.set! 1 (H[1]! + bb) |>.set! 2 (H[2]! + c)
          |>.set! 3 (H[3]! + d) |>.set! 4 (H[4]! + e) |>.set! 5 (H[5]! + f)
          |>.set! 6 (H[6]! + g) |>.set! 7 (H[7]! + h)
  let mut out := ByteArray.empty
  for i in [0:8] do
    let w := H[i]!
    out := out.push (w >>> 24).toUInt8 |>.push (w >>> 16).toUInt8
             |>.push (w >>> 8).toUInt8 |>.push w.toUInt8
  return out

/-- Lowercase hex of a byte array. -/
def toHex (b : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for i in [0:b.size] do
    let x := b[i]!
    s := s.push (digits[x.toNat / 16]!) |>.push (digits[x.toNat % 16]!)
  return s

end SlhLean.Sha256
