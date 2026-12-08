import SlhLean.Sha256
open SlhLean.Sha256

#eval (rotr 0x12345678 8 == 0x78123456, rotr 1 1 == 0x80000000, rotr 0x80000000 31 == 1)

def rep (n : Nat) (c : Char) : ByteArray := (String.ofList (List.replicate n c)).toUTF8
def chk (label exp : String) (msg : ByteArray) : String :=
  let got := toHex (hash msg)
  if got == exp then label ++ ": PASS" else label ++ ": FAIL got=" ++ got

#eval chk "empty" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" "".toUTF8
#eval chk "abc"   "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" "abc".toUTF8
#eval chk "two-block"
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
#eval chk "a×55" "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318" (rep 55 'a')
#eval chk "a×56" "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a" (rep 56 'a')
#eval chk "a×63" "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34" (rep 63 'a')
#eval chk "a×64" "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb" (rep 64 'a')
-- NIST million-'a' vector: exercises the loop over many blocks (what H_msg does on long messages)
#eval chk "a×1000000" "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" (rep 1000000 'a')
