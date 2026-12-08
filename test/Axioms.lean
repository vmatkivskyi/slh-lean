/- `#print axioms` for every theorem in the README status table. Expected: only `propext`, `Quot.sound`. -/
import SlhLean
open SlhLean SlhLean.Addr SlhLean.Inst SlhLean.VerifyCorrect SlhLean.ChecksumBind
#print axioms verifyCore_accepts_honest_min
#print axioms verifyCore_accepts_honest
#print axioms modelSign_honest
#print axioms verifyCore_accepts_modelSign
#print axioms verifyInternal_accepts_honest
#print axioms verifyExt_accepts_honest
#print axioms wots_digits_not_dominated
#print axioms wots_digits_rewind
#print axioms wots_digits_rewind_128s
#print axioms horner_checksum_digits
#print axioms SlhLean.Addr.extractCollision?_complete
#print axioms xmssRoot_collision
#print axioms SlhLean.extractCollision?_complete
#print axioms path_collision
#print axioms merkle_verify_correct
#print axioms forsPkFromSig_correct
#print axioms fors_128s_correct
#print axioms wots_128s_correct
#print axioms checksum_strict_decrease
#print axioms SlhLean.Verify.p128s_valid
#print axioms SlhLean.Verify.p128_24_valid
