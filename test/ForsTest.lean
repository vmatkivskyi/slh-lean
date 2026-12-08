import SlhLean.Hex
import SlhLean.MerkleAddr
import SlhLean.ForsAddr
import SlhLean.Instantiate
import SlhLean.Sha256
import SlhLean.Encoding
open SlhLean.Sha256 SlhLean.Encoding SlhLean.Inst

/- FORS layer vs C dump (`slh-bench/tools/dump_fors.c`), bottom-up step 1.

   The per-tree root is computed by the PROVEN framework `SlhLean.Addr.computeRoot` with `mk`
   substituted — NOT a parallel reimplementation that could silently diverge. The
   FORS global leaf index lives entirely inside `mk`; the Merkle tree position stays LOCAL
   (`idx_i < 2^a`), so `merkle_verify_correct`'s `idx < 2^a` hypothesis still holds and the
   proven correctness applies to each tree. F/H/T and base_2b are the FIPS-text-confirmed ones. -/

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n (0 : UInt8)⟩
def seq (start n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (start + i).toUInt8)).toArray⟩
def be (nbytes v : Nat) : ByteArray :=
  ⟨((List.range nbytes).map (fun i => (v >>> ((nbytes - 1 - i) * 8)).toUInt8)).toArray⟩
def fromHex (s : String) : ByteArray := SlhLean.Hex.ofHex! s
def n : Nat := 16
def a : Nat := 12
def k : Nat := 14
def pk_seed := seq 0x00 16

-- SAME tweakable hashes used by the proved instantiation `SlhLean.Inst.fors_128s_correct`
-- (shared definitions, not a parallel copy): F/H/T applied at this test's PK.seed.
abbrev slhF (ad m : ByteArray) : ByteArray := SlhLean.Inst.slhF pk_seed ad m
abbrev slhH (ad l r : ByteArray) : ByteArray := SlhLean.Inst.slhH pk_seed ad l r
abbrev slhT (ad m : ByteArray) : ByteArray := SlhLean.Inst.slhT pk_seed ad m

-- FORS address head = layer0 ‖ tree ‖ type(FORS_TREE=3) ‖ keypair(idx_leaf=423); then height ‖ index.
def forsHead : ByteArray := be 1 0 ++ be 8 0x0012345678abcdef ++ be 1 3 ++ be 4 423
/-- `mk level pos`: the FORS-tree address at (height=level, GLOBAL index = (i≪(a−level)) + pos). -/
def mkAdrs (i level pos : Nat) : ByteArray := forsHead ++ be 4 level ++ be 4 ((i <<< (a - level)) + pos)
-- FORS_ROOTS address for the final T: layer0 ‖ tree ‖ type(4) ‖ keypair(423) ‖ zero height/index.
def forsRootsAdrs : ByteArray := be 1 0 ++ be 8 0x0012345678abcdef ++ be 1 4 ++ be 4 423 ++ be 8 0

def md : ByteArray := fromHex "303132333435363738393a3b3c3d3e3f4041424344"
def idxArr : Array Nat := base2b md a k           -- the verified base_2b

def sig : ByteArray := fromHex "35cf4a28befea67587b154a2f5f84a0f6d34acb48056bcd84255d17fda1ae0b1e2687e80c8c1ac9fba0b7d81eac9bd80ebf3f8328f4f68033b7022e9eb21ca3cafa5031f277e559770e6f00841b399402558b95bfce3e14fe52d5cb9d80a9cd71e27075697e77455da46b33559a5e9385b9321b28fa74e65448b9fbce207899b59e224b5690a127c639c4eee1e66ab8181c2844c9b6e80a268f74716a8dbf88ab3e80586e6c27f9beaf06c4f8f6e97b63b4e326f49b9787c48643a21dcc535f562814a4dea61a7acee92f4890313963416cb691454bc587054f93f84af7dcf1230b2da083ffc919df47c2698e84801ee07024183b723cb5d84c875f9fbff3f9b7e4659ec6129cc16c5312e38fff4ebcf3ab3bce8ebffae5cf6925bff7d0566abff931bf2c2305b028e5889dd8a0ad2543b2decf248885af0862a549a724c6e260c6832d457167646709277ea0953499aedb20772fa83c4c3292a46f2ebddd20c41e49a9f9141bb7432b2616d4251ac57b5640d4887deb6995ffeccbf2f9a1ce6e108ce2886185b6ed8fb92cd732ae86533e1269d42c39971a69274a053e8de968971d196f9f27eb041391b7c097ae46e6b5b5239847c70ce1e3cb79159d8e59142e68d15a51fcc1cd535527821271e09a481a92bbf11b7ef45003e6f5b21ae521119a02bb57c13498f8c87d3c7171fcd4c0693b6321991e31e2296ffab67bb751782448b847a95689568778279b48bb7f10519c1f47fbd3964f47780c4405d3f4f612b01bac327fd155cdc08ba352517df678297dd92f9c08e6187b170e5f149e2a19f6bd989ceee3a67b6baabb2a6d1fd13be42721a44b523b19a6b6735993889250aabfdf204f657ffdde9f8fd88345788195687dba948b75b8fcf6299b14185ae79b9091ea3fe90cb6646b3978758725dbaca903593ca4e366c2b1c0fc4762dee67c9c29978f29ec5f57a2014b6bb0e882474217320f8c2e523edb59b0d4dd3ccf516846e862108c74ab6c54d61f4eca840ed8035b661fafcf637fd8b7ee832250bf64f89d26362b59f21d982dd9884baeedf5165ee33b9c55f8941ade192402d0908af69f2a2c21b0b33000cc858eb682fedab0d01a1ad5c3ee07dc259fd060dc58df694f25bf2f76fb082bab9110023399664387d2a01705c34af301b2ff5440492cc9b4e33de30221345e065be3adcc380a9dad1985e27e0cab5077162d360f6ed93c6c08f20c9bf95b4e57e4c956bf580d33f5876234cd7f10cd3078de3f8c693437edf91cebd666711ea76d37c17f565718dce2714f70075b65707c387f9a9cec3e7d0778726826a9c872898c34ef24579281654bc8adfbb7de1ae4631de1d3081b8eeeba7808550105341b9a4f8043d17c2decb008066165e6a10cabdb12d7d611cb38aac255cb84ed760d76b3a440d38764b29f27825178fa207cca54de2534f41cdc35722e347449bd43fe71f0901565c7e89fd5b9705f598429873d4380f0ed9e2fd706fdc65df93fd9d6064fb675b5e667b5a57774bf2409b701c157f404e211dcc02446afaf7f1cac3ecb15409d0d6dc53343b6b6d6c0f4f348d256e111f9179ed05bbc509dbac895457444f7337ba94dd36abc028665df3889996b21008e73dd3f1936d670160407b030ac8e3e715e2c96ab1de5f70d1cb3cdd3e77dac234f838bbd28e60afddf8dd41945d7c5bff93c0e1405a4a4e998d4f378622dd40c76cd9241325450b0faa195c3a757ee08ab89fa1e6857b11820763fcda9c34cf81c6d3624e04852149df7cd79ab8a1b794f98b70b67dbe78e2ae794e48384b32e38de5b8665018f814c13e829769baa6b23eab547afd0f365627aba375199e5a997932601038479c6ce5c0ae9b736123bfc6f4b7fcc4cd9541b862fc25c0e8952e00afc8be3cd5f1b1900d1ddd76ab01a3af7b66461c29ebbf45af284bd0c77e3faca8f98645eb678d8be3f12b8e0db6770d28699825a3eab39e0041025d7b85f4c96f26b0a057ecd5e3a120bc3efdb5cd7748e8a0ba13dc0c9dc6a62c7768f9474aa3c93c803e6438f76bfa339a4ef9cbd5d5b433229475ff78caa9261ae67bd7c3350f419dd69d6e363493f5b7436ea6b7ea7eb86e4f5203a7ec9007acc7497c906574b2b5b3631404c7134ed8291f441288c4cf151807722adacdbd3e6191c7afecbdfb7e4fcbb829207470ba3ad62584867f1121f7975fa220fcdb98f1a95aeaae3ae36aa377dd25fa7e5d82a4beac5cd674079e31a4c4f68d1218200bf1c98e317bd86b1b7da9f7becfdbfa1bab060c38348ac8e8247e13fd5262b5a05e1bd8fa5e8e0d7eb0b6cf7a5fee9980fb19f1fcd9a5c778f8c3e941e23afb5865d6a9a0a40cafb6dca5d2d1773c1c57233199c948e3493b1d5e98ea8dd8a20ec61bd8f47cf92b687a89f36cc4898e2b13da5c5c36c346a6ead066fa05efbde7dc2fc63cebc85676c83c8b500a95f4fa8aeaaca62c045541b8cc9ec18841dcbd6e631985fa88235d73a77b100d9d13f878ebf974b78fe8cee3d7cf0d0a7421bb4001af441f860f903c004dd2442ac279cfeee84d09f97099271c3d7d97eb506ff61443961de9b9ae986e39484558aa1342cf4cd8b7ee157929800cf21fae3f8ac610909a4e3b29472ba47d3a2bc1e3cafda6fad7af20c52648a249985d71d1c52b557c34e0361dcbd9b5104c31d7cbd95d5ee466df8bdf420969ba5d646f882a31341c59521a9ed30ae0f2f5ae4289e001e19d473b9cf0d3a0912726931fe28771be086c47b9b84202644c0290aebc5226db6d14e7ec2a304e16cad331ab756c5b321c29514f48dd9b594701426517525f09e40023ed4a983512839b19b9393a20981d102030a95d61b66f0c7341a55d5f23ad7b8001cff2ae5069337debed45fb07d24153e918a0cc40de540acbbef6942a8187de0b61810c121df9100ec2d478c4af2c1b5c934407ca01c094efc5e8fd18aded6ac6fc44f022d293c225a6d1856dbf4c173b51c64a7330c8fcb8cbbed86fe769c5bbdb136c874ccdd8372bd2754f6def8aa560415256d85cfa86e7ba9785030e1cd58b51c313749d4838409d90025215913b8fea669a8387f1a7bed0b998bf45ac1970c515e7e9204f33b3f7a43de7489a18c6998795caffc876d05d1642ff608477a960a76b47872cbe1402e4ecedce4eea2e8817c6097cf2238f164e394b019cb72c5d6e6cdeed833534f2a39fa00999f53616f4b26e540deb02081bb0252e4b37d7fed2adcdc22ce130f7a5a5f4944e9cb9a8812edafeae2afab3b7f74efaeda01decd3e390d0e074799a8bed8f0a8ba90a14b07ae1b50843fbe06c85ce8b6ec931f98137983913f913aa74620239e205dbebfb2e2be1b08dcee7894573958b4f63915923fab4fda19bc7bbb5a723a9da59ab4a6af0faf3fb78b137c40346b707ac83f03ad4d2b4b3d364ccb30a5a65f83d2b9a23cbad055d68eadebef2f16aaf7c6964563bc628f24274693eab8eef8fbac774201e41bbe132de34f3580210eef66894c0a0e508eea7491aa3e70a278c75696b86b4f8f9ccb5b0ee8ac73ba2e91dbe075cfbe80c8941d7297554ca1ff7e0e1b3c70d34c6f9bf8f5a4a9b4d46141d33ef036b0d194d084fc43590d73cc652224eda1df8b97e44bfbc6a2fcbeac011136b0228bf67d827b35ab4270ca9318190242678747dff726a167ca89980389d7dbef6c4ab9d1475a125c23e20cf3904e4acf079b16090f7ce90979068c8be8404bd9e0d978c99d1bcd08276fa812a2af486c070bd215a0e5b7df5de3f912129e93da1db9a9de896f049a0e1e77c0aab0deba150838d32204fb5b1edd2380f9e5356b200a598d4401cffcd763f3e725784fa3cbd37687031729b1b4d29db7313d0a867c6dd6356703896b734c9b5dcc14464682512025143e28bdd8bc1c94dd7539a7bee43a411360db89f59c2ba7614eb5d5d76f074123b36963a740c7f3a8b056c2176dd05b1a4bc360890222e88a2cdbccb40eda63759cfd4e3496fc4db249110120a6959d30817bba8458f5e42b625606449c25aa148fa1b1040d3b07af88d95ce9713ea9a9005fac16bd328ed17046887f0fff7cf96dac265dedc3cf9b3418c3af6d9"

def blk (i : Nat) : Nat := i * (a + 1) * n
def skVal (i : Nat) : ByteArray := sig.extract (blk i) (blk i + n)
def authVal (i j : Nat) : ByteArray := sig.extract (blk i + (j + 1) * n) (blk i + (j + 2) * n)

-- The executable verifier is LITERALLY `SlhLean.Addr.forsPkFromSig` — the subject of the proved
-- `SlhLean.Inst.fors_128s_correct` — fed this test's concrete sig-derived leaf/auth and C's slhT.
def compressRoots : (Nat → ByteArray) → ByteArray := fun roots => Id.run do
  let mut b := ByteArray.empty
  for i in [0:k] do b := b ++ roots i
  return slhT forsRootsAdrs b
def idxFn (t : Nat) : Nat := idxArr[t]!
def leafValFn (t : Nat) : ByteArray := slhF (mkAdrs t 0 (idxFn t)) (skVal t)
def authFn (t j : Nat) : ByteArray := authVal t j

def forsPk : ByteArray :=
  SlhLean.Addr.forsPkFromSig compressRoots slhH (fun t => mkAdrs t) a idxFn leafValFn authFn
def treeRoot (i : Nat) : ByteArray :=
  SlhLean.Addr.computeRoot slhH (mkAdrs i) a 0 (idxFn i) (authFn i) (leafValFn i)
def rootsConcat : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:k] do b := b ++ treeRoot i
  return b

-- base_2b indices match C:
#eval (idxArr.toList == [771, 306, 819, 1077, 867, 1848, 915, 2619, 963, 3390, 1012, 65, 1060, 836])
-- each of the 14 per-tree roots matches C (framework instantiation == reference):
#eval (toHex (treeRoot 0) == "6f627c36f2a7079145691f39341b792c")
#eval (toHex (treeRoot 1) == "9465b4c5e57a1a49171b0a2636b62675")
#eval (toHex (treeRoot 6) == "785626b2141b38eb8c8659b9f1a7f734")
#eval (toHex (treeRoot 13) == "adaae34482bcf0ebee20f03e383b99aa")
#eval (toHex rootsConcat ==
  "6f627c36f2a7079145691f39341b792c9465b4c5e57a1a49171b0a2636b626758a705e416a30489228e30d030d6f9f22b05cb3bd3fe40b1e9a5eef7adfb2960326172064a3fceb0364d3aee445866e121e2ee76129d3f0e8bbb2d52bfd39ac1e785626b2141b38eb8c8659b9f1a7f734ede704e6b115633ab37581278d106c044d3b4d7c52a1e5f8b3a22d9fb7bb9f890a003a64af0690e64b8a92b8d2cf712b6a4f35e6e2a2594eff47cac2dfa3b2a54d7e30c79b98563eeaf1b51df4640cb8929416ef42fa14c0c3e3d9adc7f7ca14adaae34482bcf0ebee20f03e383b99aa")
-- final FORS public key (T over the roots) matches C:
#eval (toHex forsPk == "9c6af46c90e486eb2be34116cf789faa")
