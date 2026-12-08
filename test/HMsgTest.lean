import SlhLean.HMsg
open SlhLean.Sha256 SlhLean.Encoding SlhLean.HMsg

def seq (start n : Nat) : ByteArray := ⟨((List.range n).map (fun i => (start + i).toUInt8)).toArray⟩

/- ===== 1. MGF1 vs an INDEPENDENT reference (Python hashlib, tools/mgf1_ref.py --check test/HMsgTest.lean),
         not only vs C. Seed = 0x11·(i+1) for i = 0..19. ===== -/
def mgfSeed : ByteArray := ⟨((List.range 20).map (fun i => (0x11 * (i + 1)).toUInt8)).toArray⟩
#eval (toHex (mgf1 mgfSeed 30) == "3dcc94a2b9f8c14d7ff10b114086d1009e9f2aa4a6002ff3c9fc81ee7abe")
#eval (toHex (mgf1 mgfSeed 64) ==
  "3dcc94a2b9f8c14d7ff10b114086d1009e9f2aa4a6002ff3c9fc81ee7abe0d9ffcd76f026a506a8ba1cf11f0e8e1c603d64e6efef1b42af0a8a1ea8809e65720")
#eval (toHex (mgf1 mgfSeed 100) ==
  "3dcc94a2b9f8c14d7ff10b114086d1009e9f2aa4a6002ff3c9fc81ee7abe0d9ffcd76f026a506a8ba1cf11f0e8e1c603d64e6efef1b42af0a8a1ea8809e6572032e6c8b822ad33425939a0fb3bef2da47baa630d46144d24acb7a92868a751bc96ee558d")

/- ===== 2. H_msg over M = "abc" vs C dump, then the parse on that SAME digest ===== -/
def pk_seed := seq 0x00 16
def R := seq 0x40 16
def pk_root := seq 0x80 16
def Mabc : ByteArray := ⟨#[0x61, 0x62, 0x63]⟩
def dgAbc := hMsg R pk_seed pk_root Mabc 30
#eval (toHex dgAbc == "59bd8c06629ff565623317f5550381486c027b39e187b9ea6cc4c5217839")

/- ===== 3. md / idx_tree / idx_leaf / 14 FORS indices on dg_abc vs C ===== -/
#eval (idxTree p128s dgAbc == 2174741335295265)
#eval (idxLeaf p128s dgAbc == 57)
#eval ((forsIndices p128s dgAbc).toList ==
  [1435, 3468, 102, 671, 3926, 1378, 817, 2037, 1360, 897, 1158, 3074, 1971, 2529])

/- ===== 3b. MASK test on a crafted digest: tree 7 bytes = 0xFF (56→54 bits),
         leaf 2 bytes = 0xFF (16→9 bits). A missing mask would NOT show on a random digest. ===== -/
def cd : ByteArray := ⟨((List.range 30).map (fun i => (if i ≤ 20 then 0x30 + i else 0xff).toUInt8)).toArray⟩
#eval (toHex cd == "303132333435363738393a3b3c3d3e3f4041424344ffffffffffffffffff")
#eval (idxTree p128s cd == 18014398509481983)   -- 2^54 - 1 (mask dropped top 2 bits)
#eval (idxLeaf p128s cd == 511)                  -- 2^9 - 1 (mask dropped top 7 bits)
#eval ((forsIndices p128s cd).toList ==
  [771, 306, 819, 1077, 867, 1848, 915, 2619, 963, 3390, 1012, 65, 1060, 836])

/- ===== 4. Empty and long messages vs C ===== -/
def Mempty : ByteArray := ByteArray.empty
def Mlong : ByteArray := ⟨((List.range 200).map (fun i => (i * 3 + 7).toUInt8)).toArray⟩
#eval (toHex (hMsg R pk_seed pk_root Mempty 30) == "2f86e1832d632c734cc39173695e56c3243da6ae69eb65420169f2ab692c")
#eval (toHex (hMsg R pk_seed pk_root Mlong 30) == "a7ce42e3162e97e61180e7f9e2af681bad3c1fb017d2b936b82c0d2601eb")
