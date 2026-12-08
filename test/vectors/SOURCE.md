# Vector files for `lake exe slhverify`

Format, one case per line: `<int|ext> <pkHex> <ctxHex> <msgHex> <sigHex> <exp>`; empty field = `-`.

| File | Origin | Cases |
|---|---|---|
| `acvp_sigver_128s.txt` | NIST ACVP-Server `gen-val/json-files/SLH-DSA-sigVer-FIPS205`, commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc`, SLH-DSA-SHA2-128s, groups internal + external pure (prehash excluded). Converted by `~/Research/pqc/slh-bench/tools/acvp_to_lines.py`, then `awk '$1=="V" && $2=="128s" && ($4=="I"\|\|$4=="E")'` on `kat/sigVer-FIPS205.lines`. Hex is UPPER case, as ACVP writes it. | 28: 4 valid, 24 invalid |
| `acvp_sigver_128_24.txt` | Same commit, file `SLH-DSA-sigVer-FIPS205-tr1` (revision tr1 has the SP 800-230 ipd sets), SLH-DSA-SHA2-128-24, internal + external pure (prehash excluded); same conversion, from `kat/sigVer-FIPS205-tr1.lines`. Run with `slhverify <file> 128-24`. | 28: 4 valid, 24 invalid |
| `c_signatures_128s.txt` | `~/Research/pqc/slh-bench/tools/gen_many.c` (independent C implementation): 5 keys × 20 message lengths incl. SHA-256 padding edges. All valid. | 100 |

`slhverify` additionally flips one bit in 5 signature bytes and 1 message byte of every valid case and
requires all of these to be rejected. `SHA256SUMS` pins the files.
