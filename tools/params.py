#!/usr/bin/env python3
"""Independent SLH-DSA parameter calculator (FIPS 205 §5, Table 2; NIST SP 800-230 ipd for the -24 sets).

Every published number below was compared with the PDF of its standard on 2026-12-07 (FIPS 205 Table 2;
SP 800-230 ipd Table 1 — a draft, its numbers may change).

Recomputes from the defining formulas, in plain Python:
  w = 2^lg_w, len1 = ceil(8n / lg_w), len2 = floor(log2(len1 * (w-1)) / lg_w) + 1, len = len1 + len2,
  signature bytes = n * (1 + k*(1+a) + h + d*len).
These are the numbers `SlhLean/Wots.lean` proves for its own formulas (`wotsLen 16 4 = 35`, …) and that
`SlhLean/Verify.lean` uses for SHA2-128s. `--check` asserts them against the published tables.

Reconstructed 2026-12-07: the original calculator was lost with its directory; this version is
written again from the standard's formulas.
"""
import sys

# name: (n, h, d, h', a, k, lg_w, m, published signature bytes, where the published numbers were checked)
SETS = {
    "SLH-DSA-SHA2-128s": (16, 63, 7, 9, 12, 14, 4, 30, 7856,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-128f": (16, 66, 22, 3, 6, 33, 4, 34, 17088,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-192s": (24, 63, 7, 9, 14, 17, 4, 39, 16224,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-192f": (24, 66, 22, 3, 8, 33, 4, 42, 35664,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-256s": (32, 64, 8, 8, 14, 22, 4, 47, 29792,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-256f": (32, 68, 17, 4, 9, 35, 4, 49, 49856,
        "FIPS 205 Table 2, checked against the PDF 2026-12-07"),
    "SLH-DSA-SHA2-128-24": (16, 22, 1, 22, 24, 6, 2, 21, 3856,
        "SP 800-230 ipd (April 2026) Table 1, checked against the PDF 2026-12-07 — a DRAFT, may change"),
    "SLH-DSA-SHA2-192-24": (24, 21, 1, 21, 25, 9, 3, 32, 7752,
        "SP 800-230 ipd Table 1, checked against the PDF 2026-12-07 — a DRAFT"),
    "SLH-DSA-SHA2-256-24": (32, 21, 1, 21, 25, 12, 2, 41, 14944,
        "SP 800-230 ipd Table 1, checked against the PDF 2026-12-07 — a DRAFT"),
}
# wotsLen values proved in SlhLean/Wots.lean: (n, lg_w) -> len
LEAN_WOTS_LEN = {(16, 4): 35, (16, 2): 68, (24, 3): 67, (32, 2): 133}


def wots_len(n: int, lgw: int) -> tuple[int, int, int]:
    w = 1 << lgw
    len1 = (8 * n + lgw - 1) // lgw
    len2 = (len1 * (w - 1)).bit_length() - 1  # floor(log2(len1*(w-1)))
    len2 = len2 // lgw + 1
    return len1, len2, len1 + len2


def main() -> int:
    ok = True
    for name, (n, h, d, hp, a, k, lgw, m, sig_pub, source) in SETS.items():
        len1, len2, ln = wots_len(n, lgw)
        sig = n * (1 + k * (1 + a) + h + d * ln)
        md, tb, lb = (k * a + 7) // 8, (h - hp + 7) // 8, (hp + 7) // 8
        row_ok = sig == sig_pub and h == d * hp and m == md + tb + lb and len1 * ((1 << lgw) - 1) < (1 << lgw) ** len2
        ok &= row_ok
        print(f"{name}: len1={len1} len2={len2} len={ln} sig={sig} (published {sig_pub}) "
              f"h=d*h'={h == d * hp} m=md+tree+leaf={m == md + tb + lb} {'OK' if row_ok else 'MISMATCH'}")
        print(f"    source: {source}")
    for (n, lgw), want in LEAN_WOTS_LEN.items():
        got = wots_len(n, lgw)[2]
        ok &= got == want
        print(f"wotsLen n={n} lg_w={lgw}: {got} (Lean proves {want}) {'OK' if got == want else 'MISMATCH'}")
    # the Lean definition p128s must be exactly the FIPS 205 row
    import re
    src = open("SlhLean/Verify.lean").read()
    m = re.search(r"def p128s : Params := \{([^}]*)\}", src)
    lean = dict((k.strip(), int(v)) for k, v in (f.split(":=") for f in m.group(1).split(","))) if m else {}
    row = dict(zip(("n", "h", "d", "hp", "a", "k", "lgw", "m"), SETS["SLH-DSA-SHA2-128s"][:8]))
    same = lean == row
    ok &= same
    print(f"Lean p128s = FIPS 205 row: {same} ({lean})")
    print("params: PASS" if ok else "params: FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
