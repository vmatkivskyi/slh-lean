#!/usr/bin/env python3
"""Independent MGF1-SHA-256 reference (RFC 8017 B.2.1, as used by FIPS 205 H_msg for SHA2 sets).

Uses only Python's hashlib — no code shared with the Lean (`SlhLean/HMsg.lean`) or C (`slh-bench`)
implementations. Prints the three outputs that `test/HMsgTest.lean` pins, and with `--check` compares
them with the constants in that file.

Reconstructed 2026-12-07: the original script lived in a temporary directory and was lost; this
version is written from RFC 8017 and checked against the same constants.
"""
import hashlib
import re
import sys


def mgf1_sha256(seed: bytes, length: int) -> bytes:
    out = b""
    counter = 0
    while len(out) < length:
        out += hashlib.sha256(seed + counter.to_bytes(4, "big")).digest()
        counter += 1
    return out[:length]


SEED = bytes((0x11 * (i + 1)) & 0xFF for i in range(20))  # same seed as test/HMsgTest.lean
LENGTHS = (30, 64, 100)


def main() -> int:
    results = {n: mgf1_sha256(SEED, n).hex() for n in LENGTHS}
    for n in LENGTHS:
        print(f"mgf1 len={n}: {results[n]}")
    if "--check" in sys.argv:
        text = open(sys.argv[sys.argv.index("--check") + 1]).read()
        pinned = re.findall(r'toHex \(mgf1 mgfSeed (\d+)\) ==\s*"([0-9a-f]+)"', text)
        ok = len(pinned) == len(LENGTHS) and all(results[int(n)] == h for n, h in pinned)
        print(f"constants in Lean test: {len(pinned)}, all equal: {ok}")
        return 0 if ok else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
