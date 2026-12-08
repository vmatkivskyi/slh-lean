#!/usr/bin/env python3
"""Cut the statements a human reviewer must read out of the Lean sources, VERBATIM.

Every block in docs/review-fragments.md is copied by this script from the source file and labelled with
its file and line range; nothing is retyped. Theorems marked "statement" are cut after the `:=` line
(the proof is the kernel's job; the statement is the reader's).

  python3 -I tools/extract_fragments.py            # (re)write docs/review-fragments.md
  python3 -I tools/extract_fragments.py --check    # fail if the committed file differs from the sources
"""
import re
import subprocess
import sys

OUT = "docs/review-fragments.md"
TOP = re.compile(r"^(def |theorem |structure |abbrev |namespace |end |section|/-!|/--|@\[|variable |open |instance )")

# (heading, what to look for when reading, [(file, line prefix, statement_only)])
ITEMS = [
    ("verifyCore / verifyFields / verifyInternal / verifyExt",
     "Is the final comparison with `pkRoot` the ONLY way to `true`? What is returned when `parseSig` gives "
     "`none` or the key has the wrong length?",
     [("SlhLean/Verify.lean", "def verifyCore", False), ("SlhLean/Verify.lean", "def verifyFields", False),
      ("SlhLean/Verify.lean", "def verifyInternal", False), ("SlhLean/Verify.lean", "def verifyExt", False)]),
    ("parseSig and the lengths",
     "Do the offsets cover the whole signature with no gaps or overlaps? Is the length check an equality?",
     [("SlhLean/Verify.lean", "def parseSig", False), ("SlhLean/Verify.lean", "structure Fields", False),
      ("SlhLean/Verify.lean", "def forsBytes", False), ("SlhLean/Verify.lean", "def xmssBytes", False),
      ("SlhLean/Verify.lean", "def sigBytes", False), ("SlhLean/Verify.lean", "def len : Nat", False)]),
    ("Valid and p128s",
     "Compare with FIPS 205 Table 2: n 16, h 63, d 7, h' 9, a 12, k 14, lg_w 4, m 30; and with SP 800-230 ipd "
     "Table 1 for 128-24: n 16, h 22, d 1, h' 22, a 24, k 6, lg_w 2, m 21 (tools/params.py checks p128s automatically).",
     [("SlhLean/Verify.lean", "def Valid", False), ("SlhLean/Verify.lean", "def p128s", False),
      ("SlhLean/Verify.lean", "theorem p128s_valid", False), ("SlhLean/Verify.lean", "def p128_24", False),
      ("SlhLean/Verify.lean", "theorem p128_24_valid", False)]),
    ("Indices from the digest; layer helpers used by Honest", "",
     [("SlhLean/Verify.lean", "def idxTreeOf", False), ("SlhLean/Verify.lean", "def idxLeafOf", False),
      ("SlhLean/Verify.lean", "def layerLeaf", False), ("SlhLean/Verify.lean", "def layerTree", False),
      ("SlhLean/Verify.lean", "def forsMk", False), ("SlhLean/Verify.lean", "def xmssMk", False),
      ("SlhLean/Verify.lean", "def wotsChecksumVal", False), ("SlhLean/Verify.lean", "def wotsChecksumField", False),
      ("SlhLean/Verify.lean", "def wotsMsgP", False)]),
    ("Primitives: node, computeRoot, chain, checksum", "",
     [("SlhLean/MerkleAddr.lean", "def node", False), ("SlhLean/MerkleAddr.lean", "def sibPos", False),
      ("SlhLean/MerkleAddr.lean", "def computeRoot", False), ("SlhLean/WotsChain.lean", "def chain", False),
      ("SlhLean/Checksum.lean", "def sum", False), ("SlhLean/Checksum.lean", "def checksum", False)]),
    ("Model signer and Honest",
     "Are all quantifiers bounded? Is the tree number in the key conjunct the literal 0? Are the right-hand "
     "sides built only from secrets, F, H, T, node, chain and digest-derived indices?",
     [("SlhLean/VerifyCorrect.lean", "def wf", False), ("SlhLean/VerifyCorrect.lean", "def wotsLeafM", False),
      ("SlhLean/VerifyCorrect.lean", "def xmssRootM", False), ("SlhLean/VerifyCorrect.lean", "def forsLeafM", False),
      ("SlhLean/VerifyCorrect.lean", "def forsPkM", False), ("SlhLean/VerifyCorrect.lean", "def trueMsg", False),
      ("SlhLean/VerifyCorrect.lean", "def Honest", False)]),
    ("Theorems A, B, C",
     "A: the conclusion is `verifyCore`; hypotheses are only two parameter conditions and Honest.",
     [("SlhLean/VerifyCorrect.lean", "theorem verifyCore_accepts_honest_min", True),
      ("SlhLean/VerifyCorrect.lean", "theorem verifyCore_accepts_honest ", False),
      ("SlhLean/VerifyCorrect.lean", "def modelRoot", False), ("SlhLean/VerifyCorrect.lean", "def modelSign", False),
      ("SlhLean/VerifyCorrect.lean", "theorem modelSign_honest", False),
      ("SlhLean/VerifyCorrect.lean", "theorem verifyCore_accepts_modelSign", False),
      ("SlhLean/VerifyCorrect.lean", "theorem verifyInternal_accepts_honest", True),
      ("SlhLean/VerifyCorrect.lean", "theorem verifyExt_accepts_honest", True)]),
    ("WOTS+ antichain",
     "Strict inequality? Position < len? Full vectors including the checksum digits?",
     [("SlhLean/ChecksumBind.lean", "theorem horner_checksum_digits", True),
      ("SlhLean/ChecksumBind.lean", "theorem wots_digits_not_dominated", True),
      ("SlhLean/ChecksumBind.lean", "theorem wots_digits_rewind ", True),
      ("SlhLean/ChecksumBind.lean", "theorem wots_digits_rewind_128s", False)]),
    ("Merkle collision extractor — ADDRESSED (the hash the verifier runs)",
     "Hypothesis \"leaf differs or path differs\"; the same index and level on both sides; the witness "
     "records the address `mk (lvl+1) (idx/2)`. (`Security.lean` keeps the older unaddressed version.)",
     [("SlhLean/MerkleAddr.lean", "structure Collision", False),
      ("SlhLean/ExtractAddr.lean", "def extractCollision?", False),
      ("SlhLean/ExtractAddr.lean", "theorem extractCollision?_complete", True),
      ("SlhLean/VerifyCorrect.lean", "theorem xmssRoot_collision", True)]),
    ("Supporting definitions: parameters derived from the base fields", "",
     [("SlhLean/Verify.lean", "structure Params", False), ("SlhLean/Verify.lean", "def w : Nat", False),
      ("SlhLean/Verify.lean", "def len1 : Nat", False), ("SlhLean/Verify.lean", "def len2 : Nat", False),
      ("SlhLean/Verify.lean", "def mdBytes", False), ("SlhLean/Verify.lean", "def treeBits", False),
      ("SlhLean/Verify.lean", "def treeBytes", False), ("SlhLean/Verify.lean", "def leafBytes", False),
      ("SlhLean/Verify.lean", "def csumShift", False), ("SlhLean/Verify.lean", "def csumBytes", False),
      ("SlhLean/Wots.lean", "def ilogFuel", False), ("SlhLean/Wots.lean", "def ilog (", False),
      ("SlhLean/Wots.lean", "def wval", False), ("SlhLean/Wots.lean", "def len1 (n lgw", False),
      ("SlhLean/Wots.lean", "def len2 (n lgw", False), ("SlhLean/Wots.lean", "def wotsLen", False)]),
    ("Supporting definitions: encodings", "",
     [("SlhLean/Encoding.lean", "@[inline] def bitAt", False), ("SlhLean/Encoding.lean", "def bitsVal", False),
      ("SlhLean/Encoding.lean", "@[inline] def base2bFn", False), ("SlhLean/Encoding.lean", "def toInt", False),
      ("SlhLean/Instantiate.lean", "def beA", False), ("SlhLean/Verify.lean", "def concatUpTo", False),
      ("SlhLean/ChecksumBind.lean", "def horner", False)]),
    ("Supporting definitions: addresses and the hash instantiation (SHA2, n = 16)",
     "SHA-256 itself (`SlhLean/Sha256.lean`) is checked by NIST vectors, not meant for reading here.",
     [("SlhLean/Instantiate.lean", "def wotsAdrs", False), ("SlhLean/Instantiate.lean", "def wotsPkAdrs", False),
      ("SlhLean/Verify.lean", "def forsRootsAdrs", False), ("SlhLean/Verify.lean", "structure Hashes", False),
      ("SlhLean/Instantiate.lean", "def pad48", False), ("SlhLean/Instantiate.lean", "def slhF", False),
      ("SlhLean/Instantiate.lean", "def slhH", False), ("SlhLean/Instantiate.lean", "def slhT", False),
      ("SlhLean/HMsg.lean", "def mgf1", False), ("SlhLean/HMsg.lean", "def hMsg", False),
      ("SlhLean/Verify.lean", "def sha256H", False)]),
    ("Supporting definitions: the verifier layers between parseSig and the final comparison", "",
     [("SlhLean/Verify.lean", "def forsPkVerify", False), ("SlhLean/Verify.lean", "def wotsLeaf", False),
      ("SlhLean/Verify.lean", "def xmssRoot", False), ("SlhLean/Verify.lean", "def htRootRec", False),
      ("SlhLean/Verify.lean", "def htRoot (", False)]),
]


def grab(path, prefix, statement_only):
    lines = open(path).read().split("\n")
    i = next(k for k, l in enumerate(lines) if l.startswith(prefix))
    s = i
    if s > 0 and lines[s - 1].rstrip().endswith("-/"):  # include the doc comment right above
        while not lines[s - 1].lstrip().startswith("/--"):
            s -= 1
        s -= 1
    if statement_only:
        j = i
        while ":=" not in lines[j]:
            j += 1
        j += 1
    else:
        j = i + 1
        while j < len(lines) and not TOP.match(lines[j]):
            j += 1
        while j > i + 1 and lines[j - 1].strip() == "":
            j -= 1
    return s + 1, j, "\n".join(lines[s:j])


def render():
    out = ["# Statements to read — copied verbatim from the sources\n\n",
           "Generated by `tools/extract_fragments.py`; `--check` fails if this file and the sources diverge. ",
           "Each block is the exact source lines named above it. Blocks marked *statement* stop after `:=`.\n"]
    for title, ask, frags in ITEMS:
        out.append(f"\n## {title}\n")
        if ask:
            out.append(f"\n*Read for:* {ask}\n")
        for path, prefix, st in frags:
            a, b, text = grab(path, prefix, st)
            out.append(f"\n`{path}:{a}-{b}`{' *statement*' if st else ''}\n```lean\n{text}\n```\n")
    return "".join(out)


def main():
    text = render()
    # self-check: every block equals its source lines, and no block appears twice (a prefix that also
    # matches a longer name, e.g. `def htRoot` vs `def htRootRec`, silently picks the wrong definition)
    blocks = re.findall(r"\n`([^`:]+):(\d+)-(\d+)`[^\n]*\n```lean\n(.*?)\n```\n", text, re.S)
    labels = [(p, a, b) for p, a, b, _ in blocks]
    dups = sorted({l for l in labels if labels.count(l) > 1})
    if dups:
        print(f"internal error: duplicated blocks {dups} — make the prefix in ITEMS more specific")
        return 1
    for path, a, b, body in blocks:
        src = open(path).read().split("\n")
        if "\n".join(src[int(a) - 1:int(b)]) != body:
            print(f"internal error: block {path}:{a}-{b} does not match the source")
            return 1
    if "--check" in sys.argv:
        current = open(OUT).read()
        same = current == text
        print(f"{OUT}: {'up to date' if same else 'OUT OF DATE — rerun without --check'}")
        return 0 if same else 1
    open(OUT, "w").write(text)
    print(f"wrote {OUT}: {text.count('```lean')} blocks")
    return 0


if __name__ == "__main__":
    sys.exit(main())
