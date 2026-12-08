/-
  Capstone: correctness of the FORS + hypertree SKELETON of the SLH-DSA verifier, in Lean 4 core,
  no Mathlib.

  SCOPE / HONEST LIMITS. This is NOT full FIPS 205 `slh_verify`. The model deliberately abstracts
  away exactly the parts where real bugs live: ADRS, H_msg, the digest split into
  (md, idx_tree, idx_leaf), base_2b, the WOTS+ checksum, and byte order. With those out of the
  model, the theorem below is correctness of the structural skeleton "FORS → hypertree", not of
  SLH-DSA as standardised. And it is COMPLETENESS only (honest signature ⇒ accepts); a device
  verifier actually needs the opposite — rejection of bad signatures — which this does not cover.

  The verifier skeleton: (1) recompute the FORS public key from message + FORS signature (Fors.lean);
  (2) feed it as the hypertree base and climb to the top root (Hypertree.lean, each layer being
  Glue.xmss_layer_correct). We compose the two.
-/

import SlhLean.Fors
import SlhLean.Hypertree

namespace SlhLean

variable {H : Type}

/-- **Correctness of the FORS + hypertree skeleton (honest-signer / completeness only).**
    Given, for the FORS layer: a valid leaf index per tree (`fidx t < 2^a`), genuine leaves and
    auth paths; and for the hypertree: the genuine root chain `genRoot` whose bottom is the FORS
    public key (`hbase`) and whose every layer is honest (`hlayer`, i.e. `xmss_layer_correct` per
    layer) — the verifier, computing the FORS public key and then climbing the d hypertree layers,
    reconstructs exactly the genuine top root `genRoot d`. NOT FIPS 205 SLH-DSA: no ADRS, no H_msg,
    no digest split, no base_2b/checksum (see the file header). -/
theorem fors_hypertree_correct
    (compress : (Nat → H) → H) (forsHsh : Nat → H → H → H) (forsLeaf : Nat → Nat → H) (a : Nat)
    (fidx : Nat → Nat) (hfidx : ∀ t, fidx t < 2 ^ a)
    (layer : Nat → H → H) (genRoot : Nat → H) (d : Nat)
    (hbase : genRoot 0 = forsPk compress forsHsh forsLeaf a)
    (hlayer : ∀ k, layer k (genRoot k) = genRoot (k + 1)) :
    htRoot layer
        (compress (fun t => computeRoot (forsHsh t) a (fidx t)
            (fun j => node (forsHsh t) (forsLeaf t) j (sibPos (fidx t / 2 ^ j)))
            (node (forsHsh t) (forsLeaf t) 0 (fidx t))))
        d
      = genRoot d := by
  -- FORS: the recomputed public key is the genuine FORS public key
  rw [fors_verify_correct compress forsHsh forsLeaf a fidx hfidx]
  -- hypertree: fold the d honest layers from that base up to the genuine top root
  exact ht_correct layer genRoot (forsPk compress forsHsh forsLeaf a) hbase hlayer d

end SlhLean
