/-
  The SLH-DSA hypertree (FIPS 205 §7, Algorithm 12 `ht_verify`), in Lean 4 core, no Mathlib.

  The hypertree is a chain of d XMSS layers: the root computed at layer k is the message that
  layer k+1 signs, so the roots chain upward to the single hypertree public root. Each layer's
  correctness is `xmss_layer_correct` (Glue.lean). Here we fold those layers: if every layer, on
  the genuine root coming from below, reproduces that layer's genuine root, then the whole
  hypertree verifier reproduces the top genuine root. Correctness only; unforgeability is separate.
-/

import SlhLean.Glue

namespace SlhLean

variable {H : Type}

/-- The hypertree verifier: start from `base` (the message/FORS root), and at each layer apply that
    layer's verifier `layer k`, which maps the root coming from below to this layer's root. -/
def htRoot (layer : Nat → H → H) (base : H) : Nat → H
  | 0     => base
  | k + 1 => layer k (htRoot layer base k)

/-- **Hypertree correctness.** If
      • the bottom input is the genuine bottom root (`genRoot 0 = base`), and
      • every layer, on its genuine below-root, reproduces its genuine root
        (`layer k (genRoot k) = genRoot (k+1)` — exactly what `xmss_layer_correct` gives per layer),
    then after d layers the hypertree verifier reproduces the genuine top root `genRoot d`
    (the hypertree public key). Induction on the number of layers. -/
theorem ht_correct (layer : Nat → H → H) (genRoot : Nat → H) (base : H)
    (hbase : genRoot 0 = base)
    (hlayer : ∀ k, layer k (genRoot k) = genRoot (k + 1)) :
    ∀ d, htRoot layer base d = genRoot d := by
  intro d
  induction d with
  | zero => simp [htRoot, hbase]
  | succ k ih => simp [htRoot, ih, hlayer]

/-- Same statement specialised to the public root: the verifier's top root equals `genRoot d`,
    i.e. the hypertree public key, for a hypertree of `d` layers. -/
theorem ht_verify_correct (layer : Nat → H → H) (genRoot : Nat → H) (base : H) (d : Nat)
    (hbase : genRoot 0 = base)
    (hlayer : ∀ k, layer k (genRoot k) = genRoot (k + 1)) :
    htRoot layer base d = genRoot d :=
  ht_correct layer genRoot base hbase hlayer d

end SlhLean
