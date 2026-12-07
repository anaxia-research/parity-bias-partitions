# Parity bias for partitions separated by parity

Lean 4 formalization for the paper *Proof of a Parity Bias Conjecture for Partitions with Parts Separated by Parity* by Deep Bhattacharjee, Priyanka Samal and Catherine Demetriades.

The paper proves that q_ed^ou(2m) ≤ p(m) for every m ≥ 1, with equality only for m = 1 and m = 3, and hence that q_od^eu(n) > q_ed^ou(n) for every even n > 6.

## Results checked

| Statement in the paper | Lean theorem |
|---|---|
| Lemma 2.1: bracket identity in the telescoping proof of the Rogers–Fine special case | `ParityBias.telescoping_step` |
| Proposition 4.3: Faulhaber class sums and their expansion | `ParityBias.classSum_eq`, `ParityBias.classSum_expansion` |
| Proposition 4.3: assembly of the exact formula for z(k), even and odd k | `ParityBias.even_assembly`, `ParityBias.odd_assembly` |
| Lemma 4.4: the slope bound \|g₁\| ≤ 5/36 for all fractional parts | `ParityBias.g1Even_bound`, `ParityBias.g1Odd_bound` |
| Lemma 4.5: the cubic bound \|4u³ − 6u² + u\| ≤ 1.045 on [0,1] | `ParityBias.cubic_bound` |
| Lemma 4.1: b_n − a_n = n + 1 and a_{n+2} − b_n = 5n + 10 | `ParityBias.bExp_sub_aExp`, `ParityBias.aExp_succ_succ` |
| Lemma 3.3: Abel summation step | `ParityBias.abel_lower` |
| Proposition 5.5: 1 − 5√12π/72 ≥ 0.2442 | `ParityBias.main_constant` |
| Section 6: the final inequality for J ≥ 5000 | `ParityBias.final_inequality` |

All theorems depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see `ParityBias/Axioms.lean`.

## Build

```
lake exe cache get
lake build
lake env lean ParityBias/Axioms.lean
```

Lean `v4.24.0`, Mathlib `v4.24.0`.
