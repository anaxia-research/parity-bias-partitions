import Mathlib

/-!
# The telescoping step in the Rogers–Fine identity

Write `d n` for the `n`-th term `(aq;q)_n (-a)^n t^{2n} q^{(3n^2+n)/2} / (tq;q)_n`.
The key step of the proof of the special case of the Rogers–Fine identity
used in the paper is the identity
`(1 - t) c_n(t) + a t q c_n(tq) = d_n - d_{n+1}`,
which, after dividing by `d_n`, is the rational identity below.
-/

namespace ParityBias

/-- The ratio form of the telescoping step: with `x = q^n`, the three terms
`(1-t)c_n(t)/d_n`, `atq c_n(tq)/d_n` and `-d_{n+1}/d_n` satisfy the identity. -/
theorem telescoping_step {K : Type*} [Field K] (a t q x : K)
    (h : 1 - t * q * x ≠ 0) :
    (1 - a * t * q * x ^ 2)
      + a * t * q * x ^ 2 * (1 - a * t * q ^ 2 * x ^ 2) / (1 - t * q * x)
      = 1 - (-a) * t ^ 2 * q ^ 2 * x ^ 3 * (1 - a * q * x) / (1 - t * q * x) := by
  field_simp
  ring

/-- The functional equation `(1 - t) L(t) = 1 - a t q L(tq)` holds coefficientwise for
`L(t) = ∑ (aq;q)_n t^n`: the `n`-th coefficient identity. -/
theorem functional_eq_coeff {R : Type*} [CommRing R] (a q P : R) (n : ℕ) :
    P * (1 - a * q ^ (n + 1)) - P = - a * q * q ^ n * P := by
  ring

end ParityBias
