import Mathlib

/-!
# Class sums along a residue class modulo 4

For `e(x) = (3x^2 + βx + γ)/2` and a residue `c`, the sum
`∑_{j < M} ((k - e(4j+c))/2 + 1)` has a closed form (Faulhaber); substituting
`M = (ν - c)/4 + 1 - φ` and `k = e(ν)` gives the expansion used in the paper.
-/

namespace ParityBias

/-- The quadratic `e(x) = (3x^2+βx+γ)/2`. -/
def e (β γ x : ℚ) : ℚ := (3 * x ^ 2 + β * x + γ) / 2

/-- Closed form of the class sum, as a polynomial in `M`. -/
def classSumClosed (β γ c k M : ℚ) : ℚ :=
  M * (k / 2 + 1) - (1 / 4) *
    (3 * (16 * ((M - 1) * M * (2 * M - 1) / 6) + 8 * c * (M * (M - 1) / 2) + c ^ 2 * M)
      + β * (4 * (M * (M - 1) / 2) + c * M) + γ * M)

theorem classSum_eq (β γ c k : ℚ) (M : ℕ) :
    (∑ j ∈ Finset.range M, ((k - e β γ (4 * (j : ℚ) + c)) / 2 + 1))
      = classSumClosed β γ c k M := by
  induction M with
  | zero => simp [classSumClosed]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [classSumClosed, e]
    push_cast
    ring

/-- Expansion of the class sum after the substitution `M = (ν-c)/4 + 1 - φ`, `k = e(ν)`. -/
theorem classSum_expansion (β γ c ν φ : ℚ) :
    classSumClosed β γ c (e β γ ν) ((ν - c) / 4 + 1 - φ)
      = ν ^ 3 / 8 + ν ^ 2 * (β - 6 * c + 12) / 32
        - ν * (β * c - 2 * β + 4 + 48 * (φ ^ 2 - φ)) / 16
        + (c + 4 * φ - 4) * (β * c - 4 * β * φ + 2 * c ^ 2 - 8 * c * φ - 4 * c
            + 32 * φ ^ 2 - 16 * φ - 8) / 32 := by
  simp only [classSumClosed, e]
  ring

/-- `ψ(x) = x^2 - x` and `h(x) = 4x^3 - 6x^2 + x`. -/
def psi (x : ℚ) : ℚ := x ^ 2 - x
def hh (x : ℚ) : ℚ := 4 * x ^ 3 - 6 * x ^ 2 + x

/-- Even `k`: the four class sums combine to `(2/3)k + s g₁ + g₀` (here `k = (s^2-1)/24`,
`ν_a = (s-5)/6`, `ν_b = (s-7)/6`). -/
theorem even_assembly (s k p2 p3 q0 q3 : ℚ) (hk : k = (s ^ 2 - 1) / 24) :
    (k / 2 + 1)
      - classSumClosed 5 2 2 k (((s - 5) / 6 - 2) / 4 + 1 - p2)
      - classSumClosed 5 2 3 k (((s - 5) / 6 - 3) / 4 + 1 - p3)
      + classSumClosed 7 4 0 k (((s - 7) / 6 - 0) / 4 + 1 - q0)
      + classSumClosed 7 4 3 k (((s - 7) / 6 - 3) / 4 + 1 - q3)
      = (2 / 3) * k + s * ((psi p2 + psi p3 - psi q0 - psi q3) / 2)
        + (-hh p2 - hh p3 + hh q0 + hh q3 + 50 / 27) := by
  subst hk
  simp only [classSumClosed, psi, hh]
  ring

/-- Odd `k`: the four class sums combine to `-(2/3)k + s g₁ + g₀`. -/
theorem odd_assembly (s k p0 p1 q1 q2 : ℚ) (hk : k = (s ^ 2 - 1) / 24) :
    -((k + 1)
      - classSumClosed 5 2 0 k (((s - 5) / 6 - 0) / 4 + 1 - p0)
      - classSumClosed 5 2 1 k (((s - 5) / 6 - 1) / 4 + 1 - p1)
      + classSumClosed 7 4 1 k (((s - 7) / 6 - 1) / 4 + 1 - q1)
      + classSumClosed 7 4 2 k (((s - 7) / 6 - 2) / 4 + 1 - q2))
      = -(2 / 3) * k + s * ((-psi p0 - psi p1 + psi q1 + psi q2) / 2)
        + (hh p0 + hh p1 - hh q1 - hh q2 + 4 / 27) := by
  subst hk
  simp only [classSumClosed, psi, hh]
  ring

end ParityBias
