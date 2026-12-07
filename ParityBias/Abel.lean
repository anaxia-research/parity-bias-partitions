import Mathlib

/-!
# Abel summation step, the cubic `h`, interleaving, and the final inequality
-/

namespace ParityBias

open Finset

/-- If the weights satisfy `w₀ = 1`, `w₁ = -1`, `w₂ = 1`, `wᵢ ≥ 0` for `i ≥ 3`, and the
double partial sums are nonnegative, then the convolution is at least
`D2 m - D2 (m-1) + D2 (m-2)`. -/
theorem abel_lower (w D2 : ℕ → ℝ) (n : ℕ) (hw0 : w 0 = 1) (hw1 : w 1 = -1) (hw2 : w 2 = 1)
    (hw : ∀ i, 3 ≤ i → 0 ≤ w i) (hD : ∀ j, 0 ≤ D2 j) :
    (D2 (n + 2) - D2 (n + 1)) + D2 n
      ≤ ∑ i ∈ range (n + 3), w i * D2 (n + 2 - i) := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ']
  have hrest : 0 ≤ ∑ i ∈ range n, w (i + 1 + 1 + 1) * D2 (n + 2 - (i + 1 + 1 + 1)) :=
    sum_nonneg fun i _ => mul_nonneg (hw _ (by omega)) (hD _)
  simp only [hw0, hw1, hw2]
  have e1 : n + 2 - (0 + 1 + 1) = n := by omega
  have e2 : n + 2 - (0 + 1) = n + 1 := by omega
  rw [e1, e2]
  simp only [Nat.sub_zero]
  linarith

/-- The pentagonal-type exponents `a_n = (n+1)(3n+2)/2`, `b_n = (n+1)(3n+4)/2`. -/
def aExp (n : ℕ) : ℕ := (n + 1) * (3 * n + 2) / 2
def bExp (n : ℕ) : ℕ := (n + 1) * (3 * n + 4) / 2

theorem bExp_sub_aExp (n : ℕ) : bExp n = aExp n + (n + 1) := by
  unfold aExp bExp
  have h1 : (n + 1) * (3 * n + 4) = (n + 1) * (3 * n + 2) + 2 * (n + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem aExp_succ_succ (n : ℕ) : aExp (n + 2) = bExp n + (5 * n + 10) := by
  unfold aExp bExp
  have h1 : (n + 2 + 1) * (3 * (n + 2) + 2) = (n + 1) * (3 * n + 4) + 2 * (5 * n + 10) := by
    ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- The cubic `h(x) = 4x^3 - 6x^2 + x` is bounded by `1.045` on `[0,1]`. -/
theorem cubic_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |4 * x ^ 3 - 6 * x ^ 2 + x| ≤ 1.045 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (x - 0.908), mul_nonneg h0 (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  · nlinarith [sq_nonneg (x - 0.092), mul_nonneg h0 (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- The main constant: `1 - (5/72) √12 π ≥ 0.2442`. -/
theorem main_constant : (0.2442 : ℝ) ≤ 1 - (5 / 72) * Real.sqrt 12 * Real.pi := by
  have hs : Real.sqrt 12 < 3.46411 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp := Real.pi_lt_d4
  have hs0 : 0 ≤ Real.sqrt 12 := Real.sqrt_nonneg _
  have hp0 : 0 < Real.pi := Real.pi_pos
  nlinarith [mul_lt_mul'' hs hp hs0 hp0.le]

/-- The final inequality: for `J ≥ 5000`,
`0.2442 J - 13.5 √J - 5 ≥ 2 √(J+2) + 1/2`. -/
theorem final_inequality (J : ℝ) (hJ : 5000 ≤ J) :
    2 * Real.sqrt (J + 2) + 1 / 2 ≤ 0.2442 * J - 13.5 * Real.sqrt J - 5 := by
  set t := Real.sqrt J with ht
  have hJ0 : 0 ≤ J := by linarith
  have htt : t * t = J := Real.mul_self_sqrt hJ0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht70 : 70 ≤ t := by
    rw [ht, Real.le_sqrt (by norm_num) hJ0]; linarith
  have hsq : Real.sqrt (J + 2) ≤ t + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  nlinarith
