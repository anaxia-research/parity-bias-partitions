import Mathlib

/-!
# The slope bound `|g₁| ≤ 5/36`

`g₁` is built from the fractional parts `α_c = {φ - c/4}` and `β_c = {φ - 1/12 - c/4}`
and `ψ(x) = x^2 - x`. On each interval `[i/12, (i+1)/12)` every fractional part is
an explicit affine function of `φ`, and the quadratic terms cancel.
-/

namespace ParityBias

lemma fract_of (x : ℝ) (m : ℤ) (h0 : 0 ≤ x + m) (h1 : x + m < 1) :
    Int.fract x = x + m := by
  rw [Int.fract_eq_iff]
  exact ⟨h0, h1, ⟨-m, by push_cast; ring⟩⟩

/-- `ψ(x) = x^2 - x`. -/
def psiR (x : ℝ) : ℝ := x ^ 2 - x

/-- The slope coefficient for even `k`. -/
noncomputable def g1Even (φ : ℝ) : ℝ :=
  (psiR (Int.fract (φ - 2/4)) + psiR (Int.fract (φ - 3/4))
    - psiR (Int.fract (φ - 1/12 - 0/4)) - psiR (Int.fract (φ - 1/12 - 3/4))) / 2

/-- The slope coefficient for odd `k`. -/
noncomputable def g1Odd (φ : ℝ) : ℝ :=
  (-psiR (Int.fract (φ - 0/4)) - psiR (Int.fract (φ - 1/4))
    + psiR (Int.fract (φ - 1/12 - 1/4)) + psiR (Int.fract (φ - 1/12 - 2/4))) / 2

lemma g1Even_piece0 (φ : ℝ) (hl : (0/12 : ℝ) ≤ φ) (hu : φ < (1/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece1 (φ : ℝ) (hl : (1/12 : ℝ) ≤ φ) (hu : φ < (2/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece2 (φ : ℝ) (hl : (2/12 : ℝ) ≤ φ) (hu : φ < (3/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece3 (φ : ℝ) (hl : (3/12 : ℝ) ≤ φ) (hu : φ < (4/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece4 (φ : ℝ) (hl : (4/12 : ℝ) ≤ φ) (hu : φ < (5/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece5 (φ : ℝ) (hl : (5/12 : ℝ) ≤ φ) (hu : φ < (6/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece6 (φ : ℝ) (hl : (6/12 : ℝ) ≤ φ) (hu : φ < (7/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece7 (φ : ℝ) (hl : (7/12 : ℝ) ≤ φ) (hu : φ < (8/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece8 (φ : ℝ) (hl : (8/12 : ℝ) ≤ φ) (hu : φ < (9/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece9 (φ : ℝ) (hl : (9/12 : ℝ) ≤ φ) (hu : φ < (10/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece10 (φ : ℝ) (hl : (10/12 : ℝ) ≤ φ) (hu : φ < (11/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Even_piece11 (φ : ℝ) (hl : (11/12 : ℝ) ≤ φ) (hu : φ < (12/12 : ℝ)) : |g1Even φ| ≤ 5/36 := by
  unfold g1Even psiR
  rw [fract_of (φ - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 3/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 3/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

theorem g1Even_bound (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ < 1) : |g1Even φ| ≤ 5/36 := by
  rcases lt_or_ge φ (1/12) with hu | hl1
  · exact g1Even_piece0 φ (by linarith) hu
  rcases lt_or_ge φ (2/12) with hu | hl2
  · exact g1Even_piece1 φ hl1 hu
  rcases lt_or_ge φ (3/12) with hu | hl3
  · exact g1Even_piece2 φ hl2 hu
  rcases lt_or_ge φ (4/12) with hu | hl4
  · exact g1Even_piece3 φ hl3 hu
  rcases lt_or_ge φ (5/12) with hu | hl5
  · exact g1Even_piece4 φ hl4 hu
  rcases lt_or_ge φ (6/12) with hu | hl6
  · exact g1Even_piece5 φ hl5 hu
  rcases lt_or_ge φ (7/12) with hu | hl7
  · exact g1Even_piece6 φ hl6 hu
  rcases lt_or_ge φ (8/12) with hu | hl8
  · exact g1Even_piece7 φ hl7 hu
  rcases lt_or_ge φ (9/12) with hu | hl9
  · exact g1Even_piece8 φ hl8 hu
  rcases lt_or_ge φ (10/12) with hu | hl10
  · exact g1Even_piece9 φ hl9 hu
  rcases lt_or_ge φ (11/12) with hu | hl11
  · exact g1Even_piece10 φ hl10 hu
  exact g1Even_piece11 φ hl11 (by linarith)

lemma g1Odd_piece0 (φ : ℝ) (hl : (0/12 : ℝ) ≤ φ) (hu : φ < (1/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece1 (φ : ℝ) (hl : (1/12 : ℝ) ≤ φ) (hu : φ < (2/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece2 (φ : ℝ) (hl : (2/12 : ℝ) ≤ φ) (hu : φ < (3/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece3 (φ : ℝ) (hl : (3/12 : ℝ) ≤ φ) (hu : φ < (4/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (1) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece4 (φ : ℝ) (hl : (4/12 : ℝ) ≤ φ) (hu : φ < (5/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece5 (φ : ℝ) (hl : (5/12 : ℝ) ≤ φ) (hu : φ < (6/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece6 (φ : ℝ) (hl : (6/12 : ℝ) ≤ φ) (hu : φ < (7/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (1) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece7 (φ : ℝ) (hl : (7/12 : ℝ) ≤ φ) (hu : φ < (8/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece8 (φ : ℝ) (hl : (8/12 : ℝ) ≤ φ) (hu : φ < (9/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece9 (φ : ℝ) (hl : (9/12 : ℝ) ≤ φ) (hu : φ < (10/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece10 (φ : ℝ) (hl : (10/12 : ℝ) ≤ φ) (hu : φ < (11/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

lemma g1Odd_piece11 (φ : ℝ) (hl : (11/12 : ℝ) ≤ φ) (hu : φ < (12/12 : ℝ)) : |g1Odd φ| ≤ 5/36 := by
  unfold g1Odd psiR
  rw [fract_of (φ - 0/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 1/4) (0) (by push_cast; linarith) (by push_cast; linarith), fract_of (φ - 1/12 - 2/4) (0) (by push_cast; linarith) (by push_cast; linarith)]
  rw [abs_le]; push_cast
  constructor <;> ring_nf <;> linarith

theorem g1Odd_bound (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ < 1) : |g1Odd φ| ≤ 5/36 := by
  rcases lt_or_ge φ (1/12) with hu | hl1
  · exact g1Odd_piece0 φ (by linarith) hu
  rcases lt_or_ge φ (2/12) with hu | hl2
  · exact g1Odd_piece1 φ hl1 hu
  rcases lt_or_ge φ (3/12) with hu | hl3
  · exact g1Odd_piece2 φ hl2 hu
  rcases lt_or_ge φ (4/12) with hu | hl4
  · exact g1Odd_piece3 φ hl3 hu
  rcases lt_or_ge φ (5/12) with hu | hl5
  · exact g1Odd_piece4 φ hl4 hu
  rcases lt_or_ge φ (6/12) with hu | hl6
  · exact g1Odd_piece5 φ hl5 hu
  rcases lt_or_ge φ (7/12) with hu | hl7
  · exact g1Odd_piece6 φ hl6 hu
  rcases lt_or_ge φ (8/12) with hu | hl8
  · exact g1Odd_piece7 φ hl7 hu
  rcases lt_or_ge φ (9/12) with hu | hl9
  · exact g1Odd_piece8 φ hl8 hu
  rcases lt_or_ge φ (10/12) with hu | hl10
  · exact g1Odd_piece9 φ hl9 hu
  rcases lt_or_ge φ (11/12) with hu | hl11
  · exact g1Odd_piece10 φ hl10 hu
  exact g1Odd_piece11 φ hl11 (by linarith)

end ParityBias
