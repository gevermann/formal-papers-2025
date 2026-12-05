module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicola Mastronardi, Marc Van Barel, Raf Vandebril, and Paul Van Dooren,
   "On computing the zeros of a class of Sobolev orthogonal polynomials",
   arXiv:2503.20567v1 (2025-03-26), https://arxiv.org/abs/2503.20567v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical definitions, theorems, and proofs formalized in Lean 4 with
   documented statement repairs; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Papers.arxiv_2503_20567.GeneralizedEigenvalue

/-!
# Comrade Matrix Symmetrization and Rank-One Decomposition

This module formalizes the diagonal similarity transformation that symmetrizes the main
tridiagonal part of the Hessenberg-plus-spike matrix `sobolevX α κ n` into the comrade
matrix `sobolevComradeC α κ n = D_n X_n D_n⁻¹`, using 0-based indexing (`Fin n`, `k : ℕ`)
matching the source paper's 1-based diagonal entries `\delta_1, \dots, \delta_n` (`δ_k` in
0-based indexing equals `\delta_{k+1}` in 1-based indexing). Under `-1 ≤ α` and `-1 ≤ κ`, all
scaling entries `sobolevDelta α κ k` are strictly positive and `sobolevComradeC α κ n` decomposes
as a real symmetric tridiagonal matrix `sobolevSymTridiagT α κ n` plus a rank-one column-zero
spike `vecMulVec (sobolevSpikeW α κ n) e_0`. Under `-1 < α` and `-1 < κ`, the roots and spectrum
of `sobolevComradeC α κ n` coincide with those of `sobolevHypergeometricPoly ℝ α κ n`, and its
determinant is strictly positive.

## Main declarations

* `sobolevDelta`, `sobolevDelta_def`, `sobolevDelta_zero`,
  `sobolevDelta_one`, `sobolevDelta_succ_of_one_le`, `sobolevDelta_pos`,
  `sobolevDelta_ne_zero`, `sobolevDelta_succ_eq_mul_sqrt_ratio`,
  `sobolevDiagScaling`, `sobolevDiagScaling_def`,
  `sobolevDiagScaling_apply`, `isUnit_sobolevDiagScaling`,
  `det_sobolevDiagScaling_ne_zero`, `sobolevDiagScaling_inv`: diagonal scaling
  factors `δ_k` and diagonal matrix `D_n`.
* `sobolevComradeC`, `sobolevComradeC_def`, `sobolevComradeC_apply_mul_inv`,
  `sobolevComradeC_apply`, `sobolevComradeOffDiag`,
  `sobolevComradeOffDiag_def`, `sobolevComradeOffDiag_zero`,
  `sobolevComradeOffDiag_of_pos`, `sobolevComradeOffDiag_neg_of_neg_one_lt`,
  `sobolevComradeOffDiag_eq_neg_sqrt_mul`, `sobolevSymTridiagT`,
  `sobolevSymTridiagT_def`, `isSymm_sobolevSymTridiagT`,
  `isHermitian_sobolevSymTridiagT`, `sobolevSpikeW`, `sobolevSpikeW_def`,
  `sobolevSpikeW_apply`, `sobolevSpikeW_zero`, `sobolevSpikeW_one`,
  `sobolevSpikeW_of_two_le`, `sobolevSpikeW_eq_sub_col_zero`,
  `sobolevComradeC_eq_symTridiagT_add_rankOne`,
  `sobolevComradeC_eq_symTridiagT_add_vecMulVec_single`: comrade matrix `C_n`, repaired
  symmetric tridiagonal matrix `T_n`, repaired spike vector `w_1`, and rank-one decomposition.
* `charpoly_sobolevComradeC_eq_charpoly_sobolevX`, `charpoly_sobolevComradeC_eq`,
  `eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevComradeC`,
  `roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevComradeC`,
  `det_sobolevX_eq`, `det_sobolevComradeC_eq`, `det_sobolevComradeC_pos`,
  `isUnit_det_sobolevComradeC`: characteristic polynomial, spectrum, root-multiset, and
  determinant formulas.
* `sobolevComrade_fin_three_witness`, `sobolevComrade_positiveSqrt_counterexample`,
  `sobolevComrade_middleMatrix_counterexample`,
  `sobolevComrade_doubleScaledW_counterexample`: concrete `n = 3, α = 1, κ = 1` witness
  and counterexamples to the three source statement discrepancies.

## Source correspondence

* `Sobolev_hypergeometric_A.tex` (`arXiv:2503.20567v1`, lines
  716–825):
  - Eq. (7) (lines 721–783): `sobolevComradeC`, `sobolevComradeOffDiag`,
    `sobolevSymTridiagT`, `sobolevSpikeW`, `sobolevComradeC_eq_symTridiagT_add_rankOne`,
    `sobolevComradeC_eq_symTridiagT_add_vecMulVec_single`.
  - Eq. (8) (lines 784–820): `sobolevDelta`, `sobolevDelta_succ_eq_mul_sqrt_ratio`,
    `sobolevComradeOffDiag_eq_neg_sqrt_mul`, `sobolevDiagScaling`.
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped Nat

namespace Papers.«arxiv_2503_20567»

/-! ### Section 1: Diagonal Symmetrization Scaling -/

section DiagonalScaling

/-- The `k`-th diagonal scaling entry `δ_k` (0-based, matching the paper's 1-based `\delta_{k+1}`)
that symmetrizes the main tridiagonal part of `sobolevX α κ n`. -/
noncomputable def sobolevDelta (α κ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    sobolevDelta α κ (k + 1) *
      Real.sqrt ((((k : ℝ) + 2 + α) / ((k : ℝ) + 2)) * (((k : ℝ) + 2 + κ) / ((k : ℝ) + 2)))

/-- Definitional expansion of `sobolevDelta`. -/
theorem sobolevDelta_def (α κ : ℝ) (k : ℕ) :
    sobolevDelta α κ k =
      match k with
      | 0 => 1
      | 1 => 1
      | m + 2 =>
        sobolevDelta α κ (m + 1) *
          Real.sqrt ((((m : ℝ) + 2 + α) / ((m : ℝ) + 2)) *
            (((m : ℝ) + 2 + κ) / ((m : ℝ) + 2))) := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value `sobolevDelta α κ 0 = 1`. -/
@[simp, grind =]
theorem sobolevDelta_zero (α κ : ℝ) : sobolevDelta α κ 0 = 1 := rfl

/-- Base value `sobolevDelta α κ 1 = 1`. -/
@[simp, grind =]
theorem sobolevDelta_one (α κ : ℝ) : sobolevDelta α κ 1 = 1 := rfl

/-- Recurrence step for `sobolevDelta α κ (k + 1)` when `1 ≤ k`. -/
theorem sobolevDelta_succ_of_one_le (α κ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sobolevDelta α κ (k + 1) =
      sobolevDelta α κ k *
        Real.sqrt ((((k : ℝ) + 1 + α) / ((k : ℝ) + 1)) * (((k : ℝ) + 1 + κ) / ((k : ℝ) + 1))) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [sobolevDelta_def]
    push_cast
    ring_nf

/-- For `-1 ≤ α` and `-1 ≤ κ`, every scaling entry `sobolevDelta α κ k` is strictly positive. -/
theorem sobolevDelta_pos {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (k : ℕ) :
    0 < sobolevDelta α κ k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [sobolevDelta_zero]; norm_num
  | one => rw [sobolevDelta_one]; norm_num
  | more m _ ih1 =>
    rw [sobolevDelta_def]
    refine mul_pos ih1 (Real.sqrt_pos.mpr ?_)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have ha : (0 : ℝ) < (m : ℝ) + 2 + α := by linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 + κ := by linarith
    exact mul_pos (div_pos ha hden) (div_pos hk hden)

/-- For `-1 ≤ α` and `-1 ≤ κ`, every scaling entry `sobolevDelta α κ k` is nonzero. -/
theorem sobolevDelta_ne_zero {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (k : ℕ) :
    sobolevDelta α κ k ≠ 0 :=
  (sobolevDelta_pos hα hκ k).ne'

/-- Ratio recurrence connecting `sobolevDelta α κ (k + 1)` to the off-diagonal entries
`sobolevX α κ n ⟨k, _⟩ ⟨k + 1, hk2⟩` and `sobolevX α κ n ⟨k + 1, hk2⟩ ⟨k, _⟩` when `1 ≤ k` and
`k + 1 < n`. -/
theorem sobolevDelta_succ_eq_mul_sqrt_ratio (α κ : ℝ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    sobolevDelta α κ (k + 1) =
      sobolevDelta α κ k *
        Real.sqrt (sobolevX α κ n ⟨k, Nat.lt_of_succ_lt hk2⟩ ⟨k + 1, hk2⟩ /
          sobolevX α κ n ⟨k + 1, hk2⟩ ⟨k, Nat.lt_of_succ_lt hk2⟩) := by
  rw [sobolevDelta_succ_of_one_le α κ hk1, sobolevX_apply_superdiag α κ hk2,
    sobolevX_apply_subdiag α κ hk1 hk2]
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  congr 2
  field_simp [hk_ne]

/-- The `n × n` diagonal scaling matrix `diag(δ_0, ..., δ_{n-1})`. -/
noncomputable def sobolevDiagScaling (α κ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i ↦ sobolevDelta α κ i.1

/-- Definitional expansion of `sobolevDiagScaling`. -/
theorem sobolevDiagScaling_def (α κ : ℝ) (n : ℕ) :
    sobolevDiagScaling α κ n = diagonal fun i ↦ sobolevDelta α κ i.1 := rfl

/-- Entrywise formula for `sobolevDiagScaling`. -/
@[simp, grind =]
theorem sobolevDiagScaling_apply (α κ : ℝ) (n : ℕ) (i j : Fin n) :
    sobolevDiagScaling α κ n i j = if i = j then sobolevDelta α κ i.1 else 0 := by
  simp [sobolevDiagScaling_def, diagonal_apply]

/-- For `-1 ≤ α` and `-1 ≤ κ`, `sobolevDiagScaling α κ n` is a unit in `Matrix (Fin n) (Fin n) ℝ`.
-/
theorem isUnit_sobolevDiagScaling {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (n : ℕ) :
    IsUnit (sobolevDiagScaling α κ n) := by
  rw [sobolevDiagScaling_def, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact (sobolevDelta_ne_zero hα hκ i.1).isUnit

/-- For `-1 ≤ α` and `-1 ≤ κ`, the determinant of `sobolevDiagScaling α κ n` is nonzero. -/
theorem det_sobolevDiagScaling_ne_zero {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (n : ℕ) :
    (sobolevDiagScaling α κ n).det ≠ 0 := by
  rw [sobolevDiagScaling_def, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sobolevDelta_ne_zero hα hκ i.1

/-- For `-1 ≤ α` and `-1 ≤ κ`,
`(sobolevDiagScaling α κ n)⁻¹ = diagonal fun i ↦ (sobolevDelta α κ i.1)⁻¹`. -/
theorem sobolevDiagScaling_inv {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (n : ℕ) :
    (sobolevDiagScaling α κ n)⁻¹ = diagonal fun i ↦ (sobolevDelta α κ i.1)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [sobolevDiagScaling_def, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (sobolevDelta_ne_zero hα hκ i.1)]
  · simp [hij]

end DiagonalScaling

/-! ### Section 2: Comrade Matrix, Symmetric Tridiagonal Part, and Rank-One Decomposition -/

section ComradeDecomposition

/-- The symmetrized comrade matrix `C_n = D_n X_n D_n⁻¹` formed by diagonal similarity scaling of
`sobolevX α κ n`. -/
noncomputable def sobolevComradeC (α κ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sobolevDiagScaling α κ n * sobolevX α κ n * (sobolevDiagScaling α κ n)⁻¹

/-- Definitional expansion of `sobolevComradeC`. -/
theorem sobolevComradeC_def (α κ : ℝ) (n : ℕ) :
    sobolevComradeC α κ n =
      sobolevDiagScaling α κ n * sobolevX α κ n * (sobolevDiagScaling α κ n)⁻¹ := rfl

/-- Entrywise similarity formula for `-1 ≤ α` and `-1 ≤ κ`:
`sobolevComradeC α κ n i j = sobolevDelta α κ i.1 * sobolevX α κ n i j * (sobolevDelta α κ j.1)⁻¹`.
-/
theorem sobolevComradeC_apply_mul_inv {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    (n : ℕ) (i j : Fin n) :
    sobolevComradeC α κ n i j =
      sobolevDelta α κ i.1 * sobolevX α κ n i j * (sobolevDelta α κ j.1)⁻¹ := by
  rw [sobolevComradeC_def, sobolevDiagScaling_inv hα hκ, sobolevDiagScaling_def,
    Matrix.mul_assoc, diagonal_mul, mul_diagonal]
  ring

private lemma delta_sqrt_rad {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((((k : ℝ) + 1 + α) / ((k : ℝ) + 1)) * (((k : ℝ) + 1 + κ) / ((k : ℝ) + 1))) =
      Real.sqrt (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) / ((k : ℝ) + 1) := by
  have hk_nat : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have ha : (0 : ℝ) < (k : ℝ) + 1 + α := by linarith
  have hkp : (0 : ℝ) < (k : ℝ) + 1 + κ := by linarith
  have hprod : 0 < ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ) := mul_pos ha hkp
  rw [div_mul_div_comm, ← sq, Real.sqrt_div hprod.le, Real.sqrt_sq hd.le]

private lemma delta_ratio_superdiag {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    {k : ℕ} (hk : 1 ≤ k) :
    sobolevDelta α κ k *
        (-(((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) / ((k : ℝ) + 1)) *
        (sobolevDelta α κ (k + 1))⁻¹ =
      -Real.sqrt (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) := by
  have hdk : sobolevDelta α κ k ≠ 0 := sobolevDelta_ne_zero hα hκ k
  have hk_nat : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hprod : 0 < ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ) := mul_pos (by linarith) (by linarith)
  rw [sobolevDelta_succ_of_one_le α κ hk, delta_sqrt_rad hα hκ hk]
  have hsq : Real.sqrt (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) ^ 2 =
      ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ) := Real.sq_sqrt hprod.le
  have hsqrt_ne : Real.sqrt (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hprod).ne'
  field_simp [hdk, hd.ne', hsqrt_ne]
  rw [hsq]

private lemma delta_ratio_subdiag {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    {k : ℕ} (hk : 1 ≤ k) :
    sobolevDelta α κ (k + 1) * (-((k : ℝ) + 1)) * (sobolevDelta α κ k)⁻¹ =
      -Real.sqrt (((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + κ)) := by
  have hdk : sobolevDelta α κ k ≠ 0 := sobolevDelta_ne_zero hα hκ k
  have hk_nat : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [sobolevDelta_succ_of_one_le α κ hk, delta_sqrt_rad hα hκ hk]
  field_simp [hdk, hd.ne']

/-- Explicit entrywise formula for `sobolevComradeC α κ n` under `-1 ≤ α` and `-1 ≤ κ`. -/
theorem sobolevComradeC_apply {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    (n : ℕ) (i j : Fin n) :
    sobolevComradeC α κ n i j =
      if j.1 = 0 then
        if i.1 = 0 then (α + 1) * (κ + 1)
        else if i.1 = 1 then α * κ / 2 - 1
        else sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1))
      else if j.1 = i.1 + 1 then
        if i.1 = 0 then -((α + 1) * (κ + 1))
        else -Real.sqrt (((i.1 : ℝ) + 1 + α) * ((i.1 : ℝ) + 1 + κ))
      else if i.1 = j.1 then 2 * (j.1 : ℝ) + 1 + α + κ
      else if i.1 = j.1 + 1 then
        -Real.sqrt (((j.1 : ℝ) + 1 + α) * ((j.1 : ℝ) + 1 + κ))
      else 0 := by
  rw [sobolevComradeC_apply_mul_inv hα hκ, sobolevX_apply]
  by_cases hj0 : j.1 = 0
  · rw [ite_eq_left hj0, ite_eq_left hj0, hj0, sobolevDelta_zero, inv_one, mul_one]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0, hi0, sobolevDelta_zero, one_mul]
    · rw [ite_eq_right hi0, ite_eq_right hi0]
      by_cases hi1 : i.1 = 1
      · rw [ite_eq_left hi1, ite_eq_left hi1, hi1, sobolevDelta_one, one_mul]
      · rw [ite_eq_right hi1, ite_eq_right hi1]
  · rw [ite_eq_right hj0, ite_eq_right hj0]
    by_cases hsup : j.1 = i.1 + 1
    · rw [ite_eq_left hsup, ite_eq_left hsup, hsup]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0, hi0, zero_add, sobolevDelta_zero, sobolevDelta_one, inv_one,
          one_mul, mul_one]
        ring
      · rw [ite_eq_right hi0]
        exact delta_ratio_superdiag hα hκ (Nat.pos_of_ne_zero hi0)
    · rw [ite_eq_right hsup, ite_eq_right hsup]
      by_cases hdiag : i.1 = j.1
      · rw [ite_eq_left hdiag, ite_eq_left hdiag, hdiag, mul_assoc,
          mul_comm (2 * (j.1 : ℝ) + 1 + α + κ) _, ← mul_assoc,
          mul_inv_cancel₀ (sobolevDelta_ne_zero hα hκ j.1), one_mul]
      · rw [ite_eq_right hdiag, ite_eq_right hdiag]
        by_cases hsub : i.1 = j.1 + 1
        · rw [ite_eq_left hsub, ite_eq_left hsub, hsub]
          exact delta_ratio_subdiag hα hκ (Nat.pos_of_ne_zero hj0)
        · rw [ite_eq_right hsub, ite_eq_right hsub, mul_zero, zero_mul]

/-- The repaired `j`-th off-diagonal entry `\tilde a_j` of the symmetric tridiagonal matrix
`T_n`: `-((α + 1) * (κ + 1))` at `j = 0` and `-Real.sqrt ((j + 1 + α) * (j + 1 + κ))` for `j ≥ 1`.
-/
noncomputable def sobolevComradeOffDiag (α κ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then -((α + 1) * (κ + 1))
  else -Real.sqrt (((j : ℝ) + 1 + α) * ((j : ℝ) + 1 + κ))

/-- Definitional expansion of `sobolevComradeOffDiag`. -/
theorem sobolevComradeOffDiag_def (α κ : ℝ) (j : ℕ) :
    sobolevComradeOffDiag α κ j =
      if j = 0 then -((α + 1) * (κ + 1))
      else -Real.sqrt (((j : ℝ) + 1 + α) * ((j : ℝ) + 1 + κ)) := rfl

/-- Evaluation of `sobolevComradeOffDiag` at `j = 0`. -/
@[simp, grind =]
theorem sobolevComradeOffDiag_zero (α κ : ℝ) :
    sobolevComradeOffDiag α κ 0 = -((α + 1) * (κ + 1)) := by
  rw [sobolevComradeOffDiag_def, ite_eq_left rfl]

/-- Evaluation of `sobolevComradeOffDiag` for `0 < j`. -/
theorem sobolevComradeOffDiag_of_pos (α κ : ℝ) {j : ℕ} (hj : 0 < j) :
    sobolevComradeOffDiag α κ j = -Real.sqrt (((j : ℝ) + 1 + α) * ((j : ℝ) + 1 + κ)) := by
  rw [sobolevComradeOffDiag_def, ite_eq_right (Nat.ne_of_gt hj)]

/-- For `-1 < α` and `-1 < κ`, every off-diagonal entry `sobolevComradeOffDiag α κ j` is
strictly negative. -/
theorem sobolevComradeOffDiag_neg_of_neg_one_lt {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ)
    (j : ℕ) : sobolevComradeOffDiag α κ j < 0 := by
  cases j with
  | zero =>
    rw [sobolevComradeOffDiag_zero, neg_lt_zero]
    exact mul_pos (by linarith) (by linarith)
  | succ k =>
    rw [sobolevComradeOffDiag_of_pos α κ (Nat.succ_pos k), neg_lt_zero, Real.sqrt_pos]
    have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg (k + 1)
    exact mul_pos (by linarith) (by linarith)

/-- Identification of `sobolevComradeOffDiag α κ j` for `0 < j` (`j + 1 < n`) with
`-Real.sqrt (â_j * ĉ_{j+1})`. -/
theorem sobolevComradeOffDiag_eq_neg_sqrt_mul (α κ : ℝ) {n j : ℕ}
    (hj1 : 0 < j) (hj2 : j + 1 < n) :
    sobolevComradeOffDiag α κ j =
      -Real.sqrt (sobolevX α κ n ⟨j, Nat.lt_of_succ_lt hj2⟩ ⟨j + 1, hj2⟩ *
        sobolevX α κ n ⟨j + 1, hj2⟩ ⟨j, Nat.lt_of_succ_lt hj2⟩) := by
  rw [sobolevComradeOffDiag_of_pos α κ hj1, sobolevX_apply_superdiag α κ hj2,
    sobolevX_apply_subdiag α κ hj1 hj2]
  have hj_ne : (j : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  congr 2
  field_simp [hj_ne]

/-- The repaired `n × n` real symmetric tridiagonal matrix `T_n` in the rank-one comrade
decomposition `C_n = T_n + w_1 e_0ᵀ`. -/
noncomputable def sobolevSymTridiagT (α κ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symTridiag n (fun i ↦ sobolevX α κ n i i) (fun j ↦ sobolevComradeOffDiag α κ j.1)

/-- Definitional expansion of `sobolevSymTridiagT`. -/
theorem sobolevSymTridiagT_def (α κ : ℝ) (n : ℕ) :
    sobolevSymTridiagT α κ n =
      Matrix.symTridiag n (fun i ↦ sobolevX α κ n i i)
        (fun j ↦ sobolevComradeOffDiag α κ j.1) := rfl

/-- Symmetry of `sobolevSymTridiagT`. -/
theorem isSymm_sobolevSymTridiagT (α κ : ℝ) (n : ℕ) :
    (sobolevSymTridiagT α κ n).IsSymm :=
  isSymm_symTridiag n _ _

/-- Hermiticity over `ℝ` of `sobolevSymTridiagT`. -/
theorem isHermitian_sobolevSymTridiagT (α κ : ℝ) (n : ℕ) :
    (sobolevSymTridiagT α κ n).IsHermitian :=
  isHermitian_symTridiag n _ _

/-- The repaired column-zero spike vector `w_1 : Fin n → ℝ` satisfying `C_n = T_n + w_1 e_0ᵀ`.
-/
noncomputable def sobolevSpikeW (α κ : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i ↦
    if i.1 = 0 then 0
    else if i.1 = 1 then sobolevDelta α κ 1 * (α * κ / 2 - 1) - sobolevComradeOffDiag α κ 0
    else sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1))

/-- Definitional expansion of `sobolevSpikeW`. -/
theorem sobolevSpikeW_def (α κ : ℝ) (n : ℕ) :
    sobolevSpikeW α κ n =
      fun i ↦
        if i.1 = 0 then 0
        else if i.1 = 1 then sobolevDelta α κ 1 * (α * κ / 2 - 1) - sobolevComradeOffDiag α κ 0
        else sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1)) := rfl

/-- Entrywise evaluation of `sobolevSpikeW`. -/
@[simp, grind =]
theorem sobolevSpikeW_apply (α κ : ℝ) (n : ℕ) (i : Fin n) :
    sobolevSpikeW α κ n i =
      if i.1 = 0 then 0
      else if i.1 = 1 then sobolevDelta α κ 1 * (α * κ / 2 - 1) - sobolevComradeOffDiag α κ 0
      else sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1)) := rfl

/-- The `0`-th entry of `sobolevSpikeW α κ n` is `0`. -/
theorem sobolevSpikeW_zero (α κ : ℝ) {n : ℕ} {i : Fin n} (hi : i.1 = 0) :
    sobolevSpikeW α κ n i = 0 := by
  rw [sobolevSpikeW_apply, ite_eq_left hi]

/-- The `1`-st entry of `sobolevSpikeW α κ n` equals
`(α * κ / 2 - 1) - sobolevComradeOffDiag α κ 0`. -/
theorem sobolevSpikeW_one (α κ : ℝ) {n : ℕ} {i : Fin n} (hi : i.1 = 1) :
    sobolevSpikeW α κ n i = (α * κ / 2 - 1) - sobolevComradeOffDiag α κ 0 := by
  rw [sobolevSpikeW_apply, ite_eq_right (by omega), ite_eq_left hi, sobolevDelta_one, one_mul]

/-- Entries of `sobolevSpikeW α κ n` at index `2 ≤ i.1` equal
`sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1))`. -/
theorem sobolevSpikeW_of_two_le (α κ : ℝ) {n : ℕ} {i : Fin n} (hi : 2 ≤ i.1) :
    sobolevSpikeW α κ n i = sobolevDelta α κ i.1 * (α * κ / ((i.1 : ℝ) + 1)) := by
  rw [sobolevSpikeW_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Direct column-zero formula
`sobolevSpikeW α κ n i = sobolevDelta α κ i.1 * sobolevX α κ n i ⟨0, hn⟩ -`
`sobolevSymTridiagT α κ n i ⟨0, hn⟩`. -/
theorem sobolevSpikeW_eq_sub_col_zero (α κ : ℝ) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    sobolevSpikeW α κ n i =
      sobolevDelta α κ i.1 * sobolevX α κ n i ⟨0, hn⟩ - sobolevSymTridiagT α κ n i ⟨0, hn⟩ := by
  rw [sobolevSpikeW_apply, sobolevX_apply_col_zero α κ i hn, sobolevSymTridiagT_def]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hi_eq
    rw [ite_eq_left rfl, ite_eq_left rfl, sobolevDelta_zero, one_mul, symTridiag_apply_self,
      sobolevX_apply_col_zero α κ ⟨0, hn⟩ hn, ite_eq_left rfl, sub_self]
  · rw [ite_eq_right hi0, ite_eq_right hi0]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_left hi1, ite_eq_left hi1]
      have hpred := symTridiag_pred (fun k ↦ sobolevX α κ n k k)
        (fun j ↦ sobolevComradeOffDiag α κ j.1) ⟨0, by omega⟩
      have hi_eq : i = ⟨0 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h0_eq : (⟨0, hn⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      rw [← hi_eq, ← h0_eq] at hpred
      rw [hpred, hi1]
    · rw [ite_eq_right hi1, ite_eq_right hi1]
      have hne : i ≠ ⟨0, hn⟩ := fun h ↦ hi0 (congrArg Fin.val h)
      have h1 : i.1 + 1 ≠ (⟨0, hn⟩ : Fin n).1 := by dsimp only; omega
      have h2 : (⟨0, hn⟩ : Fin n).1 + 1 ≠ i.1 := by dsimp only; omega
      rw [symTridiag_eq_zero_of_dist_gt_one _ _ hne h1 h2, sub_zero]

/-- **Repaired rank-one comrade decomposition**: for `-1 ≤ α` and `-1 ≤ κ`,
`sobolevComradeC α κ n = sobolevSymTridiagT α κ n + vecMulVec (sobolevSpikeW α κ n) e_0`. -/
theorem sobolevComradeC_eq_symTridiagT_add_rankOne {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    (n : ℕ) :
    sobolevComradeC α κ n =
      sobolevSymTridiagT α κ n +
        vecMulVec (sobolevSpikeW α κ n) (fun j ↦ if j.1 = 0 then 1 else 0) := by
  ext i j
  rw [Matrix.add_apply, vecMulVec_apply]
  by_cases hj0 : j.1 = 0
  · have hn : 0 < n := j.pos
    have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
    subst hj_eq
    rw [sobolevComradeC_apply_mul_inv hα hκ, sobolevDelta_zero, inv_one, mul_one]
    dsimp only
    rw [ite_eq_left rfl, mul_one, sobolevSpikeW_eq_sub_col_zero α κ hn i]
    ring
  · rw [ite_eq_right hj0, mul_zero, add_zero, sobolevComradeC_apply hα hκ,
      ite_eq_right hj0, sobolevSymTridiagT_def]
    by_cases hsup : j.1 = i.1 + 1
    · have hsym := symTridiag_succ (fun k ↦ sobolevX α κ n k k)
        (fun k ↦ sobolevComradeOffDiag α κ k.1) ⟨i.1, by omega⟩
      have hj_eq : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext hsup.symm
      have hi_eq : (⟨i.1, by omega⟩ : Fin n) = i := rfl
      rw [hj_eq, hi_eq] at hsym
      rw [hsym, ite_eq_left hsup]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0, hi0, sobolevComradeOffDiag_zero]
      · rw [ite_eq_right hi0, sobolevComradeOffDiag_of_pos α κ (Nat.pos_of_ne_zero hi0)]
    · rw [ite_eq_right hsup]
      by_cases hdiag : i.1 = j.1
      · have hij : i = j := Fin.ext hdiag
        subst hij
        rw [ite_eq_left rfl, symTridiag_apply_self,
          sobolevX_apply_diag α κ (Nat.pos_of_ne_zero hj0)]
      · rw [ite_eq_right hdiag]
        by_cases hsub : i.1 = j.1 + 1
        · have hsym := symTridiag_pred (fun k ↦ sobolevX α κ n k k)
            (fun k ↦ sobolevComradeOffDiag α κ k.1) ⟨j.1, by omega⟩
          have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext hsub.symm
          have hj_eq : (⟨j.1, by omega⟩ : Fin n) = j := rfl
          rw [hi_eq, hj_eq] at hsym
          rw [hsym, ite_eq_left hsub, sobolevComradeOffDiag_of_pos α κ (Nat.pos_of_ne_zero hj0)]
        · have hne : i ≠ j := fun h ↦ hdiag (congrArg Fin.val h)
          rw [ite_eq_right hsub, symTridiag_eq_zero_of_dist_gt_one _ _ hne (Ne.symm hsup)
            (Ne.symm hsub)]

/-- **Repaired rank-one comrade decomposition (`Pi.single` form)**: for `-1 ≤ α`, `-1 ≤ κ`,
and `0 < n`,
`sobolevComradeC α κ n = sobolevSymTridiagT α κ n +`
`vecMulVec (sobolevSpikeW α κ n) (Pi.single ⟨0, hn⟩ 1)`. -/
theorem sobolevComradeC_eq_symTridiagT_add_vecMulVec_single {α κ : ℝ}
    (hα : -1 ≤ α) (hκ : -1 ≤ κ) {n : ℕ} (hn : 0 < n) :
    sobolevComradeC α κ n =
      sobolevSymTridiagT α κ n + vecMulVec (sobolevSpikeW α κ n) (Pi.single ⟨0, hn⟩ 1) := by
  rw [sobolevComradeC_eq_symTridiagT_add_rankOne hα hκ n]
  congr 2
  ext j
  by_cases hj : j.1 = 0
  · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj
    subst hjeq
    simp
  · have hjne : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
    simp [hj, hjne]

end ComradeDecomposition

/-! ### Section 3: Spectral, Characteristic Polynomial, and Determinant Equivalence -/

section SpectralAndDeterminant

/-- Similarity invariance of the characteristic polynomial: for `-1 ≤ α` and `-1 ≤ κ`,
`(sobolevComradeC α κ n).charpoly = (sobolevX α κ n).charpoly`. -/
theorem charpoly_sobolevComradeC_eq_charpoly_sobolevX {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ)
    (n : ℕ) : (sobolevComradeC α κ n).charpoly = (sobolevX α κ n).charpoly := by
  refine charpoly_eq_of_mul_eq_mul (det_sobolevDiagScaling_ne_zero hα hκ n) ?_
  have hunit : IsUnit (sobolevDiagScaling α κ n).det :=
    (det_sobolevDiagScaling_ne_zero hα hκ n).isUnit
  rw [sobolevComradeC_def, Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.mul_one]

private lemma neg_one_lt_imp_add_one_add_nat_ne_zero {α : ℝ} (hα : -1 < α) (k : ℕ) :
    α + 1 + (k : ℝ) ≠ 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- For `-1 < α` and `-1 < κ`, `(sobolevComradeC α κ n).charpoly` is proportional to
`sobolevHypergeometricPoly ℝ α κ n`. -/
theorem charpoly_sobolevComradeC_eq {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) :
    (sobolevComradeC α κ n).charpoly =
      C (((n ! : ℝ)⁻¹) * ∏ i : Fin n, sobolevRecA α κ i.1) *
        sobolevHypergeometricPoly ℝ α κ n := by
  rw [charpoly_sobolevComradeC_eq_charpoly_sobolevX hα.le hκ.le n]
  exact charpoly_sobolevX_eq fun k _ ↦
    ⟨neg_one_lt_imp_add_one_add_nat_ne_zero hα k, neg_one_lt_imp_add_one_add_nat_ne_zero hκ k⟩

/-- For `-1 < α` and `-1 < κ`, a scalar `x : ℝ` is a root of
`sobolevHypergeometricPoly ℝ α κ n` iff `x ∈ spectrum ℝ (sobolevComradeC α κ n)`. -/
theorem eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevComradeC
    {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) (x : ℝ) :
    (sobolevHypergeometricPoly ℝ α κ n).eval x = 0 ↔
      x ∈ spectrum ℝ (sobolevComradeC α κ n) := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def,
    charpoly_sobolevComradeC_eq_charpoly_sobolevX hα.le hκ.le n]
  have hspec := eval_sobolevHypergeometricPoly_eq_zero_iff_mem_spectrum_sobolevX (n := n)
    (fun k _ ↦ ⟨neg_one_lt_imp_add_one_add_nat_ne_zero hα k,
      neg_one_lt_imp_add_one_add_nat_ne_zero hκ k⟩) x
  rwa [mem_spectrum_iff_isRoot_charpoly, IsRoot.def] at hspec

/-- For `-1 < α` and `-1 < κ`, the root multiset of `sobolevHypergeometricPoly ℝ α κ n` equals
the root multiset of `(sobolevComradeC α κ n).charpoly`. -/
theorem roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevComradeC
    {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) :
    (sobolevHypergeometricPoly ℝ α κ n).roots = (sobolevComradeC α κ n).charpoly.roots := by
  rw [charpoly_sobolevComradeC_eq_charpoly_sobolevX hα.le hκ.le n]
  exact roots_sobolevHypergeometricPoly_eq_roots_charpoly_sobolevX fun k _ ↦
    ⟨neg_one_lt_imp_add_one_add_nat_ne_zero hα k, neg_one_lt_imp_add_one_add_nat_ne_zero hκ k⟩

private lemma sum_fin_ite_eq {R : Type*} [AddCommMonoid R]
    {n m : ℕ} (P : Prop) [Decidable P] (hP : P → m < n) (f : R) :
    (∑ j : Fin n, if j.1 = m ∧ P then f else 0) = if P then f else 0 := by
  by_cases hp : P
  · rw [ite_eq_left hp, Finset.sum_eq_single (⟨m, hP hp⟩ : Fin n)]
    · rw [ite_eq_left ⟨rfl, hp⟩]
    · intro j _ hj; rw [ite_eq_right fun h ↦ hj (Fin.ext h.1)]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [ite_eq_right hp, Finset.sum_eq_zero]; intro j _; rw [ite_eq_right fun h ↦ hp h.2]

private lemma sum_sobolevA_row {R : Type*} [CommRing R] (α κ : R) (m : ℕ) (i : Fin (m + 1)) :
    (∑ j : Fin (m + 1), sobolevA α κ (m + 1) i j) =
      if i = Fin.last m then -sobolevRecA α κ m else 0 := by
  have hterm : ∀ j : Fin (m + 1), sobolevA α κ (m + 1) i j =
      (if j.1 = i.1 + 1 ∧ i.1 + 1 < m + 1 then sobolevRecA α κ i.1 else 0) +
      (if j.1 = i.1 ∧ True then sobolevRecB α κ i.1 else 0) +
      (if j.1 = i.1 - 1 ∧ 1 ≤ i.1 then sobolevRecC α κ i.1 else 0) +
      (if j.1 = i.1 - 2 ∧ 2 ≤ i.1 then sobolevRecD i.1 else 0) := by
    intro j; rw [sobolevA_apply]
    by_cases h0 : j.1 = i.1 + 1
    · rw [ite_eq_left h0, ite_eq_left ⟨h0, by omega⟩, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero, add_zero]
    · by_cases h1 : i.1 = j.1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_left ⟨h1.symm, trivial⟩, ite_eq_right (by omega), ite_eq_right (by omega),
          zero_add, add_zero, add_zero]
      · by_cases h2 : i.1 = j.1 + 1
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega),
            ite_eq_right (by omega),
            ite_eq_left (⟨by omega, by omega⟩ : j.1 = i.1 - 1 ∧ 1 ≤ i.1),
            ite_eq_right (by omega), zero_add, zero_add, add_zero]
        · by_cases h3 : i.1 = j.1 + 2
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (⟨by omega, by omega⟩ : j.1 = i.1 - 2 ∧ 2 ≤ i.1),
              zero_add, zero_add, zero_add]
          · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), add_zero, add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_fin_ite_eq (i.1 + 1 < m + 1) (fun h ↦ h), sum_fin_ite_eq True (fun _ ↦ i.isLt),
    sum_fin_ite_eq (1 ≤ i.1) (fun _ ↦ by omega), sum_fin_ite_eq (2 ≤ i.1) (fun _ ↦ by omega),
    ite_eq_left trivial]
  have hC : (if 1 ≤ i.1 then sobolevRecC α κ i.1 else 0) = sobolevRecC α κ i.1 := by
    by_cases h1 : 1 ≤ i.1
    · rw [ite_eq_left h1]
    · have hi0 : i.1 = 0 := by omega
      rw [ite_eq_right h1, hi0, sobolevRecC_zero]
  have hD : (if 2 ≤ i.1 then (sobolevRecD i.1 : R) else 0) = sobolevRecD i.1 := by
    by_cases h2 : 2 ≤ i.1
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      rcases hi01 : i.1 with _ | _ | _
      · rw [sobolevRecD_zero]
      · rw [sobolevRecD_one]
      · omega
  rw [hC, hD]
  have hsum := sobolevRecA_add_sobolevRecB_add_sobolevRecC_add_sobolevRecD α κ i.1
  by_cases hilast : i = Fin.last m
  · have hival : i.1 = m := congrArg Fin.val hilast
    rw [ite_eq_left hilast, ite_eq_right (by omega), zero_add, hival]
    rw [hival] at hsum
    linear_combination hsum
  · have hival : i.1 ≠ m := fun h ↦ hilast (Fin.ext h)
    rw [ite_eq_right hilast, ite_eq_left (by omega)]
    exact hsum

private lemma det_sobolevA_eq {R : Type*} [CommRing R] (α κ : R) (n : ℕ) :
    (sobolevA α κ n).det = ∏ i : Fin n, (((i.1 : R) + 1 + α) * ((i.1 : R) + 1 + κ)) := by
  rcases n with _ | m
  · simp
  · let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := sobolevA α κ (m + 1)
    let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      A.updateCol 0 (fun i ↦ ∑ j : Fin (m + 1), A i j)
    have hdetA : A'.det = A.det := by
      simpa only [one_smul] using det_updateCol_sum A 0 (fun _ ↦ (1 : R))
    let S : Matrix (Fin m) (Fin m) R :=
      A'.submatrix (Fin.last m).succAbove Fin.succ
    have hS_apply : ∀ r c : Fin m, S r c = sobolevA α κ (m + 1) r.castSucc c.succ := fun r c ↦ by
      dsimp only [S, A', A]
      rw [submatrix_apply, updateCol_ne (Fin.succ_ne_zero c), Fin.succAbove_last]
    have hS_tri : S.IsLowerTriangular := by
      intro r c hrc
      have hlt : r.1 < c.1 := hrc
      rw [hS_apply]
      exact sobolevA_apply_eq_zero_of_lt α κ (by simp; omega)
    have hS_diag : ∀ r : Fin m, S r r = sobolevRecA α κ r.1 := fun r ↦ by
      rw [hS_apply, sobolevA_apply, Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl]
    have hcol0 : ∀ i : Fin (m + 1),
        A' i 0 = if i = Fin.last m then -sobolevRecA α κ m else 0 := fun i ↦ by
      dsimp only [A', A]
      rw [updateCol_self]
      exact sum_sobolevA_row α κ m i
    have hdetA' : A'.det =
        (-1 : R) ^ m * (-sobolevRecA α κ m) * ∏ r : Fin m, sobolevRecA α κ r.1 := by
      rw [det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
      · rw [hcol0 (Fin.last m), ite_eq_left rfl, Fin.val_last,
          det_of_isLowerTriangular S hS_tri, Finset.prod_congr rfl fun r _ ↦ hS_diag r]
      · intro i _ hi
        rw [hcol0 i, ite_eq_right hi, mul_zero, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hprod_neg :
        (∏ r : Fin m, sobolevRecA α κ r.1) =
          (-1 : R) ^ m * ∏ r : Fin m, (((r.1 : R) + 1 + α) * ((r.1 : R) + 1 + κ)) := by
      have hterm : ∀ r : Fin m,
          sobolevRecA α κ r.1 = -(((r.1 : R) + 1 + α) * ((r.1 : R) + 1 + κ)) := fun r ↦ by
        rw [sobolevRecA_def]; ring
      rw [Finset.prod_congr rfl fun r _ ↦ hterm r, Finset.prod_neg, Finset.card_fin]
    have hneg_last : -sobolevRecA α κ m = ((m : R) + 1 + α) * ((m : R) + 1 + κ) := by
      rw [sobolevRecA_def]; ring
    rw [← hdetA, hdetA', hprod_neg, hneg_last]
    calc (-1 : R) ^ m * (((m : R) + 1 + α) * ((m : R) + 1 + κ)) *
          ((-1 : R) ^ m * ∏ r : Fin m, (((r.1 : R) + 1 + α) * ((r.1 : R) + 1 + κ)))
        = ((-1 : R) * (-1 : R)) ^ m *
            ((∏ r : Fin m, (((r.1 : R) + 1 + α) * ((r.1 : R) + 1 + κ))) *
              (((m : R) + 1 + α) * ((m : R) + 1 + κ))) := by
          rw [mul_pow]; ring
      _ = ∏ i : Fin (m + 1), (((i.1 : R) + 1 + α) * ((i.1 : R) + 1 + κ)) := by
          rw [neg_one_mul, neg_neg, one_pow, one_mul, Fin.prod_univ_castSucc]
          rfl

/-- Exact determinant of `sobolevX α κ n` over any characteristic-zero field `K`. -/
theorem det_sobolevX_eq {K : Type*} [Field K] [CharZero K] (α κ : K) (n : ℕ) :
    (sobolevX α κ n).det =
      ((n ! : K)⁻¹) * ∏ i : Fin n, (((i.1 : K) + 1 + α) * ((i.1 : K) + 1 + κ)) := by
  have hmul := congrArg Matrix.det (sobolevB_mul_sobolevX_eq_sobolevA α κ n)
  rw [det_mul, det_sobolevB, det_sobolevA_eq] at hmul
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  refine mul_left_cancel₀ hfac ?_
  rw [hmul, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

/-- Exact determinant of `sobolevComradeC α κ n` for `-1 ≤ α` and `-1 ≤ κ`. -/
theorem det_sobolevComradeC_eq {α κ : ℝ} (hα : -1 ≤ α) (hκ : -1 ≤ κ) (n : ℕ) :
    (sobolevComradeC α κ n).det =
      ((n ! : ℝ)⁻¹) * ∏ i : Fin n, (((i.1 : ℝ) + 1 + α) * ((i.1 : ℝ) + 1 + κ)) := by
  have hdet_eq : (sobolevComradeC α κ n).det = (sobolevX α κ n).det := by
    rw [sobolevComradeC_def, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    have hd : (sobolevDiagScaling α κ n).det ≠ 0 := det_sobolevDiagScaling_ne_zero hα hκ n
    rw [mul_comm _ (sobolevX α κ n).det, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  rw [hdet_eq, det_sobolevX_eq]

/-- For `-1 < α` and `-1 < κ`, the determinant of `sobolevComradeC α κ n` is strictly positive. -/
theorem det_sobolevComradeC_pos {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) :
    0 < (sobolevComradeC α κ n).det := by
  rw [det_sobolevComradeC_eq hα.le hκ.le n]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)) (Finset.prod_pos fun i _ ↦ ?_)
  have hi : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
  exact mul_pos (by linarith) (by linarith)

/-- For `-1 < α` and `-1 < κ`, `det (sobolevComradeC α κ n)` is a unit in `ℝ`. -/
theorem isUnit_det_sobolevComradeC {α κ : ℝ} (hα : -1 < α) (hκ : -1 < κ) (n : ℕ) :
    IsUnit (sobolevComradeC α κ n).det :=
  (det_sobolevComradeC_pos hα hκ n).ne'.isUnit

end SpectralAndDeterminant

/-! ### Section 4: Concrete Witness and Source-Discrepancy Counterexamples -/

section WitnessAndCounterexamples

/-- Concrete non-vacuity witness at `n = 3`, `α = 1`, `κ = 1`:
`δ_2 = 3 / 2`, explicit `3 × 3` comrade matrix `C_3`, symmetric tridiagonal matrix `T_3`,
spike vector `w_1 = ![0, 7 / 2, 1 / 2]`, `det C_3 = 96`, and `C_3.charpoly = C (-96) * L_3`. -/
theorem sobolevComrade_fin_three_witness :
    sobolevDelta 1 1 2 = 3 / 2 ∧
      sobolevComradeC 1 1 3 = Matrix.of (fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | 1, 2 => -3
        | 2, 0 => 1 / 2 | 2, 1 => -3 | 2, 2 => 7 | _, _ => 0) ∧
      sobolevSymTridiagT 1 1 3 = Matrix.of (fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -4 | 1, 1 => 5 | 1, 2 => -3
        | 2, 1 => -3 | 2, 2 => 7 | _, _ => 0) ∧
      sobolevSpikeW 1 1 3 = ![0, 7 / 2, 1 / 2] ∧
      (sobolevComradeC 1 1 3).det = 96 ∧
      (sobolevComradeC 1 1 3).charpoly =
        C (-96 : ℝ) * sobolevHypergeometricPoly ℝ 1 1 3 := by
  have hdelta2 : sobolevDelta 1 1 2 = 3 / 2 := by
    rw [sobolevDelta_def]
    dsimp only
    rw [sobolevDelta_one, one_mul,
      show (((0 : ℕ) : ℝ) + 2 + 1) / ((0 : ℕ) + 2) *
          ((((0 : ℕ) : ℝ) + 2 + 1) / ((0 : ℕ) + 2)) = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hC : sobolevComradeC 1 1 3 = Matrix.of (fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | 1, 2 => -3
      | 2, 0 => 1 / 2 | 2, 1 => -3 | 2, 2 => 7 | _, _ => 0) := by
    ext i j
    rw [sobolevComradeC_apply (by norm_num) (by norm_num)]
    fin_cases i <;> fin_cases j <;> simp [hdelta2] <;> norm_num [hsqrt9]
  have hT : sobolevSymTridiagT 1 1 3 = Matrix.of (fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -4 | 1, 1 => 5 | 1, 2 => -3
      | 2, 1 => -3 | 2, 2 => 7 | _, _ => 0) := by
    ext i j
    rw [sobolevSymTridiagT_def, symTridiag_def]
    fin_cases i <;> fin_cases j <;> simp [sobolevX_apply, sobolevComradeOffDiag_def] <;>
      norm_num [hsqrt9]
  have hw : sobolevSpikeW 1 1 3 = ![0, 7 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> simp [sobolevSpikeW_apply, hdelta2, sobolevComradeOffDiag_zero] <;> norm_num
  have hdet : (sobolevComradeC 1 1 3).det = 96 := by
    rw [det_sobolevComradeC_eq (by norm_num) (by norm_num), Fin.prod_univ_three]
    norm_num
  have hcp : (sobolevComradeC 1 1 3).charpoly =
      C (-96 : ℝ) * sobolevHypergeometricPoly ℝ 1 1 3 := by
    rw [charpoly_sobolevComradeC_eq (by norm_num) (by norm_num), Fin.prod_univ_three]
    norm_num [sobolevRecA_def]
  exact ⟨hdelta2, hC, hT, hw, hdet, hcp⟩

/-- **Counterexample 1 (positive off-diagonal square-root sign)**: substituting the positive
sign `\tilde a_1 = +Real.sqrt ((2 + 1) * (2 + 1)) = +3` into `T_3^(pos) + w_1 e_0ᵀ` at
`n = 3, α = 1, κ = 1` produces determinant `84 ≠ 96 = (sobolevComradeC 1 1 3).det` and
`(1, 2)` entry `3 ≠ -3 = (sobolevComradeC 1 1 3) 1 2`. -/
theorem sobolevComrade_positiveSqrt_counterexample :
    let offDiagPos : Fin 2 → ℝ := fun j ↦
      if j.1 = 0 then sobolevComradeOffDiag 1 1 0
      else Real.sqrt (((j.1 : ℝ) + 1 + 1) * ((j.1 : ℝ) + 1 + 1))
    let Tpos : Matrix (Fin 3) (Fin 3) ℝ :=
      symTridiag 3 (fun i ↦ sobolevX 1 1 3 i i) offDiagPos
    let Cpos : Matrix (Fin 3) (Fin 3) ℝ :=
      Tpos + vecMulVec (sobolevSpikeW 1 1 3) (fun j ↦ if j.1 = 0 then 1 else 0)
    Cpos.det = 84 ∧ Cpos.det ≠ (sobolevComradeC 1 1 3).det ∧
      Cpos 1 2 = 3 ∧ Cpos 1 2 ≠ (sobolevComradeC 1 1 3) 1 2 := by
  dsimp only
  set offDiagPos : Fin 2 → ℝ := fun j ↦
    if j.1 = 0 then sobolevComradeOffDiag 1 1 0
    else Real.sqrt (((j.1 : ℝ) + 1 + 1) * ((j.1 : ℝ) + 1 + 1))
  set Tpos : Matrix (Fin 3) (Fin 3) ℝ := symTridiag 3 (fun i ↦ sobolevX 1 1 3 i i) offDiagPos
  set Cpos : Matrix (Fin 3) (Fin 3) ℝ :=
    Tpos + vecMulVec (sobolevSpikeW 1 1 3) (fun j ↦ if j.1 = 0 then 1 else 0)
  obtain ⟨_, hCmat, _, hw, hdetC, _⟩ := sobolevComrade_fin_three_witness
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hCpos_entry : ∀ i j : Fin 3,
      Cpos i j =
        match i.1, j.1 with
        | 0, 0 => 4 | 0, 1 => -4 | 1, 0 => -1 / 2 | 1, 1 => 5 | 1, 2 => 3
        | 2, 0 => 1 / 2 | 2, 1 => 3 | 2, 2 => 7 | _, _ => 0 := by
    intro i j
    dsimp only [Cpos, Tpos]
    rw [Matrix.add_apply, vecMulVec_apply, hw, symTridiag_def]
    fin_cases i <;> fin_cases j <;>
      simp [offDiagPos, sobolevX_apply, sobolevComradeOffDiag_zero] <;>
      norm_num [hsqrt9]
  have hdetPos : Cpos.det = 84 := by
    rw [Matrix.det_fin_three]
    simp only [Fin.isValue, hCpos_entry]
    norm_num
  have h12Pos : Cpos 1 2 = 3 := hCpos_entry 1 2
  have h12C : (sobolevComradeC 1 1 3) 1 2 = -3 := by rw [hCmat]; rfl
  refine ⟨hdetPos, ?_, h12Pos, ?_⟩
  · rw [hdetPos, hdetC]; norm_num
  · rw [h12Pos, h12C]; norm_num

/-- **Counterexample 2 (erroneous `(1, 0)` entry in the middle matrix)**: the middle display
of `C_n` places `\tilde a_0 = -4` at `(1, 0)` instead of `\tilde v_1 = -1 / 2` at
`n = 3, α = 1, κ = 1`, disagreeing with `(sobolevComradeC 1 1 3) 1 0 = -1 / 2`. -/
theorem sobolevComrade_middleMatrix_counterexample :
    let Cmid : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
      if i.1 = 1 ∧ j.1 = 0 then sobolevComradeOffDiag 1 1 0
      else sobolevComradeC 1 1 3 i j
    (sobolevComradeC 1 1 3) 1 0 = -1 / 2 ∧
      Cmid 1 0 = -4 ∧
      (sobolevComradeC 1 1 3) 1 0 ≠ Cmid 1 0 ∧
      Cmid ≠ sobolevComradeC 1 1 3 := by
  dsimp only
  set Cmid : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i.1 = 1 ∧ j.1 = 0 then sobolevComradeOffDiag 1 1 0
    else sobolevComradeC 1 1 3 i j
  obtain ⟨_, hCmat, _, _, _, _⟩ := sobolevComrade_fin_three_witness
  have hC10 : (sobolevComradeC 1 1 3) 1 0 = -1 / 2 := by rw [hCmat]; rfl
  have hmid10 : Cmid 1 0 = -4 := by
    simp [Cmid, sobolevComradeOffDiag_zero]; norm_num
  have hne10 : (sobolevComradeC 1 1 3) 1 0 ≠ Cmid 1 0 := by
    rw [hC10, hmid10]; norm_num
  exact ⟨hC10, hmid10, hne10, fun h ↦ hne10 (congrArg (fun M ↦ M 1 0) h).symm⟩

/-- **Counterexample 3 (double-scaled spike vector `w_1`)**: writing
`\tilde v_i = (sobolevComradeC 1 1 3) i 0` (so `\tilde v_2 = 1 / 2`), the literal third entry
`\delta_2 * \tilde v_2` (`\delta_3 \tilde v_2` in 1-based notation) equals
`(3 / 2) * (1 / 2) = 3 / 4 ≠ 1 / 2 = (sobolevComradeC 1 1 3) 2 0`. -/
theorem sobolevComrade_doubleScaledW_counterexample :
    let vTilde : Fin 3 → ℝ := fun i ↦ sobolevComradeC 1 1 3 i 0
    let wLiteral : Fin 3 → ℝ := fun i ↦
      if i.1 = 0 then 0
      else if i.1 = 1 then sobolevDelta 1 1 1 * vTilde 1 - sobolevComradeOffDiag 1 1 0
      else sobolevDelta 1 1 i.1 * vTilde i
    let Clit : Matrix (Fin 3) (Fin 3) ℝ :=
      sobolevSymTridiagT 1 1 3 + vecMulVec wLiteral (fun j ↦ if j.1 = 0 then 1 else 0)
    vTilde 2 = 1 / 2 ∧
      wLiteral 2 = 3 / 4 ∧
      (sobolevComradeC 1 1 3) 2 0 = 1 / 2 ∧
      wLiteral 2 ≠ (sobolevComradeC 1 1 3) 2 0 ∧
      Clit ≠ sobolevComradeC 1 1 3 := by
  dsimp only
  set vTilde : Fin 3 → ℝ := fun i ↦ sobolevComradeC 1 1 3 i 0
  set wLiteral : Fin 3 → ℝ := fun i ↦
    if i.1 = 0 then 0
    else if i.1 = 1 then sobolevDelta 1 1 1 * vTilde 1 - sobolevComradeOffDiag 1 1 0
    else sobolevDelta 1 1 i.1 * vTilde i
  set Clit : Matrix (Fin 3) (Fin 3) ℝ :=
    sobolevSymTridiagT 1 1 3 + vecMulVec wLiteral (fun j ↦ if j.1 = 0 then 1 else 0)
  obtain ⟨hdelta2, hCmat, hTmat, _, _, _⟩ := sobolevComrade_fin_three_witness
  have hv2 : vTilde 2 = 1 / 2 := by
    dsimp only [vTilde]; rw [hCmat]; rfl
  have hw2 : wLiteral 2 = 3 / 4 := by
    dsimp only [wLiteral]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), Fin.val_two, hdelta2, hv2]
    norm_num
  have hC20 : (sobolevComradeC 1 1 3) 2 0 = 1 / 2 := by rw [hCmat]; rfl
  have hwne : wLiteral 2 ≠ (sobolevComradeC 1 1 3) 2 0 := by
    rw [hw2, hC20]; norm_num
  have hClit20 : Clit 2 0 = 3 / 4 := by
    dsimp only [Clit]
    rw [Matrix.add_apply, hTmat, vecMulVec_apply, hw2]
    norm_num
  exact ⟨hv2, hw2, hC20, hwne, fun h ↦ hwne (by rw [hw2, ← hClit20, h, hC20])⟩

end WitnessAndCounterexamples

end Papers.«arxiv_2503_20567»
