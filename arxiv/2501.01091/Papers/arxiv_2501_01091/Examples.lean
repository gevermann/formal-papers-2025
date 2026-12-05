module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Worked Examples and Numerical Results for Projected Spread Models

Formalizes all worked examples and numerical calculations in `arXiv:2501.01091v1`,
proving exact Perron roots, Perron eigenvectors, closed-form
matrix powers, spread-rate limits, offspring `PMF`s, offspring mean matrices, and verified
Collatz–Wielandt numerical brackets using `PaperLib.LinearAlgebra.Matrix.PerronPrimitive` and
`ProbabilityTheory.offspringMeanMatrix`.

## Main declarations

- **Topological `(m, k) = (1, 0)` model (§4.1.1)**: `ex411Matrix`, `ex411P`, `ex411Eigvals`,
  `ex411Pinv`, `ex411Eigvec`, `ex411Code`, `ex411Matrix_isPrimitive`, `ex411Matrix_pow`,
  `ex411Matrix_perronRoot`, `ex411_spreadRate_tendsto`.
- **Topological `(m, k) = (1, 1)` model (§4.1.2)**: `ex412Matrix`, `ex412P`, `ex412Eigvals`,
  `ex412Pinv`, `ex412Eigvec`, `ex412Matrix_isPrimitive`, `ex412Matrix_pow`,
  `ex412Matrix_perronRoot`, `ex412_spreadRate_tendsto`.
- **Topological `(m, k) = (2, 0)` model (§4.1.3)**: `ex413Matrix`, `ex413P`, `ex413Eigvals`,
  `ex413Pinv`, `ex413Eigvec`, `ex413Matrix_isPrimitive`, `ex413Matrix_pow`,
  `ex413Matrix_perronRoot`, `ex413_spreadRate_tendsto`.
- **Random 5-type `0`-block model (§4.2.1)**: `ex421Probs`, `ex421Offspring`, `ex421MeanTrue`,
  `ex421MeanPrinted`, `ex421Code`, `ex421EigvecApproxPaper`, `ex421MeanTrue_perronRoot_bounds`,
  `ex421MeanPrinted_perronRoot_bounds`, `ex421EigvecApproxPaper_properties`.
- **Random 2-type and induced 4-type `1`-block models (`ex: r1`, `ex: r2`, §4.2.2)**:
  `exR1Probs`, `exR1Offspring`, `exR1Mean`, `exR1Mean_perronRoot`, `exR2Probs`, `exR2Offspring`,
  `ex422MeanTrue`, `ex422MeanPrinted`, `ex422Code`, `ex422EigvecTrue`, `ex422MeanTrue_perronRoot`,
  `ex422EigvecApproxPaper_properties`.
- **Random 12-type `2`-block model (§4.2.3)**: `ex423BaseProbs`, `ex423BaseOffspring`,
  `ex423BaseMean`, `ex423BaseMean_perronRoot`, `ex423Probs`, `ex423Offspring`, `ex423Mean`,
  `ex423Code`, `ex423Eigvec`, `ex423EigvecApproxPaper`, `ex423Mean_isPrimitive`,
  `ex423Mean_perronRoot`, `ex423Eigvec_approx_bounds`, `ex423_projected_rates`.

## Source correspondence

Corresponds to `arXiv:2501.01091v1`:
- Examples 3.3–3.4 (Section 3.2) and Section 4 (*Examples with numerical results*).
- Discrepancies in printed matrices/formulas in the source (such as the `(1, 1)` entry of `P⁻¹` in
  §4.1.1, the sign of `(-1)^n / 6` in §4.1.2, the `(1, 1)` entry `2/5` vs `2/3` in §4.2.1, the
  duplicated `(0,1,1,0)` term in Example 3.4, and the base mean matrix `M` / printed row 4 of
  `M^[2]` in §4.2.2) are formalized on both the mathematically true values and, where pertinent,
  the printed values.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2501_01091/Errata.lean`.
-/

public section

noncomputable section

open Filter ProbabilityTheory
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2501_01091

/-! ### Common algebraic, Perron–Frobenius, and `PMF` helpers -/

section Helpers

private lemma perronRoot_eq_of_isPrimitive_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) {r : ℝ} (hr : 0 ≤ r)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwA : w ᵥ* A = r • w) :
    A.perronRoot = r := by
  rw [← Matrix.perronRoot_transpose]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hA.transpose.isIrreducible hr hw
    (by simpa [Matrix.mulVec_transpose] using hwA)

private lemma perronRoot_between_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {lo hi : ℝ} (hlo : ∀ j, lo * w j < (w ᵥ* A) j) (hhi : ∀ j, (w ᵥ* A) j < hi * w j) :
    lo < A.perronRoot ∧ A.perronRoot < hi := by
  have hirr := hA.isIrreducible
  have hinf : lo < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (w ᵥ* A) j / w j) := by
    rw [Finset.lt_inf'_iff]
    exact fun j _ ↦ (lt_div_iff₀ (hw j)).mpr (hlo j)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (w ᵥ* A) j / w j) < hi := by
    rw [Finset.sup'_lt_iff]
    exact fun j _ ↦ (div_lt_iff₀ (hw j)).mpr (hhi j)
  exact ⟨hinf.trans_le (hirr.inf'_div_vecMul_le_perronRoot hw),
    (hirr.perronRoot_le_sup'_div_vecMul hw).trans_lt hsup⟩

private lemma pos_mul_of_witness {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) {i j k : ι}
    (hik : 0 < A i k) (hkj : 0 < B k j) : 0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hA i l) (hB l j))
    ⟨k, Finset.mem_univ k, mul_pos hik hkj⟩

private lemma mul_diag_pow_inv_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M P Pinv : Matrix ι ι R} {d : ι → R}
    (hPR : P * Pinv = 1) (hPL : Pinv * P = 1) (hdiag : P * Matrix.diagonal d * Pinv = M) :
    ∀ n : ℕ, M ^ n = P * Matrix.diagonal (fun i ↦ d i ^ n) * Pinv := by
  intro n
  induction n with
  | zero =>
    have hdiag0 : Matrix.diagonal (fun _ : ι ↦ (1 : R)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    simpa [hdiag0] using hPR.symm
  | succ n ih =>
    rw [pow_succ, ih, ← hdiag]
    calc (P * Matrix.diagonal (fun i ↦ d i ^ n) * Pinv) * (P * Matrix.diagonal d * Pinv)
        = P * (Matrix.diagonal (fun i ↦ d i ^ n) * (Pinv * P) * Matrix.diagonal d) * Pinv := by
          simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun i ↦ d i ^ (n + 1)) * Pinv := by
          rw [hPL, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          exact congrArg (fun D ↦ P * D * Pinv)
            (congrArg Matrix.diagonal (funext fun i ↦ (pow_succ (d i) n).symm))

private lemma rowSum_pow_eq_pow_of_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {r : ℝ} (hA : A *ᵥ (1 : ι → ℝ) = r • (1 : ι → ℝ)) (n : ℕ) (i : ι) :
    ∑ j, (A ^ n) i j = r ^ n := by
  have hpow : A ^ n *ᵥ (1 : ι → ℝ) = r ^ n • (1 : ι → ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA, smul_smul, ← pow_succ]
  have hi := congrFun hpow i
  simpa [Matrix.mulVec, dotProduct] using hi

private def finPMF {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) : PMF κ :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a), hw_sum, ENNReal.ofReal_one])

private lemma finPMF_toReal {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) (a : κ) :
    (finPMF w hw_nonneg hw_sum a).toReal = w a :=
  ENNReal.toReal_ofReal (hw_nonneg a)

end Helpers

/-! ### 1. Topological `(m, k) = (1, 0)` model (§4.1.1) -/

section Ex411

/-- The `0`-block code mapping hidden types `{a¹, a², b}` to `{a, b}` in the `(1, 0)` example. -/
@[expose] def ex411Code : Fin 3 → Fin 2 := ![0, 0, 1]

/-- Associated `ξ`-matrix of the `(1, 0)` three-type topological `1`-spread model. -/
@[expose] def ex411Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 0]]

/-- Eigenbasis change-of-coordinates matrix `P` for `ex411Matrix`. -/
@[expose] def ex411P : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(2 * Real.sqrt 3 + 3) / 6, -1, (-Real.sqrt 3 + 1) / 2],
      ![(2 * Real.sqrt 3 + 3) / 6, 1, (-Real.sqrt 3 + 1) / 2],
      ![(Real.sqrt 3 + 3) / 6, 0, 1]]

/-- Eigenvalues `(√3 + 1, 0, 1 - √3)` of `ex411Matrix`. -/
@[expose] def ex411Eigvals : Fin 3 → ℝ :=
  ![Real.sqrt 3 + 1, 0, 1 - Real.sqrt 3]

/-- Exact inverse `P⁻¹` of `ex411P` (with `(1, 1)` entry `1 / 2`). -/
@[expose] def ex411Pinv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(Real.sqrt 3 - 1) / 2, (Real.sqrt 3 - 1) / 2, 2 - Real.sqrt 3],
      ![-1 / 2, 1 / 2, 0],
      ![-Real.sqrt 3 / 6, -Real.sqrt 3 / 6, (Real.sqrt 3 + 3) / 6]]

/-- Normalized positive left Perron eigenvector of `ex411Matrix`. -/
@[expose] def ex411Eigvec : Fin 3 → ℝ :=
  ![(Real.sqrt 3 - 1) / 2, (Real.sqrt 3 - 1) / 2, 2 - Real.sqrt 3]

private lemma sq_sqrt3_real : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma pow3_sqrt3_real : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sq_sqrt3_real]

private lemma sqrt3_gt_one : 1 < Real.sqrt 3 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `ex411Matrix` is primitive (`ex411Matrix ^ 2 > 0`). -/
theorem ex411Matrix_isPrimitive : ex411Matrix.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ ex411Matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex411Matrix]
  refine ⟨hnn, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two]
  refine pos_mul_of_witness hnn hnn (k := 0) ?_ ?_
  · fin_cases i <;> norm_num [ex411Matrix]
  · fin_cases j <;> norm_num [ex411Matrix]

/-- `ex411P * ex411Pinv = 1`. -/
theorem ex411P_mul_ex411Pinv : ex411P * ex411Pinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex411P, ex411Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [sq_sqrt3_real] <;> ring

/-- `ex411Pinv * ex411P = 1`. -/
theorem ex411Pinv_mul_ex411P : ex411Pinv * ex411P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex411P, ex411Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [sq_sqrt3_real] <;> ring

/-- Diagonalization `ex411P * diagonal ex411Eigvals * ex411Pinv = ex411Matrix`. -/
theorem ex411Matrix_diag :
    ex411P * Matrix.diagonal ex411Eigvals * ex411Pinv = ex411Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex411P, ex411Pinv, ex411Eigvals, ex411Matrix, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [sq_sqrt3_real, pow3_sqrt3_real] <;> ring

/-- Closed-form diagonalized powers of `ex411Matrix` for all `n : ℕ`. -/
theorem ex411Matrix_pow (n : ℕ) :
    ex411Matrix ^ n =
      ex411P * Matrix.diagonal (fun i ↦ ex411Eigvals i ^ n) * ex411Pinv :=
  mul_diag_pow_inv_eq ex411P_mul_ex411Pinv ex411Pinv_mul_ex411P ex411Matrix_diag n

/-- Every component of `ex411Eigvec` is strictly positive. -/
theorem ex411Eigvec_pos (i : Fin 3) : 0 < ex411Eigvec i := by
  have h1 := sqrt3_gt_one
  have h2 := sqrt3_lt_two
  fin_cases i <;> simp [ex411Eigvec] <;> linarith

/-- The components of `ex411Eigvec` sum to `1`. -/
theorem ex411Eigvec_sum : ∑ i, ex411Eigvec i = 1 := by
  simp [ex411Eigvec, Fin.sum_univ_three]
  ring

/-- `ex411Eigvec` is a left eigenvector of `ex411Matrix` with eigenvalue `√3 + 1`. -/
theorem ex411Eigvec_vecMul :
    ex411Eigvec ᵥ* ex411Matrix = (Real.sqrt 3 + 1) • ex411Eigvec := by
  ext j
  fin_cases j <;>
    simp [ex411Eigvec, ex411Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [sq_sqrt3_real] <;> ring

/-- The Perron root of `ex411Matrix` is `√3 + 1`. -/
theorem ex411Matrix_perronRoot : ex411Matrix.perronRoot = Real.sqrt 3 + 1 :=
  perronRoot_eq_of_isPrimitive_vecMul ex411Matrix_isPrimitive
    (by linarith [sqrt3_gt_one]) ex411Eigvec_pos ex411Eigvec_vecMul

/-- Closed-form numerator of the `(1, 0)` projected spread ratio from `b` (`n ≥ 1`). -/
theorem ex411Matrix_pow_num {n : ℕ} (hn : 1 ≤ n) :
    (Pi.single (2 : Fin 3) (1 : ℝ) ᵥ* ex411Matrix ^ n) ⬝ᵥ ![1, 1, 0] =
      (2 * Real.sqrt 3 / 6) * (Real.sqrt 3 + 1) ^ n +
        (-2 * Real.sqrt 3 / 6) * (1 - Real.sqrt 3) ^ n := by
  have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  rw [ex411Matrix_pow]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.mul_apply,
    Fin.sum_univ_three, ex411P, ex411Pinv, ex411Eigvals, h0]
  ring_nf; simp only [sq_sqrt3_real]; ring

/-- Closed-form denominator of the `(1, 0)` projected spread ratio from `b` (`n ≥ 1`). -/
theorem ex411Matrix_pow_den {n : ℕ} (hn : 1 ≤ n) :
    (Pi.single (2 : Fin 3) (1 : ℝ) ᵥ* ex411Matrix ^ n) ⬝ᵥ ![1, 1, 1] =
      ((Real.sqrt 3 + 3) / 6) * (Real.sqrt 3 + 1) ^ n +
        ((3 - Real.sqrt 3) / 6) * (1 - Real.sqrt 3) ^ n := by
  have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  rw [ex411Matrix_pow]
  simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.mul_apply,
    Fin.sum_univ_three, ex411P, ex411Pinv, ex411Eigvals, h0]
  ring

/-- Exact projected spread rate limit `√3 - 1 = w₀ + w₁` for the `(1, 0)` example. -/
theorem ex411_spreadRate_tendsto :
    Tendsto (fun n : ℕ ↦
        ((Pi.single (2 : Fin 3) (1 : ℝ) ᵥ* ex411Matrix ^ n) ⬝ᵥ ![1, 1, 0]) /
          ((Pi.single (2 : Fin 3) (1 : ℝ) ᵥ* ex411Matrix ^ n) ⬝ᵥ ![1, 1, 1]))
      atTop (𝓝 (Real.sqrt 3 - 1)) ∧
      Real.sqrt 3 - 1 = ex411Eigvec 0 + ex411Eigvec 1 := by
  have h1 := sqrt3_gt_one
  have hr_pos : 0 < Real.sqrt 3 + 1 := by linarith
  have hq_norm : ‖(1 - Real.sqrt 3) / (Real.sqrt 3 + 1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr_pos, div_lt_one hr_pos, abs_of_neg (by linarith)]
    linarith
  have hpow0 : Tendsto (fun n : ℕ ↦ ((1 - Real.sqrt 3) / (Real.sqrt 3 + 1)) ^ n)
      atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm
  have hnum : Tendsto (fun n : ℕ ↦
      (2 * Real.sqrt 3 / 6) +
        (-2 * Real.sqrt 3 / 6) * ((1 - Real.sqrt 3) / (Real.sqrt 3 + 1)) ^ n)
      atTop (𝓝 (2 * Real.sqrt 3 / 6)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0)
  have hden : Tendsto (fun n : ℕ ↦
      ((Real.sqrt 3 + 3) / 6) +
        ((3 - Real.sqrt 3) / 6) * ((1 - Real.sqrt 3) / (Real.sqrt 3 + 1)) ^ n)
      atTop (𝓝 ((Real.sqrt 3 + 3) / 6)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0)
  have hquot := hnum.div hden (by linarith)
  have hlim_eq : (2 * Real.sqrt 3 / 6) / ((Real.sqrt 3 + 3) / 6) = Real.sqrt 3 - 1 := by
    have hne : Real.sqrt 3 + 3 ≠ 0 := by linarith
    field_simp [hne]; nlinarith [sq_sqrt3_real]
  rw [hlim_eq] at hquot
  refine ⟨hquot.congr' ?_, by simp [ex411Eigvec]⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply, ex411Matrix_pow_num hn, ex411Matrix_pow_den hn]
  have hpow_ne : (Real.sqrt 3 + 1) ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
  rw [div_pow]
  field_simp [hpow_ne]

end Ex411

/-! ### 2. Topological `(m, k) = (1, 1)` model (§4.1.2) -/

section Ex412

/-- Induced `ξ`-matrix `M^[2]` for the `(1, 1)` three-type topological spread model. -/
@[expose] def ex412Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 0, 1]]

/-- Eigenbasis matrix `P` for `ex412Matrix`. -/
@[expose] def ex412P : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -2], ![1, -1, 1], ![1, 1, 1]]

/-- Eigenvalues `(2, 1, -1)` of `ex412Matrix`. -/
@[expose] def ex412Eigvals : Fin 3 → ℝ := ![2, 1, -1]

/-- Inverse `P⁻¹` of `ex412P`. -/
@[expose] def ex412Pinv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, 1 / 3, 1 / 3], ![0, -1 / 2, 1 / 2], ![-1 / 3, 1 / 6, 1 / 6]]

/-- Normalized positive left Perron eigenvector `(1/3, 1/3, 1/3)` of `ex412Matrix`. -/
@[expose] def ex412Eigvec : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- `ex412Matrix` is primitive (`ex412Matrix ^ 2 > 0`). -/
theorem ex412Matrix_isPrimitive : ex412Matrix.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ ex412Matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex412Matrix]
  refine ⟨hnn, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [ex412Matrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- `ex412P * ex412Pinv = 1`. -/
theorem ex412P_mul_ex412Pinv : ex412P * ex412Pinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex412P, ex412Pinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

/-- `ex412Pinv * ex412P = 1`. -/
theorem ex412Pinv_mul_ex412P : ex412Pinv * ex412P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex412P, ex412Pinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

/-- Diagonalization `ex412P * diagonal ex412Eigvals * ex412Pinv = ex412Matrix`. -/
theorem ex412Matrix_diag :
    ex412P * Matrix.diagonal ex412Eigvals * ex412Pinv = ex412Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex412P, ex412Pinv, ex412Eigvals, ex412Matrix, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Closed-form diagonalized powers of `ex412Matrix` for all `n : ℕ`. -/
theorem ex412Matrix_pow (n : ℕ) :
    ex412Matrix ^ n =
      ex412P * Matrix.diagonal (fun i ↦ ex412Eigvals i ^ n) * ex412Pinv :=
  mul_diag_pow_inv_eq ex412P_mul_ex412Pinv ex412Pinv_mul_ex412P ex412Matrix_diag n

/-- Every component of `ex412Eigvec` is strictly positive. -/
theorem ex412Eigvec_pos (i : Fin 3) : 0 < ex412Eigvec i := by
  fin_cases i <;> norm_num [ex412Eigvec]

/-- The components of `ex412Eigvec` sum to `1`. -/
theorem ex412Eigvec_sum : ∑ i, ex412Eigvec i = 1 := by
  norm_num [ex412Eigvec, Fin.sum_univ_three]

/-- `ex412Eigvec` is a left eigenvector of `ex412Matrix` with eigenvalue `2`. -/
theorem ex412Eigvec_vecMul : ex412Eigvec ᵥ* ex412Matrix = (2 : ℝ) • ex412Eigvec := by
  ext j
  fin_cases j <;>
    norm_num [ex412Eigvec, ex412Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- The Perron root of `ex412Matrix` is `2`. -/
theorem ex412Matrix_perronRoot : ex412Matrix.perronRoot = 2 :=
  perronRoot_eq_of_isPrimitive_vecMul ex412Matrix_isPrimitive
    (by norm_num) ex412Eigvec_pos ex412Eigvec_vecMul

/-- Exact closed-form entries and row sum of row `2` of `ex412Matrix ^ n`. -/
theorem ex412Matrix_pow_row2_entries (n : ℕ) :
    (ex412Matrix ^ n) 2 0 = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 ∧
      (ex412Matrix ^ n) 2 1 = (2 : ℝ) ^ n / 3 - 1 / 2 + (-1 : ℝ) ^ n / 6 ∧
      (ex412Matrix ^ n) 2 2 = (2 : ℝ) ^ n / 3 + 1 / 2 + (-1 : ℝ) ^ n / 6 ∧
      (ex412Matrix ^ n) 2 0 + (ex412Matrix ^ n) 2 1 + (ex412Matrix ^ n) 2 2 = (2 : ℝ) ^ n := by
  have hrow : ex412Matrix *ᵥ (1 : Fin 3 → ℝ) = (2 : ℝ) • (1 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> norm_num [ex412Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsum := rowSum_pow_eq_pow_of_mulVec_one hrow n 2
  rw [Fin.sum_univ_three] at hsum
  rw [ex412Matrix_pow]
  refine ⟨?_, ?_, ?_, by rw [← ex412Matrix_pow]; exact hsum⟩ <;>
  · simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      ex412P, ex412Pinv, ex412Eigvals]
    ring

/-- Exact projected spread rate limit `2 / 3 = w₀ + w₁` for the `(1, 1)` example. -/
theorem ex412_spreadRate_tendsto :
    Tendsto (fun n : ℕ ↦
        ((ex412Matrix ^ n) 2 0 + (ex412Matrix ^ n) 2 1) /
          ((ex412Matrix ^ n) 2 0 + (ex412Matrix ^ n) 2 1 + (ex412Matrix ^ n) 2 2))
      atTop (𝓝 (2 / 3)) ∧
      (2 : ℝ) / 3 = ex412Eigvec 0 + ex412Eigvec 1 := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hnhalf : Tendsto (fun n : ℕ ↦ ((-1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦
      (2 / 3 : ℝ) - (1 / 2) * (1 / 2 : ℝ) ^ n - (1 / 6) * (-1 / 2 : ℝ) ^ n)
      atTop (𝓝 (2 / 3)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hhalf)).sub
      (tendsto_const_nhds.mul hnhalf)
  refine ⟨hlim.congr fun n ↦ ?_, by norm_num [ex412Eigvec]⟩
  obtain ⟨h0, h1, _, hsum⟩ := ex412Matrix_pow_row2_entries n
  rw [hsum, h0, h1]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [show (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by rw [div_pow, one_pow],
    show (-1 / 2 : ℝ) ^ n = (-1 : ℝ) ^ n / (2 : ℝ) ^ n by rw [div_pow]]
  field_simp [h2ne]
  ring

end Ex412

/-! ### 3. Topological `(m, k) = (2, 0)` model (§4.1.3) -/

section Ex413

/-- Induced `ξ`-matrix `M` over `B^[1]` for the `(2, 0)` topological spread model. -/
@[expose] def ex413Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![1, 0, 1, 0]]

/-- Complex eigenvalues `(2, 0, (-1 - i√3)/2, (-1 + i√3)/2)` of `ex413Matrix`. -/
@[expose] def ex413Eigvals : Fin 4 → ℂ :=
  ![2, 0, (-1 - Complex.I * Real.sqrt 3) / 2, (-1 + Complex.I * Real.sqrt 3) / 2]

/-- Complex eigenbasis matrix `P` for `ex413Matrix`. -/
@[expose] def ex413P : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![1, 1, (-3 - Complex.I * Real.sqrt 3) / 2, (-3 + Complex.I * Real.sqrt 3) / 2],
      ![1, 1, -1 + Complex.I * Real.sqrt 3, -1 - Complex.I * Real.sqrt 3],
      ![1, -1, 1, 1],
      ![1, 1, 1, 1]]

/-- Exact inverse `P⁻¹` of `ex413P`. -/
@[expose] def ex413Pinv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![2 / 7, 1 / 7, 1 / 2, 1 / 14],
      ![0, 0, -1 / 2, 1 / 2],
      ![(-3 + 2 * Complex.I * Real.sqrt 3) / 21,
        (-3 - 5 * Complex.I * Real.sqrt 3) / 42, 0, (9 + Complex.I * Real.sqrt 3) / 42],
      ![(-3 - 2 * Complex.I * Real.sqrt 3) / 21,
        (-3 + 5 * Complex.I * Real.sqrt 3) / 42, 0, (9 - Complex.I * Real.sqrt 3) / 42]]

/-- Normalized positive left Perron eigenvector `(2/7, 1/7, 1/2, 1/14)` of `ex413Matrix`. -/
@[expose] def ex413Eigvec : Fin 4 → ℝ := ![2 / 7, 1 / 7, 1 / 2, 1 / 14]

private lemma sq_ofReal_sqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast sq_sqrt3_real

/-- `ex413Matrix` is primitive (`ex413Matrix ^ 4 > 0`). -/
theorem ex413Matrix_isPrimitive : ex413Matrix.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ ex413Matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex413Matrix]
  have hsq : ex413Matrix ^ 2 = Matrix.of
      ![![1, 0, 2, 1], ![2, 0, 2, 0], ![1, 1, 2, 0], ![1, 1, 2, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_four, ex413Matrix]
  have hsq_nn : ∀ i j, 0 ≤ (ex413Matrix ^ 2) i j := fun i j ↦ by
    rw [hsq]; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hnn, 4, by norm_num, fun i j ↦ ?_⟩
  rw [show ex413Matrix ^ 4 = ex413Matrix ^ 2 * ex413Matrix ^ 2 by rw [← pow_add]]
  refine pos_mul_of_witness hsq_nn hsq_nn (k := if j = 1 then 2 else 0) ?_ ?_
  · split_ifs <;> rw [hsq] <;> fin_cases i <;> norm_num
  · fin_cases j <;> rw [hsq] <;> norm_num

/-- `ex413P * ex413Pinv = 1`. -/
theorem ex413P_mul_ex413Pinv : ex413P * ex413Pinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex413P, ex413Pinv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [Complex.I_sq, sq_ofReal_sqrt3] <;> ring

/-- `ex413Pinv * ex413P = 1`. -/
theorem ex413Pinv_mul_ex413P : ex413Pinv * ex413P = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex413P, ex413Pinv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [Complex.I_sq, sq_ofReal_sqrt3] <;> ring

/-- Complex diagonalization `ex413P * diagonal ex413Eigvals * ex413Pinv = M.map Complex.ofReal`. -/
theorem ex413Matrix_diag :
    ex413P * Matrix.diagonal ex413Eigvals * ex413Pinv = ex413Matrix.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex413P, ex413Pinv, ex413Eigvals, ex413Matrix, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [Complex.I_sq, sq_ofReal_sqrt3] <;> ring

/-- Closed-form diagonalized powers of `ex413Matrix` over `ℂ` for all `n : ℕ`. -/
theorem ex413Matrix_pow (n : ℕ) :
    (ex413Matrix ^ n).map Complex.ofReal =
      ex413P * Matrix.diagonal (fun i ↦ ex413Eigvals i ^ n) * ex413Pinv := by
  have hmap : (ex413Matrix ^ n).map Complex.ofReal = (ex413Matrix.map Complex.ofReal) ^ n := by
    rw [← funext Complex.ofRealHom_eq_coe, ← Matrix.map_pow]
  rw [hmap]
  exact mul_diag_pow_inv_eq ex413P_mul_ex413Pinv ex413Pinv_mul_ex413P ex413Matrix_diag n

/-- Every component of `ex413Eigvec` is strictly positive. -/
theorem ex413Eigvec_pos (i : Fin 4) : 0 < ex413Eigvec i := by
  fin_cases i <;> norm_num [ex413Eigvec]

/-- The components of `ex413Eigvec` sum to `1`. -/
theorem ex413Eigvec_sum : ∑ i, ex413Eigvec i = 1 := by
  norm_num [ex413Eigvec, Fin.sum_univ_four]

/-- `ex413Eigvec` is a left eigenvector of `ex413Matrix` with eigenvalue `2`. -/
theorem ex413Eigvec_vecMul : ex413Eigvec ᵥ* ex413Matrix = (2 : ℝ) • ex413Eigvec := by
  ext j
  fin_cases j <;>
    norm_num [ex413Eigvec, ex413Matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

/-- The Perron root of `ex413Matrix` is `2`. -/
theorem ex413Matrix_perronRoot : ex413Matrix.perronRoot = 2 :=
  perronRoot_eq_of_isPrimitive_vecMul ex413Matrix_isPrimitive
    (by norm_num) ex413Eigvec_pos ex413Eigvec_vecMul

/-- Exact closed form for `(ex413Matrix ^ n) 3 0 + (ex413Matrix ^ n) 3 1` when `n ≥ 1`. -/
theorem ex413Matrix_pow_entry01 {n : ℕ} (hn : 1 ≤ n) :
    (((ex413Matrix ^ n) 3 0 + (ex413Matrix ^ n) 3 1 : ℝ) : ℂ) =
      (3 / 7 : ℂ) * (2 : ℂ) ^ n +
        ((-9 - Complex.I * Real.sqrt 3) / 42) * ((-1 - Complex.I * Real.sqrt 3) / 2) ^ n +
        ((-9 + Complex.I * Real.sqrt 3) / 42) * ((-1 + Complex.I * Real.sqrt 3) / 2) ^ n := by
  have h0 : (0 : ℂ) ^ n = 0 := zero_pow (by omega)
  have hmat := ex413Matrix_pow n
  have e0 := congrFun (congrFun hmat 3) 0
  have e1 := congrFun (congrFun hmat 3) 1
  simp only [Matrix.map_apply] at e0 e1
  push_cast
  rw [e0, e1]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    ex413P, ex413Pinv, ex413Eigvals, h0]
  ring

/-- Exact closed form `(ex413Matrix ^ n) 3 2 = (1 / 2) * 2 ^ n` when `n ≥ 1`. -/
theorem ex413Matrix_pow_entry2 {n : ℕ} (hn : 1 ≤ n) :
    (ex413Matrix ^ n) 3 2 = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
  have h0 : (0 : ℂ) ^ n = 0 := zero_pow (by omega)
  have e2 := congrFun (congrFun (ex413Matrix_pow n) 3) 2
  simp only [Matrix.map_apply] at e2
  apply Complex.ofReal_injective
  push_cast
  rw [e2]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    ex413P, ex413Pinv, ex413Eigvals, h0]
  ring

/-- Row `3` of `ex413Matrix ^ n` sums to `2 ^ n` for every `n : ℕ`. -/
theorem ex413Matrix_pow_row3_sum (n : ℕ) : ∑ j, (ex413Matrix ^ n) 3 j = (2 : ℝ) ^ n := by
  have hrow : ex413Matrix *ᵥ (1 : Fin 4 → ℝ) = (2 : ℝ) • (1 : Fin 4 → ℝ) := by
    ext i; fin_cases i <;> norm_num [ex413Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact rowSum_pow_eq_pow_of_mulVec_one hrow n 3

private lemma norm_omega_div_two_lt_one (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖((-1 + s * Complex.I * Real.sqrt 3) / 2 : ℂ) / 2‖ < 1 := by
  have hnorm_sq : ‖((-1 + s * Complex.I * Real.sqrt 3) / 4 : ℂ)‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (((-1 + s * Complex.I * Real.sqrt 3) / 4 : ℂ)).re = -1 / 4 := by
      simp [Complex.ofReal_re]
    have him : (((-1 + s * Complex.I * Real.sqrt 3) / 4 : ℂ)).im = s * Real.sqrt 3 / 4 := by
      simp
    rw [Complex.normSq_apply, hre, him]
    rcases hs with rfl | rfl <;> nlinarith [sq_sqrt3_real]
  have hdiv : ((-1 + s * Complex.I * Real.sqrt 3) / 2 : ℂ) / 2 =
      (-1 + s * Complex.I * Real.sqrt 3) / 4 := by ring
  rw [hdiv]
  nlinarith [norm_nonneg ((-1 + s * Complex.I * Real.sqrt 3) / 4 : ℂ), hnorm_sq]

/-- Exact projected spread rate limit `13 / 14 = 3 / 7 + 1 / 2` for the `(2, 0)` example. -/
theorem ex413_spreadRate_tendsto :
    Tendsto (fun n : ℕ ↦
        ((ex413Matrix ^ n) 3 0 + (ex413Matrix ^ n) 3 1 + (ex413Matrix ^ n) 3 2) /
          ∑ j, (ex413Matrix ^ n) 3 j)
      atTop (𝓝 (13 / 14)) ∧
      (13 : ℝ) / 14 = ex413Eigvec 0 + ex413Eigvec 1 + ex413Eigvec 2 := by
  let ω₁ : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2
  let ω₂ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hω₁ : ‖ω₁ / 2‖ < 1 := by
    simpa [ω₁, sub_eq_add_neg, neg_mul] using norm_omega_div_two_lt_one (-1) (Or.inr rfl)
  have hω₂ : ‖ω₂ / 2‖ < 1 := by
    simpa [ω₂] using norm_omega_div_two_lt_one 1 (Or.inl rfl)
  have hlim₁ : Tendsto (fun n : ℕ ↦ (ω₁ / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hω₁
  have hlim₂ : Tendsto (fun n : ℕ ↦ (ω₂ / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hω₂
  let c₁ : ℂ := (-9 - Complex.I * Real.sqrt 3) / 42
  let c₂ : ℂ := (-9 + Complex.I * Real.sqrt 3) / 42
  have hClim : Tendsto (fun n : ℕ ↦
      (13 / 14 : ℂ) + c₁ * (ω₁ / 2) ^ n + c₂ * (ω₂ / 2) ^ n) atTop (𝓝 (13 / 14 : ℂ)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hlim₁)).add
      (tendsto_const_nhds.mul hlim₂)
  have h13 : ((13 / 14 : ℂ)).re = 13 / 14 := by
    rw [show (13 / 14 : ℂ) = ((13 / 14 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hRlim : Tendsto (fun n : ℕ ↦
      ((13 / 14 : ℂ) + c₁ * (ω₁ / 2) ^ n + c₂ * (ω₂ / 2) ^ n).re) atTop (𝓝 (13 / 14 : ℝ)) := by
    simpa only [Function.comp_def, h13] using
      (Complex.continuous_re.tendsto (13 / 14 : ℂ)).comp hClim
  refine ⟨hRlim.congr' ?_, by norm_num [ex413Eigvec]⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h01 := ex413Matrix_pow_entry01 hn
  have h2 := ex413Matrix_pow_entry2 hn
  have hsum := ex413Matrix_pow_row3_sum n
  have hCeq : ((((ex413Matrix ^ n) 3 0 + (ex413Matrix ^ n) 3 1 +
      (ex413Matrix ^ n) 3 2) / ∑ j, (ex413Matrix ^ n) 3 j : ℝ) : ℂ) =
      (13 / 14 : ℂ) + c₁ * (ω₁ / 2) ^ n + c₂ * (ω₂ / 2) ^ n := by
    rw [hsum]
    push_cast
    rw [add_div, ← Complex.ofReal_add, h01, h2]
    push_cast
    simp only [ω₁, ω₂, c₁, c₂, div_pow]
    field_simp [h2ne]
    ring
  exact congrArg Complex.re hCeq.symm

end Ex413

/-! ### 4. Random 5-type `0`-block model (§4.2.1) -/

section Ex421

private def ex421Weight : Fin 5 → Fin 3 → ℝ
  | 0 => ![2 / 5, 3 / 5, 0]
  | 1 => ![1 / 3, 1 / 3, 1 / 3]
  | 2 => ![2 / 3, 1 / 3, 0]
  | 3 => ![1 / 5, 4 / 5, 0]
  | 4 => ![1 / 2, 1 / 2, 0]

/-- Offspring distribution `PMF`s `{p^(A₁), p^(A₂), p^(B₁), p^(B₂), p^(C₁)}` for the five-type
random `0`-block model. -/
def ex421Probs (i : Fin 5) : PMF (Fin 3) :=
  finPMF (ex421Weight i)
    (fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [ex421Weight])
    (by fin_cases i <;> norm_num [ex421Weight, Fin.sum_univ_three])

/-- Offspring count vectors for the five-type random `0`-block model. -/
@[expose] def ex421Offspring : Fin 5 → Fin 3 → (Fin 5 → ℕ)
  | 0 => ![![0, 1, 0, 0, 1], ![1, 0, 3, 1, 0], ![0, 0, 0, 0, 0]]
  | 1 => ![![1, 2, 0, 1, 0], ![2, 0, 1, 1, 0], ![0, 0, 2, 0, 1]]
  | 2 => ![![0, 0, 3, 1, 1], ![1, 1, 1, 0, 1], ![0, 0, 0, 0, 0]]
  | 3 => ![![0, 2, 1, 1, 0], ![1, 1, 0, 0, 2], ![0, 0, 0, 0, 0]]
  | 4 => ![![2, 0, 0, 0, 3], ![0, 1, 3, 1, 0], ![0, 0, 0, 0, 0]]

theorem ex421Offspring_def : ex421Offspring =
    ![![![0, 1, 0, 0, 1], ![1, 0, 3, 1, 0], ![0, 0, 0, 0, 0]],
      ![![1, 2, 0, 1, 0], ![2, 0, 1, 1, 0], ![0, 0, 2, 0, 1]],
      ![![0, 0, 3, 1, 1], ![1, 1, 1, 0, 1], ![0, 0, 0, 0, 0]],
      ![![0, 2, 1, 1, 0], ![1, 1, 0, 0, 2], ![0, 0, 0, 0, 0]],
      ![![2, 0, 0, 0, 3], ![0, 1, 3, 1, 0], ![0, 0, 0, 0, 0]]] := by
  funext i; fin_cases i <;> rfl

/-- Exact offspring mean matrix for the five-type `0`-block model (`(1, 1)` entry `2 / 3`). -/
@[expose] def ex421MeanTrue : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![3 / 5, 2 / 5, 9 / 5, 3 / 5, 2 / 5], ![1, 2 / 3, 1, 2 / 3, 1 / 3],
      ![1 / 3, 1 / 3, 7 / 3, 2 / 3, 1], ![4 / 5, 6 / 5, 1 / 5, 1 / 5, 8 / 5],
      ![1, 1 / 2, 3 / 2, 1 / 2, 3 / 2]]

theorem ex421MeanTrue_def : ex421MeanTrue =
    Matrix.of
      ![![3 / 5, 2 / 5, 9 / 5, 3 / 5, 2 / 5], ![1, 2 / 3, 1, 2 / 3, 1 / 3],
        ![1 / 3, 1 / 3, 7 / 3, 2 / 3, 1], ![4 / 5, 6 / 5, 1 / 5, 1 / 5, 8 / 5],
        ![1, 1 / 2, 3 / 2, 1 / 2, 3 / 2]] := rfl

/-- Printed `5 × 5` matrix for the five-type `0`-block model (`(1, 1)` entry `2 / 5`). -/
@[expose] def ex421MeanPrinted : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![3 / 5, 2 / 5, 9 / 5, 3 / 5, 2 / 5], ![1, 2 / 5, 1, 2 / 3, 1 / 3],
      ![1 / 3, 1 / 3, 7 / 3, 2 / 3, 1], ![4 / 5, 6 / 5, 1 / 5, 1 / 5, 8 / 5],
      ![1, 1 / 2, 3 / 2, 1 / 2, 3 / 2]]

/-- `0`-block code `Φ : {A₁, A₂, B₁, B₂, C₁} → {A, B, C}` for the five-type `0`-block model. -/
@[expose] def ex421Code : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- Paper's 6-digit normalized left eigenvector approximation for `ex421MeanPrinted`. -/
@[expose] def ex421EigvecApproxPaper : Fin 5 → ℝ :=
  ![0.151791, 0.114156, 0.372625, 0.127317, 0.234111]

/-- Rational eigenvector bracket witness for `ex421MeanTrue`. -/
@[expose] def ex421EigvecBracketTrue : Fin 5 → ℝ :=
  ![0.151514, 0.120746, 0.369412, 0.126792, 0.231536]

/-- Rational eigenvector bracket witness for `ex421MeanPrinted`. -/
@[expose] def ex421EigvecBracketPrinted : Fin 5 → ℝ :=
  ![0.1517912, 0.1141559, 0.3726254, 0.1273165, 0.2341110]

/-- `ex421MeanTrue` equals `offspringMeanMatrix ex421Probs ex421Offspring`. -/
theorem ex421MeanTrue_eq_offspringMeanMatrix :
    offspringMeanMatrix ex421Probs ex421Offspring = ex421MeanTrue := by
  ext i j
  simp only [offspringMeanMatrix_apply, ex421Probs, finPMF_toReal]
  fin_cases i <;> fin_cases j <;>
    norm_num [ex421Weight, ex421Offspring, ex421MeanTrue, Fin.sum_univ_three]

/-- `ex421MeanTrue` is entrywise strictly positive, hence primitive. -/
theorem ex421MeanTrue_isPrimitive : ex421MeanTrue.IsPrimitive := by
  have hpos : ∀ i j, 0 < ex421MeanTrue i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex421MeanTrue]
  exact ⟨fun i j ↦ (hpos i j).le, 1, by norm_num, fun i j ↦ by simpa using hpos i j⟩

/-- `ex421MeanPrinted` is entrywise strictly positive, hence primitive. -/
theorem ex421MeanPrinted_isPrimitive : ex421MeanPrinted.IsPrimitive := by
  have hpos : ∀ i j, 0 < ex421MeanPrinted i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex421MeanPrinted]
  exact ⟨fun i j ↦ (hpos i j).le, 1, by norm_num, fun i j ↦ by simpa using hpos i j⟩

/-- Collatz–Wielandt bracket `ex421MeanTrue.perronRoot ∈ (4.407, 4.408)`. -/
theorem ex421MeanTrue_perronRoot_bounds :
    4.407 < ex421MeanTrue.perronRoot ∧ ex421MeanTrue.perronRoot < 4.408 := by
  have hw : ∀ i, 0 < ex421EigvecBracketTrue i := fun i ↦ by
    fin_cases i <;> norm_num [ex421EigvecBracketTrue]
  refine perronRoot_between_of_isPrimitive ex421MeanTrue_isPrimitive hw ?_ ?_ <;> intro j <;>
    fin_cases j <;>
    norm_num [ex421EigvecBracketTrue, ex421MeanTrue, Matrix.vecMul, dotProduct, Fin.sum_univ_five]

/-- Collatz–Wielandt bracket `ex421MeanPrinted.perronRoot ∈ (4.38367, 4.38369)`. -/
theorem ex421MeanPrinted_perronRoot_bounds :
    4.38367 < ex421MeanPrinted.perronRoot ∧ ex421MeanPrinted.perronRoot < 4.38369 := by
  have hw : ∀ i, 0 < ex421EigvecBracketPrinted i := fun i ↦ by
    fin_cases i <;> norm_num [ex421EigvecBracketPrinted]
  refine perronRoot_between_of_isPrimitive ex421MeanPrinted_isPrimitive hw ?_ ?_ <;> intro j <;>
    fin_cases j <;>
    norm_num [ex421EigvecBracketPrinted, ex421MeanPrinted, Matrix.vecMul, dotProduct,
      Fin.sum_univ_five]

/-- Verification of the paper's 6-digit eigenvector, ratio accuracy, and projected sums for the
five-type `0`-block model. -/
theorem ex421EigvecApproxPaper_properties :
    (∀ i, 0 < ex421EigvecApproxPaper i) ∧
      ∑ i, ex421EigvecApproxPaper i = 1 ∧
      (∀ j, |(ex421EigvecApproxPaper ᵥ* ex421MeanPrinted) j / ex421EigvecApproxPaper j -
          ex421MeanPrinted.perronRoot| < 2e-5) ∧
      (∀ j, |(ex421EigvecApproxPaper ᵥ* ex421MeanPrinted) j / ex421EigvecApproxPaper j -
          4.38368| < 2.5e-5) ∧
      (∑ i with ex421Code i = 0, ex421EigvecApproxPaper i = 0.265947) ∧
      (∑ i with ex421Code i = 1, ex421EigvecApproxPaper i = 0.499942) ∧
      (∑ i with ex421Code i = 2, ex421EigvecApproxPaper i = 0.234111) := by
  have hw_pos : ∀ i, 0 < ex421EigvecApproxPaper i := fun i ↦ by
    fin_cases i <;> norm_num [ex421EigvecApproxPaper]
  have hw_sum : ∑ i, ex421EigvecApproxPaper i = 1 := by
    norm_num [ex421EigvecApproxPaper, Fin.sum_univ_five]
  have htight : 4.3836749 < ex421MeanPrinted.perronRoot ∧
      ex421MeanPrinted.perronRoot < 4.3836772 := by
    have hv : ∀ i, 0 < ex421EigvecBracketPrinted i := fun i ↦ by
      fin_cases i <;> norm_num [ex421EigvecBracketPrinted]
    refine perronRoot_between_of_isPrimitive ex421MeanPrinted_isPrimitive hv ?_ ?_ <;>
      intro j <;> fin_cases j <;>
      norm_num [ex421EigvecBracketPrinted, ex421MeanPrinted, Matrix.vecMul, dotProduct,
        Fin.sum_univ_five]
  have hratio_lo : ∀ j, 4.3836578 <
      (ex421EigvecApproxPaper ᵥ* ex421MeanPrinted) j / ex421EigvecApproxPaper j := fun j ↦ by
    fin_cases j <;> norm_num [ex421EigvecApproxPaper, ex421MeanPrinted, Matrix.vecMul,
      dotProduct, Fin.sum_univ_five]
  have hratio_hi : ∀ j,
      (ex421EigvecApproxPaper ᵥ* ex421MeanPrinted) j / ex421EigvecApproxPaper j < 4.3836824 :=
    fun j ↦ by
      fin_cases j <;> norm_num [ex421EigvecApproxPaper, ex421MeanPrinted, Matrix.vecMul,
        dotProduct, Fin.sum_univ_five]
  have hf0 : Finset.univ.filter (fun i : Fin 5 ↦ ex421Code i = 0) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 5 ↦ ex421Code i = 1) = {2, 3} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 5 ↦ ex421Code i = 2) = {4} := by decide
  refine ⟨hw_pos, hw_sum, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith [htight.1, htight.2, hratio_lo j, hratio_hi j]
  · rw [abs_sub_lt_iff]; constructor <;> linarith [hratio_lo j, hratio_hi j]
  · rw [hf0]; norm_num [ex421EigvecApproxPaper]
  · rw [hf1]; norm_num [ex421EigvecApproxPaper]
  · rw [hf2]; norm_num [ex421EigvecApproxPaper]

end Ex421

/-! ### 5. Examples `ex: r1`, `ex: r2`, and §4.2.2 -/

section Ex422

private def exR1Weight : Fin 2 → Fin 2 → ℝ
  | 0 => ![1 / 3, 2 / 3]
  | 1 => ![1 / 2, 1 / 2]

/-- Spread distribution `PMF`s for the two-type random `1`-spread model. -/
def exR1Probs (i : Fin 2) : PMF (Fin 2) :=
  finPMF (exR1Weight i)
    (fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [exR1Weight])
    (by fin_cases i <;> norm_num [exR1Weight, Fin.sum_univ_two])

/-- Offspring count vectors for the two-type random `1`-spread model. -/
@[expose] def exR1Offspring : Fin 2 → Fin 2 → (Fin 2 → ℕ)
  | 0 => ![![1, 1], ![2, 1]]
  | 1 => ![![1, 0], ![1, 1]]

/-- Exact offspring mean matrix `[[5/3, 1], [1, 1/2]]` for the two-type random `1`-spread
model. -/
@[expose] def exR1Mean : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5 / 3, 1], ![1, 1 / 2]]

theorem exR1Mean_def : exR1Mean = Matrix.of ![![5 / 3, 1], ![1, 1 / 2]] := rfl

/-- Normalized positive left Perron eigenvector of `exR1Mean`. -/
@[expose] def exR1Eigvec : Fin 2 → ℝ :=
  ![(7 + Real.sqrt 193) / (19 + Real.sqrt 193), 12 / (19 + Real.sqrt 193)]

private lemma sq_sqrt193 : Real.sqrt 193 ^ 2 = 193 := Real.sq_sqrt (by norm_num)

private lemma sqrt193_bounds : 13.892 < Real.sqrt 193 ∧ Real.sqrt 193 < 13.904 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13.892)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13.904)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `exR1Mean` equals `offspringMeanMatrix exR1Probs exR1Offspring`. -/
theorem exR1Mean_eq_offspringMeanMatrix :
    offspringMeanMatrix exR1Probs exR1Offspring = exR1Mean := by
  ext i j
  simp only [offspringMeanMatrix_apply, exR1Probs, finPMF_toReal]
  fin_cases i <;> fin_cases j <;>
    norm_num [exR1Weight, exR1Offspring, exR1Mean, Fin.sum_univ_two]

/-- `exR1Mean` is entrywise strictly positive, hence primitive. -/
theorem exR1Mean_isPrimitive : exR1Mean.IsPrimitive := by
  have hpos : ∀ i j, 0 < exR1Mean i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [exR1Mean]
  exact ⟨fun i j ↦ (hpos i j).le, 1, by norm_num, fun i j ↦ by simpa using hpos i j⟩

/-- `exR1Eigvec` is positive, sums to `1`, and is a left eigenvector for `(13 + √193) / 12`. -/
theorem exR1Eigvec_properties :
    (∀ i, 0 < exR1Eigvec i) ∧ ∑ i, exR1Eigvec i = 1 ∧
      exR1Eigvec ᵥ* exR1Mean = ((13 + Real.sqrt 193) / 12) • exR1Eigvec := by
  have hlo := sqrt193_bounds.1
  have hpos : ∀ i, 0 < exR1Eigvec i := fun i ↦ by
    fin_cases i <;> dsimp [exR1Eigvec] <;> exact div_pos (by linarith) (by linarith)
  have hden : 19 + Real.sqrt 193 ≠ 0 := by linarith
  have hsum : ∑ i, exR1Eigvec i = 1 := by
    simp [exR1Eigvec, Fin.sum_univ_two]; field_simp [hden]; ring
  have heig : exR1Eigvec ᵥ* exR1Mean = ((13 + Real.sqrt 193) / 12) • exR1Eigvec := by
    ext j
    fin_cases j <;>
      simp [exR1Eigvec, exR1Mean, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hden] <;> nlinarith [sq_sqrt193]
  exact ⟨hpos, hsum, heig⟩

/-- Exact Perron root `(13 + √193) / 12 ∈ (2.241, 2.242)` of `exR1Mean`. -/
theorem exR1Mean_perronRoot :
    exR1Mean.perronRoot = (13 + Real.sqrt 193) / 12 ∧
      2.241 < exR1Mean.perronRoot ∧ exR1Mean.perronRoot < 2.242 := by
  have hlo := sqrt193_bounds.1
  have hhi := sqrt193_bounds.2
  have hρ : exR1Mean.perronRoot = (13 + Real.sqrt 193) / 12 :=
    perronRoot_eq_of_isPrimitive_vecMul exR1Mean_isPrimitive (by linarith)
      exR1Eigvec_properties.1 exR1Eigvec_properties.2.2
  exact ⟨hρ, by rw [hρ]; linarith, by rw [hρ]; linarith⟩

private def exR2Weight : Fin 4 → Fin 6 → ℝ
  | 0 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0]
  | 1 => ![1 / 18, 1 / 18, 2 / 9, 2 / 9, 2 / 9, 2 / 9]
  | 2 => ![1 / 3, 2 / 3, 0, 0, 0, 0]
  | 3 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0]

/-- Induced `4`-type spread distribution `PMF`s `{p^(b₁), p^(b₂), p^(b₃), p^(b₄)}` for the
induced `1`-block model (with `p^(b₄)(0,1,1,0) = p^(b₄)(0,1,0,1) = 1/3`). -/
def exR2Probs (i : Fin 4) : PMF (Fin 6) :=
  finPMF (exR2Weight i)
    (fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [exR2Weight])
    (by fin_cases i <;> norm_num [exR2Weight, Fin.sum_univ_six])

/-- Induced `4`-type offspring vectors for the induced `1`-block model. -/
@[expose] def exR2Offspring : Fin 4 → Fin 6 → (Fin 4 → ℕ)
  | 0 => ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1],
      ![0, 0, 0, 0], ![0, 0, 0, 0]]
  | 1 => ![![2, 0, 1, 0], ![2, 0, 0, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
      ![0, 2, 1, 0], ![0, 2, 0, 1]]
  | 2 => ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0]]
  | 3 => ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1],
      ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Exact `4 × 4` induced offspring mean matrix `M^[2]` for the induced `1`-block model. -/
@[expose] def ex422MeanTrue : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / 3, 2 / 3, 1 / 2, 1 / 2],
      ![2 / 3, 4 / 3, 1 / 2, 1 / 2],
      ![1 / 3, 2 / 3, 0, 0],
      ![1 / 3, 2 / 3, 1 / 2, 1 / 2]]

theorem ex422MeanTrue_def : ex422MeanTrue =
    Matrix.of
      ![![1 / 3, 2 / 3, 1 / 2, 1 / 2],
        ![2 / 3, 4 / 3, 1 / 2, 1 / 2],
        ![1 / 3, 2 / 3, 0, 0],
        ![1 / 3, 2 / 3, 1 / 2, 1 / 2]] := rfl

/-- Printed `4 × 4` matrix `M^[2]` with row 4 entries `5 / 6, 1 / 6`. -/
@[expose] def ex422MeanPrinted : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / 3, 2 / 3, 1 / 2, 1 / 2],
      ![2 / 3, 4 / 3, 1 / 2, 1 / 2],
      ![1 / 3, 2 / 3, 0, 0],
      ![1 / 3, 2 / 3, 5 / 6, 1 / 6]]

/-- Associated `0`-block code `Φ^[1] : {b₁, b₂, b₃, b₄} → {a, b}` for the `4`-type model. -/
@[expose] def ex422Code : Fin 4 → Fin 2 := ![0, 1, 0, 1]

theorem ex422Code_def : ex422Code = ![0, 1, 0, 1] := rfl

/-- Exact normalized positive left Perron eigenvector of `ex422MeanTrue` in `ℚ(√193)`. -/
@[expose] def ex422EigvecTrue : Fin 4 → ℝ :=
  ![(7 + Real.sqrt 193) / (3 * (19 + Real.sqrt 193)),
    2 * (7 + Real.sqrt 193) / (3 * (19 + Real.sqrt 193)),
    6 / (19 + Real.sqrt 193),
    6 / (19 + Real.sqrt 193)]

/-- Paper's 6-digit normalized left eigenvector approximation for `ex422MeanPrinted`. -/
@[expose] def ex422EigvecApproxPaper : Fin 4 → ℝ :=
  ![0.213874, 0.427749, 0.202534, 0.155843]

/-- `ex422MeanTrue` equals `offspringMeanMatrix exR2Probs exR2Offspring`. -/
theorem ex422MeanTrue_eq_offspringMeanMatrix :
    offspringMeanMatrix exR2Probs exR2Offspring = ex422MeanTrue := by
  ext i j
  simp only [offspringMeanMatrix_apply, exR2Probs, finPMF_toReal]
  fin_cases i <;> fin_cases j <;>
    norm_num [exR2Weight, exR2Offspring, ex422MeanTrue, Fin.sum_univ_six]

/-- `ex422MeanTrue` is primitive (`(ex422MeanTrue ^ 2) i j > 0` for all `i, j`). -/
theorem ex422MeanTrue_isPrimitive : ex422MeanTrue.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ ex422MeanTrue i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex422MeanTrue]
  refine ⟨hnn, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two]
  refine pos_mul_of_witness hnn hnn (k := 0) ?_ ?_
  · fin_cases i <;> norm_num [ex422MeanTrue]
  · fin_cases j <;> norm_num [ex422MeanTrue]

/-- `ex422MeanPrinted` is primitive (`(ex422MeanPrinted ^ 2) i j > 0` for all `i, j`). -/
theorem ex422MeanPrinted_isPrimitive : ex422MeanPrinted.IsPrimitive := by
  have hnn : ∀ i j, 0 ≤ ex422MeanPrinted i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex422MeanPrinted]
  refine ⟨hnn, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two]
  refine pos_mul_of_witness hnn hnn (k := 0) ?_ ?_
  · fin_cases i <;> norm_num [ex422MeanPrinted]
  · fin_cases j <;> norm_num [ex422MeanPrinted]

/-- Exact Perron eigenvector properties and `1`-block projected limits for `ex422MeanTrue`. -/
theorem ex422EigvecTrue_properties :
    (∀ i, 0 < ex422EigvecTrue i) ∧ ∑ i, ex422EigvecTrue i = 1 ∧
      ex422EigvecTrue ᵥ* ex422MeanTrue = ((13 + Real.sqrt 193) / 12) • ex422EigvecTrue ∧
      ex422EigvecTrue 0 + ex422EigvecTrue 2 =
        (25 + Real.sqrt 193) / (3 * (19 + Real.sqrt 193)) ∧
      ex422EigvecTrue 1 + ex422EigvecTrue 3 =
        (32 + 2 * Real.sqrt 193) / (3 * (19 + Real.sqrt 193)) := by
  have hlo := sqrt193_bounds.1
  have hden : 19 + Real.sqrt 193 ≠ 0 := by linarith
  have hpos : ∀ i, 0 < ex422EigvecTrue i := fun i ↦ by
    fin_cases i <;> dsimp [ex422EigvecTrue] <;> exact div_pos (by linarith) (by linarith)
  have hsum : ∑ i, ex422EigvecTrue i = 1 := by
    simp [ex422EigvecTrue, Fin.sum_univ_four]; field_simp [hden]; ring
  have heig : ex422EigvecTrue ᵥ* ex422MeanTrue =
      ((13 + Real.sqrt 193) / 12) • ex422EigvecTrue := by
    ext j
    fin_cases j <;>
      simp [ex422EigvecTrue, ex422MeanTrue, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hden] <;> nlinarith [sq_sqrt193]
  have hp0 : ex422EigvecTrue 0 + ex422EigvecTrue 2 =
      (25 + Real.sqrt 193) / (3 * (19 + Real.sqrt 193)) := by
    simp [ex422EigvecTrue]; field_simp [hden]; ring
  have hp1 : ex422EigvecTrue 1 + ex422EigvecTrue 3 =
      (32 + 2 * Real.sqrt 193) / (3 * (19 + Real.sqrt 193)) := by
    simp [ex422EigvecTrue]; field_simp [hden]; ring
  exact ⟨hpos, hsum, heig, hp0, hp1⟩

/-- Exact Perron root equality `ex422MeanTrue.perronRoot = (13 + √193)/12 = exR1Mean.perronRoot`.
-/
theorem ex422MeanTrue_perronRoot :
    ex422MeanTrue.perronRoot = (13 + Real.sqrt 193) / 12 ∧
      ex422MeanTrue.perronRoot = exR1Mean.perronRoot := by
  have hlo := sqrt193_bounds.1
  have hρ : ex422MeanTrue.perronRoot = (13 + Real.sqrt 193) / 12 :=
    perronRoot_eq_of_isPrimitive_vecMul ex422MeanTrue_isPrimitive (by linarith)
      ex422EigvecTrue_properties.1 ex422EigvecTrue_properties.2.2.1
  exact ⟨hρ, hρ.trans exR1Mean_perronRoot.1.symm⟩

/-- Collatz–Wielandt bracket `ex422MeanPrinted.perronRoot ∈ (2.2252, 2.2253)` and check of the
paper's 6-digit eigenvector approximation and `1`-block projected spread rates. -/
theorem ex422EigvecApproxPaper_properties :
    (∀ i, 0 < ex422EigvecApproxPaper i) ∧
      ∑ i, ex422EigvecApproxPaper i = 1 ∧
      2.2252 < ex422MeanPrinted.perronRoot ∧ ex422MeanPrinted.perronRoot < 2.2253 ∧
      (∀ j, |(ex422EigvecApproxPaper ᵥ* ex422MeanPrinted) j / ex422EigvecApproxPaper j -
          ex422MeanPrinted.perronRoot| < 2e-5) ∧
      (∑ i with ex422Code i = 0, ex422EigvecApproxPaper i = 0.416408) ∧
      (∑ i with ex422Code i = 1, ex422EigvecApproxPaper i = 0.583592) := by
  have hw_pos : ∀ i, 0 < ex422EigvecApproxPaper i := fun i ↦ by
    fin_cases i <;> norm_num [ex422EigvecApproxPaper]
  have hw_sum : ∑ i, ex422EigvecApproxPaper i = 1 := by
    norm_num [ex422EigvecApproxPaper, Fin.sum_univ_four]
  have htight : 2.225209 < ex422MeanPrinted.perronRoot ∧
      ex422MeanPrinted.perronRoot < 2.225223 := by
    refine perronRoot_between_of_isPrimitive ex422MeanPrinted_isPrimitive hw_pos ?_ ?_ <;>
      intro j <;> fin_cases j <;>
      norm_num [ex422EigvecApproxPaper, ex422MeanPrinted, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four]
  have hratio_lo : ∀ j, 2.225209 <
      (ex422EigvecApproxPaper ᵥ* ex422MeanPrinted) j / ex422EigvecApproxPaper j := fun j ↦ by
    fin_cases j <;> norm_num [ex422EigvecApproxPaper, ex422MeanPrinted, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four]
  have hratio_hi : ∀ j,
      (ex422EigvecApproxPaper ᵥ* ex422MeanPrinted) j / ex422EigvecApproxPaper j < 2.225223 :=
    fun j ↦ by
      fin_cases j <;> norm_num [ex422EigvecApproxPaper, ex422MeanPrinted, Matrix.vecMul,
        dotProduct, Fin.sum_univ_four]
  have hf0 : Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 0) = {0, 2} := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 4 ↦ ex422Code i = 1) = {1, 3} := by decide
  refine ⟨hw_pos, hw_sum, by linarith [htight.1], by linarith [htight.2], fun j ↦ ?_, ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith [htight.1, htight.2, hratio_lo j, hratio_hi j]
  · rw [hf0]; norm_num [ex422EigvecApproxPaper]
  · rw [hf1]; norm_num [ex422EigvecApproxPaper]

end Ex422

/-! ### 6. Random 12-type `2`-block model (§4.2.3) -/

section Ex423

private def ex423BaseWeight : Fin 2 → Fin 2 → ℝ
  | 0 => ![1 / 3, 2 / 3]
  | 1 => ![1 / 2, 1 / 2]

/-- Base two-type spread distribution `PMF`s for the `2`-block random model. -/
def ex423BaseProbs (i : Fin 2) : PMF (Fin 2) :=
  finPMF (ex423BaseWeight i)
    (fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [ex423BaseWeight])
    (by fin_cases i <;> norm_num [ex423BaseWeight, Fin.sum_univ_two])

/-- Base two-type offspring vectors for the `2`-block random model. -/
@[expose] def ex423BaseOffspring : Fin 2 → Fin 2 → (Fin 2 → ℕ)
  | 0 => ![![1, 1], ![0, 1]]
  | 1 => ![![1, 0], ![1, 1]]

/-- Base `2 × 2` offspring mean matrix `[[1/3, 1], [1, 1/2]]` for the `2`-block random model. -/
@[expose] def ex423BaseMean : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 3, 1], ![1, 1 / 2]]

private lemma sq_sqrt145 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)

private lemma sqrt145_bounds : 12.04159 < Real.sqrt 145 ∧ Real.sqrt 145 < 12.041595 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.04159)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.041595)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `ex423BaseMean` equals `offspringMeanMatrix ex423BaseProbs ex423BaseOffspring`. -/
theorem ex423BaseMean_eq_offspringMeanMatrix :
    offspringMeanMatrix ex423BaseProbs ex423BaseOffspring = ex423BaseMean := by
  ext i j
  simp only [offspringMeanMatrix_apply, ex423BaseProbs, finPMF_toReal]
  fin_cases i <;> fin_cases j <;>
    norm_num [ex423BaseWeight, ex423BaseOffspring, ex423BaseMean, Fin.sum_univ_two]

/-- `ex423BaseMean` is entrywise strictly positive, hence primitive. -/
theorem ex423BaseMean_isPrimitive : ex423BaseMean.IsPrimitive := by
  have hpos : ∀ i j, 0 < ex423BaseMean i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [ex423BaseMean]
  exact ⟨fun i j ↦ (hpos i j).le, 1, by norm_num, fun i j ↦ by simpa using hpos i j⟩

/-- Exact Perron root `(5 + √145) / 12` of the base `2 × 2` mean matrix `ex423BaseMean`. -/
theorem ex423BaseMean_perronRoot : ex423BaseMean.perronRoot = (5 + Real.sqrt 145) / 12 := by
  have hlo := sqrt145_bounds.1
  let v : Fin 2 → ℝ := ![1, (1 + Real.sqrt 145) / 12]
  have hv : ∀ i, 0 < v i := fun i ↦ by
    fin_cases i <;> dsimp [v]
    · norm_num
    · linarith
  have heig : v ᵥ* ex423BaseMean = ((5 + Real.sqrt 145) / 12) • v := by
    ext j
    fin_cases j <;>
      simp [v, ex423BaseMean, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_sqrt145]
  exact perronRoot_eq_of_isPrimitive_vecMul ex423BaseMean_isPrimitive (by linarith) hv heig

private def ex423AtomWeight : Fin 4 → Fin 4 → ℝ
  | 0 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3]
  | 1 => ![1 / 2, 1 / 2, 0, 0]
  | 2 => ![1 / 3, 2 / 3, 0, 0]
  | 3 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3]

private def ex423Dirac0 : Fin 4 → ℝ := ![1, 0, 0, 0]

private def ex423AtomType : Fin 4 → Fin 4 → Fin 12
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 4 | 1, _ => 5
  | 2, 0 => 6 | 2, _ => 7
  | 3, 0 => 8 | 3, 1 => 9 | 3, 2 => 10 | 3, 3 => 11

private def ex423Unit (t : Fin 12) : Fin 12 → ℕ := Pi.single t 1

private def ex423LeftGroup : Fin 12 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3
  | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0 | 10 => 1 | 11 => 1

private def ex423RightGroup : Fin 12 → Option (Fin 4)
  | 0 => some 2 | 1 => some 3 | 2 => some 2 | 3 => some 3
  | 8 => some 2 | 9 => some 3 | 10 => some 2 | 11 => some 3
  | _ => none

private def ex423RightWeight (i : Fin 12) : Fin 4 → ℝ :=
  match ex423RightGroup i with
  | some g => ex423AtomWeight g
  | none => ex423Dirac0

private def ex423PairWeight (i : Fin 12) (k : Fin 4 × Fin 4) : ℝ :=
  ex423AtomWeight (ex423LeftGroup i) k.1 * ex423RightWeight i k.2

private lemma ex423AtomWeight_nonneg (g a : Fin 4) : 0 ≤ ex423AtomWeight g a := by
  fin_cases g <;> fin_cases a <;> norm_num [ex423AtomWeight]

private lemma ex423AtomWeight_sum (g : Fin 4) : ∑ a : Fin 4, ex423AtomWeight g a = 1 := by
  fin_cases g <;> norm_num [ex423AtomWeight, Fin.sum_univ_four]

private lemma ex423RightWeight_nonneg (i : Fin 12) (b : Fin 4) : 0 ≤ ex423RightWeight i b := by
  fin_cases i <;>
    simp only [ex423RightWeight, ex423RightGroup] <;>
    first | exact ex423AtomWeight_nonneg _ b | (fin_cases b <;> norm_num [ex423Dirac0])

private lemma ex423RightWeight_sum (i : Fin 12) : ∑ b : Fin 4, ex423RightWeight i b = 1 := by
  fin_cases i <;>
    simp only [ex423RightWeight, ex423RightGroup] <;>
    first | exact ex423AtomWeight_sum _ | norm_num [ex423Dirac0, Fin.sum_univ_four]

private lemma ex423PairWeight_nonneg (i : Fin 12) (k : Fin 4 × Fin 4) :
    0 ≤ ex423PairWeight i k :=
  mul_nonneg (ex423AtomWeight_nonneg _ k.1) (ex423RightWeight_nonneg i k.2)

private lemma ex423PairWeight_sum (i : Fin 12) : ∑ k : Fin 4 × Fin 4, ex423PairWeight i k = 1 := by
  simp only [ex423PairWeight, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [ex423AtomWeight_sum, ex423RightWeight_sum, mul_one]

/-- Induced `12`-type transition `PMF`s `{p^(b₁), ..., p^(b₁₂)}` on `Fin 4 × Fin 4`. -/
def ex423Probs (i : Fin 12) : PMF (Fin 4 × Fin 4) :=
  finPMF (ex423PairWeight i) (ex423PairWeight_nonneg i) (ex423PairWeight_sum i)

private lemma ex423Probs_toReal (i : Fin 12) (k : Fin 4 × Fin 4) :
    (ex423Probs i k).toReal = ex423PairWeight i k :=
  finPMF_toReal _ (ex423PairWeight_nonneg i) (ex423PairWeight_sum i) k

/-- Induced `12`-type offspring count vectors on `Fin 4 × Fin 4` for the `2`-block model. -/
def ex423Offspring (i : Fin 12) (k : Fin 4 × Fin 4) : Fin 12 → ℕ :=
  match ex423RightGroup i with
  | some g => ex423Unit (ex423AtomType (ex423LeftGroup i) k.1) +
      ex423Unit (ex423AtomType g k.2)
  | none => ex423Unit (ex423AtomType (ex423LeftGroup i) k.1)

private def ex423AtomRow : Fin 4 → Fin 12 → ℝ
  | 0 => ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 0, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3]

/-- Exact `12 × 12` offspring mean matrix `M^[3]` for the `2`-block random model. -/
@[expose] def ex423Mean : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of
    ![![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
      ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
      ![0, 0, 0, 0, 1 / 2, 1 / 2, 1 / 3, 2 / 3, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
      ![0, 0, 0, 0, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
      ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0],
      ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
      ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
      ![0, 0, 0, 0, 1 / 2, 1 / 2, 1 / 3, 2 / 3, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3]]

theorem ex423Mean_def : ex423Mean =
    Matrix.of
      ![![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
        ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
        ![0, 0, 0, 0, 1 / 2, 1 / 2, 1 / 3, 2 / 3, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
        ![0, 0, 0, 0, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
        ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0],
        ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 1 / 3, 2 / 3, 0, 0, 0, 0],
        ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0, 0, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3],
        ![0, 0, 0, 0, 1 / 2, 1 / 2, 1 / 3, 2 / 3, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1 / 2, 1 / 2, 0, 0, 1 / 6, 1 / 6, 1 / 3, 1 / 3]] := rfl

/-- Associated `0`-block code `Φ^[2] : B^[2] → {a, b, c, d}` for the `12`-type model. -/
@[expose] def ex423Code : Fin 12 → Fin 4 := ![0, 0, 1, 1, 2, 3, 3, 2, 0, 0, 1, 1]

/-- Exact normalized positive left Perron eigenvector of `ex423Mean` in `ℚ(√145)`. -/
@[expose] def ex423Eigvec : Fin 12 → ℝ :=
  let a₀ : ℝ := (13 - Real.sqrt 145) / 6
  let a₂ : ℝ := (Real.sqrt 145 - 11) / 4
  ![a₀ / 6, a₀ / 6, a₀ / 3, a₀ / 3, a₀, a₀, a₂ / 3, 2 * a₂ / 3,
    a₂ / 6, a₂ / 6, a₂ / 3, a₂ / 3]

/-- Paper's 6-digit approximation to `ex423Eigvec` in the `12`-type `2`-block model. -/
@[expose] def ex423EigvecApproxPaper : Fin 12 → ℝ :=
  ![0.02662, 0.02662, 0.05324, 0.05324, 0.159734, 0.159734,
    0.086799, 0.173599, 0.043399, 0.043399, 0.086799, 0.086799]

private lemma ex423Atom_mean_eq (g : Fin 4) (j : Fin 12) :
    ∑ a : Fin 4, ex423AtomWeight g a * (ex423Unit (ex423AtomType g a) j : ℝ) =
      ex423AtomRow g j := by
  simp only [Fin.sum_univ_four, ex423Unit, Pi.single_apply]
  fin_cases g <;> fin_cases j <;>
    norm_num [ex423AtomWeight, ex423AtomType, ex423AtomRow]

private lemma ex423Mean_eq_atomSum (i j : Fin 12) :
    ex423Mean i j = match ex423RightGroup i with
      | some g => ex423AtomRow (ex423LeftGroup i) j + ex423AtomRow g j
      | none => ex423AtomRow (ex423LeftGroup i) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [ex423Mean, ex423LeftGroup, ex423RightGroup, ex423AtomRow]

/-- `ex423Mean` equals `offspringMeanMatrix ex423Probs ex423Offspring`. -/
theorem ex423Mean_eq_offspringMeanMatrix :
    offspringMeanMatrix ex423Probs ex423Offspring = ex423Mean := by
  ext i j
  rw [ex423Mean_eq_atomSum]
  simp only [offspringMeanMatrix_apply, ex423Probs_toReal, ex423PairWeight, Fintype.sum_prod_type]
  cases hr : ex423RightGroup i with
  | none =>
    simp only [ex423Offspring, hr]
    have hs : ∀ a : Fin 4, ∑ b : Fin 4,
        ex423AtomWeight (ex423LeftGroup i) a * ex423RightWeight i b *
          (ex423Unit (ex423AtomType (ex423LeftGroup i) a) j : ℝ) =
        (ex423AtomWeight (ex423LeftGroup i) a *
          (ex423Unit (ex423AtomType (ex423LeftGroup i) a) j : ℝ)) *
          ∑ b : Fin 4, ex423RightWeight i b := fun a ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hs, ex423RightWeight_sum, mul_one, ex423Atom_mean_eq]
  | some g =>
    simp only [ex423Offspring, hr, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    have hw : ex423RightWeight i = ex423AtomWeight g := by simp [ex423RightWeight, hr]
    rw [hw]
    have hL : ∑ a : Fin 4, ∑ b : Fin 4,
        ex423AtomWeight (ex423LeftGroup i) a * ex423AtomWeight g b *
          (ex423Unit (ex423AtomType (ex423LeftGroup i) a) j : ℝ) =
        ex423AtomRow (ex423LeftGroup i) j := by
      have hs : ∀ a : Fin 4, ∑ b : Fin 4,
          ex423AtomWeight (ex423LeftGroup i) a * ex423AtomWeight g b *
            (ex423Unit (ex423AtomType (ex423LeftGroup i) a) j : ℝ) =
          (ex423AtomWeight (ex423LeftGroup i) a *
            (ex423Unit (ex423AtomType (ex423LeftGroup i) a) j : ℝ)) *
            ∑ b : Fin 4, ex423AtomWeight g b := fun a ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hs, ex423AtomWeight_sum, mul_one, ex423Atom_mean_eq]
    have hR : ∑ a : Fin 4, ∑ b : Fin 4,
        ex423AtomWeight (ex423LeftGroup i) a * ex423AtomWeight g b *
          (ex423Unit (ex423AtomType g b) j : ℝ) =
        ex423AtomRow g j := by
      rw [Finset.sum_comm]
      have hs : ∀ b : Fin 4, ∑ a : Fin 4,
          ex423AtomWeight (ex423LeftGroup i) a * ex423AtomWeight g b *
            (ex423Unit (ex423AtomType g b) j : ℝ) =
          (ex423AtomWeight g b *
            (ex423Unit (ex423AtomType g b) j : ℝ)) *
            ∑ a : Fin 4, ex423AtomWeight (ex423LeftGroup i) a := fun b ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      simp_rw [hs, ex423AtomWeight_sum, mul_one, ex423Atom_mean_eq]
    rw [hL, hR]

/-- Representative transition probability spot-checks for the `12`-type `2`-block model. -/
theorem ex423Probs_spot_checks :
    (ex423Probs 0 (0, 0)).toReal = 1 / 18 ∧
      ex423Offspring 0 (0, 0) = ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ∧
      (ex423Probs 1 (0, 0)).toReal = 1 / 36 ∧
      (ex423Probs 1 (3, 3)).toReal = 1 / 9 ∧
      (ex423Probs 4 (1, 0)).toReal = 2 / 3 ∧
      (ex423Probs 7 (1, 0)).toReal = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ex423Probs_toReal, ex423PairWeight, ex423LeftGroup, ex423RightWeight,
      ex423RightGroup, ex423AtomWeight]; norm_num
  · ext j; fin_cases j <;> simp [ex423Offspring, ex423RightGroup, ex423LeftGroup,
      ex423Unit, ex423AtomType]
  · simp [ex423Probs_toReal, ex423PairWeight, ex423LeftGroup, ex423RightWeight,
      ex423RightGroup, ex423AtomWeight]; norm_num
  · simp [ex423Probs_toReal, ex423PairWeight, ex423LeftGroup, ex423RightWeight,
      ex423RightGroup, ex423AtomWeight]; norm_num
  · simp [ex423Probs_toReal, ex423PairWeight, ex423LeftGroup, ex423RightWeight,
      ex423RightGroup, ex423AtomWeight, ex423Dirac0]
  · simp [ex423Probs_toReal, ex423PairWeight, ex423LeftGroup, ex423RightWeight,
      ex423RightGroup, ex423AtomWeight, ex423Dirac0]

private lemma ex423Mean_nonneg (i j : Fin 12) : 0 ≤ ex423Mean i j := by
  fin_cases i <;> fin_cases j <;> norm_num [ex423Mean]

private def ex423WitnessA : Fin 12 → Fin 12
  | 0 => 0 | 1 => 0 | 6 => 0 | 8 => 0 | 9 => 0
  | 2 => 6 | 4 => 6 | 10 => 6
  | 3 => 8 | 5 => 8 | 11 => 8
  | 7 => 5

private def ex423WitnessB : Fin 12 → Fin 12
  | 4 => 2 | 5 => 2
  | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1
  | _ => 0

/-- Every entry of `ex423Mean ^ 3` is strictly positive. -/
theorem ex423Mean_pow_three_pos (i j : Fin 12) : 0 < (ex423Mean ^ 3) i j := by
  have hsq_nn : ∀ a b, 0 ≤ (ex423Mean * ex423Mean) a b := fun a b ↦ by
    simpa [pow_two] using Matrix.pow_apply_nonneg ex423Mean_nonneg 2 a b
  rw [show ex423Mean ^ 3 = ex423Mean * (ex423Mean * ex423Mean) by rw [pow_succ', pow_two]]
  rcases eq_or_ne i 7 with rfl | hi7
  · let b7 : Fin 12 := ⟨8 + (ex423WitnessB j).val, by
      fin_cases j <;> simp [ex423WitnessB]⟩
    have h1 : 0 < ex423Mean 7 5 := by norm_num [ex423Mean]
    have h2 : 0 < ex423Mean 5 b7 := by fin_cases j <;> norm_num [b7, ex423WitnessB, ex423Mean]
    have h3 : 0 < ex423Mean b7 j := by fin_cases j <;> norm_num [b7, ex423WitnessB, ex423Mean]
    exact pos_mul_of_witness ex423Mean_nonneg hsq_nn h1
      (pos_mul_of_witness ex423Mean_nonneg ex423Mean_nonneg h2 h3)
  · have h1 : 0 < ex423Mean i (ex423WitnessA i) := by
      fin_cases i <;> first | contradiction | norm_num [ex423WitnessA, ex423Mean]
    have h2 : 0 < ex423Mean (ex423WitnessA i) (ex423WitnessB j) := by
      fin_cases i <;> first
        | contradiction
        | (fin_cases j <;> norm_num [ex423WitnessA, ex423WitnessB, ex423Mean])
    have h3 : 0 < ex423Mean (ex423WitnessB j) j := by
      fin_cases j <;> norm_num [ex423WitnessB, ex423Mean]
    exact pos_mul_of_witness ex423Mean_nonneg hsq_nn h1
      (pos_mul_of_witness ex423Mean_nonneg ex423Mean_nonneg h2 h3)

/-- `ex423Mean` is primitive (`ex423Mean ^ 3 > 0`). -/
theorem ex423Mean_isPrimitive : ex423Mean.IsPrimitive :=
  ⟨ex423Mean_nonneg, 3, by norm_num, ex423Mean_pow_three_pos⟩

private lemma ex423_vecMul_atom_eq (v : Fin 12 → ℝ) (j : Fin 12) :
    (v ᵥ* ex423Mean) j =
      (v 0 + v 1 + v 6 + v 8 + v 9) * ex423AtomRow 0 j +
        (v 2 + v 3 + v 7 + v 10 + v 11) * ex423AtomRow 1 j +
        (v 0 + v 2 + v 4 + v 8 + v 10) * ex423AtomRow 2 j +
        (v 1 + v 3 + v 5 + v 9 + v 11) * ex423AtomRow 3 j := by
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, ex423Mean, ex423AtomRow] <;> ring

/-- `ex423Eigvec` is positive, sums to `1`, and is a left eigenvector for `(5 + √145) / 12`. -/
theorem ex423Eigvec_properties :
    (∀ i, 0 < ex423Eigvec i) ∧ ∑ i, ex423Eigvec i = 1 ∧
      ex423Eigvec ᵥ* ex423Mean = ((5 + Real.sqrt 145) / 12) • ex423Eigvec := by
  have hlo := sqrt145_bounds.1
  have hhi := sqrt145_bounds.2
  have hpos : ∀ i, 0 < ex423Eigvec i := fun i ↦ by
    fin_cases i <;> dsimp [ex423Eigvec] <;> linarith
  have hsum : ∑ i, ex423Eigvec i = 1 := by
    simp [ex423Eigvec, Fin.sum_univ_succ]; ring
  have heig : ex423Eigvec ᵥ* ex423Mean = ((5 + Real.sqrt 145) / 12) • ex423Eigvec := by
    ext j
    rw [ex423_vecMul_atom_eq]
    have hc0 : ex423Eigvec 0 + ex423Eigvec 1 + ex423Eigvec 6 + ex423Eigvec 8 + ex423Eigvec 9 =
        ((5 + Real.sqrt 145) / 12) * ((13 - Real.sqrt 145) / 6) := by
      simp [ex423Eigvec]; nlinarith [sq_sqrt145]
    have hc1 : ex423Eigvec 2 + ex423Eigvec 3 + ex423Eigvec 7 + ex423Eigvec 10 + ex423Eigvec 11 =
        ((5 + Real.sqrt 145) / 12) * (2 * ((13 - Real.sqrt 145) / 6)) := by
      simp [ex423Eigvec]; nlinarith [sq_sqrt145]
    have hc2 : ex423Eigvec 0 + ex423Eigvec 2 + ex423Eigvec 4 + ex423Eigvec 8 + ex423Eigvec 10 =
        ((5 + Real.sqrt 145) / 12) * ((Real.sqrt 145 - 11) / 4) := by
      simp [ex423Eigvec]; nlinarith [sq_sqrt145]
    have hc3 : ex423Eigvec 1 + ex423Eigvec 3 + ex423Eigvec 5 + ex423Eigvec 9 + ex423Eigvec 11 =
        ((5 + Real.sqrt 145) / 12) * ((Real.sqrt 145 - 11) / 4) := by
      simp [ex423Eigvec]; nlinarith [sq_sqrt145]
    rw [hc0, hc1, hc2, hc3]
    fin_cases j <;> simp [ex423AtomRow, ex423Eigvec] <;> ring
  exact ⟨hpos, hsum, heig⟩

/-- Exact Perron root `(5 + √145) / 12` of `ex423Mean` and numerical match with `1.4201325`. -/
theorem ex423Mean_perronRoot :
    ex423Mean.perronRoot = (5 + Real.sqrt 145) / 12 ∧
      ex423Mean.perronRoot = ex423BaseMean.perronRoot ∧
      1.420132 < ex423Mean.perronRoot ∧ ex423Mean.perronRoot < 1.420133 ∧
      |ex423Mean.perronRoot - 1.4201325| < 1e-6 := by
  have hlo := sqrt145_bounds.1
  have hhi := sqrt145_bounds.2
  have hρ : ex423Mean.perronRoot = (5 + Real.sqrt 145) / 12 :=
    perronRoot_eq_of_isPrimitive_vecMul ex423Mean_isPrimitive (by linarith)
      ex423Eigvec_properties.1 ex423Eigvec_properties.2.2
  refine ⟨hρ, hρ.trans ex423BaseMean_perronRoot.symm, ?_, ?_, ?_⟩
  · rw [hρ]; linarith
  · rw [hρ]; linarith
  · rw [hρ, abs_sub_lt_iff]; constructor <;> linarith

/-- Componentwise proximity `|ex423Eigvec i - ex423EigvecApproxPaper i| < 5e-6`. -/
theorem ex423Eigvec_approx_bounds (i : Fin 12) :
    |ex423Eigvec i - ex423EigvecApproxPaper i| < 5e-6 := by
  have hlo := sqrt145_bounds.1
  have hhi := sqrt145_bounds.2
  fin_cases i <;> simp [ex423Eigvec, ex423EigvecApproxPaper, abs_sub_lt_iff] <;>
    constructor <;> linarith

/-- Exact `2`-block projected spread rates for `{a, b, c, d}` (in particular `1/3` for `c`). -/
theorem ex423_projected_rates :
    (∑ i with ex423Code i = 0, ex423Eigvec i = (Real.sqrt 145 - 7) / 36) ∧
      (∑ i with ex423Code i = 1, ex423Eigvec i = (Real.sqrt 145 - 7) / 18) ∧
      (∑ i with ex423Code i = 2, ex423Eigvec i = 1 / 3) ∧
      (∑ i with ex423Code i = 3, ex423Eigvec i = (15 - Real.sqrt 145) / 12) := by
  have h0 : Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = 0) = {0, 1, 8, 9} := by decide
  have h1 : Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = 1) = {2, 3, 10, 11} := by decide
  have h2 : Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = 2) = {4, 7} := by decide
  have h3 : Finset.univ.filter (fun i : Fin 12 ↦ ex423Code i = 3) = {5, 6} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num [ex423Eigvec]; ring
  · rw [h1]; norm_num [ex423Eigvec]; ring
  · rw [h2]; norm_num [ex423Eigvec]; ring
  · rw [h3]; norm_num [ex423Eigvec]; ring

end Ex423

end Papers.arxiv_2501_01091
