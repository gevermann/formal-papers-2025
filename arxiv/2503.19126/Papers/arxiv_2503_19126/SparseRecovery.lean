module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.CompoundMatrix
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2503_19126.SparseDuality

import Mathlib.Data.Finset.Sort
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basis Pursuit Failure Conditions, Column Pruning, and Sparse Uniqueness (arXiv:2503.19126)

Formalization of the general Basis Pursuit `(BP)` failure criterion, the column-pruning consequence
for `(BP)`, $\ell_0$-uniqueness under $m$-column linear independence and under strict $m$-sign
consistency ($\mathrm{SSC}_m$), and the `3 × 4` Vandermonde controllability example (both the
displayed matrix disproof and the repaired `diag(0.17, 0.21, 0.4)` witness) from Marmary and
Grussler (arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.pinvColL1Vec`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_castLE_eq_one`,
  `Papers.arxiv_2503_19126.le_of_pinvColL1Vec_lt_one`,
  `Papers.arxiv_2503_19126.eq_leadingCols_mul_pinv_mul_of_rank_eq`,
  `Papers.arxiv_2503_19126.not_isBPMinimizer_of_pinv_col_l1_lt_one`,
  `Papers.arxiv_2503_19126.not_isBPMinimizer_of_isL0Minimizer_of_rank_eq`: general `(BP)` failure
  condition and pseudoinverse column `ℓ_1` profile `p`.
- `Papers.arxiv_2503_19126.eq_zero_of_isL0Minimizer_of_isBPMinimizer_of_pinvColL1Vec_lt_one`,
  `Papers.arxiv_2503_19126.isBPMinimizer_iff_pruned_of_pinvColL1Vec_lt_one`: vanishing and
  column-pruning equivalence for columns with `p_i < 1`.
- `Papers.arxiv_2503_19126.eq_of_mulVec_eq_of_vecL0Count_le_half`,
  `Papers.arxiv_2503_19126.unique_isL0Minimizer_of_vecL0Count_le_half`,
  `Papers.arxiv_2503_19126.isL0Minimizer_of_isBPMinimizer_of_vecL0Count_le_half`,
  `Papers.arxiv_2503_19126.linearIndependent_cols_of_rectCompoundMatrix_ne_zero`,
  `Papers.arxiv_2503_19126.linearIndependent_cols_of_isStrictlySignConsistent`,
  `unique_isL0Minimizer_of_isStrictlySignConsistent_of_vecL0Count_le_half`:
  $\ell_0$ uniqueness for `vecL0Count uStar ≤ m / 2` and verification via `SSC_m`.
- `Papers.arxiv_2503_19126.exampleSimpleMatrix`,
  `Papers.arxiv_2503_19126.exampleSimpleMatrix_inv_mulVec_col_three`,
  `Papers.arxiv_2503_19126.exampleSimpleMatrix_not_col_l1_lt_one`,
  `Papers.arxiv_2503_19126.exampleSimpleMatrix_counterexample_isBPMinimizer`: disproof of the
  displayed `diag(0.17, 0.23, 0.4)` calculation in `sec_main.tex:23–33`.
- `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_inv_mulVec_col_three`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_pinv_col_l1_lt_one`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_not_isBPMinimizer`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_unique_l0_not_bp`: repaired
  `diag(0.17, 0.21, 0.4)` joint uniqueness and `(BP)`-failure witness.

## Source correspondence

- `\label{thm:l1_necessary}`, `\label{eq:p_unimod}` (`sec_main.tex:8–21, 51–55`):
  `pinvColL1Vec`, `pinvColL1Vec_castLE_eq_one`, `le_of_pinvColL1Vec_lt_one`,
  `eq_leadingCols_mul_pinv_mul_of_rank_eq`, `not_isBPMinimizer_of_pinv_col_l1_lt_one`,
  `not_isBPMinimizer_of_isL0Minimizer_of_rank_eq`.
- `sec_main.tex:35–37` (Remark 1, column pruning for `p_{i^*} < 1`):
  `eq_zero_of_isL0Minimizer_of_isBPMinimizer_of_pinvColL1Vec_lt_one`,
  `isBPMinimizer_iff_pruned_of_pinvColL1Vec_lt_one`.
- `\label[proposition]{thm:uniquness}` (`sec_main.tex:39–46`):
  `eq_of_mulVec_eq_of_vecL0Count_le_half`, `unique_isL0Minimizer_of_vecL0Count_le_half`,
  `isL0Minimizer_of_isBPMinimizer_of_vecL0Count_le_half`.
- `sec_main.tex:48–50` (Remark 2, `SSC_m` verification of $m$-column linear independence):
  `linearIndependent_cols_of_rectCompoundMatrix_ne_zero`,
  `linearIndependent_cols_of_isStrictlySignConsistent`,
  `unique_isL0Minimizer_of_isStrictlySignConsistent_of_vecL0Count_le_half`.
- `\label[example]{ex:simple}` (`sec_main.tex:23–33`): `exampleSimpleMatrix*` and
  `exampleSimpleRepairedMatrix*`.

## Formalization Notes

- `sec_main.tex:23–33` (`\label[example]{ex:simple}`): for the
  displayed matrix `A = diag(0.17, 0.23, 0.4)`, one has
  `V_{(:,1:3)}^{-1} V_{(:,4)} = [391/25000, -1991/10000, 4/5]` with `ℓ_1` norm
  `50737/50000 = 1.01474 > 1` rather than `[0.0143, -0.1877, 0.78]` (`< 1`), and
  `u^* = [0, 0, 0, 1]` solves both `(\ell_0)` and `(BP)`
  (`exampleSimpleMatrix_not_col_l1_lt_one`, `exampleSimpleMatrix_counterexample_isBPMinimizer`).
  Replacing `0.23` by `0.21` yields `V_{(:,1:3)}^{-1} V_{(:,4)} = [357/25000, -1877/10000, 39/50]`
  (`[0.01428, -0.1877, 0.78]`) with `ℓ_1` norm `49099/50000 = 0.98198 < 1`, recovering the stated
  numerical vector up to rounding and the `(BP)` failure conclusion
  (`exampleSimpleRepairedMatrix_unique_l0_not_bp`).
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: General Basis Pursuit Failure Condition and Column Pruning -/

section FailureCondition

/-- Vector `p` of `ℓ_1` norms of `V_{(:,(1:r))}^\dagger V_{(:,i)}` (`i ∈ Fin n`). -/
noncomputable def pinvColL1Vec {m n r : ℕ} (hr : r ≤ n) (V : Matrix (Fin m) (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i ↦ vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a i))

/-- Definitional unfolding of `pinvColL1Vec`. -/
theorem pinvColL1Vec_def {m n r : ℕ} (hr : r ≤ n) (V : Matrix (Fin m) (Fin n) ℝ) :
    pinvColL1Vec hr V =
      fun i ↦ vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a i)) := by rfl

/-- Pointwise evaluation of `pinvColL1Vec`. -/
@[simp, grind =] theorem pinvColL1Vec_apply {m n r : ℕ} (hr : r ≤ n)
    (V : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    pinvColL1Vec hr V i =
      vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a i)) := by rfl

/-- When the first `r` columns of `V` have full column rank `r`, the first `r` entries of
`pinvColL1Vec` all equal `1`. -/
theorem pinvColL1Vec_castLE_eq_one {m n r : ℕ} (hr : r ≤ n) {V : Matrix (Fin m) (Fin n) ℝ}
    (hrk : (V.submatrix id (Fin.castLE hr)).rank = r) (j : Fin r) :
    pinvColL1Vec hr V (Fin.castLE hr j) = 1 := by
  classical
  let Vr := V.submatrix id (Fin.castLE hr)
  have hinj : Function.Injective Vr.mulVec :=
    (Vr.rank_eq_card_iff_mulVec_injective).mp (by simpa using hrk)
  have hcol : (fun a ↦ V a (Fin.castLE hr j)) = Vr *ᵥ Pi.single j (1 : ℝ) := by
    ext a
    rw [mulVec_single_one]
    rfl
  have hpinv : Vr.pinv *ᵥ (Vr *ᵥ Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    apply hinj
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self]
  rw [pinvColL1Vec_apply, hcol, hpinv, vecL1Norm_def]
  have hterm : ∀ k : Fin r, |(Pi.single j (1 : ℝ) : Fin r → ℝ) k| = if k = j then 1 else 0 :=
    fun k ↦ by by_cases hk : k = j <;> simp [hk]
  simp [hterm]

/-- If the first `r` columns of `V` have rank `r` and `pinvColL1Vec hr V iStar < 1`, then
necessarily `r ≤ iStar.1`. -/
theorem le_of_pinvColL1Vec_lt_one {m n r : ℕ} (hr : r ≤ n) {V : Matrix (Fin m) (Fin n) ℝ}
    (hrk : (V.submatrix id (Fin.castLE hr)).rank = r) {iStar : Fin n}
    (hi : pinvColL1Vec hr V iStar < 1) : r ≤ iStar.1 := by
  by_contra hlt
  push Not at hlt
  have heq : iStar = Fin.castLE hr ⟨iStar.1, hlt⟩ := Fin.ext rfl
  rw [heq, pinvColL1Vec_castLE_eq_one hr hrk] at hi
  exact (lt_irrefl (1 : ℝ)) hi

/-- If the leading `r` columns of `V` have rank `r` and `V.rank = r`, then every column of `V` lies
in the range of the leading `r` columns, so `V = V_r * V_r.pinv * V`. -/
theorem eq_leadingCols_mul_pinv_mul_of_rank_eq {m n r : ℕ} (hr : r ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hrk_lead : (V.submatrix id (Fin.castLE hr)).rank = r)
    (hrk_V : V.rank = r) :
    V = (V.submatrix id (Fin.castLE hr)) * (V.submatrix id (Fin.castLE hr)).pinv * V := by
  classical
  let Vr := V.submatrix id (Fin.castLE hr)
  have hrange_le : LinearMap.range Vr.mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro y ⟨z, rfl⟩
    refine ⟨fun i ↦ if hi : i.1 < r then z ⟨i.1, hi⟩ else 0, ?_⟩
    ext a
    simp only [mulVecLin_apply, mulVec, dotProduct, Vr, submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))
      (fun j _ hj ↦ by
        have hnot : ¬ j.1 < r := fun hlt ↦ hj (Finset.mem_image.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]),
      Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective hr hxy)]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  have hfin : Module.finrank ℝ (LinearMap.range Vr.mulVecLin) =
      Module.finrank ℝ (LinearMap.range V.mulVecLin) := by
    change Vr.rank = V.rank
    rw [hrk_lead, hrk_V]
  have hrange_eq := Submodule.eq_of_le_of_finrank_eq hrange_le hfin
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  have hx : V.mulVecLin x ∈ LinearMap.range Vr.mulVecLin := by
    rw [hrange_eq]
    exact LinearMap.mem_range_self _ x
  obtain ⟨z, hz⟩ := hx
  have hz' : V *ᵥ x = Vr *ᵥ z := hz.symm
  change V *ᵥ x = (Vr * Vr.pinv * V) *ᵥ x
  rw [← mulVec_mulVec, hz', mulVec_mulVec, Matrix.mul_pinv_mul_self]

private lemma dotProduct_mulVec_transpose {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (β : Fin m → ℝ) :
    (V *ᵥ u) ⬝ᵥ β = u ⬝ᵥ (Vᵀ *ᵥ β) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma eq_sign_of_vecLInfNorm_le_one_of_dotProduct_eq_vecL1Norm {n : ℕ}
    {u z : Fin n → ℝ} (hz : vecLInfNorm z ≤ 1) (hdot : u ⬝ᵥ z = vecL1Norm u)
    {i : Fin n} (hi : u i ≠ 0) : z i = Real.sign (u i) := by
  have hle : ∀ j : Fin n, u j * z j ≤ |u j| := fun j ↦
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_apply_le_vecLInfNorm z j |>.trans hz)
  have hsum : ∑ j : Fin n, (|u j| - u j * z j) = 0 := by
    rw [Finset.sum_sub_distrib, ← vecL1Norm_def]
    exact sub_eq_zero.mpr hdot.symm
  have hterm : |u i| - u i * z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp hsum i
      (Finset.mem_univ i)
  have hui_eq : u i * z i = |u i| := (sub_eq_zero.mp hterm).symm
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [Real.sign_of_neg hlt]
    rw [abs_of_neg hlt] at hui_eq
    nlinarith
  · rw [Real.sign_of_pos hgt]
    rw [abs_of_pos hgt] at hui_eq
    nlinarith

/-- **General Basis Pursuit failure criterion.**
If `V = V_r * V_r.pinv * V`, `V *ᵥ uStar = y`, and some nonzero coordinate `uStar iStar ≠ 0`
satisfies `‖V_r.pinv *ᵥ V_{(:,iStar)}‖₁ < 1`, then `uStar` cannot be a `(BP)` minimizer. -/
theorem not_isBPMinimizer_of_pinv_col_l1_lt_one {m n r : ℕ} (hr : r ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {uStar : Fin n → ℝ}
    (hfeas : V *ᵥ uStar = y)
    (hproj : V = (V.submatrix id (Fin.castLE hr)) * (V.submatrix id (Fin.castLE hr)).pinv * V)
    {iStar : Fin n} (hu : uStar iStar ≠ 0)
    (hcol : vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a iStar)) < 1) :
    ¬ IsBPMinimizer V y uStar := by
  intro hBP
  obtain ⟨βStar, hβ_inf, -, hβ_dot⟩ :=
    exists_dual_aligned_of_l1_min hfeas ((isBPMinimizer_iff V y uStar).mp hBP).2
  have hsign : (Vᵀ *ᵥ βStar) iStar = Real.sign (uStar iStar) :=
    eq_sign_of_vecLInfNorm_le_one_of_dotProduct_eq_vecL1Norm hβ_inf hβ_dot hu
  have habs_one : |(Vᵀ *ᵥ βStar) iStar| = 1 := by
    rw [hsign]
    rcases Real.sign_apply_eq_of_ne_zero (uStar iStar) hu with hs | hs <;> simp [hs]
  let Vr := V.submatrix id (Fin.castLE hr)
  let w : Fin r → ℝ := Vr.pinv *ᵥ (fun a ↦ V a iStar)
  have hcol_eq : (fun a ↦ V a iStar) = Vr *ᵥ w := by
    have h1 : (fun a ↦ V a iStar) = V *ᵥ Pi.single iStar (1 : ℝ) := by
      ext a
      rw [mulVec_single_one]
      rfl
    have h2 : Vr *ᵥ w = (Vr * Vr.pinv * V) *ᵥ Pi.single iStar (1 : ℝ) := by
      simp only [w, Matrix.mul_assoc, ← mulVec_mulVec, ← h1]
    rw [h1]
    conv_lhs => rw [hproj]
    exact h2.symm
  have hdot_col : (Vᵀ *ᵥ βStar) iStar = ∑ j : Fin r, (Vᵀ *ᵥ βStar) (Fin.castLE hr j) * w j := by
    have h1 : (Vᵀ *ᵥ βStar) iStar = (fun a ↦ V a iStar) ⬝ᵥ βStar := by
      simp [mulVec, dotProduct]
    rw [h1, hcol_eq, dotProduct_mulVec_transpose]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Vrᵀ *ᵥ βStar) j = (Vᵀ *ᵥ βStar) (Fin.castLE hr j) := by
      simp [Vr, mulVec, dotProduct]
    rw [mul_comm, hj]
  have hle_one : |(Vᵀ *ᵥ βStar) iStar| ≤ vecL1Norm w := by
    rw [hdot_col, vecL1Norm_def]
    calc |∑ j : Fin r, (Vᵀ *ᵥ βStar) (Fin.castLE hr j) * w j|
        ≤ ∑ j : Fin r, |(Vᵀ *ᵥ βStar) (Fin.castLE hr j) * w j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r, |(Vᵀ *ᵥ βStar) (Fin.castLE hr j)| * |w j| :=
            Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin r, 1 * |w j| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ((abs_apply_le_vecLInfNorm _ _).trans hβ_inf) (abs_nonneg _)
      _ = ∑ j : Fin r, |w j| := by simp
  linarith

/-- Basis Pursuit failure criterion under the rank hypotheses `rk(V_r) = rk(V) = r`. -/
theorem not_isBPMinimizer_of_isL0Minimizer_of_rank_eq {m n r : ℕ} (hr : r ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {uStar : Fin n → ℝ}
    (huStar : IsL0Minimizer V y uStar)
    (hrk_lead : (V.submatrix id (Fin.castLE hr)).rank = r) (hrk_V : V.rank = r)
    {iStar : Fin n} (hu : uStar iStar ≠ 0)
    (hcol : vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a iStar)) < 1) :
    ¬ IsBPMinimizer V y uStar :=
  not_isBPMinimizer_of_pinv_col_l1_lt_one hr ((isL0Minimizer_iff V y uStar).mp huStar).1
    (eq_leadingCols_mul_pinv_mul_of_rank_eq hr hrk_lead hrk_V) hu hcol

/-- Under `rk(V_r) = rk(V) = r`, any vector `uStar` solving both `ℓ_0` minimization and Basis
Pursuit `(BP)` must vanish at every column index `iStar` with `pinvColL1Vec hr V iStar < 1`. -/
theorem eq_zero_of_isL0Minimizer_of_isBPMinimizer_of_pinvColL1Vec_lt_one {m n r : ℕ} (hr : r ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {uStar : Fin n → ℝ}
    (hu_l0 : IsL0Minimizer V y uStar) (hu_bp : IsBPMinimizer V y uStar)
    (hrk_lead : (V.submatrix id (Fin.castLE hr)).rank = r) (hrk_V : V.rank = r)
    {iStar : Fin n} (hcol : pinvColL1Vec hr V iStar < 1) :
    uStar iStar = 0 := by
  by_contra hu
  exact not_isBPMinimizer_of_isL0Minimizer_of_rank_eq hr hu_l0 hrk_lead hrk_V hu
    (by simpa only [pinvColL1Vec_apply] using hcol) hu_bp

private lemma mulVec_eq_submatrix_succAbove_of_eq_zero {m n : ℕ}
    (V : Matrix (Fin m) (Fin (n + 1)) ℝ) (iStar : Fin (n + 1)) {u : Fin (n + 1) → ℝ}
    (hu0 : u iStar = 0) :
    V *ᵥ u = (V.submatrix id iStar.succAbove) *ᵥ (u ∘ iStar.succAbove) := by
  ext a
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  rw [Fin.sum_univ_succAbove _ iStar, hu0, mul_zero, zero_add]

private lemma vecL1Norm_eq_succAbove_of_eq_zero {n : ℕ} (iStar : Fin (n + 1))
    {u : Fin (n + 1) → ℝ} (hu0 : u iStar = 0) :
    vecL1Norm u = vecL1Norm (u ∘ iStar.succAbove) := by
  simp only [vecL1Norm_def, Function.comp_apply]
  rw [Fin.sum_univ_succAbove _ iStar, hu0, abs_zero, zero_add]

/-- Column-pruning equivalence for `(BP)`: under `rk(V_r) = rk(V) = r`, any column `iStar` with
`pinvColL1Vec hr V iStar < 1` can be removed before solving `(BP)`, in the sense that `uStar`
solves `(BP)` for `V` if and only if `uStar iStar = 0` and `uStar ∘ iStar.succAbove` solves `(BP)`
for the pruned matrix `V.submatrix id iStar.succAbove`. -/
theorem isBPMinimizer_iff_pruned_of_pinvColL1Vec_lt_one {m n r : ℕ} (hr : r ≤ n + 1)
    {V : Matrix (Fin m) (Fin (n + 1)) ℝ} {y : Fin m → ℝ} {uStar : Fin (n + 1) → ℝ}
    (hrk_lead : (V.submatrix id (Fin.castLE hr)).rank = r) (hrk_V : V.rank = r)
    {iStar : Fin (n + 1)} (hcol : pinvColL1Vec hr V iStar < 1) :
    IsBPMinimizer V y uStar ↔
      uStar iStar = 0 ∧
        IsBPMinimizer (V.submatrix id iStar.succAbove) y (uStar ∘ iStar.succAbove) := by
  have hproj := eq_leadingCols_mul_pinv_mul_of_rank_eq hr hrk_lead hrk_V
  have hcol' : vecL1Norm ((V.submatrix id (Fin.castLE hr)).pinv *ᵥ (fun a ↦ V a iStar)) < 1 := by
    simpa only [pinvColL1Vec_apply] using hcol
  have hzero_of_bp : ∀ v : Fin (n + 1) → ℝ, IsBPMinimizer V y v → v iStar = 0 := fun v hv ↦ by
    by_contra hne
    exact not_isBPMinimizer_of_pinv_col_l1_lt_one hr ((isBPMinimizer_iff V y v).mp hv).1
      hproj hne hcol' hv
  refine ⟨fun hBP ↦ ?_, fun ⟨hu0, hBP_pruned⟩ ↦ ?_⟩
  · have hu0 : uStar iStar = 0 := hzero_of_bp uStar hBP
    obtain ⟨hfeas, hmin⟩ := (isBPMinimizer_iff V y uStar).mp hBP
    refine ⟨hu0, (isBPMinimizer_iff _ _ _).mpr ⟨?_, fun w hw ↦ ?_⟩⟩
    · rwa [← mulVec_eq_submatrix_succAbove_of_eq_zero V iStar hu0]
    · let u : Fin (n + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) iStar 0 w
      have hu_iStar : u iStar = 0 := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) iStar 0 w
      have hu_comp : u ∘ iStar.succAbove = w :=
        funext fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) iStar 0 w j
      have hu_feas : V *ᵥ u = y := by
        rw [mulVec_eq_submatrix_succAbove_of_eq_zero V iStar hu_iStar, hu_comp, hw]
      calc vecL1Norm (uStar ∘ iStar.succAbove)
          = vecL1Norm uStar := (vecL1Norm_eq_succAbove_of_eq_zero iStar hu0).symm
        _ ≤ vecL1Norm u := hmin u hu_feas
        _ = vecL1Norm w := by rw [vecL1Norm_eq_succAbove_of_eq_zero iStar hu_iStar, hu_comp]
  · obtain ⟨hfeas_pruned, hmin_pruned⟩ := (isBPMinimizer_iff _ _ _).mp hBP_pruned
    have hfeas : V *ᵥ uStar = y := by
      rw [mulVec_eq_submatrix_succAbove_of_eq_zero V iStar hu0, hfeas_pruned]
    refine (isBPMinimizer_iff V y uStar).mpr ⟨hfeas, fun u hu ↦ ?_⟩
    have hp : ∀ v : Fin (n + 1) → ℝ, l1Seminorm (n + 1) v = 0 → v = 0 := fun v hv ↦
      (vecL1Norm_eq_zero_iff v).mp (by simpa only [l1Seminorm_apply] using hv)
    obtain ⟨u₀, -, hmin₀, -, -⟩ :=
      dual_approx_min_eq_max V y ⟨uStar, hfeas⟩ (p := l1Seminorm (n + 1)) hp
    obtain ⟨u₁, hu₁_feas, hu₁_eq⟩ := hmin₀.1
    have hu₁_bp : IsBPMinimizer V y u₁ :=
      (isBPMinimizer_iff V y u₁).mpr ⟨hu₁_feas, fun v hv ↦ by
        have hle := hmin₀.2 ⟨v, hv, rfl⟩
        rw [← hu₁_eq] at hle
        simpa only [l1Seminorm_apply] using hle⟩
    have hu₁_zero : u₁ iStar = 0 := hzero_of_bp u₁ hu₁_bp
    have hu₁_pruned : (V.submatrix id iStar.succAbove) *ᵥ (u₁ ∘ iStar.succAbove) = y := by
      rwa [← mulVec_eq_submatrix_succAbove_of_eq_zero V iStar hu₁_zero]
    calc vecL1Norm uStar
        = vecL1Norm (uStar ∘ iStar.succAbove) := vecL1Norm_eq_succAbove_of_eq_zero iStar hu0
      _ ≤ vecL1Norm (u₁ ∘ iStar.succAbove) := hmin_pruned _ hu₁_pruned
      _ = vecL1Norm u₁ := (vecL1Norm_eq_succAbove_of_eq_zero iStar hu₁_zero).symm
      _ ≤ vecL1Norm u := ((isBPMinimizer_iff V y u₁).mp hu₁_bp).2 u hu

end FailureCondition

/-! ### Section 2: Uniqueness Guarantee for `ℓ_0` Minimization and `SSC_m` Verification -/

section L0Uniqueness

/-- If every `m` columns of `V` are linearly independent (`m ≤ n`), then two solutions of
`V *ᵥ u = y` with `vecL0Count ≤ m / 2` must coincide. -/
theorem eq_of_mulVec_eq_of_vecL0Count_le_half {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ}
    (hcol : ∀ f : Fin m ↪ Fin n, LinearIndependent ℝ (fun j : Fin m ↦ fun a : Fin m ↦ V a (f j)))
    {y : Fin m → ℝ} {u uStar : Fin n → ℝ} (hu : V *ᵥ u = y) (huStar : V *ᵥ uStar = y)
    (hle_u : vecL0Count u ≤ m / 2) (hle_uStar : vecL0Count uStar ≤ m / 2) : u = uStar := by
  classical
  let w : Fin n → ℝ := u - uStar
  have hVw : V *ᵥ w = 0 := by rw [mulVec_sub, hu, huStar, sub_self]
  have hw_cnt : vecL0Count w ≤ m := by
    have hle_sub : vecL0Count w ≤ vecL0Count u + vecL0Count uStar := vecL0Count_sub_le u uStar
    omega
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hS_card : S.card ≤ m := by simpa [vecL0Count_def, S] using hw_cnt
  have hm_univ : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hS_card hm_univ
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT_card)).symm
  let f : Fin m ↪ Fin n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hsum : ∑ j : Fin m, w (f j) • (fun a : Fin m ↦ V a (f j)) = 0 := by
    ext a
    have ha := congr_fun hVw a
    have hvanish : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T → V a i * w i = 0 :=
      fun i _ hiT ↦ by
        have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
        have hwi : w i = 0 := by simpa [S] using hiS
        simp [hwi]
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ T) hvanish] at ha
    have hT_eq : Finset.univ.image f = T := by
      ext i
      refine ⟨fun hi ↦ ?_, fun hiT ↦ ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (e j).2
      · refine Finset.mem_image.mpr ⟨e.symm ⟨i, hiT⟩, Finset.mem_univ _, ?_⟩
        simp [f]
    rw [← hT_eq, Finset.sum_image fun x _ y _ hxy ↦ f.injective hxy] at ha
    simpa [Finset.sum_apply, mul_comm] using ha
  have hzero_on_f := Fintype.linearIndependent_iff.mp (hcol f) (fun j ↦ w (f j)) hsum
  have hw0 : w = 0 := funext fun i ↦ by
    by_cases hiT : i ∈ T
    · have := hzero_on_f (e.symm ⟨i, hiT⟩)
      simpa [f] using this
    · have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
      simpa [S] using hiS
  exact sub_eq_zero.mp hw0

/-- **Uniqueness guarantee for `ℓ_0` minimization.**
If `m ≤ n`, every `m` columns of `V` are linearly independent, `V *ᵥ uStar = y`, and
`vecL0Count uStar ≤ m / 2`, then `uStar` is the unique `ℓ_0` minimizer (and in particular solves
`ℓ_0` whenever it solves `(BP)`). -/
theorem unique_isL0Minimizer_of_vecL0Count_le_half {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ}
    (hcol : ∀ f : Fin m ↪ Fin n, LinearIndependent ℝ (fun j : Fin m ↦ fun a : Fin m ↦ V a (f j)))
    {y : Fin m → ℝ} {uStar : Fin n → ℝ} (hfeas : V *ᵥ uStar = y)
    (hle : vecL0Count uStar ≤ m / 2) :
    IsL0Minimizer V y uStar ∧ (∀ u : Fin n → ℝ, IsL0Minimizer V y u → u = uStar) ∧
      (IsBPMinimizer V y uStar → IsL0Minimizer V y uStar) := by
  have hmin : IsL0Minimizer V y uStar := by
    rw [isL0Minimizer_iff]
    refine ⟨hfeas, fun u hu ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have heq := eq_of_mulVec_eq_of_vecL0Count_le_half hmn hcol hu hfeas (by omega) hle
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hmin, fun u hu ↦ ?_, fun _ ↦ hmin⟩
  obtain ⟨hu_feas, hu_min⟩ := (isL0Minimizer_iff V y u).mp hu
  exact eq_of_mulVec_eq_of_vecL0Count_le_half hmn hcol hu_feas hfeas
    ((hu_min uStar hfeas).trans hle) hle

/-- Corollary of uniqueness: if `uStar` is a `(BP)` minimizer with `vecL0Count uStar ≤ m / 2`,
then `uStar` is an `ℓ_0` minimizer. -/
theorem isL0Minimizer_of_isBPMinimizer_of_vecL0Count_le_half {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ}
    (hcol : ∀ f : Fin m ↪ Fin n, LinearIndependent ℝ (fun j : Fin m ↦ fun a : Fin m ↦ V a (f j)))
    {y : Fin m → ℝ} {uStar : Fin n → ℝ} (hBP : IsBPMinimizer V y uStar)
    (hle : vecL0Count uStar ≤ m / 2) :
    IsL0Minimizer V y uStar :=
  (unique_isL0Minimizer_of_vecL0Count_le_half hmn hcol
    ((isBPMinimizer_iff V y uStar).mp hBP).1 hle).1

/-- If every `m × m` minor of `V : Matrix (Fin m) (Fin n) ℝ` is nonzero, then every `m`-column
selection `γ : Fin m ↪ Fin n` of `V` is linearly independent. -/
theorem linearIndependent_cols_of_rectCompoundMatrix_ne_zero {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℝ}
    (hminor : ∀ (I : Fin m ↪o Fin m) (J : Fin m ↪o Fin n), rectCompoundMatrix m V I J ≠ 0)
    (γ : Fin m ↪ Fin n) :
    LinearIndependent ℝ (fun j : Fin m ↦ fun a : Fin m ↦ V a (γ j)) := by
  classical
  let T : Finset (Fin n) := Finset.univ.image γ
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ γ.injective, Finset.card_fin]
  let eT : Fin m ≃o T := T.orderIsoOfFin hT_card
  let J : Fin m ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun j : Fin m ↦ (eT j).1) fun _ _ h ↦ eT.strictMono h
  have hdet : (V.submatrix id J).det ≠ 0 := by
    simpa only [rectCompoundMatrix_apply, OrderEmbedding.coe_ofStrictMono] using
      hminor (OrderEmbedding.ofStrictMono id strictMono_id) J
  let g : Fin m → Fin m := fun j ↦ eT.symm ⟨γ j, Finset.mem_image_of_mem γ (Finset.mem_univ j)⟩
  have hJg : ∀ j : Fin m, J (g j) = γ j := fun j ↦ by
    change (eT (eT.symm ⟨γ j, _⟩)).1 = γ j
    simp
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    γ.injective (by rw [← hJg j₁, ← hJg j₂, h])
  have hcol : (fun j : Fin m ↦ fun a : Fin m ↦ V a (γ j)) = (V.submatrix id J).col ∘ g := by
    ext j a
    change V a (γ j) = V a (J (g j))
    rw [hJg]
  rw [hcol]
  exact (Matrix.linearIndependent_cols_of_det_ne_zero hdet).comp g hg_inj

/-- If `V : Matrix (Fin m) (Fin n) ℝ` is strictly `m`-sign consistent (`V ∈ SSC_m`, equivalently
`Vᵀ ∈ SSC_m`), then every `m` columns of `V` are linearly independent. -/
theorem linearIndependent_cols_of_isStrictlySignConsistent {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℝ} (hV : V.IsStrictlySignConsistent m) (γ : Fin m ↪ Fin n) :
    LinearIndependent ℝ (fun j : Fin m ↦ fun a : Fin m ↦ V a (γ j)) := by
  refine linearIndependent_cols_of_rectCompoundMatrix_ne_zero (fun I J ↦ ?_) γ
  rcases hV.2.2 with hpos | hneg
  · exact (hpos I J).ne'
  · exact (hneg I J).ne

/-- Uniqueness of `ℓ_0` minimization under strict `m`-sign consistency
`V.IsStrictlySignConsistent m` and sparsity `vecL0Count uStar ≤ m / 2`. -/
theorem unique_isL0Minimizer_of_isStrictlySignConsistent_of_vecL0Count_le_half {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℝ} (hV : V.IsStrictlySignConsistent m)
    {y : Fin m → ℝ} {uStar : Fin n → ℝ} (hfeas : V *ᵥ uStar = y)
    (hle : vecL0Count uStar ≤ m / 2) :
    IsL0Minimizer V y uStar ∧ (∀ u : Fin n → ℝ, IsL0Minimizer V y u → u = uStar) ∧
      (IsBPMinimizer V y uStar → IsL0Minimizer V y uStar) :=
  unique_isL0Minimizer_of_vecL0Count_le_half (_root_.le_min_iff.mp hV.le_min).2
    (linearIndependent_cols_of_isStrictlySignConsistent hV) hfeas hle

end L0Uniqueness

/-! ### Section 3: Concrete `3 × 4` Controllability Examples -/

section ExampleSimple

/-- The `3 × 4` controllability matrix `V = C^4(A, 1_3)` with `A = diag(0.17, 0.23, 0.4)`. -/
noncomputable def exampleSimpleMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    (Matrix.diagonal ![17 / 100, 23 / 100, 2 / 5] ^ j.1 *ᵥ ![1, 1, 1]) i

/-- Explicit entry formula for `exampleSimpleMatrix`. -/
theorem exampleSimpleMatrix_def :
    exampleSimpleMatrix =
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        (Matrix.diagonal ![17 / 100, 23 / 100, 2 / 5] ^ j.1 *ᵥ ![1, 1, 1]) i := by rfl

private lemma exampleSimpleMatrix_apply (i : Fin 3) (j : Fin 4) :
    exampleSimpleMatrix i j = (![17 / 100, 23 / 100, 2 / 5] : Fin 3 → ℝ) i ^ j.1 := by
  rw [exampleSimpleMatrix, Matrix.of_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
    Pi.pow_apply]
  fin_cases i <;> simp

private lemma exampleSimpleLead_det_ne_zero :
    (exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, exampleSimpleMatrix_apply]
  norm_num

/-- Exact inverse product for `exampleSimpleMatrix`:
`V_{(:,(1:3))}^{-1} V_{(:,4)} = [391/25000, -1991/10000, 4/5]` (`[0.01564, -0.1991, 0.8]`). -/
theorem exampleSimpleMatrix_inv_mulVec_col_three :
    (exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4)))⁻¹ *ᵥ
        (fun a ↦ exampleSimpleMatrix a 3) =
      ![391 / 25000, -1991 / 10000, 4 / 5] := by
  let V₃ := exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))
  have hmul : V₃ *ᵥ ![391 / 25000, -1991 / 10000, 4 / 5] = fun a ↦ exampleSimpleMatrix a 3 := by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, V₃, Matrix.submatrix_apply, id_eq,
      exampleSimpleMatrix_apply]
    fin_cases i <;> norm_num
  have hdet : IsUnit V₃.det := isUnit_iff_ne_zero.mpr exampleSimpleLead_det_ne_zero
  calc V₃⁻¹ *ᵥ (fun a ↦ exampleSimpleMatrix a 3)
      = V₃⁻¹ *ᵥ (V₃ *ᵥ ![391 / 25000, -1991 / 10000, 4 / 5]) := by rw [hmul]
    _ = (V₃⁻¹ * V₃) *ᵥ ![391 / 25000, -1991 / 10000, 4 / 5] := by rw [mulVec_mulVec]
    _ = ![391 / 25000, -1991 / 10000, 4 / 5] := by rw [V₃.nonsing_inv_mul hdet, one_mulVec]

/-- Exact `ℓ_1` norm bound for `exampleSimpleMatrix`: for `A = diag(0.17, 0.23, 0.4)`,
`‖V_{(:,(1:3))}^{-1} V_{(:,4)}‖₁ = 50737/50000 > 1` (and the vector does not equal
`![143/10000, -1877/10000, 78/100]`). -/
theorem exampleSimpleMatrix_not_col_l1_lt_one :
    1 < vecL1Norm ((exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4)))⁻¹ *ᵥ
        (fun a ↦ exampleSimpleMatrix a 3)) ∧
      (exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4)))⁻¹ *ᵥ
        (fun a ↦ exampleSimpleMatrix a 3) ≠ ![143 / 10000, -1877 / 10000, 78 / 100] := by
  rw [exampleSimpleMatrix_inv_mulVec_col_three]
  refine ⟨?_, ?_⟩
  · rw [vecL1Norm_def, Fin.sum_univ_three]
    norm_num
  · intro h
    have h2 := congr_fun h 2
    norm_num at h2

/-- For `exampleSimpleMatrix` (`A = diag(0.17, 0.23, 0.4)`), `uStar = ![0, 0, 0, 1]`, and
`y = V *ᵥ uStar`, `uStar` is an `ℓ_0` minimizer with `uStar 3 ≠ 0` that also solves `(BP)`. -/
theorem exampleSimpleMatrix_counterexample_isBPMinimizer :
    let uStar : Fin 4 → ℝ := ![0, 0, 0, 1]
    let y : Fin 3 → ℝ := exampleSimpleMatrix *ᵥ uStar
    IsL0Minimizer exampleSimpleMatrix y uStar ∧ uStar 3 ≠ 0 ∧
      IsBPMinimizer exampleSimpleMatrix y uStar := by
  intro uStar y
  have hy_eq : y = fun a ↦ exampleSimpleMatrix a 3 := by
    ext a
    simp [y, uStar, mulVec, dotProduct, Fin.sum_univ_four]
  have hl0 : IsL0Minimizer exampleSimpleMatrix y uStar := by
    rw [isL0Minimizer_iff]
    refine ⟨rfl, fun u hu ↦ ?_⟩
    have h0 : vecL0Count uStar = 1 := by
      classical
      rw [vecL0Count_def]
      have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ uStar i ≠ 0) = {3} := by
        ext i
        fin_cases i <;> simp [uStar]
      rw [hfilt, Finset.card_singleton]
    rw [h0]
    by_contra hlt
    have hu0 : u = 0 := (vecL0Count_eq_zero_iff u).mp (by omega)
    rw [hu0, mulVec_zero] at hu
    have hval := congr_fun hu 0
    rw [hy_eq] at hval
    simp [exampleSimpleMatrix_apply] at hval
    norm_num at hval
  have hbp : IsBPMinimizer exampleSimpleMatrix y uStar := by
    rw [isBPMinimizer_iff]
    refine ⟨rfl, fun u hu ↦ ?_⟩
    let V₃ := exampleSimpleMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))
    let u₃ : Fin 3 → ℝ := fun j ↦ u (Fin.castLE (by decide : 3 ≤ 4) j)
    have hsplit : exampleSimpleMatrix *ᵥ u =
        V₃ *ᵥ u₃ + u 3 • (fun a ↦ exampleSimpleMatrix a 3) := by
      ext a
      simp [V₃, u₃, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, mul_comm]
    rw [hu, hy_eq] at hsplit
    have hV3 : V₃ *ᵥ u₃ = (1 - u 3) • (fun a ↦ exampleSimpleMatrix a 3) := by
      ext a
      have ha := congr_fun hsplit a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
      linarith
    have hdet : IsUnit V₃.det := isUnit_iff_ne_zero.mpr exampleSimpleLead_det_ne_zero
    have hu3_eq : u₃ = (1 - u 3) • ![391 / 25000, -1991 / 10000, 4 / 5] := by
      calc u₃
          = (V₃⁻¹ * V₃) *ᵥ u₃ := by rw [V₃.nonsing_inv_mul hdet, one_mulVec]
        _ = V₃⁻¹ *ᵥ (V₃ *ᵥ u₃) := (mulVec_mulVec _ _ _).symm
        _ = (1 - u 3) • (V₃⁻¹ *ᵥ (fun a ↦ exampleSimpleMatrix a 3)) := by rw [hV3, mulVec_smul]
        _ = (1 - u 3) • ![391 / 25000, -1991 / 10000, 4 / 5] := by
              rw [exampleSimpleMatrix_inv_mulVec_col_three]
    have hl1_u3 : vecL1Norm u₃ = |1 - u 3| * (50737 / 50000) := by
      rw [hu3_eq, vecL1Norm_smul, vecL1Norm_def, Fin.sum_univ_three]
      norm_num
    have hl1_u : vecL1Norm u = vecL1Norm u₃ + |u 3| := by
      simp [vecL1Norm_def, Fin.sum_univ_four, Fin.sum_univ_three, u₃]
    have hl1_star : vecL1Norm uStar = 1 := by
      simp [vecL1Norm_def, Fin.sum_univ_four, uStar]
    rw [hl1_star, hl1_u, hl1_u3]
    have htri : (1 : ℝ) ≤ |1 - u 3| + |u 3| := by
      calc (1 : ℝ) = |(1 - u 3) + u 3| := by norm_num
        _ ≤ |1 - u 3| + |u 3| := abs_add_le _ _
    have hscale : |1 - u 3| ≤ |1 - u 3| * (50737 / 50000) :=
      le_mul_of_one_le_right (abs_nonneg _) (by norm_num)
    linarith
  exact ⟨hl0, by norm_num [uStar], hbp⟩

/-- The `3 × 4` controllability matrix `V = C^4(A, 1_3)` with `A = diag(0.17, 0.21, 0.4)`
(`![17/100, 21/100, 2/5]`). -/
noncomputable def exampleSimpleRepairedMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    (Matrix.diagonal ![17 / 100, 21 / 100, 2 / 5] ^ j.1 *ᵥ ![1, 1, 1]) i

/-- Explicit entry formula for `exampleSimpleRepairedMatrix`. -/
theorem exampleSimpleRepairedMatrix_def :
    exampleSimpleRepairedMatrix =
      Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        (Matrix.diagonal ![17 / 100, 21 / 100, 2 / 5] ^ j.1 *ᵥ ![1, 1, 1]) i := by rfl

private lemma exampleSimpleRepairedMatrix_apply (i : Fin 3) (j : Fin 4) :
    exampleSimpleRepairedMatrix i j = (![17 / 100, 21 / 100, 2 / 5] : Fin 3 → ℝ) i ^ j.1 := by
  rw [exampleSimpleRepairedMatrix, Matrix.of_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
    Pi.pow_apply]
  fin_cases i <;> simp

private lemma exampleSimpleRepairedSub_det_ne_zero (miss : Fin 4) :
    (exampleSimpleRepairedMatrix.submatrix id miss.succAbove).det ≠ 0 := by
  fin_cases miss <;>
    · rw [Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, id_eq, exampleSimpleRepairedMatrix_apply,
        Fin.succAbove]
      norm_num

/-- Exact inverse product for `exampleSimpleRepairedMatrix`:
`V_{(:,(1:3))}^{-1} V_{(:,4)} = [357/25000, -1877/10000, 39/50]` (`[0.01428, -0.1877, 0.78]`). -/
theorem exampleSimpleRepairedMatrix_inv_mulVec_col_three :
    (exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4)))⁻¹ *ᵥ
        (fun a ↦ exampleSimpleRepairedMatrix a 3) =
      ![357 / 25000, -1877 / 10000, 39 / 50] := by
  let V₃ := exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))
  have hmul : V₃ *ᵥ ![357 / 25000, -1877 / 10000, 39 / 50] =
      fun a ↦ exampleSimpleRepairedMatrix a 3 := by
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, V₃, Matrix.submatrix_apply, id_eq,
      exampleSimpleRepairedMatrix_apply]
    fin_cases i <;> norm_num
  have hdet_ne : V₃.det ≠ 0 := by
    simpa [V₃, show (Fin.castLE (by decide : 3 ≤ 4) : Fin 3 → Fin 4) = Fin.succAbove 3 by
      ext j; fin_cases j <;> rfl] using exampleSimpleRepairedSub_det_ne_zero 3
  have hdet : IsUnit V₃.det := isUnit_iff_ne_zero.mpr hdet_ne
  calc V₃⁻¹ *ᵥ (fun a ↦ exampleSimpleRepairedMatrix a 3)
      = V₃⁻¹ *ᵥ (V₃ *ᵥ ![357 / 25000, -1877 / 10000, 39 / 50]) := by rw [hmul]
    _ = (V₃⁻¹ * V₃) *ᵥ ![357 / 25000, -1877 / 10000, 39 / 50] := by rw [mulVec_mulVec]
    _ = ![357 / 25000, -1877 / 10000, 39 / 50] := by rw [V₃.nonsing_inv_mul hdet, one_mulVec]

/-- In `exampleSimpleRepairedMatrix`, the pseudoinverse column norm at index `3` equals
`49099 / 50000 < 1`. -/
theorem exampleSimpleRepairedMatrix_pinv_col_l1_lt_one :
    vecL1Norm ((exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))).pinv *ᵥ
        (fun a ↦ exampleSimpleRepairedMatrix a 3)) < 1 := by
  let V₃ := exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))
  have hdet_ne : V₃.det ≠ 0 := by
    simpa [V₃, show (Fin.castLE (by decide : 3 ≤ 4) : Fin 3 → Fin 4) = Fin.succAbove 3 by
      ext j; fin_cases j <;> rfl] using exampleSimpleRepairedSub_det_ne_zero 3
  have hunit : IsUnit V₃ := (Matrix.isUnit_iff_isUnit_det V₃).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [Matrix.IsUnit.pinv_eq_inv hunit, exampleSimpleRepairedMatrix_inv_mulVec_col_three,
    vecL1Norm_def, Fin.sum_univ_three]
  norm_num

private lemma exampleSimpleRepairedMatrix_rank_lead :
    (exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))).rank = 3 := by
  have hdet_ne :
      (exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))).det ≠ 0 := by
    simpa [show (Fin.castLE (by decide : 3 ≤ 4) : Fin 3 → Fin 4) = Fin.succAbove 3 by
      ext j; fin_cases j <;> rfl] using exampleSimpleRepairedSub_det_ne_zero 3
  simpa using Matrix.rank_of_det_ne_zero hdet_ne

private lemma exampleSimpleRepairedMatrix_rank : exampleSimpleRepairedMatrix.rank = 3 := by
  refine le_antisymm (by simpa using exampleSimpleRepairedMatrix.rank_le_card_height) ?_
  calc 3
      = (exampleSimpleRepairedMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 4))).rank :=
        exampleSimpleRepairedMatrix_rank_lead.symm
    _ ≤ exampleSimpleRepairedMatrix.rank := Matrix.rank_submatrix_le _ _ _

/-- On `exampleSimpleRepairedMatrix`, any `ℓ_0` minimizer with `uStar 3 ≠ 0` fails to be a `(BP)`
minimizer. -/
theorem exampleSimpleRepairedMatrix_not_isBPMinimizer {y : Fin 3 → ℝ} {uStar : Fin 4 → ℝ}
    (huStar : IsL0Minimizer exampleSimpleRepairedMatrix y uStar) (hu : uStar 3 ≠ 0) :
    ¬ IsBPMinimizer exampleSimpleRepairedMatrix y uStar :=
  not_isBPMinimizer_of_isL0Minimizer_of_rank_eq (by decide : 3 ≤ 4) huStar
    exampleSimpleRepairedMatrix_rank_lead exampleSimpleRepairedMatrix_rank hu
    exampleSimpleRepairedMatrix_pinv_col_l1_lt_one

/-- Every 3 columns of `exampleSimpleRepairedMatrix` are linearly independent. -/
theorem exampleSimpleRepairedMatrix_linearIndependent_three (f : Fin 3 ↪ Fin 4) :
    LinearIndependent ℝ (fun j : Fin 3 ↦ fun a : Fin 3 ↦ exampleSimpleRepairedMatrix a (f j)) := by
  classical
  let S : Finset (Fin 4) := Finset.univ.image f
  have hS_card : S.card = 3 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hSc_card : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  obtain ⟨miss, hmiss⟩ := Finset.card_eq_one.mp hSc_card
  have hmiss_eq : ∀ j : Fin 3, f j ≠ miss := fun j hfj ↦ by
    have hmem : miss ∈ S := hfj ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
    have : miss ∈ Sᶜ := hmiss ▸ Finset.mem_singleton_self miss
    exact (Finset.mem_compl.mp this) hmem
  choose g hg using fun j : Fin 3 ↦ Fin.exists_succAbove_eq (hmiss_eq j)
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
    f.injective (by rw [← hg j₁, ← hg j₂, h])
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  have hsub : (fun j : Fin 3 ↦ fun a : Fin 3 ↦ exampleSimpleRepairedMatrix a (f j)) =
      (exampleSimpleRepairedMatrix.submatrix id miss.succAbove).col ∘ e := by
    ext j a
    change exampleSimpleRepairedMatrix a (f j) =
      exampleSimpleRepairedMatrix a (miss.succAbove (g j))
    rw [hg j]
  rw [hsub]
  exact (Matrix.linearIndependent_cols_of_det_ne_zero
    (exampleSimpleRepairedSub_det_ne_zero miss)).comp e e.injective

/-- On `exampleSimpleRepairedMatrix`, `uStar = ![0, 0, 0, 1]` is the unique `ℓ_0` minimizer for
`y = V *ᵥ uStar`, yet fails to solve `(BP)`. -/
theorem exampleSimpleRepairedMatrix_unique_l0_not_bp :
    let uStar : Fin 4 → ℝ := ![0, 0, 0, 1]
    let y : Fin 3 → ℝ := exampleSimpleRepairedMatrix *ᵥ uStar
    IsL0Minimizer exampleSimpleRepairedMatrix y uStar ∧
      (∀ u : Fin 4 → ℝ, IsL0Minimizer exampleSimpleRepairedMatrix y u → u = uStar) ∧
      ¬ IsBPMinimizer exampleSimpleRepairedMatrix y uStar := by
  intro uStar y
  have hcnt : vecL0Count uStar ≤ 3 / 2 := by
    classical
    rw [vecL0Count_def]
    have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ uStar i ≠ 0) = {3} := by
      ext i
      fin_cases i <;> simp [uStar]
    rw [hfilt, Finset.card_singleton]
  obtain ⟨hl0, huniq, _⟩ := unique_isL0Minimizer_of_vecL0Count_le_half (by decide : 3 ≤ 4)
    exampleSimpleRepairedMatrix_linearIndependent_three rfl hcnt
  exact ⟨hl0, huniq, exampleSimpleRepairedMatrix_not_isBPMinimizer hl0 (by norm_num [uStar])⟩

end ExampleSimple

end Papers.arxiv_2503_19126
