module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14308.SchurComplement

/-!
# Inverse Infinity-Norm Upper Bounds for $\mathrm{SDD}_1$ and $S$-$\mathrm{SDD}_1$ Matrices

This module formalizes Section 4 (`\label{section.4}`) of Yang Hu, Jianzhou Liu, and Wenlong Zeng,
*The Schur complements for $SDD_1$ matrices and their application to linear complementarity
problems* (`arXiv:2504.14308v1`), establishing Schur-complement $L^\infty$ inverse upper bounds for
$S$-$\mathrm{SDD}_1$ and $\mathrm{SDD}_1$ matrices and comparing them with the parameterized bound
of Chen, Li, Liu, and Wang:

1. **Schur-complement $L^\infty$ inverse splitting helpers**:
   `linfty_opNorm_submatrixBlock_inv_mul_compl_le`,
   `linfty_opNorm_submatrixBlock_inv_mul_compl_eq_zero`,
   `rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix`, and
   `rowNormSum_fromCols_neg_mul_inv_one_le` (equations (16)–(18), `\label{XY4.1}`, `\label{ZJFS}`,
   `\label{Schur infinity 2}`).
2. **$S$-$\mathrm{SDD}_1$ matrices**: `ssdd1RowSum` ($R^{\overline{S}}_i(A) + Q^S_i(A)$),
   `ssdd1DomMargin`, `IsSSDD1`, `isSSDD1_domRowSet_iff`, and `isSDD1_of_isSSDD1`
   (Definition 4.1, `\label{Definition 5.1}`).
3. **Schur-complement stability and $L^\infty$ inverse bound for $S$-$\mathrm{SDD}_1$ matrices**:
   `isHMatrix_of_isSSDD1`, `rowDomMargin_subsetSchur_of_isSSDD1_ge`,
   `isStrictlyRowDiagDominant_subsetSchur_of_isSSDD1`, `ssdd1Phi`, `ssdd1Psi`, and
   `linfty_opNorm_inv_le_of_isSSDD1` (Theorem 4.2, `\label{Theorem 5.2}`).
4. **$L^\infty$ inverse bound for $\mathrm{SDD}_1$ matrices and singleton-$N_2$ specialization**:
   `sdd1Phi`, `sdd1Psi`, `linfty_opNorm_inv_le_of_isSDD1` (Theorem 4.1, `\label{Theorem 6}`),
   `sdd1SingletonPsi`, and `linfty_opNorm_inv_le_of_isSDD1_card_domRowSet_eq_one` (Remark 4).
5. **Chen–Li–Liu–Wang parameterized $L^\infty$ inverse bound and numerical comparison**:
   `chenLiLiuWangH`, `chenLiLiuWangQ`, `chenLiLiuWangBound`, `linfty_opNorm_inv_le_chenLiLiuWang`,
   and `linfty_opNorm_inv_le_chenLiLiuWang_of_lt_inf` (Lemma 4.3, `\label{Lemma 5.3}`,
   `\label{Lemma 4.2}`), together with `example3Matrix` and `example3_sdd1_and_bound_comparison`
   (Example 3).

## Main declarations

* `linfty_opNorm_submatrixBlock_inv_mul_compl_le`,
  `linfty_opNorm_submatrixBlock_inv_mul_compl_eq_zero`,
  `rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix`,
  `rowNormSum_fromCols_neg_mul_inv_one_le`.
* `ssdd1RowSum`, `ssdd1DomMargin`, `IsSSDD1`, `isSSDD1_domRowSet_iff`, `isSDD1_of_isSSDD1`.
* `isHMatrix_of_isSSDD1`, `rowDomMargin_subsetSchur_of_isSSDD1_ge`,
  `isStrictlyRowDiagDominant_subsetSchur_of_isSSDD1`, `ssdd1Phi`, `ssdd1Psi`,
  `linfty_opNorm_inv_le_of_isSSDD1`.
* `sdd1Phi`, `sdd1Psi`, `linfty_opNorm_inv_le_of_isSDD1`,
  `sdd1SingletonPsi`, `linfty_opNorm_inv_le_of_isSDD1_card_domRowSet_eq_one`.
* `chenLiLiuWangH`, `chenLiLiuWangQ`, `chenLiLiuWangBound`,
  `linfty_opNorm_inv_le_chenLiLiuWang`, `linfty_opNorm_inv_le_chenLiLiuWang_of_lt_inf`.
* `example3Matrix`, `example3_nondomRowSet_nonempty`, `example3_domRowSet_nonempty`,
  `example3_two_le_card_domRowSet`, `example3_sdd1_and_bound_comparison`.

## Source correspondence

Corresponds to `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
(`arXiv:2504.14308v1`), Section 4 (`\label{section.4}`, lines 913–1244):
* Lines 917–928 (`\label{Lemma 5.1}`, `\label{Lemma 5.2}`): the Liu–Zhang–Liu and Yong SDD inverse
  bounds are provided upstream by `linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant` and
  `linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le` in
  `Papers.«arxiv-2504.14308».SubsetSchur`.
* Lines 937–950 (`\label{Lemma 5.3}`, `\label{Lemma 4.2}`): `chenLiLiuWangH`, `chenLiLiuWangQ`,
  `chenLiLiuWangBound`, `linfty_opNorm_inv_le_chenLiLiuWang`, and
  `linfty_opNorm_inv_le_chenLiLiuWang_of_lt_inf`.
* Lines 978–1056 (`\label{XY4.1}`, `\label{ZJFS}`, `\label{Schur infinity 2}`): the block Schur
  inverse splittings are provided upstream by `linfty_opNorm_inv_le_of_subsetSchur_nonempty`,
  `linfty_opNorm_inv_le_of_subsetSchur_mul_fromCols`, and `linfty_opNorm_inv_le_of_subsetSchur_mul`
  in `Papers.«arxiv-2504.14308».SubsetSchur`, paired here with
  `linfty_opNorm_submatrixBlock_inv_mul_compl_le`,
  `linfty_opNorm_submatrixBlock_inv_mul_compl_eq_zero`,
  `rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix`, and
  `rowNormSum_fromCols_neg_mul_inv_one_le`.
* Lines 1061–1136 (`\label{Theorem 6}`, `\label{Formula 6.1}`, and Remark 4): `sdd1Phi`, `sdd1Psi`,
  `linfty_opNorm_inv_le_of_isSDD1`, `sdd1SingletonPsi`, and
  `linfty_opNorm_inv_le_of_isSDD1_card_domRowSet_eq_one`.
* Lines 1139–1166 (Example 3): `example3Matrix`, `example3_nondomRowSet_nonempty`,
  `example3_domRowSet_nonempty`, `example3_two_le_card_domRowSet`, and
  `example3_sdd1_and_bound_comparison`.
* Lines 1194–1199 (`\label{Definition 5.1}`): `ssdd1RowSum`, `ssdd1DomMargin`, `IsSSDD1`,
  `isSSDD1_domRowSet_iff`, and `isSDD1_of_isSSDD1`.
* Lines 1201–1239 (`\label{Theorem 5.2}`): `isHMatrix_of_isSSDD1`,
  `rowDomMargin_subsetSchur_of_isSSDD1_ge`, `isStrictlyRowDiagDominant_subsetSchur_of_isSSDD1`,
  `ssdd1Phi`, `ssdd1Psi`, and `linfty_opNorm_inv_le_of_isSSDD1`.
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal

namespace Papers.arxiv_2504_14308

/-! ### 1. Schur-complement $L^\infty$ inverse splitting helpers -/

section SchurSplittingHelpers

private lemma coe_nnnorm_sum_eq_sum_norm {n R : Type*} [SeminormedAddCommGroup R] [Fintype n]
    (f : n → R) : ((∑ j : n, ‖f j‖₊ : ℝ≥0) : ℝ) = ∑ j : n, ‖f j‖ := by
  simp [NNReal.coe_sum]

private lemma sum_compl_submatrixBlock_eq_subsetOffDiagRowSum {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Norm R] (A : Matrix ι ι R) (α : Finset ι) (t : ↥(αᶜ)) :
    (∑ v : ↥α, ‖A t.1 v.1‖) = subsetOffDiagRowSum A α t.1 := by
  rw [subsetOffDiagRowSum_def]
  have her : α.erase t.1 = α := Finset.erase_eq_of_notMem (Finset.mem_compl.mp t.2)
  rw [her]
  refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    fun _ _ ↦ rfl
  exact fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- For an H-matrix `A` and nonempty pivot set `α : Finset ι`, the `L∞` operator norm of
`(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ` is bounded above by the maximum entry of
`⟨A[α, α]⟩⁻¹ *ᵥ (R^{α^c}_{u}(A))_{u ∈ α}`. -/
theorem linfty_opNorm_submatrixBlock_inv_mul_compl_le {A : Matrix ι ι K} (hA : A.IsHMatrix)
    {α : Finset ι} (hα_ne : α.Nonempty) :
    open scoped Matrix.Norms.Operator in
    ‖(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hα_ne.coe_sort) fun w : ↥α ↦
        (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ
          fun u : ↥α ↦ subsetOffDiagRowSum A (αᶜ) u.1) w := by
  open scoped Matrix.Norms.Operator in
  have hHα : (submatrixBlock A α α).IsHMatrix := hA.submatrix_of_injective Subtype.val_injective
  let M_inv : Matrix ↥α ↥α ℝ := ((submatrixBlock A α α).comparisonMatrix)⁻¹
  let r : ↥α → ℝ := fun u ↦ subsetOffDiagRowSum A (αᶜ) u.1
  let B : Matrix ↥α ↥(αᶜ) K := (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ
  have hne_univ : (Finset.univ : Finset ↥α).Nonempty :=
    Finset.univ_nonempty_iff.mpr hα_ne.coe_sort
  have hrow : ∀ w : ↥α, (∑ v : ↥(αᶜ), ‖B w v‖) ≤ (M_inv *ᵥ r) w := fun w ↦ by
    have hentry : ∀ v : ↥(αᶜ), ‖B w v‖ ≤ ∑ u : ↥α, M_inv w u * ‖A u.1 v.1‖ := fun v ↦ by
      change ‖∑ u : ↥α, (submatrixBlock A α α)⁻¹ w u * submatrixBlock A α αᶜ u v‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [norm_mul, submatrixBlock_apply]
      exact mul_le_mul_of_nonneg_right (hHα.norm_inv_apply_le w u) (norm_nonneg _)
    calc (∑ v : ↥(αᶜ), ‖B w v‖)
        ≤ ∑ v : ↥(αᶜ), ∑ u : ↥α, M_inv w u * ‖A u.1 v.1‖ :=
          Finset.sum_le_sum fun v _ ↦ hentry v
      _ = ∑ u : ↥α, M_inv w u * ∑ v : ↥(αᶜ), ‖A u.1 v.1‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (M_inv *ᵥ r) w := by
          rw [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [sum_norm_compl_eq_subsetOffDiagRowSum]
  obtain ⟨w₀, hw₀⟩ := Finset.univ_nonempty_iff.mpr hα_ne.coe_sort
  have hμ0 : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hα_ne.coe_sort)
      (fun w : ↥α ↦ (M_inv *ᵥ r) w) :=
    ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hrow w₀)).trans
      (Finset.le_sup' (fun w : ↥α ↦ (M_inv *ᵥ r) w) hw₀)
  rw [linfty_opNorm_def]
  have hsup : (Finset.univ : Finset ↥α).sup (fun w ↦ ∑ v : ↥(αᶜ), ‖B w v‖₊) ≤
      ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hα_ne.coe_sort)
        (fun w : ↥α ↦ (M_inv *ᵥ r) w), hμ0⟩ :=
    Finset.sup_le fun w _ ↦ Subtype.coe_le_coe.mp
      ((coe_nnnorm_sum_eq_sum_norm fun v ↦ B w v).le.trans
        ((hrow w).trans (Finset.le_sup' (fun u : ↥α ↦ (M_inv *ᵥ r) u) (Finset.mem_univ w))))
  exact_mod_cast hsup

/-- When `αᶜ = ∅`, `(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ` has zero `L∞` operator
norm. -/
theorem linfty_opNorm_submatrixBlock_inv_mul_compl_eq_zero (A : Matrix ι ι K) {α : Finset ι}
    (hcompl : αᶜ = ∅) :
    open scoped Matrix.Norms.Operator in
    ‖(submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ‖ = 0 := by
  open scoped Matrix.Norms.Operator in
  have hemp : IsEmpty ↥(αᶜ) := ⟨fun u ↦ by simpa [hcompl] using u.2⟩
  have hzero : (submatrixBlock A α α)⁻¹ * submatrixBlock A α αᶜ = 0 := by
    ext w v
    exact hemp.elim v
  rw [hzero, norm_zero]

/-- For the block row matrix `B = fromCols (-A[α^c, α] * A[α, α]⁻¹) 1`, if `A[α, α]` is an
H-matrix and `‖⟨A[α, α]⟩⁻¹‖ ≤ φ`, then each row `t : ↥(αᶜ)` of `B` has row `L¹` norm at most
`1 + φ * R^α_t(A)`. -/
theorem rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) {φ : ℝ}
    (hφ : open scoped Matrix.Norms.Operator in
      ‖((submatrixBlock A α α).comparisonMatrix)⁻¹‖ ≤ φ) (t : ↥(αᶜ)) :
    let B : Matrix ↥(αᶜ) (↥α ⊕ ↥(αᶜ)) K :=
      fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)
    (∑ j : ↥α ⊕ ↥(αᶜ), ‖B t j‖) ≤ 1 + φ * subsetOffDiagRowSum A α t.1 := by
  open scoped Matrix.Norms.Operator in
  intro B
  let M_inv : Matrix ↥α ↥α ℝ := ((submatrixBlock A α α).comparisonMatrix)⁻¹
  have hright : (∑ u : ↥(αᶜ), ‖B t (Sum.inr u)‖) = 1 := by
    rw [Finset.sum_eq_single t (fun u _ hut ↦ by simp [B, Ne.symm hut])
      (fun h ↦ absurd (Finset.mem_univ t) h)]
    simp [B]
  have hleft_entry : ∀ w : ↥α,
      ‖B t (Sum.inl w)‖ ≤ ∑ v : ↥α, ‖A t.1 v.1‖ * M_inv v w := fun w ↦ by
    dsimp only [B]
    rw [fromCols_apply_inl, Matrix.neg_mul, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [norm_mul, submatrixBlock_apply]
    exact mul_le_mul_of_nonneg_left (hα.norm_inv_apply_le v w) (norm_nonneg (A t.1 v.1))
  have hv_row : ∀ v : ↥α, (∑ w : ↥α, M_inv v w) ≤ φ := fun v ↦ by
    have hmv : (∑ w : ↥α, M_inv v w) = (M_inv *ᵥ fun _ ↦ (1 : ℝ)) v := by
      simp [mulVec, dotProduct]
    have hnn : 0 ≤ (M_inv *ᵥ fun _ ↦ (1 : ℝ)) v := by
      rw [← hmv]
      exact Finset.sum_nonneg fun w _ ↦ hα.isNonsingularMMatrix.inv_isEntrywiseNonneg v w
    rw [hmv]
    calc (M_inv *ᵥ fun _ ↦ (1 : ℝ)) v
        = ‖(M_inv *ᵥ fun _ ↦ (1 : ℝ)) v‖ := (Real.norm_of_nonneg hnn).symm
      _ ≤ ‖M_inv *ᵥ fun _ ↦ (1 : ℝ)‖ := norm_le_pi_norm _ v
      _ = ‖M_inv‖ :=
          (linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg
            hα.isNonsingularMMatrix.inv_isEntrywiseNonneg).symm
      _ ≤ φ := hφ
  have hleft : (∑ w : ↥α, ‖B t (Sum.inl w)‖) ≤ φ * subsetOffDiagRowSum A α t.1 := by
    calc (∑ w : ↥α, ‖B t (Sum.inl w)‖)
        ≤ ∑ w : ↥α, ∑ v : ↥α, ‖A t.1 v.1‖ * M_inv v w :=
          Finset.sum_le_sum fun w _ ↦ hleft_entry w
      _ = ∑ v : ↥α, ‖A t.1 v.1‖ * (∑ w : ↥α, M_inv v w) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v : ↥α, ‖A t.1 v.1‖ * φ :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hv_row v) (norm_nonneg _)
      _ = φ * subsetOffDiagRowSum A α t.1 := by
          rw [← Finset.sum_mul, sum_compl_submatrixBlock_eq_subsetOffDiagRowSum, mul_comm]
  rw [Fintype.sum_sum_type, hright]
  linarith

/-- Specialization of `rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix` when `A[α, α]` is
strictly row diagonally dominant. -/
theorem rowNormSum_fromCols_neg_mul_inv_one_le {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsStrictlyRowDiagDominant) {φ : ℝ}
    (hφ : open scoped Matrix.Norms.Operator in
      ‖((submatrixBlock A α α).comparisonMatrix)⁻¹‖ ≤ φ) (t : ↥(αᶜ)) :
    let B : Matrix ↥(αᶜ) (↥α ⊕ ↥(αᶜ)) K :=
      fromCols (-submatrixBlock A αᶜ α * (submatrixBlock A α α)⁻¹)
        (1 : Matrix ↥(αᶜ) ↥(αᶜ) K)
    (∑ j : ↥α ⊕ ↥(αᶜ), ‖B t j‖) ≤ 1 + φ * subsetOffDiagRowSum A α t.1 :=
  rowNormSum_fromCols_neg_mul_inv_one_le_of_isHMatrix hα.isHMatrix hφ t

end SchurSplittingHelpers

/-! ### 2. $S$-$\mathrm{SDD}_1$ matrices -/

section SSDD1Defs

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Norm R]

/-- The **$S$-$\mathrm{SDD}_1$ modified row sum** $R^{\overline{S}}_i(A) + Q^S_i(A)$ of a finite
square matrix `A` relative to `S : Finset ι`. -/
noncomputable def ssdd1RowSum (A : Matrix ι ι R) (S : Finset ι) (i : ι) : ℝ :=
  subsetOffDiagRowSum A (Sᶜ) i + subsetScaledRowSum A S i

/-- Definitional expansion of `ssdd1RowSum`. -/
theorem ssdd1RowSum_def (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    ssdd1RowSum A S i = subsetOffDiagRowSum A (Sᶜ) i + subsetScaledRowSum A S i := rfl

/-- The **$S$-$\mathrm{SDD}_1$ row dominance margin**
`‖A i i‖ - (R^{\overline{S}}_i(A) + Q^S_i(A))` of row `i` of `A` relative to `S`. -/
noncomputable def ssdd1DomMargin (A : Matrix ι ι R) (S : Finset ι) (i : ι) : ℝ :=
  ‖A i i‖ - ssdd1RowSum A S i

/-- Definitional expansion of `ssdd1DomMargin`. -/
theorem ssdd1DomMargin_def (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    ssdd1DomMargin A S i = ‖A i i‖ - ssdd1RowSum A S i := rfl

/-- A finite square matrix `A : Matrix ι ι R` is an **$S$-$\mathrm{SDD}_1$ matrix** relative to
`S : Finset ι` if `S` is a nonempty subset of `domRowSet A` (`N_2(A)`) and every row satisfies
`ssdd1RowSum A S i < ‖A i i‖`. -/
def IsSSDD1 (A : Matrix ι ι R) (S : Finset ι) : Prop :=
  S.Nonempty ∧ S ⊆ domRowSet A ∧ ∀ i : ι, ssdd1RowSum A S i < ‖A i i‖

/-- Definitional expansion of `IsSSDD1`. -/
theorem isSSDD1_def (A : Matrix ι ι R) (S : Finset ι) :
    IsSSDD1 A S ↔ S.Nonempty ∧ S ⊆ domRowSet A ∧ ∀ i : ι, ssdd1RowSum A S i < ‖A i i‖ :=
  Iff.rfl

/-- Characterization of `IsSSDD1`. -/
theorem isSSDD1_iff {A : Matrix ι ι R} {S : Finset ι} :
    IsSSDD1 A S ↔ S.Nonempty ∧ S ⊆ domRowSet A ∧ ∀ i : ι, ssdd1RowSum A S i < ‖A i i‖ :=
  Iff.rfl

@[simp, grind =]
theorem ssdd1RowSum_domRowSet (A : Matrix ι ι R) (i : ι) :
    ssdd1RowSum A (domRowSet A) i = sdd1RowSum A i := by
  rw [ssdd1RowSum_def, compl_domRowSet, sdd1RowSum_def]

@[simp, grind =]
theorem ssdd1DomMargin_domRowSet (A : Matrix ι ι R) (i : ι) :
    ssdd1DomMargin A (domRowSet A) i = sdd1DomMargin A i := by
  rw [ssdd1DomMargin_def, ssdd1RowSum_domRowSet, sdd1DomMargin_def]

/-- When `domRowSet A` is nonempty, `IsSSDD1 A (domRowSet A)` is equivalent to `IsSDD1 A`. -/
theorem isSSDD1_domRowSet_iff {A : Matrix ι ι R} (hN2 : (domRowSet A).Nonempty) :
    IsSSDD1 A (domRowSet A) ↔ IsSDD1 A := by
  simp [isSSDD1_iff, isSDD1_iff, hN2]

end SSDD1Defs

section SSDD1Hierarchy

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup R]

/-- On any nonempty finite index type, `IsSSDD1 A (domRowSet A)` is equivalent to `IsSDD1 A`. -/
theorem isSSDD1_domRowSet_iff_of_nonempty [Nonempty ι] {A : Matrix ι ι R} :
    IsSSDD1 A (domRowSet A) ↔ IsSDD1 A :=
  ⟨fun h i ↦ by
    have hi := h.2.2 i
    rw [ssdd1RowSum_domRowSet] at hi
    exact hi,
    fun h ↦ (isSSDD1_domRowSet_iff (domRowSet_nonempty_of_isSDD1 h)).mpr h⟩

/-- Every $S$-$\mathrm{SDD}_1$ matrix is an $\mathrm{SDD}_1$ matrix. -/
theorem isSDD1_of_isSSDD1 {A : Matrix ι ι R} {S : Finset ι} (hA : IsSSDD1 A S) : IsSDD1 A :=
  fun i ↦ (sdd1RowSum_le_of_subset_domRowSet hA.2.1 i).trans_lt (hA.2.2 i)

/-- Every $S$-$\mathrm{SDD}_1$ matrix is an H-matrix. -/
theorem isHMatrix_of_isSSDD1 {A : Matrix ι ι R} {S : Finset ι} (hA : IsSSDD1 A S) : A.IsHMatrix :=
  isHMatrix_of_isSDD1 (isSDD1_of_isSSDD1 hA)

/-- For an $S$-$\mathrm{SDD}_1$ matrix `A` and any `h ∈ S`, `ssdd1RowSum A S h` is bounded above
by the full off-diagonal row sum `A.offDiagRowSum h`. -/
theorem ssdd1RowSum_le_offDiagRowSum_of_isSSDD1 {A : Matrix ι ι R} {S : Finset ι}
    (hA : IsSSDD1 A S) (i : ι) : ssdd1RowSum A S i ≤ A.offDiagRowSum i := by
  have hq : subsetScaledRowSum A S i ≤ subsetOffDiagRowSum A S i :=
    subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet hA.2.1 i
  have hsplit : subsetOffDiagRowSum A (Sᶜ) i + subsetOffDiagRowSum A S i = A.offDiagRowSum i := by
    rw [add_comm]
    exact subsetOffDiagRowSum_add_compl A S i
  rw [ssdd1RowSum_def]
  linarith

end SSDD1Hierarchy

/-! ### 3. Schur-complement stability and $L^\infty$ inverse bound for $S$-$\mathrm{SDD}_1$ -/

section Theorem42

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

private lemma sum_compl_erase_eq_subsetOffDiagRowSum' (A : Matrix ι ι K) (α : Finset ι)
    (t : ↥(αᶜ)) :
    (∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖) = subsetOffDiagRowSum A (αᶜ) t.1 := by
  rw [subsetOffDiagRowSum_def]
  refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
  · intro u hu
    exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1, u.2⟩
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hjt, hjc⟩
    exact ⟨⟨j, hjc⟩, Finset.mem_erase.mpr ⟨fun h ↦ hjt (congrArg Subtype.val h),
      Finset.mem_univ _⟩, rfl⟩

private lemma rowDomMargin_subsetSchur_ge_sub_delta_sum' {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (t : ↥(αᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 - (∑ u : ↥(αᶜ), schurDelta A α t u) ≤
      (subsetSchur A α).rowDomMargin t := by
  rw [rowDomMargin_def, offDiagRowSum_def]
  have hdiag : ‖A t.1 t.1‖ - schurDelta A α t t ≤ ‖subsetSchur A α t t‖ :=
    sub_schurDelta_le_norm_subsetSchur hα t t
  have hoff : (∑ u ∈ Finset.univ.erase t, ‖subsetSchur A α t u‖) ≤
      subsetOffDiagRowSum A (αᶜ) t.1 + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u := by
    rw [← sum_compl_erase_eq_subsetOffDiagRowSum' A α t, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ norm_subsetSchur_le_add_schurDelta hα t u
  have hsplit : schurDelta A α t t + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u =
      ∑ u : ↥(αᶜ), schurDelta A α t u :=
    Finset.add_sum_erase Finset.univ (fun u ↦ schurDelta A α t u) (Finset.mem_univ t)
  linarith

/-- Explicit Schur-complement row dominance margin lower bound for an $S$-$\mathrm{SDD}_1$ matrix:
for every `t : ↥(Sᶜ)`,
`‖A t.1 t.1‖ - R^{\overline{S}}_{t.1}(A) - ∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h`
lies between `ssdd1DomMargin A S t.1` and `(subsetSchur A S).rowDomMargin t`. -/
theorem rowDomMargin_subsetSchur_of_isSSDD1_ge {A : Matrix ι ι K} {S : Finset ι}
    (hA : IsSSDD1 A S) (t : ↥(Sᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (Sᶜ) t.1 -
        ∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h ≤
      (subsetSchur A S).rowDomMargin t ∧
    ssdd1DomMargin A S t.1 ≤
      ‖A t.1 t.1‖ - subsetOffDiagRowSum A (Sᶜ) t.1 -
        ∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h := by
  have hH : (submatrixBlock A S S).IsHMatrix := isHMatrix_submatrixBlock_of_subset_domRowSet hA.2.1
  have hdelta_le : (∑ u : ↥(Sᶜ), schurDelta A S t u) ≤
      ∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h := by
    rw [sum_schurDelta_row_eq]
    have hbij : (∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h) =
        ∑ v : ↥S, ‖A t.1 v.1‖ * (ssdd1RowSum A S v.1 / ‖A v.1 v.1‖) := by
      refine (Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun v _ ↦ ?_).symm
      ring
    rw [hbij]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [ssdd1RowSum_def] using
      comparisonMatrix_submatrixBlock_inv_mulVec_le hA.2.1 (fun _ ↦ le_rfl) v
  have hsum_le_Q :
      (∑ h ∈ S, (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h) ≤ subsetScaledRowSum A S t.1 := by
    rw [subsetScaledRowSum_def]
    have her : S.erase t.1 = S := Finset.erase_eq_of_notMem (Finset.mem_compl.mp t.2)
    rw [her]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hhh_pos : 0 < ‖A h h‖ := norm_diag_pos_of_mem_domRowSet (hA.2.1 hh)
    calc (‖A t.1 h‖ / ‖A h h‖) * ssdd1RowSum A S h
        ≤ (‖A t.1 h‖ / ‖A h h‖) * A.offDiagRowSum h :=
          mul_le_mul_of_nonneg_left (ssdd1RowSum_le_offDiagRowSum_of_isSSDD1 hA h)
            (div_nonneg (norm_nonneg _) hhh_pos.le)
      _ = ‖A t.1 h‖ * (A.offDiagRowSum h / ‖A h h‖) := by ring
  refine ⟨?_, ?_⟩
  · linarith [rowDomMargin_subsetSchur_ge_sub_delta_sum' hH t, hdelta_le]
  · rw [ssdd1DomMargin_def, ssdd1RowSum_def]
    linarith

/-- For an $S$-$\mathrm{SDD}_1$ matrix `A`, the Schur complement `subsetSchur A S` is strictly row
diagonally dominant. -/
theorem isStrictlyRowDiagDominant_subsetSchur_of_isSSDD1 {A : Matrix ι ι K} {S : Finset ι}
    (hA : IsSSDD1 A S) : (subsetSchur A S).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  intro t
  obtain ⟨h1, h2⟩ := rowDomMargin_subsetSchur_of_isSSDD1_ge hA t
  exact (sub_pos.mpr (hA.2.2 t.1)).trans_le (h2.trans h1)

/-- Any finite set of cardinality at least `2` has a nonempty off-diagonal product `S.offDiag`. -/
theorem offDiag_nonempty_of_two_le_card {α : Type*} {S : Finset α} (hS : 2 ≤ S.card) :
    S.offDiag.Nonempty := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hS)
  exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩⟩

end Theorem42

section SSDD1PhiDefs

variable {ι K : Type*} [DecidableEq ι] [Norm K]

/-- The principal-block inverse parameter $\phi_S$ for an $S$-$\mathrm{SDD}_1$ matrix with
`2 ≤ S.card`. -/
noncomputable def ssdd1Phi (A : Matrix ι ι K) (S : Finset ι) (hS : 2 ≤ S.card) : ℝ :=
  S.offDiag.sup' (offDiag_nonempty_of_two_le_card hS) fun p ↦
    (‖A p.2 p.2‖ + subsetOffDiagRowSum A S p.1) /
      (‖A p.1 p.1‖ * ‖A p.2 p.2‖ - subsetOffDiagRowSum A S p.1 * subsetOffDiagRowSum A S p.2)

/-- Definitional expansion of `ssdd1Phi`. -/
theorem ssdd1Phi_def (A : Matrix ι ι K) (S : Finset ι) (hS : 2 ≤ S.card) :
    ssdd1Phi A S hS =
      S.offDiag.sup' (offDiag_nonempty_of_two_le_card hS) fun p ↦
        (‖A p.2 p.2‖ + subsetOffDiagRowSum A S p.1) /
          (‖A p.1 p.1‖ * ‖A p.2 p.2‖ - subsetOffDiagRowSum A S p.1 * subsetOffDiagRowSum A S p.2) :=
  rfl

end SSDD1PhiDefs

section SSDD1PsiDefs

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Norm K]

/-- The Schur-complement inverse parameter $\psi_S$ for an $S$-$\mathrm{SDD}_1$ matrix with
`2 ≤ S.card`. -/
noncomputable def ssdd1Psi (A : Matrix ι ι K) (S : Finset ι) (hS : 2 ≤ S.card) : ℝ :=
  if hc : (Sᶜ).Nonempty then
    (Sᶜ).sup' hc fun i ↦
      (1 + ssdd1Phi A S hS * subsetOffDiagRowSum A S i) /
        (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
          ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)
  else 0

/-- Definitional expansion of `ssdd1Psi`. -/
theorem ssdd1Psi_def (A : Matrix ι ι K) (S : Finset ι) (hS : 2 ≤ S.card) :
    ssdd1Psi A S hS =
      if hc : (Sᶜ).Nonempty then
        (Sᶜ).sup' hc fun i ↦
          (1 + ssdd1Phi A S hS * subsetOffDiagRowSum A S i) /
            (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
              ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)
      else 0 := rfl

end SSDD1PsiDefs

section Theorem42Bound

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- General $S$-$\mathrm{SDD}_1$ $L^\infty$ inverse bound parameterized by an upper bound `φ` on
`‖((submatrixBlock A S S).comparisonMatrix)⁻¹‖`. -/
theorem linfty_opNorm_inv_le_of_isSSDD1_of_bound {A : Matrix ι ι K} {S : Finset ι}
    (hA : IsSSDD1 A S) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ : open scoped Matrix.Norms.Operator in
      ‖((submatrixBlock A S S).comparisonMatrix)⁻¹‖ ≤ φ) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤
      (1 + S.sup' hA.1 fun i ↦ ssdd1RowSum A S i / ‖A i i‖) *
        max φ
          (if hc : (Sᶜ).Nonempty then
            (Sᶜ).sup' hc fun i ↦
              (1 + φ * subsetOffDiagRowSum A S i) /
                (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
                  ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)
          else 0) := by
  open scoped Matrix.Norms.Operator in
  have hH_full : A.IsHMatrix := isHMatrix_of_isSSDD1 hA
  have hS_sdd : (submatrixBlock A S S).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_submatrixBlock_of_subset_domRowSet hA.2.1
  have hS_H : (submatrixBlock A S S).IsHMatrix := hS_sdd.isHMatrix
  have hsplit := linfty_opNorm_inv_le_of_subsetSchur_nonempty hA.1 hS_H.isUnit hH_full.isUnit
  have hY : 1 + ‖(submatrixBlock A S S)⁻¹ * submatrixBlock A S Sᶜ‖ ≤
      1 + S.sup' hA.1 fun i ↦ ssdd1RowSum A S i / ‖A i i‖ := by
    gcongr
    refine (linfty_opNorm_submatrixBlock_inv_mul_compl_le hH_full hA.1).trans ?_
    refine (Finset.sup'_le_iff _ _).mpr fun w _ ↦ ?_
    have hw_le : (((submatrixBlock A S S).comparisonMatrix)⁻¹ *ᵥ
        fun u : ↥S ↦ subsetOffDiagRowSum A (Sᶜ) u.1) w ≤
        ssdd1RowSum A S w.1 / ‖A w.1 w.1‖ := by
      simpa [ssdd1RowSum_def] using
        comparisonMatrix_submatrixBlock_inv_mulVec_le hA.2.1 (fun _ ↦ le_rfl) w
    exact hw_le.trans (Finset.le_sup' (fun i ↦ ssdd1RowSum A S i / ‖A i i‖) w.2)
  have hblock1 : ‖(submatrixBlock A S S)⁻¹‖ ≤ φ :=
    (linfty_opNorm_le_of_norm_le hS_H.norm_inv_apply_le).trans hφ
  let ψ : ℝ := if hc : (Sᶜ).Nonempty then
    (Sᶜ).sup' hc fun i ↦
      (1 + φ * subsetOffDiagRowSum A S i) /
        (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
          ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)
  else 0
  have hψ0 : 0 ≤ ψ := by
    dsimp only [ψ]
    split_ifs with hc
    · obtain ⟨i₀, hi₀⟩ := hc
      obtain ⟨_, hmargin⟩ := rowDomMargin_subsetSchur_of_isSSDD1_ge hA ⟨i₀, hi₀⟩
      have hdenom_pos : 0 < ‖A i₀ i₀‖ - subsetOffDiagRowSum A (Sᶜ) i₀ -
          ∑ j ∈ S, (‖A i₀ j‖ / ‖A j j‖) * ssdd1RowSum A S j :=
        (sub_pos.mpr (hA.2.2 i₀)).trans_le hmargin
      have hnum_nn : 0 ≤ 1 + φ * subsetOffDiagRowSum A S i₀ :=
        add_nonneg zero_le_one (mul_nonneg hφ0 (subsetOffDiagRowSum_nonneg A S i₀))
      exact (div_nonneg hnum_nn hdenom_pos.le).trans
        (Finset.le_sup' (f := fun i ↦ (1 + φ * subsetOffDiagRowSum A S i) /
          (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
            ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)) hi₀)
    · exact le_rfl
  let B : Matrix ↥(Sᶜ) (↥S ⊕ ↥(Sᶜ)) K :=
    fromCols (-submatrixBlock A Sᶜ S * (submatrixBlock A S S)⁻¹) (1 : Matrix ↥(Sᶜ) ↥(Sᶜ) K)
  have hblock2 : ‖(subsetSchur A S)⁻¹ * B‖ ≤ ψ := by
    refine linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant_of_le
      (isStrictlyRowDiagDominant_subsetSchur_of_isSSDD1 hA) B hψ0 fun t ↦ ?_
    obtain ⟨hschur_ge, hmargin_le⟩ := rowDomMargin_subsetSchur_of_isSSDD1_ge hA t
    let denom : ℝ := ‖A t.1 t.1‖ - subsetOffDiagRowSum A (Sᶜ) t.1 -
      ∑ j ∈ S, (‖A t.1 j‖ / ‖A j j‖) * ssdd1RowSum A S j
    have hdenom_pos : 0 < denom := (sub_pos.mpr (hA.2.2 t.1)).trans_le hmargin_le
    have hnum_nn : 0 ≤ 1 + φ * subsetOffDiagRowSum A S t.1 :=
      add_nonneg zero_le_one (mul_nonneg hφ0 (subsetOffDiagRowSum_nonneg A S t.1))
    have h1 : (∑ j : ↥S ⊕ ↥(Sᶜ), ‖B t j‖) / (subsetSchur A S).rowDomMargin t ≤
        (1 + φ * subsetOffDiagRowSum A S t.1) / (subsetSchur A S).rowDomMargin t :=
      div_le_div_of_nonneg_right (rowNormSum_fromCols_neg_mul_inv_one_le hS_sdd hφ t)
        (hdenom_pos.trans_le hschur_ge).le
    have h2 : (1 + φ * subsetOffDiagRowSum A S t.1) / (subsetSchur A S).rowDomMargin t ≤
        (1 + φ * subsetOffDiagRowSum A S t.1) / denom :=
      div_le_div_of_nonneg_left hnum_nn hdenom_pos hschur_ge
    have hc : (Sᶜ).Nonempty := ⟨t.1, t.2⟩
    have h3 : (1 + φ * subsetOffDiagRowSum A S t.1) / denom ≤ ψ := by
      dsimp only [ψ]
      rw [dite_eq_left hc]
      exact Finset.le_sup' (fun i ↦ (1 + φ * subsetOffDiagRowSum A S i) /
        (‖A i i‖ - subsetOffDiagRowSum A (Sᶜ) i -
          ∑ j ∈ S, (‖A i j‖ / ‖A j j‖) * ssdd1RowSum A S j)) t.2
    exact h1.trans (h2.trans h3)
  have hY0 : 0 ≤ 1 + ‖(submatrixBlock A S S)⁻¹ * submatrixBlock A S Sᶜ‖ := by
    linarith [norm_nonneg ((submatrixBlock A S S)⁻¹ * submatrixBlock A S Sᶜ)]
  have hmax0 : 0 ≤ max ‖(submatrixBlock A S S)⁻¹‖ ‖(subsetSchur A S)⁻¹ * B‖ :=
    le_max_of_le_left (norm_nonneg _)
  exact hsplit.trans (mul_le_mul hY (max_le_max hblock1 hblock2) hmax0
    (hY0.trans hY))

/-- **$L^\infty$ inverse upper bound for $S$-$\mathrm{SDD}_1$ matrices**: if `A` is an
$S$-$\mathrm{SDD}_1$ matrix with `2 ≤ S.card`, then
`‖A⁻¹‖ ≤ (1 + max_{i ∈ S} (ssdd1RowSum A S i / ‖A i i‖)) * max (ssdd1Phi A S hS) (ssdd1Psi A S hS)`.
-/
theorem linfty_opNorm_inv_le_of_isSSDD1 {A : Matrix ι ι K} {S : Finset ι} (hA : IsSSDD1 A S)
    (hS : 2 ≤ S.card) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤
      (1 + S.sup' hA.1 fun i ↦ ssdd1RowSum A S i / ‖A i i‖) *
        max (ssdd1Phi A S hS) (ssdd1Psi A S hS) := by
  open scoped Matrix.Norms.Operator in
  have hS_sdd : (submatrixBlock A S S).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_submatrixBlock_of_subset_domRowSet hA.2.1
  have hcomp_sdd : ((submatrixBlock A S S).comparisonMatrix).IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_comparisonMatrix_iff.mpr hS_sdd
  have hcard_lt : 1 < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact Nat.lt_of_lt_of_le Nat.one_lt_two hS
  have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp hcard_lt
  have hcomp_inv_le : ‖((submatrixBlock A S S).comparisonMatrix)⁻¹‖ ≤ ssdd1Phi A S hS := by
    refine (linfty_opNorm_inv_le_of_isStrictlyRowDiagDominant hcomp_sdd).trans ?_
    refine (Finset.sup'_le_iff _ _).mpr fun p hp ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hmem : (p.1.1, p.2.1) ∈ S.offDiag :=
      Finset.mem_offDiag.mpr ⟨p.1.2, p.2.2, Subtype.coe_ne_coe.mpr hp_ne⟩
    have hd1 : ‖(submatrixBlock A S S).comparisonMatrix p.1 p.1‖ = ‖A p.1.1 p.1.1‖ := by
      simp
    have hd2 : ‖(submatrixBlock A S S).comparisonMatrix p.2 p.2‖ = ‖A p.2.1 p.2.1‖ := by
      simp
    have hr1 : (submatrixBlock A S S).comparisonMatrix.offDiagRowSum p.1 =
        subsetOffDiagRowSum A S p.1.1 := by
      rw [offDiagRowSum_comparisonMatrix, offDiagRowSum_submatrixBlock]
    have hr2 : (submatrixBlock A S S).comparisonMatrix.offDiagRowSum p.2 =
        subsetOffDiagRowSum A S p.2.1 := by
      rw [offDiagRowSum_comparisonMatrix, offDiagRowSum_submatrixBlock]
    rw [hd1, hd2, hr1, hr2]
    exact Finset.le_sup' (fun q : ι × ι ↦
      (‖A q.2 q.2‖ + subsetOffDiagRowSum A S q.1) /
        (‖A q.1 q.1‖ * ‖A q.2 q.2‖ - subsetOffDiagRowSum A S q.1 * subsetOffDiagRowSum A S q.2))
      hmem
  have hφ0 : 0 ≤ ssdd1Phi A S hS := (norm_nonneg _).trans hcomp_inv_le
  simpa [ssdd1Psi_def] using linfty_opNorm_inv_le_of_isSSDD1_of_bound hA hφ0 hcomp_inv_le

end Theorem42Bound

/-! ### 4. $L^\infty$ inverse bound for $\mathrm{SDD}_1$ matrices and singleton-$N_2$ case -/

section Theorem41AndRemark4

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- The dominant-block inverse parameter $\phi$ for an $\mathrm{SDD}_1$ matrix with
`2 ≤ (domRowSet A).card`. -/
noncomputable def sdd1Phi [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) : ℝ :=
  (domRowSet A).offDiag.sup' (offDiag_nonempty_of_two_le_card hN2) fun p ↦
    (‖A p.2 p.2‖ + subsetOffDiagRowSum A (domRowSet A) p.1) /
      (‖A p.1 p.1‖ * ‖A p.2 p.2‖ -
        subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2)

/-- Definitional expansion of `sdd1Phi`. -/
theorem sdd1Phi_def [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) :
    sdd1Phi A hN2 =
      (domRowSet A).offDiag.sup' (offDiag_nonempty_of_two_le_card hN2) fun p ↦
        (‖A p.2 p.2‖ + subsetOffDiagRowSum A (domRowSet A) p.1) /
          (‖A p.1 p.1‖ * ‖A p.2 p.2‖ -
            subsetOffDiagRowSum A (domRowSet A) p.1 * subsetOffDiagRowSum A (domRowSet A) p.2) :=
  rfl

/-- The Schur-complement inverse parameter $\psi$ for an $\mathrm{SDD}_1$ matrix with
`2 ≤ (domRowSet A).card`. -/
noncomputable def sdd1Psi [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) : ℝ :=
  if hc : (nondomRowSet A).Nonempty then
    (nondomRowSet A).sup' hc fun i ↦
      (1 + sdd1Phi A hN2 * subsetOffDiagRowSum A (domRowSet A) i) /
        (‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
          ∑ j ∈ domRowSet A, (‖A i j‖ / ‖A j j‖) * sdd1RowSum A j)
  else 0

/-- Definitional expansion of `sdd1Psi`. -/
theorem sdd1Psi_def [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) :
    sdd1Psi A hN2 =
      if hc : (nondomRowSet A).Nonempty then
        (nondomRowSet A).sup' hc fun i ↦
          (1 + sdd1Phi A hN2 * subsetOffDiagRowSum A (domRowSet A) i) /
            (‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
              ∑ j ∈ domRowSet A, (‖A i j‖ / ‖A j j‖) * sdd1RowSum A j)
      else 0 := rfl

private theorem ssdd1Phi_domRowSet_eq [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) :
    ssdd1Phi A (domRowSet A) hN2 = sdd1Phi A hN2 := rfl

private theorem ssdd1Psi_domRowSet_eq [Norm K] (A : Matrix ι ι K) (hN2 : 2 ≤ (domRowSet A).card) :
    ssdd1Psi A (domRowSet A) hN2 = sdd1Psi A hN2 := by
  simp [ssdd1Psi_def, sdd1Psi_def, ssdd1Phi_domRowSet_eq]

/-- **$L^\infty$ inverse upper bound for $\mathrm{SDD}_1$ matrices**: if `A` is an
$\mathrm{SDD}_1$ matrix with `2 ≤ (domRowSet A).card`, then
`‖A⁻¹‖ ≤ (1 + max_{i ∈ N_2} (sdd1RowSum A i / ‖A i i‖)) * max (sdd1Phi A hN2) (sdd1Psi A hN2)`. -/
theorem linfty_opNorm_inv_le_of_isSDD1 [NormedField K] {A : Matrix ι ι K} (hA : IsSDD1 A)
    (hN2 : 2 ≤ (domRowSet A).card) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤
      (1 + (domRowSet A).sup'
          (Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2)))
          (fun i ↦ sdd1RowSum A i / ‖A i i‖)) *
        max (sdd1Phi A hN2) (sdd1Psi A hN2) := by
  have hne : (domRowSet A).Nonempty :=
    Finset.card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hN2))
  have hSSDD1 : IsSSDD1 A (domRowSet A) := (isSSDD1_domRowSet_iff hne).mpr hA
  simpa [ssdd1RowSum_domRowSet, ssdd1Phi_domRowSet_eq, ssdd1Psi_domRowSet_eq] using
    linfty_opNorm_inv_le_of_isSSDD1 hSSDD1 hN2

/-- The Schur-complement inverse parameter $\psi$ when `domRowSet A = {i₀}` is a singleton. -/
noncomputable def sdd1SingletonPsi [Norm K] (A : Matrix ι ι K) (i₀ : ι) : ℝ :=
  if hc : (nondomRowSet A).Nonempty then
    (nondomRowSet A).sup' hc fun i ↦
      (1 + ‖A i₀ i₀‖⁻¹ * subsetOffDiagRowSum A {i₀} i) /
        (‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
          (‖A i i₀‖ / ‖A i₀ i₀‖) * sdd1RowSum A i₀)
  else 0

/-- Definitional expansion of `sdd1SingletonPsi`. -/
theorem sdd1SingletonPsi_def [Norm K] (A : Matrix ι ι K) (i₀ : ι) :
    sdd1SingletonPsi A i₀ =
      if hc : (nondomRowSet A).Nonempty then
        (nondomRowSet A).sup' hc fun i ↦
          (1 + ‖A i₀ i₀‖⁻¹ * subsetOffDiagRowSum A {i₀} i) /
            (‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
              (‖A i i₀‖ / ‖A i₀ i₀‖) * sdd1RowSum A i₀)
      else 0 := rfl

omit [Fintype ι] in
private lemma linfty_opNorm_comparisonMatrix_singleton_inv [NormedField K] (A : Matrix ι ι K)
    {i₀ : ι} (hpos : 0 < ‖A i₀ i₀‖) :
    open scoped Matrix.Norms.Operator in
    ‖((submatrixBlock A {i₀} {i₀}).comparisonMatrix)⁻¹‖ ≤ ‖A i₀ i₀‖⁻¹ := by
  open scoped Matrix.Norms.Operator in
  let C : Matrix ↥({i₀} : Finset ι) ↥({i₀} : Finset ι) ℝ :=
    (submatrixBlock A {i₀} {i₀}).comparisonMatrix
  let Cinv : Matrix ↥({i₀} : Finset ι) ↥({i₀} : Finset ι) ℝ := Matrix.of fun _ _ ↦ ‖A i₀ i₀‖⁻¹
  have hsub : Subsingleton ↥({i₀} : Finset ι) :=
    ⟨fun x y ↦ Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
  let u₀ : ↥({i₀} : Finset ι) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hmul : C * Cinv = 1 := by
    ext x y
    rw [Subsingleton.elim x u₀, Subsingleton.elim y u₀, Matrix.mul_apply,
      Finset.sum_eq_single u₀ (fun z _ hz ↦ absurd (Subsingleton.elim z u₀) hz)
        (fun h ↦ absurd (Finset.mem_univ u₀) h), one_apply_eq]
    dsimp only [C, Cinv, u₀]
    simp only [comparisonMatrix_apply_self, submatrixBlock_apply, of_apply]
    exact mul_inv_cancel₀ hpos.ne'
  rw [inv_eq_right_inv hmul, linfty_opNorm_def]
  have hsup : (Finset.univ : Finset ↥({i₀} : Finset ι)).sup (fun x ↦ ∑ y, ‖Cinv x y‖₊) ≤
      ⟨‖A i₀ i₀‖⁻¹, inv_nonneg.mpr hpos.le⟩ := by
    refine Finset.sup_le fun x _ ↦ Subtype.coe_le_coe.mp ?_
    have hsum_eq : ((∑ y, ‖Cinv x y‖₊ : ℝ≥0) : ℝ) = ∑ y, ‖Cinv x y‖ :=
      coe_nnnorm_sum_eq_sum_norm (fun y ↦ Cinv x y)
    refine hsum_eq.trans_le ?_
    rw [Finset.sum_eq_single u₀ (fun z _ hz ↦ absurd (Subsingleton.elim z u₀) hz)
      (fun h ↦ absurd (Finset.mem_univ u₀) h)]
    change ‖‖A i₀ i₀‖⁻¹‖ ≤ ‖A i₀ i₀‖⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact_mod_cast hsup

/-- **Singleton-$N_2$ specialization of the $L^\infty$ inverse upper bound**: if `A` is an
$\mathrm{SDD}_1$ matrix with `domRowSet A = {i₀}`, then replacing `sdd1Phi` by `‖A i₀ i₀‖⁻¹`
yields `‖A⁻¹‖ ≤ (1 + sdd1RowSum A i₀ / ‖A i₀ i₀‖) * max ‖A i₀ i₀‖⁻¹ (sdd1SingletonPsi A i₀)`. -/
theorem linfty_opNorm_inv_le_of_isSDD1_card_domRowSet_eq_one [NormedField K] {A : Matrix ι ι K}
    (hA : IsSDD1 A) {i₀ : ι} (hN2 : domRowSet A = {i₀}) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤ (1 + sdd1RowSum A i₀ / ‖A i₀ i₀‖) * max ‖A i₀ i₀‖⁻¹ (sdd1SingletonPsi A i₀) := by
  have hSSDD1 : IsSSDD1 A {i₀} := by
    rw [← hN2]
    exact (isSSDD1_domRowSet_iff (hN2 ▸ Finset.singleton_nonempty i₀)).mpr hA
  have hpos : 0 < ‖A i₀ i₀‖ := norm_diag_pos_of_isSDD1 hA i₀
  have hcomp_le := linfty_opNorm_comparisonMatrix_singleton_inv A hpos
  have hb := linfty_opNorm_inv_le_of_isSSDD1_of_bound hSSDD1 (inv_nonneg.mpr hpos.le) hcomp_le
  have hrow_eq : ∀ i, ssdd1RowSum A {i₀} i = sdd1RowSum A i := fun i ↦ by
    rw [← hN2, ssdd1RowSum_domRowSet]
  have hcompl_eq : ({i₀} : Finset ι)ᶜ = nondomRowSet A := by
    rw [← hN2, compl_domRowSet]
  simpa [hrow_eq, hcompl_eq, sdd1SingletonPsi_def] using hb

end Theorem41AndRemark4

/-! ### 5. Chen–Li–Liu–Wang parameterized $L^\infty$ inverse bound -/

section ChenLiLiuWangBound

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-dominant row auxiliary quantity $H_i$ in the parameterized $\mathrm{SDD}_1$ $L^\infty$
inverse upper bound of Chen, Li, Liu, and Wang. -/
noncomputable def chenLiLiuWangH [Norm K] (A : Matrix ι ι K) (ε : ℝ) (i : ι) : ℝ :=
  ‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
    ∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖ + ε)

/-- Definitional expansion of `chenLiLiuWangH`. -/
theorem chenLiLiuWangH_def [Norm K] (A : Matrix ι ι K) (ε : ℝ) (i : ι) :
    chenLiLiuWangH A ε i =
      ‖A i i‖ - subsetOffDiagRowSum A (nondomRowSet A) i -
        ∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖ + ε) := rfl

/-- Dominant row auxiliary quantity $Q_i$ in the parameterized $\mathrm{SDD}_1$ $L^\infty$
inverse upper bound of Chen, Li, Liu, and Wang. -/
noncomputable def chenLiLiuWangQ [Norm K] (A : Matrix ι ι K) (ε : ℝ) (i : ι) : ℝ :=
  ε * (‖A i i‖ - subsetOffDiagRowSum A (domRowSet A) i) +
    ∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * ((A.offDiagRowSum j - sdd1RowSum A j) / ‖A j j‖)

/-- Definitional expansion of `chenLiLiuWangQ`. -/
theorem chenLiLiuWangQ_def [Norm K] (A : Matrix ι ι K) (ε : ℝ) (i : ι) :
    chenLiLiuWangQ A ε i =
      ε * (‖A i i‖ - subsetOffDiagRowSum A (domRowSet A) i) +
        ∑ j ∈ (domRowSet A).erase i,
          ‖A i j‖ * ((A.offDiagRowSum j - sdd1RowSum A j) / ‖A j j‖) := rfl

/-- Parameterized $L^\infty$ inverse upper bound of Chen, Li, Liu, and Wang for an
$\mathrm{SDD}_1$ matrix with nonempty `nondomRowSet` and `domRowSet`. -/
noncomputable def chenLiLiuWangBound [Norm K] (A : Matrix ι ι K)
    (hN1 : (nondomRowSet A).Nonempty) (hN2 : (domRowSet A).Nonempty) (ε : ℝ) : ℝ :=
  max 1 ((domRowSet A).sup' hN2 fun i ↦ sdd1RowSum A i / ‖A i i‖ + ε) /
    min ((nondomRowSet A).inf' hN1 fun i ↦ chenLiLiuWangH A ε i)
      ((domRowSet A).inf' hN2 fun i ↦ chenLiLiuWangQ A ε i)

/-- Definitional expansion of `chenLiLiuWangBound`. -/
theorem chenLiLiuWangBound_def [Norm K] (A : Matrix ι ι K)
    (hN1 : (nondomRowSet A).Nonempty) (hN2 : (domRowSet A).Nonempty) (ε : ℝ) :
    chenLiLiuWangBound A hN1 hN2 ε =
      max 1 ((domRowSet A).sup' hN2 fun i ↦ sdd1RowSum A i / ‖A i i‖ + ε) /
        min ((nondomRowSet A).inf' hN1 fun i ↦ chenLiLiuWangH A ε i)
          ((domRowSet A).inf' hN2 fun i ↦ chenLiLiuWangQ A ε i) := rfl

private lemma comparisonMatrix_mulVec_apply' [SeminormedAddCommGroup K] (A : Matrix ι ι K)
    (w : ι → ℝ) (i : ι) :
    (A.comparisonMatrix *ᵥ w) i =
      ‖A i i‖ * w i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ A.comparisonMatrix i j * w j) (Finset.mem_univ i)).symm
  have herase : (∑ j ∈ Finset.univ.erase i, A.comparisonMatrix i j * w j) =
      -∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [comparisonMatrix_apply_ne A (Finset.mem_erase.mp hj).1.symm, neg_mul]
  change ∑ j, A.comparisonMatrix i j * w j = _
  rw [hsplit, comparisonMatrix_apply_self, herase, sub_eq_add_neg]

private lemma sdd1DomMargin_sub_le_chenLiLiuWangH [SeminormedAddCommGroup K]
    (A : Matrix ι ι K) (ε : ℝ) (i : ι) :
    sdd1DomMargin A i - ε * subsetOffDiagRowSum A (domRowSet A) i ≤ chenLiLiuWangH A ε i := by
  rw [chenLiLiuWangH_def, sdd1DomMargin_def, sdd1RowSum_def]
  have hsplit : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖ + ε)) =
      (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖)) +
        ε * subsetOffDiagRowSum A (domRowSet A) i := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, subsetOffDiagRowSum_def, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hle : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖)) ≤
      subsetScaledRowSum A (domRowSet A) i := by
    rw [subsetScaledRowSum_def]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (sdd1RowSum_le_offDiagRowSum A j) (norm_nonneg _)
  linarith

private lemma chenLiLiuWangQ_pos [SeminormedAddCommGroup K] {A : Matrix ι ι K} {ε : ℝ}
    (hε : 0 < ε) {i : ι} (hi : i ∈ domRowSet A) : 0 < chenLiLiuWangQ A ε i := by
  rw [chenLiLiuWangQ_def]
  have hmargin : 0 < ‖A i i‖ - subsetOffDiagRowSum A (domRowSet A) i :=
    sub_pos.mpr ((subsetOffDiagRowSum_le_offDiagRowSum A (domRowSet A) i).trans_lt
      (mem_domRowSet.mp hi))
  have hsum : 0 ≤ ∑ j ∈ (domRowSet A).erase i,
      ‖A i j‖ * ((A.offDiagRowSum j - sdd1RowSum A j) / ‖A j j‖) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _)
      (div_nonneg (sub_nonneg.mpr (sdd1RowSum_le_offDiagRowSum A j)) (norm_nonneg _))
  exact add_pos_of_pos_of_nonneg (mul_pos hε hmargin) hsum

private lemma comparisonMatrix_mulVec_chenLiLiuWangWeight [SeminormedAddCommGroup K]
    (A : Matrix ι ι K) (ε : ℝ) (i : ι) :
    (A.comparisonMatrix *ᵥ fun j ↦
        if j ∈ nondomRowSet A then 1 else sdd1RowSum A j / ‖A j j‖ + ε) i =
      if i ∈ nondomRowSet A then chenLiLiuWangH A ε i else chenLiLiuWangQ A ε i := by
  let w : ι → ℝ := fun j ↦ if j ∈ nondomRowSet A then 1 else sdd1RowSum A j / ‖A j j‖ + ε
  change (A.comparisonMatrix *ᵥ w) i = _
  rw [comparisonMatrix_mulVec_apply']
  have huniv : Finset.univ.erase i = (nondomRowSet A).erase i ∪ (domRowSet A).erase i := by
    rw [← Finset.erase_union_distrib, nondomRowSet_union_domRowSet]
  have hdisj : Disjoint ((nondomRowSet A).erase i) ((domRowSet A).erase i) :=
    (disjoint_nondomRowSet_domRowSet A).mono (Finset.erase_subset i _) (Finset.erase_subset i _)
  have hsum1 : (∑ j ∈ (nondomRowSet A).erase i, ‖A i j‖ * w j) =
      subsetOffDiagRowSum A (nondomRowSet A) i := by
    rw [subsetOffDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [w]
    rw [ite_eq_left (Finset.mem_erase.mp hj).2, mul_one]
  have hsum2 : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * w j) =
      ∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖ + ε) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_not : j ∉ nondomRowSet A :=
      Finset.disjoint_left.mp (disjoint_domRowSet_nondomRowSet A) (Finset.mem_of_mem_erase hj)
    dsimp only [w]
    rw [ite_eq_right hj_not]
  rw [huniv, Finset.sum_union hdisj, hsum1, hsum2]
  split_ifs with hi
  · dsimp only [w]
    rw [ite_eq_left hi, mul_one, chenLiLiuWangH_def]
    ring
  · have hi_dom : i ∈ domRowSet A := notMem_nondomRowSet_iff.mp hi
    have hpos : 0 < ‖A i i‖ := norm_diag_pos_of_mem_domRowSet hi_dom
    have hdiag : ‖A i i‖ * w i =
        subsetOffDiagRowSum A (nondomRowSet A) i + subsetScaledRowSum A (domRowSet A) i +
          ε * ‖A i i‖ := by
      dsimp only [w]
      rw [ite_eq_right hi, mul_add, mul_div_cancel₀ _ hpos.ne', sdd1RowSum_def, mul_comm]
    have hdiff : subsetScaledRowSum A (domRowSet A) i -
        (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * (sdd1RowSum A j / ‖A j j‖ + ε)) =
        (∑ j ∈ (domRowSet A).erase i,
          ‖A i j‖ * ((A.offDiagRowSum j - sdd1RowSum A j) / ‖A j j‖)) -
          ε * subsetOffDiagRowSum A (domRowSet A) i := by
      rw [subsetScaledRowSum_def, subsetOffDiagRowSum_def, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag, chenLiLiuWangQ_def]
    linarith

/-- **Chen–Li–Liu–Wang $L^\infty$ inverse upper bound for $\mathrm{SDD}_1$ matrices**: for any
$\mathrm{SDD}_1$ matrix `A` with `(nondomRowSet A).Nonempty` and any parameter `ε > 0` satisfying
`ε * subsetOffDiagRowSum A (domRowSet A) i < sdd1DomMargin A i` for all `i`, one has
`‖A⁻¹‖ ≤ chenLiLiuWangBound A hN1 hN2 ε`. -/
theorem linfty_opNorm_inv_le_chenLiLiuWang [NormedField K] {A : Matrix ι ι K} (hA : IsSDD1 A)
    (hN1 : (nondomRowSet A).Nonempty) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ∀ i : ι, ε * subsetOffDiagRowSum A (domRowSet A) i < sdd1DomMargin A i) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤
      chenLiLiuWangBound A hN1
        (have : Nonempty ι := ⟨hN1.choose⟩; domRowSet_nonempty_of_isSDD1 hA) ε := by
  open scoped Matrix.Norms.Operator in
  let hN2 : (domRowSet A).Nonempty :=
    (have : Nonempty ι := ⟨hN1.choose⟩; domRowSet_nonempty_of_isSDD1 hA)
  have hH : A.IsHMatrix := isHMatrix_of_isSDD1 hA
  let w : ι → ℝ := fun i ↦ if i ∈ nondomRowSet A then 1 else sdd1RowSum A i / ‖A i i‖ + ε
  let m : ℝ := min ((nondomRowSet A).inf' hN1 fun i ↦ chenLiLiuWangH A ε i)
    ((domRowSet A).inf' hN2 fun i ↦ chenLiLiuWangQ A ε i)
  let Mx : ℝ := max 1 ((domRowSet A).sup' hN2 fun i ↦ sdd1RowSum A i / ‖A i i‖ + ε)
  have hm_pos : 0 < m :=
    lt_min
      ((Finset.lt_inf'_iff hN1).mpr fun i _ ↦
        (sub_pos.mpr (hε_lt i)).trans_le (sdd1DomMargin_sub_le_chenLiLiuWangH A ε i))
      ((Finset.lt_inf'_iff hN2).mpr fun i hi ↦ chenLiLiuWangQ_pos hε_pos hi)
  have hm_le : ∀ i : ι, m ≤ (A.comparisonMatrix *ᵥ w) i := fun i ↦ by
    rw [comparisonMatrix_mulVec_chenLiLiuWangWeight]
    split_ifs with hi
    · exact (min_le_left _ _).trans (Finset.inf'_le _ hi)
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (notMem_nondomRowSet_iff.mp hi))
  have h1_le : (fun _ : ι ↦ (1 : ℝ)) ≤ A.comparisonMatrix *ᵥ (m⁻¹ • w) := fun i ↦ by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, one_le_div hm_pos]
    exact hm_le i
  have hinv_le : ((A.comparisonMatrix)⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) ≤ m⁻¹ • w :=
    inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hH.isNonsingularMMatrix h1_le
  have hw_le : ∀ i : ι, w i ≤ Mx := fun i ↦ by
    dsimp only [w, Mx]
    split_ifs with hi
    · exact le_max_left _ _
    · exact (Finset.le_sup' (fun j ↦ sdd1RowSum A j / ‖A j j‖ + ε)
        (notMem_nondomRowSet_iff.mp hi)).trans (le_max_right _ _)
  have hbound_nn : 0 ≤ Mx / m := div_nonneg (zero_le_one.trans (le_max_left _ _)) hm_pos.le
  calc ‖A⁻¹‖
      ≤ ‖(A.comparisonMatrix)⁻¹‖ := linfty_opNorm_le_of_norm_le hH.norm_inv_apply_le
    _ = ‖(A.comparisonMatrix)⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)‖ :=
        linfty_opNorm_eq_norm_mulVec_one_of_isEntrywiseNonneg
          hH.isNonsingularMMatrix.inv_isEntrywiseNonneg
    _ ≤ Mx / m := by
        refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun i ↦ ?_
        have hnn : 0 ≤ ((A.comparisonMatrix)⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) i :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hH.isNonsingularMMatrix.inv_isEntrywiseNonneg i j) zero_le_one
        rw [Real.norm_of_nonneg hnn]
        calc ((A.comparisonMatrix)⁻¹ *ᵥ fun _ : ι ↦ (1 : ℝ)) i
            ≤ (m⁻¹ • w) i := hinv_le i
          _ = w i / m := by rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
          _ ≤ Mx / m := div_le_div_of_nonneg_right (hw_le i) hm_pos.le
    _ = chenLiLiuWangBound A hN1 hN2 ε := rfl

/-- Quotient-threshold form of `linfty_opNorm_inv_le_chenLiLiuWang`: when every row has positive
dominant off-diagonal row sum `0 < subsetOffDiagRowSum A (domRowSet A) i` and
`0 < ε < min_i (sdd1DomMargin A i / subsetOffDiagRowSum A (domRowSet A) i)`, one has
`‖A⁻¹‖ ≤ chenLiLiuWangBound A hN1 hN2 ε`. -/
theorem linfty_opNorm_inv_le_chenLiLiuWang_of_lt_inf [NormedField K] {A : Matrix ι ι K}
    (hA : IsSDD1 A) (hN1 : (nondomRowSet A).Nonempty)
    (hR_pos : ∀ i : ι, 0 < subsetOffDiagRowSum A (domRowSet A) i) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < Finset.univ.inf' ⟨hN1.choose, Finset.mem_univ _⟩
      fun i ↦ sdd1DomMargin A i / subsetOffDiagRowSum A (domRowSet A) i) :
    open scoped Matrix.Norms.Operator in
    ‖A⁻¹‖ ≤
      chenLiLiuWangBound A hN1
        (have : Nonempty ι := ⟨hN1.choose⟩; domRowSet_nonempty_of_isSDD1 hA) ε :=
  linfty_opNorm_inv_le_chenLiLiuWang hA hN1 hε_pos fun i ↦
    (lt_div_iff₀ (hR_pos i)).mp (hε_lt.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))

end ChenLiLiuWangBound

/-! ### 6. Numerical comparison of $\mathrm{SDD}_1$ $L^\infty$ inverse bounds -/

section NumericalComparison

/-- An $8 \times 8$ real $\mathrm{SDD}_1$ benchmark matrix comparing the Schur-complement
$L^\infty$ inverse bound with the parameterized Chen–Li–Liu–Wang bound. -/
noncomputable def example3Matrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![4506 / 10000, 901 / 10000, 451 / 10000, 472 / 10000,
          912 / 10000, 901 / 10000, 421 / 10000, 1352 / 10000],
      ![901 / 10000, 5407 / 10000, 1352 / 10000, 451 / 10000,
          901 / 10000, 4506 / 10000, 471 / 10000, 1357 / 10000],
      ![1352 / 10000, 901 / 10000, 5407 / 10000, 351 / 10000,
          611 / 10000, 901 / 10000, 451 / 10000, 901 / 10000],
      ![901 / 10000, 451 / 10000, 451 / 10000, 5407 / 10000,
          901 / 10000, 2704 / 10000, 428 / 10000, 701 / 10000],
      ![261 / 10000, 791 / 10000, 451 / 10000, 901 / 10000,
          90118 / 10000, 451 / 10000, 1352 / 10000, 151 / 10000],
      ![3154 / 10000, 161 / 10000, 901 / 10000, 1352 / 10000,
          2704 / 10000, 270354 / 10000, 451 / 10000, 901 / 10000],
      ![142 / 10000, 242 / 10000, 451 / 10000, 1352 / 10000,
          2704 / 10000, 5407 / 10000, 14419 / 10000, 2704 / 10000],
      ![151 / 10000, 901 / 10000, 451 / 10000, 901 / 10000,
          901 / 10000, 361 / 10000, 241 / 10000, 90118 / 10000]]

private lemma example3Matrix_apply (i j : Fin 8) :
    example3Matrix i j =
      ![![4506 / 10000, 901 / 10000, 451 / 10000, 472 / 10000,
            912 / 10000, 901 / 10000, 421 / 10000, 1352 / 10000],
        ![901 / 10000, 5407 / 10000, 1352 / 10000, 451 / 10000,
            901 / 10000, 4506 / 10000, 471 / 10000, 1357 / 10000],
        ![1352 / 10000, 901 / 10000, 5407 / 10000, 351 / 10000,
            611 / 10000, 901 / 10000, 451 / 10000, 901 / 10000],
        ![901 / 10000, 451 / 10000, 451 / 10000, 5407 / 10000,
            901 / 10000, 2704 / 10000, 428 / 10000, 701 / 10000],
        ![261 / 10000, 791 / 10000, 451 / 10000, 901 / 10000,
            90118 / 10000, 451 / 10000, 1352 / 10000, 151 / 10000],
        ![3154 / 10000, 161 / 10000, 901 / 10000, 1352 / 10000,
            2704 / 10000, 270354 / 10000, 451 / 10000, 901 / 10000],
        ![142 / 10000, 242 / 10000, 451 / 10000, 1352 / 10000,
            2704 / 10000, 5407 / 10000, 14419 / 10000, 2704 / 10000],
        ![151 / 10000, 901 / 10000, 451 / 10000, 901 / 10000,
            901 / 10000, 361 / 10000, 241 / 10000, 90118 / 10000]] i j := rfl

private lemma example3_offDiagRowSum (i : Fin 8) :
    example3Matrix.offDiagRowSum i =
      ![541 / 1000, 9939 / 10000, 1367 / 2500, 6537 / 10000,
        2179 / 5000, 1203 / 1250, 6501 / 5000, 3907 / 10000] i := by
  fin_cases i <;>
    simp [offDiagRowSum_def, Fin.sum_univ_eight, Finset.sum_erase_eq_sub, example3Matrix_apply] <;>
    norm_num

private lemma example3_nondomRowSet : nondomRowSet example3Matrix = {0, 1, 2, 3} := by
  ext i
  rw [mem_nondomRowSet, example3_offDiagRowSum, example3Matrix_apply]
  fin_cases i <;> norm_num

private lemma example3_domRowSet : domRowSet example3Matrix = {4, 5, 6, 7} := by
  ext i
  rw [mem_domRowSet, example3_offDiagRowSum, example3Matrix_apply]
  fin_cases i <;> norm_num

/-- Nonemptiness of `nondomRowSet example3Matrix`. -/
theorem example3_nondomRowSet_nonempty : (nondomRowSet example3Matrix).Nonempty :=
  ⟨0, by simp [example3_nondomRowSet]⟩

/-- Nonemptiness of `domRowSet example3Matrix`. -/
theorem example3_domRowSet_nonempty : (domRowSet example3Matrix).Nonempty :=
  ⟨4, by simp [example3_domRowSet]⟩

/-- The dominant row set of `example3Matrix` has cardinality at least `2`. -/
theorem example3_two_le_card_domRowSet : 2 ≤ (domRowSet example3Matrix).card := by
  simp [example3_domRowSet]

private lemma example3_subsetOffDiagRowSum_nondom (i : Fin 8) :
    subsetOffDiagRowSum example3Matrix (nondomRowSet example3Matrix) i =
      ![114 / 625, 169 / 625, 651 / 2500, 1803 / 10000,
        601 / 2500, 348 / 625, 2187 / 10000, 601 / 2500] i := by
  rw [subsetOffDiagRowSum_def, example3_nondomRowSet]
  fin_cases i <;> simp [example3Matrix_apply] <;> norm_num

private lemma example3_subsetOffDiagRowSum_dom (i : Fin 8) :
    subsetOffDiagRowSum example3Matrix (domRowSet example3Matrix) i =
      ![1793 / 5000, 1447 / 2000, 179 / 625, 2367 / 5000,
        977 / 5000, 507 / 1250, 2163 / 2000, 1503 / 10000] i := by
  rw [subsetOffDiagRowSum_def, example3_domRowSet]
  fin_cases i <;> simp [example3Matrix_apply] <;> norm_num

private lemma example3_sdd1RowSum (i : Fin 8) :
    sdd1RowSum example3Matrix i =
      ![759642044739 / 3248528605000, 4406979844819 / 12994114420000,
        4042939192311 / 12994114420000, 3065517055877 / 12994114420000,
        189492434727 / 519764576800, 7984237851633 / 12994114420000,
        118391141 / 450590000, 248534553437 / 928151030000] i := by
  rw [sdd1RowSum_def, example3_subsetOffDiagRowSum_nondom, subsetScaledRowSum_def,
    example3_domRowSet]
  simp_rw [example3_offDiagRowSum, example3Matrix_apply]
  fin_cases i <;> simp <;> norm_num

private lemma example3_sdd1Phi :
    sdd1Phi example3Matrix example3_two_le_card_domRowSet = 36047500 / 45652819 := by
  rw [sdd1Phi_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_offDiag, example3_domRowSet, Finset.mem_insert,
      Finset.mem_singleton] at hp
    simp only [example3_subsetOffDiagRowSum_dom, example3Matrix_apply]
    rcases hp with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hij⟩
    all_goals first | exact absurd rfl hij | norm_num
  · have hmem : ((6 : Fin 8), (4 : Fin 8)) ∈ (domRowSet example3Matrix).offDiag := by
      simp [example3_domRowSet]
    refine le_trans ?_ (Finset.le_sup' _ hmem)
    simp only [example3_subsetOffDiagRowSum_dom, example3Matrix_apply]
    norm_num

/-- For the $8 \times 8$ benchmark matrix `example3Matrix`, `example3Matrix` is $\mathrm{SDD}_1$
with `nondomRowSet = {0, 1, 2, 3}` and `domRowSet = {4, 5, 6, 7}`, the parameter
`ε = 2122 / 10000` satisfies the Chen–Li–Liu–Wang admissibility threshold, and the
Schur-complement $L^\infty$ inverse bound (`< 762 / 100`) is strictly smaller than the
Chen–Li–Liu–Wang bound (`> 112 / 10`). -/
theorem example3_sdd1_and_bound_comparison :
    IsSDD1 example3Matrix ∧
    nondomRowSet example3Matrix = {0, 1, 2, 3} ∧
    domRowSet example3Matrix = {4, 5, 6, 7} ∧
    (∀ i : Fin 8,
      0 < subsetOffDiagRowSum example3Matrix (domRowSet example3Matrix) i ∧
      (2122 / 10000 : ℝ) *
          subsetOffDiagRowSum example3Matrix (domRowSet example3Matrix) i <
        sdd1DomMargin example3Matrix i) ∧
    (1 + (domRowSet example3Matrix).sup' example3_domRowSet_nonempty
        (fun i ↦ sdd1RowSum example3Matrix i / ‖example3Matrix i i‖)) *
      max (sdd1Phi example3Matrix example3_two_le_card_domRowSet)
        (sdd1Psi example3Matrix example3_two_le_card_domRowSet) < 762 / 100 ∧
    112 / 10 <
      chenLiLiuWangBound example3Matrix example3_nondomRowSet_nonempty
        example3_domRowSet_nonempty (2122 / 10000) ∧
    (1 + (domRowSet example3Matrix).sup' example3_domRowSet_nonempty
        (fun i ↦ sdd1RowSum example3Matrix i / ‖example3Matrix i i‖)) *
      max (sdd1Phi example3Matrix example3_two_le_card_domRowSet)
        (sdd1Psi example3Matrix example3_two_le_card_domRowSet) <
      chenLiLiuWangBound example3Matrix example3_nondomRowSet_nonempty
        example3_domRowSet_nonempty (2122 / 10000) := by
  have hSDD1 : IsSDD1 example3Matrix := fun i ↦ by
    rw [example3_sdd1RowSum, example3Matrix_apply]
    fin_cases i <;> norm_num
  have hadm : ∀ i : Fin 8,
      0 < subsetOffDiagRowSum example3Matrix (domRowSet example3Matrix) i ∧
      (2122 / 10000 : ℝ) *
          subsetOffDiagRowSum example3Matrix (domRowSet example3Matrix) i <
        sdd1DomMargin example3Matrix i := fun i ↦ by
    rw [sdd1DomMargin_def, example3_subsetOffDiagRowSum_dom, example3_sdd1RowSum,
      example3Matrix_apply]
    fin_cases i <;> norm_num
  have hfac1 : 1 + (domRowSet example3Matrix).sup' example3_domRowSet_nonempty
      (fun i ↦ sdd1RowSum example3Matrix i / ‖example3Matrix i i‖) ≤ 118223 / 100000 := by
    have hsup : (domRowSet example3Matrix).sup' example3_domRowSet_nonempty
        (fun i ↦ sdd1RowSum example3Matrix i / ‖example3Matrix i i‖) ≤ 18223 / 100000 := by
      refine (Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_
      rw [example3_domRowSet] at hi
      rw [example3_sdd1RowSum, example3Matrix_apply]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · norm_num
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · norm_num
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · norm_num
          · rw [Finset.mem_singleton.mp hi]; norm_num
    linarith
  have hpsi : sdd1Psi example3Matrix example3_two_le_card_domRowSet ≤ 644497 / 100000 := by
    rw [sdd1Psi_def, dite_eq_left example3_nondomRowSet_nonempty, example3_sdd1Phi]
    refine (Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_
    rw [example3_nondomRowSet] at hi
    rw [example3_subsetOffDiagRowSum_dom, example3_subsetOffDiagRowSum_nondom, example3_domRowSet]
    simp only [example3_sdd1RowSum, example3Matrix_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · norm_num
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · norm_num
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · norm_num
        · rw [Finset.mem_singleton.mp hi]; norm_num
  have hmax : max (sdd1Phi example3Matrix example3_two_le_card_domRowSet)
      (sdd1Psi example3Matrix example3_two_le_card_domRowSet) ≤ 644497 / 100000 := by
    rw [example3_sdd1Phi]
    exact max_le (by norm_num) hpsi
  have hmax_nn : 0 ≤ max (sdd1Phi example3Matrix example3_two_le_card_domRowSet)
      (sdd1Psi example3Matrix example3_two_le_card_domRowSet) :=
    le_max_of_le_left (by rw [example3_sdd1Phi]; norm_num)
  have hschur : (1 + (domRowSet example3Matrix).sup' example3_domRowSet_nonempty
        (fun i ↦ sdd1RowSum example3Matrix i / ‖example3Matrix i i‖)) *
      max (sdd1Phi example3Matrix example3_two_le_card_domRowSet)
        (sdd1Psi example3Matrix example3_two_le_card_domRowSet) < 762 / 100 :=
    (mul_le_mul hfac1 hmax hmax_nn (by norm_num)).trans_lt (by norm_num)
  have hcllw : 112 / 10 <
      chenLiLiuWangBound example3Matrix example3_nondomRowSet_nonempty
        example3_domRowSet_nonempty (2122 / 10000) := by
    rw [chenLiLiuWangBound_def]
    let m : ℝ := min
      ((nondomRowSet example3Matrix).inf' example3_nondomRowSet_nonempty
        fun i ↦ chenLiLiuWangH example3Matrix (2122 / 10000) i)
      ((domRowSet example3Matrix).inf' example3_domRowSet_nonempty
        fun i ↦ chenLiLiuWangQ example3Matrix (2122 / 10000) i)
    have hm_pos : 0 < m :=
      lt_min
        ((Finset.lt_inf'_iff _).mpr fun i _ ↦
          (sub_pos.mpr (hadm i).2).trans_le
            (sdd1DomMargin_sub_le_chenLiLiuWangH example3Matrix _ i))
        ((Finset.lt_inf'_iff _).mpr fun i hi ↦ chenLiLiuWangQ_pos (by norm_num) hi)
    have h6_mem : (6 : Fin 8) ∈ domRowSet example3Matrix := by simp [example3_domRowSet]
    have hq6 : chenLiLiuWangQ example3Matrix (2122 / 10000) 6 < 5 / 56 := by
      rw [chenLiLiuWangQ_def, example3_subsetOffDiagRowSum_dom, example3_domRowSet]
      simp_rw [example3_offDiagRowSum, example3_sdd1RowSum, example3Matrix_apply]
      simp
      norm_num
    have hm_lt : m < 5 / 56 :=
      ((min_le_right _ _).trans (Finset.inf'_le _ h6_mem)).trans_lt hq6
    have hdiv_gt : 112 / 10 < 1 / m := by
      rw [lt_div_iff₀ hm_pos]
      linarith
    exact hdiv_gt.trans_le (div_le_div_of_nonneg_right (le_max_left 1 _) hm_pos.le)
  exact ⟨hSDD1, example3_nondomRowSet, example3_domRowSet, hadm, hschur, hcllw, by linarith⟩

end NumericalComparison

end Papers.arxiv_2504_14308
