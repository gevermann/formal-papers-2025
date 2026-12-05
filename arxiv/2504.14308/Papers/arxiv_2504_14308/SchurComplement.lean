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

public import Papers.arxiv_2504_14308.SDD1

/-!
# Prior Construction Method for Schur Complements of $\mathrm{SDD}_1$ Matrices

This module formalizes Section 3 (`\label{section.3}`) of Yang Hu, Jianzhou Liu, and Wenlong Zeng,
*The Schur complements for $SDD_1$ matrices and their application to linear complementarity
problems* (`arXiv:2504.14308v1`), establishing the prior construction method and the three
Schur-complement regimes for an $\mathrm{SDD}_1$ matrix $A$:

1. **Prior construction vector bound**: `comparisonMatrix_submatrixBlock_inv_mulVec_le`,
   `add_subsetScaledRowSum_div_norm_diag_le_ratio`, and
   `comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio` (Lemma 3.1, `\label{Lemma 3.1}`).
2. **Dominant-pivot Schur-complement margins and induced row partitions**:
   `rowDomMargin_subsetSchur_ge`, `rowDomMargin_le_norm_diag_sub_subsetScaledRowSum`,
   `rowDomMargin_le_rowDomMargin_subsetSchur`, and
   `offDiagRowSum_div_norm_diag_subsetSchur_le` (Lemma 3.2, `\label{Lemma 3.2}`), together with
   the induced Schur-complement dominance sets `schurNondomRowSet` ($\widetilde{N_1}$) and
   `schurDomRowSet` ($\widetilde{N_2}$), their exact transfer identity
   `nondomRowSet_sdiff_schurNondomRowSet_eq` (Lemma 3.3, `\label{Lemma 3.3}`), and the concrete
   $5 \times 5$ illustration `example1Matrix` / `example1_schur_partition` (Example 1,
   `\label{Example4.1}`).
3. **Regime 1 ($\emptyset \neq \alpha \subsetneq N_2(A)$)**: `sdd1DomMargin_subsetSchur_ge` and
   `isSDD1_subsetSchur_of_subset_domRowSet` (Theorem 3.1, `\label{Theorem 3.1}`), showing that
   $A/\alpha$ remains $\mathrm{SDD}_1$ with strictly stronger $D_1$-dominance margins, together
   with the $6 \times 6$ verification `example2Matrix` / `example2_subsetSchur_isSDD1` (Example 2).
4. **Regimes 2 and 3 ($\alpha = N_2(A)$ and $N_2(A) \subsetneq \alpha \subsetneq N$)**:
   `rowDomMargin_subsetSchur_domRowSet_ge` (Theorem 3.2, `\label{Theorem 3.2}`),
   `isStrictlyRowDiagDominant_subsetSchur_of_domRowSet_subset` (Corollary 3.1), and
   `rowDomMargin_subsetSchur_superset_domRowSet_ge` (Theorem 3.3, `\label{eq 3.7}`), establishing
   strict row diagonal dominance of $A/\alpha$ with explicit entrywise margin bounds.

## Main declarations

* `schurDelta`, `sum_schurDelta_row_eq`, `sub_schurDelta_le_norm_subsetSchur`,
  `norm_subsetSchur_le_add_schurDelta`.
* `comparisonMatrix_submatrixBlock_inv_mulVec_le`,
  `add_subsetScaledRowSum_div_norm_diag_le_ratio`,
  `comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio`.
* `rowDomMargin_subsetSchur_ge`, `rowDomMargin_le_norm_diag_sub_subsetScaledRowSum`,
  `rowDomMargin_le_rowDomMargin_subsetSchur`,
  `offDiagRowSum_div_norm_diag_subsetSchur_le`.
* `schurNondomRowSet`, `schurDomRowSet`, `sdiff_subset_schurDomRowSet`,
  `schurNondomRowSet_subset_nondomRowSet`, `nondomRowSet_sdiff_schurNondomRowSet_eq`.
* `sdd1DomMargin_subsetSchur_ge`, `isSDD1_subsetSchur_of_subset_domRowSet`.
* `rowDomMargin_subsetSchur_domRowSet_ge`,
  `isStrictlyRowDiagDominant_subsetSchur_of_domRowSet_subset`,
  `rowDomMargin_subsetSchur_superset_domRowSet_ge`.
* `example1Matrix`, `example1_schur_partition`, `example2Matrix`, `example2_subsetSchur_isSDD1`.

## Source correspondence

Corresponds to `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
(`arXiv:2504.14308v1`), Section 3 (`\label{section.3}`, lines 454–873):
* `\label{eq3.1}`, `\label{eq3.2}` (lines 454–466): `schurDelta`,
  `sub_schurDelta_le_norm_subsetSchur`, `norm_subsetSchur_le_add_schurDelta`.
* `\label{Lemma 3.1}` (lines 468–488): `comparisonMatrix_submatrixBlock_inv_mulVec_le`,
  `add_subsetScaledRowSum_div_norm_diag_le_ratio`, and
  `comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio`.
* `\label{Lemma 3.2}` (lines 522–561): `rowDomMargin_subsetSchur_ge`,
  `rowDomMargin_le_norm_diag_sub_subsetScaledRowSum`,
  `rowDomMargin_le_rowDomMargin_subsetSchur`, `offDiagRowSum_div_norm_diag_subsetSchur_le`.
* `\label{Example4.1}` (Example 1, lines 570–622): `example1Matrix`, `example1_schur_partition`.
* Lines 564–566 and `\label{Lemma 3.3}` (lines 625–667): `schurNondomRowSet`, `schurDomRowSet`,
  `sdiff_subset_schurDomRowSet`, `schurNondomRowSet_subset_nondomRowSet`, and
  `nondomRowSet_sdiff_schurNondomRowSet_eq`.
* `\label{Theorem 3.1}` (lines 691–725): `sdd1DomMargin_subsetSchur_ge` and
  `isSDD1_subsetSchur_of_subset_domRowSet`.
* Unlabeled Example (Example 2, lines 728–760): `example2Matrix`, `example2_subsetSchur_isSDD1`.
* `\label{Theorem 3.2}` (lines 796–816): `rowDomMargin_subsetSchur_domRowSet_ge`.
* Unlabeled Corollary (lines 818–826): `isStrictlyRowDiagDominant_subsetSchur_of_domRowSet_subset`.
* Unlabeled Theorem (`\label{eq 3.7}`, lines 835–873):
  `rowDomMargin_subsetSchur_superset_domRowSet_ge`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2504_14308

/-! ### 1. Schur correction matrix $\Delta$ and entrywise bounds -/

section SchurDelta

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- The Ostrowski Schur-complement correction matrix
$\Delta = |A|[\alpha^c, \alpha] \langle A[\alpha, \alpha] \rangle^{-1} |A|[\alpha, \alpha^c]$. -/
noncomputable def schurDelta [Norm K] (A : Matrix ι ι K) (α : Finset ι) :
    Matrix ↥(αᶜ) ↥(αᶜ) ℝ :=
  submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
    submatrixBlock A.entrywiseAbs α αᶜ

/-- Definitional expansion of `schurDelta`. -/
theorem schurDelta_def [Norm K] (A : Matrix ι ι K) (α : Finset ι) :
    schurDelta A α =
      submatrixBlock A.entrywiseAbs αᶜ α * ((submatrixBlock A α α).comparisonMatrix)⁻¹ *
        submatrixBlock A.entrywiseAbs α αᶜ := rfl

/-- Entrywise expansion of `schurDelta A α`. -/
theorem schurDelta_apply [Norm K] (A : Matrix ι ι K) (α : Finset ι) (t u : ↥(αᶜ)) :
    schurDelta A α t u =
      ∑ v : ↥α, ∑ w : ↥α,
        ‖A t.1 v.1‖ * (((submatrixBlock A α α).comparisonMatrix)⁻¹ v w * ‖A w.1 u.1‖) := by
  rw [schurDelta_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, submatrixBlock_apply, entrywiseAbs_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- When `A[α, α]` is an H-matrix, `schurDelta A α` is entrywise nonnegative. -/
theorem schurDelta_isEntrywiseNonneg [SeminormedAddCommGroup K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) : (schurDelta A α).IsEntrywiseNonneg := by
  have h1 : (submatrixBlock A.entrywiseAbs αᶜ α).IsEntrywiseNonneg := fun _ _ ↦ by
    simp [submatrixBlock_apply]
  have h2 : (submatrixBlock A.entrywiseAbs α αᶜ).IsEntrywiseNonneg := fun _ _ ↦ by
    simp [submatrixBlock_apply]
  exact (h1.mul hα.isNonsingularMMatrix.inv_isEntrywiseNonneg).mul h2

/-- Entrywise lower bound `‖A_{t,u}‖ - Δ_{t,u} ≤ ‖(A / α)_{t,u}‖` when `A[α, α]` is an H-matrix. -/
theorem sub_schurDelta_le_norm_subsetSchur [NormedField K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (t u : ↥(αᶜ)) :
    ‖A t.1 u.1‖ - schurDelta A α t u ≤ ‖subsetSchur A α t u‖ :=
  sub_le_norm_subsetSchur_apply hα t u

/-- Entrywise upper bound `‖(A / α)_{t,u}‖ ≤ ‖A_{t,u}‖ + Δ_{t,u}` when `A[α, α]` is an H-matrix. -/
theorem norm_subsetSchur_le_add_schurDelta [NormedField K] {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (t u : ↥(αᶜ)) :
    ‖subsetSchur A α t u‖ ≤ ‖A t.1 u.1‖ + schurDelta A α t u :=
  norm_subsetSchur_apply_le hα t u

/-- For any `w : ↥α`, summing `‖A w.1 u.1‖` over `u : ↥(αᶜ)` equals
`subsetOffDiagRowSum A (αᶜ) w.1`. -/
theorem sum_norm_compl_eq_subsetOffDiagRowSum [Norm K] (A : Matrix ι ι K) (α : Finset ι)
    (w : ↥α) :
    (∑ u : ↥(αᶜ), ‖A w.1 u.1‖) = subsetOffDiagRowSum A (αᶜ) w.1 := by
  rw [subsetOffDiagRowSum_def]
  have her : (αᶜ).erase w.1 = αᶜ :=
    Finset.erase_eq_of_notMem (Finset.notMem_compl.mpr w.2)
  rw [her]
  refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    fun _ _ ↦ rfl
  exact fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

/-- Row-sum identity for `schurDelta A α`:
`∑ u : ↥(αᶜ), schurDelta A α t u = ∑ v : ↥α, ‖A t.1 v.1‖ * (M⁻¹ *ᵥ x) v` where
`M = (submatrixBlock A α α).comparisonMatrix` and `x w = subsetOffDiagRowSum A (αᶜ) w.1`. -/
theorem sum_schurDelta_row_eq [Norm K] (A : Matrix ι ι K) (α : Finset ι) (t : ↥(αᶜ)) :
    (∑ u : ↥(αᶜ), schurDelta A α t u) =
      ∑ v : ↥α, ‖A t.1 v.1‖ *
        (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ
          fun w : ↥α ↦ subsetOffDiagRowSum A (αᶜ) w.1) v := by
  calc ∑ u : ↥(αᶜ), schurDelta A α t u
      = ∑ u : ↥(αᶜ), ∑ v : ↥α, ∑ w : ↥α,
          ‖A t.1 v.1‖ * (((submatrixBlock A α α).comparisonMatrix)⁻¹ v w * ‖A w.1 u.1‖) :=
        Finset.sum_congr rfl fun u _ ↦ schurDelta_apply A α t u
    _ = ∑ v : ↥α, ‖A t.1 v.1‖ *
          ∑ w : ↥α, ((submatrixBlock A α α).comparisonMatrix)⁻¹ v w *
            ∑ u : ↥(αᶜ), ‖A w.1 u.1‖ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        rw [mulVec, dotProduct]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [sum_norm_compl_eq_subsetOffDiagRowSum]

/-- Weighted row-sum identity for `schurDelta A α`: for any weight function `c : ↥(αᶜ) → ℝ`,
`∑ u : ↥(αᶜ), schurDelta A α t u * c u = ∑ v : ↥α, ‖A t.1 v.1‖ * (M⁻¹ *ᵥ x) v` where
`x w = ∑ u : ↥(αᶜ), ‖A w.1 u.1‖ * c u`. -/
theorem sum_schurDelta_row_mul_eq [Norm K] (A : Matrix ι ι K) (α : Finset ι) (t : ↥(αᶜ))
    (c : ↥(αᶜ) → ℝ) :
    (∑ u : ↥(αᶜ), schurDelta A α t u * c u) =
      ∑ v : ↥α, ‖A t.1 v.1‖ *
        (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ
          fun w : ↥α ↦ ∑ u : ↥(αᶜ), ‖A w.1 u.1‖ * c u) v := by
  calc ∑ u : ↥(αᶜ), schurDelta A α t u * c u
      = ∑ u : ↥(αᶜ), ∑ v : ↥α, ∑ w : ↥α,
          ‖A t.1 v.1‖ *
            (((submatrixBlock A α α).comparisonMatrix)⁻¹ v w * (‖A w.1 u.1‖ * c u)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [schurDelta_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
    _ = ∑ v : ↥α, ‖A t.1 v.1‖ *
          ∑ w : ↥α, ((submatrixBlock A α α).comparisonMatrix)⁻¹ v w *
            ∑ u : ↥(αᶜ), ‖A w.1 u.1‖ * c u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
    _ = _ := rfl

end SchurDelta

/-! ### 2. Prior construction bound for dominant principal blocks -/

section Lemma31

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup K]

omit [Fintype ι] in
private lemma comparisonMatrix_submatrixBlock_mulVec_apply (A : Matrix ι ι K) (α : Finset ι)
    (y : ↥α → ℝ) (t : ↥α) :
    ((submatrixBlock A α α).comparisonMatrix *ᵥ y) t =
      ‖A t.1 t.1‖ * y t - ∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖ * y u := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun u ↦ (submatrixBlock A α α).comparisonMatrix t u * y u) (Finset.mem_univ t)).symm
  have herase : (∑ u ∈ Finset.univ.erase t, (submatrixBlock A α α).comparisonMatrix t u * y u) =
      -∑ u ∈ Finset.univ.erase t, ‖A t.1 u.1‖ * y u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [comparisonMatrix_apply_ne _ (Finset.mem_erase.mp hu).1.symm, submatrixBlock_apply,
        neg_mul]
  change ∑ u, (submatrixBlock A α α).comparisonMatrix t u * y u = _
  rw [hsplit, comparisonMatrix_apply_self, submatrixBlock_apply, herase, sub_eq_add_neg]

/-- Upper bound on the prior-construction numerator ratio: for $\alpha \subseteq N_2(A)$ and
$x_t \le R^{\alpha^c}_{i_t}(A)$,
`(x t + subsetScaledRowSum A α t.1) / ‖A t.1 t.1‖ ≤ A.offDiagRowSum t.1 / ‖A t.1 t.1‖`. -/
theorem add_subsetScaledRowSum_div_norm_diag_le_ratio {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) {x : ↥α → ℝ}
    (hx : ∀ t : ↥α, x t ≤ subsetOffDiagRowSum A (αᶜ) t.1) (t : ↥α) :
    (x t + subsetScaledRowSum A α t.1) / ‖A t.1 t.1‖ ≤
      A.offDiagRowSum t.1 / ‖A t.1 t.1‖ := by
  have ht_pos : 0 < ‖A t.1 t.1‖ := norm_diag_pos_of_mem_domRowSet (hα t.2)
  refine div_le_div_of_nonneg_right ?_ ht_pos.le
  have hq : subsetScaledRowSum A α t.1 ≤ subsetOffDiagRowSum A α t.1 :=
    subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet hα t.1
  have hsplit : subsetOffDiagRowSum A (αᶜ) t.1 + subsetOffDiagRowSum A α t.1 =
      A.offDiagRowSum t.1 := by
    rw [add_comm]
    exact subsetOffDiagRowSum_add_compl A α t.1
  linarith [hx t]

/-- Prior construction bound for dominant principal blocks: for $\alpha \subseteq N_2(A)$ and any
vector $x : \↥\alpha \to \mathbb{R}$ satisfying $x_t \le R^{\alpha^c}_{i_t}(A)$,
$(\langle A[\alpha, \alpha]\rangle^{-1} x)_t \le (x_t + Q^\alpha_{i_t}(A)) / \|A_{i_t i_t}\|$. -/
theorem comparisonMatrix_submatrixBlock_inv_mulVec_le {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) {x : ↥α → ℝ}
    (hx : ∀ t : ↥α, x t ≤ subsetOffDiagRowSum A (αᶜ) t.1) (t : ↥α) :
    (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ x) t ≤
      (x t + subsetScaledRowSum A α t.1) / ‖A t.1 t.1‖ := by
  let y : ↥α → ℝ := fun u ↦ (x u + subsetScaledRowSum A α u.1) / ‖A u.1 u.1‖
  have hy_le_ratio : ∀ u : ↥α, y u ≤ A.offDiagRowSum u.1 / ‖A u.1 u.1‖ :=
    add_subsetScaledRowSum_div_norm_diag_le_ratio hα hx
  have hQ_eq : ∀ v : ↥α, subsetScaledRowSum A α v.1 =
      ∑ u ∈ Finset.univ.erase v, ‖A v.1 u.1‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) := fun v ↦ by
    rw [subsetScaledRowSum_def]
    refine (Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      fun _ _ ↦ rfl).symm
    · intro u hu
      exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1, u.2⟩
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hjv, hjα⟩
      exact ⟨⟨j, hjα⟩, Finset.mem_erase.mpr ⟨fun h ↦ hjv (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
  have hle : x ≤ (submatrixBlock A α α).comparisonMatrix *ᵥ y := fun v ↦ by
    rw [comparisonMatrix_submatrixBlock_mulVec_apply]
    have hv_pos : 0 < ‖A v.1 v.1‖ := norm_diag_pos_of_mem_domRowSet (hα v.2)
    have hdiag : ‖A v.1 v.1‖ * y v = x v + subsetScaledRowSum A α v.1 :=
      mul_div_cancel₀ _ hv_pos.ne'
    have hoff : (∑ u ∈ Finset.univ.erase v, ‖A v.1 u.1‖ * y u) ≤ subsetScaledRowSum A α v.1 := by
      rw [hQ_eq v]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hy_le_ratio u) (norm_nonneg _)
    linarith
  have hH : (submatrixBlock A α α).IsHMatrix := isHMatrix_submatrixBlock_of_subset_domRowSet hα
  exact inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hH.isNonsingularMMatrix hle t

/-- Ratio corollary of the prior construction bound: for $\alpha \subseteq N_2(A)$ and
$x_t \le R^{\alpha^c}_{i_t}(A)$,
`(((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ x) t ≤ A.offDiagRowSum t.1 / ‖A t.1 t.1‖`. -/
theorem comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) {x : ↥α → ℝ}
    (hx : ∀ t : ↥α, x t ≤ subsetOffDiagRowSum A (αᶜ) t.1) (t : ↥α) :
    (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ x) t ≤
      A.offDiagRowSum t.1 / ‖A t.1 t.1‖ :=
  (comparisonMatrix_submatrixBlock_inv_mulVec_le hα hx t).trans
    (add_subsetScaledRowSum_div_norm_diag_le_ratio hα hx t)

end Lemma31

/-! ### 3. Schur-complement margins and induced row sets -/

section Lemma32And33

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

private lemma sum_compl_erase_eq_subsetOffDiagRowSum (A : Matrix ι ι K) (α : Finset ι)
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

private lemma rowDomMargin_subsetSchur_ge_sub_delta_sum {A : Matrix ι ι K} {α : Finset ι}
    (hα : (submatrixBlock A α α).IsHMatrix) (t : ↥(αᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 - (∑ u : ↥(αᶜ), schurDelta A α t u) ≤
      (subsetSchur A α).rowDomMargin t := by
  rw [rowDomMargin_def, offDiagRowSum_def]
  have hdiag : ‖A t.1 t.1‖ - schurDelta A α t t ≤ ‖subsetSchur A α t t‖ :=
    sub_schurDelta_le_norm_subsetSchur hα t t
  have hoff : (∑ u ∈ Finset.univ.erase t, ‖subsetSchur A α t u‖) ≤
      subsetOffDiagRowSum A (αᶜ) t.1 + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u := by
    rw [← sum_compl_erase_eq_subsetOffDiagRowSum A α t, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ norm_subsetSchur_le_add_schurDelta hα t u
  have hsplit : schurDelta A α t t + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u =
      ∑ u : ↥(αᶜ), schurDelta A α t u :=
    Finset.add_sum_erase Finset.univ (fun u ↦ schurDelta A α t u) (Finset.mem_univ t)
  linarith

private lemma sum_schurDelta_le_subsetScaledRowSum {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) (t : ↥(αᶜ)) :
    (∑ u : ↥(αᶜ), schurDelta A α t u) ≤ subsetScaledRowSum A α t.1 := by
  rw [sum_schurDelta_row_eq, subsetScaledRowSum_def]
  have hQ_eq : (∑ j ∈ α.erase t.1, ‖A t.1 j‖ * (A.offDiagRowSum j / ‖A j j‖)) =
      ∑ v : ↥α, ‖A t.1 v.1‖ * (A.offDiagRowSum v.1 / ‖A v.1 v.1‖) := by
    refine (Finset.sum_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      fun _ _ ↦ rfl).symm
    · intro v _
      have hne : v.1 ≠ t.1 := fun h ↦ (Finset.mem_compl.mp t.2) (h ▸ v.2)
      exact Finset.mem_erase.mpr ⟨hne, v.2⟩
    · intro j hj
      exact ⟨⟨j, (Finset.mem_erase.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  rw [hQ_eq]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact comparisonMatrix_submatrixBlock_inv_mulVec_le_ratio hα (fun _ ↦ le_rfl) v

/-- Intermediate lower bound on the row-dominance margin of $A/\alpha$: for
$\alpha \subseteq N_2(A)$ and $t \in \alpha^c$,
`‖A_{t,t}‖ - R^{\alpha^c}_t(A) - Q^\alpha_t(A) ≤ (A / α).rowDomMargin t`. -/
theorem rowDomMargin_subsetSchur_ge {A : Matrix ι ι K} {α : Finset ι} (hα : α ⊆ domRowSet A)
    (t : ↥(αᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 - subsetScaledRowSum A α t.1 ≤
      (subsetSchur A α).rowDomMargin t := by
  have hH : (submatrixBlock A α α).IsHMatrix := isHMatrix_submatrixBlock_of_subset_domRowSet hα
  linarith [rowDomMargin_subsetSchur_ge_sub_delta_sum hH t,
    sum_schurDelta_le_subsetScaledRowSum hα t]

/-- Comparison between the original row-dominance margin and the dominant-pivot scaled bound: for
$\alpha \subseteq N_2(A)$ and $t \in \alpha^c$,
`A.rowDomMargin t.1 ≤ ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 - subsetScaledRowSum A α t.1`. -/
theorem rowDomMargin_le_norm_diag_sub_subsetScaledRowSum {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) (t : ↥(αᶜ)) :
    A.rowDomMargin t.1 ≤
      ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 - subsetScaledRowSum A α t.1 := by
  rw [rowDomMargin_def]
  have hq : subsetScaledRowSum A α t.1 ≤ subsetOffDiagRowSum A α t.1 :=
    subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet hα t.1
  have hsplit : subsetOffDiagRowSum A α t.1 + subsetOffDiagRowSum A (αᶜ) t.1 =
      A.offDiagRowSum t.1 := subsetOffDiagRowSum_add_compl A α t.1
  linarith

/-- Monotonicity of row-dominance margins under a dominant-pivot Schur complement: for
$\alpha \subseteq N_2(A)$ and $t \in \alpha^c$,
`A.rowDomMargin t.1 ≤ (subsetSchur A α).rowDomMargin t`. -/
theorem rowDomMargin_le_rowDomMargin_subsetSchur {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) (t : ↥(αᶜ)) :
    A.rowDomMargin t.1 ≤ (subsetSchur A α).rowDomMargin t :=
  (rowDomMargin_le_norm_diag_sub_subsetScaledRowSum hα t).trans
    (rowDomMargin_subsetSchur_ge hα t)

/-- Off-diagonal-to-diagonal ratio contraction on $N_2(A) \setminus \alpha$: for
$\alpha \subseteq N_2(A)$ and any $t \in \alpha^c$ with $t.1 \in N_2(A) \setminus \alpha$,
`(subsetSchur A α).offDiagRowSum t / ‖subsetSchur A α t t‖ ≤ A.offDiagRowSum t.1 / ‖A t.1 t.1‖`. -/
theorem offDiagRowSum_div_norm_diag_subsetSchur_le {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) {t : ↥(αᶜ)} (ht : t.1 ∈ domRowSet A \ α) :
    (subsetSchur A α).offDiagRowSum t / ‖subsetSchur A α t t‖ ≤
      A.offDiagRowSum t.1 / ‖A t.1 t.1‖ := by
  have ht_dom : t.1 ∈ domRowSet A := (Finset.mem_sdiff.mp ht).1
  have hH : (submatrixBlock A α α).IsHMatrix := isHMatrix_submatrixBlock_of_subset_domRowSet hα
  have hdelta_nn : ∀ u : ↥(αᶜ), 0 ≤ schurDelta A α t u := fun u ↦
    schurDelta_isEntrywiseNonneg hH t u
  have hsplit_delta : schurDelta A α t t + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u =
      ∑ u : ↥(αᶜ), schurDelta A α t u :=
    Finset.add_sum_erase Finset.univ (fun u ↦ schurDelta A α t u) (Finset.mem_univ t)
  have hsum_ub : subsetOffDiagRowSum A (αᶜ) t.1 + ∑ u : ↥(αᶜ), schurDelta A α t u ≤
      A.offDiagRowSum t.1 := by
    have hq : subsetScaledRowSum A α t.1 ≤ subsetOffDiagRowSum A α t.1 :=
      subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet hα t.1
    have hsp : subsetOffDiagRowSum A α t.1 + subsetOffDiagRowSum A (αᶜ) t.1 =
        A.offDiagRowSum t.1 := subsetOffDiagRowSum_add_compl A α t.1
    linarith [sum_schurDelta_le_subsetScaledRowSum hα t]
  have hR_le : (subsetSchur A α).offDiagRowSum t ≤
      subsetOffDiagRowSum A (αᶜ) t.1 + ∑ u ∈ Finset.univ.erase t, schurDelta A α t u := by
    rw [offDiagRowSum_def, ← sum_compl_erase_eq_subsetOffDiagRowSum A α t, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ norm_subsetSchur_le_add_schurDelta hH t u
  have hdiag_ge : ‖A t.1 t.1‖ - schurDelta A α t t ≤ ‖subsetSchur A α t t‖ :=
    sub_schurDelta_le_norm_subsetSchur hH t t
  have hR_lt_diag : (subsetSchur A α).offDiagRowSum t < ‖A t.1 t.1‖ - schurDelta A α t t := by
    have hdom : A.offDiagRowSum t.1 < ‖A t.1 t.1‖ := mem_domRowSet.mp ht_dom
    linarith
  have hnum_pos : 0 < ‖A t.1 t.1‖ - schurDelta A α t t :=
    ((subsetSchur A α).offDiagRowSum_nonneg t).trans_lt hR_lt_diag
  have h1 : (subsetSchur A α).offDiagRowSum t / ‖subsetSchur A α t t‖ ≤
      (subsetSchur A α).offDiagRowSum t / (‖A t.1 t.1‖ - schurDelta A α t t) :=
    div_le_div_of_nonneg_left ((subsetSchur A α).offDiagRowSum_nonneg t) hnum_pos hdiag_ge
  have h2 : (subsetSchur A α).offDiagRowSum t / (‖A t.1 t.1‖ - schurDelta A α t t) ≤
      ((subsetSchur A α).offDiagRowSum t + schurDelta A α t t) / ‖A t.1 t.1‖ := by
    have heq : (‖A t.1 t.1‖ - schurDelta A α t t) + schurDelta A α t t = ‖A t.1 t.1‖ :=
      sub_add_cancel _ _
    simpa [heq] using
      div_le_add_div_add_of_le hnum_pos hR_lt_diag.le (hdelta_nn t)
  have h3 : ((subsetSchur A α).offDiagRowSum t + schurDelta A α t t) / ‖A t.1 t.1‖ ≤
      A.offDiagRowSum t.1 / ‖A t.1 t.1‖ := by
    refine div_le_div_of_nonneg_right ?_ (norm_diag_pos_of_mem_domRowSet ht_dom).le
    linarith
  exact h1.trans (h2.trans h3)

/-- The non-diagonally dominant row set $\widetilde{N_1} \subseteq \alpha^c$ of $A/\alpha$
embedded into the original index type `ι`. -/
noncomputable def schurNondomRowSet (A : Matrix ι ι K) (α : Finset ι) : Finset ι :=
  (nondomRowSet (subsetSchur A α)).map (Function.Embedding.subtype _)

/-- The strictly diagonally dominant row set $\widetilde{N_2} \subseteq \alpha^c$ of $A/\alpha$
embedded into the original index type `ι`. -/
noncomputable def schurDomRowSet (A : Matrix ι ι K) (α : Finset ι) : Finset ι :=
  (domRowSet (subsetSchur A α)).map (Function.Embedding.subtype _)

/-- Membership characterization of `schurNondomRowSet`. -/
theorem mem_schurNondomRowSet {A : Matrix ι ι K} {α : Finset ι} {j : ι} :
    j ∈ schurNondomRowSet A α ↔
      ∃ hj : j ∈ αᶜ, (⟨j, hj⟩ : ↥(αᶜ)) ∈ nondomRowSet (subsetSchur A α) := by
  simp [schurNondomRowSet]

/-- Membership characterization of `schurDomRowSet`. -/
theorem mem_schurDomRowSet {A : Matrix ι ι K} {α : Finset ι} {j : ι} :
    j ∈ schurDomRowSet A α ↔
      ∃ hj : j ∈ αᶜ, (⟨j, hj⟩ : ↥(αᶜ)) ∈ domRowSet (subsetSchur A α) := by
  simp [schurDomRowSet]

/-- For `t : ↥(αᶜ)`, `t.1 ∈ schurNondomRowSet A α ↔ t ∈ nondomRowSet (subsetSchur A α)`. -/
theorem val_mem_schurNondomRowSet_iff (A : Matrix ι ι K) (α : Finset ι) (t : ↥(αᶜ)) :
    t.1 ∈ schurNondomRowSet A α ↔ t ∈ nondomRowSet (subsetSchur A α) := by
  simp [schurNondomRowSet]

/-- For `t : ↥(αᶜ)`, `t.1 ∈ schurDomRowSet A α ↔ t ∈ domRowSet (subsetSchur A α)`. -/
theorem val_mem_schurDomRowSet_iff (A : Matrix ι ι K) (α : Finset ι) (t : ↥(αᶜ)) :
    t.1 ∈ schurDomRowSet A α ↔ t ∈ domRowSet (subsetSchur A α) := by
  simp [schurDomRowSet]

/-- `schurNondomRowSet A α` and `schurDomRowSet A α` are disjoint. -/
theorem disjoint_schurNondomRowSet_schurDomRowSet (A : Matrix ι ι K) (α : Finset ι) :
    Disjoint (schurNondomRowSet A α) (schurDomRowSet A α) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rcases mem_schurNondomRowSet.mp hj1 with ⟨hjc, hj_n1⟩
  rcases mem_schurDomRowSet.mp hj2 with ⟨_, hj_n2⟩
  exact Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet (subsetSchur A α)) hj_n1 hj_n2

/-- `schurNondomRowSet A α ∪ schurDomRowSet A α = αᶜ`. -/
theorem schurNondomRowSet_union_schurDomRowSet (A : Matrix ι ι K) (α : Finset ι) :
    schurNondomRowSet A α ∪ schurDomRowSet A α = αᶜ := by
  ext j
  simp only [Finset.mem_union, mem_schurNondomRowSet, mem_schurDomRowSet]
  constructor
  · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  · intro hj
    by_cases h : (⟨j, hj⟩ : ↥(αᶜ)) ∈ domRowSet (subsetSchur A α)
    · exact Or.inr ⟨hj, h⟩
    · exact Or.inl ⟨hj, notMem_domRowSet_iff.mp h⟩

/-- Preservation of surviving strictly diagonally dominant rows: for $\alpha \subseteq N_2(A)$,
$N_2(A) \setminus \alpha \subseteq \widetilde{N_2}$. -/
theorem sdiff_subset_schurDomRowSet {A : Matrix ι ι K} {α : Finset ι} (hα : α ⊆ domRowSet A) :
    domRowSet A \ α ⊆ schurDomRowSet A α := by
  intro j hj
  rcases Finset.mem_sdiff.mp hj with ⟨hj_dom, hj_not_α⟩
  have hjc : j ∈ αᶜ := Finset.mem_compl.mpr hj_not_α
  refine mem_schurDomRowSet.mpr ⟨hjc, ?_⟩
  rw [mem_domRowSet]
  have hm := (rowDomMargin_pos_of_mem_domRowSet hj_dom).trans_le
    (rowDomMargin_le_rowDomMargin_subsetSchur hα ⟨j, hjc⟩)
  rw [rowDomMargin_def] at hm
  linarith

/-- Containment of induced non-diagonally dominant rows: for $\alpha \subseteq N_2(A)$,
$\widetilde{N_1} \subseteq N_1(A)$. -/
theorem schurNondomRowSet_subset_nondomRowSet {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) : schurNondomRowSet A α ⊆ nondomRowSet A := by
  intro j hj
  rcases mem_schurNondomRowSet.mp hj with ⟨hjc, _⟩
  by_contra hj_not_nondom
  have hj_dom : j ∈ domRowSet A := notMem_nondomRowSet_iff.mp hj_not_nondom
  have hj_sdom : j ∈ schurDomRowSet A α :=
    sdiff_subset_schurDomRowSet hα (Finset.mem_sdiff.mpr ⟨hj_dom, Finset.mem_compl.mp hjc⟩)
  exact Finset.disjoint_left.mp (disjoint_schurNondomRowSet_schurDomRowSet A α) hj hj_sdom

/-- Row-transfer identity for $\alpha \subseteq N_2(A)$:
$N_1(A) \setminus \widetilde{N_1} = \widetilde{N_2} \setminus (N_2(A) \setminus \alpha)$. -/
theorem nondomRowSet_sdiff_schurNondomRowSet_eq {A : Matrix ι ι K} {α : Finset ι}
    (hα : α ⊆ domRowSet A) :
    nondomRowSet A \ schurNondomRowSet A α = schurDomRowSet A α \ (domRowSet A \ α) := by
  ext j
  constructor
  · intro hj
    rcases Finset.mem_sdiff.mp hj with ⟨hj₁, hj_not_n1⟩
    have hj_not_α : j ∉ α := fun hjα ↦
      Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj₁ (hα hjα)
    have hjc : j ∈ αᶜ := Finset.mem_compl.mpr hj_not_α
    have hj_in_union : j ∈ schurNondomRowSet A α ∪ schurDomRowSet A α := by
      rw [schurNondomRowSet_union_schurDomRowSet]; exact hjc
    have hj_n2 : j ∈ schurDomRowSet A α :=
      (Finset.mem_union.mp hj_in_union).resolve_left hj_not_n1
    have hj_not_dom_sdiff : j ∉ domRowSet A \ α := fun h ↦
      Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj₁ (Finset.mem_sdiff.mp h).1
    exact Finset.mem_sdiff.mpr ⟨hj_n2, hj_not_dom_sdiff⟩
  · intro hj
    rcases Finset.mem_sdiff.mp hj with ⟨hj_n2, hj_not_dom_sdiff⟩
    have hjc : j ∈ αᶜ := by
      rw [← schurNondomRowSet_union_schurDomRowSet A]
      exact Finset.mem_union_right _ hj_n2
    have hj_not_α : j ∉ α := Finset.mem_compl.mp hjc
    have hj₁ : j ∈ nondomRowSet A := by
      by_contra hj_not_n1
      exact hj_not_dom_sdiff
        (Finset.mem_sdiff.mpr ⟨(notMem_nondomRowSet_iff (A := A)).mp hj_not_n1, hj_not_α⟩)
    have hj_not_n1 : j ∉ schurNondomRowSet A α := fun hj_in ↦
      Finset.disjoint_left.mp (disjoint_schurNondomRowSet_schurDomRowSet A α) hj_in hj_n2
    exact Finset.mem_sdiff.mpr ⟨hj₁, hj_not_n1⟩

end Lemma32And33

/-! ### 4. Schur complements for $\emptyset \neq \alpha \subsetneq N_2(A)$ -/

section Theorem31

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Lower bound on the $D_1$-dominance margin of $A/\alpha$: if $A$ is an $\mathrm{SDD}_1$ matrix
and $\alpha \subseteq N_2(A)$ (in particular $\emptyset \neq \alpha \subsetneq N_2(A)$), then for
every $t \in \alpha^c$,
`sdd1DomMargin (subsetSchur A α) t ≥ ‖A_{t,t}‖ - R^{N_1}_t(A) - Q^{N_2 \setminus \alpha}_t(A) -
∑_{h ∈ α} (‖A_{t,h}‖ / ‖A_{h,h}‖) (R^{N_1 ∪ {t}}_h(A) + Q^{N_2 \setminus {t}}_h(A)) ≥
sdd1DomMargin A t > 0`. -/
theorem sdd1DomMargin_subsetSchur_ge {A : Matrix ι ι K} (hA : IsSDD1 A) {α : Finset ι}
    (hα : α ⊆ domRowSet A) (t : ↥(αᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (nondomRowSet A) t.1 -
        subsetScaledRowSum A (domRowSet A \ α) t.1 -
        ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) *
          (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
            subsetScaledRowSum A ((domRowSet A).erase t.1) h) ≤
      sdd1DomMargin (subsetSchur A α) t ∧
    sdd1DomMargin A t.1 ≤
      ‖A t.1 t.1‖ - subsetOffDiagRowSum A (nondomRowSet A) t.1 -
        subsetScaledRowSum A (domRowSet A \ α) t.1 -
        ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) *
          (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
            subsetScaledRowSum A ((domRowSet A).erase t.1) h) ∧
    0 < sdd1DomMargin A t.1 := by
  have hH : (submatrixBlock A α α).IsHMatrix := isHMatrix_submatrixBlock_of_subset_domRowSet hα
  let S := subsetSchur A α
  let L := nondomRowSet A \ schurNondomRowSet A α
  have hL_eq : L = schurDomRowSet A α \ (domRowSet A \ α) :=
    nondomRowSet_sdiff_schurNondomRowSet_eq hα
  have hS_nondom_split :
      (∑ u ∈ (nondomRowSet S).erase t, ‖S t u‖) +
        (∑ u ∈ (domRowSet S).erase t with u.1 ∈ L, ‖S t u‖) =
      ∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, ‖S t u‖ := by
    have hdisj : Disjoint ((nondomRowSet S).erase t)
        ((domRowSet S).erase t |>.filter fun u ↦ u.1 ∈ L) :=
      (disjoint_nondomRowSet_domRowSet S).mono (Finset.erase_subset t _)
        ((Finset.filter_subset _ _).trans (Finset.erase_subset t _))
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
    rw [← val_mem_schurNondomRowSet_iff, ← val_mem_schurDomRowSet_iff]
    constructor
    · rintro (⟨hut, hu1⟩ | ⟨⟨hut, _⟩, huL⟩)
      · exact ⟨hut, schurNondomRowSet_subset_nondomRowSet hα hu1⟩
      · exact ⟨hut, (Finset.mem_sdiff.mp huL).1⟩
    · rintro ⟨hut, hu1⟩
      by_cases hu_sn1 : u.1 ∈ schurNondomRowSet A α
      · exact Or.inl ⟨hut, hu_sn1⟩
      · have hu_mem : u.1 ∈ L := Finset.mem_sdiff.mpr ⟨hu1, hu_sn1⟩
        have hu_mem' : u.1 ∈ schurDomRowSet A α \ (domRowSet A \ α) := hL_eq ▸ hu_mem
        exact Or.inr ⟨⟨hut, (Finset.mem_sdiff.mp hu_mem').1⟩, hu_mem⟩
  have hS_dom_split :
      (∑ u ∈ (domRowSet S).erase t with u.1 ∉ L, ‖S t u‖ * (S.offDiagRowSum u / ‖S u u‖)) ≤
      ∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
        ‖S t u‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) := by
    have hfilt_eq : ((domRowSet S).erase t).filter (fun u ↦ u.1 ∉ L) =
        (Finset.univ.erase t).filter (fun u ↦ u.1 ∈ domRowSet A \ α) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [← val_mem_schurDomRowSet_iff]
      constructor
      · rintro ⟨⟨hut, hu_sn2⟩, hu_not⟩
        refine ⟨hut, ?_⟩
        by_contra hu_not_sdiff
        have hu_mem : u.1 ∈ schurDomRowSet A α \ (domRowSet A \ α) :=
          Finset.mem_sdiff.mpr ⟨hu_sn2, hu_not_sdiff⟩
        exact hu_not (hL_eq ▸ hu_mem)
      · rintro ⟨hut, hu_sdiff⟩
        have hu_sn2 : u.1 ∈ schurDomRowSet A α := sdiff_subset_schurDomRowSet hα hu_sdiff
        refine ⟨⟨hut, hu_sn2⟩, fun huL ↦ ?_⟩
        have huL' : u.1 ∈ schurDomRowSet A α \ (domRowSet A \ α) := hL_eq ▸ huL
        exact (Finset.mem_sdiff.mp huL').2 hu_sdiff
    rw [hfilt_eq]
    refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact offDiagRowSum_div_norm_diag_subsetSchur_le hα (Finset.mem_filter.mp hu).2
  have hP_S_le : sdd1RowSum S t ≤
      (∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, ‖S t u‖) +
      (∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
        ‖S t u‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)) := by
    rw [sdd1RowSum_def, subsetOffDiagRowSum_def, subsetScaledRowSum_def]
    have hsplit_dom :
        (∑ u ∈ (domRowSet S).erase t, ‖S t u‖ * (S.offDiagRowSum u / ‖S u u‖)) =
        (∑ u ∈ (domRowSet S).erase t with u.1 ∈ L, ‖S t u‖ * (S.offDiagRowSum u / ‖S u u‖)) +
        (∑ u ∈ (domRowSet S).erase t with u.1 ∉ L, ‖S t u‖ * (S.offDiagRowSum u / ‖S u u‖)) :=
      (Finset.sum_filter_add_sum_filter_not ((domRowSet S).erase t) (fun u ↦ u.1 ∈ L) _).symm
    have hL_le :
        (∑ u ∈ (domRowSet S).erase t with u.1 ∈ L, ‖S t u‖ * (S.offDiagRowSum u / ‖S u u‖)) ≤
        ∑ u ∈ (domRowSet S).erase t with u.1 ∈ L, ‖S t u‖ := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_dom : u ∈ domRowSet S := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
      exact mul_le_of_le_one_right (norm_nonneg _)
        (offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hu_dom).le
    linarith [hS_nondom_split, hS_dom_split]
  have hsum_n1_A :
      (∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, ‖A t.1 u.1‖) =
      subsetOffDiagRowSum A (nondomRowSet A) t.1 := by
    rw [subsetOffDiagRowSum_def]
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hut, hu1⟩
      exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hut).1, hu1⟩
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hjt, hj1⟩
      have hjc : j ∈ αᶜ := Finset.mem_compl.mpr fun hjα ↦
        Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj1 (hα hjα)
      exact ⟨⟨j, hjc⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h ↦ hjt (congrArg Subtype.val h), Finset.mem_univ _⟩, hj1⟩, rfl⟩
  have hsum_n2_A :
      (∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
        ‖A t.1 u.1‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)) =
      subsetScaledRowSum A (domRowSet A \ α) t.1 := by
    rw [subsetScaledRowSum_def]
    refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hut, hu2⟩
      exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hut).1, hu2⟩
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hjt, hj2⟩
      have hjc : j ∈ αᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj2).2
      exact ⟨⟨j, hjc⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h ↦ hjt (congrArg Subtype.val h), Finset.mem_univ _⟩, hj2⟩, rfl⟩
  let c : ↥(αᶜ) → ℝ := fun u ↦
    if u = t then 1
    else if u.1 ∈ nondomRowSet A then 1
    else if u.1 ∈ domRowSet A \ α then A.offDiagRowSum u.1 / ‖A u.1 u.1‖
    else 0
  have hP_S_delta :
      sdd1RowSum S t ≤
        subsetOffDiagRowSum A (nondomRowSet A) t.1 + subsetScaledRowSum A (domRowSet A \ α) t.1 +
          (∑ u : ↥(αᶜ), schurDelta A α t u * c u) - schurDelta A α t t := by
    have h1 : (∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, ‖S t u‖) ≤
        subsetOffDiagRowSum A (nondomRowSet A) t.1 +
          ∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, schurDelta A α t u := by
      rw [← hsum_n1_A, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ ↦ norm_subsetSchur_le_add_schurDelta hH t u
    have h2 : (∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
          ‖S t u‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)) ≤
        subsetScaledRowSum A (domRowSet A \ α) t.1 +
          ∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
            schurDelta A α t u * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) := by
      rw [← hsum_n2_A, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc ‖S t u‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)
          ≤ (‖A t.1 u.1‖ + schurDelta A α t u) * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) :=
            mul_le_mul_of_nonneg_right (norm_subsetSchur_le_add_schurDelta hH t u)
              (div_nonneg (A.offDiagRowSum_nonneg u.1) (norm_nonneg _))
        _ = ‖A t.1 u.1‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) +
              schurDelta A α t u * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖) := add_mul _ _ _
    have hsplit_c : (∑ u : ↥(αᶜ), schurDelta A α t u * c u) =
        schurDelta A α t t +
          (∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, schurDelta A α t u) +
          (∑ u ∈ Finset.univ.erase t with u.1 ∈ domRowSet A \ α,
            schurDelta A α t u * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun u ↦ schurDelta A α t u * c u)
        (Finset.mem_univ t)]
      have hct : schurDelta A α t t * c t = schurDelta A α t t := by
        simp only [c, ↓reduceIte, mul_one]
      rw [hct, add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase t)
        (fun u ↦ u.1 ∈ nondomRowSet A)]
      congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨hut, hu1⟩
        have hne : u ≠ t := (Finset.mem_erase.mp hut).1
        simp only [c, ite_eq_right hne, ite_eq_left hu1, mul_one]
      · have hfilt2 : ((Finset.univ.erase t).filter (fun u ↦ u.1 ∉ nondomRowSet A)) =
            (Finset.univ.erase t).filter (fun u ↦ u.1 ∈ domRowSet A \ α) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_sdiff, notMem_nondomRowSet_iff]
          exact ⟨fun ⟨hut, hu2⟩ ↦ ⟨hut, hu2, Finset.mem_compl.mp u.2⟩,
            fun ⟨hut, hu2, _⟩ ↦ ⟨hut, hu2⟩⟩
        rw [hfilt2]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨hut, hu_sdiff⟩
        have hne : u ≠ t := (Finset.mem_erase.mp hut).1
        have hu_not_n1 : u.1 ∉ nondomRowSet A := fun hu1 ↦
          Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hu1
            (Finset.mem_sdiff.mp hu_sdiff).1
        simp only [c, ite_eq_right hne, ite_eq_right hu_not_n1, ite_eq_left hu_sdiff]
    linarith [hP_S_le, h1, h2, hsplit_c]
  let x : ↥α → ℝ := fun w ↦
    subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) w.1 +
      subsetScaledRowSum A ((domRowSet A \ α).erase t.1) w.1
  have hx_eq : ∀ w : ↥α, (∑ u : ↥(αᶜ), ‖A w.1 u.1‖ * c u) = x w := fun w ↦ by
    have hwt : w.1 ≠ t.1 := fun h ↦ (Finset.mem_compl.mp t.2) (h ▸ w.2)
    rw [← Finset.add_sum_erase Finset.univ (fun u : ↥(αᶜ) ↦ ‖A w.1 u.1‖ * c u)
      (Finset.mem_univ t)]
    have hct : ‖A w.1 t.1‖ * c t = ‖A w.1 t.1‖ := by simp only [c, ↓reduceIte, mul_one]
    rw [hct, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase t)
      (fun u ↦ u.1 ∈ nondomRowSet A)]
    have hpart1 : ‖A w.1 t.1‖ +
        (∑ u ∈ Finset.univ.erase t with u.1 ∈ nondomRowSet A, ‖A w.1 u.1‖ * c u) =
        subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) w.1 := by
      rw [subsetOffDiagRowSum_def]
      have hmem_t : t.1 ∈ (insert t.1 (nondomRowSet A)).erase w.1 :=
        Finset.mem_erase.mpr ⟨hwt.symm, Finset.mem_insert_self _ _⟩
      rw [← Finset.add_sum_erase ((insert t.1 (nondomRowSet A)).erase w.1)
        (fun j ↦ ‖A w.1 j‖) hmem_t]
      congr 1
      refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hut, hu1⟩
        have hne_t : u.1 ≠ t.1 := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hut).1
        have hne_w : u.1 ≠ w.1 := fun h ↦ (Finset.mem_compl.mp u.2) (h ▸ w.2)
        exact Finset.mem_erase.mpr ⟨hne_t,
          Finset.mem_erase.mpr ⟨hne_w, Finset.mem_insert_of_mem hu1⟩⟩
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hjt, hj2⟩
        rcases Finset.mem_erase.mp hj2 with ⟨_, hj_ins⟩
        have hj1 : j ∈ nondomRowSet A := (Finset.mem_insert.mp hj_ins).resolve_left hjt
        have hjc : j ∈ αᶜ := Finset.mem_compl.mpr fun hjα ↦
          Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj1 (hα hjα)
        exact ⟨⟨j, hjc⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hjt (congrArg Subtype.val h), Finset.mem_univ _⟩, hj1⟩, rfl⟩
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hut, hu1⟩
        have hne : u ≠ t := (Finset.mem_erase.mp hut).1
        simp only [c, ite_eq_right hne, ite_eq_left hu1, mul_one]
    have hpart2 :
        (∑ u ∈ Finset.univ.erase t with u.1 ∉ nondomRowSet A, ‖A w.1 u.1‖ * c u) =
        subsetScaledRowSum A ((domRowSet A \ α).erase t.1) w.1 := by
      rw [subsetScaledRowSum_def]
      refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hut, hu_not_n1⟩
        have hu2 : u.1 ∈ domRowSet A := notMem_nondomRowSet_iff.mp hu_not_n1
        have hne_t : u.1 ≠ t.1 := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hut).1
        have hne_w : u.1 ≠ w.1 := fun h ↦ (Finset.mem_compl.mp u.2) (h ▸ w.2)
        exact Finset.mem_erase.mpr ⟨hne_w,
          Finset.mem_erase.mpr ⟨hne_t, Finset.mem_sdiff.mpr ⟨hu2, Finset.mem_compl.mp u.2⟩⟩⟩
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨_, hj2⟩
        rcases Finset.mem_erase.mp hj2 with ⟨hjt, hj_sdiff⟩
        rcases Finset.mem_sdiff.mp hj_sdiff with ⟨hu2, hj_not_α⟩
        have hu_not_n1 : j ∉ nondomRowSet A := fun hj1 ↦
          Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj1 hu2
        exact ⟨⟨j, Finset.mem_compl.mpr hj_not_α⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ hjt (congrArg Subtype.val h), Finset.mem_univ _⟩, hu_not_n1⟩, rfl⟩
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hut, hu_not_n1⟩
        have hne : u ≠ t := (Finset.mem_erase.mp hut).1
        have hu2 : u.1 ∈ domRowSet A := notMem_nondomRowSet_iff.mp hu_not_n1
        have hu_sdiff : u.1 ∈ domRowSet A \ α :=
          Finset.mem_sdiff.mpr ⟨hu2, Finset.mem_compl.mp u.2⟩
        simp only [c, ite_eq_right hne, ite_eq_right hu_not_n1, ite_eq_left hu_sdiff]
    dsimp only [x]
    linarith [hpart1, hpart2]
  have hx_le : ∀ w : ↥α, x w ≤ subsetOffDiagRowSum A (αᶜ) w.1 := fun w ↦ by
    dsimp only [x]
    have hq_le : subsetScaledRowSum A ((domRowSet A \ α).erase t.1) w.1 ≤
        subsetOffDiagRowSum A ((domRowSet A \ α).erase t.1) w.1 :=
      subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet
        ((Finset.erase_subset _ _).trans Finset.sdiff_subset) w.1
    have hdisj : Disjoint (insert t.1 (nondomRowSet A)) ((domRowSet A \ α).erase t.1) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_insert.mp hj1 with rfl | hj_n1
      · exact (Finset.mem_erase.mp hj2).1 rfl
      · exact Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj_n1
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj2)).1
    have hsub : insert t.1 (nondomRowSet A) ∪ (domRowSet A \ α).erase t.1 ⊆ αᶜ := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj1 | hj2
      · rcases Finset.mem_insert.mp hj1 with rfl | hj_n1
        · exact t.2
        · exact Finset.mem_compl.mpr fun hjα ↦
            Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj_n1 (hα hjα)
      · exact Finset.mem_compl.mpr
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj2)).2
    have hsum_u := subsetOffDiagRowSum_union_disjoint A hdisj w.1
    have hmono := subsetOffDiagRowSum_mono A hsub w.1
    linarith
  have hQ_union : ∀ w : ↥α,
      subsetScaledRowSum A ((domRowSet A \ α).erase t.1) w.1 + subsetScaledRowSum A α w.1 =
        subsetScaledRowSum A ((domRowSet A).erase t.1) w.1 := fun w ↦ by
    have hdisj : Disjoint ((domRowSet A \ α).erase t.1) α :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj1)).2 hj2
    have hunion : ((domRowSet A \ α).erase t.1) ∪ α = (domRowSet A).erase t.1 := by
      ext j
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (⟨hjt, hj_dom, _⟩ | hjα)
        · exact ⟨hjt, hj_dom⟩
        · exact ⟨fun h ↦ (Finset.mem_compl.mp t.2) (h ▸ hjα), hα hjα⟩
      · rintro ⟨hjt, hj_dom⟩
        by_cases hjα : j ∈ α
        · exact Or.inr hjα
        · exact Or.inl ⟨hjt, hj_dom, hjα⟩
    rw [← subsetScaledRowSum_union_disjoint A hdisj w.1, hunion]
  have hdelta_sum_le :
      (∑ u : ↥(αᶜ), schurDelta A α t u * c u) ≤
        ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) *
          (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
            subsetScaledRowSum A ((domRowSet A).erase t.1) h) := by
    rw [sum_schurDelta_row_mul_eq]
    simp_rw [hx_eq]
    have hbij : (∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) *
          (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
            subsetScaledRowSum A ((domRowSet A).erase t.1) h)) =
        ∑ v : ↥α, ‖A t.1 v.1‖ *
          ((x v + subsetScaledRowSum A α v.1) / ‖A v.1 v.1‖) := by
      refine (Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun v _ ↦ ?_).symm
      dsimp only [x]
      rw [add_assoc, hQ_union v]
      ring
    rw [hbij]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact comparisonMatrix_submatrixBlock_inv_mulVec_le hα hx_le v
  refine ⟨?_, ?_⟩
  · rw [sdd1DomMargin_def]
    have hdiag : ‖A t.1 t.1‖ - schurDelta A α t t ≤ ‖S t t‖ :=
      sub_schurDelta_le_norm_subsetSchur hH t t
    linarith [hP_S_delta, hdelta_sum_le]
  · have hinner_le : ∀ h ∈ α,
        subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
          subsetScaledRowSum A ((domRowSet A).erase t.1) h ≤ A.offDiagRowSum h := fun h _ ↦ by
      have hq_le : subsetScaledRowSum A ((domRowSet A).erase t.1) h ≤
          subsetOffDiagRowSum A ((domRowSet A).erase t.1) h :=
        subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet
          (Finset.erase_subset _ _) h
      have hdisj : Disjoint (insert t.1 (nondomRowSet A)) ((domRowSet A).erase t.1) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_insert.mp hj1 with rfl | hj_n1
        · exact (Finset.mem_erase.mp hj2).1 rfl
        · exact Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj_n1
            (Finset.mem_erase.mp hj2).2
      have hsum_u := subsetOffDiagRowSum_union_disjoint A hdisj h
      have hle_univ := subsetOffDiagRowSum_le_offDiagRowSum A
        (insert t.1 (nondomRowSet A) ∪ (domRowSet A).erase t.1) h
      linarith
    have hsum_alpha_le :
        (∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) *
          (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
            subsetScaledRowSum A ((domRowSet A).erase t.1) h)) ≤
        subsetScaledRowSum A α t.1 := by
      rw [subsetScaledRowSum_def]
      have her : α.erase t.1 = α :=
        Finset.erase_eq_of_notMem (Finset.mem_compl.mp t.2)
      rw [her]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hhh_pos : 0 < ‖A h h‖ := norm_diag_pos_of_mem_domRowSet (hα hh)
      calc (‖A t.1 h‖ / ‖A h h‖) *
              (subsetOffDiagRowSum A (insert t.1 (nondomRowSet A)) h +
                subsetScaledRowSum A ((domRowSet A).erase t.1) h)
          ≤ (‖A t.1 h‖ / ‖A h h‖) * A.offDiagRowSum h :=
            mul_le_mul_of_nonneg_left (hinner_le h hh) (div_nonneg (norm_nonneg _) hhh_pos.le)
        _ = ‖A t.1 h‖ * (A.offDiagRowSum h / ‖A h h‖) := by ring
    have hQ_split :
        subsetScaledRowSum A (domRowSet A \ α) t.1 + subsetScaledRowSum A α t.1 =
          subsetScaledRowSum A (domRowSet A) t.1 := by
      rw [← subsetScaledRowSum_union_disjoint A Finset.sdiff_disjoint t.1,
        Finset.sdiff_union_of_subset hα]
    rw [sdd1DomMargin_def, sdd1RowSum_def]
    exact ⟨by linarith, sdd1DomMargin_pos_of_isSDD1 hA t.1⟩

/-- Closure of $\mathrm{SDD}_1$ matrices under Schur complements with respect to subsets of
$N_2(A)$: for any $\mathrm{SDD}_1$ matrix $A$ and any subset $\alpha \subseteq N_2(A)$, the Schur
complement $A / \alpha$ is an $\mathrm{SDD}_1$ matrix. -/
theorem isSDD1_subsetSchur_of_subset_domRowSet {A : Matrix ι ι K} (hA : IsSDD1 A) {α : Finset ι}
    (hα : α ⊆ domRowSet A) : IsSDD1 (subsetSchur A α) := by
  rw [isSDD1_iff_sdd1DomMargin_pos]
  intro t
  obtain ⟨h1, h2, h3⟩ := sdd1DomMargin_subsetSchur_ge hA hα t
  exact h3.trans_le (h2.trans h1)

end Theorem31

/-! ### 5. Schur complements for $N_2(A) \subseteq \alpha$ -/

section Theorems32And33

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Lower bound on the row-dominance margin of $A/\alpha$ when $N_2(A) \subseteq \alpha$: if $A$ is
an $\mathrm{SDD}_1$ matrix and $N_2(A) \subseteq \alpha$, then for every $t \in \alpha^c$,
`(A / α).rowDomMargin t ≥ ‖A_{t,t}‖ - R^{\alpha^c}_t(A) - ∑_{h ∈ α} (‖A_{t,h}‖ / ‖A_{h,h}‖) P_h(A)
≥ sdd1DomMargin A t > 0`. -/
theorem rowDomMargin_subsetSchur_superset_domRowSet_ge {A : Matrix ι ι K} (hA : IsSDD1 A)
    {α : Finset ι} (hα : domRowSet A ⊆ α) (t : ↥(αᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 -
        ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h ≤
      (subsetSchur A α).rowDomMargin t ∧
    sdd1DomMargin A t.1 ≤
      ‖A t.1 t.1‖ - subsetOffDiagRowSum A (αᶜ) t.1 -
        ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h := by
  have hH_full : A.IsHMatrix := isHMatrix_of_isSDD1 hA
  have hH : (submatrixBlock A α α).IsHMatrix := hH_full.submatrix_of_injective Subtype.val_injective
  let x : ↥α → ℝ := fun v ↦ subsetOffDiagRowSum A (αᶜ) v.1
  let y : ↥α → ℝ := fun v ↦ sdd1RowSum A v.1 / ‖A v.1 v.1‖
  have hy_le_one : ∀ u : ↥α, y u ≤ 1 := fun u ↦
    (sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 hA u.1).le
  have hx_le_My : x ≤ (submatrixBlock A α α).comparisonMatrix *ᵥ y := fun v ↦ by
    rw [comparisonMatrix_submatrixBlock_mulVec_apply]
    have hv_pos : 0 < ‖A v.1 v.1‖ := norm_diag_pos_of_isSDD1 hA v.1
    have hdiag : ‖A v.1 v.1‖ * y v = sdd1RowSum A v.1 := mul_div_cancel₀ _ hv_pos.ne'
    have hsum_split :
        (∑ u ∈ Finset.univ.erase v, ‖A v.1 u.1‖ * y u) =
        (∑ u ∈ Finset.univ.erase v with u.1 ∈ domRowSet A, ‖A v.1 u.1‖ * y u) +
        (∑ u ∈ Finset.univ.erase v with u.1 ∉ domRowSet A, ‖A v.1 u.1‖ * y u) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v)
        (fun u ↦ u.1 ∈ domRowSet A) _).symm
    have hpart1 :
        (∑ u ∈ Finset.univ.erase v with u.1 ∈ domRowSet A, ‖A v.1 u.1‖ * y u) ≤
        subsetScaledRowSum A (domRowSet A) v.1 := by
      rw [subsetScaledRowSum_def]
      have hbij : (∑ u ∈ Finset.univ.erase v with u.1 ∈ domRowSet A,
            ‖A v.1 u.1‖ * (A.offDiagRowSum u.1 / ‖A u.1 u.1‖)) =
          ∑ j ∈ (domRowSet A).erase v.1, ‖A v.1 j‖ * (A.offDiagRowSum j / ‖A j j‖) := by
        refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huv, hu_dom⟩
          exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp huv).1, hu_dom⟩
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hjv, hj_dom⟩
          exact ⟨⟨j, hα hj_dom⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ hjv (congrArg Subtype.val h), Finset.mem_univ _⟩, hj_dom⟩, rfl⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hu_dom : u.1 ∈ domRowSet A := (Finset.mem_filter.mp hu).2
      refine div_le_div_of_nonneg_right ?_ (norm_diag_pos_of_mem_domRowSet hu_dom).le
      exact sdd1RowSum_le_offDiagRowSum A u.1
    have hpart2 :
        (∑ u ∈ Finset.univ.erase v with u.1 ∉ domRowSet A, ‖A v.1 u.1‖ * y u) ≤
        subsetOffDiagRowSum A (α \ domRowSet A) v.1 := by
      rw [subsetOffDiagRowSum_def]
      have hbij : (∑ u ∈ Finset.univ.erase v with u.1 ∉ domRowSet A, ‖A v.1 u.1‖) =
          ∑ j ∈ (α \ domRowSet A).erase v.1, ‖A v.1 j‖ := by
        refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huv, hu_not⟩
          exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp huv).1,
            Finset.mem_sdiff.mpr ⟨u.2, hu_not⟩⟩
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hjv, hj_sdiff⟩
          rcases Finset.mem_sdiff.mp hj_sdiff with ⟨hjα, hj_not⟩
          exact ⟨⟨j, hjα⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ hjv (congrArg Subtype.val h), Finset.mem_univ _⟩, hj_not⟩, rfl⟩
      rw [← hbij]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hy_le_one u)
    have hn1_split : subsetOffDiagRowSum A (nondomRowSet A) v.1 =
        subsetOffDiagRowSum A (α \ domRowSet A) v.1 + subsetOffDiagRowSum A (αᶜ) v.1 := by
      have hunion : (α \ domRowSet A) ∪ αᶜ = nondomRowSet A := by
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, notMem_domRowSet_iff]
        constructor
        · rintro (⟨_, hj1⟩ | hjc)
          · exact hj1
          · exact notMem_domRowSet_iff.mp fun hj2 ↦ hjc (hα hj2)
        · intro hj1
          by_cases hjα : j ∈ α
          · exact Or.inl ⟨hjα, hj1⟩
          · exact Or.inr hjα
      have hdisj : Disjoint (α \ domRowSet A) αᶜ :=
        Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
          (Finset.mem_compl.mp hj2) (Finset.mem_sdiff.mp hj1).1
      rw [← hunion, subsetOffDiagRowSum_union_disjoint A hdisj v.1]
    dsimp only [x]
    rw [hdiag, hsum_split]
    have hp := sdd1RowSum_def A v.1
    linarith
  have hinv_le : ∀ w : ↥α,
      (((submatrixBlock A α α).comparisonMatrix)⁻¹ *ᵥ x) w ≤ y w := fun w ↦
    inv_mulVec_le_of_isNonsingularMMatrix_of_le_mulVec hH.isNonsingularMMatrix hx_le_My w
  have hdelta_le : (∑ u : ↥(αᶜ), schurDelta A α t u) ≤
      ∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h := by
    rw [sum_schurDelta_row_eq]
    have hbij : (∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) =
        ∑ v : ↥α, ‖A t.1 v.1‖ * y v := by
      refine (Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun v _ ↦ ?_).symm
      dsimp only [y]
      ring
    rw [hbij]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hinv_le v) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · linarith [rowDomMargin_subsetSchur_ge_sub_delta_sum hH t, hdelta_le]
  · have hsum_split_alpha :
        (∑ h ∈ α, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) =
        (∑ h ∈ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) +
        (∑ h ∈ α \ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hα]
    have hdom_le_Q :
        (∑ h ∈ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) ≤
        subsetScaledRowSum A (domRowSet A) t.1 := by
      rw [subsetScaledRowSum_def]
      have her : (domRowSet A).erase t.1 = domRowSet A :=
        Finset.erase_eq_of_notMem fun ht_dom ↦ (Finset.mem_compl.mp t.2) (hα ht_dom)
      rw [her]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hhh_pos : 0 < ‖A h h‖ := norm_diag_pos_of_mem_domRowSet hh
      calc (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h
          ≤ (‖A t.1 h‖ / ‖A h h‖) * A.offDiagRowSum h :=
            mul_le_mul_of_nonneg_left (sdd1RowSum_le_offDiagRowSum A h)
              (div_nonneg (norm_nonneg _) hhh_pos.le)
        _ = ‖A t.1 h‖ * (A.offDiagRowSum h / ‖A h h‖) := by ring
    have hsdiff_le_R :
        (∑ h ∈ α \ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h) ≤
        subsetOffDiagRowSum A (α \ domRowSet A) t.1 := by
      rw [subsetOffDiagRowSum_def]
      have her : (α \ domRowSet A).erase t.1 = α \ domRowSet A :=
        Finset.erase_eq_of_notMem fun ht_sdiff ↦
          (Finset.mem_compl.mp t.2) (Finset.mem_sdiff.mp ht_sdiff).1
      rw [her]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hle_one : sdd1RowSum A h / ‖A h h‖ ≤ 1 :=
        (sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 hA h).le
      calc (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h
          = ‖A t.1 h‖ * (sdd1RowSum A h / ‖A h h‖) := by ring
        _ ≤ ‖A t.1 h‖ := mul_le_of_le_one_right (norm_nonneg _) hle_one
    have hn1_split : subsetOffDiagRowSum A (nondomRowSet A) t.1 =
        subsetOffDiagRowSum A (α \ domRowSet A) t.1 + subsetOffDiagRowSum A (αᶜ) t.1 := by
      have hunion : (α \ domRowSet A) ∪ αᶜ = nondomRowSet A := by
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, notMem_domRowSet_iff]
        constructor
        · rintro (⟨_, hj1⟩ | hjc)
          · exact hj1
          · exact notMem_domRowSet_iff.mp fun hj2 ↦ hjc (hα hj2)
        · intro hj1
          by_cases hjα : j ∈ α
          · exact Or.inl ⟨hjα, hj1⟩
          · exact Or.inr hjα
      have hdisj : Disjoint (α \ domRowSet A) αᶜ :=
        Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
          (Finset.mem_compl.mp hj2) (Finset.mem_sdiff.mp hj1).1
      rw [← hunion, subsetOffDiagRowSum_union_disjoint A hdisj t.1]
    rw [sdd1DomMargin_def, sdd1RowSum_def]
    linarith

/-- Lower bound on the row-dominance margin of $A / N_2(A)$: if $A$ is an $\mathrm{SDD}_1$ matrix,
then for every $t \in (N_2(A))^c$,
`(A / N_2(A)).rowDomMargin t ≥ ‖A_{t,t}‖ - R^{N_1}_t(A) - ∑_{h ∈ N_2} (‖A_{t,h}‖ / ‖A_{h,h}‖) P_h(A)
≥ sdd1DomMargin A t > 0`. -/
theorem rowDomMargin_subsetSchur_domRowSet_ge {A : Matrix ι ι K} (hA : IsSDD1 A)
    (t : ↥((domRowSet A)ᶜ)) :
    ‖A t.1 t.1‖ - subsetOffDiagRowSum A (nondomRowSet A) t.1 -
        ∑ h ∈ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h ≤
      (subsetSchur A (domRowSet A)).rowDomMargin t ∧
    sdd1DomMargin A t.1 ≤
      ‖A t.1 t.1‖ - subsetOffDiagRowSum A (nondomRowSet A) t.1 -
        ∑ h ∈ domRowSet A, (‖A t.1 h‖ / ‖A h h‖) * sdd1RowSum A h := by
  simpa [compl_domRowSet] using
    rowDomMargin_subsetSchur_superset_domRowSet_ge hA (Finset.Subset.refl (domRowSet A)) t

/-- Strict row diagonal dominance of $A / \alpha$ whenever $A$ is an $\mathrm{SDD}_1$ matrix and
$N_2(A) \subseteq \alpha$. -/
theorem isStrictlyRowDiagDominant_subsetSchur_of_domRowSet_subset {A : Matrix ι ι K}
    (hA : IsSDD1 A) {α : Finset ι} (hα : domRowSet A ⊆ α) :
    (subsetSchur A α).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  intro t
  obtain ⟨h1, h2⟩ := rowDomMargin_subsetSchur_superset_domRowSet_ge hA hα t
  exact (sdd1DomMargin_pos_of_isSDD1 hA t.1).trans_le (h2.trans h1)

end Theorems32And33

/-! ### 6. Concrete Schur-complement row-partition and $\mathrm{SDD}_1$ preservation examples -/

section ConcreteExamples

private lemma subsetSchur_apply_of_mul_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (α : Finset ι) (c : ι → ι → ℝ)
    (hc : ∀ i ∈ α, ∀ j ∈ α, (∑ k ∈ α, A i k * c k j) = if i = j then 1 else 0)
    (t u : ↥(αᶜ)) :
    subsetSchur A α t u =
      A t.1 u.1 - ∑ i ∈ α, ∑ j ∈ α, A t.1 i * (c i j * A j u.1) := by
  let C : Matrix ↥α ↥α ℝ := Matrix.of fun v w ↦ c v.1 w.1
  have hmul : submatrixBlock A α α * C = 1 := by
    ext v w
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [submatrixBlock_apply, C, Matrix.of_apply, Subtype.ext_iff]
    rw [Finset.sum_coe_sort α (fun k ↦ A v.1 k * c k w.1)]
    exact hc v.1 v.2 w.1 w.2
  have hinv : (submatrixBlock A α α)⁻¹ = C := inv_eq_right_inv hmul
  rw [subsetSchur_apply, hinv, Matrix.mul_apply]
  congr 1
  simp_rw [Matrix.mul_apply, Finset.sum_mul, submatrixBlock_apply, C, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_coe_sort α
    (fun i ↦ ∑ w : ↥α, A t.1 i * c i w.1 * A w.1 u.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_coe_sort α (fun j ↦ A t.1 i * c i j * A j u.1)]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma offDiagRowSum_of_val_eq {ι : Type*} [DecidableEq ι]
    {β : Finset ι} {M : Matrix ↥β ↥β ℝ} {f : ι → ι → ℝ}
    (hM : ∀ t u : ↥β, M t u = f t.1 u.1) (t : ↥β) :
    M.offDiagRowSum t = ∑ j ∈ β.erase t.1, ‖f t.1 j‖ := by
  rw [offDiagRowSum_def]
  refine Finset.sum_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1, u.2⟩
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hjt, hjβ⟩
    exact ⟨⟨j, hjβ⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ hjt (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  · intro u _
    rw [hM t u]

private lemma mem_schurNondomRowSet_of_val_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : Finset ι} {f : ι → ι → ℝ}
    (hf : ∀ t u : ↥(αᶜ), subsetSchur A α t u = f t.1 u.1) (j : ι) :
    j ∈ schurNondomRowSet A α ↔ j ∈ αᶜ ∧ ‖f j j‖ ≤ ∑ k ∈ (αᶜ).erase j, ‖f j k‖ := by
  rw [mem_schurNondomRowSet]
  constructor
  · rintro ⟨hj, hmem⟩
    rw [mem_nondomRowSet, hf, offDiagRowSum_of_val_eq hf] at hmem
    exact ⟨hj, hmem⟩
  · rintro ⟨hj, hle⟩
    refine ⟨hj, ?_⟩
    rw [mem_nondomRowSet, hf, offDiagRowSum_of_val_eq hf]
    exact hle

private lemma mem_schurDomRowSet_of_val_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : Finset ι} {f : ι → ι → ℝ}
    (hf : ∀ t u : ↥(αᶜ), subsetSchur A α t u = f t.1 u.1) (j : ι) :
    j ∈ schurDomRowSet A α ↔ j ∈ αᶜ ∧ ∑ k ∈ (αᶜ).erase j, ‖f j k‖ < ‖f j j‖ := by
  rw [mem_schurDomRowSet]
  constructor
  · rintro ⟨hj, hmem⟩
    rw [mem_domRowSet, hf, offDiagRowSum_of_val_eq hf] at hmem
    exact ⟨hj, hmem⟩
  · rintro ⟨hj, hlt⟩
    refine ⟨hj, ?_⟩
    rw [mem_domRowSet, hf, offDiagRowSum_of_val_eq hf]
    exact hlt

/-- Concrete $5 \times 5$ real matrix illustrating how eliminating a strictly diagonally dominant
pivot transfers a non-diagonally dominant row into the induced strictly diagonally dominant row
set of the Schur complement. -/
def example1Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![2, 0, 1, 0, 0],
              ![1, 5, 1, 1, 0],
              ![0, 0, 3, 0, 0],
              ![1, 0, 0, 2, 1],
              ![0, 2, 0, 1, 2]]

private lemma example1_offDiagRowSum (i : Fin 5) :
    example1Matrix.offDiagRowSum i = ![1, 3, 0, 2, 3] i := by
  fin_cases i <;>
    simp [offDiagRowSum_def, Fin.sum_univ_five, Finset.sum_erase_eq_sub, example1Matrix] <;>
    norm_num

private lemma example1_subsetSchur_apply (t u : ↥(({0} : Finset (Fin 5))ᶜ)) :
    subsetSchur example1Matrix {0} t u =
      example1Matrix t.1 u.1 - example1Matrix t.1 0 * ((1 / 2 : ℝ) * example1Matrix 0 u.1) := by
  have h := subsetSchur_apply_of_mul_eq_ite example1Matrix {0} (fun _ _ ↦ (1 / 2 : ℝ))
    (fun i hi j hj ↦ by
      rcases Finset.mem_singleton.mp hi with rfl
      rcases Finset.mem_singleton.mp hj with rfl
      simp [example1Matrix]) t u
  simpa using h

/-- Row-dominance partitions and exact $4 \times 4$ Schur complement of `example1Matrix` with
respect to $\alpha = \{0\}$: row $3$ moves from $N_1(A) = \{3, 4\}$ into
$\widetilde{N_2} = \{1, 2, 3\}$, leaving $\widetilde{N_1} = \{4\}$. -/
theorem example1_schur_partition :
    nondomRowSet example1Matrix = {3, 4} ∧
    domRowSet example1Matrix = {0, 1, 2} ∧
    schurNondomRowSet example1Matrix {0} = {4} ∧
    schurDomRowSet example1Matrix {0} = {1, 2, 3} ∧
    (subsetSchur example1Matrix {0}).submatrix
        (fun k : Fin 4 ↦ ⟨k.succ, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
          k.succ_ne_zero)⟩)
        (fun l : Fin 4 ↦ ⟨l.succ, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
          l.succ_ne_zero)⟩) =
      Matrix.of ![![5, 1 / 2, 1, 0],
                  ![0, 3, 0, 0],
                  ![0, -1 / 2, 2, 1],
                  ![2, 0, 1, 2]] := by
  have hcompl : ({0} : Finset (Fin 5))ᶜ = {1, 2, 3, 4} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [mem_nondomRowSet, example1_offDiagRowSum]
    fin_cases i <;> simp [example1Matrix] <;> norm_num
  · ext i
    rw [mem_domRowSet, example1_offDiagRowSum]
    fin_cases i <;> simp [example1Matrix] <;> norm_num
  · ext j
    rw [mem_schurNondomRowSet_of_val_eq
      (f := fun i k ↦ example1Matrix i k - example1Matrix i 0 * ((1 / 2 : ℝ) * example1Matrix 0 k))
      example1_subsetSchur_apply, hcompl]
    fin_cases j <;> simp [example1Matrix] <;> norm_num
  · ext j
    rw [mem_schurDomRowSet_of_val_eq
      (f := fun i k ↦ example1Matrix i k - example1Matrix i 0 * ((1 / 2 : ℝ) * example1Matrix 0 k))
      example1_subsetSchur_apply, hcompl]
    fin_cases j <;> simp [example1Matrix] <;> norm_num
  · ext k l
    rw [submatrix_apply, example1_subsetSchur_apply]
    fin_cases k <;> fin_cases l <;> simp [example1Matrix] <;> norm_num

/-- Concrete $6 \times 6$ real $\mathrm{SDD}_1$ matrix illustrating preservation of the
$\mathrm{SDD}_1$ property and induced row partitions on a $4 \times 4$ Schur complement with
respect to a proper subset of $N_2(A)$. -/
def example2Matrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![10, 0, 1, 0, 2, 3],
              ![1, 16, 1, 2, 0, 0],
              ![2, 0, 20, 0, 2, 1],
              ![1, 7, 3, 12, 3, 1],
              ![2, 3, 10, 1, 7, 0],
              ![6, 3, 16, 7, 5, 22]]

private lemma example2_offDiagRowSum (i : Fin 6) :
    example2Matrix.offDiagRowSum i = ![6, 4, 5, 15, 16, 37] i := by
  fin_cases i <;>
    simp [offDiagRowSum_def, Fin.sum_univ_six, Finset.sum_erase_eq_sub, example2Matrix] <;>
    norm_num

private lemma example2_nondomRowSet : nondomRowSet example2Matrix = {3, 4, 5} := by
  ext i
  rw [mem_nondomRowSet, example2_offDiagRowSum]
  fin_cases i <;> simp [example2Matrix] <;> norm_num

private lemma example2_domRowSet : domRowSet example2Matrix = {0, 1, 2} := by
  ext i
  rw [mem_domRowSet, example2_offDiagRowSum]
  fin_cases i <;> simp [example2Matrix] <;> norm_num

private lemma example2_isSDD1 : IsSDD1 example2Matrix := fun i ↦ by
  rw [sdd1RowSum_def, subsetOffDiagRowSum_def, subsetScaledRowSum_def,
    example2_nondomRowSet, example2_domRowSet]
  simp_rw [example2_offDiagRowSum]
  fin_cases i <;>
    simp [example2Matrix] <;>
    norm_num

private noncomputable def example2PivotInv (i j : Fin 6) : ℝ :=
  if i = 0 then (if j = 0 then 1 / 10 else 0)
  else if j = 0 then -1 / 160 else 1 / 16

private lemma example2_subsetSchur_apply (t u : ↥(({0, 1} : Finset (Fin 6))ᶜ)) :
    subsetSchur example2Matrix {0, 1} t u =
      example2Matrix t.1 u.1 -
        ∑ i ∈ ({0, 1} : Finset (Fin 6)), ∑ j ∈ ({0, 1} : Finset (Fin 6)),
          example2Matrix t.1 i * (example2PivotInv i j * example2Matrix j u.1) := by
  refine subsetSchur_apply_of_mul_eq_ite example2Matrix {0, 1} example2PivotInv ?_ t u
  intro i hi j hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [example2PivotInv, example2Matrix]
    · rw [Finset.mem_singleton.mp hj]
      simp [example2PivotInv, example2Matrix]
  · rw [Finset.mem_singleton.mp hi]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [example2PivotInv, example2Matrix]
      norm_num
    · rw [Finset.mem_singleton.mp hj]
      simp [example2PivotInv, example2Matrix]

/-- Verification that `example2Matrix` is $\mathrm{SDD}_1$ with $N_1 = \{3, 4, 5\}$ and
$N_2 = \{0, 1, 2\}$, and that its Schur complement with respect to $\alpha = \{0, 1\}$ has
induced row partition $\widetilde{N_1} = \{4, 5\}$, $\widetilde{N_2} = \{2, 3\}$ and remains
$\mathrm{SDD}_1$. -/
theorem example2_subsetSchur_isSDD1 :
    IsSDD1 example2Matrix ∧
    nondomRowSet example2Matrix = {3, 4, 5} ∧
    domRowSet example2Matrix = {0, 1, 2} ∧
    schurNondomRowSet example2Matrix {0, 1} = {4, 5} ∧
    schurDomRowSet example2Matrix {0, 1} = {2, 3} ∧
    IsSDD1 (subsetSchur example2Matrix {0, 1}) := by
  have hsub : ({0, 1} : Finset (Fin 6)) ⊆ domRowSet example2Matrix := by
    rw [example2_domRowSet]
    decide
  have hcompl : ({0, 1} : Finset (Fin 6))ᶜ = {2, 3, 4, 5} := by decide
  refine ⟨example2_isSDD1, example2_nondomRowSet, example2_domRowSet, ?_, ?_,
    isSDD1_subsetSchur_of_subset_domRowSet example2_isSDD1 hsub⟩
  · ext j
    rw [mem_schurNondomRowSet_of_val_eq
      (f := fun r s ↦ example2Matrix r s -
        ∑ i ∈ ({0, 1} : Finset (Fin 6)), ∑ k ∈ ({0, 1} : Finset (Fin 6)),
          example2Matrix r i * (example2PivotInv i k * example2Matrix k s))
      example2_subsetSchur_apply, hcompl]
    fin_cases j <;>
      simp [example2PivotInv, example2Matrix] <;>
      norm_num
  · ext j
    rw [mem_schurDomRowSet_of_val_eq
      (f := fun r s ↦ example2Matrix r s -
        ∑ i ∈ ({0, 1} : Finset (Fin 6)), ∑ k ∈ ({0, 1} : Finset (Fin 6)),
          example2Matrix r i * (example2PivotInv i k * example2Matrix k s))
      example2_subsetSchur_apply, hcompl]
    fin_cases j <;>
      simp [example2PivotInv, example2Matrix] <;>
      norm_num

end ConcreteExamples

end Papers.arxiv_2504_14308
