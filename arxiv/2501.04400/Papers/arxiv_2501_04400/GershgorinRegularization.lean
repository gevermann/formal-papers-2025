module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2501_04400.CoupledInference

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stability-Promoting Gershgorin Regularization and Eigenvalue Localization

Subsection 3.2 of Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner,
and Karen E. Willcox, *Non-intrusive reduced-order modeling for dynamical systems with spatially
localized features* (`arXiv:2501.04400`), formalized inside `namespace Papers.«arxiv-2501.04400»`:

1. **Tikhonov (`L₂`) regularized OpInf and sFOM least squares**: `opInfTikhonovObjective`,
   `sfomRowTikhonovObjective`, bridged to canonical `Matrix.tikhonovObjective` and
   `Matrix.tikhonovMatrix`, positive definiteness of `D * Dᵀ + η • 1` for `0 < η`, and unique
   closed-form Tikhonov minimizers.
2. **Gershgorin disk theorem and `ℓ¹`/`ℓ²` row-norm bounds**: `gershgorin_mem_rowDisk_real` (via
   `Matrix.gershgorinRowDisk`), `gershgorin_disk_real`, `l1_norm_le_sqrt_card_mul_l2`,
   `gershgorin_disk_l2_bound` (for OpInf `A_RR`), and `gershgorin_disk_sparse_l2_bound` (for sparse
   sFOM `A_FF` restricted to `Q_i`).
3. **Asymptotic linear stability (`Matrix.IsHurwitzStable`) and Gershgorin regularization**:
   sufficiency of left-half-plane Gershgorin disks
   (`gershgorin_left_half_plane_imp_isHurwitzStable`,
   `gershgorin_left_half_plane_imp_tendsto_zero`),
   non-necessity (`exists_isHurwitzStable_not_gershgorin_fin_two`), the Gershgorin-regularized
   objectives `sfomGershgorinObjective` and `opInfGershgorinObjective`, exact normal-equation and
   closed-form minimizer characterizations (`forall_sfomGershgorinObjective_le_iff_normal_eq`,
   `forall_opInfGershgorinObjective_le_iff_eq_closed_form`), the factor-of-`1/2` discrepancy in
   printed equation `\label{soln_gersh}` (`printedGershgorinNormalEq` vs. `sfomGershgorinNormalEq`),
   strict leftward diagonal shift for `0 < η₂`, `Fin 2` stabilization witness, and instability of
   two-way coupled systems despite stable diagonal blocks.

## Main declarations

- `opInfTikhonovObjective`, `sfomRowTikhonovObjective`, `sfomRowTikhonovObjective_eq_tikhonov`,
  `tikhonovMatrix_transpose_toEuclideanLin`, `posDef_mul_transpose_add_smul_one`,
  `forall_sfomRowTikhonovObjective_le_iff_eq_closed_form`,
  `forall_opInfTikhonovObjective_le_iff_eq_closed_form`.
- `gershgorin_mem_rowDisk_real`, `gershgorin_disk_real`, `l1_norm_le_sqrt_card_mul_l2`,
  `gershgorin_disk_l2_bound`, `gershgorin_disk_sparse_l2_bound`.
- `isHurwitzStable_iff_hasEigenvalue`, `gershgorin_left_half_plane_imp_isHurwitzStable`,
  `gershgorin_left_half_plane_imp_tendsto_zero`,
  `gershgorin_l2_left_half_plane_imp_isHurwitzStable`,
  `exists_isHurwitzStable_not_gershgorin_fin_two`, `sfomGershgorinObjective`,
  `sfomGershgorinNormalEq`, `printedGershgorinNormalEq`,
  `forall_sfomGershgorinObjective_le_iff_normal_eq`,
  `exists_printedGershgorinNormalEq_not_minimizer`, `gershgorin_diagonal_shift_lt`,
  `opInfGershgorinObjective`, `forall_opInfGershgorinObjective_le_iff_eq_closed_form`,
  `opInfGershgorin_diagonal_shift_lt`, `exists_gershgorin_regularization_stabilizes_fin_two`,
  `exists_stable_blocks_unstable_coupled_fin_two`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`, Section `\label{sec:dd}`,
  Subsection 3.2):
  - `\label{coupled_reg}`: `opInfTikhonovObjective`, `sfomRowTikhonovObjective`,
    `sfomRowTikhonovObjective_eq_tikhonov`, `tikhonovMatrix_transpose_toEuclideanLin`,
    `posDef_mul_transpose_add_smul_one`, `forall_sfomRowTikhonovObjective_le_iff_eq_closed_form`,
    `forall_opInfTikhonovObjective_le_iff_eq_closed_form`.
  - `\label{gersh_theorem}`, `\label{gersh_2}`, `\label{opinf_ineq}`, `\label{sfom_ineq}`:
    `gershgorin_mem_rowDisk_real`, `gershgorin_disk_real`, `l1_norm_le_sqrt_card_mul_l2`,
    `gershgorin_disk_l2_bound`, `gershgorin_disk_sparse_l2_bound`.
  - `\label{subs:gershreg}`, `\label{eigs_condition}`, `\label{sfom_gersh}`, `\label{soln_gersh}`,
    `\label{fig:gersh}`: `Matrix.IsHurwitzStable`, `isHurwitzStable_iff_hasEigenvalue`,
    `gershgorin_left_half_plane_imp_isHurwitzStable`,
    `gershgorin_left_half_plane_imp_tendsto_zero`,
    `gershgorin_l2_left_half_plane_imp_isHurwitzStable`,
    `exists_isHurwitzStable_not_gershgorin_fin_two`, `sfomGershgorinObjective`,
    `sfomGershgorinNormalEq`, `printedGershgorinNormalEq`,
    `forall_sfomGershgorinObjective_le_iff_normal_eq`,
    `exists_printedGershgorinNormalEq_not_minimizer`, `gershgorin_diagonal_shift_lt`,
    `opInfGershgorinObjective`, `forall_opInfGershgorinObjective_le_iff_eq_closed_form`,
    `opInfGershgorin_diagonal_shift_lt`, `exists_gershgorin_regularization_stabilizes_fin_two`,
    `exists_stable_blocks_unstable_coupled_fin_two`.

## Formalization notes

- **Missing factor of `1/2` in `\label{soln_gersh}`** (`arXiv:2501.04400`, `sfom_opinf.tex`,
  Subsection 3.2.2, line 655): differentiating `\label{sfom_gersh}`
  `‖βᵢᵀ D_{Fᵢ} - dX_F|_i‖₂² + η₁ᵢ ‖βᵢ‖₂² + η₂ᵢ (βᵢ)_m` with respect to `βᵢ` yields
  `2 (D_{Fᵢ} D_{Fᵢ}ᵀ + η₁ᵢ I) βᵢ - 2 D_{Fᵢ} dX_F|_iᵀ + η₂ᵢ e_m = 0`, i.e.,
  `(D_{Fᵢ} D_{Fᵢ}ᵀ + η₁ᵢ I) βᵢ = D_{Fᵢ} dX_F|_iᵀ - (η₂ᵢ / 2) e_m`, whereas `\label{soln_gersh}`
  prints `- η₂ᵢ e_m` (corresponding to penalty `2 η₂ᵢ (βᵢ)_m` in the objective). Both
  `sfomGershgorinNormalEq` and `printedGershgorinNormalEq` are formalized together with the
  counterexample `exists_printedGershgorinNormalEq_not_minimizer`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2501_04400

/-! ### 1. Tikhonov (`L₂`) regularization and general linear-penalty completion of squares -/

/-- Gram matrix `D * Dᵀ + η • 1` is symmetric positive definite whenever `0 < η`. -/
theorem posDef_mul_transpose_add_smul_one {κ τ : Type*} [Finite κ] [Fintype τ] [DecidableEq κ]
    (D : Matrix κ τ ℝ) {η : ℝ} (hη : 0 < η) :
    (D * Dᵀ + η • (1 : Matrix κ κ ℝ)).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_self_mul_conjTranspose_add_smul_one D hη

section TikhonovAndCompletion

variable {κ τ : Type*} [Fintype κ] [Fintype τ]

/-- Tikhonov-regularized rowwise sFOM least-squares objective
`‖WithLp.toLp 2 (D_iᵀ *ᵥ β - dx_i)‖ ^ 2 + η * ‖WithLp.toLp 2 β‖ ^ 2`. -/
noncomputable def sfomRowTikhonovObjective (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ)
    (η : ℝ) : ℝ :=
  sfomRowObjective D_i dx_i β + η * ‖WithLp.toLp 2 β‖ ^ 2

/-- Definitional expansion of `sfomRowTikhonovObjective`. -/
theorem sfomRowTikhonovObjective_def (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) (η : ℝ) :
    sfomRowTikhonovObjective D_i dx_i β η =
      sfomRowObjective D_i dx_i β + η * ‖WithLp.toLp 2 β‖ ^ 2 := rfl

@[simp, grind =] theorem sfomRowTikhonovObjective_zero (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ)
    (β : κ → ℝ) : sfomRowTikhonovObjective D_i dx_i β 0 = sfomRowObjective D_i dx_i β := by
  simp [sfomRowTikhonovObjective_def]

/-- Bridge connecting `sfomRowTikhonovObjective` to canonical `Matrix.tikhonovObjective`. -/
theorem sfomRowTikhonovObjective_eq_tikhonov [DecidableEq κ] (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ)
    (β : κ → ℝ) (η : ℝ) :
    sfomRowTikhonovObjective D_i dx_i β η =
      D_iᵀ.tikhonovObjective (WithLp.toLp 2 dx_i) η (WithLp.toLp 2 β) := by
  rw [sfomRowTikhonovObjective_def, sfomRowObjective_def, Matrix.tikhonovObjective_def]
  congr 1

/-- Bridge connecting canonical `Matrix.tikhonovMatrix` for `D_iᵀ` to the closed-form normal
equation solution `(D_i * D_iᵀ + η • 1)⁻¹ *ᵥ (D_i *ᵥ dx_i)`. -/
theorem tikhonovMatrix_transpose_toEuclideanLin [DecidableEq κ] [DecidableEq τ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (η : ℝ) :
    ((D_iᵀ).tikhonovMatrix η).toEuclideanLin (WithLp.toLp 2 dx_i) =
      WithLp.toLp 2 ((D_i * D_iᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (D_i *ᵥ dx_i)) := by
  ext j
  have hmat : (D_iᵀ).tikhonovMatrix η =
      (D_i * D_iᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ * D_i := by
    simp [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  change ((D_iᵀ).tikhonovMatrix η *ᵥ dx_i) j =
    ((D_i * D_iᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (D_i *ᵥ dx_i)) j
  rw [hmat, Matrix.mulVec_mulVec]

open scoped Matrix.Norms.Frobenius in
/-- Tikhonov-regularized OpInf Frobenius objective `opInfObjective O D dXhat + η * ‖O‖_F ^ 2`. -/
noncomputable def opInfTikhonovObjective {r : Type*} [Fintype r] (O : Matrix r κ ℝ)
    (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (η : ℝ) : ℝ :=
  opInfObjective O D dXhat + η * ‖O‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `opInfTikhonovObjective`. -/
theorem opInfTikhonovObjective_def {r : Type*} [Fintype r] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ)
    (dXhat : Matrix r τ ℝ) (η : ℝ) :
    opInfTikhonovObjective O D dXhat η = opInfObjective O D dXhat + η * ‖O‖ ^ 2 := rfl

@[simp, grind =] theorem opInfTikhonovObjective_zero {r : Type*} [Fintype r] (O : Matrix r κ ℝ)
    (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    opInfTikhonovObjective O D dXhat 0 = opInfObjective O D dXhat := by
  simp [opInfTikhonovObjective_def]

/-- **Quadratic completion-of-squares identity** for regularized linear least squares with
linear penalty `g : κ → ℝ`. -/
private lemma regularized_quad_expansion [DecidableEq κ] (D : Matrix κ τ ℝ) (dx : τ → ℝ)
    (η₁ : ℝ) (g β β_star : κ → ℝ) :
    (sfomRowObjective D dx β + η₁ * ‖WithLp.toLp 2 β‖ ^ 2 + dotProduct g β) -
      (sfomRowObjective D dx β_star + η₁ * ‖WithLp.toLp 2 β_star‖ ^ 2 + dotProduct g β_star) =
      sfomRowObjective D 0 (β - β_star) + η₁ * ‖WithLp.toLp 2 (β - β_star)‖ ^ 2 +
        2 * dotProduct (β - β_star)
          ((D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β_star - D *ᵥ dx + ((1 / 2 : ℝ) • g)) := by
  rw [sfomRowObjective_eq_sum, sfomRowObjective_eq_sum, sfomRowObjective_eq_sum,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.col_apply, Pi.sub_apply, Pi.zero_apply, sub_zero,
    dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdata :
      (∑ s : τ, ((∑ i : κ, β i * D i s) - dx s) ^ 2) -
        (∑ s : τ, ((∑ i : κ, β_star i * D i s) - dx s) ^ 2) =
        (∑ s : τ, (∑ i : κ, (β i - β_star i) * D i s) ^ 2) +
          2 * ∑ i : κ, (β i - β_star i) *
            ((∑ j : κ, (∑ s : τ, D i s * D j s) * β_star j) - ∑ s : τ, D i s * dx s) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ s : τ,
        (((∑ i : κ, β i * D i s) - dx s) ^ 2 - ((∑ i : κ, β_star i * D i s) - dx s) ^ 2) =
          (∑ i : κ, (β i - β_star i) * D i s) ^ 2 +
            2 * ∑ i : κ, (β i - β_star i) *
              (D i s * (∑ j : κ, D j s * β_star j) - D i s * dx s) := by
      intro s
      have hlin : (∑ i : κ, β i * D i s) =
          (∑ i : κ, (β i - β_star i) * D i s) + ∑ i : κ, β_star i * D i s := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcomm : (∑ i : κ, β_star i * D i s) = ∑ j : κ, D j s * β_star j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hlin, hcomm]
      have hsum_mul : (∑ i : κ, (β i - β_star i) * D i s) *
          ((∑ j : κ, D j s * β_star j) - dx s) =
          ∑ i : κ, (β i - β_star i) * (D i s * (∑ j : κ, D j s * β_star j) - D i s * dx s) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith [hsum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    have hinner : (∑ s : τ, D i s * ∑ j : κ, D j s * β_star j) =
        ∑ j : κ, (∑ s : τ, D i s * D j s) * β_star j := by
      calc
        (∑ s : τ, D i s * ∑ j : κ, D j s * β_star j)
            = ∑ s : τ, ∑ j : κ, (D i s * D j s) * β_star j := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : κ, ∑ s : τ, (D i s * D j s) * β_star j := Finset.sum_comm
        _ = ∑ j : κ, (∑ s : τ, D i s * D j s) * β_star j := by
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    exact hinner
  have hreg :
      η₁ * (∑ i : κ, β i ^ 2) - η₁ * (∑ i : κ, β_star i ^ 2) =
        η₁ * (∑ i : κ, (β i - β_star i) ^ 2) +
          2 * ∑ i : κ, (β i - β_star i) *
            ∑ j : κ, (η₁ * if i = j then (1 : ℝ) else 0) * β_star j := by
    have hdiag : ∀ i : κ, (∑ j : κ, (η₁ * if i = j then (1 : ℝ) else 0) * β_star j) =
        η₁ * β_star i := fun i ↦ by simp
    simp_rw [hdiag, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_g :
      (∑ i : κ, g i * β i) - (∑ i : κ, g i * β_star i) =
        2 * ∑ i : κ, (β i - β_star i) * ((1 / 2 : ℝ) * g i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs :
      2 * ∑ i : κ, (β i - β_star i) *
        ((∑ j : κ, ((∑ s : τ, D i s * D j s) + η₁ * if i = j then (1 : ℝ) else 0) * β_star j) -
          (∑ s : τ, D i s * dx s) + (1 / 2 : ℝ) * g i) =
        (2 * ∑ i : κ, (β i - β_star i) *
          ((∑ j : κ, (∑ s : τ, D i s * D j s) * β_star j) - ∑ s : τ, D i s * dx s)) +
        (2 * ∑ i : κ, (β i - β_star i) *
          ∑ j : κ, (η₁ * if i = j then (1 : ℝ) else 0) * β_star j) +
        (2 * ∑ i : κ, (β i - β_star i) * ((1 / 2 : ℝ) * g i)) := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  linarith

/-- **Global minimizer characterization for regularized linear least squares**: for any `η₁ ≥ 0`,
`β_star` minimizes `sfomRowObjective D dx β + η₁ * ‖β‖₂² + g ⬝ᵥ β` iff
`(D * Dᵀ + η₁ • 1) *ᵥ β_star = D *ᵥ dx - (1 / 2 : ℝ) • g`. -/
theorem forall_regularized_le_iff_normal_eq [DecidableEq κ] (D : Matrix κ τ ℝ) (dx : τ → ℝ)
    {η₁ : ℝ} (hη₁ : 0 ≤ η₁) (g β_star : κ → ℝ) :
    (∀ β : κ → ℝ,
      sfomRowObjective D dx β_star + η₁ * ‖WithLp.toLp 2 β_star‖ ^ 2 + dotProduct g β_star ≤
        sfomRowObjective D dx β + η₁ * ‖WithLp.toLp 2 β‖ ^ 2 + dotProduct g β) ↔
      (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β_star = D *ᵥ dx - ((1 / 2 : ℝ) • g) := by
  let r_vec : κ → ℝ :=
    (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β_star - D *ᵥ dx + ((1 / 2 : ℝ) • g)
  constructor
  · intro hmin
    have hzero : ∀ v : κ → ℝ, dotProduct v r_vec = 0 := by
      intro v
      let q : ℝ := sfomRowObjective D 0 v + η₁ * ‖WithLp.toLp 2 v‖ ^ 2
      have hq_nonneg : 0 ≤ q :=
        add_nonneg (sfomRowObjective_nonneg D 0 v) (mul_nonneg hη₁ (sq_nonneg _))
      by_contra hne
      let t : ℝ := -(dotProduct v r_vec) / (q + 1)
      have hstep := hmin (β_star + t • v)
      have hexp := regularized_quad_expansion D dx η₁ g (β_star + t • v) β_star
      have hdiff : (β_star + t • v) - β_star = t • v := add_sub_cancel_left β_star (t • v)
      rw [hdiff] at hexp
      have hhom : sfomRowObjective D 0 (t • v) + η₁ * ‖WithLp.toLp 2 (t • v)‖ ^ 2 = t ^ 2 * q := by
        simp only [q, sfomRowObjective_eq_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
          smul_dotProduct, smul_eq_mul, Pi.zero_apply, sub_zero, mul_pow, Pi.smul_apply]
        have hs1 : (∑ s : τ, t ^ 2 * (v ⬝ᵥ D.col s) ^ 2) =
            t ^ 2 * ∑ s : τ, (v ⬝ᵥ D.col s) ^ 2 := by rw [← Finset.mul_sum]
        have hs2 : η₁ * ∑ i : κ, t ^ 2 * v i ^ 2 = t ^ 2 * (η₁ * ∑ i : κ, v i ^ 2) := by
          rw [← Finset.mul_sum]; ring
        rw [hs1, hs2]; ring
      have hdot : dotProduct (t • v) r_vec = t * dotProduct v r_vec := by
        rw [smul_dotProduct, smul_eq_mul]
      rw [hhom, hdot] at hexp
      have hneg : t ^ 2 * q + 2 * (t * dotProduct v r_vec) < 0 := by
        have hq1 : 0 < q + 1 := by linarith
        have hsq_pos : 0 < (dotProduct v r_vec) ^ 2 := sq_pos_of_ne_zero hne
        have hid : t ^ 2 * q + 2 * (t * dotProduct v r_vec) =
            -((dotProduct v r_vec) ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
          dsimp [t]; field_simp; ring
        rw [hid]; exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hq1)
      linarith
    ext i
    have hi : r_vec i = 0 := by
      simpa [dotProduct, Pi.single_apply] using hzero (Pi.single i 1)
    dsimp [r_vec] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro hnorm β
    have hexp := regularized_quad_expansion D dx η₁ g β β_star
    have hr0 : (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β_star - D *ᵥ dx + ((1 / 2 : ℝ) • g) = 0 := by
      rw [hnorm]; abel
    rw [hr0, dotProduct_zero, mul_zero, add_zero] at hexp
    have hnonneg : 0 ≤ sfomRowObjective D 0 (β - β_star) +
        η₁ * ‖WithLp.toLp 2 (β - β_star)‖ ^ 2 :=
      add_nonneg (sfomRowObjective_nonneg D 0 _) (mul_nonneg hη₁ (sq_nonneg _))
    linarith

/-- **Closed-form Tikhonov solution for sFOM**: for `0 < η`, `β` minimizes
`sfomRowTikhonovObjective D_i dx_i · η` iff `β = (D_i * D_iᵀ + η • 1)⁻¹ *ᵥ (D_i *ᵥ dx_i)`. -/
theorem forall_sfomRowTikhonovObjective_le_iff_eq_closed_form [DecidableEq κ] (D_i : Matrix κ τ ℝ)
    (dx_i : τ → ℝ) {η : ℝ} (hη : 0 < η) (β : κ → ℝ) :
    (∀ γ : κ → ℝ, sfomRowTikhonovObjective D_i dx_i β η ≤ sfomRowTikhonovObjective D_i dx_i γ η) ↔
      β = (D_i * D_iᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (D_i *ᵥ dx_i) := by
  have hiff := forall_regularized_le_iff_normal_eq D_i dx_i hη.le 0 β
  simp only [smul_zero, sub_zero] at hiff
  have hdot0 : ∀ γ : κ → ℝ, dotProduct (0 : κ → ℝ) γ = 0 := fun _ ↦ zero_dotProduct _
  simp_rw [hdot0, add_zero] at hiff
  rw [sfomRowTikhonovObjective_def]
  simp only [sfomRowTikhonovObjective_def]
  rw [hiff]
  have hdet : IsUnit (D_i * D_iᵀ + η • (1 : Matrix κ κ ℝ)).det :=
    (posDef_mul_transpose_add_smul_one D_i hη).det_pos.ne'.isUnit
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma row_tikhonov_closed_form_eq {r : Type*} [DecidableEq κ] (D : Matrix κ τ ℝ)
    (dXhat : Matrix r τ ℝ) (η : ℝ) (i : r) :
    (dXhat * Dᵀ * (D * Dᵀ + η • (1 : Matrix κ κ ℝ))⁻¹) i =
      (D * Dᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (D *ᵥ dXhat i) := by
  let M := D * Dᵀ + η • (1 : Matrix κ κ ℝ)
  have hM_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1; ext a b
    simp [M, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ k : κ, (∑ s : τ, dXhat i s * D k s) * M⁻¹ k j
        = ∑ k : κ, M⁻¹ j k * ∑ s : τ, D k s * dXhat i s := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hjk : M⁻¹ j k = M⁻¹ k j := by
              have := congrFun (congrFun hM_symm k) j; simpa using this
            rw [hjk, mul_comm]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

section OpInfTikhonovClosedForm

open scoped Matrix.Norms.Frobenius

/-- **Closed-form Tikhonov solution for OpInf**: for `0 < η`, `O : Matrix r κ ℝ` minimizes
`opInfTikhonovObjective · D dXhat η` iff `O = dXhat * Dᵀ * (D * Dᵀ + η • 1)⁻¹`. -/
theorem forall_opInfTikhonovObjective_le_iff_eq_closed_form {r : Type*} [Fintype r] [DecidableEq κ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) {η : ℝ} (hη : 0 < η) :
    (∀ P : Matrix r κ ℝ,
      opInfTikhonovObjective O D dXhat η ≤ opInfTikhonovObjective P D dXhat η) ↔
      O = dXhat * Dᵀ * (D * Dᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ := by
  have hdecomp : ∀ P : Matrix r κ ℝ,
      opInfTikhonovObjective P D dXhat η =
        ∑ i : r, sfomRowTikhonovObjective D (dXhat i) (P i) η := by
    intro P
    rw [opInfTikhonovObjective_def, opInfObjective_def, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [sfomRowTikhonovObjective_def, sfomRowObjective_eq_sum, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by simp
  constructor
  · intro hmin
    classical
    have hrow : ∀ i : r, O i = (D * Dᵀ + η • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ (D *ᵥ dXhat i) := by
      intro i
      rw [← forall_sfomRowTikhonovObjective_le_iff_eq_closed_form D (dXhat i) hη]
      intro γ
      let P : Matrix r κ ℝ := fun a b ↦ if a = i then γ b else O a b
      have hle := hmin P
      rw [hdecomp, hdecomp] at hle
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
      have herase : ∀ j ∈ Finset.univ.erase i,
          sfomRowTikhonovObjective D (dXhat j) (P j) η =
            sfomRowTikhonovObjective D (dXhat j) (O j) η := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hrow_eq : P j = O j := by ext b; simp [P, hji]
        rw [hrow_eq]
      rw [Finset.sum_congr rfl herase] at hle
      have hPi : P i = γ := by ext b; simp [P]
      rw [hPi] at hle
      linarith
    ext i j
    rw [hrow i, ← row_tikhonov_closed_form_eq D dXhat η i]
  · rintro rfl P
    rw [hdecomp, hdecomp]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (forall_sfomRowTikhonovObjective_le_iff_eq_closed_form D (dXhat i) hη _).mpr
      (row_tikhonov_closed_form_eq D dXhat η i) (P i)

end OpInfTikhonovClosedForm

end TikhonovAndCompletion

/-! ### 2. Gershgorin disk theorem and `ℓ¹`/`ℓ²` row-norm eigenvalue bounds -/

section GershgorinBounds

variable {n : Type*} [Fintype n]

/-- **Gershgorin row-disk membership (`\label{gersh_theorem}`)**: every complex eigenvalue `μ : ℂ`
of `A : Matrix n n ℝ` lies in some complex row Gershgorin disk
`(A.map Complex.ofReal).gershgorinRowDisk i`. -/
theorem gershgorin_mem_rowDisk_real [DecidableEq n] (A : Matrix n n ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ∃ i : n, μ ∈ (A.map Complex.ofReal).gershgorinRowDisk i :=
  Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ

/-- **Gershgorin disk theorem for real matrices (`\label{gersh_theorem}`)**: every complex
eigenvalue `μ : ℂ` of `A : Matrix n n ℝ` lies in at least one row Gershgorin disk
`|μ - A_{i,i}| ≤ ∑_{j ≠ i} |A_{i,j}|`. -/
theorem gershgorin_disk_real [DecidableEq n] (A : Matrix n n ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ∃ i : n, ‖μ - (A i i : ℂ)‖ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  obtain ⟨i, hi⟩ := gershgorin_mem_rowDisk_real A hμ
  rw [Matrix.mem_gershgorinRowDisk_iff] at hi
  refine ⟨i, ?_⟩
  simpa [Matrix.offDiagRowSum_def, Complex.norm_real, Real.norm_eq_abs] using hi

/-- **Cauchy–Schwarz `ℓ¹ ≤ √n ‖·‖₂` bound (`\label{gersh_2}`)**: for any vector `v : n → ℝ`,
`∑ j, |v j| ≤ Real.sqrt (Fintype.card n) * ‖WithLp.toLp 2 v‖`. -/
theorem l1_norm_le_sqrt_card_mul_l2 (v : n → ℝ) :
    ∑ j : n, |v j| ≤ Real.sqrt (Fintype.card n) * ‖WithLp.toLp 2 v‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : n ↦ (1 : ℝ)) (fun j : n ↦ |v j|)
  have hones : Real.sqrt (∑ _ : n, (1 : ℝ) ^ 2) = Real.sqrt (Fintype.card n) := by simp
  have hl2 : Real.sqrt (∑ j : n, |v j| ^ 2) = ‖WithLp.toLp 2 v‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
  rw [← hones, ← hl2]
  simpa [one_mul] using hcs

/-- **`L₂` row-norm Gershgorin bound (`\label{gersh_2}`, `\label{opinf_ineq}`)**: every complex
eigenvalue `μ` of `A : Matrix n n ℝ` satisfies `‖μ - A_{i,i}‖ ≤ √|n| * ‖A_{i,:}‖₂` for some `i`. -/
theorem gershgorin_disk_l2_bound [DecidableEq n] (A : Matrix n n ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ∃ i : n, ‖μ - (A i i : ℂ)‖ ≤ Real.sqrt (Fintype.card n) * ‖WithLp.toLp 2 (A i)‖ := by
  obtain ⟨i, hi⟩ := gershgorin_disk_real A hμ
  refine ⟨i, hi.trans ?_⟩
  have hl1 : ∑ j ∈ Finset.univ.erase i, |A i j| ≤ ∑ j : n, |A i j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
  exact hl1.trans (l1_norm_le_sqrt_card_mul_l2 (A i))

/-- **Sparse sFOM `L₂` row-norm Gershgorin bound (`\label{sfom_ineq}`)**: if row `i` of `A_FF` is
supported on `Q_i : Finset n`, its Gershgorin radius is bounded by
`√(Q_i.card) * ‖A_FF_{i,Q_i}‖₂`. -/
theorem gershgorin_disk_sparse_l2_bound [DecidableEq n] (A_FF : Matrix n n ℝ) {i : n}
    {Q_i : Finset n} (hsupp : ∀ j ∉ Q_i, A_FF i j = 0) :
    ∑ j ∈ Finset.univ.erase i, |A_FF i j| ≤
      Real.sqrt Q_i.card * ‖WithLp.toLp 2 (restrictRow A_FF i Q_i)‖ := by
  have hsum_eq : ∑ j : n, |A_FF i j| = ∑ q : Q_i, |restrictRow A_FF i Q_i q| := by
    rw [← Finset.sum_subset (Finset.subset_univ Q_i) (fun j _ hj ↦ by simp [hsupp j hj])]
    symm; exact Finset.sum_coe_sort Q_i (fun j ↦ |A_FF i j|)
  have hl1 : ∑ j ∈ Finset.univ.erase i, |A_FF i j| ≤ ∑ j : n, |A_FF i j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
  refine hl1.trans ?_
  rw [hsum_eq]
  simpa using l1_norm_le_sqrt_card_mul_l2 (restrictRow A_FF i Q_i)

end GershgorinBounds

/-! ### 3. Hurwitz stability and Gershgorin regularization (`\label{subs:gershreg}`) -/

section HurwitzAndGershgorinReg

/-- **Asymptotic linear stability (`\label{eigs_condition}`)**: canonical `Matrix.IsHurwitzStable`
is equivalent to every complex eigenvalue of `Matrix.toLin' (A.map Complex.ofReal)` lying in the
open left half-plane `μ.re < 0`. -/
theorem isHurwitzStable_iff_hasEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A.IsHurwitzStable ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ → μ.re < 0 := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h μ hμ
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    exact h μ v hv_ne (by
      change (A.map Complex.ofReal) *ᵥ v = μ • v
      simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv_eig)
  · intro h μ v hv hMv
    apply h μ
    rw [Module.End.hasEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
    push Not
    refine ⟨v, ?_, hv⟩
    rw [Module.End.mem_eigenspace_iff]
    change (A.map Complex.ofReal) *ᵥ v = μ • v
    exact hMv

/-- **Gershgorin strict left-half-plane sufficiency**: if `A_{i,i} + ∑_{j ≠ i} |A_{i,j}| < 0` for
every row `i`, then `A` is Hurwitz-stable (`Matrix.IsHurwitzStable A`). -/
theorem gershgorin_left_half_plane_imp_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : ∀ i : n, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| < 0) :
    A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_hasEigenvalue]
  intro μ hμ
  obtain ⟨i, hi⟩ := gershgorin_disk_real A hμ
  have hre : μ.re - A i i ≤ ‖μ - (A i i : ℂ)‖ := by
    simpa using Complex.re_le_norm (μ - (A i i : ℂ))
  linarith [h i]

/-- **Asymptotic trajectory stability from Gershgorin disks (`\label{eigs_condition}`)**: if every
row Gershgorin disk of `A` lies in the open left half-plane, then every global linear trajectory
`IsLinearTrajectoryOn A x Set.univ` decays to `0` as `t → +∞`. -/
theorem gershgorin_left_half_plane_imp_tendsto_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : ∀ i : n, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| < 0)
    {x : ℝ → n → ℝ} (hx : IsLinearTrajectoryOn A x Set.univ) :
    Tendsto x atTop (𝓝 0) :=
  (gershgorin_left_half_plane_imp_isHurwitzStable h).tendsto_atTop_zero fun t ↦
    hasDerivAt_pi.2 (hx t (Set.mem_univ t))

/-- **Row-`L₂` Gershgorin sufficiency**: if `A_{i,i} + √|n| * ‖A_{i,:}‖₂ < 0` for every row `i`,
then `A` is Hurwitz-stable (`Matrix.IsHurwitzStable A`). -/
theorem gershgorin_l2_left_half_plane_imp_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ}
    (h : ∀ i : n, A i i + Real.sqrt (Fintype.card n) * ‖WithLp.toLp 2 (A i)‖ < 0) :
    A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_hasEigenvalue]
  intro μ hμ
  obtain ⟨i, hi⟩ := gershgorin_disk_l2_bound A hμ
  have hre : μ.re - A i i ≤ ‖μ - (A i i : ℂ)‖ := by
    simpa using Complex.re_le_norm (μ - (A i i : ℂ))
  linarith [h i]

/-- **Sufficient but not necessary (`line 636`)**: `Matrix.of ![![-1, 4], ![-1, -1]]` is
Hurwitz-stable (eigenvalues `-1 ± 2i` have real part `-1 < 0`), yet its row-0 Gershgorin disk
extends to `+3 > 0`. -/
theorem exists_isHurwitzStable_not_gershgorin_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHurwitzStable ∧ ¬ (∀ i : Fin 2, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| < 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then -1 else 4) else -1
  refine ⟨A, ?_, ?_⟩
  · rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv hMv
    have hker : (A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact hMv
    have hdet : (A.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
    have hchar : ((-1 : ℂ) - μ) * ((-1 : ℂ) - μ) - (4 : ℂ) * (-1 : ℂ) = 0 := by
      simpa [A, Matrix.det_fin_two] using hdet
    have hsq : (μ + 1) ^ 2 = -4 := by linear_combination hchar
    have hre_sq : (μ.re + 1) ^ 2 - μ.im ^ 2 = -4 := by
      have := congrArg Complex.re hsq
      simp [sq] at this; linarith
    have him_sq : 2 * (μ.re + 1) * μ.im = 0 := by
      have := congrArg Complex.im hsq
      simp [sq] at this; linarith
    rcases mul_eq_zero.mp him_sq with h1 | him0
    · rcases mul_eq_zero.mp h1 with h2 | hre1
      · norm_num at h2
      · linarith
    · exfalso; rw [him0] at hre_sq; nlinarith [sq_nonneg (μ.re + 1)]
  · intro hall
    have h0 := hall 0
    simp [A, Fin.sum_univ_two] at h0

/-- **Gershgorin-regularized least-squares objective (`\label{sfom_gersh}`)**:
`‖WithLp.toLp 2 (D_iᵀ *ᵥ β - dx_i)‖ ^ 2 + η₁ * ‖WithLp.toLp 2 β‖ ^ 2 + η₂ * β m`. -/
noncomputable def sfomGershgorinObjective {κ τ : Type*} [Fintype κ] [Fintype τ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) (η₁ η₂ : ℝ) (β : κ → ℝ) : ℝ :=
  sfomRowObjective D_i dx_i β + η₁ * ‖WithLp.toLp 2 β‖ ^ 2 + η₂ * β m

/-- Definitional expansion of `sfomGershgorinObjective`. -/
theorem sfomGershgorinObjective_def {κ τ : Type*} [Fintype κ] [Fintype τ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) (η₁ η₂ : ℝ) (β : κ → ℝ) :
    sfomGershgorinObjective D_i dx_i m η₁ η₂ β =
      sfomRowObjective D_i dx_i β + η₁ * ‖WithLp.toLp 2 β‖ ^ 2 + η₂ * β m := rfl

@[simp, grind =] theorem sfomGershgorinObjective_zero_right {κ τ : Type*} [Fintype κ] [Fintype τ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) (η₁ : ℝ) (β : κ → ℝ) :
    sfomGershgorinObjective D_i dx_i m η₁ 0 β = sfomRowTikhonovObjective D_i dx_i β η₁ := by
  simp [sfomGershgorinObjective_def, sfomRowTikhonovObjective_def]

/-- Exact normal equation `(D_i * D_iᵀ + η₁ • 1) *ᵥ β = D_i *ᵥ dx_i - (η₂ / 2) • Pi.single m 1`
for `sfomGershgorinObjective`. -/
def sfomGershgorinNormalEq {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) (η₁ η₂ : ℝ) (β : κ → ℝ) : Prop :=
  (D_i * D_iᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β = D_i *ᵥ dx_i - (η₂ / 2 : ℝ) • Pi.single m 1

/-- Printed equation `\label{soln_gersh}`
`(D_i * D_iᵀ + η₁ • 1) *ᵥ β = D_i *ᵥ dx_i - η₂ • Pi.single m 1`. -/
def printedGershgorinNormalEq {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) (η₁ η₂ : ℝ) (β : κ → ℝ) : Prop :=
  (D_i * D_iᵀ + η₁ • (1 : Matrix κ κ ℝ)) *ᵥ β = D_i *ᵥ dx_i - η₂ • Pi.single m 1

/-- **Global minimizer characterization for Gershgorin regularization**: for `0 ≤ η₁`, `β`
minimizes `sfomGershgorinObjective D_i dx_i m η₁ η₂` iff
`sfomGershgorinNormalEq D_i dx_i m η₁ η₂ β`. -/
theorem forall_sfomGershgorinObjective_le_iff_normal_eq {κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (η₂ : ℝ) (β : κ → ℝ) :
    (∀ γ : κ → ℝ,
      sfomGershgorinObjective D_i dx_i m η₁ η₂ β ≤ sfomGershgorinObjective D_i dx_i m η₁ η₂ γ) ↔
      sfomGershgorinNormalEq D_i dx_i m η₁ η₂ β := by
  have hdot : ∀ γ : κ → ℝ, dotProduct (η₂ • Pi.single m (1 : ℝ)) γ = η₂ * γ m := by
    intro γ
    simp [dotProduct, Pi.smul_apply, Pi.single_apply]
  have hobj : ∀ γ : κ → ℝ, sfomGershgorinObjective D_i dx_i m η₁ η₂ γ =
      sfomRowObjective D_i dx_i γ + η₁ * ‖WithLp.toLp 2 γ‖ ^ 2 +
        dotProduct (η₂ • Pi.single m (1 : ℝ)) γ := fun γ ↦ by
    rw [sfomGershgorinObjective_def, hdot]
  simp_rw [hobj]
  rw [forall_regularized_le_iff_normal_eq D_i dx_i hη₁ (η₂ • Pi.single m 1) β,
    sfomGershgorinNormalEq, smul_smul]
  ring_nf

/-- **Erratum counterexample for `\label{soln_gersh}`**: for `0 < η₁` and `η₂ ≠ 0`, any solution
to the printed equation `printedGershgorinNormalEq` fails to minimize `sfomGershgorinObjective`
(for `D = 0, dx = 0, η₁ = 1, η₂ = 2`, the printed solution `β = -2 e_0` gives objective
`0 > -1`). -/
theorem exists_printedGershgorinNormalEq_not_minimizer :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (dx : Fin 2 → ℝ) (β_print β_opt : Fin 2 → ℝ),
      printedGershgorinNormalEq D dx 0 1 2 β_print ∧
      sfomGershgorinObjective D dx 0 1 2 β_opt < sfomGershgorinObjective D dx 0 1 2 β_print := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 0
  let dx : Fin 2 → ℝ := 0
  let β_print : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 0
  let β_opt : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  refine ⟨D, dx, β_print, β_opt, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [D, dx, β_print, Matrix.mulVec, dotProduct]
  · simp [sfomGershgorinObjective_def, sfomRowObjective_eq_sum, EuclideanSpace.norm_sq_eq,
      D, dx, β_print, β_opt]
    norm_num

/-- **Leftward diagonal shift (`\label{fig:gersh}`)**: for `0 < η₁` and `0 < η₂`, the unique
minimizer `β(η₁, η₂)` of `sfomGershgorinObjective` has strictly smaller `m`-th (diagonal) entry
than the Tikhonov minimizer `β(η₁, 0)`. -/
theorem gershgorin_diagonal_shift_lt {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (m : κ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    let M := D_i * D_iᵀ + η₁ • (1 : Matrix κ κ ℝ)
    (M⁻¹ *ᵥ (D_i *ᵥ dx_i - (η₂ / 2 : ℝ) • Pi.single m 1)) m <
      (M⁻¹ *ᵥ (D_i *ᵥ dx_i)) m := by
  intro M
  have hM : M.PosDef := posDef_mul_transpose_add_smul_one D_i hη₁
  have hMinv : M⁻¹.PosDef := hM.inv
  let em0 : κ →₀ ℝ := Finsupp.single m 1
  have hem_ne : em0 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hdiag_pos : 0 < M⁻¹ m m := by
    have hp := hMinv.2 hem_ne
    simpa [em0] using hp
  have hlin : (M⁻¹ *ᵥ (D_i *ᵥ dx_i - (η₂ / 2 : ℝ) • Pi.single m 1)) m =
      (M⁻¹ *ᵥ (D_i *ᵥ dx_i)) m - (η₂ / 2) * M⁻¹ m m := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hm : (M⁻¹ *ᵥ Pi.single m (1 : ℝ)) m = M⁻¹ m m := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hm]
  change (M⁻¹ *ᵥ (D_i *ᵥ dx_i - (η₂ / 2 : ℝ) • Pi.single m 1)) m < (M⁻¹ *ᵥ (D_i *ᵥ dx_i)) m
  rw [hlin]
  nlinarith

section OpInfGershgorin

open scoped Matrix.Norms.Frobenius

/-- **Gershgorin-regularized OpInf objective (`lines 638, 674, 812, 888`)**: Tikhonov-regularized
OpInf Frobenius objective plus linear diagonal penalty `η₂ * ∑ i, O i (diagIdx i)` promoting
negative diagonal entries in the linear reduced operator `A_RR` while leaving nonlinear, input, and
constant columns unpenalized by `η₂`. -/
noncomputable def opInfGershgorinObjective {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (diagIdx : r → κ)
    (η₁ η₂ : ℝ) : ℝ :=
  opInfTikhonovObjective O D dXhat η₁ + η₂ * ∑ i : r, O i (diagIdx i)

/-- Definitional expansion of `opInfGershgorinObjective`. -/
theorem opInfGershgorinObjective_def {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (diagIdx : r → κ)
    (η₁ η₂ : ℝ) :
    opInfGershgorinObjective O D dXhat diagIdx η₁ η₂ =
      opInfTikhonovObjective O D dXhat η₁ + η₂ * ∑ i : r, O i (diagIdx i) := rfl

@[simp, grind =] theorem opInfGershgorinObjective_zero_right {r κ τ : Type*} [Fintype r]
    [Fintype κ] [Fintype τ] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ)
    (diagIdx : r → κ) (η₁ : ℝ) :
    opInfGershgorinObjective O D dXhat diagIdx η₁ 0 = opInfTikhonovObjective O D dXhat η₁ := by
  simp [opInfGershgorinObjective_def]

/-- Rowwise decomposition of `opInfGershgorinObjective` into `sfomGershgorinObjective`. -/
theorem opInfGershgorinObjective_eq_sum_sfomGershgorinObjective {r κ τ : Type*} [Fintype r]
    [Fintype κ] [Fintype τ] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ)
    (diagIdx : r → κ) (η₁ η₂ : ℝ) :
    opInfGershgorinObjective O D dXhat diagIdx η₁ η₂ =
      ∑ i : r, sfomGershgorinObjective D (dXhat i) (diagIdx i) η₁ η₂ (O i) := by
  rw [opInfGershgorinObjective_def, opInfTikhonovObjective_def, opInfObjective_def,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [sfomGershgorinObjective_def, sfomRowObjective_eq_sum, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by simp

private lemma row_gershgorin_closed_form_eq {r κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (diagIdx : r → κ) (η₁ η₂ : ℝ) (i : r) :
    ((dXhat * Dᵀ - (η₂ / 2 : ℝ) • Matrix.of fun a k ↦ if k = diagIdx a then (1 : ℝ) else 0) *
        (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ))⁻¹) i =
      (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ
        (D *ᵥ dXhat i - (η₂ / 2 : ℝ) • Pi.single (diagIdx i) (1 : ℝ)) := by
  let M := D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)
  have hM_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1; ext a b
    simp [M, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.transpose_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjk : M⁻¹ j k = M⁻¹ k j := by simpa using congrFun (congrFun hM_symm k) j
  rw [hjk, mul_comm]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- **Closed-form Gershgorin solution for OpInf (`lines 638, 812, 888`)**: for `0 < η₁`,
`O : Matrix r κ ℝ` globally minimizes `opInfGershgorinObjective · D dXhat diagIdx η₁ η₂` iff
`O = (dXhat * Dᵀ - (η₂ / 2) • E_diag) * (D * Dᵀ + η₁ • 1)⁻¹`, where `E_diag` has `1` at each
`(i, diagIdx i)` and `0` elsewhere. -/
theorem forall_opInfGershgorinObjective_le_iff_eq_closed_form {r κ τ : Type*} [Fintype r]
    [Fintype κ] [Fintype τ] [DecidableEq κ] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ)
    (dXhat : Matrix r τ ℝ) (diagIdx : r → κ) {η₁ : ℝ} (hη₁ : 0 < η₁) (η₂ : ℝ) :
    (∀ P : Matrix r κ ℝ,
      opInfGershgorinObjective O D dXhat diagIdx η₁ η₂ ≤
        opInfGershgorinObjective P D dXhat diagIdx η₁ η₂) ↔
      O = (dXhat * Dᵀ - (η₂ / 2 : ℝ) • Matrix.of fun i k ↦ if k = diagIdx i then (1 : ℝ) else 0) *
        (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ))⁻¹ := by
  have hrow_iff : ∀ (i : r) (β : κ → ℝ),
      (∀ γ : κ → ℝ,
        sfomGershgorinObjective D (dXhat i) (diagIdx i) η₁ η₂ β ≤
          sfomGershgorinObjective D (dXhat i) (diagIdx i) η₁ η₂ γ) ↔
        β = (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ
          (D *ᵥ dXhat i - (η₂ / 2 : ℝ) • Pi.single (diagIdx i) 1) := by
    intro i β
    rw [forall_sfomGershgorinObjective_le_iff_normal_eq D (dXhat i) (diagIdx i) hη₁.le η₂ β,
      sfomGershgorinNormalEq]
    have hdet : IsUnit (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)).det :=
      (posDef_mul_transpose_add_smul_one D hη₁).det_pos.ne'.isUnit
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    · rintro rfl
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  constructor
  · intro hmin
    classical
    have hrow : ∀ i : r, O i = (D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ))⁻¹ *ᵥ
        (D *ᵥ dXhat i - (η₂ / 2 : ℝ) • Pi.single (diagIdx i) 1) := by
      intro i
      rw [← hrow_iff i]
      intro γ
      let P : Matrix r κ ℝ := fun a b ↦ if a = i then γ b else O a b
      have hle := hmin P
      rw [opInfGershgorinObjective_eq_sum_sfomGershgorinObjective,
        opInfGershgorinObjective_eq_sum_sfomGershgorinObjective,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
      have herase : ∀ j ∈ Finset.univ.erase i,
          sfomGershgorinObjective D (dXhat j) (diagIdx j) η₁ η₂ (P j) =
            sfomGershgorinObjective D (dXhat j) (diagIdx j) η₁ η₂ (O j) := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hrow_eq : P j = O j := by ext b; simp [P, hji]
        rw [hrow_eq]
      rw [Finset.sum_congr rfl herase] at hle
      have hPi : P i = γ := by ext b; simp [P]
      rw [hPi] at hle
      linarith
    ext i j
    rw [hrow i, ← row_gershgorin_closed_form_eq D dXhat diagIdx η₁ η₂ i]
  · rintro rfl P
    rw [opInfGershgorinObjective_eq_sum_sfomGershgorinObjective,
      opInfGershgorinObjective_eq_sum_sfomGershgorinObjective]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (hrow_iff i _).mpr (row_gershgorin_closed_form_eq D dXhat diagIdx η₁ η₂ i) (P i)

/-- **OpInf leftward diagonal shift (`lines 638, 812`)**: for `0 < η₁` and `0 < η₂`, the unique
minimizer `O_gersh` of `opInfGershgorinObjective` has strictly smaller `(i, diagIdx i)` entry than
the Tikhonov minimizer `O_tikh = dXhat * Dᵀ * (D * Dᵀ + η₁ • 1)⁻¹`. -/
theorem opInfGershgorin_diagonal_shift_lt {r κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (diagIdx : r → κ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (i : r) :
    let M := D * Dᵀ + η₁ • (1 : Matrix κ κ ℝ)
    ((dXhat * Dᵀ - (η₂ / 2 : ℝ) • Matrix.of fun a k ↦ if k = diagIdx a then (1 : ℝ) else 0) *
        M⁻¹) i (diagIdx i) <
      (dXhat * Dᵀ * M⁻¹) i (diagIdx i) := by
  intro M
  have hshift := gershgorin_diagonal_shift_lt D (dXhat i) (diagIdx i) hη₁ hη₂
  have h1 : ((dXhat * Dᵀ - (η₂ / 2 : ℝ) •
      Matrix.of fun a k ↦ if k = diagIdx a then (1 : ℝ) else 0) * M⁻¹) i (diagIdx i) =
      (M⁻¹ *ᵥ (D *ᵥ dXhat i - (η₂ / 2 : ℝ) • Pi.single (diagIdx i) 1)) (diagIdx i) := by
    simpa [M] using congrFun (row_gershgorin_closed_form_eq D dXhat diagIdx η₁ η₂ i) (diagIdx i)
  have h2 : (dXhat * Dᵀ * M⁻¹) i (diagIdx i) = (M⁻¹ *ᵥ (D *ᵥ dXhat i)) (diagIdx i) := by
    simpa [M] using congrFun (row_tikhonov_closed_form_eq D dXhat η₁ i) (diagIdx i)
  rw [h1, h2]
  exact hshift

end OpInfGershgorin

/-- **Stabilization witness (`\label{fig:gersh}`)**: on `Fin 2`, pure Tikhonov regularization
(`η₁ = 1, η₂ = 0`) on unstable training data yields an unstable operator (`λ = 1 > 0`), whereas
adding Gershgorin regularization (`η₁ = 1, η₂ = 6`) shifts all Gershgorin disks into `Re(λ) < 0`. -/
theorem exists_gershgorin_regularization_stabilizes_fin_two :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (dX : Matrix (Fin 2) (Fin 2) ℝ),
      let M : Matrix (Fin 2) (Fin 2) ℝ := D * Dᵀ + (1 : ℝ) • 1
      let A_tikh : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i ↦ M⁻¹ *ᵥ (D *ᵥ dX i)
      let A_gersh : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i ↦ M⁻¹ *ᵥ (D *ᵥ dX i - (6 / 2 : ℝ) • Pi.single i 1)
      ¬ A_tikh.IsHurwitzStable ∧ A_gersh.IsHurwitzStable := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let dX : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  refine ⟨D, dX, ?_, ?_⟩
  · intro hstab
    have hM1 : (D * Dᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.smul_apply, smul_eq_mul] <;> norm_num
    have hAtikh : (Matrix.of fun i : Fin 2 ↦
        (D * Dᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (D *ᵥ dX i)) = 1 := by
      rw [hM1]
      have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
        apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, dX, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
    change Matrix.IsHurwitzStable (Matrix.of fun i : Fin 2 ↦
        (D * Dᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (D *ᵥ dX i)) at hstab
    rw [hAtikh, Matrix.isHurwitzStable_iff_forall_eigenvector] at hstab
    have hlt := hstab 1 (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by
      ext i; fin_cases i <;> simp)
    norm_num at hlt
  · have hM1 : (D * Dᵀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.smul_apply, smul_eq_mul] <;> norm_num
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine gershgorin_left_half_plane_imp_isHurwitzStable fun i ↦ ?_
    simp only [Matrix.of_apply]
    rw [hM1, hinv]
    fin_cases i <;>
      simp [D, dX, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] <;> norm_num

/-- **Coupled stability non-guarantee (`line 674`)**: even when both diagonal blocks `A_RR` and
`A_FF` are Hurwitz-stable, the two-way coupled matrix `Matrix.fromBlocks ARR ARF AFR AFF` with
`ARR = AFF = [-1]` and `AFR = ARF = [2]` has eigenvalue `1 > 0`. -/
theorem exists_stable_blocks_unstable_coupled_fin_two :
    ∃ (ARR AFF AFR ARF : Matrix (Fin 1) (Fin 1) ℝ),
      ARR.IsHurwitzStable ∧ AFF.IsHurwitzStable ∧
        ¬ (Matrix.fromBlocks ARR ARF AFR AFF).IsHurwitzStable := by
  let ARR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let AFF : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let AFR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let ARF : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  refine ⟨ARR, AFF, AFR, ARF, ?_, ?_, ?_⟩
  · refine gershgorin_left_half_plane_imp_isHurwitzStable fun i ↦ ?_
    fin_cases i; simp [ARR]
  · refine gershgorin_left_half_plane_imp_isHurwitzStable fun i ↦ ?_
    fin_cases i; simp [AFF]
  · intro hstab
    let C := Matrix.fromBlocks ARR ARF AFR AFF
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hstab
    have hlt := hstab 1 (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl 0))) (by
      ext i; rcases i with i | i <;> fin_cases i <;>
        simp [ARR, AFF, AFR, ARF, Matrix.mulVec, dotProduct] <;> norm_num)
    norm_num at hlt

end HurwitzAndGershgorinReg

end Papers.arxiv_2501_04400
