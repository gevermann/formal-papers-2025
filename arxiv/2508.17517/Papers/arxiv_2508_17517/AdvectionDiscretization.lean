module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Card

/-!
# 2D Steady Advection PDE, Upwind Discretization, and Wavefront Efficiency

Formalization of the continuous 2D steady constant-direction advection equation, its structured
upwind finite-difference discretization, lower-triangular Gauss–Seidel sweep exactness, grid-aligned
1D decoupling, 2D KBA pencil wavefront parallel efficiency, and concrete benchmark witnesses.

## Main declarations

- **Continuous advection PDE**: `advectionDomain`, `inflowLeftBoundary`, `inflowBottomBoundary`,
  `inflowBoundary`, `advectionOp`, `characteristicTime`,
  `eq_characteristic_exit_of_advectionOp_eq_zero`, `advection_eq_zero_of_inflow_zero`,
  `advection_eq_zero_of_hasFDerivAt_of_inflow_zero`, `advection_uniqueness`.
- **Upwind FD discretization and scaling**: `upwindFDMatrix`, `upwindFDNormalized`,
  `diagonal_smul_upwindFDMatrix_uniform`, `diagonal_inv_mul_upwindFDMatrix`,
  `rectangular_weak_scaling_step_sizes`.
- **Triangularity, dominance, invertibility, and single-sweep exactness**:
  `upwindFDMatrix_isLowerTriangular`, `upwindFDMatrix_mem_lowerTriangularSparsity`,
  `upwindFDMatrix_offDiagRowSum`, `upwindFDMatrix_rowDomMargin`,
  `upwindFDMatrix_isRowDiagDominant`, `upwindFDMatrix_not_isStrictlyRowDiagDominant`,
  `upwindFDMatrix_det`, `upwindFDMatrix_isUnit`, `upwindFDMatrix_strictUpperNegPart`,
  `upwindFDMatrix_gaussSeidelMatrix`, `upwindFDMatrix_gaussSeidel_one_sweep_exact`,
  `upwindFDMatrix_mulVec_gaussSeidel_one_sweep`.
- **Grid-aligned decoupling**: `upwindFDMatrix_vy_zero_mem_blockDiagSparsity`,
  `upwindFDMatrix_vy_zero_slice_eq_lowerBidiag`, `upwindFDMatrix_vy_zero_slice_isLowerBidiagonal`,
  `upwindFDMatrix_vy_zero_slice_isTridiagonal`, `upwindFDMatrix_vx_zero_mem_blockDiagSparsity`,
  `upwindFDMatrix_vx_zero_slice_eq_lowerBidiag`, `upwindFDMatrix_vx_zero_slice_isLowerBidiagonal`,
  `upwindFDMatrix_vx_zero_slice_isTridiagonal`.
- **KBA wavefront parallel efficiency**: `kbaActiveRanks`, `kbaActiveRanks_eq_self_iff`,
  `sum_kbaActiveRanks_eq_sq`, `kbaTotalActiveWork`, `kbaTotalRankStages`, `kba2DEfficiency`,
  `kba2DEfficiency_eq_one_half_add`, `kba2DEfficiency_le`, `kba2DEfficiency_gt_half_and_le_one`,
  `kba2DEfficiency_not_le_half`, `kba2DEfficiency_four_not_le_half`,
  `tendsto_kba2DEfficiency_atTop`.
- **Non-vacuity witnesses**: `upwindFD_piDivFour_witness`, `upwindFD_sqrtTwoThirds_witness`,
  `kba_four_ranks_witness`.

## Source correspondence

- `paper.tex` (`arXiv:2508.17517`):
  - Section 1 (Introduction, steady constant-direction advection and inflow boundary condition):
    `advectionDomain`, `inflowBoundary`, `advectionOp`, `advection_eq_zero_of_inflow_zero`.
  - Section 1.1 (Lower-triangular sparsity, single Gauss–Seidel sweep exactness, and 2D KBA
    pencil wavefront efficiency): `upwindFDMatrix_isLowerTriangular`,
    `upwindFDMatrix_isRowDiagDominant`, `upwindFDMatrix_not_isStrictlyRowDiagDominant`,
    `upwindFDMatrix_gaussSeidel_one_sweep_exact`, `kbaActiveRanks`, `kba2DEfficiency`,
    `kba2DEfficiency_eq_one_half_add`, `kba2DEfficiency_le`, `kba2DEfficiency_not_le_half`,
    `kba2DEfficiency_four_not_le_half`, `tendsto_kba2DEfficiency_atTop`.
  - Section 3 (Results, mesh-resolution non-dimensionalization, direction dependence, and
    rectangular weak scaling): `upwindFDNormalized`, `diagonal_smul_upwindFDMatrix_uniform`,
    `upwindFDMatrix_vy_zero_slice_isTridiagonal`, `upwindFDMatrix_vx_zero_slice_isTridiagonal`,
    `rectangular_weak_scaling_step_sizes`, `upwindFD_piDivFour_witness`,
    `upwindFD_sqrtTwoThirds_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2508_17517

/-! ### 1. Continuous 2D steady constant-direction advection PDE -/

section ContinuousPDE

/-- The closed rectangular spatial domain `[0, L_x] × [0, L_y]` in `ℝ²`. -/
def advectionDomain (Lx Ly : ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 Lx ∧ x 1 ∈ Set.Icc 0 Ly}

/-- Definitional expansion of `advectionDomain`. -/
theorem advectionDomain_def (Lx Ly : ℝ) :
    advectionDomain Lx Ly = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 Lx ∧ x 1 ∈ Set.Icc 0 Ly} := rfl

/-- Membership characterization for `advectionDomain`. -/
@[simp, grind =] theorem mem_advectionDomain_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ advectionDomain Lx Ly ↔ (0 ≤ x 0 ∧ x 0 ≤ Lx) ∧ (0 ≤ x 1 ∧ x 1 ≤ Ly) := Iff.rfl

/-- The left inflow face `{x ∈ [0, L_x] × [0, L_y] | x_0 = 0}` for `v_x > 0`. -/
def inflowLeftBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) :=
  {x ∈ advectionDomain Lx Ly | x 0 = 0}

/-- Definitional expansion of `inflowLeftBoundary`. -/
theorem inflowLeftBoundary_def (Lx Ly : ℝ) :
    inflowLeftBoundary Lx Ly = {x ∈ advectionDomain Lx Ly | x 0 = 0} := rfl

/-- Membership characterization for `inflowLeftBoundary`. -/
@[simp, grind =] theorem mem_inflowLeftBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowLeftBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 0 = 0 := Iff.rfl

/-- The bottom inflow face `{x ∈ [0, L_x] × [0, L_y] | x_1 = 0}` for `v_y > 0`. -/
def inflowBottomBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) :=
  {x ∈ advectionDomain Lx Ly | x 1 = 0}

/-- Definitional expansion of `inflowBottomBoundary`. -/
theorem inflowBottomBoundary_def (Lx Ly : ℝ) :
    inflowBottomBoundary Lx Ly = {x ∈ advectionDomain Lx Ly | x 1 = 0} := rfl

/-- Membership characterization for `inflowBottomBoundary`. -/
@[simp, grind =] theorem mem_inflowBottomBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowBottomBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 1 = 0 := Iff.rfl

/-- The inflow boundary `{x ∈ [0, L_x] × [0, L_y] | x_0 = 0 ∨ x_1 = 0}` for positive
velocity components `v_x > 0` and `v_y > 0`. -/
def inflowBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) :=
  {x ∈ advectionDomain Lx Ly | x 0 = 0 ∨ x 1 = 0}

/-- Definitional expansion of `inflowBoundary`. -/
theorem inflowBoundary_def (Lx Ly : ℝ) :
    inflowBoundary Lx Ly = {x ∈ advectionDomain Lx Ly | x 0 = 0 ∨ x 1 = 0} := rfl

/-- Membership characterization for `inflowBoundary`. -/
@[simp, grind =] theorem mem_inflowBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ (x 0 = 0 ∨ x 1 = 0) := Iff.rfl

/-- The inflow boundary decomposes as the union of the left and bottom inflow faces. -/
theorem inflowBoundary_eq_union (Lx Ly : ℝ) :
    inflowBoundary Lx Ly = inflowLeftBoundary Lx Ly ∪ inflowBottomBoundary Lx Ly := by
  ext x; simp [and_or_left]

/-- Every point of `inflowBoundary Lx Ly` lies in `advectionDomain Lx Ly`. -/
theorem inflowBoundary_subset_advectionDomain (Lx Ly : ℝ) :
    inflowBoundary Lx Ly ⊆ advectionDomain Lx Ly := fun _ hx ↦ hx.1

/-- The steady constant-direction advection differential operator `v · ∇u` evaluated via the
Fréchet derivative `fderiv ℝ u x v`. -/
noncomputable def advectionOp (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ u x v

/-- Definitional formula for `advectionOp`. -/
theorem advectionOp_def (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    advectionOp v u = fun x ↦ fderiv ℝ u x v := rfl

/-- Pointwise evaluation of `advectionOp`. -/
@[simp, grind =] theorem advectionOp_apply (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : advectionOp v u x = fderiv ℝ u x v := rfl

/-- Backward characteristic travel time `min (x_0 / v_0) (x_1 / v_1)` from `x` to the inflow
boundary along `-v`. -/
noncomputable def characteristicTime (v x : Fin 2 → ℝ) : ℝ :=
  min (x 0 / v 0) (x 1 / v 1)

/-- Definitional formula for `characteristicTime`. -/
theorem characteristicTime_def (v x : Fin 2 → ℝ) :
    characteristicTime v x = min (x 0 / v 0) (x 1 / v 1) := rfl

private lemma advectionDomain_mem_nhds_of_interior {Lx Ly : ℝ} {y : Fin 2 → ℝ}
    (hy0 : y 0 ∈ Set.Ioo 0 Lx) (hy1 : y 1 ∈ Set.Ioo 0 Ly) :
    advectionDomain Lx Ly ∈ nhds y := by
  let U : Set (Fin 2 → ℝ) := {z | z 0 ∈ Set.Ioo 0 Lx ∧ z 1 ∈ Set.Ioo 0 Ly}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have hU_sub : U ⊆ advectionDomain Lx Ly := fun z hz ↦
    ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds ⟨hy0, hy1⟩) hU_sub

/-- For `v_0 > 0`, `v_1 > 0`, and `x ∈ [0, L_x] × [0, L_y]`, the backward characteristic segment
`{x - t • v | 0 ≤ t ≤ characteristicTime v x}` remains inside `advectionDomain Lx Ly`. -/
theorem characteristic_ray_mem_advectionDomain {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (characteristicTime v x)) :
    x - t • v ∈ advectionDomain Lx Ly := by
  have hx' := mem_advectionDomain_iff.mp hx
  have ht0 : t * v 0 ≤ x 0 :=
    (mul_le_mul_of_nonneg_right (ht.2.trans (min_le_left _ _)) hv0.le).trans_eq
      (div_mul_cancel₀ _ hv0.ne')
  have ht1 : t * v 1 ≤ x 1 :=
    (mul_le_mul_of_nonneg_right (ht.2.trans (min_le_right _ _)) hv1.le).trans_eq
      (div_mul_cancel₀ _ hv1.ne')
  refine mem_advectionDomain_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ht.1, hv0]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ht.1, hv1]

/-- At `0 < t < characteristicTime v x`, the backward characteristic point `x - t • v` lies
strictly in the open interior `(0, L_x) × (0, L_y)`. -/
theorem characteristic_ray_mem_interior {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (characteristicTime v x)) :
    (x - t • v) 0 ∈ Set.Ioo 0 Lx ∧ (x - t • v) 1 ∈ Set.Ioo 0 Ly := by
  have hx' := mem_advectionDomain_iff.mp hx
  have ht0 : t * v 0 < x 0 :=
    (mul_lt_mul_of_pos_right (ht.2.trans_le (min_le_left _ _)) hv0).trans_eq
      (div_mul_cancel₀ _ hv0.ne')
  have ht1 : t * v 1 < x 1 :=
    (mul_lt_mul_of_pos_right (ht.2.trans_le (min_le_right _ _)) hv1).trans_eq
      (div_mul_cancel₀ _ hv1.ne')
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · linarith
  · nlinarith [ht.1, hv0]
  · linarith
  · nlinarith [ht.1, hv1]

/-- At `t_0 = characteristicTime v x`, the backward characteristic hits `inflowBoundary Lx Ly`. -/
theorem characteristic_exit_mem_inflowBoundary {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly) :
    x - characteristicTime v x • v ∈ inflowBoundary Lx Ly := by
  have hx' := mem_advectionDomain_iff.mp hx
  have ht0_nn : 0 ≤ characteristicTime v x :=
    le_min (div_nonneg hx'.1.1 hv0.le) (div_nonneg hx'.2.1 hv1.le)
  refine mem_inflowBoundary_iff.mpr
    ⟨characteristic_ray_mem_advectionDomain hv0 hv1 hx ⟨ht0_nn, le_rfl⟩, ?_⟩
  rcases le_total (x 0 / v 0) (x 1 / v 1) with hmin | hmin
  · left
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, characteristicTime_def, min_eq_left hmin]
    rw [div_mul_cancel₀ _ hv0.ne', sub_self]
  · right
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, characteristicTime_def, min_eq_right hmin]
    rw [div_mul_cancel₀ _ hv1.ne', sub_self]

/-- **Characteristic invariance on the open interior**: if `u` is `DifferentiableOn` on
`advectionDomain Lx Ly` and `advectionOp v u = 0` on the open interior `(0, L_x) × (0, L_y)` for
`v_0 > 0, v_1 > 0`, then `u x = u (x - characteristicTime v x • v)` for every
`x ∈ advectionDomain Lx Ly`. -/
theorem eq_characteristic_exit_of_advectionOp_eq_zero_interior {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly → advectionOp v u y = 0)
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) :
    u x = u (x - characteristicTime v x • v) := by
  set t₀ : ℝ := characteristicTime v x
  have hx' := mem_advectionDomain_iff.mp hx
  have ht₀_nn : 0 ≤ t₀ := le_min (div_nonneg hx'.1.1 hv0.le) (div_nonneg hx'.2.1 hv1.le)
  rcases eq_or_lt_of_le ht₀_nn with ht₀_zero | ht₀_pos
  · rw [← ht₀_zero, zero_smul, sub_zero]
  · let g : ℝ → Fin 2 → ℝ := fun t ↦ x - t • v
    have hg_cont : Continuous g := by fun_prop
    have hg_maps : Set.MapsTo g (Set.Icc 0 t₀) (advectionDomain Lx Ly) := fun t ht ↦
      characteristic_ray_mem_advectionDomain hv0 hv1 hx ht
    have hcomp_cont : ContinuousOn (u ∘ g) (Set.Icc 0 t₀) :=
      hu_diff.continuousOn.comp hg_cont.continuousOn hg_maps
    have hcomp_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt (u ∘ g) 0 t := by
      intro t ht
      have h_int := characteristic_ray_mem_interior hv0 hv1 hx ht
      have hy_dom : g t ∈ advectionDomain Lx Ly :=
        hg_maps (Set.Ioo_subset_Icc_self ht)
      have hu_diff_at : DifferentiableAt ℝ u (g t) :=
        (hu_diff (g t) hy_dom).differentiableAt
          (advectionDomain_mem_nhds_of_interior h_int.1 h_int.2)
      have hg_deriv : HasDerivAt (fun s : ℝ ↦ x - s • v) (0 - (1 : ℝ) • v) t :=
        (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v)
      have hderiv := hu_diff_at.hasFDerivAt.comp_hasDerivAt t hg_deriv
      have hpde_zero : (fderiv ℝ u (g t)) (0 - (1 : ℝ) • v) = 0 := by
        rw [zero_sub, one_smul, map_neg, ← advectionOp_apply, hu_pde (g t) h_int.1 h_int.2,
          neg_zero]
      rwa [hpde_zero] at hderiv
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (u ∘ g) (fun _ ↦ 0) ht₀_pos hcomp_cont
      hcomp_deriv
    have hsub : (u ∘ g) t₀ - (u ∘ g) 0 = 0 := by
      have hne : t₀ - 0 ≠ 0 := sub_ne_zero.mpr ht₀_pos.ne'
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    have heq : (u ∘ g) 0 = (u ∘ g) t₀ := (sub_eq_zero.mp hsub).symm
    simpa [g, t₀] using heq

/-- **Characteristic invariance**: if `u` is `DifferentiableOn` on `advectionDomain Lx Ly` and
`advectionOp v u = 0` on `advectionDomain Lx Ly` for `v_0 > 0, v_1 > 0`, then `u x` equals its
value at the backward characteristic inflow exit point `x - characteristicTime v x • v`. -/
theorem eq_characteristic_exit_of_advectionOp_eq_zero {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) :
    u x = u (x - characteristicTime v x • v) :=
  eq_characteristic_exit_of_advectionOp_eq_zero_interior hv0 hv1 hu_diff
    (fun y hy0 hy1 ↦ hu_pde y ⟨Set.Ioo_subset_Icc_self hy0, Set.Ioo_subset_Icc_self hy1⟩) hx

/-- **Characteristic uniqueness / zero-inflow theorem**: if `u` is `DifferentiableOn` on
`advectionDomain Lx Ly`, `advectionOp v u = 0` on `advectionDomain Lx Ly` with `v_0 > 0, v_1 > 0`,
and `u = 0` on `inflowBoundary Lx Ly`, then `u = 0` everywhere on `advectionDomain Lx Ly`. -/
theorem advection_eq_zero_of_inflow_zero {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    (hu_bc : ∀ y ∈ inflowBoundary Lx Ly, u y = 0) :
    ∀ x ∈ advectionDomain Lx Ly, u x = 0 := fun x hx ↦ by
  rw [eq_characteristic_exit_of_advectionOp_eq_zero hv0 hv1 hu_diff hu_pde hx]
  exact hu_bc _ (characteristic_exit_mem_inflowBoundary hv0 hv1 hx)

/-- Variant of `advection_eq_zero_of_inflow_zero` phrased with pointwise `HasFDerivAt` on
`advectionDomain Lx Ly`. -/
theorem advection_eq_zero_of_hasFDerivAt_of_inflow_zero {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    {u : (Fin 2 → ℝ) → ℝ} (hu_fderiv : ∀ x ∈ advectionDomain Lx Ly, HasFDerivAt u (fderiv ℝ u x) x)
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    (hu_bc : ∀ y ∈ inflowBoundary Lx Ly, u y = 0) :
    ∀ x ∈ advectionDomain Lx Ly, u x = 0 :=
  advection_eq_zero_of_inflow_zero hv0 hv1
    (fun x hx ↦ (hu_fderiv x hx).differentiableAt.differentiableWithinAt) hu_pde hu_bc

/-- **Uniqueness for the steady inhomogeneous advection BVP**: two `DifferentiableOn` solutions
with identical `advectionOp v` values on `advectionDomain Lx Ly` and identical inflow data on
`inflowBoundary Lx Ly` agree everywhere on `advectionDomain Lx Ly`. -/
theorem advection_uniqueness {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    {u₁ u₂ : (Fin 2 → ℝ) → ℝ}
    (hu₁ : DifferentiableOn ℝ u₁ (advectionDomain Lx Ly))
    (hu₂ : DifferentiableOn ℝ u₂ (advectionDomain Lx Ly))
    (hpde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u₁ y = advectionOp v u₂ y)
    (hbc : ∀ y ∈ inflowBoundary Lx Ly, u₁ y = u₂ y) :
    ∀ x ∈ advectionDomain Lx Ly, u₁ x = u₂ x := by
  intro x hx
  have hdiff : DifferentiableOn ℝ (u₁ - u₂) (advectionDomain Lx Ly) := hu₁.sub hu₂
  have hpde_int : ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly →
      advectionOp v (u₁ - u₂) y = 0 := by
    intro y hy0 hy1
    have hy : y ∈ advectionDomain Lx Ly :=
      ⟨Set.Ioo_subset_Icc_self hy0, Set.Ioo_subset_Icc_self hy1⟩
    have hy_nhds := advectionDomain_mem_nhds_of_interior hy0 hy1
    have hd₁ : DifferentiableAt ℝ u₁ y := (hu₁ y hy).differentiableAt hy_nhds
    have hd₂ : DifferentiableAt ℝ u₂ y := (hu₂ y hy).differentiableAt hy_nhds
    rw [advectionOp_apply, fderiv_sub hd₁ hd₂, sub_apply,
      ← advectionOp_apply, ← advectionOp_apply, hpde y hy, sub_self]
  have hchar := eq_characteristic_exit_of_advectionOp_eq_zero_interior hv0 hv1 hdiff hpde_int hx
  have hbc_exit : (u₁ - u₂) (x - characteristicTime v x • v) = 0 :=
    sub_eq_zero.mpr (hbc _ (characteristic_exit_mem_inflowBoundary hv0 hv1 hx))
  exact sub_eq_zero.mp (hchar.trans hbc_exit)

end ContinuousPDE

/-! ### 2. Structured upwind finite-difference matrix and scaling -/

section UpwindMatrix

/-- Upwind finite-difference discretization matrix for steady 2D advection on an `N_x × N_y`
structured grid indexed lexicographically by `Fin N_x ×ₗ Fin N_y`, with mesh steps `h_x, h_y`
and velocity `(v_x, v_y)`. -/
noncomputable def upwindFDMatrix (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    Matrix (Fin Nx ×ₗ Fin Ny) (Fin Nx ×ₗ Fin Ny) ℝ :=
  Matrix.of fun p q ↦
    if p = q then vx / hx + vy / hy
    else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
      -(vx / hx)
    else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
      -(vy / hy)
    else 0

/-- Definitional expansion of `upwindFDMatrix`. -/
theorem upwindFDMatrix_def (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx vy =
      Matrix.of fun p q ↦
        if p = q then vx / hx + vy / hy
        else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
          -(vx / hx)
        else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
          -(vy / hy)
        else 0 := rfl

/-- Entrywise formula for `upwindFDMatrix`. -/
theorem upwindFDMatrix_apply (Nx Ny : ℕ) (hx hy vx vy : ℝ) (p q : Fin Nx ×ₗ Fin Ny) :
    upwindFDMatrix Nx Ny hx hy vx vy p q =
      if p = q then vx / hx + vy / hy
      else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
        -(vx / hx)
      else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
        -(vy / hy)
      else 0 := rfl

/-- Diagonal entries of `upwindFDMatrix` equal `v_x / h_x + v_y / h_y`. -/
@[simp, grind =] theorem upwindFDMatrix_apply_self (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) :
    upwindFDMatrix Nx Ny hx hy vx vy p p = vx / hx + vy / hy := by
  simp [upwindFDMatrix_apply]

/-- Diagonal vector of `upwindFDMatrix`. -/
theorem upwindFDMatrix_diag (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).diag p = vx / hx + vy / hy := by
  simp [Matrix.diag_apply]

/-- West-neighbor subdiagonal entries of `upwindFDMatrix` equal `-(v_x / h_x)`. -/
theorem upwindFDMatrix_apply_west {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1) (hj : (ofLex p).2 = (ofLex q).2) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = -(vx / hx) := by
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  rw [upwindFDMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hpq
  · rfl
  · rw [h3.1] at hi; omega
  · exact absurd ⟨hi, hj⟩ h2

/-- South-neighbor subdiagonal entries of `upwindFDMatrix` equal `-(v_y / h_y)`. -/
theorem upwindFDMatrix_apply_south {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : (ofLex p).1 = (ofLex q).1) (hj : ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = -(vy / hy) := by
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  rw [upwindFDMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hpq
  · rw [hi] at h2; omega
  · rfl
  · exact absurd ⟨hi, hj⟩ h3

/-- All entries of `upwindFDMatrix` outside the diagonal, west neighbor, and south neighbor
vanish. -/
theorem upwindFDMatrix_apply_of_ne {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hdiag : p ≠ q)
    (hwest : ¬(((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2))
    (hsouth : ¬((ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1)) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = 0 := by
  simp only [upwindFDMatrix_apply, hdiag, hwest, hsouth, ↓reduceIte]

/-- Non-dimensionalized upwind finite-difference stencil matrix with scaled weights `α, β` on
unit grid spacing `h_x = h_y = 1`. -/
noncomputable def upwindFDNormalized (Nx Ny : ℕ) (α β : ℝ) :
    Matrix (Fin Nx ×ₗ Fin Ny) (Fin Nx ×ₗ Fin Ny) ℝ :=
  upwindFDMatrix Nx Ny 1 1 α β

/-- Definitional formula for `upwindFDNormalized`. -/
theorem upwindFDNormalized_def (Nx Ny : ℕ) (α β : ℝ) :
    upwindFDNormalized Nx Ny α β = upwindFDMatrix Nx Ny 1 1 α β := rfl

/-- Diagonal entries of `upwindFDNormalized` equal `α + β`. -/
@[simp, grind =] theorem upwindFDNormalized_apply_self (Nx Ny : ℕ) (α β : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) :
    upwindFDNormalized Nx Ny α β p p = α + β := by
  simp [upwindFDNormalized_def]

/-- Scaling the uniform-grid matrix `upwindFDMatrix Nx Ny h h vx vy` on the left by `h • 1`
non-dimensionalizes the stencil to `upwindFDNormalized Nx Ny vx vy`, independent of `h`. -/
theorem diagonal_smul_upwindFDMatrix_uniform (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) (vx vy : ℝ) :
    Matrix.diagonal (fun _ ↦ h) * upwindFDMatrix Nx Ny h h vx vy =
      upwindFDNormalized Nx Ny vx vy := by
  ext p q
  rw [Matrix.diagonal_mul, upwindFDNormalized_def, upwindFDMatrix_apply, upwindFDMatrix_apply]
  split_ifs <;> simp [div_one]; all_goals field_simp

/-- Row-wise diagonal scaling by `(v_x / h_x + v_y / h_y)⁻¹` transforms any nonzero-diagonal
`upwindFDMatrix` into the unit-diagonal normalized stencil `upwindFDNormalized Nx Ny α β` with
`α + β = 1`. -/
theorem diagonal_inv_mul_upwindFDMatrix (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hd : vx / hx + vy / hy ≠ 0) :
    let d := vx / hx + vy / hy
    Matrix.diagonal (fun _ ↦ d⁻¹) * upwindFDMatrix Nx Ny hx hy vx vy =
        upwindFDNormalized Nx Ny ((vx / hx) / d) ((vy / hy) / d) ∧
      (vx / hx) / d + (vy / hy) / d = 1 := by
  intro d
  refine ⟨?_, by rw [← add_div, div_self hd]⟩
  ext p q
  rw [Matrix.diagonal_mul, upwindFDNormalized_def, upwindFDMatrix_apply, upwindFDMatrix_apply]
  split_ifs
  · simp only [div_one]; rw [inv_mul_cancel₀ hd, ← add_div, div_self hd]
  · simp only [div_one]; ring
  · simp only [div_one]; ring
  · ring

/-- In the rectangular weak-scaling family with fixed `x`-resolution and domain length
`(L_x, N_x)` and proportional `y`-scaling `(k * L_y, k * N_y)`, the grid step `h_y` stays
constant and matches `h_x` when `L_x / N_x = L_y / N_y`. -/
theorem rectangular_weak_scaling_step_sizes {Lx Ly : ℝ} {Nx Ny k : ℕ}
    (hk : (k : ℝ) ≠ 0) (hxy : Lx / Nx = Ly / Ny) :
    ((k : ℝ) * Ly) / ((k : ℝ) * Ny) = Lx / Nx := by
  rw [mul_div_mul_left _ _ hk, hxy]

end UpwindMatrix

/-! ### 3. Lower-triangularity, diagonal dominance, invertibility, and Gauss–Seidel exactness -/

section TriangularAndGaussSeidel

/-- Every `upwindFDMatrix` is lower triangular with respect to `Prod.Lex` on
`Fin N_x ×ₗ Fin N_y`. -/
theorem upwindFDMatrix_isLowerTriangular (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsLowerTriangular := by
  intro p q hpq
  have hpq' : p < q := OrderDual.toDual_lt_toDual.mp hpq
  have hne : p ≠ q := hpq'.ne
  rcases Prod.Lex.lt_iff.mp hpq' with h1 | ⟨h1, h2⟩
  · have h1' : ((ofLex p).1 : ℕ) < ((ofLex q).1 : ℕ) := h1
    exact upwindFDMatrix_apply_of_ne hx hy vx vy hne (fun ⟨h, _⟩ ↦ by omega)
      (fun ⟨h, _⟩ ↦ by rw [h] at h1'; omega)
  · have h2' : ((ofLex p).2 : ℕ) < ((ofLex q).2 : ℕ) := h2
    exact upwindFDMatrix_apply_of_ne hx hy vx vy hne
      (fun ⟨h, _⟩ ↦ by rw [h1] at h; omega) (fun ⟨_, h⟩ ↦ by omega)

/-- Every `upwindFDMatrix` lies in the lower-triangular matrix sparsity subspace. -/
theorem upwindFDMatrix_mem_lowerTriangularSparsity (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx vy ∈
      Matrix.sparsitySubmodule ℝ (Matrix.lowerTriangularSparsity (Fin Nx ×ₗ Fin Ny)) :=
  Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mpr
    (upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy)

/-- Exact off-diagonal row sum of `upwindFDMatrix` when `0 ≤ v_x / h_x` and `0 ≤ v_y / h_y`. -/
theorem upwindFDMatrix_offDiagRowSum {Nx Ny : ℕ} {hx hy vx vy : ℝ}
    (hcx : 0 ≤ vx / hx) (hcy : 0 ≤ vy / hy) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).offDiagRowSum p =
      (if 0 < ((ofLex p).1 : ℕ) then vx / hx else 0) +
        (if 0 < ((ofLex p).2 : ℕ) then vy / hy else 0) := by
  let f : (Fin Nx ×ₗ Fin Ny) → ℝ := fun q ↦
    (if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
      vx / hx else 0) +
    (if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
      vy / hy else 0)
  have hfp : f p = 0 := by simp [f]
  have hmatch : ∀ q ∈ Finset.univ.erase p,
      ‖upwindFDMatrix Nx Ny hx hy vx vy p q‖ = f q := by
    intro q hq
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    by_cases hwest : ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2
    · rw [upwindFDMatrix_apply_west hx hy vx vy hwest.1 hwest.2, norm_neg, Real.norm_of_nonneg hcx]
      have hnot_south :
          ¬((ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1) := by
        rintro ⟨h1, _⟩; rw [h1] at hwest; omega
      simp [f, hwest]
    · by_cases hsouth : (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1
      · rw [upwindFDMatrix_apply_south hx hy vx vy hsouth.1 hsouth.2, norm_neg,
          Real.norm_of_nonneg hcy]
        simp [f, hsouth]
      · rw [upwindFDMatrix_apply_of_ne hx hy vx vy hpq hwest hsouth, norm_zero]
        simp [f, hwest, hsouth]
  have hsum_univ : ∑ q ∈ Finset.univ.erase p, f q = ∑ q : Fin Nx ×ₗ Fin Ny, f q := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p), hfp, zero_add]
  rw [Matrix.offDiagRowSum_def, Finset.sum_congr rfl hmatch, hsum_univ]
  simp only [f, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : 0 < ((ofLex p).1 : ℕ)
    · let qW : Fin Nx ×ₗ Fin Ny := toLex (⟨((ofLex p).1 : ℕ) - 1, by omega⟩, (ofLex p).2)
      have hiff : ∀ q : Fin Nx ×ₗ Fin Ny,
          (((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2) ↔ q = qW := by
        intro q; constructor
        · rintro ⟨h1, h2⟩
          exact ofLex.injective (Prod.ext (Fin.ext (by dsimp [qW]; omega)) h2.symm)
        · intro hq; subst hq; exact ⟨by dsimp [qW]; omega, rfl⟩
      simp_rw [hiff]
      simp [hi]
    · have hi0 : ((ofLex p).1 : ℕ) = 0 := by omega
      simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun q _ ↦ by
        split_ifs with h
        · omega
        · rfl
  · by_cases hj : 0 < ((ofLex p).2 : ℕ)
    · let qS : Fin Nx ×ₗ Fin Ny := toLex ((ofLex p).1, ⟨((ofLex p).2 : ℕ) - 1, by omega⟩)
      have hiff : ∀ q : Fin Nx ×ₗ Fin Ny,
          ((ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1) ↔ q = qS := by
        intro q; constructor
        · rintro ⟨h1, h2⟩
          exact ofLex.injective (Prod.ext h1.symm (Fin.ext (by dsimp [qS]; omega)))
        · intro hq; subst hq; exact ⟨rfl, by dsimp [qS]; omega⟩
      simp_rw [hiff]
      simp [hj]
    · have hj0 : ((ofLex p).2 : ℕ) = 0 := by omega
      simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun q _ ↦ by
        split_ifs with h
        · omega
        · rfl

/-- Exact row diagonal-dominance margin of `upwindFDMatrix` under nonnegative advection rates
`0 ≤ v_x / h_x` and `0 ≤ v_y / h_y`: boundary rows have positive margin from the inflow faces,
whereas interior rows (`i > 0, j > 0`) have zero margin. -/
theorem upwindFDMatrix_rowDomMargin {Nx Ny : ℕ} {hx hy vx vy : ℝ}
    (hcx : 0 ≤ vx / hx) (hcy : 0 ≤ vy / hy) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).rowDomMargin p =
      (if ((ofLex p).1 : ℕ) = 0 then vx / hx else 0) +
        (if ((ofLex p).2 : ℕ) = 0 then vy / hy else 0) := by
  rw [Matrix.rowDomMargin_def, upwindFDMatrix_apply_self,
    Real.norm_of_nonneg (add_nonneg hcx hcy), upwindFDMatrix_offDiagRowSum hcx hcy p]
  by_cases hi : ((ofLex p).1 : ℕ) = 0 <;> by_cases hj : ((ofLex p).2 : ℕ) = 0
  · simp [hi, hj]
  · have hj' : 0 < ((ofLex p).2 : ℕ) := Nat.pos_of_ne_zero hj
    simp [hi, hj, hj']
  · have hi' : 0 < ((ofLex p).1 : ℕ) := Nat.pos_of_ne_zero hi
    simp [hi, hj, hi']
  · have hi' : 0 < ((ofLex p).1 : ℕ) := Nat.pos_of_ne_zero hi
    have hj' : 0 < ((ofLex p).2 : ℕ) := Nat.pos_of_ne_zero hj
    simp [hi, hj, hi', hj']

/-- Every upwind finite-difference matrix with `0 ≤ v_x, 0 ≤ v_y, 0 < h_x, 0 < h_y` is weakly
row diagonally dominant. -/
theorem upwindFDMatrix_isRowDiagDominant (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsRowDiagDominant := by
  refine Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun p ↦ ?_
  have hcx : 0 ≤ vx / hx := div_nonneg hvx hhx.le
  have hcy : 0 ≤ vy / hy := div_nonneg hvy hhy.le
  rw [upwindFDMatrix_rowDomMargin hcx hcy p]
  positivity

/-- On any grid with `N_x ≥ 2` and `N_y ≥ 2`, `upwindFDMatrix` fails strict row diagonal
dominance because interior rows `(i, j)` with `i ≥ 1, j ≥ 1` have zero dominance margin. -/
theorem upwindFDMatrix_not_isStrictlyRowDiagDominant {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {hx hy vx vy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    ¬ (upwindFDMatrix Nx Ny hx hy vx vy).IsStrictlyRowDiagDominant := by
  intro hstrict
  have hcx : 0 ≤ vx / hx := div_nonneg hvx hhx.le
  have hcy : 0 ≤ vy / hy := div_nonneg hvy hhy.le
  let p : Fin Nx ×ₗ Fin Ny := toLex (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hpos := Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hstrict p
  rw [upwindFDMatrix_rowDomMargin hcx hcy p] at hpos
  simp [p] at hpos

/-- Exact determinant of `upwindFDMatrix`: `(v_x / h_x + v_y / h_y) ^ (N_x * N_y)`. -/
@[simp] theorem upwindFDMatrix_det (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).det = (vx / hx + vy / hy) ^ (Nx * Ny) := by
  rw [Matrix.det_of_isLowerTriangular _ (upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy)]
  simp only [upwindFDMatrix_apply_self, Finset.prod_const, Finset.card_univ, Fintype.card_lex,
    Fintype.card_prod, Fintype.card_fin]

/-- Invertibility characterization of `upwindFDMatrix`. -/
theorem upwindFDMatrix_isUnit_iff (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    IsUnit (upwindFDMatrix Nx Ny hx hy vx vy) ↔
      Nx = 0 ∨ Ny = 0 ∨ vx / hx + vy / hy ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, upwindFDMatrix_det, isUnit_iff_ne_zero, ne_eq, pow_eq_zero_iff']
  constructor
  · intro h
    by_contra! hnot
    exact h ⟨hnot.2.2, mul_ne_zero hnot.1 hnot.2.1⟩
  · rintro (rfl | rfl | hd) <;> simp [*]

/-- Under positive step sizes `h_x, h_y > 0` and nonnegative velocity `(v_x, v_y)` with
`v_x + v_y > 0`, `upwindFDMatrix` is nonsingular (`IsUnit`). -/
theorem upwindFDMatrix_isUnit (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    IsUnit (upwindFDMatrix Nx Ny hx hy vx vy) := by
  refine (upwindFDMatrix_isUnit_iff Nx Ny hx hy vx vy).mpr (Or.inr (Or.inr ?_))
  rcases eq_or_lt_of_le hvx with rfl | hvx_pos
  · have hvy_pos : 0 < vy := by linarith
    have hpos : 0 < 0 / hx + vy / hy := by positivity
    exact hpos.ne'
  · have hpos : 0 < vx / hx + vy / hy := by positivity
    exact hpos.ne'

/-- The negated strictly upper-triangular part `U` of `upwindFDMatrix` vanishes identically. -/
@[simp, grind =] theorem upwindFDMatrix_strictUpperNegPart (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).strictUpperNegPart = 0 := by
  ext p q
  rw [Matrix.strictUpperNegPart_apply, Matrix.zero_apply]
  split_ifs with hpq
  · rw [upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy (OrderDual.toDual_lt_toDual.mpr hpq),
      neg_zero]
  · rfl

/-- The Gauss–Seidel preconditioner `D - L` equals `upwindFDMatrix` itself. -/
@[simp] theorem upwindFDMatrix_diagPart_sub_strictLowerNegPart (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).diagPart -
        (upwindFDMatrix Nx Ny hx hy vx vy).strictLowerNegPart =
      upwindFDMatrix Nx Ny hx hy vx vy := by
  conv_rhs =>
    rw [Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart
      (upwindFDMatrix Nx Ny hx hy vx vy)]
  rw [upwindFDMatrix_strictUpperNegPart, sub_zero]

/-- The forward Gauss–Seidel iteration matrix of `upwindFDMatrix` vanishes identically. -/
@[simp, grind =] theorem upwindFDMatrix_gaussSeidelMatrix (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).gaussSeidelMatrix = 0 := by
  rw [Matrix.gaussSeidelMatrix_def, upwindFDMatrix_strictUpperNegPart, Matrix.mul_zero]

/-- Under positive step sizes `h_x, h_y > 0` and `0 ≤ v_x, 0 ≤ v_y, 0 < v_x + v_y`, `(D - L, U)`
is a valid matrix splitting of `upwindFDMatrix`. -/
theorem upwindFDMatrix_isMatrixSplitting_gaussSeidel (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsMatrixSplitting
      ((upwindFDMatrix Nx Ny hx hy vx vy).diagPart -
        (upwindFDMatrix Nx Ny hx hy vx vy).strictLowerNegPart)
      (upwindFDMatrix Nx Ny hx hy vx vy).strictUpperNegPart := by
  rw [Matrix.isMatrixSplitting_iff]
  refine ⟨?_, by simp⟩
  rw [upwindFDMatrix_diagPart_sub_strictLowerNegPart]
  exact upwindFDMatrix_isUnit Nx Ny hhx hhy hvx hvy hv

/-- **Single Gauss–Seidel sweep exactness**: one forward lexicographic Gauss–Seidel sweep on
`upwindFDMatrix` maps any right-hand side `b` and initial guess `x_0` directly to `A⁻¹ *ᵥ b`. -/
theorem upwindFDMatrix_gaussSeidel_one_sweep_exact (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (b x₀ : (Fin Nx ×ₗ Fin Ny) → ℝ) :
    let A := upwindFDMatrix Nx Ny hx hy vx vy
    Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀ =
      A⁻¹ *ᵥ b := by
  intro A
  rw [Matrix.splittingStep_def, upwindFDMatrix_diagPart_sub_strictLowerNegPart,
    upwindFDMatrix_strictUpperNegPart, Matrix.zero_mulVec, zero_add]

/-- For nonsingular `upwindFDMatrix` (`h_x, h_y > 0`, `v_x, v_y ≥ 0`, `v_x + v_y > 0`), one
lexicographic Gauss–Seidel sweep yields the unique exact solution of `A *ᵥ x = b`. -/
theorem upwindFDMatrix_mulVec_gaussSeidel_one_sweep (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy)
    (b x₀ : (Fin Nx ×ₗ Fin Ny) → ℝ) :
    let A := upwindFDMatrix Nx Ny hx hy vx vy
    let x₁ := Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀
    A *ᵥ x₁ = b ∧ ∀ x, A *ᵥ x = b → x = x₁ := by
  intro A x₁
  have hunit := upwindFDMatrix_isUnit Nx Ny hhx hhy hvx hvy hv
  have hdet := A.isUnit_iff_isUnit_det.mp hunit
  have hx₁ : x₁ = A⁻¹ *ᵥ b := upwindFDMatrix_gaussSeidel_one_sweep_exact Nx Ny hx hy vx vy b x₀
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [hx₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  · rw [hx₁, ← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

end TriangularAndGaussSeidel

/-! ### 4. Grid-aligned decoupling (`v_y = 0` and `v_x = 0`) -/

section GridAlignedDecoupling

/-- When `v_y = 0`, all entries of `upwindFDMatrix` coupling distinct `y`-indices (`j ≠ j'`)
vanish. -/
theorem upwindFDMatrix_vy_zero_apply_ne (Nx Ny : ℕ) (hx hy vx : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hj : (ofLex p).2 ≠ (ofLex q).2) :
    upwindFDMatrix Nx Ny hx hy vx 0 p q = 0 := by
  have hpq : p ≠ q := fun h ↦ hj (by subst h; rfl)
  rw [upwindFDMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hpq
  · exact absurd h2.2 hj
  · simp
  · rfl

/-- When `v_y = 0`, `upwindFDMatrix` lies in the block-diagonal sparsity submodule partitioned by
the `y`-grid index `j`. -/
theorem upwindFDMatrix_vy_zero_mem_blockDiagSparsity (Nx Ny : ℕ) (hx hy vx : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx 0 ∈
      Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin Nx ×ₗ Fin Ny ↦ (ofLex p).2) :=
  fun _ _ hij ↦ upwindFDMatrix_vy_zero_apply_ne Nx Ny hx hy vx hij

/-- When `v_y = 0`, each `j`-slice of `upwindFDMatrix` equals the `N_x × N_x` 1D lower bidiagonal
upwind matrix with diagonal `v_x / h_x` and subdiagonal `-(v_x / h_x)`. -/
theorem upwindFDMatrix_vy_zero_slice_eq_lowerBidiag (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx 0).submatrix (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j)) =
      Matrix.lowerBidiag (fun _ : Fin Nx ↦ vx / hx) (fun _ : Fin (Nx - 1) ↦ -(vx / hx)) := by
  ext i i'
  rw [Matrix.submatrix_apply]
  by_cases hii' : (i : ℕ) = (i' : ℕ)
  · obtain rfl : i = i' := Fin.ext hii'
    rw [upwindFDMatrix_apply_self, Matrix.lowerBidiag_apply_self, zero_div, add_zero]
  · by_cases hsub : (i : ℕ) = (i' : ℕ) + 1
    · rw [upwindFDMatrix_apply_west hx hy vx 0 (p := toLex (i, j)) (q := toLex (i', j)) hsub rfl,
        Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub]
    · have hne : toLex (i, j) ≠ toLex (i', j) := fun h ↦
        hii' (congrArg Fin.val (congrArg Prod.fst (toLex.injective h)))
      rw [upwindFDMatrix_apply_of_ne hx hy vx 0 hne
          (fun ⟨h1, _⟩ ↦ hsub h1) (fun ⟨h1, _⟩ ↦ hii' (congrArg Fin.val h1)),
        Matrix.lowerBidiag_apply_ne _ _ ⟨hii', hsub⟩]

/-- Each `j`-slice of `upwindFDMatrix Nx Ny hx hy vx 0` is lower bidiagonal. -/
theorem upwindFDMatrix_vy_zero_slice_isLowerBidiagonal (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    ((upwindFDMatrix Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))).IsLowerBidiagonal := by
  rw [upwindFDMatrix_vy_zero_slice_eq_lowerBidiag]
  exact Matrix.isLowerBidiagonal_lowerBidiag _ _

/-- Each `j`-slice of `upwindFDMatrix Nx Ny hx hy vx 0` is tridiagonal. -/
theorem upwindFDMatrix_vy_zero_slice_isTridiagonal (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    ((upwindFDMatrix Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))).IsTridiagonal := by
  rw [upwindFDMatrix_vy_zero_slice_eq_lowerBidiag]
  refine Matrix.isTridiagonal_iff.mpr fun i i' hii' ↦ ?_
  exact Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩

/-- Matrix-vector product decoupling at `v_y = 0`: `upwindFDMatrix Nx Ny hx hy vx 0 *ᵥ u` acts
independently on each `j`-line via the 1D `lowerBidiag` operator. -/
theorem upwindFDMatrix_vy_zero_mulVec_slice (Nx Ny : ℕ) (hx hy vx : ℝ)
    (u : (Fin Nx ×ₗ Fin Ny) → ℝ) (i : Fin Nx) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx 0 *ᵥ u) (toLex (i, j)) =
      (Matrix.lowerBidiag (fun _ : Fin Nx ↦ vx / hx) (fun _ : Fin (Nx - 1) ↦ -(vx / hx)) *ᵥ
        fun i' ↦ u (toLex (i', j))) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  rw [← Fintype.sum_equiv toLex
    (fun p ↦ upwindFDMatrix Nx Ny hx hy vx 0 (toLex (i, j)) (toLex p) * u (toLex p))
    (fun q ↦ upwindFDMatrix Nx Ny hx hy vx 0 (toLex (i, j)) q * u q) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · have hslice := congrFun (congrFun
      (upwindFDMatrix_vy_zero_slice_eq_lowerBidiag Nx Ny hx hy vx j) i) i'
    simpa only [Matrix.submatrix_apply] using congrArg (· * u (toLex (i', j))) hslice
  · intro j' _ hj'
    rw [upwindFDMatrix_vy_zero_apply_ne Nx Ny hx hy vx (by simpa using hj'.symm), zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Symmetrically, when `v_x = 0`, all entries of `upwindFDMatrix` coupling distinct `x`-indices
(`i ≠ i'`) vanish. -/
theorem upwindFDMatrix_vx_zero_apply_ne (Nx Ny : ℕ) (hx hy vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : (ofLex p).1 ≠ (ofLex q).1) :
    upwindFDMatrix Nx Ny hx hy 0 vy p q = 0 := by
  have hpq : p ≠ q := fun h ↦ hi (by subst h; rfl)
  rw [upwindFDMatrix_apply]
  split_ifs with h1 h2 h3
  · exact absurd h1 hpq
  · simp
  · exact absurd h3.1 hi
  · rfl

/-- When `v_x = 0`, `upwindFDMatrix` lies in the block-diagonal sparsity submodule partitioned by
the `x`-grid index `i`. -/
theorem upwindFDMatrix_vx_zero_mem_blockDiagSparsity (Nx Ny : ℕ) (hx hy vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy 0 vy ∈
      Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin Nx ×ₗ Fin Ny ↦ (ofLex p).1) :=
  fun _ _ hij ↦ upwindFDMatrix_vx_zero_apply_ne Nx Ny hx hy vy hij

/-- When `v_x = 0`, each `i`-slice of `upwindFDMatrix` equals the `N_y × N_y` 1D lower bidiagonal
upwind matrix with diagonal `v_y / h_y` and subdiagonal `-(v_y / h_y)`. -/
theorem upwindFDMatrix_vx_zero_slice_eq_lowerBidiag (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    (upwindFDMatrix Nx Ny hx hy 0 vy).submatrix (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j')) =
      Matrix.lowerBidiag (fun _ : Fin Ny ↦ vy / hy) (fun _ : Fin (Ny - 1) ↦ -(vy / hy)) := by
  ext j j'
  rw [Matrix.submatrix_apply]
  by_cases hjj' : (j : ℕ) = (j' : ℕ)
  · obtain rfl : j = j' := Fin.ext hjj'
    rw [upwindFDMatrix_apply_self, Matrix.lowerBidiag_apply_self, zero_div, zero_add]
  · by_cases hsub : (j : ℕ) = (j' : ℕ) + 1
    · rw [upwindFDMatrix_apply_south hx hy 0 vy (p := toLex (i, j)) (q := toLex (i, j')) rfl hsub,
        Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub]
    · have hne : toLex (i, j) ≠ toLex (i, j') := fun h ↦
        hjj' (congrArg Fin.val (congrArg Prod.snd (toLex.injective h)))
      rw [upwindFDMatrix_apply_of_ne hx hy 0 vy hne
          (fun ⟨_, h2⟩ ↦ hjj' (congrArg Fin.val h2)) (fun ⟨_, h2⟩ ↦ hsub h2),
        Matrix.lowerBidiag_apply_ne _ _ ⟨hjj', hsub⟩]

/-- Each `i`-slice of `upwindFDMatrix Nx Ny hx hy 0 vy` is lower bidiagonal. -/
theorem upwindFDMatrix_vx_zero_slice_isLowerBidiagonal (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    ((upwindFDMatrix Nx Ny hx hy 0 vy).submatrix
      (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j'))).IsLowerBidiagonal := by
  rw [upwindFDMatrix_vx_zero_slice_eq_lowerBidiag]
  exact Matrix.isLowerBidiagonal_lowerBidiag _ _

/-- Each `i`-slice of `upwindFDMatrix Nx Ny hx hy 0 vy` is tridiagonal. -/
theorem upwindFDMatrix_vx_zero_slice_isTridiagonal (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    ((upwindFDMatrix Nx Ny hx hy 0 vy).submatrix
      (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j'))).IsTridiagonal := by
  rw [upwindFDMatrix_vx_zero_slice_eq_lowerBidiag]
  refine Matrix.isTridiagonal_iff.mpr fun j j' hjj' ↦ ?_
  exact Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩

/-- Matrix-vector product decoupling at `v_x = 0`: `upwindFDMatrix Nx Ny hx hy 0 vy *ᵥ u` acts
independently on each `i`-line via the 1D `lowerBidiag` operator. -/
theorem upwindFDMatrix_vx_zero_mulVec_slice (Nx Ny : ℕ) (hx hy vy : ℝ)
    (u : (Fin Nx ×ₗ Fin Ny) → ℝ) (i : Fin Nx) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy 0 vy *ᵥ u) (toLex (i, j)) =
      (Matrix.lowerBidiag (fun _ : Fin Ny ↦ vy / hy) (fun _ : Fin (Ny - 1) ↦ -(vy / hy)) *ᵥ
        fun j' ↦ u (toLex (i, j'))) j := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  rw [← Fintype.sum_equiv toLex
    (fun p ↦ upwindFDMatrix Nx Ny hx hy 0 vy (toLex (i, j)) (toLex p) * u (toLex p))
    (fun q ↦ upwindFDMatrix Nx Ny hx hy 0 vy (toLex (i, j)) q * u q) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hslice := congrFun (congrFun
      (upwindFDMatrix_vx_zero_slice_eq_lowerBidiag Nx Ny hx hy vy i) j) j'
    simpa only [Matrix.submatrix_apply] using congrArg (· * u (toLex (i, j'))) hslice
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by
      rw [upwindFDMatrix_vx_zero_apply_ne Nx Ny hx hy vy (by simpa using hi'.symm), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end GridAlignedDecoupling

/-! ### 5. 2D KBA / pencil wavefront parallel efficiency -/

section KBAParallelEfficiency

/-- Number of active MPI ranks at wavefront stage `s` in a balanced `P × P` 2D KBA pencil
decomposition, counting tile coordinates `(i, j) ∈ Fin P × Fin P` on the wavefront diagonal
`i + j = s`. -/
def kbaActiveRanks (P s : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s).card

/-- Definitional expansion of `kbaActiveRanks`. -/
theorem kbaActiveRanks_def (P s : ℕ) :
    kbaActiveRanks P s =
      (Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s).card := rfl

/-- At most `P` ranks are active at any wavefront stage `s`. -/
theorem kbaActiveRanks_le (P s : ℕ) : kbaActiveRanks P s ≤ P := by
  let S := Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s
  have hinj : Set.InjOn Prod.fst (S : Set (Fin P × Fin P)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp hq
    ext1
    · exact hpq
    · apply Fin.ext; rw [hpq] at hp; omega
  have hle := Finset.card_le_card_of_injOn Prod.fst
    (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [kbaActiveRanks_def, S] using hle

/-- In a `P × P` 2D KBA sweep (`P ≥ 1`), `s = P - 1` (the main diagonal) is the unique wavefront
stage at which all `P` ranks are active. -/
theorem kbaActiveRanks_eq_self_iff {P s : ℕ} (hP : 1 ≤ P) :
    kbaActiveRanks P s = P ↔ s = P - 1 := by
  let S := Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s
  constructor
  · intro hcard
    have himage : S.image Prod.fst = (Finset.univ : Finset (Fin P)) := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_image_of_injOn]
      · simpa [S, kbaActiveRanks_def] using hcard.ge
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp hq
        ext1
        · exact hpq
        · apply Fin.ext; rw [hpq] at hp; omega
    have h0 : (⟨0, hP⟩ : Fin P) ∈ S.image Prod.fst := himage ▸ Finset.mem_univ _
    have hlast : (⟨P - 1, by omega⟩ : Fin P) ∈ S.image Prod.fst := himage ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp h0 with ⟨p0, hp0, hp0_fst⟩
    rcases Finset.mem_image.mp hlast with ⟨pl, hpl, hpl_fst⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp0 hpl
    have hp0_val : (p0.1 : ℕ) = 0 := congrArg Fin.val hp0_fst
    have hpl_val : (pl.1 : ℕ) = P - 1 := congrArg Fin.val hpl_fst
    omega
  · rintro rfl
    refine le_antisymm (kbaActiveRanks_le P (P - 1)) ?_
    let f : Fin P → Fin P × Fin P := fun i ↦ (i, ⟨P - 1 - (i : ℕ), by omega⟩)
    have hle : (Finset.univ : Finset (Fin P)).card ≤ S.card := Finset.card_le_card_of_injOn f
      (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          simp only [f]; exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt i.isLt)⟩))
      (fun i _ j _ hij ↦ congrArg Prod.fst hij)
    simpa [kbaActiveRanks_def, S] using hle

/-- Total active rank-stage work across all `2 * P - 1` wavefront stages equals `P ^ 2`. -/
theorem sum_kbaActiveRanks_eq_sq (P : ℕ) :
    ∑ s ∈ Finset.range (2 * P - 1), kbaActiveRanks P s = P ^ 2 := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin P × Fin P)),
        (p.1 : ℕ) + (p.2 : ℕ) ∈ Finset.range (2 * P - 1) := by
      intro p _
      rw [Finset.mem_range]
      omega
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ))
      (s := (Finset.univ : Finset (Fin P × Fin P))) (t := Finset.range (2 * P - 1)) hmaps
    simpa [kbaActiveRanks_def, sq] using hfib.symm

/-- Total active tile work `P²` in a balanced `P × P` 2D KBA sweep. -/
def kbaTotalActiveWork (P : ℕ) : ℕ := P ^ 2

/-- Definitional formula for `kbaTotalActiveWork`. -/
theorem kbaTotalActiveWork_def (P : ℕ) : kbaTotalActiveWork P = P ^ 2 := rfl

/-- Total available rank-stages `P * (2 * P - 1)` across `2 * P - 1` stages on `P` ranks. -/
def kbaTotalRankStages (P : ℕ) : ℕ := P * (2 * P - 1)

/-- Definitional formula for `kbaTotalRankStages`. -/
theorem kbaTotalRankStages_def (P : ℕ) : kbaTotalRankStages P = P * (2 * P - 1) := rfl

/-- Parallel efficiency `P / (2 * P - 1)` of a balanced 2D KBA pencil sweep on `P` ranks. -/
noncomputable def kba2DEfficiency (P : ℕ) : ℝ := (P : ℝ) / (2 * (P : ℝ) - 1)

/-- Definitional formula for `kba2DEfficiency`. -/
theorem kba2DEfficiency_def (P : ℕ) :
    kba2DEfficiency P = (P : ℝ) / (2 * (P : ℝ) - 1) := rfl

/-- For `P ≥ 1`, `kba2DEfficiency P` equals `kbaTotalActiveWork P / kbaTotalRankStages P`. -/
theorem kba2DEfficiency_eq_work_div_rankStages {P : ℕ} (hP : 1 ≤ P) :
    (kbaTotalActiveWork P : ℝ) / (kbaTotalRankStages P : ℝ) = kba2DEfficiency P := by
  rw [kbaTotalActiveWork_def, kbaTotalRankStages_def, kba2DEfficiency_def]
  have hcast : ((2 * P - 1 : ℕ) : ℝ) = 2 * (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Nat.cast_pow, Nat.cast_mul, hcast, sq]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_left (P : ℝ) (2 * (P : ℝ) - 1) hP_ne

/-- Exact decomposition `kba2DEfficiency P = 1 / 2 + 1 / (2 * (2 * P - 1))` for `P ≥ 1`. -/
theorem kba2DEfficiency_eq_one_half_add {P : ℕ} (hP : 1 ≤ P) :
    kba2DEfficiency P = (1 : ℝ) / 2 + 1 / (2 * (2 * (P : ℝ) - 1)) := by
  rw [kba2DEfficiency_def]
  have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hden : 2 * (P : ℝ) - 1 ≠ 0 := by linarith
  have hhalf : (1 : ℝ) / (2 * (2 * (P : ℝ) - 1)) * (2 * (P : ℝ) - 1) = 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (mul_ne_zero two_ne_zero hden)]
    ring
  rw [div_eq_iff hden, add_mul, hhalf]
  ring

/-- Upper bound `kba2DEfficiency P ≤ 1 / 2 + 1 / (2 * (2 * P - 1))` for `P ≥ 1`. -/
theorem kba2DEfficiency_le {P : ℕ} (hP : 1 ≤ P) :
    kba2DEfficiency P ≤ (1 : ℝ) / 2 + 1 / (2 * (2 * (P : ℝ) - 1)) :=
  (kba2DEfficiency_eq_one_half_add hP).le

/-- For every `P ≥ 1`, `1 / 2 < kba2DEfficiency P ≤ 1`. -/
theorem kba2DEfficiency_gt_half_and_le_one {P : ℕ} (hP : 1 ≤ P) :
    (1 : ℝ) / 2 < kba2DEfficiency P ∧ kba2DEfficiency P ≤ 1 := by
  rw [kba2DEfficiency_eq_one_half_add hP]
  have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hden_pos : 0 < 2 * (2 * (P : ℝ) - 1) := by linarith
  have hden_ge : 2 ≤ 2 * (2 * (P : ℝ) - 1) := by linarith
  refine ⟨lt_add_of_pos_right _ (one_div_pos.mpr hden_pos), ?_⟩
  have hrec : 1 / (2 * (2 * (P : ℝ) - 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge
  linarith

/-- In the balanced `P × P` 2D KBA model with one all-ranks-active diagonal stage, the efficiency
for every finite rank count `P ≥ 1` is strictly greater than `1 / 2` (50%), refuting `≤ 50%` at
finite `P`. -/
theorem kba2DEfficiency_not_le_half {P : ℕ} (hP : 1 ≤ P) :
    ¬ (kba2DEfficiency P ≤ (1 : ℝ) / 2) :=
  (kba2DEfficiency_gt_half_and_le_one hP).1.not_ge

/-- Concrete `P = 4` counterexample to the finite-`P` `≤ 50%` bound (`4 / 7 > 1 / 2`). -/
theorem kba2DEfficiency_four_not_le_half : ¬ (kba2DEfficiency 4 ≤ (1 : ℝ) / 2) :=
  kba2DEfficiency_not_le_half (by decide)

/-- As the number of ranks `P → ∞`, the 2D KBA parallel efficiency converges to `1 / 2` (50%). -/
theorem tendsto_kba2DEfficiency_atTop :
    Filter.Tendsto kba2DEfficiency Filter.atTop (nhds ((1 : ℝ) / 2)) := by
  have hev : (fun P : ℕ ↦ (1 : ℝ) / 2 + 1 / (2 * (2 * (P : ℝ) - 1))) =ᶠ[Filter.atTop]
      kba2DEfficiency :=
    Filter.eventually_atTop.mpr ⟨1, fun _ hP ↦ (kba2DEfficiency_eq_one_half_add hP).symm⟩
  refine Filter.Tendsto.congr' hev ?_
  have hsub : Filter.Tendsto (fun P : ℕ ↦ 2 * (P : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
  have hden : Filter.Tendsto (fun P : ℕ ↦ 2 * (2 * (P : ℝ) - 1)) Filter.atTop Filter.atTop :=
    hsub.const_mul_atTop (by norm_num)
  have hrec : Filter.Tendsto (fun P : ℕ ↦ (1 : ℝ) / (2 * (2 * (P : ℝ) - 1)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.add hrec

end KBAParallelEfficiency

/-! ### 6. Concrete benchmark and non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `advectionOp`: the zero function satisfies the steady advection PDE
and zero inflow boundary condition on `[0, 1] × [0, 1]` with `v = (1, 1)`. -/
theorem advection_zero_witness :
    let v : Fin 2 → ℝ := ![1, 1]
    let u : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    DifferentiableOn ℝ u (advectionDomain 1 1) ∧
      (∀ x ∈ advectionDomain 1 1, advectionOp v u x = 0) ∧
      (∀ x ∈ inflowBoundary 1 1, u x = 0) ∧
      (∀ x ∈ advectionDomain 1 1, u x = 0) := by
  refine ⟨differentiableOn_const 0, fun x _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  simp [advectionOp_apply]

/-- Non-tautology witness for `advectionOp`: along `v = (cos(π/4), sin(π/4))`, the characteristic
coordinate `u(x_0, x_1) = v_1 x_0 - v_0 x_1` satisfies `advectionOp v u = 0` everywhere on
`[0, 1] × [0, 1]`, while taking a nonzero value `sin(π/4)` at `(1, 0)`. -/
theorem advectionOp_characteristic_coord_witness :
    let v : Fin 2 → ℝ := ![Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ v 1 * x 0 - v 0 * x 1
    (∀ x ∈ advectionDomain 1 1, advectionOp v u x = 0) ∧
      (![1, 0] : Fin 2 → ℝ) ∈ advectionDomain 1 1 ∧
      u ![1, 0] ≠ 0 := by
  intro v u
  have hu_fderiv : ∀ x : Fin 2 → ℝ, HasFDerivAt u
      (v 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
       v 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    intro x
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    exact (h0.const_smul (v 1)).sub (h1.const_smul (v 0))
  refine ⟨fun x _ ↦ ?_, mem_advectionDomain_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [advectionOp_apply, (hu_fderiv x).fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  · dsimp [u, v]
    rw [mul_one, mul_zero, sub_zero, Real.sin_pi_div_four]
    positivity

/-- Non-tautology witness showing `advectionOp` does not vanish identically: for `u(x) = x_0` and
`v = (1, 1)`, `advectionOp v u x = 1`. -/
theorem advectionOp_coord_zero_witness (x : Fin 2 → ℝ) :
    advectionOp ![1, 1] (fun z : Fin 2 → ℝ ↦ z 0) x = 1 := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  rw [advectionOp_apply, h0.fderiv]
  simp

/-- Concrete `3 × 3` grid benchmark witness for `v = (cos(π/4), sin(π/4))` on `[0, 1] × [0, 1]`
with `h_x = h_y = 1 / 3`: establishes lower-triangularity, weak (non-strict) row diagonal
dominance, invertibility, unit-diagonal normalization `(1/2, 1/2)`, and exactness of a single
lexicographic Gauss–Seidel sweep. -/
theorem upwindFD_piDivFour_witness :
    let vx := Real.cos (Real.pi / 4)
    let vy := Real.sin (Real.pi / 4)
    let A := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    A.IsLowerTriangular ∧
      A ∈ Matrix.sparsitySubmodule ℝ (Matrix.lowerTriangularSparsity (Fin 3 ×ₗ Fin 3)) ∧
      A.IsRowDiagDominant ∧
      ¬ A.IsStrictlyRowDiagDominant ∧
      IsUnit A ∧
      A.det = (3 * Real.sqrt 2) ^ 9 ∧
      A.strictUpperNegPart = 0 ∧
      A.gaussSeidelMatrix = 0 ∧
      Matrix.diagonal (fun _ ↦ (vx / (1 / 3) + vy / (1 / 3))⁻¹) * A =
        upwindFDNormalized 3 3 (1 / 2) (1 / 2) ∧
      ∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ,
        let x₁ := Matrix.splittingStep (A.diagPart - A.strictLowerNegPart)
          A.strictUpperNegPart b x₀
        x₁ = A⁻¹ *ᵥ b ∧ A *ᵥ x₁ = b := by
  intro vx vy A
  have hvx_eq : vx = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hvy_eq : vy = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hvx : 0 < vx := by rw [hvx_eq]; positivity
  have hvy : 0 < vy := by rw [hvy_eq]; positivity
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hd_eq : vx / (1 / 3) + vy / (1 / 3) = 3 * Real.sqrt 2 := by
    rw [hvx_eq, hvy_eq]; ring
  have hd_ne : vx / (1 / 3) + vy / (1 / 3) ≠ 0 := by rw [hd_eq]; positivity
  refine ⟨upwindFDMatrix_isLowerTriangular 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_mem_lowerTriangularSparsity 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_isRowDiagDominant 3 3 hh hh hvx.le hvy.le,
    upwindFDMatrix_not_isStrictlyRowDiagDominant (by decide) (by decide) hh hh hvx.le hvy.le,
    upwindFDMatrix_isUnit 3 3 hh hh hvx.le hvy.le (add_pos hvx hvy), ?_,
    upwindFDMatrix_strictUpperNegPart 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_gaussSeidelMatrix 3 3 (1 / 3) (1 / 3) vx vy, ?_, fun b x₀ ↦ ?_⟩
  · rw [upwindFDMatrix_det, hd_eq]
  · have hnorm := (diagonal_inv_mul_upwindFDMatrix 3 3 hd_ne).1
    have h1 : (vx / (1 / 3)) / (vx / (1 / 3) + vy / (1 / 3)) = 1 / 2 := by
      rw [hd_eq, hvx_eq]
      have hsq : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    have h2 : (vy / (1 / 3)) / (vx / (1 / 3) + vy / (1 / 3)) = 1 / 2 := by
      rw [hd_eq, hvy_eq]
      have hsq : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    simpa only [h1, h2] using hnorm
  · exact ⟨upwindFDMatrix_gaussSeidel_one_sweep_exact 3 3 (1 / 3) (1 / 3) vx vy b x₀,
      (upwindFDMatrix_mulVec_gaussSeidel_one_sweep 3 3 hh hh hvx.le hvy.le
        (add_pos hvx hvy) b x₀).1⟩

/-- Concrete `3 × 3` grid benchmark witness for the challenging direction `v = (√(2/3), √(1/3))`
on `[0, 1] × [0, 1]` with `h_x = h_y = 1 / 3`: establishes lower-triangularity, weak
(non-strict) row diagonal dominance, invertibility, and exactness of a single lexicographic
Gauss–Seidel sweep. -/
theorem upwindFD_sqrtTwoThirds_witness :
    let vx := Real.sqrt (2 / 3)
    let vy := Real.sqrt (1 / 3)
    let B := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    B.IsLowerTriangular ∧
      B.IsRowDiagDominant ∧
      ¬ B.IsStrictlyRowDiagDominant ∧
      IsUnit B ∧
      B.strictUpperNegPart = 0 ∧
      B.gaussSeidelMatrix = 0 ∧
      ∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ,
        let x₁ := Matrix.splittingStep (B.diagPart - B.strictLowerNegPart)
          B.strictUpperNegPart b x₀
        x₁ = B⁻¹ *ᵥ b ∧ B *ᵥ x₁ = b := by
  intro vx vy B
  have hvx : 0 < vx := Real.sqrt_pos.mpr (by norm_num)
  have hvy : 0 < vy := Real.sqrt_pos.mpr (by norm_num)
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨upwindFDMatrix_isLowerTriangular 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_isRowDiagDominant 3 3 hh hh hvx.le hvy.le,
    upwindFDMatrix_not_isStrictlyRowDiagDominant (by decide) (by decide) hh hh hvx.le hvy.le,
    upwindFDMatrix_isUnit 3 3 hh hh hvx.le hvy.le (add_pos hvx hvy),
    upwindFDMatrix_strictUpperNegPart 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_gaussSeidelMatrix 3 3 (1 / 3) (1 / 3) vx vy, fun b x₀ ↦ ?_⟩
  exact ⟨upwindFDMatrix_gaussSeidel_one_sweep_exact 3 3 (1 / 3) (1 / 3) vx vy b x₀,
    (upwindFDMatrix_mulVec_gaussSeidel_one_sweep 3 3 hh hh hvx.le hvy.le
      (add_pos hvx hvy) b x₀).1⟩

/-- Concrete `3 × 3` grid-aligned decoupling witness at `v = (1, 0)` with `h_x = h_y = 1 / 3`:
each `j`-slice is an invertible `3 × 3` lower-bidiagonal (and tridiagonal) matrix of determinant
`27`. -/
theorem upwindFD_gridAligned_witness (j : Fin 3) :
    let C := upwindFDMatrix 3 3 (1 / 3) (1 / 3) 1 0
    let S := C.submatrix (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))
    C ∈ Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin 3 ×ₗ Fin 3 ↦ (ofLex p).2) ∧
      S.IsLowerBidiagonal ∧ S.IsTridiagonal ∧ S.det = 27 ∧ IsUnit S := by
  intro C S
  have hS_eq : S = Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) := by
    simpa [C, S, show (1 : ℝ) / (1 / 3) = 3 by norm_num] using
      upwindFDMatrix_vy_zero_slice_eq_lowerBidiag 3 3 (1 / 3) (1 / 3) 1 j
  refine ⟨upwindFDMatrix_vy_zero_mem_blockDiagSparsity 3 3 (1 / 3) (1 / 3) 1,
    upwindFDMatrix_vy_zero_slice_isLowerBidiagonal 3 3 (1 / 3) (1 / 3) 1 j,
    upwindFDMatrix_vy_zero_slice_isTridiagonal 3 3 (1 / 3) (1 / 3) 1 j, ?_, ?_⟩
  · rw [hS_eq, Matrix.det_lowerBidiag]; norm_num
  · rw [hS_eq, Matrix.isUnit_lowerBidiag_iff]; intro _; norm_num

/-- Concrete `P = 4` witness for 2D KBA parallel efficiency: `16` work tiles across `28`
rank-stages give efficiency `4 / 7`, with `s = 3` as the unique all-4-ranks-active diagonal
stage. -/
theorem kba_four_ranks_witness :
    kbaTotalActiveWork 4 = 16 ∧
      kbaTotalRankStages 4 = 28 ∧
      kba2DEfficiency 4 = 4 / 7 ∧
      kbaActiveRanks 4 3 = 4 ∧
      (∀ s, kbaActiveRanks 4 s = 4 ↔ s = 3) ∧
      kba2DEfficiency 4 ≤ (1 : ℝ) / 2 + 1 / 14 := by
  refine ⟨rfl, rfl, ?_, ?_, fun s ↦ ?_, ?_⟩
  · rw [kba2DEfficiency_def]; norm_num
  · exact (kbaActiveRanks_eq_self_iff (P := 4) (s := 3) (by decide)).mpr rfl
  · exact kbaActiveRanks_eq_self_iff (P := 4) (s := s) (by decide)
  · have h := kba2DEfficiency_le (P := 4) (by decide)
    norm_num at h ⊢; linarith

end NonVacuityWitnesses

end Papers.arxiv_2508_17517

