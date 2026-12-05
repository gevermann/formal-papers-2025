module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2502_12285.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Pointwise Affine Operator Approximations, Shadow Inclusion, and Linear Tangent Cones

Calculus of set-valued operators approximated pointwise by affine operators, approximate fixed-point
inclusion for shadows of cyclic relaxed Douglas--Rachford fixed points, and the Shapiro$^+$ constant
of sets whose positive tangent cone at a reference point is a proper linear subspace
(`main.tex`, Section 3.2).

## Main declarations

- **Binary affine composition**: `affineClosedBallSup`,
  `bddAbove_norm_affine_image_closedBall`,
  `norm_apply_le_affineClosedBallSup`, `compAffineApprox`,
  `compAffineApprox_apply_of_ne_one`, `compAffineErr`,
  `isPointwiseApproximatedBy_setComp_affine`,
  `not_composition_affine_two_at_eps_two_eq_one`.
- **Multi-operator affine composition**: `chainAffineApprox`,
  `chainAffineErr`, `prefixAffineApprox`, `prefixAffineErr`,
  `isPointwiseApproximatedBy_prefixAffineApprox`,
  `isPointwiseApproximatedBy_chainComp_affine`,
  `tendsto_prefixAffineErr_zero`,
  `tendsto_four_mul_sum_prefixAffineErr_zero`.
- **Shadows under affine approximations**:
  `image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp`.
- **Linear tangent cones and Shapiro$^+$**: `IsFullRowRankMatrix`,
  `IsFullRowRankMatrix.isUnit_mul_transpose`, `matrixOrthProjLin`,
  `shapiroMatrixConst`, `sub_starProjection_eq_matrixOrthProjLin`,
  `shapiroMatrixConst_eq_one`, `shapiroMatrixConst_eq_one_of_ne_top`,
  `hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule`,
  `hasShapiroPlusAt_of_posTangentConeAt_eq_submodule`,
  `exists_fullRowRankMatrix_characterizing_submodule`,
  `not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`):
- Lemma `\label{lem:composition.affine.2}` (lines 924--956): `affineClosedBallSup`,
  `compAffineApprox`, `compAffineErr`, `isPointwiseApproximatedBy_setComp_affine`,
  `not_composition_affine_two_at_eps_two_eq_one`.
- Lemma `\label{lem:composition.affine.m}`, `\eqref{eq:phi.1.to.i}`, `\eqref{eq:esp.1.to.i}`
  (lines 959--981, 1029): `chainAffineApprox`, `chainAffineErr`, `prefixAffineApprox`,
  `prefixAffineErr`, `isPointwiseApproximatedBy_chainComp_affine`,
  `tendsto_four_mul_sum_prefixAffineErr_zero`.
- Lemma `\label{lem:shadow.fixed.point.subset.CP.noise}`, `\eqref{eq:subset.Ui}`,
  `\eqref{eq:shadow.sunset.CP.noise}`, `\eqref{e:Gibbons}` (lines 991--1091):
  `image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp`.
- Proposition `\label{t:T_S line-Shapiro+}`, `\eqref{eq:Shapiro number}` (lines 1159--1183):
  `IsFullRowRankMatrix`, `matrixOrthProjLin`, `shapiroMatrixConst`,
  `sub_starProjection_eq_matrixOrthProjLin`, `shapiroMatrixConst_eq_one_of_ne_top`,
  `hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule`,
  `hasShapiroPlusAt_of_posTangentConeAt_eq_submodule`,
  `exists_fullRowRankMatrix_characterizing_submodule`,
  `not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top`.

## Formalization Notes

1. **Division by `1 - ε₂` at `ε₂ = 1` (`arXiv:2502.12285v1`, lines
   929, 965, 1016)**: $\Phi_{1,2} = (1 - \varepsilon_2)\Phi_1((1 - \varepsilon_2)^{-1}\Phi_2)$
   divides by $1 - \varepsilon_2$, which vanishes at $\varepsilon_2 = 1$, and for every real
   replacement $q \in \mathbb{R}$ of the undefined quotient the prefactor $1 - \varepsilon_2 = 0$
   forces $(1 - \varepsilon_2)\Phi_1(q\,\Phi_2(x)) = 0$;
   `not_composition_affine_two_at_eps_two_eq_one` refutes the unmodified statement, and `ε₂ ≠ 1`
   (`ε i ≠ 1` for `0 < i.val`) repairs it.
2. **Improper full-space tangent cone $\mathcal{T}_S(\bar x) = \mathbb{E}$
   (`arXiv:2502.12285v1`, lines 1159--1183)**: when
   $\mathcal{T}_S(\bar x) = \mathbb{E}$ (`⊤`), the full-row-rank matrix $\mathcal{A}$
   characterizing $\mathcal{T}_S(\bar x)$ has $0$ rows and
   $k = \|\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A}\| = 0$, violating
   $k > 0$ in `\eqref{e:Shapiro+}`. `not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top` refutes
   this case, and the proposition is proved for every proper subspace `K ≠ ⊤` (`k = 1`).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2502_12285

/-! ### Closed-unit-ball affine supremum and binary affine composition -/

section BinaryAffineApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum $\sup_{w \in \mathbb{B}} \|\Phi(w)\|$ of `‖Φ w‖` on `Metric.closedBall 0 1`. -/
noncomputable def affineClosedBallSup (Φ : E →ᵃ[ℝ] E) : ℝ :=
  sSup ((fun w ↦ ‖Φ w‖) '' closedBall (0 : E) 1)
theorem affineClosedBallSup_def (Φ : E →ᵃ[ℝ] E) :
    affineClosedBallSup Φ = sSup ((fun w ↦ ‖Φ w‖) '' closedBall (0 : E) 1) := rfl

/-- `affineClosedBallSup` is always nonnegative. -/
theorem affineClosedBallSup_nonneg (Φ : E →ᵃ[ℝ] E) : 0 ≤ affineClosedBallSup Φ :=
  Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_nonneg (Φ w)

/-- On a finite-dimensional real normed space, `w ↦ ‖Φ w‖` is bounded above on the unit ball. -/
theorem bddAbove_norm_affine_image_closedBall [FiniteDimensional ℝ E] (Φ : E →ᵃ[ℝ] E) :
    BddAbove ((fun w ↦ ‖Φ w‖) '' closedBall (0 : E) 1) :=
  ((isCompact_closedBall (0 : E) 1).image
    (continuous_norm.comp Φ.continuous_of_finiteDimensional)).bddAbove

/-- Pointwise bound `‖Φ w‖ ≤ affineClosedBallSup Φ` on the closed unit ball. -/
theorem norm_apply_le_affineClosedBallSup [FiniteDimensional ℝ E] (Φ : E →ᵃ[ℝ] E) {w : E}
    (hw : w ∈ closedBall (0 : E) 1) : ‖Φ w‖ ≤ affineClosedBallSup Φ :=
  le_csSup (bddAbove_norm_affine_image_closedBall Φ) ⟨w, hw, rfl⟩
theorem norm_zero_apply_le_affineClosedBallSup [FiniteDimensional ℝ E] (Φ : E →ᵃ[ℝ] E) :
    ‖Φ 0‖ ≤ affineClosedBallSup Φ :=
  norm_apply_le_affineClosedBallSup Φ (mem_closedBall_self zero_le_one)

/-- Global growth bound `‖Φ u‖ ≤ (1 + 2 * ‖u‖) * affineClosedBallSup Φ`. -/
theorem norm_apply_le_one_add_two_norm_mul_affineClosedBallSup [FiniteDimensional ℝ E]
    (Φ : E →ᵃ[ℝ] E) (u : E) : ‖Φ u‖ ≤ (1 + 2 * ‖u‖) * affineClosedBallSup Φ := by
  have hS : 0 ≤ affineClosedBallSup Φ := affineClosedBallSup_nonneg Φ
  by_cases hu : ‖u‖ ≤ 1
  · calc ‖Φ u‖ ≤ 1 * affineClosedBallSup Φ := by
          simpa only [one_mul] using
            norm_apply_le_affineClosedBallSup Φ (mem_closedBall_zero_iff.mpr hu)
      _ ≤ (1 + 2 * ‖u‖) * affineClosedBallSup Φ :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) hS
  · push Not at hu; have hr_pos : 0 < ‖u‖ := zero_lt_one.trans hu
    let w : E := ‖u‖⁻¹ • u
    have hw_mem : w ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hu_eq : u = ‖u‖ • w := by dsimp only [w]; rw [smul_inv_smul₀ hr_pos.ne']
    have hΦu : Φ u = ‖u‖ • Φ w - (‖u‖ - 1) • Φ 0 := by
      have hlin : Φ u = Φ.linear u + Φ 0 := by
        simpa only [vadd_eq_add, add_zero] using Φ.map_vadd 0 u
      have hw_lin : Φ.linear w = Φ w - Φ 0 := by
        simpa only [vsub_eq_sub, sub_zero] using Φ.linear_apply_vsub w 0
      conv_lhs => rw [hlin, hu_eq, map_smul, hw_lin]
      rw [smul_sub, sub_smul, one_smul]; abel
    calc ‖Φ u‖ = ‖‖u‖ • Φ w - (‖u‖ - 1) • Φ 0‖ := congrArg norm hΦu
      _ ≤ ‖‖u‖ • Φ w‖ + ‖(‖u‖ - 1) • Φ 0‖ := norm_sub_le _ _
      _ = ‖u‖ * ‖Φ w‖ + (‖u‖ - 1) * ‖Φ 0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le,
            Real.norm_of_nonneg (sub_nonneg.mpr hu.le)]
      _ ≤ ‖u‖ * affineClosedBallSup Φ + ‖u‖ * affineClosedBallSup Φ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_apply_le_affineClosedBallSup Φ hw_mem)
            hr_pos.le) (mul_le_mul (by linarith) (norm_zero_apply_le_affineClosedBallSup Φ)
              (norm_nonneg _) hr_pos.le)
      _ ≤ (1 + 2 * ‖u‖) * affineClosedBallSup Φ := by nlinarith

/-- Binary composite affine approximant
$\Phi_{1,2}(x) = (1 - \varepsilon_2)\,\Phi_1((1 - \varepsilon_2)^{-1}\,\Phi_2(x))$. -/
noncomputable def compAffineApprox (ε₂ : ℝ) (Φ₁ Φ₂ : E →ᵃ[ℝ] E) : E →ᵃ[ℝ] E :=
  ((1 - ε₂) • Φ₁).comp ((1 - ε₂)⁻¹ • Φ₂)
theorem compAffineApprox_def (ε₂ : ℝ) (Φ₁ Φ₂ : E →ᵃ[ℝ] E) :
    compAffineApprox ε₂ Φ₁ Φ₂ = ((1 - ε₂) • Φ₁).comp ((1 - ε₂)⁻¹ • Φ₂) := rfl
@[simp, grind =] theorem compAffineApprox_apply (ε₂ : ℝ) (Φ₁ Φ₂ : E →ᵃ[ℝ] E) (x : E) :
    compAffineApprox ε₂ Φ₁ Φ₂ x = (1 - ε₂) • Φ₁ ((1 - ε₂)⁻¹ • Φ₂ x) := rfl
/-- At the degenerate error value `ε₂ = 1`, `compAffineApprox` collapses to `0`. -/
theorem compAffineApprox_apply_one (Φ₁ Φ₂ : E →ᵃ[ℝ] E) (x : E) :
    compAffineApprox 1 Φ₁ Φ₂ x = 0 := by simp

/-- For `ε₂ ≠ 1`, `compAffineApprox ε₂ Φ₁ Φ₂ x = Φ₁ (Φ₂ x) - ε₂ • Φ₁ 0`. -/
theorem compAffineApprox_apply_of_ne_one {ε₂ : ℝ} (hε₂ : ε₂ ≠ 1) (Φ₁ Φ₂ : E →ᵃ[ℝ] E) (x : E) :
    compAffineApprox ε₂ Φ₁ Φ₂ x = Φ₁ (Φ₂ x) - ε₂ • Φ₁ 0 := by
  have hne : 1 - ε₂ ≠ 0 := sub_ne_zero.mpr hε₂.symm
  have hlin : ∀ u : E, Φ₁ u = Φ₁.linear u + Φ₁ 0 := fun u ↦ by
    simpa only [vadd_eq_add, add_zero] using Φ₁.map_vadd 0 u
  rw [compAffineApprox_apply, hlin ((1 - ε₂)⁻¹ • Φ₂ x), map_smul, smul_add,
    smul_inv_smul₀ hne (Φ₁.linear (Φ₂ x)), hlin (Φ₂ x), sub_smul, one_smul]; abel

/-- Binary composite affine error $\varepsilon_{1,2} = \varepsilon_1 + \varepsilon_2
\sup_{w \in \mathbb{B}} \|\Phi_1(w)\|$. -/
noncomputable def compAffineErr (ε₁ ε₂ : ℝ) (Φ₁ : E →ᵃ[ℝ] E) : ℝ :=
  ε₁ + ε₂ * affineClosedBallSup Φ₁
theorem compAffineErr_def (ε₁ ε₂ : ℝ) :
    compAffineErr (E := E) ε₁ ε₂ = fun Φ₁ ↦ ε₁ + ε₂ * affineClosedBallSup Φ₁ := rfl
@[simp, grind =] theorem compAffineErr_apply (ε₁ ε₂ : ℝ) (Φ₁ : E →ᵃ[ℝ] E) :
    compAffineErr ε₁ ε₂ Φ₁ = ε₁ + ε₂ * affineClosedBallSup Φ₁ := rfl
theorem compAffineErr_nonneg {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (Φ₁ : E →ᵃ[ℝ] E) :
    0 ≤ compAffineErr ε₁ ε₂ Φ₁ :=
  add_nonneg hε₁ (mul_nonneg hε₂ (affineClosedBallSup_nonneg Φ₁))

/-- `compAffineErr` is strictly positive when `0 < ε₁` and `0 ≤ ε₂`. -/
theorem compAffineErr_pos {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂) (Φ₁ : E →ᵃ[ℝ] E) :
    0 < compAffineErr ε₁ ε₂ Φ₁ :=
  add_pos_of_pos_of_nonneg hε₁ (mul_nonneg hε₂ (affineClosedBallSup_nonneg Φ₁))

/-- Pointwise affine approximation of `setComp T₁ T₂` on `U₂` when `T₂(U₂) ⊆ U₁` and `ε₂ ≠ 1`. -/
theorem isPointwiseApproximatedBy_setComp_affine [FiniteDimensional ℝ E]
    {U₁ U₂ : Set E} {ε₁ ε₂ : ℝ} {T₁ T₂ : E → Set E} {Φ₁ Φ₂ : E →ᵃ[ℝ] E}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε2Ne : ε₂ ≠ 1)
    (hT₁ : IsPointwiseApproximatedBy U₁ ε₁ T₁ (fun x ↦ {Φ₁ x}))
    (hT₂ : IsPointwiseApproximatedBy U₂ ε₂ T₂ (fun x ↦ {Φ₂ x}))
    (hU : SetValuedMap.image T₂ U₂ ⊆ U₁) :
    IsPointwiseApproximatedBy U₂ (compAffineErr ε₁ ε₂ Φ₁) (setComp T₁ T₂)
      (fun x ↦ {compAffineApprox ε₂ Φ₁ Φ₂ x}) := by
  have herr_pos : 0 < compAffineErr ε₁ ε₂ Φ₁ := compAffineErr_pos hε₁ hε₂.le Φ₁
  refine (isPointwiseApproximatedBy_iff_exists_mem_closedBall herr_pos.le).mpr ?_
  intro x hx z hz w hw; rw [mem_singleton_iff] at hw; subst hw
  obtain ⟨y, hy, hzT₁⟩ := mem_setComp_iff.mp hz
  obtain ⟨v₂, hv₂, rfl⟩ := (isPointwiseApproximatedBy_iff_exists_mem_closedBall hε₂.le).mp hT₂
    x hx y hy (Φ₂ x) (mem_singleton _)
  have hyU₁ : Φ₂ x + ε₂ • v₂ ∈ U₁ := hU (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hy⟩)
  obtain ⟨v₁, hv₁, rfl⟩ := (isPointwiseApproximatedBy_iff_exists_mem_closedBall hε₁.le).mp hT₁
    (Φ₂ x + ε₂ • v₂) hyU₁ z hzT₁ (Φ₁ (Φ₂ x + ε₂ • v₂)) (mem_singleton _)
  have hΦ₁_expand : Φ₁ (Φ₂ x + ε₂ • v₂) = compAffineApprox ε₂ Φ₁ Φ₂ x + ε₂ • Φ₁ v₂ := by
    have hvadd : Φ₁ (Φ₂ x + ε₂ • v₂) = Φ₁.linear (ε₂ • v₂) + Φ₁ (Φ₂ x) := by
      simpa only [vadd_eq_add, add_comm (Φ₂ x)] using Φ₁.map_vadd (Φ₂ x) (ε₂ • v₂)
    have hlin : Φ₁.linear v₂ = Φ₁ v₂ - Φ₁ 0 := by
      simpa only [vsub_eq_sub, sub_zero] using Φ₁.linear_apply_vsub v₂ 0
    rw [hvadd, map_smul, hlin, smul_sub, compAffineApprox_apply_of_ne_one hε2Ne]; abel
  let v : E := (compAffineErr ε₁ ε₂ Φ₁)⁻¹ • (ε₂ • Φ₁ v₂ + ε₁ • v₁)
  refine ⟨v, ?_, by dsimp only [v]; rw [smul_inv_smul₀ herr_pos.ne', hΦ₁_expand, add_assoc]⟩
  rw [mem_closedBall_zero_iff] at hv₁ ⊢; dsimp only [v]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr herr_pos.le)]
  refine (inv_mul_le_iff₀ herr_pos).mpr ?_
  rw [mul_one, compAffineErr_apply]
  calc ‖ε₂ • Φ₁ v₂ + ε₁ • v₁‖ ≤ ‖ε₂ • Φ₁ v₂‖ + ‖ε₁ • v₁‖ := norm_add_le _ _
    _ = ε₂ * ‖Φ₁ v₂‖ + ε₁ * ‖v₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hε₂.le, Real.norm_of_nonneg hε₁.le]
    _ ≤ ε₂ * affineClosedBallSup Φ₁ + ε₁ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_apply_le_affineClosedBallSup Φ₁ hv₂) hε₂.le)
          (mul_le_mul_of_nonneg_left hv₁ hε₁.le)
    _ = ε₁ + ε₂ * affineClosedBallSup Φ₁ := by ring

/-- Counterexample refuting the binary affine composition bound without `ε₂ ≠ 1`: on
`EuclideanSpace ℝ (Fin 1)` with `Φ₁ x = 2 • x`, `Φ₂ x = 5`, `T₁ x = {Φ₁ x}`, `T₂ x = {Φ₂ x}`,
`U₁ = Set.univ`, `U₂ = Set.univ`, `ε₁ = 1 / 2`, and `ε₂ = 1`, all remaining hypotheses hold, yet
for every real replacement `q` of `(1 - 1)⁻¹`, `(1 - 1) • Φ₁ (q • Φ₂ x) = 0`, `(T₁ ∘ T₂)(0) =
{10}`, and `compAffineErr (1/2) 1 Φ₁ ≤ 5/2`. -/
theorem not_composition_affine_two_at_eps_two_eq_one :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let Φ₁ : E1 →ᵃ[ℝ] E1 := ((2 : ℝ) • LinearMap.id).toAffineMap
    let Φ₂ : E1 →ᵃ[ℝ] E1 := AffineMap.const ℝ E1 (EuclideanSpace.single 0 (5 : ℝ))
    let T₁ : E1 → Set E1 := fun x ↦ {Φ₁ x}
    let T₂ : E1 → Set E1 := fun x ↦ {Φ₂ x}
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧
      IsPointwiseApproximatedBy Set.univ (1 / 2) T₁ (fun x ↦ {Φ₁ x}) ∧
      IsPointwiseApproximatedBy Set.univ 1 T₂ (fun x ↦ {Φ₂ x}) ∧
      SetValuedMap.image T₂ Set.univ ⊆ Set.univ ∧
      (∀ q : ℝ, ¬ IsPointwiseApproximatedBy Set.univ (compAffineErr (1 / 2) 1 Φ₁) (setComp T₁ T₂)
        (fun x ↦ {(1 - (1 : ℝ)) • Φ₁ (q • Φ₂ x)})) ∧
      ¬ IsPointwiseApproximatedBy Set.univ (compAffineErr (1 / 2) 1 Φ₁) (setComp T₁ T₂)
        (fun x ↦ {compAffineApprox 1 Φ₁ Φ₂ x}) := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Φ₁ : E1 →ᵃ[ℝ] E1 := ((2 : ℝ) • LinearMap.id).toAffineMap
  let Φ₂ : E1 →ᵃ[ℝ] E1 := AffineMap.const ℝ E1 (EuclideanSpace.single 0 (5 : ℝ))
  have hnot : ∀ q : ℝ, ¬ IsPointwiseApproximatedBy Set.univ (compAffineErr (1 / 2) 1 Φ₁)
      (setComp (fun x ↦ {Φ₁ x}) (fun x ↦ {Φ₂ x}))
      (fun x ↦ {(1 - (1 : ℝ)) • Φ₁ (q • Φ₂ x)}) := by
    intro q happ
    have hsup : affineClosedBallSup Φ₁ ≤ 2 := by
      rw [affineClosedBallSup_def]
      refine csSup_le ⟨‖Φ₁ 0‖, 0, mem_closedBall_self zero_le_one, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩; dsimp only
      rw [mem_closedBall_zero_iff] at hw
      have hΦ₁w : Φ₁ w = (2 : ℝ) • w := rfl
      rw [hΦ₁w, norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
    have herr_le : compAffineErr (1 / 2) 1 Φ₁ ≤ 5 / 2 := by rw [compAffineErr_apply]; linarith
    have hmem : Φ₁ (Φ₂ 0) ∈ setComp (fun x ↦ {Φ₁ x}) (fun x ↦ {Φ₂ x}) 0 :=
      mem_setComp_iff.mpr ⟨Φ₂ 0, mem_singleton _, mem_singleton _⟩
    have hle := isPointwiseApproximatedBy_iff.mp happ 0 (mem_univ 0)
      (Φ₁ (Φ₂ 0)) hmem ((1 - (1 : ℝ)) • Φ₁ (q • Φ₂ 0)) (mem_singleton _)
    rw [sub_self, zero_smul, sub_zero] at hle
    have hnorm : ‖Φ₁ (Φ₂ 0)‖ = 10 := by
      have hval : Φ₁ (Φ₂ 0) = (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (5 : ℝ) := rfl
      rw [hval, norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
    linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, subset_univ _, hnot, hnot (1 - 1)⁻¹⟩
  · rw [isPointwiseApproximatedBy_iff]
    intro x _ y hy z hz; rw [mem_singleton_iff] at hy hz; rw [hy, hz, sub_self, norm_zero]; norm_num
  · rw [isPointwiseApproximatedBy_iff]
    intro x _ y hy z hz; rw [mem_singleton_iff] at hy hz; rw [hy, hz, sub_self, norm_zero]; norm_num

end BinaryAffineApprox

/-! ### Multi-operator affine composition and vanishing error -/

section ChainAffineApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive `(k + 1)`-fold composite affine approximant $\Phi_{1,\dots,k+1}$. -/
noncomputable def chainAffineApprox :
    (k : ℕ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → (E →ᵃ[ℝ] E)) → (E →ᵃ[ℝ] E)
  | 0, _, Φ => Φ 0
  | k + 1, ε, Φ => compAffineApprox (ε (Fin.last (k + 1)))
      (chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)) (Φ (Fin.last (k + 1)))

/-- Recursive `(k + 1)`-fold composite affine error $\varepsilon_{1,\dots,k+1}$. -/
noncomputable def chainAffineErr :
    (k : ℕ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → (E →ᵃ[ℝ] E)) → ℝ
  | 0, ε, _ => ε 0
  | k + 1, ε, Φ => compAffineErr
      (chainAffineErr k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)) (ε (Fin.last (k + 1)))
      (chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc))
@[simp, grind =] theorem chainAffineApprox_zero (ε : Fin 1 → ℝ) (Φ : Fin 1 → (E →ᵃ[ℝ] E)) :
    chainAffineApprox 0 ε Φ = Φ 0 := rfl
@[simp, grind =] theorem chainAffineErr_zero (ε : Fin 1 → ℝ) (Φ : Fin 1 → (E →ᵃ[ℝ] E)) :
    chainAffineErr 0 ε Φ = ε 0 := rfl
theorem chainAffineApprox_succ (k : ℕ) (ε : Fin (k + 2) → ℝ) (Φ : Fin (k + 2) → (E →ᵃ[ℝ] E)) :
    chainAffineApprox (k + 1) ε Φ = compAffineApprox (ε (Fin.last (k + 1)))
      (chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc))
      (Φ (Fin.last (k + 1))) := rfl
theorem chainAffineErr_succ (k : ℕ) (ε : Fin (k + 2) → ℝ) (Φ : Fin (k + 2) → (E →ᵃ[ℝ] E)) :
    chainAffineErr (k + 1) ε Φ = compAffineErr
      (chainAffineErr k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)) (ε (Fin.last (k + 1)))
      (chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)) := rfl
theorem chainAffineErr_nonneg {k : ℕ} {ε : Fin (k + 1) → ℝ} (Φ : Fin (k + 1) → (E →ᵃ[ℝ] E))
    (hε : ∀ j, 0 ≤ ε j) : 0 ≤ chainAffineErr k ε Φ := by
  induction k with
  | zero => exact hε 0
  | succ k ih => exact compAffineErr_nonneg (ih _ (fun j ↦ hε j.castSucc)) (hε _) _

/-- `chainAffineErr` is positive when all component errors are positive. -/
theorem chainAffineErr_pos {k : ℕ} {ε : Fin (k + 1) → ℝ} (Φ : Fin (k + 1) → (E →ᵃ[ℝ] E))
    (hε : ∀ j, 0 < ε j) : 0 < chainAffineErr k ε Φ := by
  induction k with
  | zero => exact hε 0
  | succ k ih => exact compAffineErr_pos (ih _ (fun j ↦ hε j.castSucc)) (hε _).le _

/-- Prefix composite affine approximant $\Phi_{1,\dots,i+1}$ up to index `i : Fin m`. -/
noncomputable def prefixAffineApprox {m : ℕ} (ε : Fin m → ℝ) (Φ : Fin m → (E →ᵃ[ℝ] E))
    (i : Fin m) : E →ᵃ[ℝ] E :=
  chainAffineApprox i.val (fun j ↦ ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
    (fun j ↦ Φ ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)

/-- Prefix composite affine approximation error $\varepsilon_{1,\dots,i+1}$ up to `i : Fin m`. -/
noncomputable def prefixAffineErr {m : ℕ} (ε : Fin m → ℝ) (Φ : Fin m → (E →ᵃ[ℝ] E))
    (i : Fin m) : ℝ :=
  chainAffineErr i.val (fun j ↦ ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
    (fun j ↦ Φ ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
theorem prefixAffineApprox_def {m : ℕ} (ε : Fin m → ℝ) (Φ : Fin m → (E →ᵃ[ℝ] E)) (i : Fin m) :
    prefixAffineApprox ε Φ i = chainAffineApprox i.val
      (fun j ↦ ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (fun j ↦ Φ ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩) := rfl
theorem prefixAffineErr_def {m : ℕ} (ε : Fin m → ℝ) (Φ : Fin m → (E →ᵃ[ℝ] E)) (i : Fin m) :
    prefixAffineErr ε Φ i = chainAffineErr i.val
      (fun j ↦ ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (fun j ↦ Φ ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩) := rfl
@[simp, grind =] theorem prefixAffineApprox_zero {m : ℕ} (hm : 0 < m) (ε : Fin m → ℝ)
    (Φ : Fin m → (E →ᵃ[ℝ] E)) : prefixAffineApprox ε Φ ⟨0, hm⟩ = Φ ⟨0, hm⟩ := rfl
@[simp, grind =] theorem prefixAffineErr_zero {m : ℕ} (hm : 0 < m) (ε : Fin m → ℝ)
    (Φ : Fin m → (E →ᵃ[ℝ] E)) : prefixAffineErr ε Φ ⟨0, hm⟩ = ε ⟨0, hm⟩ := rfl
/-- Step recurrence for `prefixAffineApprox`. -/
theorem prefixAffineApprox_succ {m i : ℕ} (h : i + 1 < m) (ε : Fin m → ℝ) (Φ : Fin m → E →ᵃ[ℝ] E) :
    prefixAffineApprox ε Φ ⟨i + 1, h⟩ = compAffineApprox (ε ⟨i + 1, h⟩)
      (prefixAffineApprox ε Φ ⟨i, Nat.lt_of_succ_lt h⟩) (Φ ⟨i + 1, h⟩) := rfl
/-- Step recurrence for `prefixAffineErr`. -/
theorem prefixAffineErr_succ {m i : ℕ} (h : i + 1 < m) (ε : Fin m → ℝ) (Φ : Fin m → E →ᵃ[ℝ] E) :
    prefixAffineErr ε Φ ⟨i + 1, h⟩ = compAffineErr
      (prefixAffineErr ε Φ ⟨i, Nat.lt_of_succ_lt h⟩) (ε ⟨i + 1, h⟩)
      (prefixAffineApprox ε Φ ⟨i, Nat.lt_of_succ_lt h⟩) := rfl
theorem prefixAffineErr_nonneg {m : ℕ} {ε : Fin m → ℝ} (Φ : Fin m → (E →ᵃ[ℝ] E))
    (hε : ∀ j, 0 ≤ ε j) (i : Fin m) : 0 ≤ prefixAffineErr ε Φ i :=
  chainAffineErr_nonneg _ (fun _ ↦ hε _)
theorem prefixAffineErr_pos {m : ℕ} {ε : Fin m → ℝ} (Φ : Fin m → (E →ᵃ[ℝ] E)) (hε : ∀ j, 0 < ε j)
    (i : Fin m) : 0 < prefixAffineErr ε Φ i := chainAffineErr_pos _ (fun _ ↦ hε _)

/-- Inductive `(k + 1)`-operator pointwise affine approximation for `chainComp (k + 1) T`. -/
theorem isPointwiseApproximatedBy_chainAffineApprox [FiniteDimensional ℝ E]
    {k : ℕ} {T : Fin (k + 1) → E → Set E} {Φ : Fin (k + 1) → (E →ᵃ[ℝ] E)}
    {U : Fin (k + 1) → Set E} {ε : Fin (k + 1) → ℝ}
    (hεPos : ∀ j, 0 < ε j) (hεNe : ∀ j : Fin (k + 1), 0 < j.val → ε j ≠ 1)
    (hT : ∀ j, IsPointwiseApproximatedBy (U j) (ε j) (T j) (fun x ↦ {Φ j x}))
    (hU : ∀ j : Fin k, SetValuedMap.image (T j.succ) (U j.succ) ⊆ U j.castSucc) :
    IsPointwiseApproximatedBy (U (Fin.last k)) (chainAffineErr k ε Φ) (chainComp (k + 1) T)
      (fun x ↦ {chainAffineApprox k ε Φ x}) := by
  induction k with
  | zero =>
    rw [funext (chainComp_one T), Fin.last_zero, chainAffineErr_zero, chainAffineApprox_zero]
    exact hT 0
  | succ k ih =>
    rw [chainComp_snoc_eq, chainAffineErr_succ, chainAffineApprox_succ]
    have hprev := ih (fun j ↦ hεPos j.castSucc) (fun j hj ↦ hεNe j.castSucc hj)
      (fun j ↦ hT j.castSucc) (fun j ↦ by simpa only [Fin.succ_castSucc] using hU j.castSucc)
    have hstepU : SetValuedMap.image (T (Fin.last (k + 1))) (U (Fin.last (k + 1))) ⊆
        U (Fin.last k).castSucc := by simpa only [Fin.succ_last] using hU (Fin.last k)
    exact isPointwiseApproximatedBy_setComp_affine
      (chainAffineErr_pos _ (fun j ↦ hεPos j.castSucc)) (hεPos (Fin.last (k + 1)))
      (hεNe (Fin.last (k + 1)) (Nat.succ_pos k)) hprev (hT (Fin.last (k + 1))) hstepU

/-- Prefix `(i + 1)`-fold affine approximation of `T` on `U i`. -/
theorem isPointwiseApproximatedBy_prefixAffineApprox [FiniteDimensional ℝ E]
    {m : ℕ} {T : Fin m → E → Set E} {Φ : Fin m → (E →ᵃ[ℝ] E)}
    {U : Fin m → Set E} {ε : Fin m → ℝ}
    (hεPos : ∀ j, 0 < ε j) (hεNe : ∀ j : Fin m, 0 < j.val → ε j ≠ 1)
    (hT : ∀ j, IsPointwiseApproximatedBy (U j) (ε j) (T j) (fun x ↦ {Φ j x}))
    (hU : ∀ j : Fin m, (h : j.val + 1 < m) →
      SetValuedMap.image (T ⟨j.val + 1, h⟩) (U ⟨j.val + 1, h⟩) ⊆ U j) (i : Fin m) :
    IsPointwiseApproximatedBy (U i) (prefixAffineErr ε Φ i)
      (chainComp (i.val + 1) (fun j ↦ T ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩))
      (fun x ↦ {prefixAffineApprox ε Φ i x}) := by
  have hlast : (⟨(Fin.last i.val).val,
      Nat.lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin m) = i := by ext; rfl
  simpa only [prefixAffineErr_def, prefixAffineApprox_def, hlast] using
    isPointwiseApproximatedBy_chainAffineApprox
      (T := fun j ↦ T ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (Φ := fun j ↦ Φ ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (U := fun j ↦ U ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (ε := fun j ↦ ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)
      (fun _ ↦ hεPos _) (fun _ hj ↦ hεNe _ hj) (fun _ ↦ hT _)
      (fun j ↦ hU ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1) i.isLt))

private lemma chainComp_congr_len {X : Type*} {k m : ℕ} (hkm : k = m)
    (F : Fin k → X → Set X) (G : Fin m → X → Set X)
    (hFG : ∀ j : Fin k, F j = G ⟨j.val, hkm ▸ j.isLt⟩) : chainComp k F = chainComp m G := by
  subst hkm; rw [show F = G from funext hFG]

/-- Multi-operator affine approximation of `chainComp m T` on `U ⟨m - 1, _⟩` for `0 < m`. -/
theorem isPointwiseApproximatedBy_chainComp_affine [FiniteDimensional ℝ E]
    {m : ℕ} (hm : 0 < m) {T : Fin m → E → Set E} {Φ : Fin m → (E →ᵃ[ℝ] E)}
    {U : Fin m → Set E} {ε : Fin m → ℝ}
    (hεPos : ∀ i, 0 < ε i) (hεNe : ∀ i : Fin m, 0 < i.val → ε i ≠ 1)
    (hT : ∀ i, IsPointwiseApproximatedBy (U i) (ε i) (T i) (fun x ↦ {Φ i x}))
    (hU : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (T ⟨i.val + 1, h⟩) (U ⟨i.val + 1, h⟩) ⊆ U i) :
    IsPointwiseApproximatedBy (U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (prefixAffineErr ε Φ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (chainComp m T)
      (fun x ↦ {prefixAffineApprox ε Φ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ x}) := by
  let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [← chainComp_congr_len (Nat.sub_add_cancel hm)
    (fun j ↦ T ⟨j.val, Nat.lt_of_lt_of_le j.isLt ilast.isLt⟩) T (fun _ ↦ rfl)]
  exact isPointwiseApproximatedBy_prefixAffineApprox hεPos hεNe hT hU ilast

private lemma exists_bound_affineClosedBallSup_chainAffineApprox [FiniteDimensional ℝ E]
    (k : ℕ) (Φ : Fin (k + 1) → (E →ᵃ[ℝ] E)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : Fin (k + 1) → ℝ, (∀ j, |ε j| ≤ 1 / 2) →
      affineClosedBallSup (chainAffineApprox k ε Φ) ≤ M := by
  induction k with
  | zero => exact ⟨affineClosedBallSup (Φ 0), affineClosedBallSup_nonneg (Φ 0), fun _ _ ↦ le_rfl⟩
  | succ k ih =>
    obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := ih (fun j ↦ Φ j.castSucc)
    let R : ℝ := affineClosedBallSup (Φ (Fin.last (k + 1)))
    have hR_nonneg : 0 ≤ R := affineClosedBallSup_nonneg _
    refine ⟨(2 + 2 * R) * M₀, by positivity, fun ε hε ↦ ?_⟩
    rw [chainAffineApprox_succ, affineClosedBallSup_def]
    refine csSup_le ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; dsimp only
    let Ψ := chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)
    have hΨ_le : affineClosedBallSup Ψ ≤ M₀ := hM₀ _ (fun j ↦ hε j.castSucc)
    have hlast_abs : |ε (Fin.last (k + 1))| ≤ 1 / 2 := hε (Fin.last (k + 1))
    have hlast_ne : ε (Fin.last (k + 1)) ≠ 1 := by
      intro h1; rw [h1, abs_one] at hlast_abs; norm_num at hlast_abs
    rw [compAffineApprox_apply_of_ne_one hlast_ne]
    have hw_le : ‖Φ (Fin.last (k + 1)) w‖ ≤ R := norm_apply_le_affineClosedBallSup _ hw
    calc ‖Ψ (Φ (Fin.last (k + 1)) w) - ε (Fin.last (k + 1)) • Ψ 0‖
        ≤ ‖Ψ (Φ (Fin.last (k + 1)) w)‖ + ‖ε (Fin.last (k + 1)) • Ψ 0‖ := norm_sub_le _ _
      _ ≤ (1 + 2 * ‖Φ (Fin.last (k + 1)) w‖) * affineClosedBallSup Ψ +
            |ε (Fin.last (k + 1))| * ‖Ψ 0‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (norm_apply_le_one_add_two_norm_mul_affineClosedBallSup Ψ _) le_rfl
      _ ≤ (1 + 2 * R) * M₀ + (1 / 2) * M₀ := add_le_add
          (mul_le_mul (by linarith) hΨ_le (affineClosedBallSup_nonneg Ψ) (by positivity))
          (mul_le_mul hlast_abs ((norm_zero_apply_le_affineClosedBallSup Ψ).trans hΨ_le)
            (norm_nonneg _) (by norm_num))
      _ ≤ (2 + 2 * R) * M₀ := by nlinarith

private lemma tendsto_chainAffineErr_zero [FiniteDimensional ℝ E]
    (k : ℕ) (Φ : Fin (k + 1) → (E →ᵃ[ℝ] E)) :
    Tendsto (fun ε : Fin (k + 1) → ℝ ↦ chainAffineErr k ε Φ) (𝓝 0) (𝓝 0) := by
  induction k with
  | zero =>
    simpa only [chainAffineErr_zero, Pi.zero_apply] using
      (continuous_apply (0 : Fin 1)).tendsto (0 : Fin 1 → ℝ)
  | succ k ih =>
    have hinit : Tendsto (fun ε : Fin (k + 2) → ℝ ↦
        chainAffineErr k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun (ε : Fin (k + 2) → ℝ) (j : Fin (k + 1)) ↦ ε j.castSucc) :=
        continuous_pi fun j ↦ continuous_apply j.castSucc
      simpa only [Function.comp_def] using (ih (fun j ↦ Φ j.castSucc)).comp (hcont.tendsto 0)
    obtain ⟨M, _, hM⟩ :=
      exists_bound_affineClosedBallSup_chainAffineApprox k (fun j ↦ Φ j.castSucc)
    have hrem : Tendsto (fun ε : Fin (k + 2) → ℝ ↦
        ε (Fin.last (k + 1)) * affineClosedBallSup
          (chainAffineApprox k (fun j ↦ ε j.castSucc) (fun j ↦ Φ j.castSucc))) (𝓝 0) (𝓝 0) := by
      have hupper : Tendsto (fun ε : Fin (k + 2) → ℝ ↦ |ε (Fin.last (k + 1))| * M)
          (𝓝 0) (𝓝 0) := by
        simpa only [Pi.zero_apply, abs_zero, zero_mul] using
          (((continuous_apply (Fin.last (k + 1))).tendsto (0 : Fin (k + 2) → ℝ)).abs).mul_const M
      refine squeeze_zero_norm' ?_ hupper
      have hev : ∀ᶠ ε : Fin (k + 2) → ℝ in 𝓝 0, ∀ j : Fin (k + 1), |ε j.castSucc| ≤ 1 / 2 := by
        rw [eventually_all]; intro j
        have ht : Tendsto (fun ε : Fin (k + 2) → ℝ ↦ |ε j.castSucc|) (𝓝 0) (𝓝 0) := by
          simpa only [Pi.zero_apply, abs_zero] using
            ((continuous_apply j.castSucc).tendsto (0 : Fin (k + 2) → ℝ)).abs
        exact ht.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hev] with ε hε
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (affineClosedBallSup_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM _ hε) (abs_nonneg _)
    simpa only [chainAffineErr_succ, compAffineErr_apply, add_zero] using hinit.add hrem

/-- Each prefix error `prefixAffineErr ε Φ i` tends to `0` as the component error tuple `ε → 0`. -/
theorem tendsto_prefixAffineErr_zero [FiniteDimensional ℝ E] {m : ℕ}
    (Φ : Fin m → (E →ᵃ[ℝ] E)) (i : Fin m) :
    Tendsto (fun ε : Fin m → ℝ ↦ prefixAffineErr ε Φ i) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun (ε : Fin m → ℝ) (j : Fin (i.val + 1)) ↦
      ε ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩) := continuous_pi fun _ ↦ continuous_apply _
  simpa only [prefixAffineErr_def, Function.comp_def] using
    (tendsto_chainAffineErr_zero i.val _).comp (hcont.tendsto 0)

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι) {f : α → ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun a ↦ f a i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have hsum : Tendsto (fun a ↦ f a i + ∑ j ∈ s, f a j) l (𝓝 0) := by
      simpa only [add_zero] using (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hsum.congr fun _ ↦ (Finset.sum_insert hi).symm

/-- The aggregate shadow error `4 * ∑ i, prefixAffineErr ε Φ i` vanishes as `ε → 0`. -/
theorem tendsto_four_mul_sum_prefixAffineErr_zero [FiniteDimensional ℝ E] {m : ℕ}
    (Φ : Fin m → (E →ᵃ[ℝ] E)) :
    Tendsto (fun ε : Fin m → ℝ ↦ 4 * ∑ i : Fin m, prefixAffineErr ε Φ i) (𝓝 0) (𝓝 0) := by
  have hsum := tendsto_sum_zero Finset.univ fun i _ ↦ tendsto_prefixAffineErr_zero Φ i
  simpa only [mul_zero] using hsum.const_mul 4

end ChainAffineApprox

/-! ### Shadows of cyclic relaxed Douglas--Rachford fixed points under affine approximations -/

section ShadowNoise

private lemma sub_last_eq_sum_sub {E : Type*} [AddCommGroup E] :
    ∀ {m : ℕ} (w : Fin (m + 1) → E),
      w 0 - w (Fin.last m) = ∑ i : Fin m, (w i.castSucc - w i.succ)
  | 0, w => by simp
  | m + 1, w => by
    rw [Fin.sum_univ_castSucc]
    have ih := sub_last_eq_sum_sub (fun j : Fin (m + 1) ↦ w j.castSucc)
    have hsum : (∑ i : Fin m, (w i.castSucc.castSucc - w i.castSucc.succ)) =
        w 0 - w (Fin.last m).castSucc := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih.symm
    rw [hsum, Fin.succ_last, sub_add_sub_cancel]

private lemma chainComp_metricProjSet_nonempty {E : Type*} [PseudoMetricSpace E] [ProperSpace E] :
    ∀ {k : ℕ} {B : Fin k → Set E},
      (∀ j, IsClosed (B j)) → (∀ j, (B j).Nonempty) → ∀ u : E,
      (chainComp k (fun j ↦ NormedSpace.metricProjSet (B j)) u).Nonempty
  | 0, _, _, _, u => ⟨u, by simp⟩
  | k + 1, B, hclosed, hne, u => by
    obtain ⟨v, hv⟩ := chainComp_metricProjSet_nonempty
      (B := fun j ↦ B j.succ) (fun j ↦ hclosed j.succ) (fun j ↦ hne j.succ) u
    obtain ⟨w, hw⟩ := metricProjSet_nonempty_of_isClosed (hclosed 0) (hne 0) v
    exact ⟨w, by rw [chainComp_succ, mem_setComp_iff]; exact ⟨v, hv, hw⟩⟩

private lemma affine_map_relaxedDR_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Ψ : E →ᵃ[ℝ] E) (lam : ℝ) (q r p : E) :
    Ψ (lam • q - lam • r + p) = lam • (Ψ q - Ψ r) + Ψ p := by
  have hcomb : lam • q - lam • r + p = (lam • (q - r)) +ᵥ p := by rw [vadd_eq_add, smul_sub]
  have hlin : Ψ.linear (q - r) = Ψ q - Ψ r := by
    simpa only [vsub_eq_sub] using Ψ.linear_apply_vsub q r
  rw [hcomb, Ψ.map_vadd, vadd_eq_add, map_smul, hlin]

/-- Shadow inclusion under local affine projector approximations: if the two-set relaxed
Douglas--Rachford factors are single-valued along suffixes of `fixSet (cyclicRelaxedDROp hm A lam)
∩ U` and each projector `P_{A_i}` is approximated on `Ui i` by an affine map `Φ i` with error
`ε i > 0` (`ε i ≠ 1` for `0 < i.val`) satisfying the domain invariance inclusions, then every
`A_1`-shadow of `fixSet (cyclicRelaxedDROp hm A lam) ∩ U` is an almost fixed point of
`extCyclicProjOp hm A` with error `4 * ∑ i, prefixAffineErr ε Φ i`. -/
theorem image_metricProjSet_fixSet_subset_approxFixSet_extCyclicProjOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    (hA_ne : ∀ j, (A j).Nonempty) (hA_closed : ∀ j, IsClosed (A j))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {U : Set E} {Ui : Fin m → Set E} {Φ : Fin m → (E →ᵃ[ℝ] E)} {ε : Fin m → ℝ}
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)))
    (hεPos : ∀ i : Fin m, 0 < ε i) (hεNe : ∀ i : Fin m, 0 < i.val → ε i ≠ 1)
    (hΦ : ∀ i : Fin m, IsPointwiseApproximatedBy (Ui i) (ε i)
      (NormedSpace.metricProjSet (A i)) (fun x ↦ {Φ i x}))
    (hU_step : ∀ i : Fin m, (h : i.val + 1 < m) →
      SetValuedMap.image (NormedSpace.metricProjSet (A ⟨i.val + 1, h⟩))
        (Ui ⟨i.val + 1, h⟩) ⊆ Ui i)
    (hU_traj : ∀ i : Fin m, SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.castSucc)
      (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆ Ui i)
    (hU_proj_refl : ∀ i : Fin m, SetValuedMap.image
      (setComp (NormedSpace.metricProjSet (A i)) (metricReflSet (A (cyclicNext hm i))))
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆ Ui i)
    (hU_refl : ∀ i : Fin m, SetValuedMap.image (metricReflSet (A (cyclicNext hm i)))
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆ Ui i)
    (hU_proj : ∀ i : Fin m, SetValuedMap.image (NormedSpace.metricProjSet (A (cyclicNext hm i)))
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam) ∩ U)) ⊆ Ui i) :
    SetValuedMap.image (NormedSpace.metricProjSet (A ⟨0, hm⟩))
      (fixSet (cyclicRelaxedDROp hm A lam) ∩ U) ⊆
      approxFixSet (4 * ∑ i : Fin m, prefixAffineErr ε Φ i) (extCyclicProjOp hm A) := by
  let S : Set E := fixSet (cyclicRelaxedDROp hm A lam) ∩ U
  let Pfx : Fin m → E → Set E := fun i ↦ chainComp (i.val + 1)
    (fun j ↦ NormedSpace.metricProjSet (A ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩))
  have hPfx_ne : ∀ (i : Fin m) (u : E), (Pfx i u).Nonempty := fun _ u ↦
    chainComp_metricProjSet_nonempty (fun _ ↦ hA_closed _) (fun _ ↦ hA_ne _) u
  have hPfx_app := isPointwiseApproximatedBy_prefixAffineApprox hεPos hεNe hΦ hU_step
  intro y₀ hy₀_img
  obtain ⟨x, hxS, hy₀⟩ := SetValuedMap.mem_image_iff.mp hy₀_img
  obtain ⟨z, hz_last, hz_zero, hz_step⟩ :=
    mem_cyclicRelaxedDROp_iff.mp (mem_fixSet_iff.mp hxS.1)
  have hSV' : ∀ j : Fin m, IsSingleValuedOn (relaxedDROp (A j) (A (cyclicNext hm j)) lam)
      (SetValuedMap.image
        (chainSuffix (fun k ↦ relaxedDROp (A k) (A (cyclicNext hm k)) lam) j.succ) S) :=
    fun j ↦ by simpa only [← cyclicRelaxedDRSuffix_def] using hSV j
  obtain ⟨hz_suf, hz_sing⟩ := chainSuffix_eq_singleton_of_trajectory hSV' hxS hz_last hz_step
  have hz_mem_img : ∀ k : Fin (m + 1),
      z k ∈ SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam k) S := fun k ↦ by
    refine SetValuedMap.mem_image_iff.mpr ⟨x, hxS, ?_⟩
    rw [cyclicRelaxedDRSuffix_def, hz_suf k]; exact mem_singleton _
  have hstep_bound : ∀ (i : Fin m) {a p b : E}, a ∈ Pfx i (z i.castSucc) →
      p ∈ NormedSpace.metricProjSet (A (cyclicNext hm i)) (z i.succ) → b ∈ Pfx i p →
      ‖a - b‖ ≤ 4 * prefixAffineErr ε Φ i := by
    intro i a p b ha hp hb
    let r : E := (2 : ℝ) • p - z i.succ
    have hr_refl : r ∈ metricReflSet (A (cyclicNext hm i)) (z i.succ) :=
      two_smul_sub_mem_metricReflSet hp
    obtain ⟨q, hq⟩ := metricProjSet_nonempty_of_isClosed (hA_closed i) (hA_ne i) r
    have hzi_eq := relaxedDROp_eq_sub_refl_add_proj_of_eq_singleton (hz_sing i) hp hq
    have hzi_Ui : z i.castSucc ∈ Ui i := hU_traj i (hz_mem_img i.castSucc)
    have hsucc_img := hz_mem_img i.succ
    have hp_Ui : p ∈ Ui i := hU_proj i (SetValuedMap.mem_image_iff.mpr ⟨z i.succ, hsucc_img, hp⟩)
    have hr_Ui : r ∈ Ui i :=
      hU_refl i (SetValuedMap.mem_image_iff.mpr ⟨z i.succ, hsucc_img, hr_refl⟩)
    have hq_Ui : q ∈ Ui i := hU_proj_refl i (SetValuedMap.mem_image_iff.mpr
      ⟨z i.succ, hsucc_img, mem_setComp_iff.mpr ⟨r, hr_refl, hq⟩⟩)
    obtain ⟨c, hc_pre⟩ := chainComp_metricProjSet_nonempty (k := i.val)
      (B := fun j : Fin i.val ↦ A ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
      (fun _ ↦ hA_closed _) (fun _ ↦ hA_ne _) q
    have hPfx_snoc : ∀ u : E, Pfx i u = setComp
        (chainComp i.val (fun j : Fin i.val ↦
          NormedSpace.metricProjSet (A ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)))
        (NormedSpace.metricProjSet (A i)) u := fun u ↦ by
      have hlast : (⟨(Fin.last i.val).val,
          Nat.lt_of_lt_of_le (Fin.last i.val).isLt i.isLt⟩ : Fin m) = i := by ext; rfl
      simpa only [Pfx, hlast, Fin.val_castSucc] using chainComp_snoc i.val
        (fun j ↦ NormedSpace.metricProjSet (A ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩)) u
    have hc_q : c ∈ Pfx i q := by
      rw [hPfx_snoc, mem_setComp_iff]
      exact ⟨q, NormedSpace.self_mem_metricProjSet (NormedSpace.metricProjSet_subset _ _ hq),
        hc_pre⟩
    have hc_r : c ∈ Pfx i r := by rw [hPfx_snoc, mem_setComp_iff]; exact ⟨q, hq, hc_pre⟩
    let Ψ := prefixAffineApprox ε Φ i
    let δ := prefixAffineErr ε Φ i
    have ha_err := isPointwiseApproximatedBy_iff.mp (hPfx_app i) _ hzi_Ui a ha _ (mem_singleton _)
    have hb_err := isPointwiseApproximatedBy_iff.mp (hPfx_app i) _ hp_Ui b hb _ (mem_singleton _)
    have hcq_err := isPointwiseApproximatedBy_iff.mp (hPfx_app i) _ hq_Ui c hc_q _ (mem_singleton _)
    have hcr_err := isPointwiseApproximatedBy_iff.mp (hPfx_app i) _ hr_Ui c hc_r _ (mem_singleton _)
    have hdecomp : a - b = (a - Ψ (z i.castSucc)) + lam • (Ψ q - Ψ r) + (Ψ p - b) := by
      have hΨ_zi : Ψ (z i.castSucc) = lam • (Ψ q - Ψ r) + Ψ p := by
        rw [hzi_eq, affine_map_relaxedDR_comb]
      rw [hΨ_zi]; abel
    have hqr_diff : ‖Ψ q - Ψ r‖ ≤ 2 * δ := by
      rw [show Ψ q - Ψ r = (Ψ q - c) + (c - Ψ r) by abel]
      calc ‖(Ψ q - c) + (c - Ψ r)‖ ≤ ‖Ψ q - c‖ + ‖c - Ψ r‖ := norm_add_le _ _
        _ = ‖c - Ψ q‖ + ‖c - Ψ r‖ := by rw [norm_sub_rev]
        _ ≤ δ + δ := add_le_add hcq_err hcr_err
        _ = 2 * δ := by ring
    have hlam_qr : ‖lam • (Ψ q - Ψ r)‖ ≤ 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hlam.2).trans hqr_diff
    rw [hdecomp]
    calc ‖(a - Ψ (z i.castSucc)) + lam • (Ψ q - Ψ r) + (Ψ p - b)‖
        ≤ ‖(a - Ψ (z i.castSucc)) + lam • (Ψ q - Ψ r)‖ + ‖Ψ p - b‖ := norm_add_le _ _
      _ ≤ ‖a - Ψ (z i.castSucc)‖ + ‖lam • (Ψ q - Ψ r)‖ + ‖b - Ψ p‖ := by
          rw [norm_sub_rev (Ψ p) b]; exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ δ + 2 * δ + δ := add_le_add (add_le_add ha_err hlam_qr) hb_err
      _ = 4 * δ := by ring
  let p : Fin m → E := fun i ↦ if h : i.val + 1 < m then
    (metricProjSet_nonempty_of_isClosed (hA_closed ⟨i.val + 1, h⟩)
      (hA_ne ⟨i.val + 1, h⟩) (z i.succ)).choose else y₀
  have hp : ∀ i : Fin m, p i ∈ NormedSpace.metricProjSet (A (cyclicNext hm i)) (z i.succ) := by
    intro i; dsimp only [p]; split_ifs with h
    · rw [cyclicNext_of_lt hm h]; exact (metricProjSet_nonempty_of_isClosed
        (hA_closed ⟨i.val + 1, h⟩) (hA_ne ⟨i.val + 1, h⟩) (z i.succ)).choose_spec
    · have heq : i.val + 1 = m := Nat.le_antisymm i.isLt (Nat.not_lt.mp h)
      rw [cyclicNext_of_add_one_eq hm heq, (Fin.ext heq : i.succ = Fin.last m), hz_last]; exact hy₀
  let b : Fin m → E := fun i ↦ (hPfx_ne i (p i)).choose
  have hb : ∀ i : Fin m, b i ∈ Pfx i (p i) := fun i ↦ (hPfx_ne i (p i)).choose_spec
  let w : Fin (m + 1) → E := Fin.cases y₀ b
  have hw_castSucc : ∀ i : Fin m, w i.castSucc ∈ Pfx i (z i.castSucc) := by
    intro i; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0; subst hi
      have hcs : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
      have hw0 : w 0 = y₀ := rfl
      rw [hcs, hw0, hz_zero]; dsimp only [Pfx]; rw [chainComp_one]; exact hy₀
    · let k : ℕ := i.val - 1
      have hk1 : k + 1 = i.val := Nat.sub_add_cancel hipos
      have hk_lt : k + 1 < m := hk1 ▸ i.isLt
      let i' : Fin m := ⟨k, Nat.lt_of_succ_lt hk_lt⟩
      rw [(Fin.ext hk1.symm : i.castSucc = i'.succ)]; change b i' ∈ Pfx i (z i'.succ)
      have hsnoc : Pfx ⟨k + 1, hk_lt⟩ (z i'.succ) =
          setComp (Pfx i') (NormedSpace.metricProjSet (A ⟨k + 1, hk_lt⟩)) (z i'.succ) := by
        have hlast : (⟨(Fin.last (k + 1)).val,
            Nat.lt_of_lt_of_le (Fin.last (k + 1)).isLt hk_lt⟩ : Fin m) = ⟨k + 1, hk_lt⟩ := by
          ext; rfl
        simpa only [Pfx, i', hlast, Fin.val_castSucc] using chainComp_snoc (k + 1)
          (fun j ↦ NormedSpace.metricProjSet (A ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_lt⟩))
          (z i'.succ)
      rw [(Fin.ext hk1.symm : i = ⟨k + 1, hk_lt⟩), hsnoc, mem_setComp_iff]
      have hi'_lt : i'.val + 1 < m := hk_lt
      exact ⟨p i', by simpa only [cyclicNext_of_lt hm hi'_lt] using hp i', hb i'⟩
  have herr_nonneg : 0 ≤ 4 * ∑ i : Fin m, prefixAffineErr ε Φ i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ (prefixAffineErr_pos Φ hεPos i).le)
  rw [mem_approxFixSet_iff_exists_norm_sub_le herr_nonneg]
  refine ⟨w (Fin.last m), ?_, ?_⟩
  · let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlen : ilast.val + 1 = m := Nat.sub_add_cancel hm
    have hp_last : p ilast = y₀ := dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hw_last_mem : w (Fin.last m) ∈ Pfx ilast y₀ := by
      rw [← (Fin.ext hlen : ilast.succ = Fin.last m)]
      simpa only [w, Fin.cases_succ, hp_last] using hb ilast
    have hPfx_last : Pfx ilast = cyclicProjOp m A :=
      (cyclicProjOp_def m A).trans (chainComp_congr_len hlen _ _ fun _ ↦ rfl).symm |>.symm
    rw [extCyclicProjOp_apply, mem_setComp_iff]
    exact ⟨y₀, NormedSpace.self_mem_metricProjSet (NormedSpace.metricProjSet_subset _ _ hy₀),
      hPfx_last ▸ hw_last_mem⟩
  · have hw0 : w 0 = y₀ := rfl
    rw [← hw0, sub_last_eq_sum_sub w, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      hstep_bound i (hw_castSucc i) (hp i) (by simpa only [w, Fin.cases_succ] using hb i))
end ShadowNoise

/-! ### Full-row-rank matrix characterizations of linear tangent cones and Shapiro$^+$ -/

section LinearTangentConeShapiro

/-- A real `r × n` matrix `𝒜` has full row rank if `𝒜.mulVec : (Fin n → ℝ) → (Fin r → ℝ)` is
surjective. -/
def IsFullRowRankMatrix {r n : ℕ} (𝒜 : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  Function.Surjective 𝒜.mulVec
theorem isFullRowRankMatrix_def {r n : ℕ} (𝒜 : Matrix (Fin r) (Fin n) ℝ) :
    IsFullRowRankMatrix 𝒜 = Function.Surjective 𝒜.mulVec := rfl
@[simp, grind =] theorem isFullRowRankMatrix_iff {r n : ℕ} {𝒜 : Matrix (Fin r) (Fin n) ℝ} :
    IsFullRowRankMatrix 𝒜 ↔ Function.Surjective 𝒜.mulVec := Iff.rfl

/-- If `𝒜` has full row rank, then `𝒜.transpose.mulVec` is injective. -/
theorem IsFullRowRankMatrix.mulVec_transpose_injective {r n : ℕ} {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) : Function.Injective 𝒜.transpose.mulVec := by
  intro u v huv
  have hsub : 𝒜ᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  refine sub_eq_zero.mp (funext fun i ↦ ?_)
  obtain ⟨w, hw⟩ := h𝒜 (Pi.single i 1)
  have hdot : dotProduct (u - v) (𝒜 *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsub, zero_dotProduct]
  rwa [hw, dotProduct_single, mul_one] at hdot

/-- Over `ℝ`, if `𝒜 : Matrix (Fin r) (Fin n) ℝ` has full row rank, `𝒜 * 𝒜.transpose` is a unit. -/
theorem IsFullRowRankMatrix.isUnit_mul_transpose {r n : ℕ} {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) : IsUnit (𝒜 * 𝒜.transpose) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  let d : Fin r → ℝ := u - v
  have hd : (𝒜 * 𝒜ᵀ) *ᵥ d = 0 := by dsimp only [d]; rw [Matrix.mulVec_sub, huv, sub_self]
  have hdot : dotProduct (𝒜ᵀ *ᵥ d) (𝒜ᵀ *ᵥ d) = 0 := by
    calc dotProduct (𝒜ᵀ *ᵥ d) (𝒜ᵀ *ᵥ d) = dotProduct (d ᵥ* 𝒜) (𝒜ᵀ *ᵥ d) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct d ((𝒜 * 𝒜ᵀ) *ᵥ d) := by
          rw [← Matrix.dotProduct_mulVec d 𝒜 _, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hd, dotProduct_zero]
  have hzero : 𝒜ᵀ *ᵥ d = 0 := funext fun j ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg ((𝒜ᵀ *ᵥ d) k)).mp
      hdot j (Finset.mem_univ j)
  exact sub_eq_zero.mp
    (h𝒜.mulVec_transpose_injective (by simpa only [Matrix.mulVec_zero] using hzero))

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous linear operator representing $\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}
\mathcal{A}$ in an orthonormal basis `b`. -/
noncomputable def matrixOrthProjLin {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) : E →L[ℝ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (Matrix.toEuclideanLin (𝒜.transpose * (𝒜 * 𝒜.transpose)⁻¹ * 𝒜)).toContinuousLinearMap ∘L
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap
theorem matrixOrthProjLin_def {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) : matrixOrthProjLin b 𝒜 =
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (Matrix.toEuclideanLin (𝒜.transpose * (𝒜 * 𝒜.transpose)⁻¹ * 𝒜)).toContinuousLinearMap ∘L
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap := rfl
theorem matrixOrthProjLin_apply {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) (z : E) : matrixOrthProjLin b 𝒜 z =
      b.repr.symm (Matrix.toEuclideanLin (𝒜.transpose * (𝒜 * 𝒜.transpose)⁻¹ * 𝒜) (b.repr z)) :=
  rfl
@[simp] theorem repr_matrixOrthProjLin_apply {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) (z : E) :
    (b.repr (matrixOrthProjLin b 𝒜 z) : Fin n → ℝ) =
      (𝒜.transpose * (𝒜 * 𝒜.transpose)⁻¹ * 𝒜) *ᵥ (b.repr z) := by
  rw [matrixOrthProjLin_apply, LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Shapiro$^+$ constant $k = \|\mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A}\|$
associated with `b` and `𝒜`. -/
noncomputable def shapiroMatrixConst {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) : ℝ := ‖matrixOrthProjLin b 𝒜‖
theorem shapiroMatrixConst_def {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) : shapiroMatrixConst b 𝒜 = ‖matrixOrthProjLin b 𝒜‖ := rfl
theorem shapiroMatrixConst_nonneg {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (𝒜 : Matrix (Fin r) (Fin n) ℝ) : 0 ≤ shapiroMatrixConst b 𝒜 := norm_nonneg _

/-- Residual formula $z - P_K(z) = \mathcal{A}^\top (\mathcal{A}\mathcal{A}^\top)^{-1}\mathcal{A} z$
when `𝒜` has full row rank and characterizes `K = {x | 𝒜 (b.repr x) = 0}`. -/
theorem sub_starProjection_eq_matrixOrthProjLin {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {𝒜 : Matrix (Fin r) (Fin n) ℝ} (h𝒜 : IsFullRowRankMatrix 𝒜)
    {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) (z : E) :
    z - (K.starProjection z : E) = matrixOrthProjLin b 𝒜 z := by
  have hmem_iff : ∀ x : E, x ∈ K ↔ 𝒜 *ᵥ (b.repr x) = 0 := fun x ↦ by
    change x ∈ (K : Set E) ↔ _; rw [hK]; rfl
  have hunit : IsUnit (𝒜 * 𝒜ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp h𝒜.isUnit_mul_transpose
  let p : E := z - matrixOrthProjLin b 𝒜 z
  have hp_mem : p ∈ K := by
    rw [hmem_iff]
    have hrepr : (b.repr p : Fin n → ℝ) =
        (b.repr z : Fin n → ℝ) - (b.repr (matrixOrthProjLin b 𝒜 z) : Fin n → ℝ) := by simp [p]
    rw [hrepr, Matrix.mulVec_sub, repr_matrixOrthProjLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc 𝒜 𝒜ᵀ, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mul, sub_self]
  have horth : z - p ∈ Kᗮ := by
    rw [sub_sub_cancel z _, Submodule.mem_orthogonal]; intro u hu
    rw [← b.repr.inner_map_map u (matrixOrthProjLin b 𝒜 z), PiLp.inner_apply]
    have hdot : (∑ i : Fin n, (matrixOrthProjLin b 𝒜 z |> b.repr) i * (b.repr u) i) =
        dotProduct (b.repr u) ((𝒜ᵀ * (𝒜 * 𝒜ᵀ)⁻¹ * 𝒜) *ᵥ (b.repr z)) := by
      rw [repr_matrixOrthProjLin_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hdot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, (hmem_iff u).mp hu, zero_dotProduct]
  rw [Submodule.eq_starProjection_of_mem_orthogonal hp_mem horth]; exact sub_sub_cancel z _

/-- Under `(K : Set E) = {x | 𝒜 *ᵥ (b.repr x) = 0}`, `matrixOrthProjLin b 𝒜 = Kᗮ.starProjection`. -/
theorem matrixOrthProjLin_eq_orthogonal_starProjection {r n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) :
    matrixOrthProjLin b 𝒜 = Kᗮ.starProjection := by
  ext z; rw [← sub_starProjection_eq_matrixOrthProjLin b h𝒜 hK z]
  exact (eq_sub_of_add_eq' (K.starProjection_add_starProjection_orthogonal z)).symm

/-- For full-row-rank `𝒜 : Matrix (Fin r) (Fin n) ℝ` characterizing `K`, `1 ≤ r ↔ K ≠ ⊤`. -/
theorem one_le_iff_ne_top_of_isFullRowRankMatrix {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {𝒜 : Matrix (Fin r) (Fin n) ℝ} (h𝒜 : IsFullRowRankMatrix 𝒜)
    {K : Submodule ℝ E} (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) : 1 ≤ r ↔ K ≠ ⊤ := by
  have hmem_iff : ∀ x : E, x ∈ K ↔ 𝒜 *ᵥ (b.repr x) = 0 := fun x ↦ by
    change x ∈ (K : Set E) ↔ _; rw [hK]; rfl
  refine ⟨fun hr htop ↦ ?_, fun hne ↦ ?_⟩
  · let i₀ : Fin r := ⟨0, hr⟩
    obtain ⟨v, hv⟩ := h𝒜 (Pi.single i₀ (1 : ℝ))
    let x : E := b.repr.symm (WithLp.toLp 2 v)
    have hzero : 𝒜 *ᵥ (b.repr x) = 0 := (hmem_iff x).mp (htop ▸ Submodule.mem_top)
    have hb_x : (b.repr x : Fin n → ℝ) = v := by simp [x]
    rw [hb_x, hv] at hzero
    have h10 := congr_fun hzero i₀
    rw [Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10
  · by_contra hr; have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr; subst hr0
    exact hne (Submodule.eq_top_iff'.mpr fun x ↦ (hmem_iff x).mpr (funext fun i ↦ Fin.elim0 i))

/-- When `𝒜` has full row rank, characterizes `K`, and `K ≠ ⊤`, `shapiroMatrixConst b 𝒜 = 1`. -/
theorem shapiroMatrixConst_eq_one_of_ne_top [FiniteDimensional ℝ E] {r n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) {K : Submodule ℝ E} (hK_ne : K ≠ ⊤)
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) : shapiroMatrixConst b 𝒜 = 1 := by
  have horth_ne : Kᗮ ≠ ⊥ := fun hbot ↦
    hK_ne (by rw [← K.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top])
  rw [shapiroMatrixConst_def, matrixOrthProjLin_eq_orthogonal_starProjection b h𝒜 hK]
  exact Kᗮ.norm_starProjection horth_ne

/-- When `𝒜` has full row rank, characterizes `K`, and `1 ≤ r`, `shapiroMatrixConst b 𝒜 = 1`. -/
theorem shapiroMatrixConst_eq_one [FiniteDimensional ℝ E] {r n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) {K : Submodule ℝ E}
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) (hr : 1 ≤ r) :
    shapiroMatrixConst b 𝒜 = 1 :=
  shapiroMatrixConst_eq_one_of_ne_top b h𝒜
    ((one_le_iff_ne_top_of_isFullRowRankMatrix b h𝒜 hK).mp hr) hK
theorem shapiroMatrixConst_pos [FiniteDimensional ℝ E] {r n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) {K : Submodule ℝ E} (hK_ne : K ≠ ⊤)
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) : 0 < shapiroMatrixConst b 𝒜 := by
  rw [shapiroMatrixConst_eq_one_of_ne_top b h𝒜 hK_ne hK]; exact zero_lt_one

/-- When `K = ⊤`, any full-row-rank `𝒜` characterizing `K` yields `shapiroMatrixConst b 𝒜 = 0`. -/
theorem shapiroMatrixConst_eq_zero_of_eq_top {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {𝒜 : Matrix (Fin r) (Fin n) ℝ} (h𝒜 : IsFullRowRankMatrix 𝒜)
    {K : Submodule ℝ E} [K.HasOrthogonalProjection] (hK_top : K = ⊤)
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) : shapiroMatrixConst b 𝒜 = 0 := by
  have h0 : matrixOrthProjLin b 𝒜 = 0 := by
    ext z; rw [← sub_starProjection_eq_matrixOrthProjLin b h𝒜 hK z]
    rw [K.starProjection_eq_self_iff.mpr (hK_top ▸ Submodule.mem_top), sub_self, zero_apply]
  rw [shapiroMatrixConst_def, h0, norm_zero]

private lemma infDist_submodule_le_shapiroMatrixConst {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {𝒜 : Matrix (Fin r) (Fin n) ℝ} (h𝒜 : IsFullRowRankMatrix 𝒜)
    {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) (z : E) :
    infDist z (K : Set E) ≤ shapiroMatrixConst b 𝒜 * ‖z‖ := by
  calc infDist z (K : Set E) ≤ dist z (K.starProjection z : E) :=
        infDist_le_dist_of_mem (K.starProjection_apply_mem z)
    _ = ‖matrixOrthProjLin b 𝒜 z‖ := by
        rw [dist_eq_norm, sub_starProjection_eq_matrixOrthProjLin b h𝒜 hK z]
    _ ≤ shapiroMatrixConst b 𝒜 * ‖z‖ := (matrixOrthProjLin b 𝒜).le_opNorm z

/-- Global Shapiro$^+$ property on `Set.univ` when `posTangentConeAt S x₀` at `x₀ ∈ S` is a proper
subspace `K ≠ ⊤` characterized by full-row-rank `𝒜` in orthonormal basis `b`. -/
theorem hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule [FiniteDimensional ℝ E]
    {S : Set E} {x₀ : E} (hx₀ : x₀ ∈ S) {K : Submodule ℝ E} (hK_ne : K ≠ ⊤)
    (htan : posTangentConeAt S x₀ = (K : Set E))
    {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) :
    HasShapiroPlusOn S Set.univ x₀ (shapiroMatrixConst b 𝒜) := by
  rw [hasShapiroPlusOn_iff]
  refine ⟨hx₀, univ_mem, shapiroMatrixConst_pos b h𝒜 hK_ne hK, fun x _ y hy ↦ ?_⟩
  by_cases hyx : y = x₀
  · rw [hyx, htan]; exact infDist_submodule_le_shapiroMatrixConst b h𝒜 hK (x - x₀)
  · calc infDist (x - y) (posTangentConeAt S y) ≤ dist (x - y) 0 :=
          infDist_le_dist_of_mem (VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hy.1)
      _ = 1 * ‖x - y‖ := by rw [dist_zero_right, one_mul]
      _ = shapiroMatrixConst b 𝒜 * ‖x - y‖ := by
          rw [shapiroMatrixConst_eq_one_of_ne_top b h𝒜 hK_ne hK]

/-- Pointwise Shapiro$^+$ property at `x₀ ∈ S` when `posTangentConeAt S x₀` is a proper linear
subspace `K ≠ ⊤` characterized by full-row-rank `𝒜` in orthonormal basis `b`. -/
theorem hasShapiroPlusAt_of_posTangentConeAt_eq_submodule [FiniteDimensional ℝ E]
    {S : Set E} {x₀ : E} (hx₀ : x₀ ∈ S) {K : Submodule ℝ E} (hK_ne : K ≠ ⊤)
    (htan : posTangentConeAt S x₀ = (K : Set E))
    {r n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {𝒜 : Matrix (Fin r) (Fin n) ℝ}
    (h𝒜 : IsFullRowRankMatrix 𝒜) (hK : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0}) :
    HasShapiroPlusAt S x₀ (shapiroMatrixConst b 𝒜) :=
  hasShapiroPlusAt_iff.mpr
    ⟨Set.univ, hasShapiroPlusOn_univ_of_posTangentConeAt_eq_submodule hx₀ hK_ne htan b h𝒜 hK⟩

/-- Every subspace `K : Submodule ℝ E` of a finite-dimensional real inner product space admits a
full-row-rank matrix `𝒜` characterizing `K` relative to any `Fin n`-indexed orthonormal basis `b`,
with `K ≠ ⊤ ↔ 1 ≤ r`. -/
theorem exists_fullRowRankMatrix_characterizing_submodule [FiniteDimensional ℝ E]
    {n : ℕ} (K : Submodule ℝ E) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ (r : ℕ) (𝒜 : Matrix (Fin r) (Fin n) ℝ),
      IsFullRowRankMatrix 𝒜 ∧ (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0} ∧ (K ≠ ⊤ ↔ 1 ≤ r) := by
  let r : ℕ := Module.finrank ℝ ↥Kᗮ
  let u : OrthonormalBasis (Fin r) ℝ ↥Kᗮ := stdOrthonormalBasis ℝ ↥Kᗮ
  let 𝒜 : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ b.repr (u i : E) j
  have hmul_eq : ∀ (x : E) (i : Fin r), (𝒜 *ᵥ (b.repr x)) i = ⟪(u i : E), x⟫_ℝ := fun x i ↦ by
    rw [← b.repr.inner_map_map (u i : E) x, PiLp.inner_apply]
    simp only [𝒜, Matrix.mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
      mul_comm]
  have hfull : IsFullRowRankMatrix 𝒜 := by
    rw [isFullRowRankMatrix_iff]; intro w
    let y : ↥Kᗮ := u.repr.symm (WithLp.toLp 2 w)
    refine ⟨b.repr (y : E), funext fun i ↦ ?_⟩
    have hinner : ⟪(u i : E), (y : E)⟫_ℝ = ⟪u i, y⟫_ℝ := rfl
    rw [hmul_eq (y : E) i, hinner, ← u.repr_apply_apply y i]; simp [y]
  have hchar : (K : Set E) = {x : E | 𝒜 *ᵥ (b.repr x) = 0} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
    refine ⟨fun hx ↦ funext fun i ↦ (hmul_eq x i).trans (hx (u i : E) (u i).2), fun hx y hy ↦ ?_⟩
    let y' : ↥Kᗮ := ⟨y, hy⟩
    have hsum : y = ∑ i : Fin r, u.repr y' i • (u i : E) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (u.sum_repr y').symm
    rw [hsum, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, ← hmul_eq x i, hx, Pi.zero_apply, mul_zero]
  exact ⟨r, 𝒜, hfull, hchar, (one_le_iff_ne_top_of_isFullRowRankMatrix b hfull hchar).symm⟩

/-- Counterexample refuting the linear-tangent-cone Shapiro$^+$ proposition when the tangent cone
is `⊤`: on `E = EuclideanSpace ℝ (Fin 1)` with `S = Set.univ` and `x₀ = 0`, `posTangentConeAt S 0 =
((⊤ : Submodule ℝ E) : Set E)`, a full-row-rank matrix characterizing `⊤` exists (`r = 0`), yet for
every full-row-rank `𝒜` characterizing `⊤`, `shapiroMatrixConst b 𝒜 = 0` and
`¬ HasShapiroPlusAt S 0 (shapiroMatrixConst b 𝒜)`. -/
theorem not_hasShapiroPlusAt_shapiroMatrixConst_of_eq_top :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let b : OrthonormalBasis (Fin 1) ℝ E1 := EuclideanSpace.basisFun (Fin 1) ℝ
    (0 : E1) ∈ (Set.univ : Set E1) ∧
      posTangentConeAt (Set.univ : Set E1) 0 = ((⊤ : Submodule ℝ E1) : Set E1) ∧
      (∃ (r : ℕ) (𝒜 : Matrix (Fin r) (Fin 1) ℝ), IsFullRowRankMatrix 𝒜 ∧
        ((⊤ : Submodule ℝ E1) : Set E1) = {x : E1 | 𝒜 *ᵥ (b.repr x) = 0}) ∧
      ∀ (r : ℕ) (𝒜 : Matrix (Fin r) (Fin 1) ℝ), IsFullRowRankMatrix 𝒜 →
        ((⊤ : Submodule ℝ E1) : Set E1) = {x : E1 | 𝒜 *ᵥ (b.repr x) = 0} →
        r = 0 ∧ shapiroMatrixConst b 𝒜 = 0 ∧
          ¬ HasShapiroPlusAt (Set.univ : Set E1) 0 (shapiroMatrixConst b 𝒜) := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let b : OrthonormalBasis (Fin 1) ℝ E1 := EuclideanSpace.basisFun (Fin 1) ℝ
  refine ⟨mem_univ 0, VariationalAnalysis.posTangentConeAt_submodule_of_isClosed
    (⊤ : Submodule ℝ E1) isClosed_univ Submodule.mem_top, ?_, ?_⟩
  · refine ⟨0, 0, isFullRowRankMatrix_iff.mpr fun _ ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩, ?_⟩
    ext x; simp only [Submodule.top_coe, mem_univ, Set.mem_ofPred_eq, true_iff]
    exact funext fun i ↦ Fin.elim0 i
  · intro r 𝒜 h𝒜 htop_char
    have hr0 : r = 0 := by
      by_contra hr_ne
      exact (one_le_iff_ne_top_of_isFullRowRankMatrix b h𝒜 htop_char).mp
        (Nat.pos_of_ne_zero hr_ne) rfl
    have hk0 : shapiroMatrixConst b 𝒜 = 0 := shapiroMatrixConst_eq_zero_of_eq_top b h𝒜 rfl htop_char
    refine ⟨hr0, hk0, ?_⟩
    rw [hk0, hasShapiroPlusAt_iff]; rintro ⟨_, hV⟩
    exact lt_irrefl (0 : ℝ) (hasShapiroPlusOn_iff.mp hV).2.2.1

end InnerProduct
end LinearTangentConeShapiro
end Papers.arxiv_2502_12285
