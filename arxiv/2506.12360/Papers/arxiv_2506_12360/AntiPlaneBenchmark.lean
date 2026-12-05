module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12360.AdaptivePhaseFieldEnergy
public import Papers.arxiv_2506_12360.AdaptiveRefinement
public import Papers.arxiv_2506_12360.ContinuousWeakFormulation
public import Papers.arxiv_2506_12360.DiscreteFiniteElement
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Galerkin Conformity Bridges and Mode-III Anti-Plane Edge-Crack Benchmark

This module formalizes under standard Lean axioms the exact Galerkin conformity bridges between the
continuous weak/energy formulations and the $\mathbb{P}_1$ finite element formulation, together
with the Mode-III (tearing) anti-plane edge-crack benchmark problem of Subsections 4.3–4.5 on the
unit square $(0, 1)^2$:

1. **Variational and Galerkin conformity bridges**:
   * `contBilinearA1_eq_varU` and `contBilinearA2_sub_contLinearL2_eq_varVFieldXi` equate the
     continuous weak variational forms of Subsection 3.1 (`Eqs. (23a)–(23d)`) with the exact first
     Gateaux variations of the three-field adaptive `AT1` energy of Subsection 2.2
     (`Eqs. (21a)–(21b)`, `\label{eq:Eu_field_xi}`–`\label{eq:Ev_field_xi}`).
   * `discBilinearA1_eq_contBilinearA1_scalarFEToW1p`,
     `discBilinearA2_eq_contBilinearA2_scalarFEToW1p`,
     `discLinearL2_eq_contLinearL2_scalarFEToW1p`, and
     `discAT1Energy_eq_adaptiveEnergyFieldXi_scalarFEToW1p` prove that the element-summed
     $\mathbb{P}_1$ forms of Subsection 3.2 (`\begin{dwf}`) coincide identically with the
     continuous Sobolev forms under the canonical embedding `FiniteElement.scalarFEToW1p`.
2. **Subsection 4.3 Mode-III edge-crack geometry and opposing shear boundary loading**:
   * `topEdgeCrackSet` ($\Gamma_c = \{1/2\} \times [y_{\mathrm{tip}}, 1]$) with exact
     $1$-dimensional Hausdorff measure $1 - y_{\mathrm{tip}}$, and `modeIIITopBoundaryDisp`
     encoding the opposing top-edge shear displacement $u = \mp c\,t$ across $x_1 = 1/2$.
   * `modeIIIRampFE` and `modeIIITopDirichletFacets` on `uniformTriMesh (2 * m)` ($m \ge 2$),
     providing a conforming $\mathbb{P}_1$ Dirichlet lift matching $\mp c\,t$ on all left/right
     top-edge loading facets while leaving the crack-mouth neighborhood traction-free.
3. **Subsections 4.4–4.5 non-degenerate Mode-III solvability and joint benchmark verification**:
   * `pressureGradNormSq_pos_of_mem_modeIIIDirichlet` and `modeIII_staggered_step_wellPosed` prove
     that every nonzero Mode-III tearing load ($c \ne 0$, $t \ne 0$) forces a strictly non-constant
     unique discrete displacement $u_h^n$ ($\int_\Omega \|\nabla u_h^n\|^2 > 0$), ensuring unique
     solvability of both the displacement sub-problem `Eq. (24a)` and the unconstrained
     homogeneous-Neumann phase-field sub-problem `Eq. (24b)`.
   * `section44_45_benchmark_joint_verification` jointly instantiates the paper's physical
     benchmark parameters ($\mu = 80.8$, $G_c = 2.7$, $c_v = 8/3$, $\eta = 10^{-10}$,
     $\zeta = 31640.6$, $\alpha = 3.125$) across all four simulation grids
     $N \in \{64, 128, 256, 512\}$, simultaneously verifying discrete staggered solvability,
     closed-form constant and spatially varying $\xi^*$ optimality, calibrated parameter scaling,
     dyadic mesh bounds $[2^{-10}, 2^{-6}]$, and finite-sweep AMR termination.

## Main declarations

* `Papers.«arxiv-2506.12360».contBilinearA1_eq_varU`,
  `Papers.«arxiv-2506.12360».contBilinearA2_sub_contLinearL2_eq_varVFieldXi`.
* `Papers.«arxiv-2506.12360».discBilinearA1_eq_contBilinearA1_scalarFEToW1p`,
  `Papers.«arxiv-2506.12360».discBilinearA2_eq_contBilinearA2_scalarFEToW1p`,
  `Papers.«arxiv-2506.12360».discLinearL2_eq_contLinearL2_scalarFEToW1p`,
  `Papers.«arxiv-2506.12360».discAT1Energy_eq_adaptiveEnergyFieldXi_scalarFEToW1p`.
* `Papers.«arxiv-2506.12360».topEdgeCrackSet`,
  `Papers.«arxiv-2506.12360».hausdorffMeasure_topEdgeCrackSet`,
  `Papers.«arxiv-2506.12360».modeIIITopBoundaryDisp`,
  `Papers.«arxiv-2506.12360».modeIIIRampFE`,
  `Papers.«arxiv-2506.12360».modeIIITopDirichletFacets`.
* `Papers.«arxiv-2506.12360».pressureGradNormSq_pos_of_mem_modeIIIDirichlet`,
  `Papers.«arxiv-2506.12360».modeIII_staggered_step_wellPosed`,
  `Papers.«arxiv-2506.12360».section44_45_benchmark_joint_verification`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`):
* Subsections 2.2, 3.1, and 3.2, lines 346–375 and 404–438: variational and Galerkin conformity
  identities linking `varU`, `varVFieldXi`, `contBilinearA1/A2`, and `discBilinearA1/A2`.
* Subsection 4.3, lines 531–577 (`\label{fig:crackdomain}`): unit-square edge-crack geometry and
  opposing Mode-III top-boundary shear loading $u = \mp c\,t$.
* Subsections 4.4–4.5, lines 579–828 (`\label{tab:xi}`, `\label{fig:mesh_u_v_LV_XI}`): uniform and
  $\xi$-adaptive Mode-III simulations across $64$, $128$, $256$, and $512$ cells.

## Formalization notes

Under every nonzero Mode-III shear load ($c \ne 0$, $t \ne 0$), `modeIII_staggered_step_wellPosed`
shows $\int_\Omega \|\nabla u_h^n\|^2 > 0$, discharging the non-zero-strain hypothesis required for
unconstrained solvability of `Eq. (24b)`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Bornology Filter MeasureTheory Metric Set TopologicalSpace WithLp
open FiniteElement FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace MeasureTheory Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

private theorem isBounded_unitSquareOpens_aux :
    IsBounded (unitSquareOpens : Set Euc2) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitSquareOpens_coe_iff] at hx
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  have hx0 := hx.1; have hx1 := hx.2
  simp only [mem_Ioo] at hx0 hx1; nlinarith

local instance instIsFiniteMeasureRestrictUnitSquareOpens :
    IsFiniteMeasure (volume.restrict (unitSquareOpens : Set Euc2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquareOpens_aux.measure_lt_top⟩

/-! ### 1. Variational and Galerkin Conformity Bridges -/

section GalerkinBridges

/-- Exact identity between the continuous weak displacement bilinear form `contBilinearA1` and the
first Gateaux variation `varU`. -/
theorem contBilinearA1_eq_varU (Ω : Opens Euc2) (μ η : ℝ)
    (v u φ : TauCeti.W1p volume Ω 2) :
    contBilinearA1 Ω μ η v u φ = varU Ω μ η u v φ := by
  rw [contBilinearA1_def, varU_def, ← integral_const_mul]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  ring

/-- Exact identity between the continuous weak phase-field residual
`contBilinearA2 - contLinearL2` and the first Gateaux variation `varVFieldXi`. -/
theorem contBilinearA2_sub_contLinearL2_eq_varVFieldXi
    {Ω : Opens Euc2}
    (μ Gc cv η : ℝ) {ξ : Euc2 → ℝ} {ξMin ξMax M : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict (Ω : Set Euc2)))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set Euc2), ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    {u : TauCeti.W1p volume Ω 2}
    (hu_grad : ∀ᵐ x ∂volume.restrict (Ω : Set Euc2), ‖TauCeti.W1p.gradient u x‖ ≤ M)
    (v φ : TauCeti.W1p volume Ω 2) :
    contBilinearA2 Ω μ Gc cv η ξ u v φ - contLinearL2 Ω Gc cv ξ φ =
      varVFieldXi Ω μ Gc cv η ξ u v φ := by
  let μΩ := volume.restrict (Ω : Set Euc2)
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hvφ : Integrable (fun x ↦ TauCeti.W1p.value v x * TauCeti.W1p.value φ x) μΩ :=
    MemLp.integrable_mul (Lp.memLp (TauCeti.W1p.value v)) (Lp.memLp (TauCeti.W1p.value φ))
  have hi1 : Integrable (fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
      TauCeti.W1p.value v x * TauCeti.W1p.value φ x) μΩ := by
    have hm : AEStronglyMeasurable (fun x ↦ μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
        TauCeti.W1p.value v x * TauCeti.W1p.value φ x) μΩ :=
      (((aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).norm.pow 2)).mul
        aestronglyMeasurable_const).mul (Lp.aestronglyMeasurable (TauCeti.W1p.value v))).mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value φ))
    refine (hvφ.norm.const_mul (|μ| * (max M 0) ^ 2 * |1 - η|)).mono' hm ?_
    filter_upwards [hu_grad] with x hux
    have hsq : ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤ (max M 0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hux.trans (le_max_left M 0)) 2
    calc ‖μ * ‖TauCeti.W1p.gradient u x‖ ^ 2 * (1 - η) *
            TauCeti.W1p.value v x * TauCeti.W1p.value φ x‖
        = |μ| * ‖TauCeti.W1p.gradient u x‖ ^ 2 * |1 - η| *
            ‖TauCeti.W1p.value v x * TauCeti.W1p.value φ x‖ := by
          simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_norm]; ring
      _ ≤ |μ| * (max M 0) ^ 2 * |1 - η| *
            ‖TauCeti.W1p.value v x * TauCeti.W1p.value φ x‖ := by
          gcongr
  have hgvφ : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) μΩ := by
    have hprod : Integrable
        (fun x ↦ ‖TauCeti.W1p.gradient v x‖ * ‖TauCeti.W1p.gradient φ x‖) μΩ :=
      MemLp.integrable_mul (Lp.memLp (TauCeti.W1p.gradient v)).norm
        (Lp.memLp (TauCeti.W1p.gradient φ)).norm
    have hm : AEStronglyMeasurable
        (fun x ↦ ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) μΩ :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient φ))
    exact hprod.mono' hm (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _)
  have hi2_base : Integrable
      (fun x ↦ ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) μΩ := by
    refine (hgvφ.norm.const_mul (max |ξMin| |ξMax|)).mono' (hξ_meas.mul hgvφ.1) ?_
    filter_upwards [hξ_bounds] with x hx
    have hξabs : ‖ξ x‖ ≤ max |ξMin| |ξMax| := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left |ξMin| |ξMax|)).trans
          ((neg_abs_le ξMin).trans hx.1),
        hx.2.trans ((le_abs_self ξMax).trans (le_max_right _ _))⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hξabs (norm_nonneg _)
  have hi2 : Integrable (fun x ↦ (2 * Gc / cv) * ξ x *
      ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ) μΩ := by
    simpa only [mul_assoc] using hi2_base.const_mul (2 * Gc / cv)
  rw [contBilinearA2_def, contLinearL2_def, varVFieldXi_def, integral_add hi1 hi2,
    show ∫ x in (Ω : Set Euc2), (2 * Gc / cv) * ξ x *
        ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume =
      (2 * Gc / cv) * ∫ x in (Ω : Set Euc2),
        ξ x * ⟪TauCeti.W1p.gradient v x, TauCeti.W1p.gradient φ x⟫_ℝ ∂volume by
      rw [← integral_const_mul]; congr 1 with x; ring]
  ring

/-- **Galerkin conformity of $a_1$**: the element-summed $\mathbb{P}_1$ bilinear form
`discBilinearA1` coincides identically with `contBilinearA1` restricted along
`FiniteElement.scalarFEToW1p`. -/
theorem discBilinearA1_eq_contBilinearA1_scalarFEToW1p
    {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (μ η : ℝ) (vh uh φh : feSpace hmesh) :
    discBilinearA1 hmesh μ η vh uh φh =
      contBilinearA1 ⟨Ω, hmesh.isOpen⟩ μ η
        (scalarFEToW1p hmesh vh) (scalarFEToW1p hmesh uh) (scalarFEToW1p hmesh φh) := by
  rw [discBilinearA1_eq_setIntegral, contBilinearA1_def]
  refine integral_congr_ae ?_
  filter_upwards [value_scalarFEToW1p_ae hmesh vh, gradient_scalarFEToW1p_ae hmesh uh,
    gradient_scalarFEToW1p_ae hmesh φh] with x hv hu hφ
  rw [hv, hu, hφ]

/-- **Galerkin conformity of $a_2$**: the element-summed $\mathbb{P}_1$ bilinear form
`discBilinearA2` coincides identically with `contBilinearA2` restricted along
`FiniteElement.scalarFEToW1p`. -/
theorem discBilinearA2_eq_contBilinearA2_scalarFEToW1p
    {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (uh vh φh : feSpace hmesh) :
    discBilinearA2 hmesh μ Gc cv η ξ uh vh φh =
      contBilinearA2 ⟨Ω, hmesh.isOpen⟩ μ Gc cv η ξ
        (scalarFEToW1p hmesh uh) (scalarFEToW1p hmesh vh) (scalarFEToW1p hmesh φh) := by
  rw [discBilinearA2_eq_setIntegral hmesh μ Gc cv η hξ_meas hξ_bounds, contBilinearA2_def]
  refine integral_congr_ae ?_
  filter_upwards [gradient_scalarFEToW1p_ae hmesh uh, value_scalarFEToW1p_ae hmesh vh,
    value_scalarFEToW1p_ae hmesh φh, gradient_scalarFEToW1p_ae hmesh vh,
    gradient_scalarFEToW1p_ae hmesh φh] with x hgu hv hφ hgv hgφ
  rw [hgu, hv, hφ, hgv, hgφ]
  ring

/-- **Galerkin conformity of $l_2$**: the element-summed $\mathbb{P}_1$ linear form `discLinearL2`
coincides identically with `contLinearL2` restricted along `FiniteElement.scalarFEToW1p`. -/
theorem discLinearL2_eq_contLinearL2_scalarFEToW1p
    {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (Gc cv : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (φh : feSpace hmesh) :
    discLinearL2 hmesh Gc cv ξ φh =
      contLinearL2 ⟨Ω, hmesh.isOpen⟩ Gc cv ξ (scalarFEToW1p hmesh φh) := by
  rw [discLinearL2_eq_setIntegral hmesh Gc cv hξ_meas hξMin hξ_bounds, contLinearL2_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [value_scalarFEToW1p_ae hmesh φh] with x hφ
  rw [hφ]

/-- **Galerkin conformity of the three-field energy**: the discrete element-summed energy
`discAT1Energy` coincides identically with `adaptiveEnergyFieldXi` evaluated on
`FiniteElement.scalarFEToW1p`. -/
theorem discAT1Energy_eq_adaptiveEnergyFieldXi_scalarFEToW1p
    {Ω : Set Euc2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (μ Gc cv η ζ α : ℝ)
    {ξ : Euc2 → ℝ} {ξMin ξMax : ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict Ω, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (uh vh : feSpace hmesh) :
    discAT1Energy hmesh μ Gc cv η ζ α ξ uh vh =
      adaptiveEnergyFieldXi ⟨Ω, hmesh.isOpen⟩ μ Gc cv η ζ (fun _ ↦ α)
        (scalarFEToW1p hmesh uh) (scalarFEToW1p hmesh vh) ξ := by
  rw [discAT1Energy_eq_setIntegral hmesh μ Gc cv η ζ α hξ_meas hξMin hξ_bounds,
    adaptiveEnergyFieldXi_def, ← integral_const_mul (μ / 2)]
  congr 2
  · refine integral_congr_ae ?_
    filter_upwards [value_scalarFEToW1p_ae hmesh vh, gradient_scalarFEToW1p_ae hmesh uh]
      with x hv hgu
    rw [hv, hgu]; ring
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [value_scalarFEToW1p_ae hmesh vh, gradient_scalarFEToW1p_ae hmesh vh]
      with x hv hgv
    rw [hv, hgv]

end GalerkinBridges

/-! ### 2. Subsection 4.3 Mode-III Edge-Crack Geometry and Opposing Top-Boundary Loading -/

section ModeIIIGeometryAndRamp

/-- Pre-existing vertical top-edge crack $\Gamma_c = \{1/2\} \times [y_{\mathrm{tip}}, 1]$ centered
on the top boundary of the unit square. -/
def topEdgeCrackSet (yTip : ℝ) : Set Euc2 :=
  {x | x 0 = 1 / 2 ∧ x 1 ∈ Set.Icc yTip 1}

theorem topEdgeCrackSet_def (yTip : ℝ) :
    topEdgeCrackSet yTip = {x | x 0 = 1 / 2 ∧ x 1 ∈ Set.Icc yTip 1} := by rfl

@[simp, grind =]
theorem mem_topEdgeCrackSet_iff {yTip : ℝ} {x : Euc2} :
    x ∈ topEdgeCrackSet yTip ↔ x 0 = 1 / 2 ∧ x 1 ∈ Set.Icc yTip 1 := by rfl

private def verticalMidlineEmbed (s : ℝ) : Euc2 := toLp 2 ![1 / 2, s]

private lemma isometry_verticalMidlineEmbed : Isometry verticalMidlineEmbed := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist (verticalMidlineEmbed s 0) (verticalMidlineEmbed t 0) = 0 :=
    dist_self (1 / 2 : ℝ)
  have h1 : dist (verticalMidlineEmbed s 1) (verticalMidlineEmbed t 1) = dist s t := rfl
  rw [h0, h1, sq, zero_mul, zero_add, Real.sqrt_sq dist_nonneg]

private lemma image_verticalMidlineEmbed_Icc (yTip : ℝ) :
    verticalMidlineEmbed '' Set.Icc yTip 1 = topEdgeCrackSet yTip := by
  ext x
  simp only [mem_image, mem_Icc, mem_topEdgeCrackSet_iff]
  refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨x 1, hx1, ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨rfl, hs⟩
  · ext i; fin_cases i
    · exact hx0.symm
    · simp [verticalMidlineEmbed]

/-- Exact $1$-dimensional Hausdorff measure of the vertical top-edge crack $\Gamma_c$:
$\mathcal{H}^1(\Gamma_c) = \mathrm{ofReal}(1 - y_{\mathrm{tip}})$. -/
@[simp]
theorem hausdorffMeasure_topEdgeCrackSet (yTip : ℝ) :
    μH[1] (topEdgeCrackSet yTip) = ENNReal.ofReal (1 - yTip) := by
  rw [← image_verticalMidlineEmbed_Icc,
    isometry_verticalMidlineEmbed.hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]

/-- When the crack traverses the full height $y_{\mathrm{tip}} = 0$, its interior intersection with
`unitSquareOpens` equals `midlineCrackSet`. -/
theorem topEdgeCrackSet_zero_inter_unitSquareOpens :
    topEdgeCrackSet 0 ∩ (unitSquareOpens : Set Euc2) = midlineCrackSet := by
  ext x
  rw [Set.mem_inter_iff, mem_topEdgeCrackSet_iff, mem_unitSquareOpens_coe_iff, midlineCrackSet_def]
  simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hx0, _⟩, _, hy⟩ ↦ ⟨hx0, hy⟩, fun ⟨hx0, hy0, hy1⟩ ↦
    ⟨⟨hx0, hy0.le, hy1.le⟩, ⟨by norm_num [hx0], by norm_num [hx0]⟩, hy0, hy1⟩⟩

/-- Opposing Mode-III anti-plane top-boundary displacement profile:
$-c\,t$ for $x_1 < 1/2$, $+c\,t$ for $x_1 > 1/2$, and $0$ on the crack plane $x_1 = 1/2$. -/
def modeIIITopBoundaryDisp (c t : ℝ) (x : Euc2) : ℝ :=
  if x 0 < 1 / 2 then -c * t else if 1 / 2 < x 0 then c * t else 0

theorem modeIIITopBoundaryDisp_def (c t : ℝ) (x : Euc2) :
    modeIIITopBoundaryDisp c t x =
      if x 0 < 1 / 2 then -c * t else if 1 / 2 < x 0 then c * t else 0 := by rfl

theorem modeIIITopBoundaryDisp_of_lt {c t : ℝ} {x : Euc2} (h : x 0 < 1 / 2) :
    modeIIITopBoundaryDisp c t x = -c * t := by
  rw [modeIIITopBoundaryDisp_def, ite_eq_left h]

theorem modeIIITopBoundaryDisp_of_gt {c t : ℝ} {x : Euc2} (h : 1 / 2 < x 0) :
    modeIIITopBoundaryDisp c t x = c * t := by
  rw [modeIIITopBoundaryDisp_def, ite_eq_right (not_lt_of_gt h), ite_eq_left h]

/-- Odd reflection antisymmetry of `modeIIITopBoundaryDisp` across the crack plane $x_1 = 1/2$. -/
theorem modeIIITopBoundaryDisp_reflect (c t s : ℝ) :
    modeIIITopBoundaryDisp c t (toLp 2 ![1 - s, 1]) =
      -modeIIITopBoundaryDisp c t (toLp 2 ![s, 1]) := by
  have hL : (toLp 2 ![1 - s, 1] : Euc2) 0 = 1 - s := rfl
  have hR : (toLp 2 ![s, 1] : Euc2) 0 = s := rfl
  rw [modeIIITopBoundaryDisp_def, modeIIITopBoundaryDisp_def, hL, hR]
  split_ifs <;> linarith

/-- Continuous piecewise-affine Mode-III ramp function aligned with `uniformTriMesh (2 * m)`:
constant $-c\,t$ for $x_1 \le \frac{m - 1}{2 m}$, affine across the two central cell columns
$[\frac{m - 1}{2 m}, \frac{m + 1}{2 m}]$, and constant $+c\,t$ for $x_1 \ge \frac{m + 1}{2 m}$. -/
def modeIIIRampFun (m : ℕ) (c t : ℝ) (x : Euc2) : ℝ :=
  c * t * max (-1) (min 1 ((m : ℝ) * (2 * x 0 - 1)))

theorem modeIIIRampFun_def (m : ℕ) (c t : ℝ) (x : Euc2) :
    modeIIIRampFun m c t x = c * t * max (-1) (min 1 ((m : ℝ) * (2 * x 0 - 1))) := by rfl

theorem continuous_modeIIIRampFun (m : ℕ) (c t : ℝ) : Continuous (modeIIIRampFun m c t) := by
  have c0 : Continuous (fun x : Euc2 ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  exact continuous_const.mul (continuous_const.max
    (continuous_const.min (continuous_const.mul ((continuous_const.mul c0).sub continuous_const))))

private lemma affineX0_mem_polyFunSubmodule (a b : ℝ) :
    (fun x : Euc2 ↦ a + b * x 0) ∈ Module.polyFunSubmodule Euc2 1 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, ?_, fun x ↦ by simp [P]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le

private lemma modeIIIRampFun_cell_cases {m : ℕ} (hm : 1 ≤ m) (c t : ℝ) (i : Fin (2 * m))
    {x : Euc2} (hx0l : (i : ℝ) / (2 * m : ℕ) ≤ x 0)
    (hx0u : x 0 ≤ ((i : ℝ) + 1) / (2 * m : ℕ)) :
    (i.val + 1 ≤ m - 1 → modeIIIRampFun m c t x = -c * t) ∧
    (i.val = m - 1 ∨ i.val = m → modeIIIRampFun m c t x =
      (-c * t * (m : ℝ)) + (2 * c * t * (m : ℝ)) * x 0) ∧
    (m + 1 ≤ i.val → modeIIIRampFun m c t x = c * t) := by
  have hm_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h1 : (i : ℝ) ≤ 2 * (m : ℝ) * x 0 := by
    have h := (div_le_iff₀ hm_pos).mp hx0l
    rw [hcast] at h; linarith
  have h2 : 2 * (m : ℝ) * x 0 ≤ (i : ℝ) + 1 := by
    have h := (le_div_iff₀ hm_pos).mp hx0u
    rw [hcast] at h; linarith
  refine ⟨fun hL ↦ ?_, fun hM ↦ ?_, fun hR ↦ ?_⟩
  · have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) - 1 := by
      have : ((i.val + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hL
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm, Nat.cast_one] at this
      exact this
    have hval : (m : ℝ) * (2 * x 0 - 1) ≤ -1 := by linarith
    have hle1 : (m : ℝ) * (2 * x 0 - 1) ≤ 1 := hval.trans (by norm_num)
    rw [modeIIIRampFun_def, min_eq_right hle1, max_eq_left hval]; ring
  · have hlo : -1 ≤ (m : ℝ) * (2 * x 0 - 1) := by
      rcases hM with hM1 | hM2
      · have hi_eq : (i : ℝ) = (m : ℝ) - 1 := by
          rw [hM1, Nat.cast_sub hm, Nat.cast_one]
        linarith
      · have hi_eq : (i : ℝ) = (m : ℝ) := by exact_mod_cast hM2
        linarith
    have hhi : (m : ℝ) * (2 * x 0 - 1) ≤ 1 := by
      rcases hM with hM1 | hM2
      · have hi_eq : (i : ℝ) = (m : ℝ) - 1 := by
          rw [hM1, Nat.cast_sub hm, Nat.cast_one]
        linarith
      · have hi_eq : (i : ℝ) = (m : ℝ) := by exact_mod_cast hM2
        linarith
    rw [modeIIIRampFun_def, min_eq_right hhi, max_eq_right hlo]; ring
  · have hi_ge : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hR
    have hval : 1 ≤ (m : ℝ) * (2 * x 0 - 1) := by linarith
    rw [modeIIIRampFun_def, min_eq_left hval, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring

/-- `modeIIIRampFun m c t` belongs to the conforming $\mathbb{P}_1$ Lagrange submodule on
`uniformTriMesh (2 * m)` for every $m \ge 1$. -/
theorem modeIIIRampFun_mem_lagrange (m : ℕ) (hm : 1 ≤ m) (c t : ℝ) :
    modeIIIRampFun m c t ∈
      lagrangeSimplexSubmodule unitSquareOpen (uniformTriMesh (2 * m) (by omega)) 1 := by
  have h2m : 0 < 2 * m := by omega
  refine ⟨(continuous_modeIIIRampFun m c t).continuousOn, fun T hT ↦ ?_⟩
  have hcell : ∃ i : Fin (2 * m), ∀ x ∈ T.closedInterior,
      (i : ℝ) / (2 * m : ℕ) ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / (2 * m : ℕ) := by
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff h2m).mp hT
    · exact ⟨i, fun x hx ↦ let ⟨a, b, _, _, _⟩ :=
        (mem_lowerTri_closedInterior_iff h2m i j x).mp hx; ⟨a, b⟩⟩
    · exact ⟨i, fun x hx ↦ let ⟨a, b, _, _, _⟩ :=
        (mem_upperTri_closedInterior_iff h2m i j x).mp hx; ⟨a, b⟩⟩
  obtain ⟨i, hi_bounds⟩ := hcell
  by_cases hL : i.val + 1 ≤ m - 1
  · exact ⟨fun x ↦ (-c * t) + 0 * x 0, affineX0_mem_polyFunSubmodule (-c * t) 0, fun x hx ↦
      ((modeIIIRampFun_cell_cases hm c t i (hi_bounds x hx).1 (hi_bounds x hx).2).1 hL).trans
        (by ring)⟩
  · by_cases hR : m + 1 ≤ i.val
    · exact ⟨fun x ↦ (c * t) + 0 * x 0, affineX0_mem_polyFunSubmodule (c * t) 0, fun x hx ↦
        ((modeIIIRampFun_cell_cases hm c t i (hi_bounds x hx).1 (hi_bounds x hx).2).2.2 hR).trans
          (by ring)⟩
    · have hM : i.val = m - 1 ∨ i.val = m := by omega
      exact ⟨fun x ↦ (-c * t * (m : ℝ)) + (2 * c * t * (m : ℝ)) * x 0,
        affineX0_mem_polyFunSubmodule (-c * t * (m : ℝ)) (2 * c * t * (m : ℝ)),
        fun x hx ↦ (modeIIIRampFun_cell_cases hm c t i (hi_bounds x hx).1
          (hi_bounds x hx).2).2.1 hM⟩

/-- Conforming $\mathbb{P}_1$ Mode-III Dirichlet lift `modeIIIRampFE` in
`feSpace (isConformingMesh_uniformTriMesh (2 * m) _)`. -/
def modeIIIRampFE (m : ℕ) (hm : 1 ≤ m) (c t : ℝ) :
    feSpace (isConformingMesh_uniformTriMesh (2 * m) (by omega)) :=
  toConformingScalarFE (isConformingMesh_uniformTriMesh (2 * m) (by omega))
    ⟨modeIIIRampFun m c t, modeIIIRampFun_mem_lagrange m hm c t⟩

theorem modeIIIRampFE_apply_of_mem_closure (m : ℕ) (hm : 1 ≤ m) (c t : ℝ)
    {x : Euc2} (hx : x ∈ closure unitSquareOpen) :
    modeIIIRampFE m hm c t x = modeIIIRampFun m c t x :=
  toConformingScalarFE_apply_of_mem_closure _ _ hx

/-- Exact agreement of `modeIIIRampFE` with $-c\,t$ on the left loading zone
$x_1 \le \frac{m - 1}{2 m}$ and $+c\,t$ on the right loading zone $x_1 \ge \frac{m + 1}{2 m}$. -/
theorem modeIIIRampFE_left_right_values (m : ℕ) (hm : 1 ≤ m) (c t : ℝ)
    {x : Euc2} (hx : x ∈ closure unitSquareOpen) :
    (x 0 ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) → modeIIIRampFE m hm c t x = -c * t) ∧
    (((m : ℝ) + 1) / (2 * (m : ℝ)) ≤ x 0 → modeIIIRampFE m hm c t x = c * t) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [modeIIIRampFE_apply_of_mem_closure m hm c t hx, modeIIIRampFun_def]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have hle : (m : ℝ) * (2 * x 0 - 1) ≤ -1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp hL
      nlinarith
    have hle1 : (m : ℝ) * (2 * x 0 - 1) ≤ 1 := hle.trans (by norm_num)
    rw [min_eq_right hle1, max_eq_left hle]; ring
  · have hge : 1 ≤ (m : ℝ) * (2 * x 0 - 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp hR
      nlinarith
    rw [min_eq_left hge, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; ring

/-- Top-edge Dirichlet facet set on `uniformTriMesh (2 * m)` ($m \ge 2$), consisting of all left
top-edge facets $i + 1 \le m - 1$ and right top-edge facets $i \ge m + 1$ while leaving the crack
mouth $x_1 = 1/2$ traction-free. -/
def modeIIITopDirichletFacets (m : ℕ) (hm : 2 ≤ m) : Finset (Tri2 × Fin 3) :=
  @Finset.image _ _ (@instDecidableEqProd Tri2 (Fin 3) (Classical.decEq _) inferInstance)
    (fun i : Fin (2 * m) ↦ (upperTri (2 * m) (by omega) i ⟨2 * m - 1, by omega⟩, (0 : Fin 3)))
    ((Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ i.val + 1 ≤ m - 1 ∨ m + 1 ≤ i.val))

theorem modeIIITopDirichletFacets_def (m : ℕ) (hm : 2 ≤ m) :
    modeIIITopDirichletFacets m hm =
      @Finset.image _ _ (@instDecidableEqProd Tri2 (Fin 3) (Classical.decEq _) inferInstance)
        (fun i : Fin (2 * m) ↦ (upperTri (2 * m) (by omega) i ⟨2 * m - 1, by omega⟩, (0 : Fin 3)))
        ((Finset.univ : Finset (Fin (2 * m))).filter
          (fun i ↦ i.val + 1 ≤ m - 1 ∨ m + 1 ≤ i.val)) := by rfl

private lemma top_upperTri_simplexFace_subset_frontier {N : ℕ} (hN : 0 < N) (i : Fin N) :
    simplexFace (upperTri N hN i ⟨N - 1, Nat.sub_lt hN one_pos⟩) 0 ⊆ frontier unitSquareOpen := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let jlast : Fin N := ⟨N - 1, Nat.sub_lt hN one_pos⟩
  let T := upperTri N hN i jlast
  have hj1 : (jlast : ℕ) + 1 = N := Nat.sub_add_cancel hN
  intro x hx
  rw [mem_simplexFace_iff] at hx
  have hbary : barycentricCoord T 0 x • T.points 0 + barycentricCoord T 1 x • T.points 1 +
      barycentricCoord T 2 x • T.points 2 = x := by
    have hc := (simplexAffineBasis T).affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis T).sum_coord_apply_eq_one x), Fin.sum_univ_three] at hc
    simpa only [barycentricCoord_def, simplexAffineBasis_apply] using hc
  have hx0_bary : barycentricCoord T 0 x = 0 := hx.2
  have hs := sum_barycentricCoord T x
  rw [Fin.sum_univ_three, hx0_bary, zero_add] at hs
  have hx_eq : x = barycentricCoord T 1 x • T.points 1 + barycentricCoord T 2 x • T.points 2 := by
    calc x = barycentricCoord T 0 x • T.points 0 + barycentricCoord T 1 x • T.points 1 +
            barycentricCoord T 2 x • T.points 2 := hbary.symm
      _ = barycentricCoord T 1 x • T.points 1 + barycentricCoord T 2 x • T.points 2 := by
          rw [hx0_bary, zero_smul, zero_add]
  obtain ⟨hx0l, hx0u, _, _, _⟩ := (mem_upperTri_closedInterior_iff hN i jlast x).mp hx.1
  have hpt1 : (T.points 1) 1 = 1 := by
    simp only [T, upperTri_points_one, gridPoint_one, hj1, div_self hNpos.ne']
  have hpt2 : (T.points 2) 1 = 1 := by
    simp only [T, upperTri_points_two, gridPoint_one, hj1, div_self hNpos.ne']
  have hx1 : x 1 = 1 := by
    calc x 1 = (barycentricCoord T 1 x • T.points 1 + barycentricCoord T 2 x • T.points 2) 1 :=
          congrArg (fun z : Euc2 ↦ z 1) hx_eq
      _ = barycentricCoord T 1 x * 1 + barycentricCoord T 2 x * 1 := by
          simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpt1, hpt2]
      _ = 1 := by linarith
  have hx0_mem : x 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans hx0l,
      hx0u.trans ((div_le_one hNpos).mpr (by exact_mod_cast i.isLt))⟩
  rw [← unitSquareBoundary_def, unitSquareBoundary_eq_union]
  exact Or.inl (Or.inl (Or.inr ⟨hx0_mem, hx1⟩))

/-- Every facet in `modeIIITopDirichletFacets m hm` is a genuine boundary facet of
`uniformTriMesh (2 * m)`. -/
theorem modeIIITopDirichletFacets_subset_boundaryMeshFacets (m : ℕ) (hm : 2 ≤ m) :
    modeIIITopDirichletFacets m hm ⊆
      boundaryMeshFacets unitSquareOpen (uniformTriMesh (2 * m) (by omega)) := by
  classical
  intro p hp
  rw [modeIIITopDirichletFacets_def, Finset.mem_image] at hp
  obtain ⟨i, _, rfl⟩ := hp
  rw [mem_boundaryMeshFacets_iff]
  exact ⟨upperTri_mem_uniformTriMesh (by omega) i _,
    top_upperTri_simplexFace_subset_frontier (by omega) i⟩

/-- `modeIIITopDirichletFacets m hm` is nonempty for every $m \ge 2$. -/
theorem modeIIITopDirichletFacets_nonempty (m : ℕ) (hm : 2 ≤ m) :
    (modeIIITopDirichletFacets m hm).Nonempty := by
  classical
  refine ⟨(upperTri (2 * m) (by omega) ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩, 0), ?_⟩
  rw [modeIIITopDirichletFacets_def, Finset.mem_image]
  exact ⟨⟨0, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by change 0 + 1 ≤ m - 1; omega)⟩, rfl⟩

/-- On every facet in `modeIIITopDirichletFacets m hm`, `modeIIIRampFE` equals the exact step
profile `modeIIITopBoundaryDisp c t` ($\mp c\,t$). -/
theorem modeIIIRampFE_eq_modeIIITopBoundaryDisp_on_facets (m : ℕ) (hm : 2 ≤ m) (c t : ℝ)
    {p : Tri2 × Fin 3} (hp : p ∈ modeIIITopDirichletFacets m hm)
    {x : Euc2} (hx : x ∈ simplexFace p.1 p.2) :
    modeIIIRampFE m (by omega) c t x = modeIIITopBoundaryDisp c t x := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [modeIIITopDirichletFacets_def, Finset.mem_image] at hp
  obtain ⟨i, hi_filt, rfl⟩ := hp
  have hi_cond := (Finset.mem_filter.mp hi_filt).2
  have hcl : x ∈ closure unitSquareOpen :=
    frontier_subset_closure (top_upperTri_simplexFace_subset_frontier (by omega) i hx)
  obtain ⟨hx0l, hx0u, _, _, _⟩ :=
    (mem_upperTri_closedInterior_iff (by omega) i ⟨2 * m - 1, by omega⟩ x).mp
      (mem_simplexFace_iff.mp hx).1
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rcases hi_cond with hL | hR
  · have hx0_le : x 0 ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
      refine hx0u.trans ?_
      rw [hcast]
      refine div_le_div_of_nonneg_right ?_ h2m_pos.le
      have : ((i.val + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hL
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
    have hx0_lt : x 0 < 1 / 2 := hx0_le.trans_lt (by
      rw [div_lt_div_iff₀ h2m_pos two_pos]; linarith)
    rw [(modeIIIRampFE_left_right_values m (by omega) c t hcl).1 hx0_le,
      modeIIITopBoundaryDisp_of_lt hx0_lt]
  · have hx0_ge : ((m : ℝ) + 1) / (2 * (m : ℝ)) ≤ x 0 := by
      refine le_trans ?_ hx0l
      rw [hcast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hR) h2m_pos.le
    have hx0_gt : 1 / 2 < x 0 := (by
      rw [div_lt_div_iff₀ two_pos h2m_pos]; linarith : (1 : ℝ) / 2 < _).trans_le hx0_ge
    rw [(modeIIIRampFE_left_right_values m (by omega) c t hcl).2 hx0_ge,
      modeIIITopBoundaryDisp_of_gt hx0_gt]

end ModeIIIGeometryAndRamp

/-! ### 3. Subsections 4.4–4.5 Non-Degenerate Mode-III Solvability & Joint Benchmark Verification -/

section ModeIIISolvabilityAndBenchmark

/-- Top-left corner $(0, 1)$ and top-right corner $(1, 1)$ values of any conforming finite element
field $u_h \in \mathcal{S}^n_{g,h}$ satisfying the Mode-III Dirichlet condition. -/
theorem modeIIIDirichlet_corner_values {m : ℕ} (hm : 2 ≤ m) {c t : ℝ}
    {uh : feSpace (isConformingMesh_uniformTriMesh (2 * m) (by omega))}
    (huh : uh ∈ feSpaceInhomDirichlet (isConformingMesh_uniformTriMesh (2 * m) (by omega))
      (modeIIITopDirichletFacets m hm) (modeIIIRampFE m (by omega) c t)) :
    uh (gridPoint (2 * m) 0 (2 * m)) = -c * t ∧
      uh (gridPoint (2 * m) (2 * m) (2 * m)) = c * t := by
  classical
  let gh := modeIIIRampFE m (by omega) c t
  have hw := mem_feSpaceHomDirichlet_iff.mp (mem_feSpaceInhomDirichlet_iff.mp huh)
  let jlast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hj1 : (jlast : ℕ) + 1 = 2 * m := by change 2 * m - 1 + 1 = 2 * m; omega
  let iR : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hiR : (iR : ℕ) + 1 = 2 * m := by change 2 * m - 1 + 1 = 2 * m; omega
  let TL := upperTri (2 * m) (by omega) ⟨0, by omega⟩ jlast
  let TR := upperTri (2 * m) (by omega) iR jlast
  have hpL : (TL, (0 : Fin 3)) ∈ modeIIITopDirichletFacets m hm := by
    rw [modeIIITopDirichletFacets_def, Finset.mem_image]
    exact ⟨⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by change 0 + 1 ≤ m - 1; omega)⟩, rfl⟩
  have hpR : (TR, (0 : Fin 3)) ∈ modeIIITopDirichletFacets m hm := by
    rw [modeIIITopDirichletFacets_def, Finset.mem_image]
    exact ⟨iR,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by change m + 1 ≤ 2 * m - 1; omega)⟩, rfl⟩
  have hvL_mem : TL.points 2 ∈ simplexFace TL 0 :=
    mem_simplexFace_iff.mpr ⟨TL.point_mem_closedInterior 2, by simp⟩
  have hvR_mem : TR.points 1 ∈ simplexFace TR 0 :=
    mem_simplexFace_iff.mpr ⟨TR.point_mem_closedInterior 1, by simp⟩
  have hvL_eq : TL.points 2 = gridPoint (2 * m) 0 (2 * m) := by
    simp only [TL, upperTri_points_two, hj1]
  have hvR_eq : TR.points 1 = gridPoint (2 * m) (2 * m) (2 * m) := by
    simp only [TR, upperTri_points_one, hiR, hj1]
  have hdiffL : (uh - gh) (gridPoint (2 * m) 0 (2 * m)) = 0 :=
    hvL_eq ▸ hw _ hpL _ hvL_mem
  have hdiffR : (uh - gh) (gridPoint (2 * m) (2 * m) (2 * m)) = 0 :=
    hvR_eq ▸ hw _ hpR _ hvR_mem
  have hghL : gh (gridPoint (2 * m) 0 (2 * m)) = -c * t := by
    rw [← hvL_eq, modeIIIRampFE_eq_modeIIITopBoundaryDisp_on_facets m hm c t hpL hvL_mem, hvL_eq]
    refine modeIIITopBoundaryDisp_of_lt ?_
    simp only [gridPoint_zero, Nat.cast_zero, zero_div]
    norm_num
  have hghR : gh (gridPoint (2 * m) (2 * m) (2 * m)) = c * t := by
    have h2m_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
    rw [← hvR_eq, modeIIIRampFE_eq_modeIIITopBoundaryDisp_on_facets m hm c t hpR hvR_mem, hvR_eq]
    refine modeIIITopBoundaryDisp_of_gt ?_
    simp only [gridPoint_zero, Nat.cast_mul, Nat.cast_ofNat, div_self h2m_ne]
    norm_num
  change uh _ - gh _ = 0 at hdiffL hdiffR
  exact ⟨by linarith, by linarith⟩

/-- **Strict positivity of the displacement gradient energy under any nonzero Mode-III load**: for
$m \ge 2$, $c \ne 0$, and $t \ne 0$, every admissible $u_h \in \mathcal{S}^n_{g,h}$ satisfies
$\int_\Omega \|\nabla u_h\|^2 > 0$ (`pressureGradNormSq > 0`) and
$\|\nabla(\mathrm{scalarFEToW1p}\ u_h)\|_{L^2(\Omega)} > 0$. -/
theorem pressureGradNormSq_pos_of_mem_modeIIIDirichlet {m : ℕ} (hm : 2 ≤ m)
    {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0)
    {uh : feSpace (isConformingMesh_uniformTriMesh (2 * m) (by omega))}
    (huh : uh ∈ feSpaceInhomDirichlet (isConformingMesh_uniformTriMesh (2 * m) (by omega))
      (modeIIITopDirichletFacets m hm) (modeIIIRampFE m (by omega) c t)) :
    let hmesh := isConformingMesh_uniformTriMesh (2 * m) (by omega)
    0 < pressureGradNormSq hmesh 1 uh ∧
      0 < ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh uh)‖ := by
  intro hmesh
  obtain ⟨huL, huR⟩ := modeIIIDirichlet_corner_values hm huh
  have h2m_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
  have hpL_cl : gridPoint (2 * m) 0 (2 * m) ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_zero, zero_div, Nat.cast_mul,
      Nat.cast_ofNat, div_self h2m_ne, mem_Icc]
    norm_num
  have hpR_cl : gridPoint (2 * m) (2 * m) (2 * m) ∈ closure unitSquareOpen := by
    rw [closure_unitSquareOpen, mem_unitSquareClosed_iff]
    simp only [gridPoint_zero, gridPoint_one, Nat.cast_mul, Nat.cast_ofNat, div_self h2m_ne,
      mem_Icc]
    norm_num
  have hne_zero : pressureGradNormSq hmesh 1 uh ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := (pressureGradNormSq_eq_zero_iff_const hmesh isPreconnected_unitSquareOpen uh
      ).mp h0
    have hL := hk _ hpL_cl
    have hR := hk _ hpR_cl
    have hct_ne : c * t ≠ 0 := mul_ne_zero hc ht
    apply hct_ne
    linarith [huL, huR, hL, hR]
  have hpos : 0 < pressureGradNormSq hmesh 1 uh :=
    lt_of_le_of_ne (pressureGradNormSq_nonneg hmesh uh) hne_zero.symm
  refine ⟨hpos, ?_⟩
  have hsq : ‖TauCeti.W1p.gradient (scalarFEToW1p hmesh uh)‖ ^ 2 =
      pressureGradNormSq hmesh 1 uh := by
    rw [pressureGradNormSq_eq_w1p]
  nlinarith [norm_nonneg (TauCeti.W1p.gradient (scalarFEToW1p hmesh uh))]

/-- **End-to-end well-posedness of the discrete staggered Mode-III fracture step under any nonzero
tearing load**: for any uniform grid $2 m \times 2 m$ ($m \ge 2$), $\mu > 0$, $G_c > 0$,
$c_v > 0$, $0 < \eta < 1$, $c \ne 0$, $t \ne 0$, prior phase field $v_h^{n-1}$, and measurable
positive bounded length scale $\xi_{\min} \le \xi(x) \le \xi_{\max}$, the discrete displacement
sub-problem admits a unique solution $u_h^n$ with $\int_\Omega \|\nabla u_h^n\|^2 > 0$, and for
that $u_h^n$ the unconstrained homogeneous-Neumann phase-field sub-problem admits a unique solution
$v_h^n \in \mathcal{S}_h$. -/
theorem modeIII_staggered_step_wellPosed {m : ℕ} (hm : 2 ≤ m)
    {μ Gc cv η ξMin ξMax c t : ℝ}
    (hμ : 0 < μ) (hGc : 0 < Gc) (hcv : 0 < cv) (hη0 : 0 < η) (hη1 : η < 1)
    (hc : c ≠ 0) (ht : t ≠ 0)
    {ξ : Euc2 → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict unitSquareOpen)) (hξMin : 0 < ξMin)
    (hξ_bounds : ∀ᵐ x ∂volume.restrict unitSquareOpen, ξMin ≤ ξ x ∧ ξ x ≤ ξMax)
    (vhPrev : feSpace (isConformingMesh_uniformTriMesh (2 * m) (by omega))) :
    let hmesh := isConformingMesh_uniformTriMesh (2 * m) (by omega)
    let ΓD := modeIIITopDirichletFacets m hm
    let gh := modeIIIRampFE m (by omega) c t
    ∃! uh : feSpace hmesh,
      (uh ∈ feSpaceInhomDirichlet hmesh ΓD gh ∧
        ∀ φh ∈ feSpaceHomDirichlet hmesh ΓD, discBilinearA1 hmesh μ η vhPrev uh φh = 0) ∧
      0 < pressureGradNormSq hmesh 1 uh ∧
      ∃! vh : feSpace hmesh, ∀ φh : feSpace hmesh,
        discBilinearA2 hmesh μ Gc cv η ξ uh vh φh = discLinearL2 hmesh Gc cv ξ φh := by
  intro hmesh ΓD gh
  obtain ⟨uh, ⟨huh_dir, huh_var⟩, huh_uniq⟩ :=
    existsUnique_discWeakDisplacement hmesh isPreconnected_unitSquareOpen
      (modeIIITopDirichletFacets_subset_boundaryMeshFacets m hm)
      (modeIIITopDirichletFacets_nonempty m hm) hμ hη0 hη1.le vhPrev gh
  have hgrad := (pressureGradNormSq_pos_of_mem_modeIIIDirichlet hm hc ht huh_dir).1
  have hvh := existsUnique_discWeakPhase_of_grad_pos hmesh isPreconnected_unitSquareOpen
    hμ hGc hcv hη1 hξ_meas hξMin hξ_bounds hgrad
  refine ⟨uh, ⟨⟨huh_dir, huh_var⟩, hgrad, hvh⟩, fun uh' huh' ↦ huh_uniq uh' huh'.1⟩

/-- **Joint verification across the Mode-III benchmark parameters and uniform grids**
($\mu = 80.8$, $G_c = 2.7$, $c_v = 8/3$, $\eta = 10^{-10}$, $\zeta = 31640.6$, $\alpha = 3.125$,
and all four uniform resolutions $N \in \{64, 128, 256, 512\}$, i.e. $m \in \{32, 64, 128, 256\}$).
Simultaneously verifies:
1. Unique Mode-III discrete displacement and homogeneous-Neumann phase-field solvability on every
   benchmark grid $N \in \{64, 128, 256, 512\}$ for any tearing rate $c > 0$ and load time $t > 0$,
2. Strict positive global optimality of constant $\xi^*$ and spatially varying $\xi^*(x)$ with
   energy advantage over constant $\xi^*$ on `unitSquareOpens`,
3. Mesh-size invariance $\zeta_{\mathrm{calib}} = 25/8 = 3.125$ and $4\times$ dyadic scaling of
   $\alpha_{\mathrm{calib}}$,
4. Exact dyadic AMR cell bounds $2^{-10} \le h \le 2^{-6}$ and unconditional finite-sweep AMR
   termination on `uniformTriMesh 64`. -/
theorem section44_45_benchmark_joint_verification {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (xiRefine : ℝ)
    (xiSeq : ℕ → Tri2 → ℝ) :
    let μ : ℝ := 80.8
    let Gc : ℝ := 2.7
    let cv : ℝ := 8 / 3
    let η : ℝ := (10 : ℝ)⁻¹ ^ 10
    let ζ : ℝ := 31640.6
    let α : ℝ := 3.125
    -- (1) Unique discrete staggered Mode-III solvability across N = 64, 128, 256, 512:
    (∀ m ∈ ({32, 64, 128, 256} : Finset ℕ), ∃ hm : 2 ≤ m,
      let hmesh := isConformingMesh_uniformTriMesh (2 * m) (by omega)
      ∃! uh : feSpace hmesh,
        (uh ∈ feSpaceInhomDirichlet hmesh (modeIIITopDirichletFacets m hm)
            (modeIIIRampFE m (by omega) c t) ∧
          ∀ φh ∈ feSpaceHomDirichlet hmesh (modeIIITopDirichletFacets m hm),
            discBilinearA1 hmesh μ η (constFE hmesh 1) uh φh = 0) ∧
        0 < pressureGradNormSq hmesh 1 uh ∧
        ∃! vh : feSpace hmesh, ∀ φh : feSpace hmesh,
          discBilinearA2 hmesh μ Gc cv η (fun _ ↦ 0.03464) uh vh φh =
            discLinearL2 hmesh Gc cv (fun _ ↦ 0.03464) φh) ∧
    -- (2) Spatially varying optimal ξ*(x) achieves ≤ energy than globally constant optimal ξ*:
    (∀ u v : TauCeti.W1p volume unitSquareOpens 2,
      (∀ᵐ x ∂volume.restrict (unitSquareOpens : Set Euc2),
        0 ≤ TauCeti.W1p.value v x ∧ TauCeti.W1p.value v x ≤ 1) →
      0 < optimalConstXi unitSquareOpens Gc cv ζ α v ∧
      adaptiveEnergyFieldXi unitSquareOpens μ Gc cv η ζ (fun _ ↦ α) u v
          (optimalFieldXi unitSquareOpens Gc cv ζ (fun _ ↦ α) v) ≤
        adaptiveEnergyConstXi unitSquareOpens μ Gc cv η ζ α u v
          (optimalConstXi unitSquareOpens Gc cv ζ α v)) ∧
    -- (3) Joint asymptotic calibration mesh-invariance and 4× dyadic α-quadrupling:
    (∀ h : ℝ, h ≠ 0 → calibratedZeta h cv (calibratedAlpha Gc cv h) Gc = 25 / 8 ∧
      calibratedAlpha Gc cv (h / 2) = 4 * calibratedAlpha Gc cv h) ∧
    -- (4) Dyadic AMR mesh bounds [2⁻¹⁰, 2⁻⁶] and finite-sweep termination on the 64×64 coarse mesh:
    ((∀ level ≤ 4, (1 : ℝ) / 2 ^ 10 ≤ (1 : ℝ) / 2 ^ (6 + level) ∧
        (1 : ℝ) / 2 ^ (6 + level) ≤ (1 : ℝ) / 2 ^ 6) ∧
      ∃ N_sweep, amrFlaggedElements (uniformTriMesh 64 (by norm_num)) xiRefine
        ((1 : ℝ) / 2 ^ 10) (xiSeq N_sweep)
        (amrNextTrajectory xiRefine ((1 : ℝ) / 2 ^ 10) (fun _ ↦ (1 : ℝ) / 2 ^ 6) xiSeq N_sweep) =
          ∅) := by
  intro μ Gc cv η ζ α
  have hμ : 0 < μ := by norm_num [μ]
  have hGc : 0 < Gc := by norm_num [Gc]
  have hcv : 0 < cv := by norm_num [cv]
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by norm_num [η]
  have hζ : 0 < ζ := by norm_num [ζ]
  have hα : 0 < α := by norm_num [α]
  have hΩ_ne : (unitSquareOpens : Set Euc2).Nonempty :=
    ⟨toLp 2 ![1 / 2, 1 / 2], by rw [mem_unitSquareOpens_coe_iff]; norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm_mem
    have hm : 2 ≤ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
      rcases hm_mem with rfl | rfl | rfl | rfl <;> omega
    refine ⟨hm, modeIII_staggered_step_wellPosed hm hμ hGc hcv hη0 hη1 hc.ne' ht.ne'
      aestronglyMeasurable_const (by norm_num : (0 : ℝ) < 0.03464)
      (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) _⟩
  · intro u v hv
    exact ⟨(optimalConstXi_minimizes_adaptiveEnergyConstXi unitSquareOpens hΩ_ne μ η
        hGc hcv hζ hα u v (hv.mono fun _ h ↦ h.2)).1,
      adaptiveEnergyFieldXi_optimalFieldXi_le_optimalConstXi unitSquareOpens hΩ_ne μ η
        hGc hcv hζ hα u v hv⟩
  · intro h hh
    exact ⟨calibratedZeta_at_calibratedAlpha hGc hcv hh, calibratedAlpha_half_mesh Gc cv h⟩
  · refine ⟨fun _ hlev ↦ section45_dyadic_mesh_bounds hlev, ?_⟩
    obtain ⟨N_sweep, _, _, hemp⟩ := exists_amrNext_sweep_unflagged
      (uniformTriMesh 64 (by norm_num)) xiRefine (by positivity : (0 : ℝ) < 1 / 2 ^ 10)
      (fun _ ↦ (1 : ℝ) / 2 ^ 6) xiSeq
    exact ⟨N_sweep, hemp⟩

end ModeIIISolvabilityAndBenchmark

end Papers.arxiv_2506_12360

end
