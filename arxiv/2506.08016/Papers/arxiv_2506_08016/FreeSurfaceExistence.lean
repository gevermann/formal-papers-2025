/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08016.CommutingSystem
public import Papers.arxiv_2506_08016.FreeSurfaceFunctional
public import Papers.arxiv_2506_08016.VariationParameters

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Linearized Homeomorphism, Free-Surface Existence, Regularity, and BVP Synthesis

This module formalizes the main theorems of Section 3.2 (lines 456–566) of *Stratified equatorial
flows in cylindrical coordinates with surface tension* (`arXiv:2506.08016v1`), together with both
proof routes of the linearized isomorphism, statement-discrepancy counterexamples for the
first-order matrix reduction, dimensional free-surface boundary-value synthesis, higher-order
bootstrap regularity, and intended-domain non-vacuity:

1. **Linearized operator on `X = {u ∈ C^2[0, ε] : u(0) = 0, u'(0) = 0}` and Banach linear
   homeomorphism**: restricts
   `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` to `ContDiffIccMap.zeroJetSubspace 0 ε`
   (`dFreeSurfaceZeroJetCLM`), establishes both proof routes from Section 3.2 (first-order
   commuting ODE reduction for constant `γ` alongside disproofs of the printed diagonal matrix and
   variable-`γ` integral commutation; Wronskian variation-of-parameters Green's representation +
   Banach Bounded Inverse Theorem for arbitrary continuous `γ`), and constructs the Banach linear
   homeomorphism `dFreeSurfaceZeroJetCLE`.
2. **Main free-surface existence and uniqueness theorem**: combines
   `dFreeSurfaceZeroJetCLE` with the Banach implicit function theorem
   (`existsUnique_implicit_function_banach`) to establish existence and uniqueness of a continuous
   branch of admissible `C^2[0, ε]` free-surface profiles solving
   `\mathcal{F}(\mathcal{H}, \mathcal{P}) = 0` for all surface pressures `\mathcal{P}` near
   `\mathcal{P}_0`.
3. **Dimensional BVP synthesis, bootstrap regularity, and stratified witness**: lifts the
   non-dimensional branch back to dimensional profiles `r = R + h(θ)` solving the full 3D steady
   azimuthal capillary-gravity Euler boundary-value problem, proves `C^{k + 2}[0, ε]` bootstrap
   regularity of admissible free-surface solutions, and instantiates all hypotheses on the concrete
   stratified flow `ρ(r, θ) = 1 + r \sin^2 θ`, `F(y) = y^2`.

## Main declarations

- `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM`,
  `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM`,
  `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM_eq_iff_scalar_ivp`
- `Papers.arxiv_2506_08016.printedFirstOrderMatrix`,
  `Papers.arxiv_2506_08016.companionFirstOrderMatrix`,
  `Papers.arxiv_2506_08016.not_exists_solution_printed_diagonal_system`,
  `Papers.arxiv_2506_08016.commute_companionFirstOrderMatrix_integral_iff`,
  `Papers.arxiv_2506_08016.not_commute_companionFirstOrderMatrix_of_linear`,
  `Papers.arxiv_2506_08016.existsUnique_const_potential_via_commutingSystem`
- `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM_wronskian_representation`,
  `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM_bijective`,
  `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLE`
- `Papers.arxiv_2506_08016.existsUnique_freeSurface_near_undisturbedPressure`,
  `Papers.arxiv_2506_08016.exists_pos_ball_freeSurface_solution`,
  `Papers.arxiv_2506_08016.ne_zero_of_freeSurfaceFunctional_eq_zero_of_ne_undisturbedPressure`,
  `Papers.arxiv_2506_08016.exists_nontrivial_freeSurface_solution`
- `Papers.arxiv_2506_08016.exists_dimensional_capillary_stratified_flow_near_undisturbed`,
  `Papers.arxiv_2506_08016.contDiffOn_add_two_of_freeSurfaceFunctional_eq_zero`,
  `Papers.arxiv_2506_08016.contDiffOn_top_of_freeSurfaceFunctional_eq_zero`,
  `Papers.arxiv_2506_08016.exists_stratified_capillary_freeSurface_solution`

## Source correspondence

Corresponds to `formatul_revistei.tex` (lines 88 and 456–566):
- `\label{teorema homomorfism}` (lines 457–476): `dFreeSurfaceZeroJetCLM`,
  `dFreeSurfaceZeroJetCLM_bijective`, `dFreeSurfaceZeroJetCLE`
- `\label{eq:46}` and `\label{sistem forma vector}` (Proof 1, lines 477–514):
  `dFreeSurfaceZeroJetCLM_eq_iff_scalar_ivp`, `printedFirstOrderMatrix`,
  `companionFirstOrderMatrix`, `not_exists_solution_printed_diagonal_system`,
  `commute_companionFirstOrderMatrix_integral_iff`,
  `not_commute_companionFirstOrderMatrix_of_linear`,
  `existsUnique_const_potential_via_commutingSystem`
- `\label{eq:452}`, `\label{eq:454}` (Proof 2, lines 516–560):
  `dFreeSurfaceZeroJetCLM_wronskian_representation`
- `\label{teorema principala}` and nontriviality of perturbed solutions (lines 372 and 561–566):
  `existsUnique_freeSurface_near_undisturbedPressure`, `exists_pos_ball_freeSurface_solution`,
  `ne_zero_of_freeSurfaceFunctional_eq_zero_of_ne_undisturbedPressure`,
  `exists_nontrivial_freeSurface_solution`,
  `exists_dimensional_capillary_stratified_flow_near_undisturbed`,
  `exists_stratified_capillary_freeSurface_solution`
- Abstract free-surface regularity remark (line 88):
  `contDiffOn_add_two_of_freeSurfaceFunctional_eq_zero`,
  `contDiffOn_top_of_freeSurfaceFunctional_eq_zero`

## Formalization Notes

1. **First-order matrix reduction in Proof 1 (`\label{sistem forma vector}`, lines 486–513)**:
   For `Y = (u', u)^T`, lines 496–510 write diagonal matrix `A = diag(-1, γ / d)` and
   `B_φ = (0, φ / d)^T`, which yields the decoupled overdetermined system `u'' - u' = 0` and
   `u' + (γ / d) u = φ / d` admitting no solution for `φ = d ≠ 0`
   (`not_exists_solution_printed_diagonal_system`). Moreover, the true companion matrix
   `A_true(θ) = [[0, γ(θ)/d], [-1, 0]]` commutes with `∫_0^θ A_true(s) ds` if and only if
   `θ γ(θ) = ∫_0^θ γ(s) ds`, which fails for nonconstant `γ(θ) = θ`
   (`not_commute_companionFirstOrderMatrix_of_linear`) and holds for constant `γ`
   (`existsUnique_const_potential_via_commutingSystem`), while Proof 2 (`VariationParameters`) and
   `ContDiffIccMap.secondOrderZeroJetCLE` establish the linearized isomorphism unconditionally for
   all continuous potentials `γ ∈ C[0, ε]`.
-/

public section

noncomputable section

open ContDiff Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ContinuousMap Interval Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2506_08016

/-! ### Section 1: Linearized Operator on `X = zeroJetSubspace 0 ε` and Proof Route 1 -/

/-- Restriction of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` to the closed Banach subspace
`X = {u ∈ C^2([0, ε], ℝ) : u(0) = 0 ∧ u'(0) = 0}`. -/
def dFreeSurfaceZeroJetCLM (ε g R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ) :
    ContDiffIccMap.zeroJetSubspace 0 ε →L[ℝ] C(Set.Icc 0 ε, ℝ) :=
  (dFreeSurfaceFunctional ε g R P_atm σ ρ F 0).comp (ContDiffIccMap.zeroJetSubspace 0 ε).subtypeL

@[simp, grind =]
theorem dFreeSurfaceZeroJetCLM_apply (ε g R P_atm σ : ℝ) (ρ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (u : ContDiffIccMap.zeroJetSubspace 0 ε) :
    dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F u =
      dFreeSurfaceFunctional ε g R P_atm σ ρ F 0 u.1 := by rfl

/-- Identification of `dFreeSurfaceZeroJetCLM` with
`ContDiffIccMap.secondOrderZeroJetCLM 0 ε (capillaryCoeff R P_atm σ) (surfacePotential ...)`. -/
theorem dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM {ε Ω g R P_atm σ : ℝ}
    (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F =
      ContDiffIccMap.secondOrderZeroJetCLM 0 ε (capillaryCoeff R P_atm σ)
        (surfacePotential ε Ω g R P_atm σ ρ F) := by
  ext u θ
  rw [dFreeSurfaceZeroJetCLM_apply,
    dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM hε_lt hΩ hR hρ hρ_ne hF,
    ContDiffIccMap.secondOrderZeroJetCLM_apply]

/-- Equivalence of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)(u) = φ` on `zeroJetSubspace 0 ε`
with the normalized scalar second-order initial-value problem `u'' + (γ / d) u = φ / d`,
`u(0) = 0`, `u'(0) = 0`. -/
theorem dFreeSurfaceZeroJetCLM_eq_iff_scalar_ivp {ε Ω g R P_atm σ : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0))
    (u : ContDiffIccMap 2 0 ε ℝ) (φ : C(Set.Icc 0 ε, ℝ)) :
    (∃ hu : u ∈ ContDiffIccMap.zeroJetSubspace 0 ε,
        dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F ⟨u, hu⟩ = φ) ↔
      u ⟨0, left_mem_Icc.mpr hε⟩ = 0 ∧
        ContDiffIccMap.iteratedDerivCLM 1 u ⟨0, left_mem_Icc.mpr hε⟩ = 0 ∧
        ∀ θ : Set.Icc 0 ε,
          ContDiffIccMap.iteratedDerivCLM 2 u θ +
            (surfacePotential ε Ω g R P_atm σ ρ F θ / capillaryCoeff R P_atm σ) * u θ =
              φ θ / capillaryCoeff R P_atm σ := by
  have hd : capillaryCoeff R P_atm σ ≠ 0 := by
    rw [capillaryCoeff_def]
    exact div_ne_zero hσ (mul_ne_zero hR.ne' hP)
  rw [dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM hε_lt hΩ hR hρ hρ_ne hF]
  constructor
  · rintro ⟨hu, heq⟩
    obtain ⟨hu0, hu1⟩ := (ContDiffIccMap.mem_zeroJetSubspace_iff hε).mp hu
    refine ⟨hu0, hu1, fun θ ↦ ?_⟩
    have hθ := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f θ) heq
    rw [ContDiffIccMap.secondOrderZeroJetCLM_apply,
      ContDiffIccMap.secondOrderLinearCLM_apply] at hθ
    field_simp [hd]
    linarith
  · rintro ⟨hu0, hu1, hode⟩
    have hu : u ∈ ContDiffIccMap.zeroJetSubspace 0 ε :=
      (ContDiffIccMap.mem_zeroJetSubspace_iff hε).mpr ⟨hu0, hu1⟩
    refine ⟨hu, ?_⟩
    ext θ
    rw [ContDiffIccMap.secondOrderZeroJetCLM_apply, ContDiffIccMap.secondOrderLinearCLM_apply]
    have hθ := hode θ
    field_simp [hd] at hθ
    linarith

/-- Diagonal `2 × 2` matrix `[[-1, 0], [0, q]]` for the decoupled first-order system
`Y' + A Y = B`. -/
def printedFirstOrderMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, q] ]

/-- True companion `2 × 2` matrix `[[0, q], [-1, 0]]` representing `Y' + A Y = B` for
`Y = (u', u)^T` and `u'' + q u = r`. -/
def companionFirstOrderMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, q], ![-1, 0] ]

/-- Counterexample refuting the diagonal first-order reduction for `u'' + (γ / d) u = φ / d`: for
`ε = 1, d = 1, γ = 0, φ = 1`, no function `u : ℝ → ℝ` with `u(0) = 0, u'(0) = 0` has
`Y = (u', u)^T` solving `Y'(θ) + printedFirstOrderMatrix 0 · Y(θ) = (0, 1)^T` on `[0, 1]`, whereas
`u(θ) = θ^2 / 2` solves `u''(θ) = 1, u(0) = u'(0) = 0`. -/
theorem not_exists_solution_printed_diagonal_system :
    let J : Set ℝ := Set.Icc 0 1
    let u_true : ℝ → ℝ := fun θ ↦ θ ^ 2 / 2
    ContDiffOn ℝ 2 u_true J ∧ u_true 0 = 0 ∧ derivWithin u_true J 0 = 0 ∧
      (∀ θ ∈ J, iteratedDerivWithin 2 u_true J θ = 1) ∧
      ¬ ∃ u : ℝ → ℝ, u 0 = 0 ∧ derivWithin u J 0 = 0 ∧
        ∀ θ ∈ J,
          HasDerivWithinAt (fun s ↦ ![derivWithin u J s, u s])
            (-(printedFirstOrderMatrix 0).mulVec ![derivWithin u J θ, u θ] + ![0, 1]) J θ := by
  intro J u_true
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  let jet : ℕ → ℝ → ℝ
    | 0 => fun θ ↦ θ ^ 2 / 2
    | 1 => fun θ ↦ θ
    | _ + 2 => fun _ ↦ 1
  have hc : ∀ j ≤ 2, ContinuousOn (jet j) J := fun j hj ↦ by interval_cases j <;> fun_prop
  have hd : ∀ j < 2, ∀ θ ∈ Set.Ioo 0 1, HasDerivAt (jet j) (jet (j + 1) θ) θ :=
    fun j hj θ _ ↦ by
      interval_cases j
      · simpa [jet] using ((hasDerivAt_id θ).fun_pow 2).div_const 2
      · change HasDerivAt id 1 θ; exact hasDerivAt_id θ
  have hu_cd : ContDiffOn ℝ 2 u_true J :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (eqOn_refl _ _) hc hd
  have hdu0 : derivWithin u_true J 0 = 0 := by
    rw [← iteratedDerivWithin_one,
      TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet h01 (eqOn_refl _ _) hc hd
        (by omega) ⟨le_rfl, zero_le_one⟩]
  have hd2u : ∀ θ ∈ J, iteratedDerivWithin 2 u_true J θ = 1 := fun θ hθ ↦
    TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet h01 (eqOn_refl _ _) hc hd le_rfl hθ
  refine ⟨hu_cd, by norm_num [u_true], hdu0, hd2u, ?_⟩
  rintro ⟨u, hu0, hdu_init, hsys⟩
  let v : ℝ → ℝ := derivWithin u J
  have hv_deriv : ∀ θ ∈ J, HasDerivWithinAt v (v θ) J θ := fun θ hθ ↦ by
    have h0 := (hasDerivWithinAt_pi.mp (hsys θ hθ)) 0
    refine h0.congr_deriv ?_
    simp [printedFirstOrderMatrix, v]
  let w : ℝ → ℝ := fun θ ↦ Real.exp (-θ) * v θ
  have hw_deriv : ∀ θ ∈ J, HasDerivWithinAt w 0 J θ := fun θ hθ ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (-s)) (-Real.exp (-θ)) J θ := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_neg θ)).hasDerivWithinAt
    exact (hexp.mul (hv_deriv θ hθ)).congr_deriv (by ring)
  have hw_const : ∀ θ ∈ J, w θ = 0 := fun θ hθ ↦ by
    have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hw_deriv
      (fun _ _ ↦ norm_zero.le) ⟨le_rfl, zero_le_one⟩ hθ
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    have hw0 : w 0 = 0 := by simp [w, v, hdu_init]
    exact hle.trans hw0
  have hv0 : ∀ θ ∈ J, v θ = 0 := fun θ hθ ↦
    (mul_eq_zero.mp (hw_const θ hθ)).resolve_left (Real.exp_ne_zero (-θ))
  have h1 := (hasDerivWithinAt_pi.mp (hsys 0 ⟨le_rfl, zero_le_one⟩)) 1
  have h1' : HasDerivWithinAt u 1 J 0 := h1.congr_deriv (by simp [printedFirstOrderMatrix])
  have h1_actual : HasDerivWithinAt u (v 0) J 0 := h1'.differentiableWithinAt.hasDerivWithinAt
  have heq := (uniqueDiffOn_Icc h01 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1' h1_actual
  linarith [heq, hv0 0 ⟨le_rfl, zero_le_one⟩]

/-- Exact characterization of when `companionFirstOrderMatrix (q θ)` commutes with its integral
`∫_0^θ companionFirstOrderMatrix (q s) ds` for continuous `q` on `[0, ε]`: commutation holds at
`θ ∈ [0, ε]` if and only if `θ * q θ = ∫_0^θ q s ds`. -/
theorem commute_companionFirstOrderMatrix_integral_iff {ε : ℝ} (hε : 0 ≤ ε)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Set.Icc 0 ε)) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 ε) :
    companionFirstOrderMatrix (q θ) *
        (∫ s in (0 : ℝ)..θ, companionFirstOrderMatrix (q s)) =
      (∫ s in (0 : ℝ)..θ, companionFirstOrderMatrix (q s)) *
        companionFirstOrderMatrix (q θ) ↔
      θ * q θ = ∫ s in (0 : ℝ)..θ, q s := by
  have hsub : Set.uIcc 0 θ ⊆ Set.Icc 0 ε :=
    (ordConnected_Icc).uIcc_subset ⟨le_rfl, hε⟩ hθ
  let M : Matrix (Fin 2) (Fin 2) ℝ := ∫ s in (0 : ℝ)..θ, companionFirstOrderMatrix (q s)
  have hentry : ∀ i j : Fin 2,
      M i j = ∫ s in (0 : ℝ)..θ, companionFirstOrderMatrix (q s) i j := fun i j ↦ by
    let _ : UniformSpace (Matrix (Fin 2) (Fin 2) ℝ) := PseudoMetricSpace.toUniformSpace
    let _ : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let e : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      { toFun N := N i j
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    let q_ext : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ companionFirstOrderMatrix (q (Set.projIcc 0 ε hε s))
    have hq_cont : Continuous q_ext :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [q_ext, companionFirstOrderMatrix]
        · exact continuous_const
        · exact hq.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
            fun _ ↦ Subtype.mem _
        · exact continuous_const
        · exact continuous_const
    have hintM : IntervalIntegrable (fun s ↦ companionFirstOrderMatrix (q s)) volume 0 θ :=
      (hq_cont.intervalIntegrable 0 θ).congr fun s hs ↦ by
        simp [q_ext, Set.projIcc_of_mem hε (hsub (uIoc_subset_uIcc hs))]
    exact (e.intervalIntegral_comp_comm hintM).symm
  have hM00 : M 0 0 = 0 := by simp [hentry 0 0, companionFirstOrderMatrix]
  have hM01 : M 0 1 = ∫ s in (0 : ℝ)..θ, q s := by simp [hentry 0 1, companionFirstOrderMatrix]
  have hM10 : M 1 0 = -θ := by simp [hentry 1 0, companionFirstOrderMatrix]
  have hM11 : M 1 1 = 0 := by simp [hentry 1 1, companionFirstOrderMatrix]
  change companionFirstOrderMatrix (q θ) * M = M * companionFirstOrderMatrix (q θ) ↔ _
  constructor
  · intro hcomm
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hcomm
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hM00, hM01, hM10] at h00
    simp only [companionFirstOrderMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00
    linarith
  · intro h_eq
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hM00, hM01, hM10]
      simp only [companionFirstOrderMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hM00, hM01, hM11]
      simp [companionFirstOrderMatrix]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hM00, hM10, hM11]
      simp [companionFirstOrderMatrix]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hM01, hM10, hM11]
      simp only [companionFirstOrderMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith

/-- Counterexample showing that for nonconstant potential `q(θ) = θ` on `[0, 1]`, the true
first-order companion matrix `companionFirstOrderMatrix (q θ)` fails to commute with its integral
at `θ = 1`. -/
theorem not_commute_companionFirstOrderMatrix_of_linear :
    ContinuousOn (fun θ : ℝ ↦ θ) (Set.Icc 0 1) ∧
    ¬ (companionFirstOrderMatrix 1 *
        (∫ s in (0 : ℝ)..1, companionFirstOrderMatrix s) =
      (∫ s in (0 : ℝ)..1, companionFirstOrderMatrix s) *
        companionFirstOrderMatrix 1) := by
  refine ⟨continuousOn_id, ?_⟩
  rw [commute_companionFirstOrderMatrix_integral_iff (ε := 1) zero_le_one continuousOn_id
    (q := fun s ↦ s) ⟨zero_le_one, le_rfl⟩]
  rw [integral_id]
  norm_num

/-- Constant-potential first-order commuting-system representation: when `γ(θ) = γ₀` is constant on
`[0, ε]` (`0 < ε`, `d ≠ 0`), `-companionFirstOrderMatrix (γ₀ / d)` commutes pairwise on `[0, ε]`,
and `existsUnique_pairwise_commute_ode_system` yields the unique exponential-integral solution
`Y(t) = ∫_0^t exp(∫_s^t (-A(ξ)) dξ) (φ(s) / d, 0)^T ds`, whose components `(Y_0, Y_1) = (u', u)`
satisfy `d u'' + γ₀ u = φ` on `[0, ε]`. -/
theorem existsUnique_const_potential_via_commutingSystem {ε d γ₀ : ℝ} (hε : 0 < ε) (hd : d ≠ 0)
    (φ : C(Set.Icc 0 ε, ℝ)) :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -companionFirstOrderMatrix (γ₀ / d)
    let B : ℝ → (Fin 2 → ℝ) := fun s ↦ ![φ (Set.projIcc 0 ε hε.le s) / d, 0]
    let X : ℝ → (Fin 2 → ℝ) := fun t ↦
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp (∫ ξ in s..t, A ξ)).mulVec (B s)
    ContDiffOn ℝ 1 X (Set.Icc 0 ε) ∧ X 0 = 0 ∧
      (∀ t ∈ Set.Icc 0 ε, HasDerivWithinAt X ((A t).mulVec (X t) + B t) (Set.Icc 0 ε) t) ∧
      (∀ t ∈ Set.Icc 0 ε,
        HasDerivWithinAt (fun s ↦ X s 1) (X t 0) (Set.Icc 0 ε) t ∧
          d * derivWithin (fun s ↦ X s 0) (Set.Icc 0 ε) t + γ₀ * X t 1 =
            φ (Set.projIcc 0 ε hε.le t)) ∧
      ∀ Y : ℝ → (Fin 2 → ℝ), Y 0 = 0 →
        (∀ t ∈ Set.Icc 0 ε, HasDerivWithinAt Y ((A t).mulVec (Y t) + B t) (Set.Icc 0 ε) t) →
        Set.EqOn Y X (Set.Icc 0 ε) := by
  intro A B X
  have hA : ContinuousOn A (Set.Icc 0 ε) := continuousOn_const
  have hB : ContinuousOn B (Set.Icc 0 ε) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (((φ.continuous.comp continuous_projIcc).div_const d).continuousOn)
    · exact continuousOn_const
  have hcomm : ∀ s ∈ Set.Icc 0 ε, ∀ t ∈ Set.Icc 0 ε, A t * A s = A s * A t :=
    fun _ _ _ _ ↦ rfl
  obtain ⟨-, -, -, hX_c1, hX0, hX_deriv, hX_uniq⟩ :=
    existsUnique_pairwise_commute_ode_system hε hA hB hcomm
  have hX_deriv' : ∀ t ∈ Set.Icc 0 ε,
      HasDerivWithinAt X ((A t).mulVec (X t) + B t) (Set.Icc 0 ε) t := hX_deriv
  have hscalar : ∀ t ∈ Set.Icc 0 ε,
      HasDerivWithinAt (fun s ↦ X s 1) (X t 0) (Set.Icc 0 ε) t ∧
        d * derivWithin (fun s ↦ X s 0) (Set.Icc 0 ε) t + γ₀ * X t 1 =
          φ (Set.projIcc 0 ε hε.le t) := fun t ht ↦ by
    have h0 := (hasDerivWithinAt_pi.mp (hX_deriv' t ht)) 0
    have h1 := (hasDerivWithinAt_pi.mp (hX_deriv' t ht)) 1
    have hrhs1 : ((A t).mulVec (X t) + B t) 1 = X t 0 := by
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [A, B, companionFirstOrderMatrix, Matrix.neg_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hrhs0 : ((A t).mulVec (X t) + B t) 0 =
        -(γ₀ / d) * X t 1 + φ (Set.projIcc 0 ε hε.le t) / d := by
      rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [A, B, companionFirstOrderMatrix, Matrix.neg_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨h1.congr_deriv hrhs1, ?_⟩
    have hd0 : derivWithin (fun s ↦ X s 0) (Set.Icc 0 ε) t =
        -(γ₀ / d) * X t 1 + φ (Set.projIcc 0 ε hε.le t) / d :=
      (h0.congr_deriv hrhs0).derivWithin (uniqueDiffOn_Icc hε t ht)
    rw [hd0]
    field_simp [hd]
    ring
  exact ⟨hX_c1, hX0, hX_deriv, hscalar, hX_uniq⟩

/-! ### Section 2: Wronskian Green's Representation and Linearized Isomorphism -/

/-- Wronskian variation-of-parameters representation for the linearized free-surface operator: for
arbitrary continuous surface potential `γ = surfacePotential ...` (`0 < ε < π / 2`, `Ω ≠ 0`,
`0 < R`, `P_atm ≠ 0`, `σ ≠ 0`), there exists a `C^2[0, ε]` fundamental pair `Φ = (Φ₀, Φ₁)` with
nonvanishing Wronskian, and for every `g_rhs ∈ C([0, ε], ℝ)` the unique solution
`u ∈ zeroJetSubspace 0 ε` of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)(u) = g_rhs` is given
by the Wronskian Green's integral with explicit first and second derivative formulas. -/
theorem dFreeSurfaceZeroJetCLM_wronskian_representation {ε Ω g R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    let J : Set ℝ := Set.Icc 0 ε
    let d : ℝ := capillaryCoeff R P_atm σ
    let γ_map : C(Set.Icc 0 ε, ℝ) := surfacePotential ε Ω g R P_atm σ ρ F
    let γ_ext : ℝ → ℝ := fun θ ↦ γ_map (Set.projIcc 0 ε hε.le θ)
    ∃ Φ : Fin 2 → ℝ → ℝ,
      (∀ k, ContDiffOn ℝ 2 (Φ k) J) ∧
      (∀ k, ∀ θ ∈ J, d * iteratedDerivWithin 2 (Φ k) J θ + γ_ext θ * Φ k θ = 0) ∧
      LinearIndependent ℝ (fun k ↦ J.domRestrict (Φ k)) ∧
      (∀ θ ∈ J, wronskian J Φ θ ≠ 0) ∧
      ∀ g_rhs : C(Set.Icc 0 ε, ℝ),
        let g_ext : ℝ → ℝ := fun θ ↦ g_rhs (Set.projIcc 0 ε hε.le θ)
        let u_p : ℝ → ℝ := fun θ ↦
          ∑ k : Fin 2, Φ k θ * ∫ s in (0 : ℝ)..θ,
            (wronskianReplaced J Φ k s * g_ext s) / (d * wronskian J Φ s)
        ∃! u : ContDiffIccMap.zeroJetSubspace 0 ε,
          dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F u = g_rhs ∧
          (∀ θ : Set.Icc 0 ε, u.1 θ = u_p θ.1) ∧
          (∀ θ : Set.Icc 0 ε, ContDiffIccMap.iteratedDerivCLM 1 u.1 θ =
            ∑ k : Fin 2, derivWithin (Φ k) J θ.1 * ∫ s in (0 : ℝ)..θ.1,
              (wronskianReplaced J Φ k s * g_ext s) / (d * wronskian J Φ s)) ∧
          (∀ θ : Set.Icc 0 ε, ContDiffIccMap.iteratedDerivCLM 2 u.1 θ =
            ∑ k : Fin 2, (iteratedDerivWithin 2 (Φ k) J θ.1 *
              (∫ s in (0 : ℝ)..θ.1,
                (wronskianReplaced J Φ k s * g_ext s) / (d * wronskian J Φ s)) +
              (derivWithin (Φ k) J θ.1 * wronskianReplaced J Φ k θ.1 * g_ext θ.1) /
                (d * wronskian J Φ θ.1))) := by
  intro J d γ_map γ_ext
  have hd : d ≠ 0 := by
    rw [show d = capillaryCoeff R P_atm σ from rfl, capillaryCoeff_def]
    exact div_ne_zero hσ (mul_ne_zero hR.ne' hP)
  have hγ_cont : ContinuousOn γ_ext J :=
    (γ_map.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨Φ, hΦ_cd, hΦ_sol, hΦ_li, hW⟩ := exists_secondOrder_fundamentalPair hε hd hγ_cont
  refine ⟨Φ, hΦ_cd, hΦ_sol, hΦ_li, hW, fun g_rhs ↦ ?_⟩
  intro g_ext u_p
  have hg_cont : ContinuousOn g_ext J :=
    (g_rhs.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨hu_p_cd, hu_p0, hdu_p0, hu_p_sol, hu_p_uniq, hu_p_d1, hu_p_d2⟩ :=
    coddington_secondOrder_zeroJet_representation hε hd hγ_cont hg_cont hΦ_cd hΦ_sol hW
  let u₀ : ContDiffIccMap 2 0 ε ℝ := ContDiffIccMap.ofContDiffOn u_p hu_p_cd
  have hu₀_mem : u₀ ∈ ContDiffIccMap.zeroJetSubspace 0 ε := by
    rw [ContDiffIccMap.mem_zeroJetSubspace_iff hε.le]
    refine ⟨?_, ?_⟩
    · rw [ContDiffIccMap.ofContDiffOn_apply]
      exact hu_p0
    · rw [ContDiffIccMap.iteratedDerivCLM_ofContDiffOn_apply, Fin.val_one, iteratedDerivWithin_one]
      exact hdu_p0
  have hu₀_eq : dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F ⟨u₀, hu₀_mem⟩ = g_rhs := by
    rw [dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM hε_lt hΩ hR hρ hρ_ne hF]
    ext θ
    rw [ContDiffIccMap.secondOrderZeroJetCLM_apply, ContDiffIccMap.secondOrderLinearCLM_apply,
      ContDiffIccMap.iteratedDerivCLM_ofContDiffOn_apply, Fin.val_two,
      ContDiffIccMap.ofContDiffOn_apply]
    have hγθ : γ_ext θ.1 = surfacePotential ε Ω g R P_atm σ ρ F θ := by
      simp [γ_ext, γ_map, Set.projIcc_val]
    have hgθ : g_ext θ.1 = g_rhs θ := by simp [g_ext, Set.projIcc_val]
    have hsol : d * iteratedDerivWithin 2 u_p J θ.1 + γ_ext θ.1 * u_p θ.1 = g_ext θ.1 :=
      hu_p_sol θ.1 θ.2
    rw [hγθ, hgθ] at hsol
    exact hsol
  refine ⟨⟨u₀, hu₀_mem⟩,
    ⟨hu₀_eq, fun θ ↦ ContDiffIccMap.ofContDiffOn_apply u_p hu_p_cd θ, fun θ ↦ ?_, fun θ ↦ ?_⟩, ?_⟩
  · rw [ContDiffIccMap.iteratedDerivCLM_ofContDiffOn_apply, Fin.val_one, iteratedDerivWithin_one]
    exact hu_p_d1 θ.1 θ.2
  · rw [ContDiffIccMap.iteratedDerivCLM_ofContDiffOn_apply, Fin.val_two]
    exact hu_p_d2 θ.1 θ.2
  · rintro v ⟨hv_eq, -, -, -⟩
    rw [dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM hε_lt hΩ hR hρ hρ_ne hF] at hv_eq
    let v_ext : ℝ → ℝ := fun θ ↦ v.1 (Set.projIcc 0 ε hε.le θ)
    have hv_cd : ContDiffOn ℝ 2 v_ext J := v.1.contDiffOn_comp_projIcc hε.le
    obtain ⟨hv0, hv1⟩ := (ContDiffIccMap.mem_zeroJetSubspace_iff hε.le).mp v.2
    have hv_ext0 : v_ext 0 = 0 := by
      simpa [v_ext, Set.projIcc_of_mem hε.le ⟨le_rfl, hε.le⟩] using hv0
    have hdv_ext0 : derivWithin v_ext J 0 = 0 := by
      have h1 := v.1.iteratedDerivCLM_apply_eq_iteratedDerivWithin 1
        (f := v_ext) (fun y ↦ by simp [v_ext]) ⟨0, ⟨le_rfl, hε.le⟩⟩
      rw [Fin.val_one, iteratedDerivWithin_one] at h1
      exact h1.symm.trans hv1
    have hv_sol : ∀ θ ∈ J, d * iteratedDerivWithin 2 v_ext J θ + γ_ext θ * v_ext θ = g_ext θ := by
      intro θ hθ
      have hpt := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f ⟨θ, hθ⟩) hv_eq
      rw [ContDiffIccMap.secondOrderZeroJetCLM_apply, ContDiffIccMap.secondOrderLinearCLM_apply,
        v.1.iteratedDerivCLM_apply_eq_iteratedDerivWithin 2
          (f := v_ext) (fun y ↦ by simp [v_ext]) ⟨θ, hθ⟩, Fin.val_two] at hpt
      simpa [d, γ_ext, v_ext, g_ext, Set.projIcc_of_mem hε.le hθ] using hpt
    have heq_on := hu_p_uniq v_ext hv_cd hv_ext0 hdv_ext0 hv_sol
    apply Subtype.ext; ext θ
    have hvθ : v.1 θ = v_ext θ.1 := by simp [v_ext, Set.projIcc_val]
    rw [hvθ, show u₀ θ = u_p θ.1 from ContDiffIccMap.ofContDiffOn_apply u_p hu_p_cd θ]
    exact heq_on θ.2

/-- Bijectivity of `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` restricted to
`zeroJetSubspace 0 ε`. -/
theorem dFreeSurfaceZeroJetCLM_bijective {ε Ω g R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    Function.Bijective (dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F) := by
  have hd : capillaryCoeff R P_atm σ ≠ 0 := by
    rw [capillaryCoeff_def]
    exact div_ne_zero hσ (mul_ne_zero hR.ne' hP)
  rw [dFreeSurfaceZeroJetCLM_eq_secondOrderZeroJetCLM hε_lt hΩ hR hρ hρ_ne hF]
  exact ContDiffIccMap.secondOrderZeroJetCLM_bijective hε hd
    (surfacePotential ε Ω g R P_atm σ ρ F)

/-- **Banach linear homeomorphism of the linearized free-surface operator.**
For `0 < ε < π / 2`, `Ω ≠ 0`, `0 < R`, `P_atm ≠ 0`, `σ ≠ 0`, `C¹` nonvanishing density `ρ`, and
continuous equatorial flux `F`, `D_{\mathcal{H}} \mathcal{F}(0, \mathcal{P}_0)` restricts to a
continuous linear equivalence (topological linear homeomorphism) from
`X = ContDiffIccMap.zeroJetSubspace 0 ε` onto `C([0, ε], ℝ)`. -/
def dFreeSurfaceZeroJetCLE {ε Ω : ℝ} (g : ℝ) {R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    ContDiffIccMap.zeroJetSubspace 0 ε ≃L[ℝ] C(Set.Icc 0 ε, ℝ) :=
  let hinv : (dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_bijective.mpr
      (dFreeSurfaceZeroJetCLM_bijective hε hε_lt hΩ hR hP hσ hρ hρ_ne hF)
  ContinuousLinearEquiv.equivOfInverse'
    (dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F)
    (dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F).inverse
    hinv.self_comp_inverse hinv.inverse_comp_self

@[simp]
theorem toContinuousLinearMap_dFreeSurfaceZeroJetCLE {ε Ω : ℝ} (g : ℝ) {R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    (dFreeSurfaceZeroJetCLE g hε hε_lt hΩ hR hP hσ hρ hρ_ne hF :
        ContDiffIccMap.zeroJetSubspace 0 ε →L[ℝ] C(Set.Icc 0 ε, ℝ)) =
      dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F := by rfl

@[simp, grind =]
theorem dFreeSurfaceZeroJetCLE_apply {ε Ω : ℝ} (g : ℝ) {R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0))
    (u : ContDiffIccMap.zeroJetSubspace 0 ε) :
    dFreeSurfaceZeroJetCLE g hε hε_lt hΩ hR hP hσ hρ hρ_ne hF u =
      dFreeSurfaceFunctional ε g R P_atm σ ρ F 0 u.1 := by rfl

/-! ### Section 3: Local Existence and Uniqueness of Capillary Free-Surface Profiles -/

/-- **Local existence and uniqueness of capillary free-surface profiles.**
Under `0 < ε < π / 2`, `Ω ≠ 0`, `0 < a`, `0 < R`, `P_atm ≠ 0`, `σ ≠ 0`, `C¹` nonvanishing density
`ρ`, and continuous equatorial flux `F`, there exist an open neighborhood `U_P` of
`P₀ = undisturbedPressure ...` in `C([0, ε], ℝ)` and a continuous solution operator
`H_sol : C([0, ε], ℝ) → zeroJetSubspace 0 ε` satisfying `H_sol P₀ = 0` and
`freeSurfaceFunctional ... (H_sol P).1 P = 0` with `(H_sol P).1 ∈ admissibleSurfaceSet ε` for all
`P ∈ U_P`, unique among all continuous branches on `U_P` passing through `(P₀, 0)`. -/
theorem existsUnique_freeSurface_near_undisturbedPressure {ε Ω g a p₀ R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (ha : 0 < a) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    ∃ U_P : Set C(Set.Icc 0 ε, ℝ), IsOpen U_P ∧ P₀ ∈ U_P ∧
      ∃ H_sol : C(Set.Icc 0 ε, ℝ) → ContDiffIccMap.zeroJetSubspace 0 ε,
        ContinuousOn H_sol U_P ∧ H_sol P₀ = 0 ∧
        (∀ P ∈ U_P, (H_sol P).1 ∈ admissibleSurfaceSet ε ∧
          freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H_sol P).1 P = 0) ∧
        ∀ H' : C(Set.Icc 0 ε, ℝ) → ContDiffIccMap.zeroJetSubspace 0 ε,
          ContinuousOn H' U_P → H' P₀ = 0 →
          (∀ P ∈ U_P, freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H' P).1 P = 0) →
          Set.EqOn H' H_sol U_P := by
  intro P₀
  let X := ContDiffIccMap.zeroJetSubspace 0 ε
  let V_X : Set X := {u : X | u.1 ∈ admissibleSurfaceSet ε}
  have hVX_open : IsOpen V_X :=
    (isOpen_admissibleSurfaceSet ε).preimage X.subtypeL.continuous
  let U : Set (C(Set.Icc 0 ε, ℝ) × X) := Set.univ ×ˢ V_X
  have hU_open : IsOpen U := isOpen_univ.prod hVX_open
  have hmem0 : (P₀, (0 : X)) ∈ U := ⟨Set.mem_univ P₀, zero_mem_admissibleSurfaceSet ε⟩
  let f : C(Set.Icc 0 ε, ℝ) × X → C(Set.Icc 0 ε, ℝ) :=
    fun q ↦ freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F q.2.1 q.1
  let D₂f : C(Set.Icc 0 ε, ℝ) × X → (X →L[ℝ] C(Set.Icc 0 ε, ℝ)) :=
    fun q ↦ (dFreeSurfaceFunctional ε g R P_atm σ ρ F q.2.1).comp X.subtypeL
  have hf_cont : ContinuousOn f U := by
    have hmap : Continuous
        (fun q : C(Set.Icc 0 ε, ℝ) × X ↦ (q.1, q.2.1)) :=
      continuous_fst.prodMk (X.subtypeL.continuous.comp continuous_snd)
    exact (continuousOn_freeSurfaceFunctional_swap hε_lt ha hR hρ hF).comp hmap.continuousOn
      fun q hq ↦ ⟨Set.mem_univ q.1, hq.2⟩
  have hf₀ : f (P₀, 0) = 0 :=
    freeSurfaceFunctional_zero_undisturbedPressure hε_lt ha hR hρ hF
  have hderiv : ∀ q ∈ U, HasFDerivAt (fun y : X ↦ f (q.1, y)) (D₂f q) q.2 :=
    fun q hq ↦ (hasFDerivAt_freeSurfaceFunctional_fst hε_lt ha hR hρ hF hq.2 q.1).comp
      q.2 X.subtypeL.hasFDerivAt
  have hD₂f_cont : ContinuousOn D₂f U := by
    have hcompR : Continuous
        (fun L : ContDiffIccMap 2 0 ε ℝ →L[ℝ] C(Set.Icc 0 ε, ℝ) ↦ L.comp X.subtypeL) :=
      (ContinuousLinearMap.compL ℝ X (ContDiffIccMap 2 0 ε ℝ) C(Set.Icc 0 ε, ℝ)).flip
        X.subtypeL |>.continuous
    exact hcompR.comp_continuousOn
      ((continuousOn_dFreeSurfaceFunctional hε_lt hR hρ hF).comp
        (X.subtypeL.continuous.comp continuous_snd).continuousOn fun _ hq ↦ hq.2)
  let e := dFreeSurfaceZeroJetCLE g hε hε_lt hΩ hR hP hσ hρ hρ_ne hF
  have he : (e : X →L[ℝ] C(Set.Icc 0 ε, ℝ)) = D₂f (P₀, 0) := by rfl
  obtain ⟨U_P, hUP_open, hP₀, H_sol, hH_cont, hH₀, hH_sol, hH_uniq⟩ :=
    existsUnique_implicit_function_banach hU_open hmem0 hf_cont hf₀ hderiv hD₂f_cont e he
  exact ⟨U_P, hUP_open, hP₀, H_sol, hH_cont, hH₀,
    fun P hP_mem ↦ ⟨(hH_sol P hP_mem).1.2, (hH_sol P hP_mem).2⟩, hH_uniq⟩

/-- Metric-ball formulation of local free-surface existence: there exists `δ > 0`
such that for every surface-pressure profile `P ∈ C([0, ε], ℝ)` with `‖P - P₀‖ < δ`, there exists
`H ∈ zeroJetSubspace 0 ε` solving `\mathcal{F}(H, P) = 0`. -/
theorem exists_pos_ball_freeSurface_solution {ε Ω g a p₀ R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (ha : 0 < a) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    ∃ δ > 0, ∃ H_sol : C(Set.Icc 0 ε, ℝ) → ContDiffIccMap.zeroJetSubspace 0 ε,
      ContinuousOn H_sol (Metric.ball P₀ δ) ∧ H_sol P₀ = 0 ∧
      ∀ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ →
        (H_sol P).1 ∈ admissibleSurfaceSet ε ∧
          freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H_sol P).1 P = 0 := by
  intro P₀
  obtain ⟨U_P, hUP_open, hP₀, H_sol, hH_cont, hH₀, hH_sol, -⟩ :=
    existsUnique_freeSurface_near_undisturbedPressure hε hε_lt hΩ ha hR hP hσ hρ hρ_ne hF
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUP_open P₀ hP₀
  refine ⟨δ, hδ, H_sol, hH_cont.mono hball, hH₀, fun P hP_norm ↦ ?_⟩
  exact hH_sol P (hball (by simpa [dist_eq_norm] using hP_norm))

/-- Any solution `H ∈ C^2([0, ε], ℝ)` of `\mathcal{F}(H, P) = 0` for a perturbed surface pressure
`P ≠ \mathcal{P}_0` is necessarily nontrivial (`H ≠ 0`). -/
theorem ne_zero_of_freeSurfaceFunctional_eq_zero_of_ne_undisturbedPressure
    {ε g a p₀ R P_atm σ : ℝ} (hε_lt : ε < Real.pi / 2) (ha : 0 < a) (hR : 0 < R)
    {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContinuousOn F (Set.Ioi 0))
    {H : ContDiffIccMap 2 0 ε ℝ} {P : C(Set.Icc 0 ε, ℝ)}
    (hsol : freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P = 0)
    (hP_ne : P ≠ undisturbedPressure ε g a p₀ R P_atm σ ρ F) :
    H ≠ 0 := by
  intro hH0
  subst hH0
  apply hP_ne
  ext θ
  have h0 := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f θ) hsol
  rw [freeSurfaceFunctional_apply hε_lt ha hR hρ hF (zero_mem_admissibleSurfaceSet ε) P θ,
    capillaryCurvatureOp_zero, ContinuousMap.zero_apply] at h0
  rw [undisturbedPressure_apply hε_lt ha hR hρ hF θ]
  simp only [ContDiffIccMap.zero_apply, add_zero, one_mul, ContinuousMap.one_apply, mul_one] at h0
  linarith

/-- **Existence of nontrivial capillary free-surface profiles under small pressure perturbations.**
Under the hypotheses of `exists_pos_ball_freeSurface_solution`, there exist `δ > 0` and a
continuous solution branch `H_sol` on `Metric.ball P₀ δ` such that every perturbed pressure
`P ≠ P₀` in the ball yields a genuinely nontrivial (`H_sol P ≠ 0`) admissible `C^2[0, ε]`
free-surface profile solving `\mathcal{F}(H_sol P, P) = 0`; in particular, there exists a
perturbed pressure `P` with `‖P - P₀‖ < δ`, `P ≠ P₀`, and `H_sol P ≠ 0`. -/
theorem exists_nontrivial_freeSurface_solution {ε Ω g a p₀ R P_atm σ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < Real.pi / 2) (hΩ : Ω ≠ 0) (ha : 0 < a) (hR : 0 < R)
    (hP : P_atm ≠ 0) (hσ : σ ≠ 0) {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) :
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    ∃ δ > 0, ∃ H_sol : C(Set.Icc 0 ε, ℝ) → ContDiffIccMap.zeroJetSubspace 0 ε,
      ContinuousOn H_sol (Metric.ball P₀ δ) ∧ H_sol P₀ = 0 ∧
      (∀ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ →
        (H_sol P).1 ∈ admissibleSurfaceSet ε ∧
          freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H_sol P).1 P = 0 ∧
          (P ≠ P₀ → H_sol P ≠ 0)) ∧
      ∃ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ ∧ P ≠ P₀ ∧ H_sol P ≠ 0 := by
  intro P₀
  obtain ⟨δ, hδ, H_sol, hH_cont, hH₀, hH_sol⟩ :=
    exists_pos_ball_freeSurface_solution hε hε_lt hΩ ha hR hP hσ hρ hρ_ne hF
  have hbranch : ∀ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ →
      (H_sol P).1 ∈ admissibleSurfaceSet ε ∧
        freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H_sol P).1 P = 0 ∧
        (P ≠ P₀ → H_sol P ≠ 0) := by
    intro P hP_norm
    obtain ⟨hadm, hzero⟩ := hH_sol P hP_norm
    refine ⟨hadm, hzero, fun hne hsub0 ↦ ?_⟩
    exact ne_zero_of_freeSurfaceFunctional_eq_zero_of_ne_undisturbedPressure
      hε_lt ha hR hρ hF hzero hne (congrArg Subtype.val hsub0)
  let P₁ : C(Set.Icc 0 ε, ℝ) := P₀ + ContinuousMap.const (Set.Icc 0 ε) (δ / 2)
  have hP₁_ne : P₁ ≠ P₀ := by
    intro heq
    have hval := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f ⟨0, left_mem_Icc.mpr hε.le⟩) heq
    simp only [P₁, ContinuousMap.add_apply, ContinuousMap.const_apply] at hval
    linarith
  have hP₁_norm : ‖P₁ - P₀‖ < δ := by
    have hsub : P₁ - P₀ = ContinuousMap.const (Set.Icc 0 ε) (δ / 2) := by
      ext θ; simp [P₁]
    rw [hsub]
    have hle : ‖ContinuousMap.const (Set.Icc 0 ε) (δ / 2)‖ ≤ δ / 2 := by
      refine (ContinuousMap.norm_le _ (by linarith)).2 fun θ ↦ ?_
      simp [Real.norm_eq_abs, abs_of_pos hδ]
    linarith
  exact ⟨δ, hδ, H_sol, hH_cont, hH₀, hbranch, P₁, hP₁_norm, hP₁_ne,
    (hbranch P₁ hP₁_norm).2.2 hP₁_ne⟩

/-! ### Section 4: Dimensional BVP Synthesis, Bootstrap Regularity, and Stratified Witness -/

private lemma exists_contDiff_two_extension_zeroJet {ε : ℝ} (hε : 0 < ε)
    {u : ContDiffIccMap 2 0 ε ℝ} (hu : u ∈ ContDiffIccMap.zeroJetSubspace 0 ε) :
    ∃ H_ext : ℝ → ℝ, ContDiff ℝ 2 H_ext ∧
      (∀ θ : Set.Icc 0 ε, H_ext θ.1 = u θ) ∧
      (∀ θ : Set.Icc 0 ε, deriv H_ext θ.1 = ContDiffIccMap.iteratedDerivCLM 1 u θ) ∧
      (∀ θ : Set.Icc 0 ε, deriv (deriv H_ext) θ.1 = ContDiffIccMap.iteratedDerivCLM 2 u θ) := by
  obtain ⟨hu0, hu1⟩ := (ContDiffIccMap.mem_zeroJetSubspace_iff hε.le).mp hu
  let J : Set ℝ := Set.Icc 0 ε
  let u_clamp : ℝ → ℝ := fun t ↦ u (Set.projIcc 0 ε hε.le t)
  have hu_cd : ContDiffOn ℝ 2 u_clamp J := u.contDiffOn_comp_projIcc hε.le
  let g₂ : ℝ → ℝ := fun t ↦ ContDiffIccMap.iteratedDerivCLM 2 u (Set.projIcc 0 ε hε.le t)
  have hg₂_cont : Continuous g₂ :=
    (ContDiffIccMap.iteratedDerivCLM 2 u).continuous.comp continuous_projIcc
  let g₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₂ s
  have hg₁_hasDeriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg₂_cont.intervalIntegrable 0 t)
      (hg₂_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg₂_cont.continuousAt
  have hg₁_diff : Differentiable ℝ g₁ := fun t ↦ (hg₁_hasDeriv t).differentiableAt
  have hg₁_cont : Continuous g₁ := hg₁_diff.continuous
  have hderiv_g₁ : deriv g₁ = g₂ := funext fun t ↦ (hg₁_hasDeriv t).deriv
  have hg₁_c1 : ContDiff ℝ 1 g₁ :=
    contDiff_one_iff_deriv.mpr ⟨hg₁_diff, hderiv_g₁ ▸ hg₂_cont⟩
  let H_ext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₁ s
  have hH_hasDeriv : ∀ t : ℝ, HasDerivAt H_ext (g₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 t)
      (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg₁_cont.continuousAt
  have hH_diff : Differentiable ℝ H_ext := fun t ↦ (hH_hasDeriv t).differentiableAt
  have hderiv_H : deriv H_ext = g₁ := funext fun t ↦ (hH_hasDeriv t).deriv
  have hH_c2 : ContDiff ℝ 2 H_ext := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hH_diff, by simp, hderiv_H ▸ hg₁_c1⟩
  have hw₁_eq : ∀ y : Set.Icc 0 ε,
      ContDiffIccMap.iteratedDerivCLM 1 u y = iteratedDerivWithin 1 u_clamp J y.1 := fun y ↦ by
    simpa [Fin.val_one] using
      u.iteratedDerivCLM_apply_eq_iteratedDerivWithin 1 (f := u_clamp) (fun z ↦ by simp [u_clamp]) y
  have hw₂_eq : ∀ y : Set.Icc 0 ε,
      ContDiffIccMap.iteratedDerivCLM 2 u y = iteratedDerivWithin 2 u_clamp J y.1 := fun y ↦ by
    simpa [Fin.val_two] using
      u.iteratedDerivCLM_apply_eq_iteratedDerivWithin 2 (f := u_clamp) (fun z ↦ by simp [u_clamp]) y
  have hg₁_eq : ∀ θ : Set.Icc 0 ε, g₁ θ.1 = ContDiffIccMap.iteratedDerivCLM 1 u θ := fun θ ↦ by
    have hsub : Set.Icc 0 θ.1 ⊆ J := fun s hs ↦ ⟨hs.1, hs.2.trans θ.2.2⟩
    have hw₁_cont : ContinuousOn (iteratedDerivWithin 1 u_clamp J) (Set.Icc 0 θ.1) :=
      (hu_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hε)).mono hsub
    have hw₂_int : IntervalIntegrable (iteratedDerivWithin 2 u_clamp J) volume 0 θ.1 :=
      ((hu_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hε)).mono
        (by rw [uIcc_of_le θ.2.1]; exact hsub)).intervalIntegrable
    have hw₁_deriv : ∀ s ∈ Set.Ioo 0 θ.1,
        HasDerivWithinAt (iteratedDerivWithin 1 u_clamp J)
          (iteratedDerivWithin 2 u_clamp J s) (Set.Ioi s) s := fun s hs ↦
      (hu_cd.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num)
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 θ.2.2))).hasDerivWithinAt
    have hint_congr : (∫ s in (0 : ℝ)..θ.1, g₂ s) =
        ∫ s in (0 : ℝ)..θ.1, iteratedDerivWithin 2 u_clamp J s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le θ.2.1] at hs
      simpa only [g₂, Set.projIcc_of_mem hε.le (hsub hs)] using hw₂_eq ⟨s, hsub hs⟩
    change (∫ s in (0 : ℝ)..θ.1, g₂ s) = _
    rw [hint_congr,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le θ.2.1 hw₁_cont hw₁_deriv hw₂_int,
      ← hw₁_eq θ, ← hw₁_eq ⟨0, ⟨le_rfl, hε.le⟩⟩, hu1, sub_zero]
  have hH_eq : ∀ θ : Set.Icc 0 ε, H_ext θ.1 = u θ := fun θ ↦ by
    have hsub : Set.Icc 0 θ.1 ⊆ J := fun s hs ↦ ⟨hs.1, hs.2.trans θ.2.2⟩
    have hw₀_cont : ContinuousOn (iteratedDerivWithin 0 u_clamp J) (Set.Icc 0 θ.1) :=
      (hu_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hε)).mono hsub
    have hw₁_int : IntervalIntegrable (iteratedDerivWithin 1 u_clamp J) volume 0 θ.1 :=
      ((hu_cd.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hε)).mono
        (by rw [uIcc_of_le θ.2.1]; exact hsub)).intervalIntegrable
    have hw₀_deriv : ∀ s ∈ Set.Ioo 0 θ.1,
        HasDerivWithinAt (iteratedDerivWithin 0 u_clamp J)
          (iteratedDerivWithin 1 u_clamp J s) (Set.Ioi s) s := fun s hs ↦
      (hu_cd.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num)
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 θ.2.2))).hasDerivWithinAt
    have hint_congr : (∫ s in (0 : ℝ)..θ.1, g₁ s) =
        ∫ s in (0 : ℝ)..θ.1, iteratedDerivWithin 1 u_clamp J s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le θ.2.1] at hs
      exact (hg₁_eq ⟨s, hsub hs⟩).trans (hw₁_eq ⟨s, hsub hs⟩)
    change (∫ s in (0 : ℝ)..θ.1, g₁ s) = _
    rw [hint_congr,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le θ.2.1 hw₀_cont hw₀_deriv hw₁_int]
    simp only [iteratedDerivWithin_zero, u_clamp, Set.projIcc_val,
      Set.projIcc_of_mem hε.le ⟨le_rfl, hε.le⟩, hu0, sub_zero]
  refine ⟨H_ext, hH_c2, hH_eq, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hderiv_H, hg₁_eq θ]
  · rw [hderiv_H, hderiv_g₁]
    simp [g₂, Set.projIcc_val]

/-- Full 3D dimensional capillary-gravity boundary-value synthesis: for every non-dimensional
surface pressure `P` in the metric perturbation ball around `P₀`, the dimensional free-surface
profile `h(θ) = R \mathcal{H}(θ)` extends to `C^2(ℝ)`, satisfies `h(0) = h'(0) = 0` and
`R + h(θ) > 0` on `[0, ε]`, and across the entire closed strip `θ ∈ [0, ε]` jointly satisfies the
3D rotating Euler equations, mass conservation, bed and surface kinematic boundary conditions, the
capillary dynamic boundary condition `SatisfiesDynamicBC`, and `SatisfiesBernoulliRelation`. -/
theorem exists_dimensional_capillary_stratified_flow_near_undisturbed
    {ε Ω g a p₀ R P_atm σ : ℝ} (hε : 0 < ε) (hε_lt : ε < Real.pi / 2)
    (hΩ : Ω ≠ 0) (ha : 0 < a) (hR : 0 < R) (hP : P_atm ≠ 0) (hσ : σ ≠ 0)
    {ρ : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hρ_ne : ∀ r' > 0, ∀ θ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r' θ' ≠ 0)
    (hF : ContinuousOn F (Set.Ioi 0)) (d_bed : ℝ → ℝ) :
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    ∃ δ > 0, ∀ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ →
      ∃ h : ℝ → ℝ,
        ContDiff ℝ 2 h ∧
        h 0 = 0 ∧ deriv h 0 = 0 ∧ derivWithin h (Set.Icc 0 ε) 0 = 0 ∧
        (∀ θ ∈ Set.Icc 0 ε, 0 < R + h θ) ∧
        ∀ θ ∈ Set.Icc 0 ε, ∀ t z : ℝ,
          SatisfiesUnsteadyEuler Ω g (fun _ r' θ' _ ↦ ρ r' θ') 0 0
            (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ')
            (fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ') t (R + h θ) θ z ∧
          SatisfiesMassConservation (fun _ r' θ' _ ↦ ρ r' θ') 0 0
            (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') t (R + h θ) θ z ∧
          SatisfiesBottomKinematicBC 0 0
            (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') (fun θ' _ ↦ d_bed θ') t θ z ∧
          SatisfiesSurfaceKinematicBC R 0 0
            (fun _ r' θ' _ ↦ azimuthalVelocity Ω g ρ F r' θ') (fun _ θ' _ ↦ h θ') t θ z ∧
          SatisfiesDynamicBC R σ
            (fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ')
            (fun θ' _ ↦ dimPressure P_atm (fun η ↦ P (Set.projIcc 0 ε hε.le η)) θ')
            (fun θ' _ ↦ h θ') t θ z ∧
          SatisfiesBernoulliRelation g a p₀ R σ ρ F h
            (dimPressure P_atm (fun η ↦ P (Set.projIcc 0 ε hε.le η))) θ := by
  intro P₀
  obtain ⟨δ, hδ, H_sol, -, -, hsol⟩ :=
    exists_pos_ball_freeSurface_solution hε hε_lt hΩ ha hR hP hσ hρ hρ_ne hF
  refine ⟨δ, hδ, fun P hP_norm ↦ ?_⟩
  obtain ⟨hH_adm, hF_zero⟩ := hsol P hP_norm
  let u := (H_sol P).1
  obtain ⟨H_ext, hH_c2, hH_eq, hd1_eq, hd2_eq⟩ :=
    exists_contDiff_two_extension_zeroJet hε (H_sol P).2
  let h : ℝ → ℝ := dimHeight R H_ext
  have hh_def : h = fun η ↦ R * H_ext η := funext (dimHeight_apply R H_ext)
  have hh_c2 : ContDiff ℝ 2 h := hh_def ▸ contDiff_const.mul hH_c2
  obtain ⟨hu0, hu1⟩ := (ContDiffIccMap.mem_zeroJetSubspace_iff hε.le).mp (H_sol P).2
  have hh0 : h 0 = 0 := by
    have hH0 : H_ext 0 = 0 := (hH_eq ⟨0, ⟨le_rfl, hε.le⟩⟩).trans hu0
    rw [show h 0 = R * H_ext 0 from dimHeight_apply R H_ext 0, hH0, mul_zero]
  have hdh0 : deriv h 0 = 0 := by
    have hdH0 : deriv H_ext 0 = 0 := (hd1_eq ⟨0, ⟨le_rfl, hε.le⟩⟩).trans hu1
    rw [hh_def, deriv_const_mul R (hH_c2.differentiable (by norm_num) 0), hdH0, mul_zero]
  have hdhw0 : derivWithin h (Set.Icc 0 ε) 0 = 0 := by
    rw [((hh_c2.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hε 0 ⟨le_rfl, hε.le⟩), hdh0]
  have hrad_pos : ∀ θ ∈ Set.Icc 0 ε, 0 < R + h θ := fun θ hθ ↦ by
    have hadm := (mem_admissibleSurfaceSet_iff.mp hH_adm) ⟨θ, hθ⟩
    have hHθ : H_ext θ = u ⟨θ, hθ⟩ := hH_eq ⟨θ, hθ⟩
    have heq : R + h θ = R * (1 + u ⟨θ, hθ⟩) := by
      rw [show h θ = R * H_ext θ from dimHeight_apply R H_ext θ, hHθ]
      ring
    rw [heq]
    exact mul_pos hR hadm
  refine ⟨h, hh_c2, hh0, hdh0, hdhw0, hrad_pos, fun θ hθ t z ↦ ?_⟩
  have hθ_strip : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hε_lt⟩
  have hr_pos : 0 < R + h θ := hrad_pos θ hθ
  obtain ⟨hE, hM, hB, hS⟩ := satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure
    (p₀ := p₀) hΩ ha hρ hρ_ne hF d_bed R h t z hr_pos hθ_strip
  have hdH_diff : DifferentiableAt ℝ (deriv H_ext) θ := hH_c2.differentiable_deriv_two θ
  have hdh_diff : DifferentiableAt ℝ (deriv h) θ := hh_c2.differentiable_deriv_two θ
  have hHθ : H_ext θ = u ⟨θ, hθ⟩ := hH_eq ⟨θ, hθ⟩
  have hd1θ : deriv H_ext θ = ContDiffIccMap.iteratedDerivCLM 1 u ⟨θ, hθ⟩ := hd1_eq ⟨θ, hθ⟩
  have hd2θ : deriv (deriv H_ext) θ = ContDiffIccMap.iteratedDerivCLM 2 u ⟨θ, hθ⟩ := hd2_eq ⟨θ, hθ⟩
  have hbernoulli : SatisfiesBernoulliRelation g a p₀ R σ ρ F h
      (dimPressure P_atm (fun η ↦ P (Set.projIcc 0 ε hε.le η))) θ := by
    rw [satisfiesBernoulliRelation_dim_iff_nondim hR hP
      (by simpa [hHθ] using (mem_admissibleSurfaceSet_iff.mp hH_adm) ⟨θ, hθ⟩) hdH_diff]
    have hpt := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f ⟨θ, hθ⟩) hF_zero
    rw [freeSurfaceFunctional_apply hε_lt ha hR hρ hF hH_adm P ⟨θ, hθ⟩,
      capillaryCurvatureOp_apply hH_adm ⟨θ, hθ⟩, ContinuousMap.zero_apply] at hpt
    simp only [Set.projIcc_of_mem hε.le hθ, hHθ, hd1θ, hd2θ] at hpt ⊢
    linarith
  have hdyn : SatisfiesDynamicBC R σ
      (fun _ r' θ' _ ↦ azimuthalPressure g a p₀ ρ F r' θ')
      (fun θ' _ ↦ dimPressure P_atm (fun η ↦ P (Set.projIcc 0 ε hε.le η)) θ')
      (fun θ' _ ↦ h θ') t θ z :=
    (satisfiesDynamicBC_azimuthalPressure_iff_bernoulli hr_pos hdh_diff).mpr hbernoulli
  exact ⟨hE, hM, hB, hS, hdyn, hbernoulli⟩

private lemma contDiffOn_stratifiedH_order {k : ℕ} (g : ℝ) {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    ContDiffOn ℝ (k : ℕ∞ω) (Function.uncurry (stratifiedH g ρ))
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  let U := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hdρ : ContDiffOn ℝ (k : ℕ∞ω) (fun q : ℝ × ℝ ↦ deriv (ρ q.1) q.2) U := by
    have hf : ContDiffOn ℝ (k : ℕ∞ω) (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ρ) q (0, 1)) U :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
        (hρ.fderiv_of_isOpen hU (by norm_cast)))
    refine hf.congr fun q hq ↦ ?_
    have h1 : ContDiffOn ℝ 1 (Function.uncurry ρ) U := hρ.of_le (by norm_cast; omega)
    have hF_at : HasFDerivAt (Function.uncurry ρ)
        (fderiv ℝ (Function.uncurry ρ) (q.1, q.2)) (q.1, q.2) :=
      ((h1.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    have hd : HasDerivAt (ρ q.1) (fderiv ℝ (Function.uncurry ρ) q (0, 1)) q.2 :=
      hF_at.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    exact hd.deriv
  let S := U ×ˢ ([[(0 : ℝ), 1]] : Set ℝ)
  have hθ_map : ContDiffOn ℝ (k : ℕ∞ω) (fun p : (ℝ × ℝ) × ℝ ↦ charTime p.1.2 * p.2) S :=
    ((contDiffOn_charTime (n := (k : ℕ∞ω))).comp
      (contDiff_snd.comp contDiff_fst).contDiffOn
        fun (p : (ℝ × ℝ) × ℝ) (hp : p ∈ S) ↦ hp.1.2).mul contDiff_snd.contDiffOn
  have harg : ContDiffOn ℝ (k : ℕ∞ω)
      (fun p : (ℝ × ℝ) × ℝ ↦
        (p.1.1 * Real.cosh (charTime p.1.2 * p.2), charTheta (charTime p.1.2 * p.2))) S :=
    ((contDiff_fst.comp contDiff_fst).contDiffOn.mul
      (Real.contDiff_cosh.comp_contDiffOn hθ_map)).prodMk
      ((contDiff_charTheta (n := (k : ℕ∞ω))).comp_contDiffOn hθ_map)
  have hint_body : ContDiffOn ℝ (k : ℕ∞ω)
      (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) ↦
        g * deriv (ρ (q.1 * Real.cosh (charTime q.2 * t))) (charTheta (charTime q.2 * t))) S :=
    contDiffOn_const.mul (hdρ.comp harg fun p hp ↦
      ⟨mul_pos hp.1.1 (Real.cosh_pos _), charTheta_mem_Ioo _⟩)
  have hint := hint_body.parametric_intervalIntegral (μ := volume) hU
  have hscale : ContDiffOn ℝ (k : ℕ∞ω) (fun q : ℝ × ℝ ↦ charTime q.2) U :=
    (contDiffOn_charTime (n := (k : ℕ∞ω))).comp contDiff_snd.contDiffOn
      fun (q : ℝ × ℝ) (hq : q ∈ U) ↦ hq.2
  refine (hscale.mul hint).congr fun q _ ↦ ?_
  rw [Function.uncurry_apply_pair, stratifiedH_def]
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun s ↦ g * deriv (ρ (q.1 * Real.cosh s)) (charTheta s)) (charTime q.2) 0
  simpa only [smul_eq_mul, add_zero, mul_zero, mul_one] using hsub.symm

private lemma contDiffOn_intervalIntegral_order {k : ℕ} {U : Set (ℝ × ℝ)} {W : Set ℝ}
    (hU : IsOpen U) (hW : Convex ℝ W) {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ (k : ℕ∞ω) u₁ U) (hu₂ : ContDiffOn ℝ (k : ℕ∞ω) u₂ U)
    (hu₁W : ∀ q ∈ U, u₁ q ∈ W) (hu₂W : ∀ q ∈ U, u₂ q ∈ W)
    {Ψ : (ℝ × ℝ) → ℝ → ℝ} (hΨ : ContDiffOn ℝ (k : ℕ∞ω) (Function.uncurry Ψ) (U ×ˢ W)) :
    ContDiffOn ℝ (k : ℕ∞ω) (fun q ↦ ∫ y in u₁ q..u₂ q, Ψ q y) U := by
  let S := U ×ˢ ([[(0 : ℝ), 1]] : Set ℝ)
  have hfst : ContDiffOn ℝ (k : ℕ∞ω) (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) S :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ (k : ℕ∞ω) (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) S :=
    contDiff_snd.contDiffOn
  have hlin : ContDiffOn ℝ (k : ℕ∞ω) (fun p : (ℝ × ℝ) × ℝ ↦ (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) S :=
    (((hu₂.sub hu₁).comp hfst fun _ hp ↦ hp.1).mul hsnd).add (hu₁.comp hfst fun _ hp ↦ hp.1)
  have hmem : ∀ p ∈ S, (p.1, (u₂ p.1 - u₁ p.1) * p.2 + u₁ p.1) ∈ U ×ˢ W := by
    rintro ⟨q, t⟩ ⟨hq, ht0⟩
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht0
    refine ⟨hq, ?_⟩
    have hcomb : (1 - t) * u₁ q + t * u₂ q ∈ W := by
      simpa [smul_eq_mul] using
        hW (hu₁W q hq) (hu₂W q hq) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hcomb using 1
    ring
  have hK : ContDiffOn ℝ (k : ℕ∞ω)
      (Function.uncurry fun (q : ℝ × ℝ) (t : ℝ) ↦ Ψ q ((u₂ q - u₁ q) * t + u₁ q)) S :=
    hΨ.comp (hfst.prodMk hlin) hmem
  refine ((hu₂.sub hu₁).mul (hK.parametric_intervalIntegral (μ := volume) hU)).congr fun q _ ↦ ?_
  simp [sub_add_cancel]

/-- **Bootstrap higher regularity of the capillary free surface**: if `ρ` is `C^{k + 1}`, `F` is
`C^k`, and the surface pressure `P` extends to a `C^k` function on `[0, ε]` (`k : ℕ`), then every
admissible solution `H ∈ C^2[0, ε]` of `freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P = 0`
(with `0 < ε < π / 2`, `0 < a`, `0 < R`, `P_atm ≠ 0`, `σ ≠ 0`) is of class `C^{k + 2}` on
`[0, ε]`. -/
theorem contDiffOn_add_two_of_freeSurfaceFunctional_eq_zero {k : ℕ}
    {ε g a p₀ R P_atm σ : ℝ} (hε : 0 < ε) (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) (hP_atm : P_atm ≠ 0) (hσ : σ ≠ 0)
    {ρ : ℝ → ℝ → ℝ} {F P_ext : ℝ → ℝ}
    (hρ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContDiffOn ℝ (k : ℕ∞ω) F (Set.Ioi 0))
    (hP_ext : ContDiffOn ℝ (k : ℕ∞ω) P_ext (Set.Icc 0 ε))
    {H : ContDiffIccMap 2 0 ε ℝ} (hH : H ∈ admissibleSurfaceSet ε)
    {P : C(Set.Icc 0 ε, ℝ)} (hP_eq : ∀ θ : Set.Icc 0 ε, P θ = P_ext θ.1)
    (hsol : freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P = 0) :
    ContDiffOn ℝ ((k + 2 : ℕ) : ℕ∞ω) (fun θ ↦ H (Set.projIcc 0 ε hε.le θ)) (Set.Icc 0 ε) := by
  let J := Set.Icc (0 : ℝ) ε
  let u : ℝ → ℝ := fun θ ↦ H (Set.projIcc 0 ε hε.le θ)
  have hρ1 : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hρ.of_le (by norm_cast; omega)
  have hF0 : ContinuousOn F (Set.Ioi 0) := hF.continuousOn
  let V := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let W := V ×ˢ Set.Ioi (-1 : ℝ)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioi
  have hH_strat : ContDiffOn ℝ (k : ℕ∞ω) (Function.uncurry (stratifiedH g ρ))
      (Set.Ioi 0 ×ˢ V) := contDiffOn_stratifiedH_order g hρ
  have hI₁ : ContDiffOn ℝ (k : ℕ∞ω)
      (fun q : ℝ × ℝ ↦ ∫ ξ in a..((1 + q.2) * R), ρ ξ q.1) W := by
    have hΨ : ContDiffOn ℝ (k : ℕ∞ω)
        (Function.uncurry fun (q : ℝ × ℝ) (ξ : ℝ) ↦ ρ ξ q.1) (W ×ˢ Set.Ioi 0) :=
      (hρ.of_le (by norm_cast; omega)).comp
        (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)).contDiffOn
        fun _ hp ↦ ⟨hp.2, hp.1.1⟩
    exact contDiffOn_intervalIntegral_order hW_open (convex_Ioi 0) contDiffOn_const
      ((contDiffOn_const.add contDiff_snd.contDiffOn).mul contDiffOn_const)
      (fun _ _ ↦ ha) (fun q hq ↦ mul_pos (by linarith [Set.mem_Ioi.mp hq.2]) hR) hΨ
  have hI₂ : ContDiffOn ℝ (k : ℕ∞ω)
      (fun q : ℝ × ℝ ↦ ∫ y in (a * Real.cos q.1)..((1 + q.2) * R * Real.cos q.1),
        (F y / y + stratifiedH g ρ y q.1)) W := by
    have hsnd_W : ContDiffOn ℝ (k : ℕ∞ω) (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) (W ×ˢ Set.Ioi 0) :=
      contDiff_snd.contDiffOn
    have hθ_W : ContDiffOn ℝ (k : ℕ∞ω) (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) (W ×ˢ Set.Ioi 0) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hΨ : ContDiffOn ℝ (k : ℕ∞ω)
        (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦ F y / y + stratifiedH g ρ y q.1)
        (W ×ˢ Set.Ioi 0) :=
      ((hF.comp hsnd_W fun _ hp ↦ hp.2).div hsnd_W fun _ hp ↦ hp.2.ne').add
        (hH_strat.comp (hsnd_W.prodMk hθ_W) fun _ hp ↦ ⟨hp.2, hp.1.1⟩)
    exact contDiffOn_intervalIntegral_order hW_open (convex_Ioi 0)
      (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn contDiff_fst.contDiffOn))
      (((contDiffOn_const.add contDiff_snd.contDiffOn).mul contDiffOn_const).mul
        (Real.contDiff_cos.comp_contDiffOn contDiff_fst.contDiffOn))
      (fun q hq ↦ mul_pos ha (Real.cos_pos_of_mem_Ioo hq.1))
      (fun q hq ↦ mul_pos (mul_pos (by linarith [Set.mem_Ioi.mp hq.2]) hR)
        (Real.cos_pos_of_mem_Ioo hq.1)) hΨ
  have hC_smooth : ContDiffOn ℝ (k : ℕ∞ω) (pressureConst g a p₀ ρ F) V := by
    have hcos_V : ContDiffOn ℝ (k : ℕ∞ω) Real.cos V := Real.contDiff_cos.contDiffOn
    have hsin_V : ContDiffOn ℝ (k : ℕ∞ω) Real.sin V := Real.contDiff_sin.contDiffOn
    have htan_V : ContDiffOn ℝ (k : ℕ∞ω) Real.tan V :=
      (hsin_V.div hcos_V fun ξ hξ ↦ (Real.cos_pos_of_mem_Ioo hξ).ne').congr
        fun ξ _ ↦ Real.tan_eq_sin_div_cos ξ
    have hacos : ContDiffOn ℝ (k : ℕ∞ω) (fun ξ ↦ a * Real.cos ξ) V :=
      contDiffOn_const.mul hcos_V
    have hbody : ContDiffOn ℝ (k : ℕ∞ω)
        (fun ξ ↦ -Real.tan ξ * F (a * Real.cos ξ) -
          a * Real.sin ξ * stratifiedH g ρ (a * Real.cos ξ) ξ) V :=
      (htan_V.neg.mul (hF.comp hacos fun ξ hξ ↦ mul_pos ha (Real.cos_pos_of_mem_Ioo hξ))).sub
        ((contDiffOn_const.mul hsin_V).mul
          (hH_strat.comp (hacos.prodMk contDiffOn_id)
            fun ξ hξ ↦ ⟨mul_pos ha (Real.cos_pos_of_mem_Ioo hξ), hξ⟩))
    have hV_ud : UniqueDiffOn ℝ V := isOpen_Ioo.uniqueDiffOn
    have hc1_C : ContDiffOn ℝ 1 (pressureConst g a p₀ ρ F) V := by
      rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_derivWithin hV_ud]
      refine ⟨fun ξ hξ ↦ (hasDerivAt_pressureConst g p₀ ha hρ1 hF0 hξ)
          |>.differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr (hbody.continuousOn.congr fun ξ hξ ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioo hξ,
          (hasDerivAt_pressureConst g p₀ ha hρ1 hF0 hξ).deriv])
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact hc1_C.of_le zero_le_one
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hV_ud]
      refine ⟨fun ξ hξ ↦ (hasDerivAt_pressureConst g p₀ ha hρ1 hF0 hξ)
          |>.differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (hbody.of_le (by norm_cast; omega)).congr fun ξ hξ ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioo hξ,
          (hasDerivAt_pressureConst g p₀ ha hρ1 hF0 hξ).deriv]
  have hu_iso : ∀ θ ∈ J,
      iteratedDerivWithin 2 u J θ =
        ((1 + u θ) ^ 2 + 2 * derivWithin u J θ ^ 2) / (1 + u θ) -
        ((R * P_atm / σ) * (((1 + u θ) ^ 2 + derivWithin u J θ ^ 2) ^ (3 / 2 : ℝ) / (1 + u θ))) *
          (-(g / P_atm) * (∫ ξ in a..((1 + u θ) * R), ρ ξ θ) +
            (1 / P_atm) *
              (∫ y in (a * Real.cos θ)..((1 + u θ) * R * Real.cos θ),
                (F y / y + stratifiedH g ρ y θ)) +
            pressureConst g a p₀ ρ F θ / P_atm - P_ext θ) := by
    intro θ hθ
    have hpt := congrArg (fun f : C(Set.Icc 0 ε, ℝ) ↦ f ⟨θ, hθ⟩) hsol
    rw [freeSurfaceFunctional_apply hε_lt ha hR hρ1 hF0 hH P ⟨θ, hθ⟩,
      capillaryCurvatureOp_apply hH ⟨θ, hθ⟩, ContinuousMap.zero_apply, hP_eq ⟨θ, hθ⟩] at hpt
    have hd1 : ContDiffIccMap.iteratedDerivCLM 1 H ⟨θ, hθ⟩ = derivWithin u J θ := by
      rw [H.iteratedDerivCLM_apply_eq_iteratedDerivWithin 1 (f := u) (fun y ↦ by simp [u]) ⟨θ, hθ⟩,
        Fin.val_one, iteratedDerivWithin_one]
    have hd2 : ContDiffIccMap.iteratedDerivCLM 2 H ⟨θ, hθ⟩ = iteratedDerivWithin 2 u J θ := by
      rw [H.iteratedDerivCLM_apply_eq_iteratedDerivWithin 2 (f := u) (fun y ↦ by simp [u]) ⟨θ, hθ⟩,
        Fin.val_two]
    have hu_val : H ⟨θ, hθ⟩ = u θ := by simp [u, Set.projIcc_of_mem hε.le hθ]
    rw [hd1, hd2, hu_val, capillaryJetExpr_def] at hpt
    dsimp only at hpt
    have h1u_pos : 0 < 1 + u θ := by
      simpa [hu_val] using (mem_admissibleSurfaceSet_iff.mp hH) ⟨θ, hθ⟩
    have h1u_ne : 1 + u θ ≠ 0 := h1u_pos.ne'
    have hden_pos : 0 < (1 + u θ) ^ 2 + derivWithin u J θ ^ 2 := by positivity
    have hpow_ne : ((1 + u θ) ^ 2 + derivWithin u J θ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hden_pos _).ne'
    have hR_ne : R ≠ 0 := hR.ne'
    set Q := -(g / P_atm) * (∫ ξ in a..((1 + u θ) * R), ρ ξ θ) +
        (1 / P_atm) *
          (∫ y in (a * Real.cos θ)..((1 + u θ) * R * Real.cos θ),
            (F y / y + stratifiedH g ρ y θ)) +
        pressureConst g a p₀ ρ F θ / P_atm - P_ext θ
    set D := ((1 + u θ) ^ 2 + derivWithin u J θ ^ 2) ^ (3 / 2 : ℝ)
    set u1 := derivWithin u J θ
    set u2 := iteratedDerivWithin 2 u J θ
    have hD_ne : D ≠ 0 := hpow_ne
    have hpt' : Q - (σ / (R * P_atm)) *
        (((1 + u θ) ^ 2 + 2 * u1 ^ 2) / D - ((1 + u θ) * u2) / D) = 0 := by
      dsimp only [Q, D, u1, u2]
      linarith [hpt]
    field_simp at hpt' ⊢
    linarith
  have hstep : ∀ m ≤ k, ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) u J := by
    intro m
    induction m with
    | zero =>
      intro _
      exact H.contDiffOn_comp_projIcc hε.le
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hu_prev : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) u J := ih hm_le
      let r : ℕ∞ω := ((m + 1 : ℕ) : ℕ∞ω)
      have hr_le_k : r ≤ (k : ℕ∞ω) := by dsimp [r]; norm_cast
      have hu_r : ContDiffOn ℝ r u J := hu_prev.of_le (by dsimp [r]; norm_cast; omega)
      have hdu_r : ContDiffOn ℝ r (derivWithin u J) J :=
        hu_prev.derivWithin (uniqueDiffOn_Icc hε) (by dsimp [r]; norm_cast)
      have h1u_pos : ∀ θ ∈ J, 0 < 1 + u θ := fun θ hθ ↦ by
        simpa [u, Set.projIcc_of_mem hε.le hθ] using (mem_admissibleSurfaceSet_iff.mp hH) ⟨θ, hθ⟩
      have h1u_r : ContDiffOn ℝ r (fun θ ↦ 1 + u θ) J := contDiffOn_const.add hu_r
      have hbase_r : ContDiffOn ℝ r (fun θ ↦ (1 + u θ) ^ 2 + derivWithin u J θ ^ 2) J :=
        (h1u_r.pow 2).add (hdu_r.pow 2)
      have hpow_r : ContDiffOn ℝ r
          (fun θ ↦ ((1 + u θ) ^ 2 + derivWithin u J θ ^ 2) ^ (3 / 2 : ℝ)) J :=
        hbase_r.rpow_const_of_ne fun θ hθ ↦ by have := h1u_pos θ hθ; positivity
      have hW_mem : ∀ θ ∈ J, (θ, u θ) ∈ W := fun θ hθ ↦
        ⟨⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hε_lt⟩,
          by rw [Set.mem_Ioi]; linarith [h1u_pos θ hθ]⟩
      have hJ_V : ∀ θ ∈ J, θ ∈ V := fun θ hθ ↦ (hW_mem θ hθ).1
      have hQ_r : ContDiffOn ℝ r
          (fun θ ↦ -(g / P_atm) * (∫ ξ in a..((1 + u θ) * R), ρ ξ θ) +
            (1 / P_atm) *
              (∫ y in (a * Real.cos θ)..((1 + u θ) * R * Real.cos θ),
                (F y / y + stratifiedH g ρ y θ)) +
            pressureConst g a p₀ ρ F θ / P_atm - P_ext θ) J :=
        (((contDiffOn_const.mul ((hI₁.of_le hr_le_k).comp
            (contDiffOn_id.prodMk hu_r) hW_mem)).add
          (contDiffOn_const.mul ((hI₂.of_le hr_le_k).comp
            (contDiffOn_id.prodMk hu_r) hW_mem))).add
          (((hC_smooth.of_le hr_le_k).comp contDiffOn_id hJ_V).div_const P_atm)).sub
          (hP_ext.of_le hr_le_k)
      have hd2_r : ContDiffOn ℝ r (iteratedDerivWithin 2 u J) J :=
        (((h1u_r.pow 2).add (contDiffOn_const.mul (hdu_r.pow 2))).div h1u_r
          (fun θ hθ ↦ (h1u_pos θ hθ).ne') |>.sub
          ((contDiffOn_const.mul (hpow_r.div h1u_r fun θ hθ ↦ (h1u_pos θ hθ).ne')).mul
            hQ_r)).congr fun θ hθ ↦ hu_iso θ hθ
      have hdu_succ : ContDiffOn ℝ (r + 1) (derivWithin u J) J := by
        rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hε)]
        refine ⟨hdu_r.differentiableOn (by dsimp [r]; norm_cast), by simp [r], ?_⟩
        refine hd2_r.congr fun θ _ ↦ ?_
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [show ((m + 1 + 2 : ℕ) : ℕ∞ω) = (r + 1) + 1 by dsimp [r]; norm_cast,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hε)]
      exact ⟨hu_prev.differentiableOn (by norm_cast), by simp [r], hdu_succ⟩
  exact hstep k le_rfl

/-- **Smooth (`C^∞`) regularity of the capillary free surface**: when `ρ`, `F`, and the surface
pressure extension `P_ext` are smooth (`ContDiffOn ℝ ∞`), every admissible `C^2[0, ε]` solution
`H` of `freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P = 0` is `C^∞` on `[0, ε]`. -/
theorem contDiffOn_infty_of_freeSurfaceFunctional_eq_zero
    {ε g a p₀ R P_atm σ : ℝ} (hε : 0 < ε) (hε_lt : ε < Real.pi / 2)
    (ha : 0 < a) (hR : 0 < R) (hP_atm : P_atm ≠ 0) (hσ : σ ≠ 0)
    {ρ : ℝ → ℝ → ℝ} {F P_ext : ℝ → ℝ}
    (hρ : ContDiffOn ℝ ∞ (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hP_ext : ContDiffOn ℝ ∞ P_ext (Set.Icc 0 ε))
    {H : ContDiffIccMap 2 0 ε ℝ} (hH : H ∈ admissibleSurfaceSet ε)
    {P : C(Set.Icc 0 ε, ℝ)} (hP_eq : ∀ θ : Set.Icc 0 ε, P θ = P_ext θ.1)
    (hsol : freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F H P = 0) :
    ContDiffOn ℝ ∞ (fun θ ↦ H (Set.projIcc 0 ε hε.le θ)) (Set.Icc 0 ε) := by
  rw [contDiffOn_infty]
  intro m
  exact (contDiffOn_add_two_of_freeSurfaceFunctional_eq_zero hε hε_lt ha hR hP_atm hσ
    (hρ.of_le (WithTop.coe_le_coe.mpr le_top)) (hF.of_le (WithTop.coe_le_coe.mpr le_top))
    (hP_ext.of_le (WithTop.coe_le_coe.mpr le_top)) hH hP_eq hsol).of_le
    (by exact_mod_cast Nat.le_add_right m 2)

/-- Concrete intended-domain joint non-vacuity witness: on the genuine stratified equatorial flow
`ρ(r, θ) = 1 + r \sin^2 θ`, `F(y) = y^2` with `Ω = 1, g = 10, a = 1, p₀ = 100, R = 2, P_atm = 1,
σ = 1, ε = 1 / 4`, all linearized-isomorphism and free-surface existence hypotheses hold
simultaneously with nonvanishing polar density gradient `∂_θ ρ ≠ 0` on `(0, ε)`, producing an open
perturbation ball around `P₀` of unique `C^2` capillary free-surface profiles. -/
theorem exists_stratified_capillary_freeSurface_solution :
    let ε : ℝ := 1 / 4
    let Ω : ℝ := 1
    let g : ℝ := 10
    let a : ℝ := 1
    let p₀ : ℝ := 100
    let R : ℝ := 2
    let P_atm : ℝ := 1
    let σ : ℝ := 1
    let ρ : ℝ → ℝ → ℝ := fun r θ ↦ 1 + r * Real.sin θ ^ 2
    let F : ℝ → ℝ := fun y ↦ y ^ 2
    let P₀ := undisturbedPressure ε g a p₀ R P_atm σ ρ F
    0 < ε ∧ ε < Real.pi / 2 ∧ Ω ≠ 0 ∧ 0 < a ∧ 0 < R ∧ P_atm ≠ 0 ∧ σ ≠ 0 ∧
      ContDiffOn ℝ ⊤ (Function.uncurry ρ)
        (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < ρ r θ) ∧
      (∃ θ ∈ Set.Ioo 0 ε, deriv (ρ R) θ ≠ 0) ∧
      Function.Bijective (dFreeSurfaceZeroJetCLM ε g R P_atm σ ρ F) ∧
      ∃ δ > 0, ∃ H_sol : C(Set.Icc 0 ε, ℝ) → ContDiffIccMap.zeroJetSubspace 0 ε,
        ContinuousOn H_sol (Metric.ball P₀ δ) ∧ H_sol P₀ = 0 ∧
        ∀ P : C(Set.Icc 0 ε, ℝ), ‖P - P₀‖ < δ →
          (H_sol P).1 ∈ admissibleSurfaceSet ε ∧
            freeSurfaceFunctional ε g a p₀ R P_atm σ ρ F (H_sol P).1 P = 0 := by
  intro ε Ω g a p₀ R P_atm σ ρ F P₀
  have hε : 0 < ε := by norm_num [ε]
  have hε_lt : ε < Real.pi / 2 := by
    have := Real.two_le_pi; dsimp [ε]; linarith
  have hΩ : Ω ≠ 0 := by norm_num [Ω]
  have ha : 0 < a := by norm_num [a]
  have hR : 0 < R := by norm_num [R]
  have hP : P_atm ≠ 0 := by norm_num [P_atm]
  have hσ : σ ≠ 0 := by norm_num [σ]
  have hρ_top : ContDiffOn ℝ ⊤ (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    contDiffOn_const.add
      (contDiffOn_fst.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2).contDiffOn)
  have hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ)
      (Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := hρ_top.of_le le_top
  have hρ_pos : ∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < ρ r θ :=
    fun r hr θ _ ↦ by dsimp [ρ]; positivity
  have hρ_ne : ∀ r > 0, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ρ r θ ≠ 0 :=
    fun r hr θ hθ ↦ (hρ_pos r hr θ hθ).ne'
  have hF : ContinuousOn F (Set.Ioi 0) := (continuous_pow 2).continuousOn
  have hgrad : ∃ θ ∈ Set.Ioo 0 ε, deriv (ρ R) θ ≠ 0 := by
    refine ⟨1 / 8, ⟨by norm_num, by norm_num [ε]⟩, ?_⟩
    have hd : HasDerivAt (ρ R) (2 * R * Real.sin (1 / 8) * Real.cos (1 / 8)) (1 / 8) :=
      ((((Real.hasDerivAt_sin (1 / 8)).fun_pow 2).const_mul R).const_add 1).congr_deriv (by ring)
    rw [hd.deriv]
    have hsin : 0 < Real.sin (1 / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by have := Real.two_le_pi; linarith)
    have hcos : 0 < Real.cos (1 / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by have := Real.two_le_pi; linarith,
        by have := Real.two_le_pi; linarith⟩
    have : 0 < 2 * R * Real.sin (1 / 8) * Real.cos (1 / 8) := by
      dsimp [R]; positivity
    exact this.ne'
  exact ⟨hε, hε_lt, hΩ, ha, hR, hP, hσ, hρ_top, hρ_pos, hgrad,
    dFreeSurfaceZeroJetCLM_bijective hε hε_lt hΩ hR hP hσ hρ_c1 hρ_ne hF,
    exists_pos_ball_freeSurface_solution hε hε_lt hΩ ha hR hP hσ hρ_c1 hρ_ne hF⟩

end Papers.arxiv_2506_08016
