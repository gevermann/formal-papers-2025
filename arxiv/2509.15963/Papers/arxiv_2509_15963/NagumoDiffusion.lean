module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Kavousanakis, Gianluca Fabiani,
   Anastasia Georgiou, Constantinos Siettos, Panagiotis Kevrekidis, Ioannis Kevrekidis, "Going
   with the Flow: Solving for Symmetry-Driven PDE dynamics with Physics-informed Neural
   Networks", arXiv:2509.15963 (arXiv:2509.15963v1), https://arxiv.org/abs/2509.15963v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_15963.DaeCollocation
public import Papers.arxiv_2509_15963.SymmetryReduction

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Case Studies 1 and 2: Nagumo Traveling Waves and 1D/2D Self-Similar Diffusion

This module formalizes Sections 5.1 and 5.2 of Kavousanakis, Fabiani, Georgiou, Siettos,
Kevrekidis, and Kevrekidis, *"Going with the Flow: Solving for Symmetry-Driven PDE dynamics with
Physics-informed Neural Networks"* (`arXiv:2509.15963v1`), proved under standard Lean axioms.

1. **Case Study 1 — Traveling Wave in the Nagumo PDE (Section 5.1)**:
   translation equivariance of `nagumoOp`, exact analytical traveling front `nagumoFrontProfile`
   and speed `nagumoWaveSpeed`, co-moving frame equivalence `nagumo_comoving_iff` (with repaired
   `+ (dc/dt) ∂_y w` sign) and opposite-shift equivalence `nagumo_comoving_plus_shift_iff`,
   sign counterexample `erratum_nagumo_comoving_sign_counterexample`, ramp initial/template
   profile `nagumoRampIC` with Neumann boundary behavior, template variational condition, and
   `Real.tanh` network architectures `nagumoFieldArch` and `nagumoSpeedArch`.
2. **Case Study 2a — 1D Self-Similar Diffusion (Section 5.2.1)**:
   `(-2, 1)` scale-shift equivariance of `diffusion1DOp`, rescaled PDE equivalence
   `diffusion1D_rescaled_iff`, Gaussian template `diffusion1DTemplate` and smoothed double-step
   initial profile `diffusion1DInitial`, template-functional typo counterexample
   `erratum_diffusion1D_template_functional_counterexample`, steady-rate temporal scaling
   `diffusion_steady_rates_scaling`, stationary Gaussian characterization
   `diffusion1D_stationary_gaussian_iff`, amplitude-exponent sign counterexample
   `erratum_diffusion_amplitude_exponent_sign_counterexample` on the 1D heat kernel, and
   `Real.tanh` network architectures `diffusion1DFieldArch` and `diffusion1DRateArch`.
3. **Case Study 2b — 2D Self-Similar Diffusion (Section 5.2.2)**:
   isotropic scaling of `diffusion2DOp`, rescaled 2D PDE equivalence `diffusion2D_rescaled_iff`,
   2D template-mismatch variational optimality `templateMismatch2D_critical_iff`, symmetry/corner
   properties of `diffusion2DInitial`, stationary 2D Gaussian characterization
   `diffusion2D_stationary_gaussian_iff` with `G / C = -2` and amplitude exponent `-1`
   (including `erratum_diffusion2D_amplitude_exponent_sign_counterexample`), and `Real.tanh`
   network architectures `diffusion2DFieldArch` and `diffusion2DRateArch`.

## Main declarations

- **Section 5.1 (Nagumo)**: `nagumoReaction`, `nagumoOp`, `isTranslationEquivariant_nagumoOp`,
  `nagumoFrontProfile`, `nagumoWaveSpeed`, `contDiff_nagumoFrontProfile`,
  `nagumoFrontProfile_pos`, `nagumoFrontProfile_lt_one`, `tendsto_nagumoFrontProfile_atBot`,
  `tendsto_nagumoFrontProfile_atTop`, `deriv_nagumoFrontProfile`, `strictMono_nagumoFrontProfile`,
  `deriv2_nagumoFrontProfile`, `nagumoOp_nagumoFrontProfile`,
  `nagumoTravelingWave_isEvolutionPDESolution`, `nagumo_comoving_iff`,
  `nagumo_comoving_plus_shift_iff`, `erratum_nagumo_comoving_sign_counterexample`,
  `nagumoRampIC`, `continuous_nagumoRampIC`, `monotone_nagumoRampIC`, `nagumoRampIC_mem_Icc`,
  `nagumoRampIC_neumann_bc`, `nagumo_template_critical_iff`, `nagumoFieldArch`,
  `nagumoSpeedArch`.
- **Section 5.2.1 (1D Diffusion)**: `diffusion1DOp`, `isScaleShiftEquivariant_diffusion1DOp`,
  `diffusion1D_rescaled_iff`, `diffusion1DTemplate`, `diffusion1DInitial`,
  `contDiff_diffusion1DTemplate`, `contDiff_diffusion1DInitial`, `diffusion1DInitial_even`,
  `diffusion1DInitial_pos`, `diffusion1D_template_critical_iff`,
  `erratum_diffusion1D_template_functional_counterexample`, `diffusion_steady_rates_scaling`,
  `diffusion1D_stationary_gaussian_iff`,
  `erratum_diffusion_amplitude_exponent_sign_counterexample`, `diffusion1DFieldArch`,
  `diffusion1DRateArch`.
- **Section 5.2.2 (2D Diffusion)**: `diffusion2DOp`, `diffusion2DOp_scaling`,
  `dynamicAnsatz2D`, `hasDerivAt_dynamicAnsatz2D`, `diffusion2D_rescaled_iff`,
  `templateMismatch2D`, `templateAmpResidual2D`, `templateScaleResidual2D`,
  `templateMismatch2D_critical_iff`, `diffusion2DInitial`, `continuous_diffusion2DInitial`,
  `diffusion2DInitial_symm_fst`, `diffusion2DInitial_symm_snd`, `contDiffOn_diffusion2DInitial`,
  `diffusion2D_stationary_gaussian_iff`,
  `erratum_diffusion2D_amplitude_exponent_sign_counterexample`, `diffusion2DFieldArch`,
  `diffusion2DRateArch`.

## Source correspondence

From `AA_main_Arxiv.tex`:
- Section 5.1 (lines 453–567): Eqs. `\label{eq:nagumo}`, `\label{eq:nagumoIC}`.
- Section 5.2.1 (lines 571–704): Eqs. `\label{eq:diffusion}`, and steady-rate scaling
  (lines 690–703).
- Section 5.2.2 (lines 746–846): Eqs. `\label{eq:diffusion2d}`,
  and 2D steady-rate scaling (lines 838–842).

## Formalization Notes

1. In `arXiv:2509.15963v1`, Section 5.1, Eq. `\label{eq:nagumo_MN}` (line 503), substituting
   `u(x, t) = w(x - c(t), t)` into `\label{eq:nagumo}` yields
   `∂_t w = ∂^2_{yy} w + w(1-w)(w-a) + (dc/dt) ∂_y w` (`+` sign); the source writes `-`. Under
   the opposite shift `w(x + c(t), t)`, the `-` sign holds and gives speed `+√2 (1/2 - a)` as
   in line 561. Witnessed in `erratum_nagumo_comoving_sign_counterexample`.
2. In Section 5.2.1, Eq. `\label{eq:origtemplate}` (line 636), the square `^2` is misplaced
   inside the outer parentheses (`(w - B T(ζ/A)^2)`) rather than squaring `(w - B T(ζ/A))^2`.
   Witnessed in `erratum_diffusion1D_template_functional_counterexample`.
3. In Section 5.2.1 (line 701) and Section 5.2.2 (line 841), substituting `e^{C_steady τ} ∝
   (t + t₀)^{1/2}` into `B = B₀ e^{G_steady τ}` gives `B ∝ (t + t₀)^{+G_steady / (2 C_steady)}`
   (`-1/2` in 1D, `-1` in 2D) rather than `-G_steady / (2 C_steady)`. Witnessed in
   `erratum_diffusion_amplitude_exponent_sign_counterexample` and
   `erratum_diffusion2D_amplitude_exponent_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2509_15963

open NeuralNetwork (AffineLayer ANNChain)

/-! ### Private Calculus and Parametric Integral Helpers -/

section Helpers

private lemma deriv_comp_affine_div (f : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0) (c x : ℝ) :
    deriv (fun z ↦ f ((z - c) / A)) x = A⁻¹ * deriv f ((x - c) / A) := by
  by_cases hf : DifferentiableAt ℝ f ((x - c) / A)
  · have hlin : HasDerivAt (fun z ↦ (z - c) / A) A⁻¹ x := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id x).sub_const c).div_const A
    have hcomp : HasDerivAt (fun z ↦ f ((z - c) / A)) (deriv f ((x - c) / A) * A⁻¹) x :=
      hf.hasDerivAt.comp x hlin
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ f ((z - c) / A)) x := by
      intro hg
      have hinv : DifferentiableAt ℝ (fun y ↦ A * y + c) ((x - c) / A) :=
        (differentiableAt_id.const_mul A).add_const c
      have hpt : A * ((x - c) / A) + c = x := by field_simp [hA]; ring
      have hcomp := DifferentiableAt.comp (g := fun z ↦ f ((z - c) / A))
        (f := fun y ↦ A * y + c) ((x - c) / A) (hpt.symm ▸ hg) hinv
      have heq : ((fun z ↦ f ((z - c) / A)) ∘ fun y ↦ A * y + c) = f := by
        ext y; change f (((A * y + c) - c) / A) = f y; congr 1; field_simp [hA]; ring
      exact hf (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma deriv_comp_sub (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun z ↦ f (z - c)) x = deriv f (x - c) := by
  simpa using deriv_comp_affine_div f one_ne_zero c x

private lemma fderiv_uncurry2_apply {T : ℝ → ℝ → ℝ} {ξ η : ℝ}
    (hT : DifferentiableAt ℝ (Function.uncurry T) (ξ, η)) (v₁ v₂ : ℝ) :
    (fderiv ℝ (Function.uncurry T) (ξ, η)) (v₁, v₂) =
      deriv (fun s ↦ T s η) ξ * v₁ + deriv (fun s ↦ T ξ s) η * v₂ := by
  have hd1 : HasDerivAt (fun s ↦ T s η) ((fderiv ℝ (Function.uncurry T) (ξ, η)) (1, 0)) ξ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry T) (f := fun s : ℝ ↦ (s, η))
      ξ hT.hasFDerivAt ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ η)) rfl
  have hd2 : HasDerivAt (fun s ↦ T ξ s) ((fderiv ℝ (Function.uncurry T) (ξ, η)) (0, 1)) η :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry T) (f := fun s : ℝ ↦ (ξ, s))
      η hT.hasFDerivAt ((hasDerivAt_const η ξ).prodMk (hasDerivAt_id η)) rfl
  have hv : ((v₁, v₂) : ℝ × ℝ) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hd1.deriv, ← hd2.deriv]; ring

private lemma fderiv_uncurry3_apply {w : ℝ → ℝ → ℝ → ℝ} {ξ η s₀ : ℝ}
    (hw : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2) ((ξ, η), s₀))
    (v₁ v₂ vs : ℝ) :
    (fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2) ((ξ, η), s₀)) ((v₁, v₂), vs) =
      deriv (fun s ↦ w s η s₀) ξ * v₁ + deriv (fun s ↦ w ξ s s₀) η * v₂ +
        deriv (w ξ η) s₀ * vs := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ w p.1.1 p.1.2 p.2
  have hd1 : HasDerivAt (fun s ↦ w s η s₀) ((fderiv ℝ F ((ξ, η), s₀)) ((1, 0), 0)) ξ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s : ℝ ↦ ((s, η), s₀)) ξ hw.hasFDerivAt
      (((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ η)).prodMk (hasDerivAt_const ξ s₀)) rfl
  have hd2 : HasDerivAt (fun s ↦ w ξ s s₀) ((fderiv ℝ F ((ξ, η), s₀)) ((0, 1), 0)) η :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s : ℝ ↦ ((ξ, s), s₀)) η hw.hasFDerivAt
      (((hasDerivAt_const η ξ).prodMk (hasDerivAt_id η)).prodMk (hasDerivAt_const η s₀)) rfl
  have hd3 : HasDerivAt (w ξ η) ((fderiv ℝ F ((ξ, η), s₀)) ((0, 0), 1)) s₀ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun s : ℝ ↦ ((ξ, η), s)) s₀ hw.hasFDerivAt
      ((hasDerivAt_const s₀ (ξ, η)).prodMk (hasDerivAt_id s₀)) rfl
  have hv : (((v₁, v₂), vs) : (ℝ × ℝ) × ℝ) = v₁ • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
      v₂ • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) + vs • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← hd1.deriv, ← hd2.deriv, ← hd3.deriv]; ring

private lemma hasDerivAt_intervalIntegral_of_contOn (yMin yMax p₀ r : ℝ) (hr : 0 < r)
    (F F' : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc yMin yMax))
    (h_deriv : ∀ x ∈ Set.uIcc yMin yMax, ∀ p ∈ Set.Icc (p₀ - r) (p₀ + r),
      HasDerivAt (fun q ↦ F q x) (F' p x) p) :
    HasDerivAt (fun p ↦ ∫ x in yMin..yMax, F p x) (∫ x in yMin..yMax, F' p₀ x) p₀ := by
  set s := Set.Icc (p₀ - r) (p₀ + r)
  have hs_nhds : s ∈ nhds p₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hp₀ : p₀ ∈ s := ⟨by linarith, by linarith⟩
  have hFp : ∀ p ∈ s, ContinuousOn (F p) (Set.uIcc yMin yMax) := fun p hp ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hp, hx⟩
  have hF'p₀ : ContinuousOn (F' p₀) (Set.uIcc yMin yMax) :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hp₀, hx⟩
  obtain ⟨qMax, _, hqMax⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_isMaxOn
    ⟨(p₀, yMin), hp₀, Set.left_mem_uIcc⟩ hF'.norm
  have hF_meas : ∀ᶠ p in nhds p₀, MeasureTheory.AEStronglyMeasurable (F p)
      (MeasureTheory.volume.restrict (Set.uIoc yMin yMax)) := by
    filter_upwards [hs_nhds] with p hp
    exact ((hFp p hp).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas (hFp p₀ hp₀).intervalIntegrable
    ((hF'p₀.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun x hx p hp ↦
      isMaxOn_iff.mp hqMax (p, x) ⟨hp, Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx p hp ↦ h_deriv x (Set.uIoc_subset_uIcc hx) p hp)).2

private lemma continuousOn_intervalIntegral_of_contOn {α : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] {S : Set α} (hS : IsCompact S)
    (ξMin ξMax : ℝ) (F : α → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Set.uIcc ξMin ξMax)) :
    ContinuousOn (fun q ↦ ∫ ξ in ξMin..ξMax, F q ξ) S := by
  intro q₀ hq₀
  obtain ⟨qMax, _, hqMax⟩ := (hS.prod isCompact_uIcc).exists_isMaxOn
    ⟨(q₀, ξMin), hq₀, Set.left_mem_uIcc⟩ hF.norm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ ‖Function.uncurry F qMax‖) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (((hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hξ ↦ ⟨hq, hξ⟩)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact Filter.Eventually.of_forall fun ξ hξ ↦
      isMaxOn_iff.mp hqMax (q, ξ) ⟨hq, Set.uIoc_subset_uIcc hξ⟩
  · refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
    have hFξ : ContinuousOn (fun q : α ↦ F q ξ) S :=
      hF.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hq ↦ ⟨hq, Set.uIoc_subset_uIcc hξ⟩
    exact hFξ q₀ hq₀

private lemma hasDerivAt_doubleIntervalIntegral_of_contOn
    (ξMin ξMax ηMin ηMax p₀ r : ℝ) (hr : 0 < r) (F F' : ℝ → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)
      ((Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc ηMin ηMax) ×ˢ Set.uIcc ξMin ξMax))
    (hF' : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F' q.1.1 q.1.2 q.2)
      ((Set.Icc (p₀ - r) (p₀ + r) ×ˢ Set.uIcc ηMin ηMax) ×ˢ Set.uIcc ξMin ξMax))
    (h_deriv : ∀ η ∈ Set.uIcc ηMin ηMax, ∀ ξ ∈ Set.uIcc ξMin ξMax,
      ∀ p ∈ Set.Icc (p₀ - r) (p₀ + r), HasDerivAt (fun q ↦ F q η ξ) (F' p η ξ) p) :
    HasDerivAt (fun p ↦ ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, F p η ξ)
      (∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, F' p₀ η ξ) p₀ := by
  have hr₂ : 0 < r / 2 := half_pos hr
  have hs₂_sub : Set.Icc (p₀ - r / 2) (p₀ + r / 2) ⊆ Set.Icc (p₀ - r) (p₀ + r) := by
    rintro p ⟨hp1, hp2⟩; exact ⟨by linarith, by linarith⟩
  set S₂ := Set.Icc (p₀ - r / 2) (p₀ + r / 2) ×ˢ Set.uIcc ηMin ηMax
  have hS₂ : IsCompact S₂ := isCompact_Icc.prod isCompact_uIcc
  have hG : ContinuousOn (Function.uncurry fun p η ↦ ∫ ξ in ξMin..ξMax, F p η ξ) S₂ :=
    continuousOn_intervalIntegral_of_contOn hS₂ ξMin ξMax (fun q ξ ↦ F q.1 q.2 ξ)
      (hF.mono (Set.prod_mono_left (Set.prod_mono_left hs₂_sub)))
  have hG' : ContinuousOn (Function.uncurry fun p η ↦ ∫ ξ in ξMin..ξMax, F' p η ξ) S₂ :=
    continuousOn_intervalIntegral_of_contOn hS₂ ξMin ξMax (fun q ξ ↦ F' q.1 q.2 ξ)
      (hF'.mono (Set.prod_mono_left (Set.prod_mono_left hs₂_sub)))
  refine hasDerivAt_intervalIntegral_of_contOn ηMin ηMax p₀ (r / 2) hr₂
    _ _ hG hG' fun η hη p hp ↦ ?_
  have hr₂_sub : Set.Icc (p - r / 2) (p + r / 2) ⊆ Set.Icc (p₀ - r) (p₀ + r) := by
    rintro q ⟨hq1, hq2⟩; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  exact hasDerivAt_intervalIntegral_of_contOn ξMin ξMax p (r / 2) hr₂
    (fun q ξ ↦ F q η ξ) (fun q ξ ↦ F' q η ξ)
    (hF.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
      fun _ hq ↦ ⟨⟨hr₂_sub hq.1, hη⟩, hq.2⟩)
    (hF'.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
      fun _ hq ↦ ⟨⟨hr₂_sub hq.1, hη⟩, hq.2⟩)
    fun ξ hξ q hq ↦ h_deriv η hη ξ hξ q (hr₂_sub hq)

private lemma gauss1D_deriv (γ y : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (-γ * z ^ 2)) (-2 * γ * y * Real.exp (-γ * y ^ 2)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -γ * z ^ 2) (-2 * γ * y) y :=
    ((hasDerivAt_pow 2 y).const_mul (-γ)).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

private lemma gauss1D_deriv2 (γ y : ℝ) :
    HasDerivAt (fun z ↦ -2 * γ * z * Real.exp (-γ * z ^ 2))
      ((-2 * γ + 4 * γ ^ 2 * y ^ 2) * Real.exp (-γ * y ^ 2)) y :=
  ((by simpa using (hasDerivAt_id y).const_mul (-2 * γ) :
    HasDerivAt (fun z : ℝ ↦ -2 * γ * z) (-2 * γ) y).fun_mul (gauss1D_deriv γ y)).congr_deriv
    (by ring)

private lemma tanh_strictMono : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hfn : Real.tanh = fun z : ℝ ↦ Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
  have hderiv : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
    rw [hfn]; have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
    have hsq := Real.cosh_sq_sub_sinh_sq x; field_simp [hc]; nlinarith [hsq]
  rw [hderiv.deriv]; exact pow_pos (inv_pos.mpr (Real.cosh_pos x)) 2

private lemma steady_exp_differentiableAt (c₀ k s : ℝ) :
    DifferentiableAt ℝ (fun r ↦ c₀ * Real.exp (k * r)) s :=
  (Real.differentiableAt_exp.comp _ (differentiableAt_id.const_mul k)).const_mul c₀

private lemma steady_tau_differentiableAt {A₀ Csteady t₀ t : ℝ}
    (hA₀ : 0 < A₀) (hC : 0 < Csteady) (ht : 0 < t + t₀) :
    DifferentiableAt ℝ
      (fun s ↦ (1 / (2 * Csteady)) * Real.log ((2 * Csteady / A₀ ^ 2) * (s + t₀))) t := by
  have harg : 0 < (2 * Csteady / A₀ ^ 2) * (t + t₀) := by positivity
  exact (((differentiableAt_id.add_const t₀).const_mul _).log harg.ne').const_mul _

private lemma steady_amp4_pow_ne {B₀ A₀ Csteady Gsteady : ℝ}
    (hB₀ : 0 < B₀) (hA₀ : 0 < A₀) (hC : 0 < Csteady) (hG : Gsteady < 0) :
    B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (Gsteady / (2 * Csteady)) ≠
      B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (-Gsteady / (2 * Csteady)) := by
  have hexp_lt : Gsteady / (2 * Csteady) < -Gsteady / (2 * Csteady) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hpow_ne : (4 : ℝ) ^ (Gsteady / (2 * Csteady)) ≠ (4 : ℝ) ^ (-Gsteady / (2 * Csteady)) :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hexp_lt).ne
  have hfac_ne : B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) ≠ 0 :=
    mul_ne_zero hB₀.ne' (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact fun heq ↦ hpow_ne (mul_left_cancel₀ hfac_ne heq)

end Helpers

/-! ### Case Study 1: Traveling Wave in the Nagumo PDE (Section 5.1) -/

section Nagumo

/-- Cubic Nagumo reaction nonlinearity `u * (1 - u) * (u - a)`. -/
def nagumoReaction (a u : ℝ) : ℝ := u * (1 - u) * (u - a)

lemma nagumoReaction_def (a u : ℝ) : nagumoReaction a u = u * (1 - u) * (u - a) := by rfl

@[simp, grind =]
lemma nagumoReaction_apply (a u : ℝ) : nagumoReaction a u = u * (1 - u) * (u - a) := by rfl

/-- Spatial Nagumo differential operator `∂_{xx} u + u(1 - u)(u - a)`. -/
noncomputable def nagumoOp (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x + nagumoReaction a (u x)

lemma nagumoOp_def (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nagumoOp a u x = deriv (deriv u) x + nagumoReaction a (u x) := by rfl

@[simp, grind =]
lemma nagumoOp_apply (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nagumoOp a u x = deriv (deriv u) x + nagumoReaction a (u x) := by rfl

/-- The spatial Nagumo operator `nagumoOp a` is translation equivariant. -/
theorem isTranslationEquivariant_nagumoOp (a : ℝ) : IsTranslationEquivariant (nagumoOp a) := by
  rw [isTranslationEquivariant_iff]; intro c f x
  have h1 : deriv (fun z ↦ f (z - c)) = fun z ↦ deriv f (z - c) := funext (deriv_comp_sub f c)
  simp only [nagumoOp_apply, h1, deriv_comp_sub]

/-- Explicit Nagumo traveling-wave front profile `(1 + exp(-x / √2))⁻¹`. -/
noncomputable def nagumoFrontProfile (x : ℝ) : ℝ := (1 + Real.exp (-x / Real.sqrt 2))⁻¹

lemma nagumoFrontProfile_def (x : ℝ) :
    nagumoFrontProfile x = (1 + Real.exp (-x / Real.sqrt 2))⁻¹ := by rfl

@[simp, grind =]
lemma nagumoFrontProfile_apply (x : ℝ) :
    nagumoFrontProfile x = (1 + Real.exp (-x / Real.sqrt 2))⁻¹ := by rfl

/-- Analytical wave speed `-√2 * (1/2 - a)` for the traveling front `u(x, t) = w(x - c(t))`. -/
noncomputable def nagumoWaveSpeed (a : ℝ) : ℝ := -Real.sqrt 2 * (1 / 2 - a)

lemma nagumoWaveSpeed_def (a : ℝ) : nagumoWaveSpeed a = -Real.sqrt 2 * (1 / 2 - a) := by rfl

@[simp, grind =]
lemma nagumoWaveSpeed_apply (a : ℝ) : nagumoWaveSpeed a = -Real.sqrt 2 * (1 / 2 - a) := by rfl

private lemma one_add_exp_pos (x : ℝ) : 0 < 1 + Real.exp (-x / Real.sqrt 2) :=
  add_pos zero_lt_one (Real.exp_pos _)

/-- `nagumoFrontProfile` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_nagumoFrontProfile : ContDiff ℝ ⊤ nagumoFrontProfile :=
  (contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.neg.div_const (Real.sqrt 2)))).inv
    fun x ↦ (one_add_exp_pos x).ne'

/-- `nagumoFrontProfile` is strictly positive everywhere. -/
theorem nagumoFrontProfile_pos (x : ℝ) : 0 < nagumoFrontProfile x :=
  inv_pos.mpr (one_add_exp_pos x)

/-- `nagumoFrontProfile` is strictly less than `1` everywhere. -/
theorem nagumoFrontProfile_lt_one (x : ℝ) : nagumoFrontProfile x < 1 := by
  rw [nagumoFrontProfile_apply, inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-x / Real.sqrt 2)]

/-- `nagumoFrontProfile x → 0` as `x → -∞`. -/
theorem tendsto_nagumoFrontProfile_atBot :
    Filter.Tendsto nagumoFrontProfile Filter.atBot (nhds 0) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hlin : Filter.Tendsto (fun x : ℝ ↦ -x / Real.sqrt 2) Filter.atBot Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.tendsto_neg_atBot_atTop.atTop_mul_const (inv_pos.mpr hsqrt)
  exact tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_left Filter.atBot (1 : ℝ) (Real.tendsto_exp_atTop.comp hlin))

/-- `nagumoFrontProfile x → 1` as `x → +∞`. -/
theorem tendsto_nagumoFrontProfile_atTop :
    Filter.Tendsto nagumoFrontProfile Filter.atTop (nhds 1) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hlin : Filter.Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (inv_pos.mpr hsqrt)
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x / Real.sqrt 2)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun x ↦ by
      change Real.exp (-(x / Real.sqrt 2)) = Real.exp (-x / Real.sqrt 2); rw [neg_div]
  have hden : Filter.Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x / Real.sqrt 2))
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add hexp
  rw [show nagumoFrontProfile = fun x ↦ (1 + Real.exp (-x / Real.sqrt 2))⁻¹
    from funext nagumoFrontProfile_apply]
  simpa using hden.inv₀ one_ne_zero

/-- Exact first-order logistic ODE satisfied by `nagumoFrontProfile`. -/
theorem deriv_nagumoFrontProfile (x : ℝ) :
    deriv nagumoFrontProfile x =
      (1 / Real.sqrt 2) * nagumoFrontProfile x * (1 - nagumoFrontProfile x) := by
  have hlin : HasDerivAt (fun z : ℝ ↦ -z / Real.sqrt 2) (-(1 / Real.sqrt 2)) x := by
    simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id x).neg.div_const (Real.sqrt 2)
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (-z / Real.sqrt 2))
      (-(1 / Real.sqrt 2) * Real.exp (-x / Real.sqrt 2)) x := by
    simpa [mul_comm] using hlin.exp.const_add 1
  have hinv : HasDerivAt (fun z ↦ (1 + Real.exp (-z / Real.sqrt 2))⁻¹)
      (-(-(1 / Real.sqrt 2) * Real.exp (-x / Real.sqrt 2)) /
        (1 + Real.exp (-x / Real.sqrt 2)) ^ 2) x := hden.inv (one_add_exp_pos x).ne'
  rw [show nagumoFrontProfile = fun z ↦ (1 + Real.exp (-z / Real.sqrt 2))⁻¹
    from funext nagumoFrontProfile_apply, hinv.deriv]
  set d := 1 + Real.exp (-x / Real.sqrt 2)
  have hd : d ≠ 0 := (one_add_exp_pos x).ne'
  have hexp : Real.exp (-x / Real.sqrt 2) = d - 1 := by simp [d]
  dsimp only; rw [hexp]; field_simp [hd]; ring

/-- `nagumoFrontProfile` is strictly increasing on `ℝ`. -/
theorem strictMono_nagumoFrontProfile : StrictMono nagumoFrontProfile := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_nagumoFrontProfile]
  have h1 := nagumoFrontProfile_pos x
  have h2 := sub_pos.mpr (nagumoFrontProfile_lt_one x)
  have h3 : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
  positivity

/-- Exact second derivative of `nagumoFrontProfile`. -/
theorem deriv2_nagumoFrontProfile (x : ℝ) :
    deriv (deriv nagumoFrontProfile) x =
      (1 / 2) * nagumoFrontProfile x * (1 - nagumoFrontProfile x) *
        (1 - 2 * nagumoFrontProfile x) := by
  rw [show deriv nagumoFrontProfile =
    fun z ↦ (1 / Real.sqrt 2) * nagumoFrontProfile z * (1 - nagumoFrontProfile z)
    from funext deriv_nagumoFrontProfile]
  have hdiff : DifferentiableAt ℝ nagumoFrontProfile x :=
    (contDiff_nagumoFrontProfile.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun z ↦ (1 / Real.sqrt 2) * nagumoFrontProfile z)
      ((1 / Real.sqrt 2) * deriv nagumoFrontProfile x) x :=
    hdiff.hasDerivAt.const_mul (1 / Real.sqrt 2)
  have h2 : HasDerivAt (fun z ↦ 1 - nagumoFrontProfile z) (-deriv nagumoFrontProfile x) x :=
    ((hasDerivAt_const x 1).fun_sub hdiff.hasDerivAt).congr_deriv (by ring)
  rw [(h1.fun_mul h2).deriv, deriv_nagumoFrontProfile]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hne]; rw [Real.sq_sqrt zero_le_two]; ring

/-- Stationary operator evaluation `nagumoOp a nagumoFrontProfile`. -/
theorem nagumoOp_nagumoFrontProfile (a x : ℝ) :
    nagumoOp a nagumoFrontProfile x =
      (1 / 2 - a) * nagumoFrontProfile x * (1 - nagumoFrontProfile x) := by
  rw [nagumoOp_apply, deriv2_nagumoFrontProfile, nagumoReaction_apply]; ring

/-- The explicit front `u(x, t) = nagumoFrontProfile (x - (c₀ + nagumoWaveSpeed a * t))` solves
the Nagumo PDE on `ℝ × ℝ`. -/
theorem nagumoTravelingWave_isEvolutionPDESolution (a c₀ : ℝ) :
    IsEvolutionPDESolution1D (nagumoOp a)
      (fun x t ↦ nagumoFrontProfile (x - (c₀ + nagumoWaveSpeed a * t))) Set.univ Set.univ := by
  rw [isEvolutionPDESolution1D_iff]; intro x _ t _
  set ξ := x - (c₀ + nagumoWaveSpeed a * t)
  have hdiff : DifferentiableAt ℝ nagumoFrontProfile ξ :=
    (contDiff_nagumoFrontProfile.differentiable (by simp)).differentiableAt
  have hlin : HasDerivAt (fun s : ℝ ↦ x - (c₀ + nagumoWaveSpeed a * s))
      (-nagumoWaveSpeed a) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ c₀ + nagumoWaveSpeed a * s) (nagumoWaveSpeed a) t := by
      simpa using ((hasDerivAt_id t).const_mul (nagumoWaveSpeed a)).const_add c₀
    exact ((hasDerivAt_const t x).fun_sub hmul).congr_deriv (by ring)
  have hcomp : HasDerivAt (nagumoFrontProfile ∘ fun s ↦ x - (c₀ + nagumoWaveSpeed a * s))
      (deriv nagumoFrontProfile ξ * (-nagumoWaveSpeed a)) t := hdiff.hasDerivAt.comp t hlin
  change deriv (nagumoFrontProfile ∘ fun s ↦ x - (c₀ + nagumoWaveSpeed a * s)) t =
    nagumoOp a (fun z ↦ nagumoFrontProfile (z - (c₀ + nagumoWaveSpeed a * t))) x
  rw [hcomp.deriv, deriv_nagumoFrontProfile,
    (isTranslationEquivariant_iff _).mp (isTranslationEquivariant_nagumoOp a)
      (c₀ + nagumoWaveSpeed a * t) nagumoFrontProfile x]
  change _ = nagumoOp a nagumoFrontProfile ξ
  rw [nagumoOp_nagumoFrontProfile, nagumoWaveSpeed_apply]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hne]

/-- Identification of the co-moving ansatz `w(x - c(t), t)` with `dynamicAnsatz` for unit width
and amplitude (`A = B = 1`) and physical time `τ = id`. -/
lemma dynamicAnsatz_comoving_eq (c : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    dynamicAnsatz (fun _ ↦ 1) (fun _ ↦ 1) c id w x t = w (x - c t) t := by
  simp only [dynamicAnsatz_apply, rescaledCoord_apply, id_eq, div_one, one_mul]

/-- Equivalence between the Nagumo PDE for `u(x, t) = w(x - c(t), t)` and the repaired co-moving
equation carrying a `+ (dc/dt) ∂_y w` convective term. -/
theorem nagumo_comoving_iff (a : ℝ) {c : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hc : DifferentiableAt ℝ c t)
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x - c t, t)) :
    deriv (fun s ↦ w (x - c s) s) t = nagumoOp a (fun z ↦ w (z - c t) t) x ↔
      deriv (w (x - c t)) t =
        nagumoOp a (fun y ↦ w y t) (x - c t) + deriv c t * deriv (fun y ↦ w y t) (x - c t) := by
  have hdyn : (fun s ↦ w (x - c s) s) = dynamicAnsatz (fun _ ↦ 1) (fun _ ↦ 1) c id w x :=
    funext fun s ↦ (dynamicAnsatz_comoving_eq c w x s).symm
  have hd := hasDerivAt_dynamicAnsatz (A := fun _ ↦ 1) (B := fun _ ↦ 1) (c := c) (τ := id)
    (w := w) (x := x) (t := t) one_ne_zero (differentiableAt_const _) (differentiableAt_const _)
    hc differentiableAt_id (by simpa [rescaledCoord_apply] using hw)
  have hderiv_lhs : deriv (fun s ↦ w (x - c s) s) t =
      deriv (w (x - c t)) t - deriv c t * deriv (fun y ↦ w y t) (x - c t) := by
    rw [hdyn, hd.deriv, deriv_id']
    simp only [rescaledCoord_apply, id_eq, div_one, deriv_const', zero_mul, zero_add, one_mul,
      sub_zero]; ring
  rw [hderiv_lhs, (isTranslationEquivariant_iff _).mp (isTranslationEquivariant_nagumoOp a)
    (c t) (fun y ↦ w y t) x]
  constructor <;> intro h <;> linarith

/-- Under the opposite translation convention `u(x, t) = w(x + c(t), t)`, the `- (dc/dt) ∂_y w`
form of the co-moving Nagumo PDE holds verbatim. -/
theorem nagumo_comoving_plus_shift_iff (a : ℝ) {c : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hc : DifferentiableAt ℝ c t)
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x + c t, t)) :
    deriv (fun s ↦ w (x + c s) s) t = nagumoOp a (fun z ↦ w (z + c t) t) x ↔
      deriv (w (x + c t)) t =
        nagumoOp a (fun y ↦ w y t) (x + c t) - deriv c t * deriv (fun y ↦ w y t) (x + c t) := by
  have h := nagumo_comoving_iff a (c := fun s ↦ -c s) (w := w) (x := x) (t := t)
    hc.neg (by simpa [sub_neg_eq_add] using hw)
  have hcneg : deriv (fun s ↦ -c s) t = -deriv c t := hc.hasDerivAt.neg.deriv
  simpa only [sub_neg_eq_add, hcneg, neg_mul, ← sub_eq_add_neg] using h

/-- Relationship between the negated wave speed and the positive speed `√2 (1/2 - a)`. -/
lemma neg_nagumoWaveSpeed_eq (a : ℝ) : -nagumoWaveSpeed a = Real.sqrt 2 * (1 / 2 - a) := by
  rw [nagumoWaveSpeed_apply]; ring

/-- Under the opposite convention `w(x + c(t))`, `nagumoFrontProfile` propagates with speed
`-nagumoWaveSpeed a = √2 (1/2 - a)`. -/
theorem nagumoTravelingWave_plus_shift_isEvolutionPDESolution (a c₀ : ℝ) :
    IsEvolutionPDESolution1D (nagumoOp a)
      (fun x t ↦ nagumoFrontProfile (x + (c₀ + (-nagumoWaveSpeed a) * t))) Set.univ Set.univ := by
  have h := nagumoTravelingWave_isEvolutionPDESolution a (-c₀)
  have heq : (fun x t ↦ nagumoFrontProfile (x - (-c₀ + nagumoWaveSpeed a * t))) =
      fun x t ↦ nagumoFrontProfile (x + (c₀ + (-nagumoWaveSpeed a) * t)) := by
    ext x t; congr 1; ring
  rwa [← heq]

/-- Erratum counterexample for the co-moving Nagumo sign: for `a = 1/100`,
`c(t) = nagumoWaveSpeed (1/100) * t`, `w(y, t) = T(y) = nagumoFrontProfile y`, the field
`u(x, t) = w(x - c(t), t)` solves the Nagumo PDE on `ℝ × ℝ`, satisfies the template shift
constraint on `[-30, 30]` identically in `t`, and satisfies the repaired `+` co-moving PDE
everywhere, while the literal `-` equation fails at `(y, t) = (0, 0)`. -/
theorem erratum_nagumo_comoving_sign_counterexample :
    let a : ℝ := 1 / 100
    let c : ℝ → ℝ := fun t ↦ nagumoWaveSpeed a * t
    let w : ℝ → ℝ → ℝ := fun y _ ↦ nagumoFrontProfile y
    let T : ℝ → ℝ := nagumoFrontProfile
    let u : ℝ → ℝ → ℝ := fun x t ↦ w (x - c t) t
    IsEvolutionPDESolution1D (nagumoOp a) u Set.univ Set.univ ∧
      (∀ t : ℝ, templateShiftResidual (-30) 30 (fun y ↦ w y t) T = 0) ∧
      (∀ y t : ℝ, deriv (w y) t =
        nagumoOp a (fun z ↦ w z t) y + deriv c t * deriv (fun z ↦ w z t) y) ∧
      deriv (w 0) 0 ≠
        nagumoOp a (fun y ↦ w y 0) 0 - deriv c 0 * deriv (fun y ↦ w y 0) 0 := by
  intro a c w T u
  have hSol : IsEvolutionPDESolution1D (nagumoOp a) u Set.univ Set.univ := by
    simpa [u, w, c] using nagumoTravelingWave_isEvolutionPDESolution a 0
  have hTemp : ∀ t : ℝ, templateShiftResidual (-30) 30 (fun y ↦ w y t) T = 0 := fun t ↦ by
    rw [templateShiftResidual_def]; simp [w, T]
  have hc_deriv : ∀ t : ℝ, deriv c t = nagumoWaveSpeed a := fun t ↦ by simp [c]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hRepaired : ∀ y t : ℝ, deriv (w y) t =
      nagumoOp a (fun z ↦ w z t) y + deriv c t * deriv (fun z ↦ w z t) y := fun y t ↦ by
    rw [deriv_const t (nagumoFrontProfile y), nagumoOp_nagumoFrontProfile a y, hc_deriv t,
      deriv_nagumoFrontProfile y, nagumoWaveSpeed_apply]; field_simp [hne]; ring
  have hRefute : deriv (w 0) 0 ≠
      nagumoOp a (fun y ↦ w y 0) 0 - deriv c 0 * deriv (fun y ↦ w y 0) 0 := by
    have h0 : nagumoFrontProfile 0 = 1 / 2 := by rw [nagumoFrontProfile_apply]; norm_num
    rw [deriv_const 0 (nagumoFrontProfile 0), show (fun y ↦ w y 0) = nagumoFrontProfile from rfl,
      nagumoOp_nagumoFrontProfile, deriv_nagumoFrontProfile, h0, hc_deriv 0, nagumoWaveSpeed_apply]
    have hval : (1 / 2 - a) * (1 / 2 : ℝ) * (1 - 1 / 2) -
        (-Real.sqrt 2 * (1 / 2 - a)) * ((1 / Real.sqrt 2) * (1 / 2) * (1 - 1 / 2)) = 49 / 200 := by
      field_simp [hne]; norm_num [a]
    rw [hval]; norm_num
  exact ⟨hSol, hTemp, hRepaired, hRefute⟩

/-- Piecewise-linear ramp initial/template profile `nagumoRampIC`. -/
noncomputable def nagumoRampIC (y : ℝ) : ℝ :=
  if y < 0 then 0 else if y ≤ 10 then y / 10 else 1

lemma nagumoRampIC_def (y : ℝ) :
    nagumoRampIC y = if y < 0 then 0 else if y ≤ 10 then y / 10 else 1 := by rfl

lemma nagumoRampIC_eq_min_max (y : ℝ) : nagumoRampIC y = min 1 (max 0 (y / 10)) := by
  rw [nagumoRampIC_def]
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith : y / 10 ≤ 0), min_eq_right zero_le_one]
  · rw [max_eq_right (by linarith [not_lt.mp h1] : 0 ≤ y / 10),
      min_eq_right (by linarith : y / 10 ≤ 1)]
  · rw [max_eq_right (by linarith [not_le.mp h2] : 0 ≤ y / 10),
      min_eq_left (by linarith [not_le.mp h2] : 1 ≤ y / 10)]

/-- `nagumoRampIC` is continuous on `ℝ`. -/
theorem continuous_nagumoRampIC : Continuous nagumoRampIC := by
  rw [show nagumoRampIC = fun y ↦ min 1 (max 0 (y / 10)) from funext nagumoRampIC_eq_min_max]
  exact continuous_const.min (continuous_const.max (continuous_id.div_const 10))

/-- `nagumoRampIC` is monotone nondecreasing on `ℝ`. -/
theorem monotone_nagumoRampIC : Monotone nagumoRampIC := fun _ _ hxy ↦ by
  rw [nagumoRampIC_eq_min_max, nagumoRampIC_eq_min_max]
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right hxy (by norm_num)))

/-- `nagumoRampIC y` takes values in `[0, 1]`. -/
theorem nagumoRampIC_mem_Icc (y : ℝ) : 0 ≤ nagumoRampIC y ∧ nagumoRampIC y ≤ 1 := by
  rw [nagumoRampIC_eq_min_max]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- `nagumoRampIC` satisfies homogeneous Neumann boundary conditions at `y = -30` and `y = 30`. -/
theorem nagumoRampIC_neumann_bc :
    deriv nagumoRampIC (-30) = 0 ∧ deriv nagumoRampIC 30 = 0 := by
  have hleft : deriv nagumoRampIC (-30) = 0 := by
    have hev : nagumoRampIC =ᶠ[nhds (-30 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (-30 : ℝ) < 0)] with y hy
      have hy' : y < 0 := hy
      rw [nagumoRampIC_def]; split_ifs; rfl
    rw [hev.deriv_eq, deriv_const]
  have hright : deriv nagumoRampIC 30 = 0 := by
    have hev : nagumoRampIC =ᶠ[nhds (30 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (10 : ℝ) < 30)] with y hy
      have hy' : 10 < y := hy
      rw [nagumoRampIC_def]; split_ifs <;> first | rfl | linarith
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hleft, hright⟩

/-- Variational criticality of `templateMismatch` wrt shift `c` at `c = 0` is equivalent to
vanishing of `templateShiftResidual`. -/
theorem nagumo_template_critical_iff (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    deriv (fun c ↦ templateMismatch yMin yMax w T 1 1 c) 0 = 0 ↔
      templateShiftResidual yMin yMax w T = 0 := by
  rw [(hasDerivAt_templateMismatch_c yMin yMax hw hT).deriv]; simp [mul_eq_zero]

/-- Nagumo field network architecture: `ℝ² → ℝ` with two `tanh` hidden layers of width `20`. -/
def nagumoFieldArch (L₁ : AffineLayer 2 20) (L₂ : AffineLayer 20 20)
    (L₃ : AffineLayer 20 1) : ANNChain 2 1 :=
  ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.single L₃))

lemma nagumoFieldArch_hiddenLength (L₁ : AffineLayer 2 20) (L₂ : AffineLayer 20 20)
    (L₃ : AffineLayer 20 1) : (nagumoFieldArch L₁ L₂ L₃).hiddenLength = 2 := by
  simp [nagumoFieldArch]
lemma nagumoFieldArch_hiddenDim (L₁ : AffineLayer 2 20) (L₂ : AffineLayer 20 20)
    (L₃ : AffineLayer 20 1) : (nagumoFieldArch L₁ L₂ L₃).hiddenDim = [20, 20] := by
  simp [nagumoFieldArch]
lemma nagumoFieldArch_hasPosDims (L₁ : AffineLayer 2 20) (L₂ : AffineLayer 20 20)
    (L₃ : AffineLayer 20 1) : (nagumoFieldArch L₁ L₂ L₃).HasPosDims := by
  simp [nagumoFieldArch]
theorem contDiff_nagumoFieldArch (L₁ : AffineLayer 2 20) (L₂ : AffineLayer 20 20)
    (L₃ : AffineLayer 20 1) :
    ContDiff ℝ ⊤ (Function.uncurry (realizeTanhField1D (nagumoFieldArch L₁ L₂ L₃))) :=
  contDiff_realizeTanhField1D (nagumoFieldArch L₁ L₂ L₃)

/-- Nagumo speed network architecture: `ℝ → ℝ` with one `tanh` hidden layer of width `5`. -/
def nagumoSpeedArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 1) : ANNChain 1 1 :=
  ANNChain.cons L₁ (ANNChain.single L₂)

lemma nagumoSpeedArch_hiddenLength (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 1) :
    (nagumoSpeedArch L₁ L₂).hiddenLength = 1 := by simp [nagumoSpeedArch]
lemma nagumoSpeedArch_hiddenDim (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 1) :
    (nagumoSpeedArch L₁ L₂).hiddenDim = [5] := by simp [nagumoSpeedArch]
lemma nagumoSpeedArch_hasPosDims (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 1) :
    (nagumoSpeedArch L₁ L₂).HasPosDims := by simp [nagumoSpeedArch]
theorem contDiff_nagumoSpeedArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 1) :
    ContDiff ℝ ⊤ (realizeTanhParams (nagumoSpeedArch L₁ L₂)) :=
  contDiff_realizeTanhParams (nagumoSpeedArch L₁ L₂)

end Nagumo

/-! ### Case Study 2a: 1D Self-Similar Diffusion (Section 5.2.1) -/

section Diffusion1D

/-- Spatial 1D diffusion operator `∂_{xx} u`. -/
noncomputable def diffusion1DOp (u : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv u) x

lemma diffusion1DOp_def (u : ℝ → ℝ) (x : ℝ) : diffusion1DOp u x = deriv (deriv u) x := by rfl

@[simp, grind =]
lemma diffusion1DOp_apply (u : ℝ → ℝ) (x : ℝ) : diffusion1DOp u x = deriv (deriv u) x := by rfl

/-- `diffusion1DOp` is scale-shift equivariant with exponents `(-2, 1)`. -/
theorem isScaleShiftEquivariant_diffusion1DOp : IsScaleShiftEquivariant diffusion1DOp (-2) 1 := by
  rw [isScaleShiftEquivariant_iff]; intro A B hA _ c f x
  have h1 : deriv (scaleShiftProfile A B c f) = fun z ↦ (B * A⁻¹) * deriv f ((z - c) / A) := by
    ext z
    rw [show scaleShiftProfile A B c f = fun s ↦ B * f ((s - c) / A)
      from funext (scaleShiftProfile_apply A B c f), deriv_const_mul_field,
      deriv_comp_affine_div f hA.ne' c z]; ring
  rw [diffusion1DOp_apply, h1, deriv_const_mul_field,
    deriv_comp_affine_div (deriv f) hA.ne' c x, diffusion1DOp_apply,
    show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hA.le, Real.rpow_natCast, sq, mul_inv,
    Real.rpow_one]; ring

/-- Equivalence between the 1D diffusion PDE for `u(x, t) = B(τ(t)) w(x / A(τ(t)), τ(t))`
(with `∂_t τ = A(τ)^{-2}`) and the rescaled 1D diffusion PDE. -/
theorem diffusion1D_rescaled_iff {A B τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (Function.uncurry w) (x / A (τ t), τ t))
    (hτ : deriv τ t = (A (τ t)) ^ (-2 : ℝ)) :
    let y := x / A (τ t)
    deriv (dynamicAnsatz A B (fun _ ↦ 0) τ w x) t =
        diffusion1DOp (fun z ↦ dynamicAnsatz A B (fun _ ↦ 0) τ w z t) x ↔
      deriv (w y) (τ t) + logRate B (τ t) * w y (τ t) -
          logRate A (τ t) * y * deriv (fun z ↦ w z (τ t)) y =
        diffusion1DOp (fun z ↦ w z (τ t)) y := by
  intro y
  have hy_eq : rescaledCoord A (fun _ ↦ 0) x (τ t) = y := by
    simp only [rescaledCoord_apply, sub_zero, y]
  have hτ_rate : deriv τ t = rescaledTimeRate 1 (-2) 1 A B (τ t) := by
    rw [rescaledTimeRate_apply, hτ, one_mul, sub_self, Real.rpow_zero, mul_one]
  have hw' : DifferentiableAt ℝ (Function.uncurry w)
      (rescaledCoord A (fun _ ↦ 0) x (τ t), τ t) := by
    simpa only [rescaledCoord_apply, sub_zero] using hDiffw
  have htrans := transformed_pde_final_iff_of_sigma isScaleShiftEquivariant_diffusion1DOp
    hA hB hDiffA hDiffB (differentiableAt_const 0) hDiffτ hw' hτ_rate
  rw [htrans, hy_eq, one_mul, deriv_const', zero_div, zero_mul, sub_zero]
  constructor <;> intro h <;> linarith

/-- Gaussian template function `T(y) = exp(-y^2)` for 1D self-similar diffusion. -/
noncomputable def diffusion1DTemplate (y : ℝ) : ℝ := Real.exp (-(y ^ 2))

lemma diffusion1DTemplate_def (y : ℝ) : diffusion1DTemplate y = Real.exp (-(y ^ 2)) := by rfl

@[simp, grind =]
lemma diffusion1DTemplate_apply (y : ℝ) : diffusion1DTemplate y = Real.exp (-(y ^ 2)) := by rfl

/-- `diffusion1DTemplate` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_diffusion1DTemplate : ContDiff ℝ ⊤ diffusion1DTemplate :=
  Real.contDiff_exp.comp (contDiff_id.pow 2).neg

/-- `diffusion1DTemplate` is strictly positive everywhere. -/
theorem diffusion1DTemplate_pos (y : ℝ) : 0 < diffusion1DTemplate y := Real.exp_pos _

/-- `diffusion1DTemplate` is an even function. -/
theorem diffusion1DTemplate_even (y : ℝ) : diffusion1DTemplate (-y) = diffusion1DTemplate y := by
  simp [diffusion1DTemplate_apply]

/-- Smoothed pair of step functions initial profile
`w(y, 0) = (1/2) * (tanh((y + 1) / (1/5)) - tanh((y - 1) / (1/5)))`. -/
noncomputable def diffusion1DInitial (y : ℝ) : ℝ :=
  (1 / 2) * (Real.tanh ((y + 1) / (1 / 5)) - Real.tanh ((y - 1) / (1 / 5)))

lemma diffusion1DInitial_def (y : ℝ) :
    diffusion1DInitial y =
      (1 / 2) * (Real.tanh ((y + 1) / (1 / 5)) - Real.tanh ((y - 1) / (1 / 5))) := by rfl

@[simp, grind =]
lemma diffusion1DInitial_apply (y : ℝ) :
    diffusion1DInitial y =
      (1 / 2) * (Real.tanh ((y + 1) / (1 / 5)) - Real.tanh ((y - 1) / (1 / 5))) := by rfl

/-- `diffusion1DInitial` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem contDiff_diffusion1DInitial : ContDiff ℝ ⊤ diffusion1DInitial :=
  contDiff_const.mul
    ((NeuralNetwork.contDiff_tanh.comp ((contDiff_id.add contDiff_const).div_const _)).sub
      (NeuralNetwork.contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- `diffusion1DInitial` is an even function (`w(-y, 0) = w(y, 0)`). -/
theorem diffusion1DInitial_even (y : ℝ) : diffusion1DInitial (-y) = diffusion1DInitial y := by
  rw [diffusion1DInitial_apply, diffusion1DInitial_apply,
    show (-y + 1) / (1 / 5 : ℝ) = -((y - 1) / (1 / 5)) by ring,
    show (-y - 1) / (1 / 5 : ℝ) = -((y + 1) / (1 / 5)) by ring, Real.tanh_neg, Real.tanh_neg]
  ring

/-- `diffusion1DInitial y > 0` for every `y : ℝ`. -/
theorem diffusion1DInitial_pos (y : ℝ) : 0 < diffusion1DInitial y := by
  rw [diffusion1DInitial_apply]
  have hmono := tanh_strictMono (by linarith : (y - 1) / (1 / 5 : ℝ) < (y + 1) / (1 / 5))
  linarith

/-- Variational criticality of `templateMismatch` wrt amplitude `B` and width `A` at `(1, 1, 0)`
is equivalent to vanishing of `templateAmpResidual` and `templateScaleResidual`. -/
theorem diffusion1D_template_critical_iff (yMin yMax : ℝ) {w T : ℝ → ℝ}
    (hw : Continuous w) (hT : ContDiff ℝ 1 T) :
    (deriv (fun B ↦ templateMismatch yMin yMax w T 1 B 0) 1 = 0 ∧
        deriv (fun A ↦ templateMismatch yMin yMax w T A 1 0) 1 = 0) ↔
      (templateAmpResidual yMin yMax w T = 0 ∧ templateScaleResidual yMin yMax w T = 0) := by
  rw [(hasDerivAt_templateMismatch_B yMin yMax hw hT).deriv,
    (hasDerivAt_templateMismatch_A yMin yMax hw hT).deriv]
  simp [mul_eq_zero]

private lemma deriv_integral_linear_B {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g) :
    deriv (fun B : ℝ ↦ ∫ ζ in (-8 : ℝ)..8, (w ζ - B * g ζ)) 1 = -∫ ζ in (-8 : ℝ)..8, g ζ := by
  have heq : (fun B : ℝ ↦ ∫ ζ in (-8 : ℝ)..8, (w ζ - B * g ζ)) =
      fun B ↦ (∫ ζ in (-8 : ℝ)..8, w ζ) - B * ∫ ζ in (-8 : ℝ)..8, g ζ := by
    ext B
    have hgB : IntervalIntegrable (fun ζ ↦ B * g ζ) MeasureTheory.volume (-8) 8 :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) hgB,
      intervalIntegral.integral_const_mul]
  rw [heq]
  have hmul := (hasDerivAt_id (1 : ℝ)).mul_const (∫ ζ in (-8 : ℝ)..8, g ζ)
  exact (((hasDerivAt_const 1 _).fun_sub hmul).congr_deriv (by ring)).deriv

/-- Erratum counterexample for the 1D diffusion template functional: on `[-8, 8]` with
`T = w = diffusion1DTemplate`, both template orthogonality residuals and `∂_B templateMismatch`
vanish at `(A, B, c) = (1, 1, 0)`, whereas both literal parenthesizations of the misplaced
internal square fail to have zero derivative wrt `B` at `B = 1`. -/
theorem erratum_diffusion1D_template_functional_counterexample :
    let T := diffusion1DTemplate
    let w := diffusion1DTemplate
    let E₁ : ℝ → ℝ := fun B ↦ ∫ ζ in (-8 : ℝ)..8, (w ζ - B * (T (ζ / 1)) ^ 2)
    let E₂ : ℝ → ℝ := fun B ↦ ∫ ζ in (-8 : ℝ)..8, (w ζ - B * T ((ζ / 1) ^ 2))
    (templateAmpResidual (-8) 8 w T = 0 ∧
        templateScaleResidual (-8) 8 w T = 0 ∧
        deriv (fun B ↦ templateMismatch (-8) 8 w T 1 B 0) 1 = 0) ∧
      deriv E₁ 1 ≠ 0 ∧ deriv E₂ 1 ≠ 0 := by
  intro T w E₁ E₂
  have hT_cont : Continuous T := contDiff_diffusion1DTemplate.continuous
  have hAmp : templateAmpResidual (-8) 8 w T = 0 := by rw [templateAmpResidual_def]; simp [w, T]
  have hScale : templateScaleResidual (-8) 8 w T = 0 := by
    rw [templateScaleResidual_def]; simp [w, T]
  have hCrit : deriv (fun B ↦ templateMismatch (-8) 8 w T 1 B 0) 1 = 0 := by
    rw [(hasDerivAt_templateMismatch_B (-8) 8 hT_cont
      (contDiff_diffusion1DTemplate.of_le le_top)).deriv, hAmp, mul_zero]
  have hE1_d : deriv E₁ 1 = -∫ ζ in (-8 : ℝ)..8, T ζ ^ 2 := by
    simpa only [E₁, div_one] using
      deriv_integral_linear_B (w := w) (g := fun ζ ↦ T ζ ^ 2) hT_cont (hT_cont.pow 2)
  have hE2_d : deriv E₂ 1 = -∫ ζ in (-8 : ℝ)..8, T (ζ ^ 2) := by
    simpa only [E₂, div_one] using deriv_integral_linear_B (w := w) (g := fun ζ ↦ T (ζ ^ 2))
      hT_cont (hT_cont.comp (continuous_id.pow 2))
  have hInt1_pos : 0 < ∫ ζ in (-8 : ℝ)..8, T ζ ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hT_cont.pow 2).intervalIntegrable (-8) 8)
      (fun ζ _ ↦ pow_pos (diffusion1DTemplate_pos ζ) 2) (by norm_num)
  have hInt2_pos : 0 < ∫ ζ in (-8 : ℝ)..8, T (ζ ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hT_cont.comp (continuous_id.pow 2)).intervalIntegrable (-8) 8)
      (fun ζ _ ↦ diffusion1DTemplate_pos (ζ ^ 2)) (by norm_num)
  exact ⟨⟨hAmp, hScale, hCrit⟩, by rw [hE1_d]; linarith, by rw [hE2_d]; linarith⟩

/-- Steady-rate temporal scaling relations for `A(τ) = A₀ exp(C_steady τ)`,
`B(τ) = B₀ exp(G_steady τ)`, and `τ(t) = (1 / (2 C_steady)) log((2 C_steady / A₀^2) (t + t₀))`. -/
theorem diffusion_steady_rates_scaling {A₀ B₀ Csteady Gsteady t₀ t : ℝ}
    (hA₀ : 0 < A₀) (hB₀ : B₀ ≠ 0) (hC : 0 < Csteady) (ht : 0 < t + t₀) :
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (Gsteady * s)
    let τ : ℝ → ℝ := fun s ↦ (1 / (2 * Csteady)) * Real.log ((2 * Csteady / A₀ ^ 2) * (s + t₀))
    (∀ s : ℝ, logRate A s = Csteady ∧ logRate B s = Gsteady) ∧
      deriv τ t = (A (τ t)) ^ (-2 : ℝ) ∧
      Real.exp (Csteady * τ t) = (Real.sqrt (2 * Csteady) / A₀) * (t + t₀) ^ (1 / 2 : ℝ) ∧
      A (τ t) = Real.sqrt (2 * Csteady) * (t + t₀) ^ (1 / 2 : ℝ) ∧
      B (τ t) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (t + t₀) ^ (Gsteady / (2 * Csteady)) := by
  intro A B τ
  have hrates : ∀ s : ℝ, logRate A s = Csteady ∧ logRate B s = Gsteady := fun s ↦ by
    have hd : ∀ (c₀ k : ℝ), deriv (fun r ↦ c₀ * Real.exp (k * r)) s =
        c₀ * k * Real.exp (k * s) := fun c₀ k ↦
      ((((show HasDerivAt (fun r : ℝ ↦ k * r) k s by
        simpa using (hasDerivAt_id s).const_mul k).exp).const_mul c₀).congr_deriv (by ring)).deriv
    refine ⟨?_, ?_⟩
    · rw [logRate_apply, hd A₀ Csteady]; simp only [A]
      field_simp [hA₀.ne', (Real.exp_pos (Csteady * s)).ne']
    · rw [logRate_apply, hd B₀ Gsteady]; simp only [B]
      field_simp [hB₀, (Real.exp_pos (Gsteady * s)).ne']
  have h2C_pos : 0 < 2 * Csteady := by positivity
  have harg_pos : 0 < (2 * Csteady / A₀ ^ 2) * (t + t₀) := by positivity
  have hCτ_eq : Csteady * τ t = (1 / 2) * Real.log ((2 * Csteady / A₀ ^ 2) * (t + t₀)) := by
    simp only [τ]; field_simp [hC.ne']
  have hexp_sq : Real.exp (Csteady * τ t) ^ 2 = (2 * Csteady / A₀ ^ 2) * (t + t₀) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, hCτ_eq,
      show 2 * ((1 / 2 : ℝ) * Real.log ((2 * Csteady / A₀ ^ 2) * (t + t₀))) =
        Real.log ((2 * Csteady / A₀ ^ 2) * (t + t₀)) by ring, Real.exp_log harg_pos]
  have hτ_deriv : deriv τ t = (A (τ t)) ^ (-2 : ℝ) := by
    have harg_hd : HasDerivAt (fun s ↦ (2 * Csteady / A₀ ^ 2) * (s + t₀))
        (2 * Csteady / A₀ ^ 2) t := by
      simpa using ((hasDerivAt_id t).add_const t₀).const_mul (2 * Csteady / A₀ ^ 2)
    have hd_eq : deriv τ t = (2 * Csteady * (t + t₀))⁻¹ := by
      rw [show τ = fun s ↦ (1 / (2 * Csteady)) * Real.log ((2 * Csteady / A₀ ^ 2) * (s + t₀))
        from rfl, ((harg_hd.log harg_pos.ne').const_mul (1 / (2 * Csteady))).deriv]
      field_simp [hC.ne', hA₀.ne', ht.ne']
    have hAsq : A (τ t) ^ 2 = 2 * Csteady * (t + t₀) := by
      simp only [A]; rw [mul_pow, hexp_sq]; field_simp [hA₀.ne']
    rw [hd_eq, show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg (mul_pos hA₀ (Real.exp_pos _)).le, Real.rpow_natCast, hAsq]
  have hexp_val :
      Real.exp (Csteady * τ t) = (Real.sqrt (2 * Csteady) / A₀) * (t + t₀) ^ (1 / 2 : ℝ) := by
    have hsq_eq : Real.exp (Csteady * τ t) ^ 2 =
        ((Real.sqrt (2 * Csteady) / A₀) * (t + t₀) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hexp_sq, mul_pow, div_pow, Real.sq_sqrt h2C_pos.le,
        ← Real.rpow_natCast ((t + t₀) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht.le]; norm_num
    nlinarith [sq_nonneg (Real.exp (Csteady * τ t) -
      (Real.sqrt (2 * Csteady) / A₀) * (t + t₀) ^ (1 / 2 : ℝ)), Real.exp_pos (Csteady * τ t),
      show (0 : ℝ) < (Real.sqrt (2 * Csteady) / A₀) * (t + t₀) ^ (1 / 2 : ℝ) by positivity]
  have hA_val : A (τ t) = Real.sqrt (2 * Csteady) * (t + t₀) ^ (1 / 2 : ℝ) := by
    simp only [A]; rw [hexp_val]; field_simp [hA₀.ne']
  have hB_val : B (τ t) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
      (t + t₀) ^ (Gsteady / (2 * Csteady)) := by
    have hGτ : Gsteady * τ t = (Gsteady / Csteady) * (Csteady * τ t) := by field_simp [hC.ne']
    have hexpG : Real.exp (Gsteady * τ t) = (Real.exp (Csteady * τ t)) ^ (Gsteady / Csteady) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (Csteady * τ t), ← hGτ]
    simp only [B]
    rw [hexpG, hexp_val, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le,
      show (1 / 2 : ℝ) * (Gsteady / Csteady) = Gsteady / (2 * Csteady) by ring]; ring
  exact ⟨hrates, hτ_deriv, hexp_val, hA_val, hB_val⟩

/-- Stationary 1D Gaussian characterization: `exp(-γ y^2)` solves `G w - C y ∂_y w = ∂_{yy} w`
everywhere on `ℝ` if and only if `G = -2γ` and `C = 2γ`. -/
theorem diffusion1D_stationary_gaussian_iff {γ : ℝ} (hγ : 0 < γ) (G C : ℝ) :
    (∀ y : ℝ, G * Real.exp (-γ * y ^ 2) -
        C * y * deriv (fun z ↦ Real.exp (-γ * z ^ 2)) y =
        diffusion1DOp (fun z ↦ Real.exp (-γ * z ^ 2)) y) ↔
      (G = -2 * γ ∧ C = 2 * γ) := by
  have hderiv : ∀ y : ℝ, deriv (fun z ↦ Real.exp (-γ * z ^ 2)) y =
      -2 * γ * y * Real.exp (-γ * y ^ 2) := fun y ↦ (gauss1D_deriv γ y).deriv
  have hderiv2 : ∀ y : ℝ, diffusion1DOp (fun z ↦ Real.exp (-γ * z ^ 2)) y =
      (-2 * γ + 4 * γ ^ 2 * y ^ 2) * Real.exp (-γ * y ^ 2) := fun y ↦ by
    rw [diffusion1DOp_apply, funext hderiv]; exact (gauss1D_deriv2 γ y).deriv
  constructor
  · intro h
    have h0 := h 0; rw [hderiv 0, hderiv2 0] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, sub_zero, add_zero] at h0
    have h1 := h 1; rw [hderiv 1, hderiv2 1, h0] at h1
    have hpoly := mul_right_cancel₀ (Real.exp_pos _).ne' (by linear_combination h1 :
      (-2 * γ + 2 * γ * C) * Real.exp (-γ * 1 ^ 2) =
        (-2 * γ + 4 * γ ^ 2) * Real.exp (-γ * 1 ^ 2))
    exact ⟨h0, mul_left_cancel₀ (by positivity : 2 * γ ≠ 0) (by linarith)⟩
  · rintro ⟨rfl, rfl⟩ y; rw [hderiv y, hderiv2 y]; ring

/-- The 1D stationary Gaussian rate ratio satisfies `G / C = -1` and `G / (2 * C) = -1 / 2`. -/
theorem diffusion1D_stationary_gaussian_ratio {γ : ℝ} (hγ : 0 < γ) {G C : ℝ}
    (h : ∀ y : ℝ, G * Real.exp (-γ * y ^ 2) -
      C * y * deriv (fun z ↦ Real.exp (-γ * z ^ 2)) y =
      diffusion1DOp (fun z ↦ Real.exp (-γ * z ^ 2)) y) :
    G / C = -1 ∧ G / (2 * C) = -1 / 2 := by
  obtain ⟨rfl, rfl⟩ := (diffusion1D_stationary_gaussian_iff hγ G C).mp h
  constructor <;> field_simp [hγ.ne']

/-- Erratum counterexample for the diffusion amplitude scaling exponent sign: on the exact 1D
Gaussian heat kernel (`A₀ = 2`, `B₀ = (√(4π))⁻¹`, `C_steady = 2`, `G_steady = -2`, `t₀ = 0`,
`w(y, τ) = exp(-y^2)`), `dynamicAnsatz` solves the 1D diffusion PDE on `ℝ × (0, ∞)` and has
amplitude exponent `G_steady / (2 C_steady) = -1/2`, whereas at `t = 4` the literal
`-G_steady / (2 C_steady)` gives `+1/2` and produces the wrong amplitude. -/
theorem erratum_diffusion_amplitude_exponent_sign_counterexample :
    let A₀ : ℝ := 2
    let B₀ : ℝ := (Real.sqrt (4 * Real.pi))⁻¹
    let Csteady : ℝ := 2
    let Gsteady : ℝ := -2
    let t₀ : ℝ := 0
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (Gsteady * s)
    let τ : ℝ → ℝ := fun s ↦ (1 / (2 * Csteady)) * Real.log ((2 * Csteady / A₀ ^ 2) * (s + t₀))
    let w : ℝ → ℝ → ℝ := fun y _ ↦ Real.exp (-(y ^ 2))
    IsEvolutionPDESolution1D diffusion1DOp (dynamicAnsatz A B (fun _ ↦ 0) τ w) Set.univ
        (Set.Ioi 0) ∧
      Gsteady / (2 * Csteady) = -1 / 2 ∧
      B (τ 4) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (Gsteady / (2 * Csteady)) ∧
      B (τ 4) ≠ B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (-Gsteady / (2 * Csteady)) := by
  intro A₀ B₀ Csteady Gsteady t₀ A B τ w
  have hA₀ : 0 < A₀ := by norm_num [A₀]
  have hB₀_pos : 0 < B₀ := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  have hC : 0 < Csteady := by norm_num [Csteady]
  have hSol : IsEvolutionPDESolution1D diffusion1DOp
      (dynamicAnsatz A B (fun _ ↦ 0) τ w) Set.univ (Set.Ioi 0) := by
    rw [isEvolutionPDESolution1D_iff]; intro x _ t ht
    have htt₀ : 0 < t + t₀ := by simpa [t₀] using (ht : 0 < t)
    obtain ⟨hrate, hτ_deriv, _, _, _⟩ := diffusion_steady_rates_scaling
      (A₀ := A₀) (B₀ := B₀) (Csteady := Csteady) (Gsteady := Gsteady) (t₀ := t₀)
      hA₀ hB₀_pos.ne' hC htt₀
    have hw_smooth : ContDiff ℝ ⊤ (Function.uncurry w) := by
      change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 ^ 2)))
      exact Real.contDiff_exp.comp (contDiff_fst.pow 2).neg
    have hiff := diffusion1D_rescaled_iff (A := A) (B := B) (τ := τ) (w := w) (x := x) (t := t)
      (mul_pos hA₀ (Real.exp_pos _)) (mul_pos hB₀_pos (Real.exp_pos _))
      (steady_exp_differentiableAt A₀ Csteady (τ t))
      (steady_exp_differentiableAt B₀ Gsteady (τ t))
      (steady_tau_differentiableAt hA₀ hC htt₀)
      (hw_smooth.differentiable (by simp)).differentiableAt hτ_deriv
    dsimp only at hiff; rw [hiff, deriv_const _ _, (hrate (τ t)).1, (hrate (τ t)).2]
    have hgauss := (diffusion1D_stationary_gaussian_iff zero_lt_one Gsteady Csteady).mpr
      ⟨by norm_num [Gsteady], by norm_num [Csteady]⟩
    simpa only [w, neg_mul, one_mul, zero_add] using hgauss (x / A (τ t))
  obtain ⟨_, _, _, _, hB4⟩ := diffusion_steady_rates_scaling
    (A₀ := A₀) (B₀ := B₀) (Csteady := Csteady) (Gsteady := Gsteady) (t₀ := t₀) (t := 4)
    hA₀ hB₀_pos.ne' hC (by norm_num [t₀] : (0 : ℝ) < 4 + t₀)
  have hB4_eq : B (τ 4) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
      (4 : ℝ) ^ (Gsteady / (2 * Csteady)) := by simpa only [B, τ, t₀, add_zero] using hB4
  exact ⟨hSol, by norm_num [Gsteady, Csteady], hB4_eq,
    hB4_eq ▸ steady_amp4_pow_ne hB₀_pos hA₀ hC (by norm_num [Gsteady])⟩

/-- 1D diffusion field network architecture: `ℝ² → ℝ` with two `tanh` hidden layers of width
`40`. -/
def diffusion1DFieldArch (L₁ : AffineLayer 2 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 1) : ANNChain 2 1 :=
  ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.single L₃))

lemma diffusion1DFieldArch_hiddenLength (L₁ : AffineLayer 2 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 1) : (diffusion1DFieldArch L₁ L₂ L₃).hiddenLength = 2 := by
  simp [diffusion1DFieldArch]
lemma diffusion1DFieldArch_hiddenDim (L₁ : AffineLayer 2 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 1) : (diffusion1DFieldArch L₁ L₂ L₃).hiddenDim = [40, 40] := by
  simp [diffusion1DFieldArch]
lemma diffusion1DFieldArch_hasPosDims (L₁ : AffineLayer 2 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 1) : (diffusion1DFieldArch L₁ L₂ L₃).HasPosDims := by
  simp [diffusion1DFieldArch]
theorem contDiff_diffusion1DFieldArch (L₁ : AffineLayer 2 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 1) :
    ContDiff ℝ ⊤ (Function.uncurry (realizeTanhField1D (diffusion1DFieldArch L₁ L₂ L₃))) :=
  contDiff_realizeTanhField1D (diffusion1DFieldArch L₁ L₂ L₃)

/-- 1D diffusion scaling-rate network architecture: `ℝ → ℝ²` with one `tanh` hidden layer of
width `5`. -/
def diffusion1DRateArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) : ANNChain 1 2 :=
  ANNChain.cons L₁ (ANNChain.single L₂)

lemma diffusion1DRateArch_hiddenLength (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion1DRateArch L₁ L₂).hiddenLength = 1 := by simp [diffusion1DRateArch]
lemma diffusion1DRateArch_hiddenDim (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion1DRateArch L₁ L₂).hiddenDim = [5] := by simp [diffusion1DRateArch]
lemma diffusion1DRateArch_hasPosDims (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion1DRateArch L₁ L₂).HasPosDims := by simp [diffusion1DRateArch]
theorem contDiff_diffusion1DRateArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    ContDiff ℝ ⊤ (realizeTanhParams (diffusion1DRateArch L₁ L₂)) :=
  contDiff_realizeTanhParams (diffusion1DRateArch L₁ L₂)

end Diffusion1D

/-! ### Case Study 2b: 2D Self-Similar Diffusion (Section 5.2.2) -/

section Diffusion2D

/-- Spatial 2D Laplacian operator `∂_{xx} u + ∂_{yy} u`. -/
noncomputable def diffusion2DOp (u : ℝ → ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  deriv (deriv (fun x ↦ u x η)) ξ + deriv (deriv (fun y ↦ u ξ y)) η

lemma diffusion2DOp_def (u : ℝ → ℝ → ℝ) (ξ η : ℝ) :
    diffusion2DOp u ξ η =
      deriv (deriv (fun x ↦ u x η)) ξ + deriv (deriv (fun y ↦ u ξ y)) η := by rfl

@[simp, grind =]
lemma diffusion2DOp_apply (u : ℝ → ℝ → ℝ) (ξ η : ℝ) :
    diffusion2DOp u ξ η =
      deriv (deriv (fun x ↦ u x η)) ξ + deriv (deriv (fun y ↦ u ξ y)) η := by rfl

private lemma deriv2_scale_axis {A : ℝ} (hA : 0 < A) (B : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    deriv (deriv (fun s ↦ B * f (s / A))) z = B * A ^ (-2 : ℝ) * deriv (deriv f) (z / A) := by
  have h1 : deriv (fun s ↦ B * f (s / A)) = fun s ↦ (B * A⁻¹) * deriv f (s / A) := by
    ext s; have h := deriv_comp_affine_div f hA.ne' 0 s
    simp only [sub_zero] at h; rw [deriv_const_mul_field, h]; ring
  have h := deriv_comp_affine_div (deriv f) hA.ne' 0 z; simp only [sub_zero] at h
  rw [h1, deriv_const_mul_field, h, show (-2 : ℝ) = -(2 : ℕ) by norm_num,
    Real.rpow_neg hA.le, Real.rpow_natCast, sq, mul_inv]; ring

/-- Isotropic scaling property of `diffusion2DOp` for `0 < A`. -/
theorem diffusion2DOp_scaling {A : ℝ} (hA : 0 < A) (B : ℝ) (w : ℝ → ℝ → ℝ) (x y : ℝ) :
    diffusion2DOp (fun x' y' ↦ B * w (x' / A) (y' / A)) x y =
      B * A ^ (-2 : ℝ) * diffusion2DOp w (x / A) (y / A) := by
  rw [diffusion2DOp_apply, deriv2_scale_axis hA B (fun s ↦ w s (y / A)) x,
    deriv2_scale_axis hA B (fun s ↦ w (x / A) s) y, diffusion2DOp_apply]; ring

/-- Isotropically rescaled 2D dynamic ansatz `B(τ(t)) * w(x / A(τ(t)), y / A(τ(t)), τ(t))`. -/
noncomputable def dynamicAnsatz2D (A B τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  B (τ t) * w (x / A (τ t)) (y / A (τ t)) (τ t)

lemma dynamicAnsatz2D_def (A B τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dynamicAnsatz2D A B τ w x y t = B (τ t) * w (x / A (τ t)) (y / A (τ t)) (τ t) := by rfl

@[simp, grind =]
lemma dynamicAnsatz2D_apply (A B τ : ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dynamicAnsatz2D A B τ w x y t = B (τ t) * w (x / A (τ t)) (y / A (τ t)) (τ t) := by rfl

/-- Exact `HasDerivAt` formula for `t ↦ dynamicAnsatz2D A B τ w x y t`. -/
theorem hasDerivAt_dynamicAnsatz2D {A B τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hA : A (τ t) ≠ 0) (hDiffA : DifferentiableAt ℝ A (τ t))
    (hDiffB : DifferentiableAt ℝ B (τ t)) (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2)
      ((x / A (τ t), y / A (τ t)), τ t)) :
    let s₀ := τ t
    let ξ := x / A s₀
    let η := y / A s₀
    HasDerivAt (dynamicAnsatz2D A B τ w x y)
      ((deriv B s₀ * w ξ η s₀ +
          B s₀ * (-(deriv A s₀ / A s₀) *
            (ξ * deriv (fun s ↦ w s η s₀) ξ + η * deriv (fun s ↦ w ξ s s₀) η) +
            deriv (w ξ η) s₀)) * deriv τ t) t := by
  intro s₀ ξ η
  have hdiv : ∀ c : ℝ, HasDerivAt (fun s ↦ c / A s) (-(deriv A s₀ / A s₀) * (c / A s₀)) s₀ :=
    fun c ↦ ((hasDerivAt_const s₀ c).div hDiffA.hasDerivAt hA).congr_deriv (by
      have hc : c = (c / A s₀) * A s₀ := (div_mul_cancel₀ c hA).symm
      rw [hc]; field_simp [hA]; ring)
  have hcurve : HasDerivAt (fun s : ℝ ↦ ((x / A s, y / A s), s))
      ((-(deriv A s₀ / A s₀) * ξ, -(deriv A s₀ / A s₀) * η), 1) s₀ :=
    ((hdiv x).prodMk (hdiv y)).prodMk (hasDerivAt_id s₀)
  have hw_comp : HasDerivAt (fun s ↦ w (x / A s) (y / A s) s)
      ((fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2) ((ξ, η), s₀))
        ((-(deriv A s₀ / A s₀) * ξ, -(deriv A s₀ / A s₀) * η), 1)) s₀ :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2)
      (f := fun s : ℝ ↦ ((x / A s, y / A s), s)) s₀ hDiffw.hasFDerivAt hcurve rfl
  have hw_tau : HasDerivAt (fun s ↦ w (x / A s) (y / A s) s)
      (-(deriv A s₀ / A s₀) *
        (ξ * deriv (fun s ↦ w s η s₀) ξ + η * deriv (fun s ↦ w ξ s s₀) η) +
        deriv (w ξ η) s₀) s₀ :=
    hw_comp.congr_deriv (by rw [fderiv_uncurry3_apply hDiffw, mul_one]; ring)
  exact ((hDiffB.hasDerivAt.fun_mul hw_tau).congr_deriv (by simp only [s₀, ξ, η])).comp t
    hDiffτ.hasDerivAt

/-- Equivalence between the 2D diffusion PDE for `dynamicAnsatz2D A B τ w` (with
`∂_t τ = A(τ)^{-2}`) and the rescaled 2D diffusion PDE. -/
theorem diffusion2D_rescaled_iff {A B τ : ℝ → ℝ} {w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hA : 0 < A (τ t)) (hB : 0 < B (τ t))
    (hDiffA : DifferentiableAt ℝ A (τ t)) (hDiffB : DifferentiableAt ℝ B (τ t))
    (hDiffτ : DifferentiableAt ℝ τ t)
    (hDiffw : DifferentiableAt ℝ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2)
      ((x / A (τ t), y / A (τ t)), τ t))
    (hτ : deriv τ t = (A (τ t)) ^ (-2 : ℝ)) :
    let ξ := x / A (τ t)
    let η := y / A (τ t)
    deriv (dynamicAnsatz2D A B τ w x y) t =
        diffusion2DOp (fun x' y' ↦ dynamicAnsatz2D A B τ w x' y' t) x y ↔
      deriv (w ξ η) (τ t) + logRate B (τ t) * w ξ η (τ t) -
          logRate A (τ t) *
            (ξ * deriv (fun s ↦ w s η (τ t)) ξ + η * deriv (fun s ↦ w ξ s (τ t)) η) =
        diffusion2DOp (fun s₁ s₂ ↦ w s₁ s₂ (τ t)) ξ η := by
  intro ξ η
  rw [(hasDerivAt_dynamicAnsatz2D hA.ne' hDiffA hDiffB hDiffτ hDiffw).deriv, hτ]
  have hL : diffusion2DOp (fun x' y' ↦ dynamicAnsatz2D A B τ w x' y' t) x y =
      B (τ t) * (A (τ t)) ^ (-2 : ℝ) * diffusion2DOp (fun s₁ s₂ ↦ w s₁ s₂ (τ t)) ξ η := by
    simp only [dynamicAnsatz2D_apply]
    exact diffusion2DOp_scaling hA (B (τ t)) (fun s₁ s₂ ↦ w s₁ s₂ (τ t)) x y
  have hLHS :
      (deriv B (τ t) * w ξ η (τ t) +
          B (τ t) * (-(deriv A (τ t) / A (τ t)) *
            (ξ * deriv (fun s ↦ w s η (τ t)) ξ + η * deriv (fun s ↦ w ξ s (τ t)) η) +
            deriv (w ξ η) (τ t))) * (A (τ t)) ^ (-2 : ℝ) =
        B (τ t) * (A (τ t)) ^ (-2 : ℝ) *
          (deriv (w ξ η) (τ t) + logRate B (τ t) * w ξ η (τ t) -
            logRate A (τ t) *
              (ξ * deriv (fun s ↦ w s η (τ t)) ξ + η * deriv (fun s ↦ w ξ s (τ t)) η)) := by
    simp only [logRate_apply]; field_simp [hA.ne', hB.ne']; ring
  rw [hL, hLHS]; exact mul_right_inj' (mul_pos hB (Real.rpow_pos_of_pos hA _)).ne'

/-- 2D `L^2` template-mismatch functional on `[ξMin, ξMax] × [ηMin, ηMax]`. -/
noncomputable def templateMismatch2D (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ)
    (A B : ℝ) : ℝ :=
  ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, (w ξ η - B * T (ξ / A) (η / A)) ^ 2

lemma templateMismatch2D_def (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ) (A B : ℝ) :
    templateMismatch2D ξMin ξMax ηMin ηMax w T A B =
      ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, (w ξ η - B * T (ξ / A) (η / A)) ^ 2 := by rfl

/-- 2D amplitude orthogonality residual on `[ξMin, ξMax] × [ηMin, ηMax]`. -/
noncomputable def templateAmpResidual2D (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ) : ℝ :=
  ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, (w ξ η - T ξ η) * T ξ η

lemma templateAmpResidual2D_def (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ) :
    templateAmpResidual2D ξMin ξMax ηMin ηMax w T =
      ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, (w ξ η - T ξ η) * T ξ η := by rfl

/-- 2D scale orthogonality residual on `[ξMin, ξMax] × [ηMin, ηMax]`. -/
noncomputable def templateScaleResidual2D (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ) : ℝ :=
  ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax,
    (w ξ η - T ξ η) * (ξ * deriv (fun s ↦ T s η) ξ + η * deriv (fun s ↦ T ξ s) η)

lemma templateScaleResidual2D_def (ξMin ξMax ηMin ηMax : ℝ) (w T : ℝ → ℝ → ℝ) :
    templateScaleResidual2D ξMin ξMax ηMin ηMax w T =
      ∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax,
        (w ξ η - T ξ η) * (ξ * deriv (fun s ↦ T s η) ξ + η * deriv (fun s ↦ T ξ s) η) := by rfl

/-- Partial derivative of `templateMismatch2D` wrt amplitude `B` at `(A, B) = (1, 1)`. -/
theorem hasDerivAt_templateMismatch2D_B (ξMin ξMax ηMin ηMax : ℝ) {w T : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hT : ContDiff ℝ 1 (Function.uncurry T)) :
    HasDerivAt (fun B ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T 1 B)
      (-2 * templateAmpResidual2D ξMin ξMax ηMin ηMax w T) 1 := by
  have hw_c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ w q.2 q.1.2) :=
    hw.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hT_c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ T (q.2 / 1) (q.1.2 / 1)) :=
    hT.continuous.comp ((continuous_snd.div_const 1).prodMk
      ((continuous_snd.comp continuous_fst).div_const 1))
  have hB_c : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hd := hasDerivAt_doubleIntervalIntegral_of_contOn ξMin ξMax ηMin ηMax 1 (1 / 2)
    (by norm_num)
    (fun B η ξ ↦ (w ξ η - B * T (ξ / 1) (η / 1)) ^ 2)
    (fun B η ξ ↦ -2 * (w ξ η - B * T (ξ / 1) (η / 1)) * T (ξ / 1) (η / 1))
    ((hw_c.sub (hB_c.mul hT_c)).pow 2).continuousOn
    ((continuous_const.mul (hw_c.sub (hB_c.mul hT_c))).mul hT_c).continuousOn
    fun η _ ξ _ B _ ↦ by
      have h1 : HasDerivAt (fun q ↦ w ξ η - q * T (ξ / 1) (η / 1)) (-T (ξ / 1) (η / 1)) B := by
        simpa using (hasDerivAt_const B (w ξ η)).fun_sub
          ((hasDerivAt_id B).mul_const (T (ξ / 1) (η / 1)))
      exact (h1.fun_pow 2).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  rw [templateAmpResidual2D_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by simp only [div_one]; ring

/-- Partial derivative of `templateMismatch2D` wrt width `A` at `(A, B) = (1, 1)`. -/
theorem hasDerivAt_templateMismatch2D_A (ξMin ξMax ηMin ηMax : ℝ) {w T : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hT : ContDiff ℝ 1 (Function.uncurry T)) :
    HasDerivAt (fun A ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T A 1)
      (2 * templateScaleResidual2D ξMin ξMax ηMin ηMax w T) 1 := by
  let T₁ : ℝ → ℝ → ℝ := fun ξ η ↦ deriv (fun s ↦ T s η) ξ
  let T₂ : ℝ → ℝ → ℝ := fun ξ η ↦ deriv (fun s ↦ T ξ s) η
  have hT_diff : Differentiable ℝ (Function.uncurry T) := hT.differentiable one_ne_zero
  have hT₁_cont : Continuous (Function.uncurry T₁) := by
    have heq : Function.uncurry T₁ = fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry T) p) (1, 0) := by
      ext ⟨ξ, η⟩; change deriv (fun s ↦ T s η) ξ = (fderiv ℝ (Function.uncurry T) (ξ, η)) (1, 0)
      rw [fderiv_uncurry2_apply (hT_diff (ξ, η))]; ring
    rw [heq]
    exact (hT.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hT₂_cont : Continuous (Function.uncurry T₂) := by
    have heq : Function.uncurry T₂ = fun p : ℝ × ℝ ↦ (fderiv ℝ (Function.uncurry T) p) (0, 1) := by
      ext ⟨ξ, η⟩; change deriv (fun s ↦ T ξ s) η = (fderiv ℝ (Function.uncurry T) (ξ, η)) (0, 1)
      rw [fderiv_uncurry2_apply (hT_diff (ξ, η))]; ring
    rw [heq]
    exact (hT.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  set K := (Set.Icc ((1 : ℝ) - 1 / 2) (1 + 1 / 2) ×ˢ Set.uIcc ηMin ηMax) ×ˢ Set.uIcc ξMin ξMax
  have hA_ne : ∀ q ∈ K, q.1.1 ≠ 0 := fun q hq ↦ by linarith [hq.1.1.1]
  have hA2_ne : ∀ q ∈ K, q.1.1 ^ 2 ≠ 0 := fun q hq ↦ pow_ne_zero 2 (hA_ne q hq)
  have hA_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) K :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hξ_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.2) K := continuous_snd.continuousOn
  have hη_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) K :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hw_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.2 q.1.2) K :=
    (hw.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn
  have hT_c := hT.continuous.comp_continuousOn ((hξ_c.div hA_c hA_ne).prodMk (hη_c.div hA_c hA_ne))
  have hT₁_K := hT₁_cont.comp_continuousOn ((hξ_c.div hA_c hA_ne).prodMk (hη_c.div hA_c hA_ne))
  have hT₂_K := hT₂_cont.comp_continuousOn ((hξ_c.div hA_c hA_ne).prodMk (hη_c.div hA_c hA_ne))
  have hF_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      (w q.2 q.1.2 - 1 * T (q.2 / q.1.1) (q.1.2 / q.1.1)) ^ 2) K :=
    (hw_c.sub ((continuousOn_const (c := (1 : ℝ))).mul hT_c)).pow 2
  have hF'_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      -2 * (w q.2 q.1.2 - 1 * T (q.2 / q.1.1) (q.1.2 / q.1.1)) *
        (-(q.2 / q.1.1 ^ 2) * T₁ (q.2 / q.1.1) (q.1.2 / q.1.1) -
          (q.1.2 / q.1.1 ^ 2) * T₂ (q.2 / q.1.1) (q.1.2 / q.1.1))) K :=
    ((continuousOn_const (c := (-2 : ℝ))).mul
      (hw_c.sub ((continuousOn_const (c := (1 : ℝ))).mul hT_c))).mul
      (((hξ_c.div (hA_c.pow 2) hA2_ne).neg.mul hT₁_K).sub
        ((hη_c.div (hA_c.pow 2) hA2_ne).mul hT₂_K))
  have hd := hasDerivAt_doubleIntervalIntegral_of_contOn ξMin ξMax ηMin ηMax 1 (1 / 2)
    (by norm_num)
    (fun A η ξ ↦ (w ξ η - 1 * T (ξ / A) (η / A)) ^ 2)
    (fun A η ξ ↦ -2 * (w ξ η - 1 * T (ξ / A) (η / A)) *
      (-(ξ / A ^ 2) * T₁ (ξ / A) (η / A) - (η / A ^ 2) * T₂ (ξ / A) (η / A)))
    hF_c hF'_c fun η _ ξ _ A hA ↦ by
      have hAne : A ≠ 0 := by linarith [hA.1]
      have hdiv : ∀ c : ℝ, HasDerivAt (fun q : ℝ ↦ c / q) (-c / A ^ 2) A := fun c ↦
        ((hasDerivAt_const A c).div (hasDerivAt_id A) hAne).congr_deriv (by simp only [id]; ring)
      have hTA : HasDerivAt (fun q ↦ T (ξ / q) (η / q))
          (-(ξ / A ^ 2) * T₁ (ξ / A) (η / A) - (η / A ^ 2) * T₂ (ξ / A) (η / A)) A := by
        have hc := HasFDerivAt.comp_hasDerivAt_of_eq (l := Function.uncurry T)
          (f := fun q : ℝ ↦ (ξ / q, η / q)) A (hT_diff (ξ / A, η / A)).hasFDerivAt
          ((hdiv ξ).prodMk (hdiv η)) rfl
        refine hc.congr_deriv ?_
        rw [fderiv_uncurry2_apply (hT_diff (ξ / A, η / A))]; simp only [T₁, T₂]; ring
      exact (((hasDerivAt_const A (w ξ η)).fun_sub (hTA.const_mul 1)).fun_pow 2).congr_deriv
        (by ring)
  refine hd.congr_deriv ?_
  rw [templateScaleResidual2D_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by
    simp only [div_one, one_pow, one_mul, T₁, T₂]; ring

/-- Stationarity of `templateMismatch2D` wrt `(B, A)` at `(1, 1)` is equivalent to simultaneous
vanishing of the two 2D template orthogonality residuals. -/
theorem templateMismatch2D_critical_residuals_iff (ξMin ξMax ηMin ηMax : ℝ) {w T : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hT : ContDiff ℝ 1 (Function.uncurry T)) :
    (deriv (fun B ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T 1 B) 1 = 0 ∧
        deriv (fun A ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T A 1) 1 = 0) ↔
      (templateAmpResidual2D ξMin ξMax ηMin ηMax w T = 0 ∧
        templateScaleResidual2D ξMin ξMax ηMin ηMax w T = 0) := by
  rw [(hasDerivAt_templateMismatch2D_B ξMin ξMax ηMin ηMax hw hT).deriv,
    (hasDerivAt_templateMismatch2D_A ξMin ξMax ηMin ηMax hw hT).deriv]; simp [mul_eq_zero]

/-- Stationarity of `templateMismatch2D` wrt `(B, A)` at `(1, 1)` is equivalent to the two
explicit double-integral orthogonality conditions. -/
theorem templateMismatch2D_critical_iff (ξMin ξMax ηMin ηMax : ℝ) {w T : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hT : ContDiff ℝ 1 (Function.uncurry T)) :
    (deriv (fun B ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T 1 B) 1 = 0 ∧
        deriv (fun A ↦ templateMismatch2D ξMin ξMax ηMin ηMax w T A 1) 1 = 0) ↔
      ((∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax, (w ξ η - T ξ η) * T ξ η) = 0 ∧
        (∫ η in ηMin..ηMax, ∫ ξ in ξMin..ξMax,
          (w ξ η - T ξ η) * (ξ * deriv (fun s ↦ T s η) ξ + η * deriv (fun s ↦ T ξ s) η)) = 0) :=
  templateMismatch2D_critical_residuals_iff ξMin ξMax ηMin ηMax hw hT

/-- 2D diffusion initial/template profile `w(ξ, η, 0) = exp(-(|ξ| + |η|))`. -/
noncomputable def diffusion2DInitial (ξ η : ℝ) : ℝ := Real.exp (-(|ξ| + |η|))

lemma diffusion2DInitial_def (ξ η : ℝ) :
    diffusion2DInitial ξ η = Real.exp (-(|ξ| + |η|)) := by rfl

@[simp, grind =]
lemma diffusion2DInitial_apply (ξ η : ℝ) :
    diffusion2DInitial ξ η = Real.exp (-(|ξ| + |η|)) := by rfl

/-- `diffusion2DInitial` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_diffusion2DInitial : Continuous (Function.uncurry diffusion2DInitial) :=
  Real.continuous_exp.comp
    ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd)).neg

/-- `diffusion2DInitial` is symmetric in `ξ`. -/
theorem diffusion2DInitial_symm_fst (ξ η : ℝ) :
    diffusion2DInitial (-ξ) η = diffusion2DInitial ξ η := by simp [diffusion2DInitial_apply]

/-- `diffusion2DInitial` is symmetric in `η`. -/
theorem diffusion2DInitial_symm_snd (ξ η : ℝ) :
    diffusion2DInitial ξ (-η) = diffusion2DInitial ξ η := by simp [diffusion2DInitial_apply]

/-- `diffusion2DInitial` is `C^∞` on the open quadrant `(0, 4) × (0, 4)`. -/
theorem contDiffOn_diffusion2DInitial :
    ContDiffOn ℝ ⊤ (Function.uncurry diffusion2DInitial) (Set.Ioo 0 4 ×ˢ Set.Ioo 0 4) := by
  refine (Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd).neg).contDiffOn.congr fun p hp ↦ ?_
  change Real.exp (-(|p.1| + |p.2|)) = Real.exp (-(p.1 + p.2))
  rw [abs_of_pos hp.1.1, abs_of_pos hp.2.1]

/-- Stationary 2D Gaussian characterization: `exp(-γ (ξ^2 + η^2))` solves
`G w - C (ξ ∂_ξ w + η ∂_η w) = ∂_{ξξ} w + ∂_{ηη} w` everywhere on `ℝ^2` if and only if
`G = -4γ` and `C = 2γ`. -/
theorem diffusion2D_stationary_gaussian_iff {γ : ℝ} (hγ : 0 < γ) (G C : ℝ) :
    (∀ ξ η : ℝ,
        G * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) -
          C * (ξ * deriv (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2))) ξ +
            η * deriv (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2))) η) =
          diffusion2DOp (fun s₁ s₂ ↦ Real.exp (-γ * (s₁ ^ 2 + s₂ ^ 2))) ξ η) ↔
      (G = -4 * γ ∧ C = 2 * γ) := by
  have hfac : ∀ ξ η : ℝ,
      Real.exp (-γ * (ξ ^ 2 + η ^ 2)) = Real.exp (-γ * ξ ^ 2) * Real.exp (-γ * η ^ 2) :=
    fun ξ η ↦ by rw [← Real.exp_add]; congr 1; ring
  have hdx : ∀ ξ η : ℝ, deriv (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2))) ξ =
      -2 * γ * ξ * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) := fun ξ η ↦ by
    rw [show (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2))) =
        fun s ↦ Real.exp (-γ * s ^ 2) * Real.exp (-γ * η ^ 2) from funext (fun s ↦ hfac s η),
      deriv_mul_const_field, (gauss1D_deriv γ ξ).deriv, hfac ξ η]; ring
  have hdy : ∀ ξ η : ℝ, deriv (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2))) η =
      -2 * γ * η * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) := fun ξ η ↦ by
    rw [show (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2))) =
        fun s ↦ Real.exp (-γ * ξ ^ 2) * Real.exp (-γ * s ^ 2) from funext (fun s ↦ hfac ξ s),
      deriv_const_mul_field, (gauss1D_deriv γ η).deriv, hfac ξ η]; ring
  have hdxx : ∀ ξ η : ℝ, deriv (deriv (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2)))) ξ =
      (-2 * γ + 4 * γ ^ 2 * ξ ^ 2) * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) := fun ξ η ↦ by
    rw [show deriv (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2))) =
        fun s ↦ (-2 * γ * s * Real.exp (-γ * s ^ 2)) * Real.exp (-γ * η ^ 2)
      from funext fun s ↦ by rw [hdx s η, hfac s η]; ring,
      deriv_mul_const_field, (gauss1D_deriv2 γ ξ).deriv, hfac ξ η]; ring
  have hdyy : ∀ ξ η : ℝ, deriv (deriv (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2)))) η =
      (-2 * γ + 4 * γ ^ 2 * η ^ 2) * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) := fun ξ η ↦ by
    rw [show deriv (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2))) =
        fun s ↦ Real.exp (-γ * ξ ^ 2) * (-2 * γ * s * Real.exp (-γ * s ^ 2))
      from funext fun s ↦ by rw [hdy ξ s, hfac ξ s]; ring,
      deriv_const_mul_field, (gauss1D_deriv2 γ η).deriv, hfac ξ η]; ring
  constructor
  · intro h
    have h0 := h 0 0; rw [hdx 0 0, hdy 0 0, diffusion2DOp_apply, hdxx 0 0, hdyy 0 0] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      Real.exp_zero, mul_one, sub_zero] at h0
    have hG : G = -4 * γ := by linarith
    have h1 := h 1 0; rw [hdx 1 0, hdy 1 0, diffusion2DOp_apply, hdxx 1 0, hdyy 1 0, hG] at h1
    have hpoly := mul_right_cancel₀ (Real.exp_pos _).ne' (by linear_combination h1 :
      (-4 * γ + 2 * γ * C) * Real.exp (-γ * (1 ^ 2 + 0 ^ 2)) =
        (-4 * γ + 4 * γ ^ 2) * Real.exp (-γ * (1 ^ 2 + 0 ^ 2)))
    exact ⟨hG, mul_left_cancel₀ (by positivity : 2 * γ ≠ 0) (by linarith)⟩
  · rintro ⟨rfl, rfl⟩ ξ η; rw [hdx ξ η, hdy ξ η, diffusion2DOp_apply, hdxx ξ η, hdyy ξ η]; ring

/-- The 2D stationary Gaussian rate ratio satisfies `G / C = -2` and `G / (2 * C) = -1`. -/
theorem diffusion2D_stationary_gaussian_ratio {γ : ℝ} (hγ : 0 < γ) {G C : ℝ}
    (h : ∀ ξ η : ℝ,
      G * Real.exp (-γ * (ξ ^ 2 + η ^ 2)) -
        C * (ξ * deriv (fun s ↦ Real.exp (-γ * (s ^ 2 + η ^ 2))) ξ +
          η * deriv (fun s ↦ Real.exp (-γ * (ξ ^ 2 + s ^ 2))) η) =
        diffusion2DOp (fun s₁ s₂ ↦ Real.exp (-γ * (s₁ ^ 2 + s₂ ^ 2))) ξ η) :
    G / C = -2 ∧ G / (2 * C) = -1 := by
  obtain ⟨rfl, rfl⟩ := (diffusion2D_stationary_gaussian_iff hγ G C).mp h
  constructor <;> field_simp [hγ.ne'] <;> ring

/-- Erratum counterexample for the 2D diffusion amplitude scaling exponent sign: on the exact 2D
Gaussian fundamental solution (`A₀ = 2`, `B₀ = (4π)⁻¹`, `C_steady = 2`, `G_steady = -4`, `t₀ = 0`,
`w(ξ, η, τ) = exp(-(ξ^2 + η^2))`), `dynamicAnsatz2D` solves the 2D diffusion PDE on `ℝ^2 × (0, ∞)`
and has amplitude exponent `G_steady / (2 C_steady) = -1`, whereas at `t = 4` the literal
`-G_steady / (2 C_steady)` gives `+1` and produces the wrong amplitude. -/
theorem erratum_diffusion2D_amplitude_exponent_sign_counterexample :
    let A₀ : ℝ := 2
    let B₀ : ℝ := (4 * Real.pi)⁻¹
    let Csteady : ℝ := 2
    let Gsteady : ℝ := -4
    let t₀ : ℝ := 0
    let A : ℝ → ℝ := fun s ↦ A₀ * Real.exp (Csteady * s)
    let B : ℝ → ℝ := fun s ↦ B₀ * Real.exp (Gsteady * s)
    let τ : ℝ → ℝ := fun s ↦ (1 / (2 * Csteady)) * Real.log ((2 * Csteady / A₀ ^ 2) * (s + t₀))
    let w : ℝ → ℝ → ℝ → ℝ := fun ξ η _ ↦ Real.exp (-(ξ ^ 2 + η ^ 2))
    (∀ x y : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (dynamicAnsatz2D A B τ w x y) t =
          diffusion2DOp (fun x' y' ↦ dynamicAnsatz2D A B τ w x' y' t) x y) ∧
      Gsteady / (2 * Csteady) = -1 ∧
      B (τ 4) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (Gsteady / (2 * Csteady)) ∧
      B (τ 4) ≠ B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
        (4 : ℝ) ^ (-Gsteady / (2 * Csteady)) := by
  intro A₀ B₀ Csteady Gsteady t₀ A B τ w
  have hA₀ : 0 < A₀ := by norm_num [A₀]
  have hB₀_pos : 0 < B₀ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hC : 0 < Csteady := by norm_num [Csteady]
  have hSol : ∀ x y : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (dynamicAnsatz2D A B τ w x y) t =
        diffusion2DOp (fun x' y' ↦ dynamicAnsatz2D A B τ w x' y' t) x y := by
    intro x y t ht
    have htt₀ : 0 < t + t₀ := by simpa [t₀] using (ht : 0 < t)
    obtain ⟨hrate, hτ_deriv, _, _, _⟩ := diffusion_steady_rates_scaling
      (A₀ := A₀) (B₀ := B₀) (Csteady := Csteady) (Gsteady := Gsteady) (t₀ := t₀)
      hA₀ hB₀_pos.ne' hC htt₀
    have hw_smooth : ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦ w p.1.1 p.1.2 p.2) := by
      change ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦ Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2)))
      exact Real.contDiff_exp.comp
        (((contDiff_fst.comp contDiff_fst).pow 2).add
          ((contDiff_snd.comp contDiff_fst).pow 2)).neg
    have hiff := diffusion2D_rescaled_iff (A := A) (B := B) (τ := τ) (w := w)
      (x := x) (y := y) (t := t) (mul_pos hA₀ (Real.exp_pos _))
      (mul_pos hB₀_pos (Real.exp_pos _)) (steady_exp_differentiableAt A₀ Csteady (τ t))
      (steady_exp_differentiableAt B₀ Gsteady (τ t))
      (steady_tau_differentiableAt hA₀ hC htt₀)
      (hw_smooth.differentiable (by simp)).differentiableAt hτ_deriv
    dsimp only at hiff; rw [hiff, deriv_const _ _, (hrate (τ t)).1, (hrate (τ t)).2]
    have hgauss := (diffusion2D_stationary_gaussian_iff zero_lt_one Gsteady Csteady).mpr
      ⟨by norm_num [Gsteady], by norm_num [Csteady]⟩
    simpa only [w, neg_mul, one_mul, zero_add] using hgauss (x / A (τ t)) (y / A (τ t))
  obtain ⟨_, _, _, _, hB4⟩ := diffusion_steady_rates_scaling
    (A₀ := A₀) (B₀ := B₀) (Csteady := Csteady) (Gsteady := Gsteady) (t₀ := t₀) (t := 4)
    hA₀ hB₀_pos.ne' hC (by norm_num [t₀] : (0 : ℝ) < 4 + t₀)
  have hB4_eq : B (τ 4) = B₀ * (Real.sqrt (2 * Csteady) / A₀) ^ (Gsteady / Csteady) *
      (4 : ℝ) ^ (Gsteady / (2 * Csteady)) := by simpa only [B, τ, t₀, add_zero] using hB4
  exact ⟨hSol, by norm_num [Gsteady, Csteady], hB4_eq,
    hB4_eq ▸ steady_amp4_pow_ne hB₀_pos hA₀ hC (by norm_num [Gsteady])⟩

/-- 2D diffusion field network architecture: `ℝ³ → ℝ` with three `tanh` hidden layers of width
`40`. -/
def diffusion2DFieldArch (L₁ : AffineLayer 3 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 40) (L₄ : AffineLayer 40 1) : ANNChain 3 1 :=
  ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.cons L₃ (ANNChain.single L₄)))

lemma diffusion2DFieldArch_hiddenLength (L₁ : AffineLayer 3 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 40) (L₄ : AffineLayer 40 1) :
    (diffusion2DFieldArch L₁ L₂ L₃ L₄).hiddenLength = 3 := by simp [diffusion2DFieldArch]
lemma diffusion2DFieldArch_hiddenDim (L₁ : AffineLayer 3 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 40) (L₄ : AffineLayer 40 1) :
    (diffusion2DFieldArch L₁ L₂ L₃ L₄).hiddenDim = [40, 40, 40] := by simp [diffusion2DFieldArch]
lemma diffusion2DFieldArch_hasPosDims (L₁ : AffineLayer 3 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 40) (L₄ : AffineLayer 40 1) :
    (diffusion2DFieldArch L₁ L₂ L₃ L₄).HasPosDims := by simp [diffusion2DFieldArch]
theorem contDiff_diffusion2DFieldArch (L₁ : AffineLayer 3 40) (L₂ : AffineLayer 40 40)
    (L₃ : AffineLayer 40 40) (L₄ : AffineLayer 40 1) :
    ContDiff ℝ ⊤ (fun p : (ℝ × ℝ) × ℝ ↦
      realizeTanhField2D (diffusion2DFieldArch L₁ L₂ L₃ L₄) p.1.1 p.1.2 p.2) :=
  contDiff_realizeTanhField2D (diffusion2DFieldArch L₁ L₂ L₃ L₄)

/-- 2D diffusion scaling-rate network architecture: `ℝ → ℝ²` with one `tanh` hidden layer of
width `5`. -/
def diffusion2DRateArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) : ANNChain 1 2 :=
  ANNChain.cons L₁ (ANNChain.single L₂)

lemma diffusion2DRateArch_hiddenLength (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion2DRateArch L₁ L₂).hiddenLength = 1 := by simp [diffusion2DRateArch]
lemma diffusion2DRateArch_hiddenDim (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion2DRateArch L₁ L₂).hiddenDim = [5] := by simp [diffusion2DRateArch]
lemma diffusion2DRateArch_hasPosDims (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    (diffusion2DRateArch L₁ L₂).HasPosDims := by simp [diffusion2DRateArch]
theorem contDiff_diffusion2DRateArch (L₁ : AffineLayer 1 5) (L₂ : AffineLayer 5 2) :
    ContDiff ℝ ⊤ (realizeTanhParams (diffusion2DRateArch L₁ L₂)) :=
  contDiff_realizeTanhParams (diffusion2DRateArch L₁ L₂)

end Diffusion2D

end Papers.arxiv_2509_15963
