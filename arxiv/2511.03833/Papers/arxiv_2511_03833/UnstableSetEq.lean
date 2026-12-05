module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Papers.arxiv_2511_03833.UnstableManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Global Unstable-Set Equality, Periodic Transport Bridge, and Ott–Antonsen Geometry

This module completes the global unstable-manifold identification and connecting bridges from
Section 2 of Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an
Unstable Manifold in the Continuum Limit"* (`arXiv:2511.03833v1`). All declarations live in
`namespace Papers.«arxiv-2511.03833»`:

1. **Direct periodic-to-continuum solution bridge**: every classical $2\pi$-periodic mean-field
   solution `IsPeriodicMeanFieldSolution T φ f` induces an almost-everywhere continuum-limit
   solution (`isContinuumLimitSolution_periodicShiftedInvCdf`), a scalar distributional
   continuum-limit solution (`isWeakContinuumLimitSolution_periodicShiftedInvCdf`), a
   globally continuous-in-time classical continuum-limit trajectory
   (`isClassicalContinuumLimitSolution_periodicContinuumTrajectory` and
   `isClassicalContinuumLimitSolution_periodicShiftedInvCdf`), and Lipschitz uniqueness on
   $[0, T] \times [0, 1]$ (`eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution`).
2. **Mean-field Ott–Antonsen geometry and boundary closed form**: genuine two-dimensional
   injectivity of `ottAntonsenDensity` on $[-\pi, \pi) \times (0, 1)$
   (`ottAntonsenDensity_injOn`), radial tangent derivative at $\beta = 0$
   (`hasDerivAt_ottAntonsenDensity_beta_zero`) spanning the unstable eigenspace of
   `kuramotoLinearizedCLM` at eigenvalue $\frac{1}{2}$
   (`span_ottAntonsenTangentLp_eq_eigenspace`), and the closed-form inverse formula at the
   boundary phases $\alpha = \pm\pi$ (`ottAntonsenInvCdf_pi_closed_form`).
3. **Exact global unstable-set equality**: via $\mathrm{SU}(1, 1)$ Dyson propagation of the
   Watanabe–Strogatz / Möbius phase flow and backward-time compactness, the global unstable set
   `Flow.unstableSet kuramotoContinuumFlow (incoherentTwistedStateMap q)` in $C([0, 1], \mathbb{R})$
   equals `continuumOAManifoldSet q` (`unstableSet_incoherentTwistedStateMap_eq`).

## Main declarations

* `periodicContinuumTrajectory`, `isContinuumLimitSolution_periodicShiftedInvCdf`,
  `isWeakContinuumLimitSolution_periodicShiftedInvCdf`,
  `isClassicalContinuumLimitSolution_periodicContinuumTrajectory`,
  `isClassicalContinuumLimitSolution_periodicShiftedInvCdf`,
  `eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution`,
  `eqOn_periodicShiftedInvCdf_of_isClassicalContinuumLimitSolution`: direct solution and
  uniqueness bridge from `PeriodicContinuum` to `EmpiricalContinuum`.
* `ottAntonsenDensity_injOn`, `hasDerivAt_ottAntonsenDensity_beta_zero`,
  `memLp_ottAntonsenTangent`, `ottAntonsenTangentLp`, `mem_eigenspace_ottAntonsenTangentLp`,
  `span_ottAntonsenTangentLp_eq_eigenspace`, `ottAntonsenInvCdf_pi_closed_form`: two-dimensional
  injectivity of $\mathcal{M}_{OA}$, tangent eigenspace span at $(2\pi)^{-1}$, and boundary
  $\alpha = \pm\pi$ closed-form inverse CDF.
* `kuramotoContinuumField_add_const`, `kuramotoContinuumFlow_add_const`,
  `kuramotoContinuumFlow_const`, `unstableSet_incoherentTwistedStateMap_eq`: constant-shift
  equivariance and exact global equality $W^{\mathrm{u}}(y_q) =
  \mathrm{continuumOAManifoldSet}(q)$ in $C([0, 1], \mathbb{R})$.

## Source correspondence

Anchored to `arXiv:2511.03833v1` (`main_result.tex`):
* Periodic transport solution and Lipschitz uniqueness (`\label{prop2}`, lines 98–113):
  `periodicContinuumTrajectory`, `isContinuumLimitSolution_periodicShiftedInvCdf`,
  `isWeakContinuumLimitSolution_periodicShiftedInvCdf`,
  `isClassicalContinuumLimitSolution_periodicContinuumTrajectory`,
  `isClassicalContinuumLimitSolution_periodicShiftedInvCdf`,
  `eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution`,
  `eqOn_periodicShiftedInvCdf_of_isClassicalContinuumLimitSolution`.
* Mean-field Ott–Antonsen parameterization, linearized unstable tangent space, and $\alpha = \pm\pi$
  inverse CDF (`\label{hom-MFL-Kura}`, lines 150–169, 185–191):
  `ottAntonsenDensity_injOn`, `hasDerivAt_ottAntonsenDensity_beta_zero`,
  `ottAntonsenTangentLp`, `span_ottAntonsenTangentLp_eq_eigenspace`,
  `ottAntonsenInvCdf_pi_closed_form`.
* Exact unstable manifold equality for $y_q$ (lines 308–318):
  `kuramotoContinuumField_add_const`, `kuramotoContinuumFlow_add_const`,
  `kuramotoContinuumFlow_const`, `unstableSet_incoherentTwistedStateMap_eq`.
-/

public section

namespace Papers.arxiv_2511_03833

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Real InnerProductSpace Topology NNReal

/-! ### Direct bridge from periodic mean-field solutions to `EmpiricalContinuum` -/

/-- Time-clamped periodic quantile trajectory $\tilde{x}_{\max(0, \min(t, T))}(\xi)$ extending
`periodicShiftedInvCdf 0 φ f` continuously outside $[0, T]$ as a global map on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def periodicContinuumTrajectory (T : ℝ) (φ f : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ :=
  periodicShiftedInvCdf 0 φ f (max 0 (min t T)) ξ

/-- Explicit formula for `periodicContinuumTrajectory`. -/
theorem periodicContinuumTrajectory_def (T : ℝ) (φ f : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    periodicContinuumTrajectory T φ f t ξ =
      periodicShiftedInvCdf 0 φ f (max 0 (min t T)) ξ := by rfl

/-- On $[0, T]$, `periodicContinuumTrajectory T φ f` coincides with `periodicShiftedInvCdf 0 φ f`.
-/
@[simp, grind =]
theorem periodicContinuumTrajectory_of_mem_Icc {T t : ℝ} (φ f : ℝ → ℝ → ℝ) (ξ : ℝ)
    (ht : t ∈ Set.Icc 0 T) :
    periodicContinuumTrajectory T φ f t ξ = periodicShiftedInvCdf 0 φ f t ξ := by
  rw [periodicContinuumTrajectory_def, min_eq_left ht.2, max_eq_right ht.1]

private lemma setIntegral_Icc_eq_intervalIntegral (g : ℝ → ℝ) :
    (∫ z in Set.Icc (0 : ℝ) 1, g z) = ∫ z in (0 : ℝ)..1, g z := by
  rw [← integral_unitLabelMeasure, integral_unitLabelMeasure_eq_intervalIntegral]

private lemma continuous_circularCdf_time {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (z : ℝ) :
    Continuous (fun s ↦ circularCdf (f s) z) := by
  rw [show (fun s ↦ circularCdf (f s) z) = fun s ↦ ∫ y in (0 : ℝ)..z, f s y from
    funext fun s ↦ circularCdf_eq_integral (f s) z]
  exact (contDiff_zero.2 hf).parametric_intervalIntegral.continuous

private lemma continuousOn_uncurry_periodicShiftedInvCdf {S : Set ℝ} {φ f : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (hf : Continuous (Function.uncurry f))
    (hdens : ∀ t ∈ S, IsPeriodicProbDensity (f t)) (a : ℝ) :
    ContinuousOn (Function.uncurry (periodicShiftedInvCdf a φ f)) (S ×ˢ Set.univ) := by
  rintro ⟨t, ξ⟩ ⟨htS, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x : ℝ → ℝ → ℝ := periodicShiftedInvCdf a φ f
  let G : ℝ → ℝ → ℝ := fun s z ↦ circularCdf (f s) z - periodicBoundaryDrift a φ f s
  have hG_cont : ∀ z, Continuous (fun s ↦ G s z) := fun z ↦
    (continuous_circularCdf_time hf z).sub (continuous_periodicBoundaryDrift a hφ hf)
  have hG_id : ∀ s ∈ S, ∀ η : ℝ, G s (x s η) = η := fun s hs η ↦ by
    dsimp [G, x]; rw [periodicShiftedInvCdf_def, circularCdf_circularInvCdf (hdens s hs)]; ring
  let z₁ : ℝ := x t ξ - ε / 2
  let z₂ : ℝ := x t ξ + ε / 2
  have hlt₁ : G t z₁ < ξ := by
    rw [← hG_id t htS ξ]; dsimp [G]
    linarith [strictMono_circularCdf (hdens t htS) (show z₁ < x t ξ by dsimp [z₁]; linarith)]
  have hlt₂ : ξ < G t z₂ := by
    rw [← hG_id t htS ξ]; dsimp [G]
    linarith [strictMono_circularCdf (hdens t htS) (show x t ξ < z₂ by dsimp [z₂]; linarith)]
  let δ₀ : ℝ := min (ξ - G t z₁) (G t z₂ - ξ) / 3
  have hδ₀ : 0 < δ₀ := div_pos (lt_min (sub_pos.mpr hlt₁) (sub_pos.mpr hlt₂)) (by norm_num)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hG_cont z₁).continuousAt δ₀ hδ₀
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hG_cont z₂).continuousAt δ₀ hδ₀
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
  rintro ⟨s, η⟩ ⟨hsS, -⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hη_dist : |η - ξ| < δ₀ := by
    simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hs_d₁ : dist s t < δ₁ :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_d₂ : dist s t < δ₂ :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hg₁ := abs_lt.mp (by simpa [Real.dist_eq] using hb₁ hs_d₁)
  have hg₂ := abs_lt.mp (by simpa [Real.dist_eq] using hb₂ hs_d₂)
  have hη_gt : G s z₁ < G s (x s η) := by
    rw [hG_id s hsS η]
    have hm : δ₀ ≤ (ξ - G t z₁) / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [(abs_lt.mp hη_dist).1]
  have hη_lt : G s (x s η) < G s z₂ := by
    rw [hG_id s hsS η]
    have hm : δ₀ ≤ (G t z₂ - ξ) / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [(abs_lt.mp hη_dist).2]
  have hmono := strictMono_circularCdf (hdens s hsS)
  have hx_gt : z₁ < x s η := by by_contra! hle; dsimp [G] at hη_gt; linarith [hmono.monotone hle]
  have hx_lt : x s η < z₂ := by by_contra! hge; dsimp [G] at hη_lt; linarith [hmono.monotone hge]
  dsimp [Function.uncurry]; rw [Real.dist_eq, abs_lt]; dsimp [z₁, z₂] at hx_gt hx_lt
  exact ⟨by linarith, by linarith⟩

/-- Every classical $2\pi$-periodic mean-field solution `IsPeriodicMeanFieldSolution T φ f` induces
an almost-everywhere continuum-limit solution via `periodicShiftedInvCdf 0 φ f`. -/
theorem isContinuumLimitSolution_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) :
    IsContinuumLimitSolution T φ (circularInvCdf (f 0)) (periodicShiftedInvCdf 0 φ f) := by
  have hsol' := isPeriodicMeanFieldSolution_iff.mp hsol
  rw [isContinuumLimitSolution_iff]
  refine ⟨hsol'.1, fun ξ _ ↦ ?_, fun ξ _ ↦ ?_⟩
  · rw [periodicShiftedInvCdf_def, periodicBoundaryDrift_self, add_zero]
  · filter_upwards [ae_hasDerivAt_periodicShiftedInvCdf hsol 0 ξ] with t ht
    rwa [setIntegral_Icc_eq_intervalIntegral]

/-- Every classical $2\pi$-periodic mean-field solution `IsPeriodicMeanFieldSolution T φ f` induces
a scalar distributional continuum-limit solution on $(0, T)$ via `periodicShiftedInvCdf 0 φ f`. -/
theorem isWeakContinuumLimitSolution_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) :
    IsWeakContinuumLimitSolution T φ (periodicShiftedInvCdf 0 φ f) := by
  have hsol' := isPeriodicMeanFieldSolution_iff.mp hsol
  rw [isWeakContinuumLimitSolution_iff]
  refine ⟨hsol'.1, fun ξ _ ↦ ?_⟩
  simpa only [setIntegral_Icc_eq_intervalIntegral] using
    hasWeakLineDerivOn_periodicShiftedInvCdf hsol 0 ξ

/-- Every classical $2\pi$-periodic mean-field solution `IsPeriodicMeanFieldSolution T φ f` induces
a classical continuum-limit solution via the time-clamped trajectory
`periodicContinuumTrajectory T φ f` (which agrees with `periodicShiftedInvCdf 0 φ f` on
$[0, T] \times \mathbb{R}$). -/
theorem isClassicalContinuumLimitSolution_periodicContinuumTrajectory {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) :
    IsClassicalContinuumLimitSolution T φ (circularInvCdf (f 0))
      (periodicContinuumTrajectory T φ f) := by
  obtain ⟨hT, hφ_cont, -, hf_cdiff, hdens, -, -⟩ := isPeriodicMeanFieldSolution_iff.mp hsol
  have hcontOn := continuousOn_uncurry_periodicShiftedInvCdf hφ_cont hf_cdiff.continuous hdens 0
  let clampProd : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min p.1 T), p.2)
  have hclamp_cont : Continuous clampProd :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  have hcont_all : Continuous (Function.uncurry (periodicContinuumTrajectory T φ f)) := by
    rw [show Function.uncurry (periodicContinuumTrajectory T φ f) =
        Function.uncurry (periodicShiftedInvCdf 0 φ f) ∘ clampProd from
      funext fun ⟨t, ξ⟩ ↦ periodicContinuumTrajectory_def T φ f t ξ]
    exact hcontOn.comp_continuous hclamp_cont fun _ ↦
      ⟨⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩, trivial⟩
  rw [isClassicalContinuumLimitSolution_iff]
  refine ⟨hT, hcont_all.measurable, fun ξ _ ↦ ?_,
    fun ξ _ ↦ hcont_all.comp (continuous_id.prodMk continuous_const), fun ξ _ t ht ↦ ?_⟩
  · rw [periodicContinuumTrajectory_of_mem_Icc φ f ξ ⟨le_rfl, hT.le⟩, periodicShiftedInvCdf_def,
      periodicBoundaryDrift_self, add_zero]
  · have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hev : (fun s ↦ periodicContinuumTrajectory T φ f s ξ) =ᶠ[nhds t]
        fun s ↦ periodicShiftedInvCdf 0 φ f s ξ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact periodicContinuumTrajectory_of_mem_Icc φ f ξ ⟨hs.1.le, hs.2.le⟩
    rw [setIntegral_Icc_eq_intervalIntegral]
    simp only [periodicContinuumTrajectory_of_mem_Icc φ f _ ht_Icc]
    exact (hasDerivAt_periodicShiftedInvCdf hsol 0 ξ ht).congr_of_eventuallyEq hev

/-- When $f_t$ is a periodic probability density for every $t \in \mathbb{R}$, the unclamped map
`periodicShiftedInvCdf 0 φ f` itself satisfies `IsClassicalContinuumLimitSolution`. -/
theorem isClassicalContinuumLimitSolution_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f)
    (hdens : ∀ t : ℝ, IsPeriodicProbDensity (f t)) :
    IsClassicalContinuumLimitSolution T φ (circularInvCdf (f 0))
      (periodicShiftedInvCdf 0 φ f) := by
  obtain ⟨hT, hφ_cont, -, hf_cdiff, -, -, -⟩ := isPeriodicMeanFieldSolution_iff.mp hsol
  have hcontOn := continuousOn_uncurry_periodicShiftedInvCdf (S := Set.univ) hφ_cont
    hf_cdiff.continuous (fun t _ ↦ hdens t) 0
  have hcont_all : Continuous (Function.uncurry (periodicShiftedInvCdf 0 φ f)) :=
    continuousOn_univ.mp (by simpa only [univ_prod_univ] using hcontOn)
  rw [isClassicalContinuumLimitSolution_iff]
  refine ⟨hT, hcont_all.measurable, fun ξ _ ↦ ?_,
    fun ξ _ ↦ hcont_all.comp (continuous_id.prodMk continuous_const), fun ξ _ t ht ↦ ?_⟩
  · rw [periodicShiftedInvCdf_def, periodicBoundaryDrift_self, add_zero]
  · rw [setIntegral_Icc_eq_intervalIntegral]; exact hasDerivAt_periodicShiftedInvCdf hsol 0 ξ ht

/-- **Weak uniqueness for the periodic quantile continuum-limit trajectory.** When $\phi$ is
globally Lipschitz, any bounded continuous-in-time scalar distributional solution $x$ on
$[0, T] \times [0, 1]$ with initial profile `circularInvCdf (f 0)` agrees with
`periodicShiftedInvCdf 0 φ f` everywhere on $[0, T] \times [0, 1]$. -/
theorem eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution {T : ℝ} {K : ℝ≥0}
    {φ f x : ℝ → ℝ → ℝ} (hsol : IsPeriodicMeanFieldSolution T φ f)
    (hφ : LipschitzWith K (Function.uncurry φ))
    (hx : IsWeakContinuumLimitSolution T φ x)
    (hmeas : ∀ t ∈ Set.Icc 0 T, AEStronglyMeasurable (x t) unitLabelMeasure)
    (hcont : ∀ ξ ∈ Set.Icc 0 1, ContinuousOn (fun t ↦ x t ξ) (Set.Icc 0 T))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 1, ‖x t ξ‖ ≤ M)
    (hinit : ∀ ξ ∈ Set.Icc 0 1, x 0 ξ = circularInvCdf (f 0) ξ) :
    ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 1, x t ξ = periodicShiftedInvCdf 0 φ f t ξ := by
  obtain ⟨-, hφ_cont, -, hf_cdiff, hdens, -, -⟩ := isPeriodicMeanFieldSolution_iff.mp hsol
  have hcontOn := continuousOn_uncurry_periodicShiftedInvCdf hφ_cont hf_cdiff.continuous hdens 0
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hcontOn.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨M₁, hM₁⟩ := hbdd
  refine eqOn_of_isWeakContinuumLimitSolution hφ hx
    (isWeakContinuumLimitSolution_periodicShiftedInvCdf hsol) hmeas
    (fun t ht ↦ ?_) hcont (fun ξ _ ↦ ?_) ⟨max M₁ M₂, fun t ht ξ hξ ↦ ?_⟩ (fun ξ hξ ↦ ?_)
  · have hc : Continuous (periodicShiftedInvCdf 0 φ f t) :=
      hcontOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
    exact hc.aestronglyMeasurable
  · exact hcontOn.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
  · exact ⟨(hM₁ t ht ξ hξ).trans (le_max_left _ _),
      (hM₂ (t, ξ) ⟨ht, hξ⟩).trans (le_max_right _ _)⟩
  · rw [hinit ξ hξ, periodicShiftedInvCdf_def, periodicBoundaryDrift_self, add_zero]

/-- **Classical uniqueness for the periodic quantile continuum-limit trajectory.** Under Lipschitz
$\phi$, every bounded classical continuum-limit solution with initial profile `circularInvCdf (f 0)`
coincides with `periodicShiftedInvCdf 0 φ f` on $[0, T] \times [0, 1]$. -/
theorem eqOn_periodicShiftedInvCdf_of_isClassicalContinuumLimitSolution {T : ℝ} {K : ℝ≥0}
    {φ f x : ℝ → ℝ → ℝ} (hsol : IsPeriodicMeanFieldSolution T φ f)
    (hφ : LipschitzWith K (Function.uncurry φ))
    (hx : IsClassicalContinuumLimitSolution T φ (circularInvCdf (f 0)) x)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 1, ‖x t ξ‖ ≤ M) :
    ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Set.Icc 0 1, x t ξ = periodicShiftedInvCdf 0 φ f t ξ := by
  have hx' := isClassicalContinuumLimitSolution_iff.mp hx
  exact eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution hsol hφ
    (hx.isWeakContinuumLimitSolution hφ.continuous hbdd)
    (fun t _ ↦ (hx'.2.1.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun ξ hξ ↦ (hx'.2.2.2.1 ξ hξ).continuousOn) hbdd hx'.2.2.1

/-! ### Mean-field Ott–Antonsen injectivity, tangent eigenspace, and $\alpha = \pm\pi$ inverse -/

/-- Genuine two-dimensional parameterization of the mean-field Ott–Antonsen manifold:
$(\alpha, \beta) \mapsto f_{\alpha, \beta}$ is injective on $[-\pi, \pi) \times (0, 1)$. -/
theorem ottAntonsenDensity_injOn :
    Set.InjOn (fun p : ℝ × ℝ ↦ ottAntonsenDensity p.1 p.2)
      (Set.Ico (-Real.pi) Real.pi ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rintro ⟨α₁, β₁⟩ ⟨hα₁, hβ₁⟩ ⟨α₂, β₂⟩ ⟨hα₂, hβ₂⟩ heq
  have habs₁ : |β₁| < 1 := by rw [abs_of_pos hβ₁.1]; exact hβ₁.2
  have habs₂ : |β₂| < 1 := by rw [abs_of_pos hβ₂.1]; exact hβ₂.2
  have hsin_all : ∀ θ : ℝ, β₁ * Real.sin (θ + α₁) = β₂ * Real.sin (θ + α₂) := fun θ ↦ by
    have h1 := integral_ottAntonsenDensity_mul_sin_sub habs₁ α₁ θ
    have h2 := integral_ottAntonsenDensity_mul_sin_sub habs₂ α₂ θ
    dsimp only at heq; rw [heq] at h1; exact h1.symm.trans h2
  have hsin0 := hsin_all (-α₁)
  rw [neg_add_cancel, Real.sin_zero, mul_zero, show -α₁ + α₂ = α₂ - α₁ by ring] at hsin0
  have hsin_diff : Real.sin (α₂ - α₁) = 0 := (mul_eq_zero.mp hsin0.symm).resolve_left hβ₂.1.ne'
  have hcos_eq : β₁ = β₂ * Real.cos (α₂ - α₁) := by
    have h := hsin_all (Real.pi / 2 - α₁)
    rwa [show Real.pi / 2 - α₁ + α₁ = Real.pi / 2 by ring,
      show Real.pi / 2 - α₁ + α₂ = (α₂ - α₁) + Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one, Real.sin_add_pi_div_two] at h
  have hcos_sq : Real.cos (α₂ - α₁) ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq (α₂ - α₁); rw [hsin_diff] at hcs; linarith
  have hcos_one : Real.cos (α₂ - α₁) = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (Real.cos (α₂ - α₁)) 1 (by linarith) with h1 | h1
    · exact h1
    · exfalso; rw [h1] at hcos_eq; linarith [hβ₁.1, hβ₂.1]
  have hβ_eq : β₁ = β₂ := by rw [hcos_one, mul_one] at hcos_eq; exact hcos_eq
  have hα_sub := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hα₁.2, hα₂.1])
    (by linarith [hα₁.1, hα₂.2])).mp hcos_one
  exact Prod.ext (by linarith) hβ_eq

/-- Radial derivative of the Ott–Antonsen density at the incoherent equilibrium $\beta = 0$:
$\partial_\beta f_{\alpha, \beta}(\theta)\big|_{\beta = 0} = \pi^{-1}\cos(\alpha + \theta)$. -/
theorem hasDerivAt_ottAntonsenDensity_beta_zero (α θ : ℝ) :
    HasDerivAt (fun b ↦ ottAntonsenDensity α b θ) (Real.pi⁻¹ * Real.cos (α + θ)) 0 := by
  rw [show (fun b ↦ ottAntonsenDensity α b θ) =
      fun b ↦ (2 * Real.pi)⁻¹ * ((1 - b ^ 2) / (1 - 2 * b * Real.cos (α + θ) + b ^ 2)) from
    funext fun b ↦ by rw [ottAntonsenDensity_def, ottAntonsenDenom_def]]
  have hnum : HasDerivAt (fun b : ℝ ↦ 1 - b ^ 2) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun b : ℝ ↦ 1 - 2 * b * Real.cos (α + θ) + b ^ 2)
      (-2 * Real.cos (α + θ)) 0 := by
    have h1 : HasDerivAt (fun b : ℝ ↦ 1 - 2 * b * Real.cos (α + θ)) (-2 * Real.cos (α + θ)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (Real.cos (α + θ))).const_sub
        1).congr_deriv (by ring)
    exact (h1.add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
  refine ((hnum.div hden (by norm_num)).const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
  have := Real.pi_pos.ne'; field_simp; ring

/-- Square-integrability of the radial Ott–Antonsen tangent profile
$\theta \mapsto \pi^{-1}\cos(\alpha + \theta)$ on $[0, 2\pi]$. -/
theorem memLp_ottAntonsenTangent (α : ℝ) :
    MemLp (fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ)) 2
      (volume.restrict (Set.Icc 0 (2 * Real.pi))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hcont : Continuous (fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

/-- The $L^2([0, 2\pi])$ class of the radial Ott–Antonsen tangent profile
$\theta \mapsto \pi^{-1}\cos(\alpha + \theta)$ at the incoherent equilibrium $\beta = 0$. -/
noncomputable def ottAntonsenTangentLp (α : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 (2 * Real.pi))) :=
  (memLp_ottAntonsenTangent α).toLp (fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ))

/-- Explicit `MemLp.toLp` definition of `ottAntonsenTangentLp`. -/
theorem ottAntonsenTangentLp_def (α : ℝ) :
    ottAntonsenTangentLp α =
      (memLp_ottAntonsenTangent α).toLp (fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ)) := by rfl

/-- Almost-everywhere evaluation of `ottAntonsenTangentLp α` on $[0, 2\pi]$. -/
theorem ottAntonsenTangentLp_coeFn_ae (α : ℝ) :
    (ottAntonsenTangentLp α : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc 0 (2 * Real.pi))]
      fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ) :=
  (memLp_ottAntonsenTangent α).coeFn_toLp

/-- Every radial tangent vector `ottAntonsenTangentLp α` lies in the unstable eigenspace of
`kuramotoLinearizedCLM` at eigenvalue $\frac{1}{2}$. -/
theorem mem_eigenspace_ottAntonsenTangentLp (α : ℝ) :
    ottAntonsenTangentLp α ∈ Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
      (Lp ℝ 2 (volume.restrict (Set.Icc 0 (2 * Real.pi))))) (1 / 2 : ℝ) := by
  rw [Module.End.mem_eigenspace_iff]
  change kuramotoLinearizedCLM (ottAntonsenTangentLp α) = (1 / 2 : ℝ) • ottAntonsenTangentLp α
  rw [Lp.ext_iff]
  have hae := ottAntonsenTangentLp_coeFn_ae α
  have hae_Ioc : (ottAntonsenTangentLp α : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))]
      fun θ ↦ Real.pi⁻¹ * Real.cos (α + θ) :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae
  have hop_eq : ∀ θ : ℝ, kuramotoLinearizedOp (ottAntonsenTangentLp α) θ =
      (1 / 2 : ℝ) * (Real.pi⁻¹ * Real.cos (α + θ)) := fun θ ↦ by
    have hint_congr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (θ - φ) * (ottAntonsenTangentLp α : ℝ → ℝ) φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (θ - φ) * (Real.pi⁻¹ * Real.cos (α + φ)) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_congr_ae (Filter.Eventually.mono hae_Ioc fun φ hφ ↦ by
        dsimp only at hφ ⊢; rw [hφ])
    have hdecomp : (fun φ ↦ Real.pi⁻¹ * Real.cos (α + φ)) =
        (Real.pi⁻¹ * Real.cos α) • Real.cos + (-Real.pi⁻¹ * Real.sin α) • Real.sin :=
      funext fun φ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cos_add]; ring
    rw [kuramotoLinearizedOp_def, hint_congr, ← kuramotoLinearizedOp_def, hdecomp,
      kuramotoLinearizedOp_add ((Real.continuous_cos.const_smul _).intervalIntegrable _ _)
        ((Real.continuous_sin.const_smul _).intervalIntegrable _ _),
      kuramotoLinearizedOp_smul, kuramotoLinearizedOp_smul,
      kuramotoLinearizedOp_cos, kuramotoLinearizedOp_sin]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cos_add]; ring
  filter_upwards [kuramotoLinearizedCLM_coeFn_ae (ottAntonsenTangentLp α),
    Lp.coeFn_smul (1 / 2 : ℝ) (ottAntonsenTangentLp α), hae] with θ hclm hsmul hfn
  rw [hclm, hop_eq θ, hsmul, Pi.smul_apply, hfn, smul_eq_mul]

/-- The $L^2([0, 2\pi])$ tangent profiles $\theta \mapsto \pi^{-1}\cos(\alpha + \theta)$ for
$\alpha \in [-\pi, \pi]$ span the two-dimensional unstable eigenspace of `kuramotoLinearizedCLM`
at eigenvalue $\frac{1}{2}$. -/
theorem span_ottAntonsenTangentLp_eq_eigenspace :
    Submodule.span ℝ (ottAntonsenTangentLp '' Set.Icc (-Real.pi) Real.pi) =
      Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
        (Lp ℝ 2 (volume.restrict (Set.Icc 0 (2 * Real.pi))))) (1 / 2 : ℝ) := by
  let S := Submodule.span ℝ (ottAntonsenTangentLp '' Set.Icc (-Real.pi) Real.pi)
  let E := Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
    (Lp ℝ 2 (volume.restrict (Set.Icc 0 (2 * Real.pi))))) (1 / 2 : ℝ)
  have hE_fin : FiniteDimensional ℝ E := finiteDimensional_eigenspace_kuramotoLinearizedCLM
  have hSE : S ≤ E := Submodule.span_le.mpr <| by
    rintro _ ⟨α, -, rfl⟩; exact mem_eigenspace_ottAntonsenTangentLp α
  let v₀ := ottAntonsenTangentLp 0
  let v₁ := ottAntonsenTangentLp (-(Real.pi / 2))
  have hv₀_mem : v₀ ∈ S := Submodule.subset_span
    ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩
  have hv₁_mem : v₁ ∈ S := Submodule.subset_span
    ⟨-(Real.pi / 2), ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 (2 * Real.pi))
    let f : ℝ → ℝ := fun θ ↦ c 0 * (Real.pi⁻¹ * Real.cos θ) + c 1 * (Real.pi⁻¹ * Real.sin θ)
    have hf_ae : f =ᵐ[μ] 0 := by
      filter_upwards [Lp.coeFn_add (c 0 • v₀) (c 1 • v₁), Lp.coeFn_smul (c 0) v₀,
        Lp.coeFn_smul (c 1) v₁, Lp.coeFn_zero ℝ 2 μ,
        ottAntonsenTangentLp_coeFn_ae 0, ottAntonsenTangentLp_coeFn_ae (-(Real.pi / 2))]
        with θ hadd hs0 hs1 hz h0 h1
      have hval : ((c 0 • v₀ + c 1 • v₁ : Lp ℝ 2 μ) : ℝ → ℝ) θ =
          ((0 : Lp ℝ 2 μ) : ℝ → ℝ) θ := by rw [hc]
      rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hz, Pi.zero_apply] at hval
      dsimp only [v₀, v₁] at hval
      rw [h0, h1, zero_add, show -(Real.pi / 2) + θ = θ - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two] at hval
      simpa [f, smul_eq_mul] using hval
    have hint_zero : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi → ∫ θ in a..b, f θ = 0 := by
      intro a b ha hab hb
      have hsub_ab : Set.Ioc a b ⊆ Set.Icc 0 (2 * Real.pi) :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)
      rw [intervalIntegral.integral_of_le hab,
        show (∫ θ in Set.Ioc a b, f θ) = ∫ _ in Set.Ioc a b, (0 : ℝ) from
          integral_congr_ae (ae_mono (Measure.restrict_mono hsub_ab le_rfl) hf_ae), integral_zero]
    have hanti : ∀ θ : ℝ, HasDerivAt
        (fun x ↦ c 0 * Real.pi⁻¹ * Real.sin x - c 1 * Real.pi⁻¹ * Real.cos x) (f θ) θ := fun θ ↦
      (((Real.hasDerivAt_sin θ).const_mul (c 0 * Real.pi⁻¹)).sub
        ((Real.hasDerivAt_cos θ).const_mul (c 1 * Real.pi⁻¹))).congr_deriv (by dsimp [f]; ring)
    have hi1 := hint_zero le_rfl (by positivity) (by linarith [Real.pi_pos] : Real.pi / 2 ≤ _)
    have hi2 := hint_zero (a := Real.pi / 2) (b := Real.pi) (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hanti θ)
      ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _),
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero] at hi1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hanti θ)
      ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _),
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two] at hi2
    have hsum : (c 0 + c 1) * Real.pi⁻¹ = 0 := by linarith
    have hdiff : (-c 0 + c 1) * Real.pi⁻¹ = 0 := by linarith
    have hc12 := (mul_eq_zero.mp hsum).resolve_right (inv_ne_zero Real.pi_pos.ne')
    have hc21 := (mul_eq_zero.mp hdiff).resolve_right (inv_ne_zero Real.pi_pos.ne')
    intro i; fin_cases i <;> (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; linarith)
  let S₀ := Submodule.span ℝ (Set.range ![v₀, v₁])
  have hS₀_le : S₀ ≤ S := Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  have hrank_S₀ : Module.finrank ℝ S₀ = 2 := by rw [finrank_span_eq_card hli]; simp
  have hrank_E : Module.finrank ℝ E = 2 := finrank_eigenspace_kuramotoLinearizedCLM
  have hS_fin : Module.Finite ℝ S :=
    Module.Finite.of_injective (Submodule.inclusion hSE) (Submodule.inclusion_injective hSE)
  have hle1 : Module.finrank ℝ E ≤ Module.finrank ℝ S :=
    hrank_E.trans_le (hrank_S₀ ▸ Submodule.finrank_mono hS₀_le)
  exact Submodule.eq_of_le_of_finrank_eq hSE (le_antisymm (Submodule.finrank_mono hSE) hle1)

/-- Closed-form inverse distribution $F_{\pm\pi, \beta}^{-1}(\xi)$ at the boundary phases
$\alpha = \pi$ and $\alpha = -\pi$ for $\beta \in [0, 1)$ and $\xi \in (0, 1)$. -/
theorem ottAntonsenInvCdf_pi_closed_form {β ξ : ℝ} (hβ : β ∈ Set.Ico 0 1)
    (hξ : ξ ∈ Set.Ioo 0 1) :
    ottAntonsenInvCdf Real.pi β ξ =
      Real.pi + 2 * Real.arctan (((1 - β) / (1 + β)) * Real.tan (Real.pi * (ξ - 1 / 2))) ∧
    ottAntonsenInvCdf (-Real.pi) β ξ =
      Real.pi + 2 * Real.arctan (((1 - β) / (1 + β)) * Real.tan (Real.pi * (ξ - 1 / 2))) := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  have h1b : 1 - β ≠ 0 := (sub_pos.mpr hβ.2).ne'
  have h1pb : 1 + β ≠ 0 := by linarith [hβ.1]
  let u : ℝ := Real.pi * (ξ - 1 / 2)
  have hu_mem : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [u]; nlinarith [Real.pi_pos, hξ.1], by dsimp [u]; nlinarith [Real.pi_pos, hξ.2]⟩
  let ψ : ℝ := 2 * Real.arctan (((1 - β) / (1 + β)) * Real.tan u)
  have hψ_mem : ψ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by dsimp [ψ]; linarith [Real.neg_pi_div_two_lt_arctan (((1 - β) / (1 + β)) * Real.tan u)],
      by dsimp [ψ]; linarith [Real.arctan_lt_pi_div_two (((1 - β) / (1 + β)) * Real.tan u)]⟩
  have hhalf := ottAntonsenPhaseTerm_half_angle habs hψ_mem
  have htan : ((1 + β) / (1 - β)) * Real.tan (ψ / 2) = Real.tan u := by
    rw [show ψ / 2 = Real.arctan (((1 - β) / (1 + β)) * Real.tan u) by dsimp [ψ]; ring,
      Real.tan_arctan]; field_simp
  rw [htan, Real.arctan_tan hu_mem.1 hu_mem.2] at hhalf
  have hcdf_pi : ottAntonsenCdf Real.pi β (Real.pi + ψ) = ξ := by
    rw [ottAntonsenCdf_def, show Real.pi + ψ + Real.pi = ψ + 2 * Real.pi by ring,
      ottAntonsenPhaseTerm_periodic β ψ, ottAntonsenPhaseTerm_pi, sub_zero]
    have := Real.pi_pos.ne'; dsimp [u] at hhalf; field_simp; linarith
  have hneg_pi_eq : ottAntonsenInvCdf (-Real.pi) β ξ = Real.pi + ψ := by
    rw [ottAntonsenInvCdf_eq_iff habs]
    have hper := ottAntonsenCdf_periodic_alpha β (Real.pi + ψ) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
    exact hper.symm.trans hcdf_pi
  exact ⟨(ottAntonsenInvCdf_eq_iff habs).mpr hcdf_pi, hneg_pi_eq⟩

/-! ### Constant-shift equivariance and exact global unstable-set equality -/

/-- Constant phase shifts leave `kuramotoContinuumField` invariant. -/
theorem kuramotoContinuumField_add_const (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) :
    kuramotoContinuumField (v + ContinuousMap.const _ c) = kuramotoContinuumField v := by
  ext ξ
  rw [kuramotoContinuumField_apply, kuramotoContinuumField_apply, ContinuousMap.add_apply,
    ContinuousMap.const_apply]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le zero_le_one] at hz
  rw [Set.IccExtend_of_mem zero_le_one _ hz, Set.IccExtend_of_mem zero_le_one _ hz,
    ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring_nf

/-- Constant-shift equivariance of `kuramotoContinuumFlow`: shifting the initial profile by a
constant $c$ shifts the evolved profile at every time $t$ by the same constant $c$. -/
theorem kuramotoContinuumFlow_add_const (t : ℝ) (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ) :
    kuramotoContinuumFlow t (v + ContinuousMap.const _ c) =
      kuramotoContinuumFlow t v + ContinuousMap.const _ c := by
  let γ : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun s ↦ kuramotoContinuumFlow s v + ContinuousMap.const _ c
  have hderiv : ∀ s : ℝ, HasDerivAt γ (kuramotoContinuumField (γ s)) s := fun s ↦ by
    dsimp [γ]; rw [kuramotoContinuumField_add_const]
    exact (hasDerivAt_kuramotoContinuumFlow v s).add_const (ContinuousMap.const _ c)
  have heq := eq_kuramotoContinuumFlow_of_hasDerivAt hderiv t
  dsimp [γ] at heq; rw [kuramotoContinuumFlow.map_zero_apply] at heq; exact heq.symm

/-- Every synchronous constant state is a stationary fixed point of `kuramotoContinuumFlow`. -/
theorem kuramotoContinuumFlow_const (t c : ℝ) :
    kuramotoContinuumFlow t (ContinuousMap.const _ c) = ContinuousMap.const _ c := by
  let zMap : C(Set.Icc (0 : ℝ) 1, ℝ) := 0
  have hzero_field : kuramotoContinuumField zMap = 0 := by
    ext ξ
    rw [kuramotoContinuumField_apply, ContinuousMap.zero_apply]
    dsimp only [zMap]
    have hcongr : (∫ z in (0 : ℝ)..1,
        Real.sin (Set.IccExtend zero_le_one (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) z - 0)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le zero_le_one] at hz
      rw [Set.IccExtend_of_mem zero_le_one _ hz, ContinuousMap.zero_apply, sub_zero, Real.sin_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hzero_flow : kuramotoContinuumFlow t 0 = 0 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ zMap) (kuramotoContinuumField zMap) s :=
      fun s ↦ by rw [hzero_field]; exact hasDerivAt_const s zMap
    exact (eq_kuramotoContinuumFlow_of_hasDerivAt hd t).symm
  rw [show (ContinuousMap.const _ c : C(Set.Icc (0 : ℝ) 1, ℝ)) = 0 + ContinuousMap.const _ c by
    rw [zero_add], kuramotoContinuumFlow_add_const, hzero_flow, zero_add]

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I))
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x ↦ by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).mul_const
      Complex.I).cexp
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hd x).hasDerivWithinAt)
    (fun x _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

private noncomputable def kuramotoOrderParam (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) : ℂ :=
  ∫ z in (0 : ℝ)..1,
    Complex.exp (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z : ℝ) : ℂ) * Complex.I)

private lemma kuramotoOrderParam_def (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    kuramotoOrderParam u t = ∫ z in (0 : ℝ)..1,
      Complex.exp (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z : ℝ) : ℂ) *
        Complex.I) := rfl

private lemma continuous_kuramotoOrderParam (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (kuramotoOrderParam u) := by
  have hflow_cont : Continuous (fun t ↦ kuramotoContinuumFlow t u) :=
    kuramotoContinuumFlow.continuous continuous_id continuous_const
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hflow_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have hc₁ : Continuous (Set.IccExtend zero_le_one (kuramotoContinuumFlow t u)) :=
    (kuramotoContinuumFlow t u).continuous.comp continuous_projIcc
  have hc₂ : Continuous (Set.IccExtend zero_le_one (kuramotoContinuumFlow t₀ u)) :=
    (kuramotoContinuumFlow t₀ u).continuous.comp continuous_projIcc
  rw [dist_eq_norm, kuramotoOrderParam_def, kuramotoOrderParam_def,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hbnd : ∀ z ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z : ℝ) : ℂ) *
          Complex.I) -
        Complex.exp (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t₀ u) z : ℝ) : ℂ) *
          Complex.I)‖ ≤
      dist (kuramotoContinuumFlow t u) (kuramotoContinuumFlow t₀ u) := fun z _ ↦
    (norm_exp_ofReal_mul_I_sub_le _ _).trans <| by
      simpa [Set.IccExtend, Real.dist_eq] using ContinuousMap.dist_apply_le_dist
        (f := kuramotoContinuumFlow t u) (g := kuramotoContinuumFlow t₀ u)
        (Set.projIcc 0 1 zero_le_one z)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [sub_zero, abs_one, mul_one] at hint
  exact hint.trans_lt (hball ht)

private lemma norm_kuramotoOrderParam_le_one (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    ‖kuramotoOrderParam u t‖ ≤ 1 := by
  rw [kuramotoOrderParam_def]
  have hbnd : ∀ z ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z : ℝ) : ℂ) *
        Complex.I)‖ ≤ 1 := fun z _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbnd

private lemma hasDerivAt_kuramotoContinuumFlow_eval (u : C(Set.Icc (0 : ℝ) 1, ℝ))
    (ξ : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoContinuumFlow s u ξ)
      (kuramotoOrderParam u t *
        Complex.exp (-(kuramotoContinuumFlow t u ξ : ℂ) * Complex.I)).im t := by
  have heval := (ContinuousMap.evalCLM ℝ ξ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_kuramotoContinuumFlow u t)
  refine heval.congr_deriv ?_
  rw [ContinuousMap.evalCLM_apply, kuramotoContinuumField_apply, kuramotoOrderParam_def]
  have hc : Continuous (Set.IccExtend zero_le_one (kuramotoContinuumFlow t u)) :=
    (kuramotoContinuumFlow t u).continuous.comp continuous_projIcc
  let eξ : ℂ := Complex.exp (-(kuramotoContinuumFlow t u ξ : ℂ) * Complex.I)
  have hsin : ∀ z : ℝ,
      Real.sin (Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z -
        kuramotoContinuumFlow t u ξ) =
      Complex.imCLM (Complex.exp
        (((Set.IccExtend zero_le_one (kuramotoContinuumFlow t u) z : ℝ) : ℂ) * Complex.I) * eξ) :=
    fun z ↦ by
      rw [Complex.imCLM_apply, ← Complex.exp_ofReal_mul_I_im]
      congr 1; dsimp [eξ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsin]
  rw [Complex.imCLM.intervalIntegral_comp_comm
    ((by dsimp [eξ]; fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const]
  rfl

private noncomputable def suGenCLM (a : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (((ContinuousLinearMap.mul ℝ ℂ a).comp Complex.conjCLE.toContinuousLinearMap).comp
    (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
  (((ContinuousLinearMap.mul ℝ ℂ a).comp Complex.conjCLE.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ))

private lemma suGenCLM_apply (a : ℂ) (v : ℂ × ℂ) :
    suGenCLM a v = (a * star v.2, a * star v.1) := by
  simp [suGenCLM]

private lemma lipschitzWith_suGenCLM : LipschitzWith 1 suGenCLM := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a - b)) fun v ↦ ?_
  change ‖suGenCLM a v - suGenCLM b v‖ ≤ ‖a - b‖ * ‖v‖
  rw [suGenCLM_apply, suGenCLM_apply]
  change max ‖a * star v.2 - b * star v.2‖ ‖a * star v.1 - b * star v.1‖ ≤
    ‖a - b‖ * max ‖v.1‖ ‖v.2‖
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_star, norm_star, max_comm ‖v.1‖ ‖v.2‖]
  rcases le_total ‖v.2‖ ‖v.1‖ with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h (norm_nonneg _))]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h (norm_nonneg _))]

private lemma two_im_mul_I_eq_sub_star (z : ℂ) :
    ((2 * z.im : ℝ) : ℂ) * Complex.I = z - star z := by
  apply Complex.ext <;> simp [two_mul]

private lemma exp_two_mul_arctan_im_div_one_add_re {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (((2 * Real.arctan (w.im / (1 + w.re)) : ℝ) : ℂ) * Complex.I) =
      (1 + w) / (1 + star w) := by
  have hw_re : 0 < 1 + w.re := by
    linarith [(neg_le_abs w.re).trans (Complex.abs_re_le_norm w)]
  let t : ℝ := w.im / (1 + w.re)
  let φ : ℝ := Real.arctan t
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hsin : Real.sin φ = t * Real.cos φ := by
    have ht := Real.tan_arctan t; rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff hcos.ne').mp ht
  have hexp_pos : Complex.exp ((φ : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) * (1 + (t : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, hsin]; push_cast; ring
  have hexp_neg : Complex.exp (-(φ : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) * (1 - (t : ℂ) * Complex.I) := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hsin]; push_cast; ring
  have hdiv : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) / Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have h1w : ((1 + w.re : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I) = 1 + w := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, Complex.I_re, Complex.I_im]; ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.one_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one]
      dsimp only [t]; rw [zero_add, zero_add, mul_div_cancel₀ _ hw_re.ne']
  have h1sw : ((1 + w.re : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I) = 1 + star w := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.one_re, Complex.I_re, Complex.I_im, Complex.add_re,
        Complex.star_def, Complex.conj_re]; ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.star_def, Complex.conj_im, zero_mul, add_zero, mul_one, zero_sub, mul_neg]
      dsimp only [t]; rw [mul_div_cancel₀ _ hw_re.ne', zero_add]
  have hc_ne : ((1 + w.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_re.ne'
  have hscale_ne : ((Real.cos φ : ℂ) / ((1 + w.re : ℝ) : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hcos.ne') hc_ne
  have hnum : (Real.cos φ : ℂ) * (1 + (t : ℂ) * Complex.I) =
      ((Real.cos φ : ℂ) / ((1 + w.re : ℝ) : ℂ)) * (1 + w) := by
    rw [← h1w, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hc_ne]
  have hden : (Real.cos φ : ℂ) * (1 - (t : ℂ) * Complex.I) =
      ((Real.cos φ : ℂ) / ((1 + w.re : ℝ) : ℂ)) * (1 + star w) := by
    rw [← h1sw, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hc_ne]
  change Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) = (1 + w) / (1 + star w)
  rw [hdiv, hexp_pos, hexp_neg, hnum, hden, mul_div_mul_left _ _ hscale_ne]

private lemma suPropagator_exists {W : ℝ → ℂ} (hW_cont : Continuous W) :
    ∃ (p r : ℝ → ℂ) (Ψ : ℝ → ℝ),
      p 0 = 1 ∧ r 0 = 0 ∧ Ψ 0 = 0 ∧
      (∀ s, HasDerivAt p ((1 / 2 : ℂ) * W s * star (r s)) s) ∧
      (∀ s, HasDerivAt r ((1 / 2 : ℂ) * W s * star (p s)) s) ∧
      (∀ s, DifferentiableAt ℝ Ψ s) ∧
      (∀ s, ‖p s‖ ^ 2 - ‖r s‖ ^ 2 = 1) ∧
      (∀ s, p s ≠ 0) ∧
      (∀ s, ‖r s / p s‖ < 1) ∧
      (∀ s, p s / star (p s) = Complex.exp (((2 * Ψ s : ℝ) : ℂ) * Complex.I)) := by
  let α : ℝ → ℂ := fun s ↦ (1 / 2 : ℂ) * W s
  have hα_cont : Continuous α := continuous_const.mul hW_cont
  let M : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun s ↦ suGenCLM (α s)
  have hM_cont : Continuous M := lipschitzWith_suGenCLM.continuous.comp hα_cont
  let prop : ℝ → ℂ × ℂ := fun s ↦ TauCeti.dysonSeriesLeft M s (1, 0)
  let p : ℝ → ℂ := fun s ↦ (prop s).1
  let r : ℝ → ℂ := fun s ↦ (prop s).2
  have hp0 : p 0 = 1 := by simp [p, prop]
  have hr0 : r 0 = 0 := by simp [r, prop]
  have hp_deriv : ∀ s, HasDerivAt p (α s * star (r s)) s := fun s ↦
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_cont (1, 0) s)).congr_deriv
      (by rw [ContinuousLinearMap.coe_fst', suGenCLM_apply])
  have hr_deriv : ∀ s, HasDerivAt r (α s * star (p s)) s := fun s ↦
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_cont (1, 0) s)).congr_deriv
      (by rw [ContinuousLinearMap.coe_snd', suGenCLM_apply])
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun s ↦ (hp_deriv s).continuousAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun s ↦ (hr_deriv s).continuousAt
  have hsu_inv : ∀ s, p s * star (p s) - r s * star (r s) = 1 := fun s ↦ by
    have hd : ∀ τ, HasDerivAt (fun u ↦ p u * star (p u) - r u * star (r u)) 0 τ := fun τ ↦
      (((hp_deriv τ).mul (hp_deriv τ).star).sub
        ((hr_deriv τ).mul (hr_deriv τ).star)).congr_deriv
        (by simp only [star_mul, star_star]; ring)
    have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
      (fun τ ↦ (hd τ).deriv) s 0
    exact hc.trans (by simp only [hp0, hr0, star_one, star_zero, mul_one, mul_zero, sub_zero])
  have hnorm_su : ∀ s, ‖p s‖ ^ 2 - ‖r s‖ ^ 2 = 1 := fun s ↦ by
    have hre := congrArg Complex.re (hsu_inv s)
    have hmul_re : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.sub_re, Complex.one_re, hmul_re, hmul_re] at hre
    exact hre
  have hp_ge_one : ∀ s, 1 ≤ ‖p s‖ := fun s ↦ by
    have h1 : 1 ≤ ‖p s‖ ^ 2 := by linarith [hnorm_su s, sq_nonneg ‖r s‖]
    nlinarith [norm_nonneg (p s)]
  have hp_ne : ∀ s, p s ≠ 0 := fun s h0 ↦ by have := hp_ge_one s; simp [h0] at this; linarith
  have hc_norm : ∀ s, ‖r s / p s‖ < 1 := fun s ↦ by
    rw [norm_div, div_lt_one (lt_of_lt_of_le zero_lt_one (hp_ge_one s))]
    have hlt : ‖r s‖ ^ 2 < ‖p s‖ ^ 2 := by linarith [hnorm_su s]
    nlinarith [norm_nonneg (r s), norm_nonneg (p s)]
  let ψInt : ℝ → ℝ := fun τ ↦ ((α τ * star (r τ)) / p τ).im
  have hψInt_cont : Continuous ψInt :=
    Complex.continuous_im.comp ((hα_cont.mul hr_cont.star).div hp_cont hp_ne)
  let Ψ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ψInt τ
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_deriv : ∀ s, HasDerivAt Ψ (ψInt s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hψInt_cont.intervalIntegrable 0 s)
      (hψInt_cont.stronglyMeasurableAtFilter _ _) hψInt_cont.continuousAt
  have hp_phase : ∀ s, p s / star (p s) = Complex.exp (((2 * Ψ s : ℝ) : ℂ) * Complex.I) := by
    let g : ℝ → ℂ := fun s ↦ (p s / star (p s)) * Complex.exp (-((2 * Ψ s : ℝ) : ℂ) * Complex.I)
    have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
      have hsp_ne : star (p s) ≠ 0 := star_ne_zero.mpr (hp_ne s)
      have hquot : HasDerivAt (fun τ ↦ p τ / star (p τ))
          ((α s * star (r s) * star (p s) - p s * star (α s * star (r s))) / star (p s) ^ 2) s :=
        (hp_deriv s).div (hp_deriv s).star hsp_ne
      have hexp : HasDerivAt (fun τ ↦ Complex.exp (-((2 * Ψ τ : ℝ) : ℂ) * Complex.I))
          (Complex.exp (-((2 * Ψ s : ℝ) : ℂ) * Complex.I) *
            (-(((2 * ψInt s : ℝ) : ℂ) * Complex.I))) s :=
        ((((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          ((hΨ_deriv s).const_mul 2)).neg).mul_const Complex.I).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, neg_mul])).cexp
      refine (hquot.mul hexp).congr_deriv ?_
      let q : ℂ := (α s * star (r s)) / p s
      have hq_im : ((2 * ψInt s : ℝ) : ℂ) * Complex.I = q - star q := two_im_mul_I_eq_sub_star q
      have hnum_eq : (α s * star (r s) * star (p s) - p s * star (α s * star (r s))) /
          star (p s) ^ 2 = (p s / star (p s)) * (q - star q) := by
        have hp_ne' := hp_ne s
        have hsq : star q = star (α s * star (r s)) / star (p s) := by simp only [q, star_div₀]
        rw [hsq]; dsimp only [q]; field_simp [hp_ne', hsp_ne]
      rw [hnum_eq, hq_im]; ring
    intro s
    have hc_g := is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
      (fun τ ↦ (hg_deriv τ).deriv) s 0
    have hgs : g s = 1 := hc_g.trans (by
      simp only [g, hp0, hΨ0, star_one, div_one, mul_zero, Complex.ofReal_zero, neg_zero,
        zero_mul, Complex.exp_zero, mul_one])
    calc p s / star (p s)
        = g s * Complex.exp (((2 * Ψ s : ℝ) : ℂ) * Complex.I) := by
          dsimp only [g]
          rw [mul_assoc, ← Complex.exp_add,
            show -((2 * Ψ s : ℝ) : ℂ) * Complex.I + ((2 * Ψ s : ℝ) : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = Complex.exp (((2 * Ψ s : ℝ) : ℂ) * Complex.I) := by rw [hgs, one_mul]
  exact ⟨p, r, Ψ, hp0, hr0, hΨ0, hp_deriv, hr_deriv, fun s ↦ (hΨ_deriv s).differentiableAt,
    hnorm_su, hp_ne, hc_norm, hp_phase⟩

private lemma eq_of_hasDerivAt_im_mul_exp {W : ℝ → ℂ} (hW_norm : ∀ s, ‖W s‖ ≤ 1)
    {y Φ : ℝ → ℝ} (hy : ∀ s, HasDerivAt y (W s * Complex.exp (-(y s : ℂ) * Complex.I)).im s)
    (hΦ : ∀ s, HasDerivAt Φ (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im s)
    (h0 : y 0 = Φ 0) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) : y s₀ = Φ s₀ := by
  let E : ℝ → ℝ := fun s ↦ (y s - Φ s) ^ 2 * Real.exp (-2 * s)
  have hE_deriv : ∀ s, HasDerivAt E
      (2 * ((y s - Φ s) * ((W s * Complex.exp (-(y s : ℂ) * Complex.I)).im -
          (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im) - (y s - Φ s) ^ 2) *
        Real.exp (-2 * s)) s := fun s ↦ by
    have hsub_d : HasDerivAt (fun τ ↦ y τ - Φ τ)
        ((W s * Complex.exp (-(y s : ℂ) * Complex.I)).im -
          (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im) s := (hy s).sub (hΦ s)
    have hsq_d : HasDerivAt (fun τ ↦ (y τ - Φ τ) ^ 2)
        (2 * (y s - Φ s) * ((W s * Complex.exp (-(y s : ℂ) * Complex.I)).im -
          (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im)) s := by
      rw [show (fun τ ↦ (y τ - Φ τ) ^ 2) = fun τ ↦ (y τ - Φ τ) * (y τ - Φ τ) from
        funext fun _ ↦ sq _]
      exact (hsub_d.mul hsub_d).congr_deriv (by ring)
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (Real.exp (-2 * s) * (-2)) s :=
      (((hasDerivAt_id s).const_mul (-2)).congr_deriv (mul_one _)).exp
    exact (hsq_d.mul hexp_d).congr_deriv (by ring)
  have hE_anti : Antitone E := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hE_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hE_deriv s).deriv]
    have hlip : |(W s * Complex.exp (-(y s : ℂ) * Complex.I)).im -
        (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im| ≤ |y s - Φ s| := by
      rw [← Complex.sub_im, ← mul_sub,
        show -(y s : ℂ) * Complex.I = ((-y s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(Φ s : ℂ) * Complex.I = ((-Φ s : ℝ) : ℂ) * Complex.I by push_cast; ring]
      refine (Complex.abs_im_le_norm _).trans ((norm_mul _ _).trans_le ?_)
      refine (mul_le_mul (hW_norm s) (norm_exp_ofReal_mul_I_sub_le (-y s) (-Φ s))
        (norm_nonneg _) zero_le_one).trans_eq ?_
      rw [one_mul, show -y s - -Φ s = -(y s - Φ s) by ring, abs_neg]
    have hprod_le : (y s - Φ s) * ((W s * Complex.exp (-(y s : ℂ) * Complex.I)).im -
        (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im) ≤ (y s - Φ s) ^ 2 :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        (mul_le_mul_of_nonneg_left hlip (abs_nonneg _)).trans_eq (by rw [← sq, sq_abs])
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hEs0_le : E s₀ ≤ 0 := (by simp [E, h0] : E 0 = 0) ▸ hE_anti hs₀
  have hEs0_nn : 0 ≤ E s₀ := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsq_zero : (y s₀ - Φ s₀) ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hEs0_le hEs0_nn)).resolve_right (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

private lemma exists_mobius_phase_representation {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_norm : ∀ s, ‖W s‖ ≤ 1) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    ∃ (ψ : ℝ) (a : ℂ), ‖a‖ < 1 ∧
      ∀ y : ℝ → ℝ, (∀ s, HasDerivAt y (W s * Complex.exp (-(y s : ℂ) * Complex.I)).im s) →
        y s₀ = y 0 + ψ +
          2 * Real.arctan ((a * Complex.exp (-(y 0 : ℂ) * Complex.I)).im /
            (1 + (a * Complex.exp (-(y 0 : ℂ) * Complex.I)).re)) := by
  obtain ⟨p, r, Ψ, hp0, hr0, hΨ0, hp_deriv, hr_deriv, hΨ_diff, hnorm_su, hp_ne, hc_norm,
    hp_phase⟩ := suPropagator_exists hW_cont
  let α : ℝ → ℂ := fun s ↦ (1 / 2 : ℂ) * W s
  let c : ℝ → ℂ := fun s ↦ r s / p s
  have hc0 : c 0 = 0 := by simp only [c, hr0, zero_div]
  have hc_diff : ∀ s, DifferentiableAt ℝ c s := fun s ↦
    (hr_deriv s).differentiableAt.div (hp_deriv s).differentiableAt (hp_ne s)
  refine ⟨2 * Ψ s₀, c s₀, hc_norm s₀, fun y hy ↦ ?_⟩
  let θ₀ : ℝ := y 0
  let ζ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₀
  have hζ_inv : Complex.exp (-(θ₀ : ℂ) * Complex.I) = star ζ := by
    rw [Complex.star_def]; dsimp only [ζ]; rw [← Complex.exp_conj]
    congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hζ_mul : ζ * star ζ = 1 := by
    rw [← hζ_inv]; dsimp only [ζ]
    rw [← Complex.exp_add, show (θ₀ : ℂ) * Complex.I + -(θ₀ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  let w : ℝ → ℂ := fun s ↦ c s * star ζ
  have hw_norm : ∀ s, ‖w s‖ < 1 := fun s ↦ by
    dsimp only [w]; rw [norm_mul, norm_star, hζ_norm, mul_one]; exact hc_norm s
  let Φ : ℝ → ℝ := fun s ↦ θ₀ + 2 * Ψ s + 2 * Real.arctan ((w s).im / (1 + (w s).re))
  have hΦ0 : Φ 0 = θ₀ := by
    simp only [Φ, hΨ0, w, hc0, zero_mul, Complex.zero_im, Complex.zero_re, add_zero, zero_div,
      Real.arctan_zero, mul_zero]
  have hΦ_exp : ∀ s, Complex.exp ((Φ s : ℂ) * Complex.I) =
      (p s * ζ + r s) / (star (r s) * ζ + star (p s)) := fun s ↦ by
    have hsplit : Complex.exp ((Φ s : ℂ) * Complex.I) =
        ζ * Complex.exp (((2 * Ψ s : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.arctan ((w s).im / (1 + (w s).re)) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [Φ, ζ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit, ← hp_phase s, exp_two_mul_arctan_im_div_one_add_re (hw_norm s)]
    have hsp_ne : star (p s) ≠ 0 := star_ne_zero.mpr (hp_ne s)
    have hsw : star (w s) = (star (r s) / star (p s)) * ζ := by
      simp only [w, c, star_mul, star_div₀, star_star, mul_comm]
    have hnum_id : ζ * p s * (1 + w s) = p s * ζ + r s := by
      dsimp only [w, c]
      calc ζ * p s * (1 + r s / p s * star ζ)
          = p s * ζ + (p s / p s) * r s * (ζ * star ζ) := by ring
        _ = p s * ζ + r s := by rw [div_self (hp_ne s), hζ_mul]; ring
    have hden_id : star (p s) * (1 + star (w s)) = star (r s) * ζ + star (p s) := by
      rw [hsw]; field_simp [hsp_ne]; ring
    calc ζ * (p s / star (p s)) * ((1 + w s) / (1 + star (w s)))
        = ((ζ * p s) / star (p s)) * ((1 + w s) / (1 + star (w s))) := by
          rw [div_eq_mul_inv (p s), div_eq_mul_inv (ζ * p s)]; ring
      _ = (ζ * p s * (1 + w s)) / (star (p s) * (1 + star (w s))) := by
          rw [div_mul_div_comm]
      _ = (p s * ζ + r s) / (star (r s) * ζ + star (p s)) := by rw [hnum_id, hden_id]
  have hΦ_diff : ∀ s, DifferentiableAt ℝ Φ s := fun s ↦ by
    have hw_diff : DifferentiableAt ℝ w s := (hc_diff s).mul_const (star ζ)
    have hw_re_pos : 0 < 1 + (w s).re := by
      linarith [(neg_le_abs (w s).re).trans (Complex.abs_re_le_norm (w s)), hw_norm s]
    have hquot : DifferentiableAt ℝ (fun τ ↦ (w τ).im / (1 + (w τ).re)) s :=
      (Complex.imCLM.differentiableAt.comp s hw_diff).div
        ((differentiableAt_const 1).add (Complex.reCLM.differentiableAt.comp s hw_diff))
        hw_re_pos.ne'
    exact ((differentiableAt_const θ₀).add ((hΨ_diff s).const_mul 2)).add
      (hquot.arctan.const_mul 2)
  have hΦ_ode : ∀ s, HasDerivAt Φ (W s * Complex.exp (-(Φ s : ℂ) * Complex.I)).im s := fun s ↦ by
    let Φ' : ℝ := deriv Φ s
    have hdΦ : HasDerivAt Φ Φ' s := (hΦ_diff s).hasDerivAt
    let z : ℝ → ℂ := fun τ ↦ Complex.exp ((Φ τ : ℂ) * Complex.I)
    have hz1 : HasDerivAt z (z s * ((Φ' : ℂ) * Complex.I)) s :=
      (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdΦ).mul_const Complex.I).cexp).congr_deriv
        (by simp only [z, Function.comp_apply, Complex.ofRealCLM_apply])
    let N : ℝ → ℂ := fun τ ↦ p τ * ζ + r τ
    let D : ℝ → ℂ := fun τ ↦ star (r τ) * ζ + star (p τ)
    have hD_ne : D s ≠ 0 := fun hD0 ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left hD0)
      rw [norm_mul, norm_star, hζ_norm, mul_one, norm_neg, norm_star] at hn
      have hlt : ‖r s‖ ^ 2 < ‖p s‖ ^ 2 := by linarith [hnorm_su s]
      exact lt_irrefl _ (hn ▸ hlt)
    have hN_deriv : HasDerivAt N (α s * D s) s :=
      (((hp_deriv s).mul_const ζ).add (hr_deriv s)).congr_deriv (by dsimp only [α, D]; ring)
    have hD_deriv : HasDerivAt D (star (α s) * N s) s :=
      (((hr_deriv s).star.mul_const ζ).add (hp_deriv s).star).congr_deriv
        (by dsimp only [α, N]; simp only [star_mul, star_star, star_div₀, star_one, star_ofNat]
            ring)
    have hz2 : HasDerivAt z ((α s * D s * D s - N s * (star (α s) * N s)) / D s ^ 2) s := by
      rw [show z = fun τ ↦ N τ / D τ from funext hΦ_exp]; exact hN_deriv.div hD_deriv hD_ne
    have huniq := hz1.unique hz2
    have hzs_eq : N s / D s = z s := (hΦ_exp s).symm
    have hzs_conj : z s * Complex.exp (-(Φ s : ℂ) * Complex.I) = 1 := by
      dsimp only [z]
      rw [← Complex.exp_add, show (Φ s : ℂ) * Complex.I + -(Φ s : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    let u0 : ℂ := W s * Complex.exp (-(Φ s : ℂ) * Complex.I)
    have hu0_conj : star u0 = star (W s) * z s := by
      dsimp only [u0, z]
      rw [star_mul, mul_comm, congrFun Complex.star_def (Complex.exp _), ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg]; ring
    have hrhs_alg : (α s * D s * D s - N s * (star (α s) * N s)) / D s ^ 2 =
        z s * ((u0.im : ℂ) * Complex.I) := by
      have hstep1 : (α s * D s * D s - N s * (star (α s) * N s)) / D s ^ 2 =
          α s - star (α s) * z s ^ 2 := by rw [← hzs_eq]; field_simp [hD_ne]
      have him_eq : (u0.im : ℂ) * Complex.I = (1 / 2 : ℂ) * (u0 - star u0) := by
        have h := two_im_mul_I_eq_sub_star u0; push_cast at h; linear_combination (1 / 2 : ℂ) * h
      rw [hstep1, him_eq, hu0_conj]
      dsimp only [u0, α]
      have hstar_α : star ((1 / 2 : ℂ) * W s) = (1 / 2 : ℂ) * star (W s) := by
        simp only [star_mul, star_div₀, star_one, star_ofNat]; ring
      rw [hstar_α]
      calc (1 / 2 : ℂ) * W s - (1 / 2 : ℂ) * star (W s) * z s ^ 2
          = (1 / 2 : ℂ) * W s * (z s * Complex.exp (-(Φ s : ℂ) * Complex.I)) -
              (1 / 2 : ℂ) * star (W s) * z s ^ 2 := by rw [hzs_conj, mul_one]
        _ = z s * ((1 / 2 : ℂ) * (W s * Complex.exp (-(Φ s : ℂ) * Complex.I) -
              star (W s) * z s)) := by ring
    rw [hrhs_alg] at huniq
    have hI_cancel := mul_right_cancel₀ Complex.I_ne_zero
      (mul_left_cancel₀ (Complex.exp_ne_zero _) huniq)
    exact (Complex.ofReal_injective hI_cancel) ▸ hdΦ
  rw [eq_of_hasDerivAt_im_mul_exp hW_norm hy hΦ_ode hΦ0.symm hs₀]
  dsimp only [Φ, w, θ₀]; rw [hζ_inv]

private lemma unit_circle_mobius_const_on_interval {γ ψ x : ℝ} {m : ℤ}
    (hx1 : γ + (2 * (m : ℝ) - 1) * Real.pi < x)
    (hx2 : x < γ + (2 * (m : ℝ) + 1) * Real.pi) :
    1 + (Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I)).re ≠ 0 ∧
      x + ψ + 2 * Real.arctan
        ((Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I)).im /
          (1 + (Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I)).re)) =
      ψ + γ + 2 * (m : ℝ) * Real.pi := by
  let δ : ℝ := γ - x
  let θ : ℝ := δ / 2 + (m : ℝ) * Real.pi
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [θ, δ]; linarith, by dsimp [θ, δ]; linarith⟩
  have hexp : Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) =
      Complex.exp ((δ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; dsimp [δ]; push_cast; ring
  have hre := Complex.exp_ofReal_mul_I_re δ
  have him := Complex.exp_ofReal_mul_I_im δ
  have hcos_ne : Real.cos (δ / 2) ≠ 0 := fun hc0 ↦ by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc0
    have hθ_eq : θ = ((2 * (k + m) + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
      dsimp [θ]; rw [hk]; push_cast; ring
    have hlt1 : ((-1 : ℤ) : ℝ) < ((2 * (k + m) + 1 : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_one]; nlinarith [hθ_mem.1, Real.pi_pos, hθ_eq]
    have hlt2 : ((2 * (k + m) + 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]; nlinarith [hθ_mem.2, Real.pi_pos, hθ_eq]
    have hz1 : (-1 : ℤ) < 2 * (k + m) + 1 := Int.cast_lt.mp hlt1
    have hz2 : 2 * (k + m) + 1 < (1 : ℤ) := Int.cast_lt.mp hlt2
    omega
  have hden_eq : 1 + Real.cos δ = 2 * Real.cos (δ / 2) ^ 2 := by
    conv_lhs => rw [show δ = 2 * (δ / 2) by ring]
    rw [Real.cos_two_mul]; ring
  have hden_pos : 0 < 1 + Real.cos δ := by rw [hden_eq]; positivity
  refine ⟨by rw [hexp, hre]; exact hden_pos.ne', ?_⟩
  have hquot : Real.sin δ / (1 + Real.cos δ) = Real.tan θ := by
    have hsin_eq : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
      conv_lhs => rw [show δ = 2 * (δ / 2) by ring]
      exact Real.sin_two_mul (δ / 2)
    have htan_per : Real.tan (δ / 2) = Real.tan θ := by
      rw [show δ / 2 = θ + ((-m : ℤ) : ℝ) * Real.pi by dsimp [θ]; push_cast; ring]
      exact Real.tan_periodic.int_mul (-m) θ
    rw [hsin_eq, hden_eq, ← htan_per, Real.tan_eq_sin_div_cos]; field_simp [hcos_ne]
  rw [hexp, hre, him, hquot, Real.arctan_tan hθ_mem.1 hθ_mem.2]; dsimp [θ, δ]; ring

private lemma eq_const_on_Icc_of_Ioo {u : C(Set.Icc (0 : ℝ) 1, ℝ)} {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : ∀ ξ : ℝ, (hξ : ξ ∈ Set.Ioo a b) →
      u ⟨ξ, ha.trans hξ.1.le, hξ.2.le.trans hb⟩ = C) :
    ∀ ξ : ℝ, (hξ : ξ ∈ Set.Icc a b) → u ⟨ξ, ha.trans hξ.1, hξ.2.trans hb⟩ = C := by
  have hclosed : IsClosed {x : ℝ | Set.IccExtend zero_le_one u x = C} :=
    isClosed_eq (u.continuous.comp continuous_projIcc) continuous_const
  have hsub : Set.Icc a b ⊆ {x : ℝ | Set.IccExtend zero_le_one u x = C} := by
    rw [← closure_Ioo hab.ne]
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    change Set.IccExtend zero_le_one u x = C
    rw [Set.IccExtend_of_mem zero_le_one u ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩]
    exact h x hx
  intro ξ hξ
  have hmem := hsub hξ
  change Set.IccExtend zero_le_one u ξ = C at hmem
  rwa [Set.IccExtend_of_mem zero_le_one u ⟨ha.trans hξ.1, hξ.2.trans hb⟩] at hmem

private lemma norm_mobius_limit_lt_one {q ψStar : ℝ} {u : C(Set.Icc (0 : ℝ) 1, ℝ)} {aStar : ℂ}
    (hu_tendsto : Tendsto (fun t ↦ kuramotoContinuumFlow t u) atBot
      (nhds (incoherentTwistedStateMap q)))
    (haStar_le : ‖aStar‖ ≤ 1)
    (hpt_lim : ∀ ξ : Set.Icc (0 : ℝ) 1,
      1 + (aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re ≠ 0 →
      u ξ = incoherentTwistedState q ξ + ψStar +
        2 * Real.arctan
          ((aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).im /
            (1 + (aStar *
              Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re))) :
    ‖aStar‖ < 1 := by
  refine lt_of_le_of_ne haStar_le fun hnorm_eq ↦ ?_
  let γ : ℝ := aStar.arg
  have ha_exp : aStar = Complex.exp ((γ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I aStar
    rw [hnorm_eq, Complex.ofReal_one, one_mul] at h; exact h.symm
  let m : ℤ := ⌊(q - γ + Real.pi) / (2 * Real.pi)⌋
  have hq_lo : γ + (2 * (m : ℝ) - 1) * Real.pi ≤ q := by
    linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((q - γ + Real.pi) / (2 * Real.pi)))]
  have hq_hi : q < γ + (2 * (m : ℝ) + 1) * Real.pi := by
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((q - γ + Real.pi) / (2 * Real.pi)))]
  rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
  · let C : ℝ := ψStar + γ + 2 * (m : ℝ) * Real.pi
    have hu_Icc := eq_const_on_Icc_of_Ioo (u := u) (C := C) le_rfl zero_lt_one le_rfl fun ξ hξ ↦ by
      have hy1 : γ + (2 * (m : ℝ) - 1) * Real.pi < incoherentTwistedState q ξ := by
        rw [incoherentTwistedState_def, ← hq_eq]; nlinarith [Real.pi_pos, hξ.1]
      have hy2 : incoherentTwistedState q ξ < γ + (2 * (m : ℝ) + 1) * Real.pi := by
        rw [incoherentTwistedState_def, ← hq_eq]; nlinarith [Real.pi_pos, hξ.2]
      obtain ⟨hden, hval⟩ := unit_circle_mobius_const_on_interval (ψ := ψStar) hy1 hy2
      rw [← ha_exp] at hden hval
      exact (hpt_lim ⟨ξ, hξ.1.le, hξ.2.le⟩ hden).trans hval
    have hu_const : u = ContinuousMap.const _ C := by ext ⟨ξ, hξ⟩; exact hu_Icc ξ hξ
    have hflow_c : (fun t ↦ kuramotoContinuumFlow t u) = fun _ ↦ ContinuousMap.const _ C :=
      funext fun t ↦ by rw [hu_const, kuramotoContinuumFlow_const]
    rw [hflow_c] at hu_tendsto
    have htw_eq := tendsto_nhds_unique hu_tendsto tendsto_const_nhds
    have h0 := ContinuousMap.congr_fun htw_eq ⟨0, le_rfl, zero_le_one⟩
    have h1 := ContinuousMap.congr_fun htw_eq ⟨1, zero_le_one, le_rfl⟩
    simp only [incoherentTwistedStateMap_apply, incoherentTwistedState_zero_xi,
      incoherentTwistedState_one_xi, ContinuousMap.const_apply] at h0 h1
    linarith [Real.two_pi_pos]
  · let ξStar : ℝ := (γ + (2 * (m : ℝ) + 1) * Real.pi - q) / (2 * Real.pi)
    have hξStar_Ioo : ξStar ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) Real.two_pi_pos, (div_lt_one Real.two_pi_pos).mpr (by linarith)⟩
    have hy_ξStar : incoherentTwistedState q ξStar = γ + (2 * (m : ℝ) + 1) * Real.pi := by
      rw [incoherentTwistedState_def]; dsimp [ξStar]; have := Real.two_pi_pos.ne'; field_simp; ring
    have huL := eq_const_on_Icc_of_Ioo (u := u) (C := ψStar + γ + 2 * (m : ℝ) * Real.pi)
      le_rfl hξStar_Ioo.1 hξStar_Ioo.2.le (fun ξ hξ ↦ by
        have hy1 : γ + (2 * (m : ℝ) - 1) * Real.pi < incoherentTwistedState q ξ := by
          rw [incoherentTwistedState_def]; nlinarith [Real.pi_pos, hξ.1, hq_gt]
        have hy2 : incoherentTwistedState q ξ < γ + (2 * (m : ℝ) + 1) * Real.pi := by
          rw [← hy_ξStar, incoherentTwistedState_def, incoherentTwistedState_def]
          nlinarith [Real.pi_pos, hξ.2]
        obtain ⟨hden, hval⟩ := unit_circle_mobius_const_on_interval (ψ := ψStar) hy1 hy2
        rw [← ha_exp] at hden hval; exact (hpt_lim _ hden).trans hval)
      ξStar ⟨hξStar_Ioo.1.le, le_rfl⟩
    have huR := eq_const_on_Icc_of_Ioo (u := u) (C := ψStar + γ + 2 * ((m + 1 : ℤ) : ℝ) * Real.pi)
      hξStar_Ioo.1.le hξStar_Ioo.2 le_rfl (fun ξ hξ ↦ by
        have hy1 : γ + (2 * ((m + 1 : ℤ) : ℝ) - 1) * Real.pi < incoherentTwistedState q ξ := by
          push_cast
          rw [show γ + (2 * ((m : ℝ) + 1) - 1) * Real.pi = incoherentTwistedState q ξStar by
            rw [hy_ξStar]; ring, incoherentTwistedState_def, incoherentTwistedState_def]
          nlinarith [Real.pi_pos, hξ.1]
        have hy2 : incoherentTwistedState q ξ < γ + (2 * ((m + 1 : ℤ) : ℝ) + 1) * Real.pi := by
          push_cast; rw [incoherentTwistedState_def]; nlinarith [Real.pi_pos, hξ.2, hq_hi]
        obtain ⟨hden, hval⟩ := unit_circle_mobius_const_on_interval (ψ := ψStar) hy1 hy2
        rw [← ha_exp] at hden hval; exact (hpt_lim _ hden).trans hval)
      ξStar ⟨le_rfl, hξStar_Ioo.2.le⟩
    push_cast at huR
    linarith [Real.two_pi_pos]

private lemma mobius_inverse_phaseTerm_eq {β : ℝ} (hβ : |β| < 1) (x : ℝ) :
    ottAntonsenPhaseTerm β (x - 2 * Real.arctan (β * Real.sin x / (1 + β * Real.cos x))) =
      Real.arctan (β * Real.sin x / (1 + β * Real.cos x)) := by
  have h1bc : 0 < 1 + β * Real.cos x := by
    have hle : |β * Real.cos x| ≤ |β| :=
      (abs_mul β _).trans_le (mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one x))
    linarith [neg_abs_le (β * Real.cos x)]
  let t : ℝ := β * Real.sin x / (1 + β * Real.cos x)
  let φ : ℝ := Real.arctan t
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hsin_φ : Real.sin φ = t * Real.cos φ := by
    have ht := Real.tan_arctan t; rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff hcos_pos.ne').mp ht
  have hcos_sq : (1 + t ^ 2) * Real.cos φ ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq φ; rw [hsin_φ] at hcs; linarith
  have ht2_pos : 0 < 1 + t ^ 2 := by positivity
  have hcos2φ : Real.cos (2 * φ) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [Real.cos_two_mul, eq_div_iff ht2_pos.ne']; linear_combination 2 * hcos_sq
  have hsin2φ : Real.sin (2 * φ) = 2 * t / (1 + t ^ 2) := by
    rw [Real.sin_two_mul, hsin_φ, eq_div_iff ht2_pos.ne']; linear_combination 2 * t * hcos_sq
  let D : ℝ := (1 + β * Real.cos x) ^ 2 + (β * Real.sin x) ^ 2
  have hD_pos : 0 < D := by positivity
  have hD_eq : D = 1 + 2 * β * Real.cos x + β ^ 2 := by
    dsimp only [D]; linear_combination β ^ 2 * Real.cos_sq_add_sin_sq x
  have hcos2φ' : Real.cos (2 * φ) = ((1 + β * Real.cos x) ^ 2 - (β * Real.sin x) ^ 2) / D := by
    rw [hcos2φ]; dsimp only [t, D]; field_simp [h1bc.ne', ht2_pos.ne', hD_pos.ne']
  have hsin2φ' : Real.sin (2 * φ) = 2 * β * Real.sin x * (1 + β * Real.cos x) / D := by
    rw [hsin2φ]; dsimp only [t, D]; field_simp [h1bc.ne', ht2_pos.ne', hD_pos.ne']
  have hsin_sub : Real.sin (x - 2 * φ) = (1 - β ^ 2) * Real.sin x / D := by
    rw [Real.sin_sub, hcos2φ', hsin2φ', eq_div_iff hD_pos.ne']
    field_simp [hD_pos.ne']
    linear_combination -Real.sin x * β ^ 2 * Real.cos_sq_add_sin_sq x
  have hcos_sub : Real.cos (x - 2 * φ) = ((1 + β ^ 2) * Real.cos x + 2 * β) / D := by
    rw [Real.cos_sub, hcos2φ', hsin2φ', eq_div_iff hD_pos.ne']
    field_simp [hD_pos.ne']
    linear_combination (2 * β + β ^ 2 * Real.cos x) * Real.cos_sq_add_sin_sq x
  have h1b2 : 1 - β ^ 2 ≠ 0 := by
    have : β ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
    linarith
  have hden_sub : 1 - β * Real.cos (x - 2 * φ) = (1 - β ^ 2) * (1 + β * Real.cos x) / D := by
    rw [hcos_sub, eq_div_iff hD_pos.ne', sub_mul, mul_div_assoc',
      div_mul_cancel₀ _ hD_pos.ne', hD_eq]
    ring
  rw [ottAntonsenPhaseTerm_def]
  change Real.arctan (β * Real.sin (x - 2 * φ) / (1 - β * Real.cos (x - 2 * φ))) = Real.arctan t
  congr 1
  rw [hsin_sub, hden_sub]; dsimp only [t]
  field_simp [hD_pos.ne', h1b2, h1bc.ne']

private lemma mobius_eq_continuumOAManifoldElem {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    (2 * Real.pi * ξ + q) -
        2 * Real.arctan (β * Real.sin (2 * Real.pi * ξ + q + α) /
          (1 + β * Real.cos (2 * Real.pi * ξ + q + α))) =
      continuumOAManifoldElem q α β ξ := by
  let x : ℝ := 2 * Real.pi * ξ + q + α
  let φ : ℝ := Real.arctan (β * Real.sin x / (1 + β * Real.cos x))
  let θ : ℝ := x - 2 * φ - α
  have hph : ottAntonsenPhaseTerm β (θ + α) = φ := by
    rw [show θ + α = x - 2 * φ by dsimp [θ]; ring]; exact mobius_inverse_phaseTerm_eq hβ x
  have hcdf : ottAntonsenCdf α β θ = ξ + ottAntonsenShift α β + q / (2 * Real.pi) := by
    rw [ottAntonsenCdf_def, ottAntonsenShift_def, hph]
    have := Real.pi_pos.ne'; dsimp [θ, x]; field_simp; ring
  rw [continuumOAManifoldElem_def, ← hcdf, ottAntonsenInvCdf_ottAntonsenCdf hβ]
  dsimp [θ, x, φ]; ring

private lemma eq_continuumOAManifoldMap_add_const {q ψStar : ℝ} {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    {aStar : ℂ} (haStar_lt : ‖aStar‖ < 1)
    (hpt_lim : ∀ ξ : Set.Icc (0 : ℝ) 1,
      1 + (aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re ≠ 0 →
      u ξ = incoherentTwistedState q ξ + ψStar +
        2 * Real.arctan
          ((aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).im /
            (1 + (aStar *
              Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re))) :
    ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α₀ ∈ Set.Icc (-Real.pi) Real.pi,
      u = continuumOAManifoldMap q α₀ β + ContinuousMap.const _ ψStar := by
  let β : ℝ := ‖aStar‖
  have hβ_mem : β ∈ Set.Ico 0 1 := ⟨norm_nonneg aStar, haStar_lt⟩
  have hβ_abs : |β| < 1 := by rw [abs_of_nonneg hβ_mem.1]; exact hβ_mem.2
  let α₀ : ℝ := -aStar.arg
  have hα₀_mem : α₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by dsimp [α₀]; linarith [Complex.arg_le_pi aStar],
      by dsimp [α₀]; linarith [Complex.neg_pi_lt_arg aStar]⟩
  have haStar_polar : aStar = (β : ℂ) * Complex.exp (-(α₀ : ℂ) * Complex.I) := by
    dsimp only [β, α₀]; rw [Complex.ofReal_neg, neg_neg]
    exact (Complex.norm_mul_exp_arg_mul_I aStar).symm
  refine ⟨β, hβ_mem, α₀, hα₀_mem, ?_⟩
  ext ξ
  rw [ContinuousMap.add_apply, continuumOAManifoldMap_apply, ContinuousMap.const_apply]
  let x : ℝ := 2 * Real.pi * (ξ : ℝ) + q + α₀
  have hw_eq : aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I) =
      (β : ℂ) * Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
    rw [haStar_polar, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [x]; rw [incoherentTwistedState_def]; push_cast; ring
  have hw_re : (aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re =
      β * Real.cos x := by
    rw [hw_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hw_im : (aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).im =
      -(β * Real.sin x) := by
    rw [hw_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  have hden_pos : 0 < 1 + β * Real.cos x := by
    have hle : |β * Real.cos x| ≤ |β| :=
      (abs_mul β _).trans_le (mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one x))
    linarith [neg_abs_le (β * Real.cos x)]
  have hpt := hpt_lim ξ (by rw [hw_re]; exact hden_pos.ne')
  rw [hw_re, hw_im, neg_div, Real.arctan_neg, mul_neg, incoherentTwistedState_def] at hpt
  have hmob := mobius_eq_continuumOAManifoldElem hβ_abs q α₀ ξ
  dsimp [x] at hpt; linarith

/-- **Exact global unstable-set equality**: for every phase shift $q \in \mathbb{R}$, the global
unstable set `Flow.unstableSet kuramotoContinuumFlow (incoherentTwistedStateMap q)` in
$C([0, 1], \mathbb{R})$ coincides with the explicit two-dimensional Ott–Antonsen manifold
`continuumOAManifoldSet q`. -/
theorem unstableSet_incoherentTwistedStateMap_eq (q : ℝ) :
    Flow.unstableSet kuramotoContinuumFlow (incoherentTwistedStateMap q) =
      continuumOAManifoldSet q := by
  refine Subset.antisymm ?_ (continuumOAManifoldSet_subset_unstableSet q)
  intro u hu
  have hu_tendsto : Tendsto (fun t ↦ kuramotoContinuumFlow t u) atBot
      (nhds (incoherentTwistedStateMap q)) := Flow.mem_unstableSet.mp hu
  let uSeq : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ kuramotoContinuumFlow (-(n : ℝ)) u
  have huSeq_lim : Tendsto uSeq atTop (nhds (incoherentTwistedStateMap q)) :=
    hu_tendsto.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hrep_n : ∀ n : ℕ, ∃ (ψ : ℝ) (a : ℂ), ‖a‖ < 1 ∧
      ∀ ξ : Set.Icc (0 : ℝ) 1, u ξ = uSeq n ξ + ψ +
        2 * Real.arctan ((a * Complex.exp (-(uSeq n ξ : ℂ) * Complex.I)).im /
          (1 + (a * Complex.exp (-(uSeq n ξ : ℂ) * Complex.I)).re)) := fun n ↦ by
    let W : ℝ → ℂ := fun s ↦ kuramotoOrderParam u (-(n : ℝ) + s)
    have hW_cont : Continuous W :=
      (continuous_kuramotoOrderParam u).comp (continuous_const.add continuous_id)
    obtain ⟨ψ, a, ha_lt, hmob⟩ := exists_mobius_phase_representation hW_cont
      (fun _ ↦ norm_kuramotoOrderParam_le_one u _) (Nat.cast_nonneg n)
    refine ⟨ψ, a, ha_lt, fun ξ ↦ ?_⟩
    let y : ℝ → ℝ := fun s ↦ kuramotoContinuumFlow (-(n : ℝ) + s) u ξ
    have hy_ode : ∀ s, HasDerivAt y (W s * Complex.exp (-(y s : ℂ) * Complex.I)).im s := fun s ↦
      ((hasDerivAt_kuramotoContinuumFlow_eval u ξ (-(n : ℝ) + s)).comp s
        ((hasDerivAt_id s).const_add (-(n : ℝ)))).congr_deriv (mul_one _)
    have hy_s0 := hmob y hy_ode
    have hy0 : y 0 = uSeq n ξ := by simp [y, uSeq]
    have hyn : y (n : ℝ) = u ξ := by simp [y, kuramotoContinuumFlow.map_zero_apply]
    rwa [hy0, hyn] at hy_s0
  choose ψSeq aSeq haSeq_lt hψa_eq using hrep_n
  let ξ₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have huSeq0_lim : Tendsto (fun n ↦ uSeq n ξ₀) atTop (nhds (incoherentTwistedStateMap q ξ₀)) :=
    ((ContinuousMap.evalCLM ℝ ξ₀).continuous.tendsto _).comp huSeq_lim
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (Metric.isBounded_range_of_tendsto _ huSeq0_lim)
  let R : ℝ := |u ξ₀| + max R₀ 0 + Real.pi
  have hψ_bdd : ∀ n : ℕ, ψSeq n ∈ Metric.closedBall (0 : ℝ) R := fun n ↦ by
    have hn_eq := hψa_eq n ξ₀
    have hu0_le : |uSeq n ξ₀| ≤ max R₀ 0 := by
      have hm := hR₀ (mem_range_self n)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_left _ _)
    let rn : ℝ := (aSeq n * Complex.exp (-(uSeq n ξ₀ : ℂ) * Complex.I)).im /
      (1 + (aSeq n * Complex.exp (-(uSeq n ξ₀ : ℂ) * Complex.I)).re)
    have harctan_le : |2 * Real.arctan rn| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan rn],
        by linarith [Real.arctan_lt_pi_div_two rn]⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      show ψSeq n = (u ξ₀ - uSeq n ξ₀) - 2 * Real.arctan rn by dsimp [rn]; linarith]
    have htri1 := abs_sub (u ξ₀ - uSeq n ξ₀) (2 * Real.arctan rn)
    have htri2 := abs_sub (u ξ₀) (uSeq n ξ₀)
    dsimp [R]; linarith
  have hK_compact : IsCompact (Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    (ProperSpace.isCompact_closedBall (0 : ℝ) R).prod (ProperSpace.isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨⟨ψStar, aStar⟩, ⟨-, haStar_ball⟩, subseq, hsubseq_mono, hsubseq_lim⟩ :=
    hK_compact.tendsto_subseq (x := fun n ↦ (ψSeq n, aSeq n)) fun n ↦
      ⟨hψ_bdd n, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (haSeq_lt n).le)⟩
  have haStar_le : ‖aStar‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp haStar_ball
  have hψ_lim : Tendsto (fun k ↦ ψSeq (subseq k)) atTop (nhds ψStar) :=
    (continuous_fst.tendsto _).comp hsubseq_lim
  have ha_lim : Tendsto (fun k ↦ aSeq (subseq k)) atTop (nhds aStar) :=
    (continuous_snd.tendsto _).comp hsubseq_lim
  have hpt_lim : ∀ ξ : Set.Icc (0 : ℝ) 1,
      1 + (aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re ≠ 0 →
      u ξ = incoherentTwistedState q ξ + ψStar +
        2 * Real.arctan
          ((aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).im /
            (1 + (aStar *
              Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)).re)) := by
    intro ξ hden_ne
    have huξ_lim : Tendsto (fun k ↦ uSeq (subseq k) ξ) atTop
        (nhds (incoherentTwistedState q ξ)) := by
      have h1 := ((ContinuousMap.evalCLM ℝ ξ).continuous.tendsto (incoherentTwistedStateMap q)).comp
        (huSeq_lim.comp hsubseq_mono.tendsto_atTop)
      rwa [ContinuousMap.evalCLM_apply, incoherentTwistedStateMap_apply] at h1
    let wSeq : ℕ → ℂ := fun k ↦
      aSeq (subseq k) * Complex.exp (-(uSeq (subseq k) ξ : ℂ) * Complex.I)
    let wLim : ℂ := aStar * Complex.exp (-((incoherentTwistedState q ξ : ℝ) : ℂ) * Complex.I)
    have hw_lim : Tendsto wSeq atTop (nhds wLim) :=
      ha_lim.mul (((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(x : ℂ) * Complex.I)).tendsto _).comp huξ_lim)
    have hquot_lim : Tendsto (fun k ↦ (wSeq k).im / (1 + (wSeq k).re)) atTop
        (nhds (wLim.im / (1 + wLim.re))) :=
      ((Complex.continuous_im.tendsto _).comp hw_lim).div
        (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp hw_lim)) hden_ne
    have hrhs_lim : Tendsto (fun k ↦ uSeq (subseq k) ξ + ψSeq (subseq k) +
        2 * Real.arctan ((wSeq k).im / (1 + (wSeq k).re))) atTop
        (nhds (incoherentTwistedState q ξ + ψStar +
          2 * Real.arctan (wLim.im / (1 + wLim.re)))) :=
      (huξ_lim.add hψ_lim).add
        (tendsto_const_nhds.mul ((Real.continuous_arctan.tendsto _).comp hquot_lim))
    have hconst_lim : Tendsto (fun k ↦ uSeq (subseq k) ξ + ψSeq (subseq k) +
        2 * Real.arctan ((wSeq k).im / (1 + (wSeq k).re))) atTop (nhds (u ξ)) := by
      rw [show (fun k ↦ uSeq (subseq k) ξ + ψSeq (subseq k) +
          2 * Real.arctan ((wSeq k).im / (1 + (wSeq k).re))) = fun _ ↦ u ξ from
        funext fun k ↦ (hψa_eq (subseq k) ξ).symm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst_lim hrhs_lim
  have haStar_lt := norm_mobius_limit_lt_one hu_tendsto haStar_le hpt_lim
  obtain ⟨β, hβ_mem, α₀, hα₀_mem, hu_shifted⟩ :=
    eq_continuumOAManifoldMap_add_const haStar_lt hpt_lim
  have hΘ_mem : continuumOAManifoldMap q α₀ β ∈ continuumOAManifoldSet q :=
    mem_continuumOAManifoldSet_iff.mpr ⟨β, hβ_mem, α₀, hα₀_mem, rfl⟩
  have hΘ_lim : Tendsto (fun t ↦ kuramotoContinuumFlow t (continuumOAManifoldMap q α₀ β)) atBot
      (nhds (incoherentTwistedStateMap q)) :=
    Flow.mem_unstableSet.mp (continuumOAManifoldSet_subset_unstableSet q hΘ_mem)
  have hu_lim2 : Tendsto (fun t ↦ kuramotoContinuumFlow t u) atBot
      (nhds (incoherentTwistedStateMap q + ContinuousMap.const _ ψStar)) := by
    rw [show (fun t ↦ kuramotoContinuumFlow t u) =
        fun t ↦ kuramotoContinuumFlow t (continuumOAManifoldMap q α₀ β) +
          ContinuousMap.const _ ψStar from
      funext fun t ↦ by rw [hu_shifted, kuramotoContinuumFlow_add_const]]
    exact hΘ_lim.add tendsto_const_nhds
  have htw_shift := tendsto_nhds_unique hu_lim2 hu_tendsto
  have hψ_zero : ψStar = 0 := by
    have h0 := ContinuousMap.congr_fun htw_shift ξ₀
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at h0; linarith
  rw [hψ_zero, show ContinuousMap.const (Set.Icc (0 : ℝ) 1) (0 : ℝ) = 0 by ext; rfl, add_zero]
    at hu_shifted
  exact hu_shifted ▸ hΘ_mem

end Papers.arxiv_2511_03833

end
