module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15571.DomainAndFunctionals

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Mollified Regularizations, Particle Discretization, and Existence of Minimizers

This module formalizes symmetric positive mollifiers (`def:mollifier`), the mollified entropy
functional $\mathcal{F}_{\varepsilon,\delta}$ (`\eqref{Fepsdeldef}`), the interaction kernel
$K_\delta$, the regularized and finite-particle optimization objectives
$\mathcal{E}_{\varepsilon,\delta}$ (`\eqref{eq:OTsamp2epdel}`) and
$\mathcal{E}_{\varepsilon,\delta,N}$ (`\eqref{eq:OTsamp2epdelN}`), and Theorem 1 (`thm:existence`)
establishing feasibility of `ROT` and existence of global minimizers for `ROT`, `ROT_\varepsilon`,
`ROT_{\varepsilon,\delta}`, and `ROT_{\varepsilon,\delta,N}` from Karthik Elamvazhuthi and
Sachin Shivakumar, *Uniform Sampling from the Reachable Set Using Optimal Transport*
(`arXiv:2509.15571`).

## Main declarations

* `SymmetricPositiveMollifier`, `mollifiedKernel`, `mollifiedDensity`,
  `mollifiedInteractionKernel`, `mollifiedDensityEnergy`,
  `mollifiedDensityEnergy_eq_double_integral`, `lowerSemicontinuous_mollifiedDensityEnergy`.
* `rotEpsDeltaEnergy`, `empiricalPlan`, `particleEnergy`, `rotEpsDeltaEnergy_empiricalPlan`.
* `feasible_rot`, `exists_minimizer_rot`, `exists_minimizer_rotEps`,
  `exists_minimizer_rotEpsDelta`, `exists_minimizer_particle`.

## Source correspondence

* Particle Method (`def:mollifier`, `\eqref{Fepsdeldef}`, `\eqref{eq:OTsamp2epdel}`,
  `\eqref{eq:OTsamp2epdelN}`): `SymmetricPositiveMollifier`, `mollifiedKernel`,
  `mollifiedDensity`, `mollifiedDensityEnergy`, `mollifiedInteractionKernel`,
  `mollifiedDensityEnergy_eq_double_integral`, `rotEpsDeltaEnergy`, `particleEnergy`,
  `rotEpsDeltaEnergy_empiricalPlan`.
* Section III (`thm:existence`): `feasible_rot`, `exists_minimizer_rot`,
  `exists_minimizer_rotEps`, `exists_minimizer_rotEpsDelta`, `exists_minimizer_particle`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff

namespace Papers.arxiv_2509_15571

/-! ### Symmetric Positive Mollifiers and Particle Discretization -/

section MollifiersAndParticles

/-- Mollified kernel $k_\delta(y) = \delta^{-d} k(y / \delta)$ for a function $k : \mathbb{R}^d \to
\mathbb{R}$. -/
noncomputable def mollifiedKernel {d : ℕ} (k : State d → ℝ) (δ : ℝ) (y : State d) : ℝ :=
  δ ^ (-(d : ℤ)) * k (δ⁻¹ • y)

@[simp, grind =]
theorem mollifiedKernel_apply {d : ℕ} (k : State d → ℝ) (δ : ℝ) (y : State d) :
    mollifiedKernel k δ y = δ ^ (-(d : ℤ)) * k (δ⁻¹ • y) := rfl

/-- Symmetric positive mollifier `def:mollifier` on $\mathbb{R}^d$: smooth, nonnegative, even,
compactly supported, and unit integral $\int_{\mathbb{R}^d} k(x)\,dx = 1$. -/
structure SymmetricPositiveMollifier (d : ℕ) where
  /-- Kernel function $k : \mathbb{R}^d \to \mathbb{R}$. -/
  toFun : State d → ℝ
  /-- Smoothness ($C^\infty$) of $k$. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- Pointwise nonnegativity $k(x) \ge 0$. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- Evenness $k(-x) = k(x)$. -/
  even : ∀ x, toFun (-x) = toFun x
  /-- Compact support of $k$. -/
  hasCompactSupport_toFun : HasCompactSupport toFun
  /-- Unit mass normalization $\int_{\mathbb{R}^d} k(x)\,dx = 1$. -/
  integral_eq_one : ∫ x : State d, toFun x = 1

attribute [coe] SymmetricPositiveMollifier.toFun

instance {d : ℕ} : CoeFun (SymmetricPositiveMollifier d) (fun _ ↦ State d → ℝ) :=
  ⟨SymmetricPositiveMollifier.toFun⟩

theorem SymmetricPositiveMollifier.continuous {d : ℕ} (k : SymmetricPositiveMollifier d) :
    Continuous k :=
  k.contDiff_toFun.continuous

theorem SymmetricPositiveMollifier.integrable {d : ℕ} (k : SymmetricPositiveMollifier d) :
    Integrable k :=
  k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport_toFun

theorem SymmetricPositiveMollifier.bounded {d : ℕ} (k : SymmetricPositiveMollifier d) :
    ∃ M, 0 ≤ M ∧ ∀ x, k x ≤ M := by
  obtain ⟨M, hM⟩ := k.hasCompactSupport_toFun.exists_bound_of_continuousOn k.continuous.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun x ↦ by
    by_cases hx : x ∈ tsupport (k : State d → ℝ)
    · have hxM := hM x hx
      rw [Real.norm_eq_abs] at hxM
      exact (le_abs_self _).trans (hxM.trans (le_max_left M 0))
    · have hk0 : k x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hk0]
      exact le_max_right M 0⟩

theorem mollifiedKernel_nonneg {d : ℕ} (k : SymmetricPositiveMollifier d) {δ : ℝ} (hδ : 0 < δ)
    (y : State d) : 0 ≤ mollifiedKernel k δ y :=
  mul_nonneg (zpow_nonneg hδ.le _) (k.nonneg _)

theorem mollifiedKernel_even {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ) (y : State d) :
    mollifiedKernel k δ (-y) = mollifiedKernel k δ y := by
  simp [mollifiedKernel, smul_neg, k.even]

theorem mollifiedKernel_continuous {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ) :
    Continuous (mollifiedKernel k δ) :=
  continuous_const.mul (k.continuous.comp (continuous_const_smul δ⁻¹))

theorem mollifiedKernel_hasCompactSupport {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (mollifiedKernel k δ) := by
  refine HasCompactSupport.comp_left ?_ (mul_zero _)
  exact k.hasCompactSupport_toFun.comp_homeomorph
    (Homeomorph.smul (Units.mk0 δ⁻¹ (inv_ne_zero hδ.ne')))

theorem mollifiedKernel_integrable {d : ℕ} (k : SymmetricPositiveMollifier d) {δ : ℝ}
    (hδ : 0 < δ) : Integrable (mollifiedKernel k δ) :=
  (mollifiedKernel_continuous k δ).integrable_of_hasCompactSupport
    (mollifiedKernel_hasCompactSupport k hδ)

theorem integral_mollifiedKernel {d : ℕ} (k : SymmetricPositiveMollifier d) {δ : ℝ}
    (hδ : 0 < δ) : ∫ y : State d, mollifiedKernel k δ y = 1 := by
  have hdim : Module.finrank ℝ (State d) = d := finrank_euclideanSpace_fin
  have hcov : ∫ y : State d, k (δ⁻¹ • y) = δ ^ d * ∫ x : State d, k x := by
    rw [Measure.integral_comp_smul_of_nonneg volume k δ⁻¹ (hR := (inv_pos.mpr hδ).le), hdim,
      inv_pow, inv_inv, smul_eq_mul]
  rw [show (fun y ↦ mollifiedKernel k δ y) = fun y ↦ δ ^ (-(d : ℤ)) * k (δ⁻¹ • y) from rfl,
    integral_const_mul, hcov, k.integral_eq_one, mul_one,
    zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero d hδ.ne')]

/-- Convolution $(k_\delta * \mu)(y) = \int_{\mathbb{R}^d} k_\delta(y - x)\,d\mu(x)$ of a
symmetric positive mollifier with a probability measure $\mu \in \mathcal{P}(\mathbb{R}^d)$. -/
noncomputable def mollifiedDensity {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ)
    (μ : ProbabilityMeasure (State d)) (y : State d) : ℝ :=
  ∫ x : State d, mollifiedKernel k δ (y - x) ∂(μ : Measure (State d))

@[simp, grind =]
theorem mollifiedDensity_apply {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ)
    (μ : ProbabilityMeasure (State d)) (y : State d) :
    mollifiedDensity k δ μ y =
      ∫ x : State d, mollifiedKernel k δ (y - x) ∂(μ : Measure (State d)) := rfl

/-- Interaction kernel $K_\delta(x - z) = \int_{\mathbb{R}^d} k_\delta(y - x)\,k_\delta(y - z)\,dy$
from the Particle Method section. -/
noncomputable def mollifiedInteractionKernel {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ)
    (w : State d) : ℝ :=
  ∫ y : State d, mollifiedKernel k δ (y - w) * mollifiedKernel k δ y

theorem mollifiedInteractionKernel_eq_integral {d : ℕ} (k : SymmetricPositiveMollifier d) (δ : ℝ)
    (x z : State d) :
    mollifiedInteractionKernel k δ (x - z) =
      ∫ y : State d, mollifiedKernel k δ (y - x) * mollifiedKernel k δ (y - z) := by
  dsimp only [mollifiedInteractionKernel]
  rw [← integral_sub_right_eq_self (μ := volume)
    (fun y ↦ mollifiedKernel k δ (y - (x - z)) * mollifiedKernel k δ y) z]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [show y - z - (x - z) = y - x by abel]

/-- Mollified $L^2$-density energy $\mathcal{F}_{\varepsilon,\delta}(\mu) =
\frac{1}{\varepsilon} \int_{\mathbb{R}^d} |k_\delta * \mu(y)|^2\,dy$ (`\eqref{Fepsdeldef}`). -/
noncomputable def mollifiedDensityEnergy {d : ℕ} (k : SymmetricPositiveMollifier d)
    (ε δ : ℝ) (μ : ProbabilityMeasure (State d)) : ℝ≥0∞ :=
  (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (∫ y : State d, (mollifiedDensity k δ μ y) ^ 2)

@[simp, grind =]
theorem mollifiedDensityEnergy_def {d : ℕ} (k : SymmetricPositiveMollifier d)
    (ε δ : ℝ) (μ : ProbabilityMeasure (State d)) :
    mollifiedDensityEnergy k ε δ μ =
      (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (∫ y : State d, (mollifiedDensity k δ μ y) ^ 2) := rfl

/-- Total objective $\mathcal{E}_{\varepsilon,\delta}(\mathbb{P}) = \mathcal{G}(\mathbb{P}) +
\mathcal{F}_{\varepsilon,\delta}(E_\#\mathbb{P})$ of problem `\eqref{eq:OTsamp2epdel}`. -/
noncomputable def rotEpsDeltaEnergy {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) (ε δ : ℝ)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) : ℝ≥0∞ :=
  controlCost T P +
    mollifiedDensityEnergy k ε δ (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)

theorem rotEpsDeltaEnergy_def {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) (ε δ : ℝ)
    (P : ProbabilityMeasure (ControlDomain d m T Ω U)) :
    rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ P =
      controlCost T P +
        mollifiedDensityEnergy k ε δ (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) := rfl

/-- Empirical probability measure $\mathbb{P}_N = \frac{1}{N} \sum_{i=1}^N \delta_{(x_{i,0}, u_i)}$
on $\Omega \times \mathcal{U}$ associated with an $N$-particle configuration (`N ≥ 1`). -/
noncomputable def empiricalPlan {d m N : ℕ} [NeZero N] {T : ℝ} {Ω : Set (State d)}
    {U : Set (Ctrl m)} (pts : Fin N → ControlDomain d m T Ω U) :
    ProbabilityMeasure (ControlDomain d m T Ω U) :=
  ⟨((N : ℝ≥0∞)⁻¹) • Measure.sum (fun i : Fin N ↦ Measure.dirac (pts i)), by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)⟩

@[simp, grind =]
theorem empiricalPlan_toMeasure {d m N : ℕ} [NeZero N] {T : ℝ} {Ω : Set (State d)}
    {U : Set (Ctrl m)} (pts : Fin N → ControlDomain d m T Ω U) :
    (empiricalPlan pts : Measure (ControlDomain d m T Ω U)) =
      ((N : ℝ≥0∞)⁻¹) • Measure.sum (fun i : Fin N ↦ Measure.dirac (pts i)) := rfl

/-- Finite-particle objective $\mathcal{E}_{\varepsilon,\delta,N}(\mathbf{x}_0, \mathbf{u})$ of
problem `\eqref{eq:OTsamp2epdelN}` (`N ≥ 1`). -/
noncomputable def particleEnergy {d m N : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) {Ω : Set (State d)} {U : Set (Ctrl m)}
    (k : SymmetricPositiveMollifier d) (ε δ : ℝ)
    (pts : Fin N → ControlDomain d m T Ω U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (pts i).2.1‖ ^ 2 +
    ((N : ℝ) ^ 2 * ε)⁻¹ *
      ∑ i : Fin N, ∑ j : Fin N,
        mollifiedInteractionKernel k δ
          (endpointOnDomain f₀ f T (pts i) - endpointOnDomain f₀ f T (pts j))

theorem mollifiedDensity_nonneg {d : ℕ} (k : SymmetricPositiveMollifier d) {δ : ℝ} (hδ : 0 < δ)
    (μ : ProbabilityMeasure (State d)) (y : State d) :
    0 ≤ mollifiedDensity k δ μ y :=
  integral_nonneg fun x ↦ mollifiedKernel_nonneg k hδ (y - x)

private lemma mollifiedKernel_bound {d : ℕ} (k : SymmetricPositiveMollifier d) {δ : ℝ}
    (hδ : 0 < δ) : ∃ Mk, 0 ≤ Mk ∧ ∀ y : State d, ‖mollifiedKernel k δ y‖ ≤ Mk := by
  obtain ⟨M, hM_nn, hM⟩ := k.bounded
  refine ⟨δ ^ (-(d : ℤ)) * M, mul_nonneg (zpow_nonneg hδ.le _) hM_nn, fun y ↦ ?_⟩
  rw [Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ y)]
  exact mul_le_mul_of_nonneg_left (hM _) (zpow_nonneg hδ.le _)

theorem continuous_mollifiedDensity_of_measure {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : ProbabilityMeasure (State d) × State d ↦
      mollifiedDensity k δ p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  intro s p hs
  have h1 : Tendsto (fun n ↦ (s n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hs
  have h2 : Tendsto (fun n ↦ (s n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hs
  obtain ⟨Mk, _, hbound⟩ := mollifiedKernel_bound k hδ
  have hk_uc : UniformContinuous (mollifiedKernel k δ) :=
    (mollifiedKernel_hasCompactSupport k hδ).uniformContinuous_of_continuous
      (mollifiedKernel_continuous k δ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hk_uc (ε / 3) (by positivity)
  let φ : State d →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ mollifiedKernel k δ (p.2 - x),
        (mollifiedKernel_continuous k δ).comp (continuous_const.sub continuous_id)⟩
      (2 * Mk) fun x y ↦ by
        dsimp only [ContinuousMap.coe_mk]
        have hx1 := hbound (p.2 - x)
        have hy1 := hbound (p.2 - y)
        rw [Real.norm_eq_abs] at hx1 hy1
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith)
  have hweak : Tendsto (fun n ↦ ∫ x, φ x ∂((s n).1 : Measure (State d))) atTop
      (𝓝 (∫ x, φ x ∂(p.1 : Measure (State d)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1 φ
  have h_unif_ev : ∀ᶠ n in atTop,
      |mollifiedDensity k δ (s n).1 (s n).2 - ∫ x, φ x ∂((s n).1 : Measure (State d))| ≤
        ε / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp h2 η hη_pos] with n hn
    have hdiff : mollifiedDensity k δ (s n).1 (s n).2 - ∫ x, φ x ∂((s n).1 : Measure (State d)) =
        ∫ x, (mollifiedKernel k δ ((s n).2 - x) - φ x) ∂((s n).1 : Measure (State d)) := by
      have hc : Continuous (fun x ↦ mollifiedKernel k δ ((s n).2 - x)) :=
        (mollifiedKernel_continuous k δ).comp (continuous_const.sub continuous_id)
      have hi1 : Integrable (fun x ↦ mollifiedKernel k δ ((s n).2 - x))
          ((s n).1 : Measure (State d)) :=
        Integrable.of_bound hc.aestronglyMeasurable Mk (Eventually.of_forall fun x ↦ hbound _)
      have hi2 : Integrable φ ((s n).1 : Measure (State d)) := φ.integrable _
      exact (integral_sub hi1 hi2).symm
    rw [hdiff, ← Real.norm_eq_abs]
    have hpt : ∀ x : State d, ‖mollifiedKernel k δ ((s n).2 - x) - φ x‖ ≤ ε / 3 := fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hη ?_).le
      simpa [dist_sub_right] using hn
    calc ‖∫ x, (mollifiedKernel k δ ((s n).2 - x) - φ x) ∂((s n).1 : Measure (State d))‖
      _ ≤ ∫ x, ‖mollifiedKernel k δ ((s n).2 - x) - φ x‖ ∂((s n).1 : Measure (State d)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x, ε / 3 ∂((s n).1 : Measure (State d)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall hpt)
      _ = ε / 3 := by simp
  filter_upwards [h_unif_ev, Metric.tendsto_nhds.mp hweak (ε / 3) (by positivity)] with n hn1 hn2
  rw [Real.dist_eq]
  have htri : |mollifiedDensity k δ (s n).1 (s n).2 - mollifiedDensity k δ p.1 p.2| ≤
      |mollifiedDensity k δ (s n).1 (s n).2 - ∫ x, φ x ∂((s n).1 : Measure (State d))| +
      |∫ x, φ x ∂((s n).1 : Measure (State d)) - mollifiedDensity k δ p.1 p.2| :=
    abs_sub_le _ _ _
  have hlim_eq : ∫ x, φ x ∂(p.1 : Measure (State d)) = mollifiedDensity k δ p.1 p.2 := rfl
  rw [Real.dist_eq, hlim_eq] at hn2
  change |mollifiedDensity k δ (s n).1 (s n).2 - mollifiedDensity k δ p.1 p.2| < ε
  linarith

private lemma integrable_mollifiedDensity_sq {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) (μ : ProbabilityMeasure (State d)) :
    Integrable (fun y : State d ↦ (mollifiedDensity k δ μ y) ^ 2) := by
  obtain ⟨Mk, _, hbound⟩ := mollifiedKernel_bound k hδ
  have h_le_Mk : ∀ y : State d, mollifiedDensity k δ μ y ≤ Mk := fun y ↦ by
    calc mollifiedDensity k δ μ y
      _ = ∫ x, mollifiedKernel k δ (y - x) ∂(μ : Measure (State d)) := rfl
      _ ≤ ∫ _x, Mk ∂(μ : Measure (State d)) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hbound _)
      _ = Mk := by simp
  have h_l1 : Integrable (fun y : State d ↦ mollifiedDensity k δ μ y) := by
    have hcont : Continuous (fun y : State d ↦ mollifiedDensity k δ μ y) :=
      (continuous_mollifiedDensity_of_measure k hδ).comp (continuous_const.prodMk continuous_id)
    have h_tonelli : ∫⁻ y : State d, ENNReal.ofReal (mollifiedDensity k δ μ y) = 1 := by
      have h_inner : ∀ y : State d, ENNReal.ofReal (mollifiedDensity k δ μ y) =
          ∫⁻ x : State d, ENNReal.ofReal (mollifiedKernel k δ (y - x))
            ∂(μ : Measure (State d)) := by
        intro y
        have hc : Continuous (fun x ↦ mollifiedKernel k δ (y - x)) :=
          (mollifiedKernel_continuous k δ).comp (continuous_const.sub continuous_id)
        have hi : Integrable (fun x ↦ mollifiedKernel k δ (y - x)) (μ : Measure (State d)) :=
          Integrable.of_bound hc.aestronglyMeasurable Mk (Eventually.of_forall fun x ↦ hbound _)
        exact ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
      simp_rw [h_inner]
      rw [lintegral_lintegral_swap]
      · have h_x : ∀ x : State d,
            ∫⁻ y : State d, ENNReal.ofReal (mollifiedKernel k δ (y - x)) = 1 := fun x ↦ by
          rw [lintegral_sub_right_eq_self (μ := volume)
              (fun y ↦ ENNReal.ofReal (mollifiedKernel k δ y)) x,
            ← ofReal_integral_eq_lintegral_ofReal (mollifiedKernel_integrable k hδ)
              (Eventually.of_forall fun y ↦ mollifiedKernel_nonneg k hδ y),
            integral_mollifiedKernel k hδ, ENNReal.ofReal_one]
        simp_rw [h_x]
        simp
      · exact ((mollifiedKernel_continuous k δ).comp
          (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y : State d ↦ ‖mollifiedDensity k δ μ y‖ₑ) =
        fun y ↦ ENNReal.ofReal (mollifiedDensity k δ μ y) := funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal (mollifiedDensity_nonneg k hδ μ y)]
    rw [heq, h_tonelli]
    exact ENNReal.one_lt_top
  refine (h_l1.const_mul Mk).mono' ?_ ?_
  · exact ((continuous_mollifiedDensity_of_measure k hδ).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.pow 2
  · filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (h_le_Mk y) (mollifiedDensity_nonneg k hδ μ y)

theorem lowerSemicontinuous_mollifiedDensityEnergy {d : ℕ} (k : SymmetricPositiveMollifier d)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    LowerSemicontinuous (mollifiedDensityEnergy k ε δ) := by
  have hsc_int : LowerSemicontinuous (fun μ : ProbabilityMeasure (State d) ↦
      ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ y) ^ 2)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    rw [← isSeqClosed_iff_isClosed]
    intro μ_seq μ_lim hμ_seq hlim
    have hpt : ∀ y : State d,
        Tendsto (fun n ↦ ENNReal.ofReal ((mollifiedDensity k δ (μ_seq n) y) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((mollifiedDensity k δ μ_lim y) ^ 2))) := fun y ↦ by
      have hcont := (continuous_mollifiedDensity_of_measure k hδ).tendsto (μ_lim, y)
      exact (ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto _ |>.comp
        (hcont.comp (hlim.prodMk_nhds tendsto_const_nhds))
    have hm : ∀ n, AEMeasurable (fun y : State d ↦
        ENNReal.ofReal ((mollifiedDensity k δ (μ_seq n) y) ^ 2)) volume := fun n ↦
      (((continuous_mollifiedDensity_of_measure k hδ).comp
        (continuous_const.prodMk continuous_id)).measurable.pow_const 2).ennreal_ofReal.aemeasurable
    have hfatou : ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ_lim y) ^ 2) ≤
        liminf (fun n ↦ ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ (μ_seq n) y) ^ 2))
          atTop := by
      calc ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ_lim y) ^ 2)
        _ = ∫⁻ y : State d, liminf (fun n ↦
              ENNReal.ofReal ((mollifiedDensity k δ (μ_seq n) y) ^ 2)) atTop :=
            lintegral_congr fun y ↦ (hpt y).liminf_eq.symm
        _ ≤ liminf (fun n ↦ ∫⁻ y : State d,
              ENNReal.ofReal ((mollifiedDensity k δ (μ_seq n) y) ^ 2)) atTop :=
            lintegral_liminf_le' hm
    exact hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hμ_seq).frequently)
  have heq : mollifiedDensityEnergy k ε δ = fun μ ↦ (ENNReal.ofReal ε)⁻¹ *
      ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ y) ^ 2) := by
    ext μ
    rw [mollifiedDensityEnergy_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_mollifiedDensity_sq k hδ μ) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [heq]
  intro μ a ha
  have h_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hb : ENNReal.ofReal ε * a <
      ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ y) ^ 2) := by
    have h1 := ENNReal.mul_lt_mul_left h_pos.ne' ENNReal.ofReal_ne_top ha
    have h2 : ((ENNReal.ofReal ε)⁻¹ *
        ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ y) ^ 2)) * ENNReal.ofReal ε =
        ∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ μ y) ^ 2) := by
      rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    rw [mul_comm a (ENNReal.ofReal ε)] at h1
    exact h2 ▸ h1
  filter_upwards [hsc_int μ (ENNReal.ofReal ε * a) hb] with ν hν
  have h_inv_pos : 0 < (ENNReal.ofReal ε)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have h_inv_top : (ENNReal.ofReal ε)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h_pos.ne'
  have h1 := ENNReal.mul_lt_mul_left h_inv_pos.ne' h_inv_top hν
  have h2 : (ENNReal.ofReal ε * a) * (ENNReal.ofReal ε)⁻¹ = a := by
    rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel h_pos.ne' ENNReal.ofReal_ne_top, one_mul]
  rw [mul_comm (ENNReal.ofReal ε)⁻¹
    (∫⁻ y : State d, ENNReal.ofReal ((mollifiedDensity k δ ν y) ^ 2))]
  exact h2 ▸ h1

theorem mollifiedDensityEnergy_eq_double_integral {d : ℕ} (k : SymmetricPositiveMollifier d)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (μ : ProbabilityMeasure (State d)) :
    mollifiedDensityEnergy k ε δ μ =
      (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal
        (∫ x : State d, ∫ z : State d, mollifiedInteractionKernel k δ (x - z)
          ∂(μ : Measure (State d)) ∂(μ : Measure (State d))) := by
  rw [mollifiedDensityEnergy_def]
  congr 2
  obtain ⟨Mk, _, hbound⟩ := mollifiedKernel_bound k hδ
  have hsq : ∀ y : State d, (mollifiedDensity k δ μ y) ^ 2 =
      ∫ p : State d × State d, mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)
        ∂((μ : Measure (State d)).prod (μ : Measure (State d))) := fun y ↦ by
    rw [sq, mollifiedDensity_apply, ← integral_prod_mul]
  have hc1 : Continuous (fun q : (State d × State d) × State d ↦
      mollifiedKernel k δ (q.2 - q.1.1)) :=
    (mollifiedKernel_continuous k δ).comp
      (continuous_snd.sub (continuous_fst.comp continuous_fst))
  have hc2 : Continuous (fun q : (State d × State d) × State d ↦
      mollifiedKernel k δ (q.2 - q.1.2)) :=
    (mollifiedKernel_continuous k δ).comp
      (continuous_snd.sub (continuous_snd.comp continuous_fst))
  have hc12 : Continuous (fun q : (State d × State d) × State d ↦
      mollifiedKernel k δ (q.2 - q.1.1) * mollifiedKernel k δ (q.2 - q.1.2)) := hc1.mul hc2
  have hstr : StronglyMeasurable (fun q : (State d × State d) × State d ↦
      mollifiedKernel k δ (q.2 - q.1.1) * mollifiedKernel k δ (q.2 - q.1.2)) :=
    hc12.stronglyMeasurable
  have h_integrand_prod : Integrable (fun q : (State d × State d) × State d ↦
      mollifiedKernel k δ (q.2 - q.1.1) * mollifiedKernel k δ (q.2 - q.1.2))
      (((μ : Measure (State d)).prod (μ : Measure (State d))).prod volume) := by
    refine (integrable_prod_iff hstr.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun p ↦ ?_, ?_⟩
    · refine ((mollifiedKernel_integrable k hδ).comp_sub_right p.2 |>.const_mul Mk).mono' ?_ ?_
      · exact (hc12.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards with y
        rw [norm_mul, Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _),
          Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _)]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hbound _))
          (mollifiedKernel_nonneg k hδ _)
    · have hstr_int : StronglyMeasurable (fun p : State d × State d ↦
          ∫ y : State d, ‖mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)‖) :=
        hstr.norm.integral_prod_right'
      refine Integrable.of_bound hstr_int.aestronglyMeasurable Mk (Eventually.of_forall fun p ↦ ?_)
      have h_nn : 0 ≤ ∫ y : State d,
          ‖mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg h_nn]
      have hi_rhs : Integrable (fun y : State d ↦ Mk * mollifiedKernel k δ (y - p.2)) :=
        (mollifiedKernel_integrable k hδ).comp_sub_right p.2 |>.const_mul Mk
      have hi_lhs : Integrable (fun y : State d ↦
          ‖mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)‖) :=
        hi_rhs.mono'
          ((hc12.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [norm_norm, norm_mul, Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _),
              Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _)]
            exact mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hbound _))
              (mollifiedKernel_nonneg k hδ _))
      calc ∫ y : State d, ‖mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)‖
        _ ≤ ∫ y : State d, Mk * mollifiedKernel k δ (y - p.2) := by
            refine integral_mono hi_lhs hi_rhs fun y ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _),
              Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ _)]
            exact mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hbound _))
              (mollifiedKernel_nonneg k hδ _)
        _ = Mk := by
            rw [integral_const_mul, integral_sub_right_eq_self, integral_mollifiedKernel k hδ,
              mul_one]
  have heq_f : (fun p : State d × State d ↦ mollifiedInteractionKernel k δ (p.1 - p.2)) =
      fun p ↦ ∫ y : State d, mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2) :=
    funext fun p ↦ mollifiedInteractionKernel_eq_integral k δ p.1 p.2
  calc ∫ y : State d, (mollifiedDensity k δ μ y) ^ 2
    _ = ∫ y : State d, ∫ p : State d × State d,
          mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2)
          ∂((μ : Measure (State d)).prod (μ : Measure (State d))) := by
        refine integral_congr_ae (Eventually.of_forall hsq)
    _ = ∫ p : State d × State d, (∫ y : State d,
          mollifiedKernel k δ (y - p.1) * mollifiedKernel k δ (y - p.2))
          ∂((μ : Measure (State d)).prod (μ : Measure (State d))) :=
        (integral_prod_symm _ h_integrand_prod).symm.trans (integral_prod _ h_integrand_prod)
    _ = ∫ p : State d × State d, mollifiedInteractionKernel k δ (p.1 - p.2)
          ∂((μ : Measure (State d)).prod (μ : Measure (State d))) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        exact (mollifiedInteractionKernel_eq_integral k δ p.1 p.2).symm
    _ = ∫ x : State d, ∫ z : State d, mollifiedInteractionKernel k δ (x - z)
          ∂(μ : Measure (State d)) ∂(μ : Measure (State d)) :=
        integral_prod (fun p : State d × State d ↦ mollifiedInteractionKernel k δ (p.1 - p.2))
          (heq_f ▸ h_integrand_prod.integral_prod_left)

theorem rotEpsDeltaEnergy_empiricalPlan {d m N : ℕ} [NeZero N] (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (pts : Fin N → ControlDomain d m T Ω U) :
    rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (empiricalPlan pts) =
      ENNReal.ofReal (particleEnergy f₀ f T k ε δ pts) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h_cost : controlCost T (empiricalPlan pts) = ENNReal.ofReal
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖(toWeakSpace ℝ (L2Ctrl m T)).symm (pts i).2.1‖ ^ 2) := by
    have hmeas_g : Measurable (fun p : ControlDomain d m T Ω U ↦
        ENNReal.ofReal (‖(toWeakSpace ℝ (L2Ctrl m T)).symm p.2.1‖ ^ 2)) :=
      ((lowerSemicontinuous_norm_sq_weakL2.comp continuous_subtype_val).measurable.comp
        continuous_snd.measurable).ennreal_ofReal
    rw [controlCost_def, empiricalPlan_toMeasure, lintegral_smul_measure, lintegral_sum_measure]
    simp_rw [lintegral_dirac' _ hmeas_g, tsum_fintype, smul_eq_mul]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN_pos.le),
      ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
  have hmE : Measurable (endpointOnDomain f₀ f T (Ω := Ω) (U := U)) :=
    (continuous_endpointOnDomain hT hf hU_comp hU_conv).measurable
  have h_push : (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan pts) :
      Measure (State d)) =
      ((N : ℝ≥0∞)⁻¹) • Measure.sum
        (fun i : Fin N ↦ Measure.dirac (endpointOnDomain f₀ f T (pts i))) := by
    rw [pushforwardEndpoint_toMeasure, empiricalPlan_toMeasure, Measure.map_smul,
      Measure.map_sum hmE.aemeasurable]
    · congr 2
      ext i : 1
      ext s hs
      rw [Measure.map_apply hmE hs, Measure.dirac_apply' _ (hmE hs), Measure.dirac_apply' _ hs]
      rfl
    · exact hmE.aemeasurable
  have h_moll : mollifiedDensityEnergy k ε δ
      (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan pts)) =
      ENNReal.ofReal (((N : ℝ) ^ 2 * ε)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        mollifiedInteractionKernel k δ
          (endpointOnDomain f₀ f T (pts i) - endpointOnDomain f₀ f T (pts j))) := by
    rw [mollifiedDensityEnergy_eq_double_integral k ε hδ]
    have hint_sum : ∀ φ : State d → ℝ, Integrable φ
        (Measure.sum (fun i : Fin N ↦ Measure.dirac (endpointOnDomain f₀ f T (pts i)))) :=
      fun φ ↦ integrable_sum_measure (fun _ ↦ integrable_dirac (by simp))
        (hasSum_fintype _).summable
    have h_int_eq :
        ∫ x : State d, ∫ z : State d, mollifiedInteractionKernel k δ (x - z)
          ∂(pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan pts) :
            Measure (State d))
          ∂(pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan pts) :
            Measure (State d)) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          mollifiedInteractionKernel k δ
            (endpointOnDomain f₀ f T (pts i) - endpointOnDomain f₀ f T (pts j)) := by
      have h_int_K : ∀ x : State d,
          ∫ z : State d, mollifiedInteractionKernel k δ (x - z)
            ∂(pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (empiricalPlan pts) :
              Measure (State d)) =
          (N : ℝ)⁻¹ * ∑ j : Fin N,
            mollifiedInteractionKernel k δ (x - endpointOnDomain f₀ f T (pts j)) := fun x ↦ by
        rw [h_push, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
          integral_sum_measure (hint_sum _)]
        simp_rw [integral_dirac, tsum_fintype]
      simp_rw [h_int_K]
      rw [h_push, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        integral_sum_measure (hint_sum _)]
      simp_rw [integral_dirac, tsum_fintype, ← Finset.mul_sum]
      ring
    rw [h_int_eq, ← ENNReal.ofReal_inv_of_pos hε,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), ← mul_assoc, ← mul_inv,
      mul_comm ε ((N : ℝ) ^ 2)]
  rw [rotEpsDeltaEnergy_def, h_cost, h_moll, ← ENNReal.ofReal_add]
  · rfl
  · positivity
  · refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hε.le)) ?_
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rw [mollifiedInteractionKernel_eq_integral]
    exact integral_nonneg fun y ↦ mul_nonneg (mollifiedKernel_nonneg k hδ _)
      (mollifiedKernel_nonneg k hδ _)

end MollifiersAndParticles

/-! ### Existence and Feasibility (`thm:existence`) -/

section Existence

/-- **Theorem 1 (Feasibility of `ROT`)**: under Assumptions 1–3, there exists
$\mathbb{P} \in \mathcal{P}(\Omega \times \mathcal{U})$ such that $E_\#\mathbb{P} = m_R$. -/
theorem feasible_rot {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    ∃ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P =
        uniformReachableMeasure f₀ f T Ω U hpos hfin := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace (ControlDomain d m T Ω U) := polishSpace_controlDomain hΩ hU_comp hU_conv
  have : Nonempty (ControlDomain d m T Ω U) := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨u⟩ := nonempty_admissibleCtrl (m := m) (T := T) hU_ne
    exact ⟨(⟨x₀, hx₀⟩, u)⟩
  let mR_dom := uniformReachableDomainMeasure f₀ f T hT hf hΩ hU_comp hU_conv hpos hfin
  have hE_cont : Continuous (endpointToReachable f₀ f T (Ω := Ω) (U := U)) :=
    continuous_endpointToReachable hT hf hU_comp hU_conv
  have hE_surj : Surjective (endpointToReachable f₀ f T (Ω := Ω) (U := U)) :=
    surjective_endpointToReachable
  have hgraph : MeasurableSet (SetValuedMap.graph
      (fun _ : ReachableDomain f₀ f T Ω U ↦ (univ : Set (ControlDomain d m T Ω U)))) := by
    have heq : SetValuedMap.graph
        (fun _ : ReachableDomain f₀ f T Ω U ↦ (univ : Set (ControlDomain d m T Ω U))) = univ := by
      ext ⟨y, x⟩; simp
    rw [heq]; exact MeasurableSet.univ
  have hmem : ∀ᵐ y ∂(mR_dom : Measure (ReachableDomain f₀ f T Ω U)),
      y ∈ (endpointToReachable f₀ f T (Ω := Ω) (U := U)) '' univ :=
    Eventually.of_forall fun y ↦ ⟨(hE_surj y).choose, trivial, (hE_surj y).choose_spec⟩
  obtain ⟨s, hs_meas, hs_ae⟩ := exists_measurable_ae_filippov
    (mR_dom : Measure (ReachableDomain f₀ f T Ω U))
    hgraph (hE_cont.measurable.comp measurable_snd) measurable_id.aemeasurable hmem
  let P : ProbabilityMeasure (ControlDomain d m T Ω U) :=
    ⟨(mR_dom : Measure (ReachableDomain f₀ f T Ω U)).map s, inferInstance⟩
  refine ⟨P, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [pushforwardEndpoint_toMeasure]
  change (((mR_dom : Measure (ReachableDomain f₀ f T Ω U)).map s).map (endpointOnDomain f₀ f T)) =
    (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d))
  rw [Measure.map_map (continuous_endpointOnDomain hT hf hU_comp hU_conv).measurable hs_meas]
  have hae : (endpointOnDomain f₀ f T ∘ s) =ᵐ[(mR_dom : Measure (ReachableDomain f₀ f T Ω U))]
      Subtype.val := by
    filter_upwards [hs_ae] with y hy
    exact congrArg Subtype.val hy.2
  rw [Measure.map_congr hae, ← ProbabilityMeasure.toMeasure_map,
    map_val_uniformReachableDomainMeasure hT hf hΩ hU_comp hU_conv hpos hfin]

/-- **Theorem 1 (`rot`)**: under Assumptions 1–3, the problem `\eqref{eq:OTsamp2}` attains its
global minimum on $\mathcal{P}(\Omega \times \mathcal{U})$, with finite optimal value. -/
theorem exists_minimizer_rot {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    ∃ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      IsMinOn (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin) univ P ∧
        rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P < ⊤ := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace (ControlDomain d m T Ω U) := polishSpace_controlDomain hΩ hU_comp hU_conv
  have hlsc : LowerSemicontinuous (rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin) :=
    (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv).add
      ((lowerSemicontinuous_barrierEnergy f₀ f T Ω U hpos hfin).comp
        (continuous_pushforwardEndpoint hT hf hU_comp hU_conv))
  obtain ⟨P₀, hP₀_eq⟩ := feasible_rot hT hf hΩ_ne hΩ hU_ne hU_comp hU_conv hpos hfin
  have : Nonempty (ProbabilityMeasure (ControlDomain d m T Ω U)) := ⟨P₀⟩
  obtain ⟨P_min, -, hmin⟩ := (hlsc.lowerSemicontinuousOn univ).exists_isMinOn
    univ_nonempty isCompact_univ
  refine ⟨P_min, hmin, ?_⟩
  have hle : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P_min ≤
      rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P₀ := hmin (mem_univ P₀)
  have hP₀_lt : rotEnergy f₀ f T hT hf hU_comp hU_conv hpos hfin P₀ < ⊤ := by
    rw [rotEnergy_def, hP₀_eq, barrierEnergy_eq_zero_iff.mpr rfl, add_zero]
    exact controlCost_lt_top hT hU_comp P₀
  exact hle.trans_lt hP₀_lt

/-- **Theorem 1 (`rotEps`)**: under Assumptions 1–3 and $\varepsilon > 0$, the penalized problem
`\eqref{eq:OTsamp2ep}` attains its global minimum on $\mathcal{P}(\Omega \times \mathcal{U})$,
with finite optimal value. -/
theorem exists_minimizer_rotEps {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      IsMinOn (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε) univ P ∧
        rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P < ⊤ := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace (ControlDomain d m T Ω U) := polishSpace_controlDomain hΩ hU_comp hU_conv
  have hR_comp : IsCompact (reachableSet f₀ f T Ω U) :=
    isCompact_reachableSet hT hf hΩ hU_comp hU_conv
  let S := {μ : ProbabilityMeasure (State d) |
    (μ : Measure (State d)) (reachableSet f₀ f T Ω U)ᶜ = 0}
  have hlsc_F : LowerSemicontinuous (fun P : ProbabilityMeasure (ControlDomain d m T Ω U) ↦
      l2DensityEnergy ε (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P)) := by
    have hlscOn := lowerSemicontinuousOn_l2DensityEnergy_of_isCompact (d := d) hε hR_comp
    intro P a ha
    have hmem : pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P ∈ S :=
      pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv P
    have hnbhd := hlscOn (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv P) hmem a ha
    rw [eventually_nhdsWithin_iff] at hnbhd
    have hcont : ContinuousAt
        (pushforwardEndpoint f₀ f T hT hf hU_comp hU_conv (Ω := Ω) (U := U)) P :=
      (continuous_pushforwardEndpoint hT hf hU_comp hU_conv).continuousAt
    filter_upwards [hcont.tendsto.eventually hnbhd] with Q hQ
    exact hQ (pushforwardEndpoint_compl_reachableSet hT hf hΩ hU_comp hU_conv Q)
  have hlsc : LowerSemicontinuous (rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε) :=
    (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv).add hlsc_F
  obtain ⟨P₀, hP₀_eq⟩ := feasible_rot hT hf hΩ_ne hΩ hU_ne hU_comp hU_conv hpos hfin
  have : Nonempty (ProbabilityMeasure (ControlDomain d m T Ω U)) := ⟨P₀⟩
  obtain ⟨P_min, -, hmin⟩ := (hlsc.lowerSemicontinuousOn univ).exists_isMinOn
    univ_nonempty isCompact_univ
  refine ⟨P_min, hmin, ?_⟩
  have hle : rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P_min ≤
      rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P₀ := hmin (mem_univ P₀)
  have hP₀_lt : rotEpsEnergy f₀ f T hT hf hU_comp hU_conv ε P₀ < ⊤ := by
    rw [rotEpsEnergy_def, hP₀_eq,
      l2DensityEnergy_uniformReachableMeasure hT hf hΩ hU_comp hU_conv hpos hfin hε]
    refine ENNReal.add_lt_top.mpr ⟨controlCost_lt_top hT hU_comp P₀, ENNReal.inv_lt_top.mpr ?_⟩
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' hpos.ne'
  exact hle.trans_lt hP₀_lt

/-- **Theorem 1 (`rotEpsDelta`)**: under Assumptions 1–2 and $\varepsilon, \delta > 0$, the
mollified problem `\eqref{eq:OTsamp2epdel}` attains its global minimum on
$\mathcal{P}(\Omega \times \mathcal{U})$. -/
theorem exists_minimizer_rotEpsDelta {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ P : ProbabilityMeasure (ControlDomain d m T Ω U),
      IsMinOn (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ) univ P := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : PolishSpace (ControlDomain d m T Ω U) := polishSpace_controlDomain hΩ hU_comp hU_conv
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨u₀⟩ := nonempty_admissibleCtrl (m := m) (T := T) hU_ne
  have : Nonempty (ProbabilityMeasure (ControlDomain d m T Ω U)) :=
    ⟨diracProba (⟨x₀, hx₀⟩, u₀)⟩
  have hlsc : LowerSemicontinuous (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ) :=
    (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv).add
      ((lowerSemicontinuous_mollifiedDensityEnergy k hε hδ).comp
        (continuous_pushforwardEndpoint hT hf hU_comp hU_conv))
  obtain ⟨P_min, -, hmin⟩ := (hlsc.lowerSemicontinuousOn univ).exists_isMinOn
    univ_nonempty isCompact_univ
  exact ⟨P_min, hmin⟩

/-- **Theorem 1 (`particleEnergy`)**: under Assumptions 1–2 and $\varepsilon, \delta > 0$, the
$N$-particle optimization problem `\eqref{eq:OTsamp2epdelN}` (`N ≥ 1`) attains its global minimum
on $\Omega^N \times \mathcal{U}^N$. -/
theorem exists_minimizer_particle {d m N : ℕ} [NeZero N] {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) (hΩ : IsCompact Ω) {U : Set (Ctrl m)}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (k : SymmetricPositiveMollifier d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ pts : Fin N → ControlDomain d m T Ω U,
      IsMinOn (particleEnergy f₀ f T k ε δ) univ pts := by
  have : CompactSpace (ControlDomain d m T Ω U) := compactSpace_controlDomain hΩ hU_comp hU_conv
  have : CompactSpace (Fin N → ControlDomain d m T Ω U) := Pi.compactSpace
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨u₀⟩ := nonempty_admissibleCtrl (m := m) (T := T) hU_ne
  have : Nonempty (Fin N → ControlDomain d m T Ω U) := ⟨fun _ ↦ (⟨x₀, hx₀⟩, u₀)⟩
  have hlsc_part : LowerSemicontinuous (fun pts : Fin N → ControlDomain d m T Ω U ↦
      ENNReal.ofReal (particleEnergy f₀ f T k ε δ pts)) := by
    have heq : (fun pts : Fin N → ControlDomain d m T Ω U ↦
        ENNReal.ofReal (particleEnergy f₀ f T k ε δ pts)) =
        fun pts ↦ rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ (empiricalPlan pts) := by
      ext pts
      exact (rotEpsDeltaEnergy_empiricalPlan f₀ f T hT hf hU_comp hU_conv k hε hδ pts).symm
    rw [heq]
    have hlsc_E : LowerSemicontinuous (rotEpsDeltaEnergy f₀ f T hT hf hU_comp hU_conv k ε δ) :=
      (lowerSemicontinuous_controlCost T hΩ hU_comp hU_conv).add
        ((lowerSemicontinuous_mollifiedDensityEnergy k hε hδ).comp
          (continuous_pushforwardEndpoint hT hf hU_comp hU_conv))
    have hcont_emp : Continuous (empiricalPlan (d := d) (m := m) (N := N) (T := T)
        (Ω := Ω) (U := U)) := by
      rw [continuous_iff_continuousAt]
      intro pts
      rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
      intro g
      have h_eq : ∀ q : Fin N → ControlDomain d m T Ω U,
          ∫⁻ x, (g x : ℝ≥0∞) ∂(empiricalPlan q : Measure _) =
            (((N : ℝ≥0)⁻¹ * ∑ i : Fin N, g (q i) : ℝ≥0) : ℝ≥0∞) := by
        intro q
        rw [empiricalPlan_toMeasure, lintegral_smul_measure, lintegral_sum_measure]
        simp_rw [lintegral_dirac' _ (measurable_coe_nnreal_ennreal_iff.mpr g.continuous.measurable),
          tsum_fintype, smul_eq_mul]
        simp [ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne N))]
      simp_rw [h_eq]
      have hsum : ∀ s : Finset (Fin N), Tendsto
          (fun q : Fin N → ControlDomain d m T Ω U ↦ ∑ i ∈ s, g (q i)) (𝓝 pts)
          (𝓝 (∑ i ∈ s, g (pts i))) := by
        intro s
        refine Finset.induction (by simp) (fun i s hi ih ↦ ?_) s
        simpa [Finset.sum_insert hi] using
          ((g.continuous.tendsto _).comp ((continuous_apply i).tendsto pts)).add ih
      exact (ENNReal.continuous_coe.tendsto _).comp (Tendsto.const_mul _ (hsum Finset.univ))
    exact hlsc_E.comp hcont_emp
  have h_part_nn : ∀ pts : Fin N → ControlDomain d m T Ω U,
      0 ≤ particleEnergy f₀ f T k ε δ pts := by
    intro pts
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    refine add_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_
    refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hε.le))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    rw [mollifiedInteractionKernel_eq_integral]
    exact integral_nonneg fun y ↦ mul_nonneg (mollifiedKernel_nonneg k hδ _)
      (mollifiedKernel_nonneg k hδ _)
  have hlsc_real : LowerSemicontinuous
      (particleEnergy f₀ f T k ε δ (N := N) (Ω := Ω) (U := U)) := by
    intro pts a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun pts' ↦ ha0.trans_le (h_part_nn pts')
    · have ha_lt : ENNReal.ofReal a < ENNReal.ofReal (particleEnergy f₀ f T k ε δ pts) :=
        (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt ha)).mpr ha
      filter_upwards [hlsc_part pts (ENNReal.ofReal a) ha_lt] with pts' hpts'
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp hpts'
  obtain ⟨pts_min, -, hmin⟩ := (hlsc_real.lowerSemicontinuousOn univ).exists_isMinOn
    univ_nonempty isCompact_univ
  exact ⟨pts_min, hmin⟩

end Existence

end Papers.arxiv_2509_15571
