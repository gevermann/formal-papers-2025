module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MultistepErgodicity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2510_11291.MarkovMinorization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Geometric Ergodicity, Moment Bounds, and Stationary Tail Decay for `nosSlotKernel`

This module combines the 1-step quadratic Foster–Lyapunov drift (`MarkovKernel`) and $(M + 2)$-step
small-set Doeblin minorization (`MarkovMinorization`) via multi-step Harris ergodicity
(`existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization`) for Section IV-D
(`arXiv:2510.11291v2`, `References.tex:475–496`), under standard Lean axioms, to prove:
* unique invariant probability measure $\pi$ and geometric convergence in total variation distance
  `tvDist` and against `(1 + nosLyapunovWeight)`-bounded observables for `nosSlotKernel` under
  compound-Poisson and non-degenerate Gaussian arrivals (`thm:geo`);
* stationary second-moment and mean-backlog bounds (`mean_backlog_le_of_sum_sq_le`,
  `sum_sq_and_mean_backlog_le_of_stationary_lyapunov_drift`);
* Chernoff sub-Gaussian and Cramér exponential tail bounds
  (`backlog_and_delay_subgaussian_tail_of_mgf`, `nosSlotKernel_exp_tail_of_compoundPoisson`,
  `nosSlotKernel_subgaussian_tail_of_subgaussian_arrivals`,
  `nosSlotKernel_gaussian_ergodic_and_subgaussian_tails`,
  `nosSlotKernel_subgaussian_thm1_of_subgaussian_arrivals`,
  `nosSlotKernel_gaussian_thm1`).

## Discrete-Kernel Hypotheses

The discrete explicit-Euler kernel theorems include three explicit structural hypotheses:
* `hLeak : P.β < P.χ` (the stabilizing service-leak regime from `References.tex:270,297`):
  local asymptotic stability `0 < P.margin` at equilibrium `vStar < 0` alone permits positive
  global trace `β - χ > 0` blowup at large queue amplitudes where `fSat` saturates;
* `IsSmallSlotStepForDrift P h`: the explicit-Euler contraction step bound for the diagonal
  Lyapunov weight `nosLyapunovWeight`, jointly verified alongside `IsAdmissibleDUSlotStep` on
  `ring8NOSParams` and `counterexNOSParams`;
* `HasAffineBoxMinorization arrLaw`: uniform affine Lebesgue minorization of arrival shifts,
  discharged explicitly for compound-Poisson (`hasAffineBoxMinorization_compoundPoissonArrivals`)
  and non-degenerate Gaussian (`hasAffineBoxMinorization_gaussianArrivals`) arrival laws.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory.Kernel

namespace Papers.arxiv_2510_11291

/-! ## Section 1: General Measure-Theoretic Foster–Lyapunov Moment & Chernoff Tail Bounds -/

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π] {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : Integrable f π) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) π) :
    ∫ ω, f ω ∂π ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂π) := by
  set m : ℝ := ∫ ω, f ω ∂π
  have hm0 : 0 ≤ m := integral_nonneg hf0
  have hint_lhs : Integrable (fun ω ↦ 2 * m * f ω + (-m ^ 2)) π :=
    (hf1.const_mul (2 * m)).add (integrable_const (-m ^ 2))
  have hmono := integral_mono hint_lhs hf2 (fun ω ↦ by nlinarith [sq_nonneg (f ω - m)])
  rw [integral_add (hf1.const_mul (2 * m)) (integrable_const (-m ^ 2)),
    integral_const_mul, integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have hmsq : m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂π := by
    change 2 * m * m + -m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂π at hmono; linarith
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm0).symm
    _ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂π) := Real.sqrt_le_sqrt hmsq

private lemma integrable_stateBacklog_and_sq_of_sq {N M : ℕ} {π : Measure (NOSAugmentedState N M)}
    [IsFiniteMeasure π] {ς : ℝ} (hς : 0 ≤ ς) {i : Fin N}
    (hV2 : Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π) :
    Integrable (fun X : NOSAugmentedState N M ↦ stateBacklog ς X i) π ∧
      Integrable (fun X : NOSAugmentedState N M ↦ (stateBacklog ς X i) ^ 2) π := by
  have hsq : Integrable (fun X : NOSAugmentedState N M ↦ (stateBacklog ς X i) ^ 2) π := by
    refine (hV2.const_mul (ς ^ 2)).mono'
      ((measurable_stateBacklog ς i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_stateBacklog_le hς X i
  have hlin : Integrable (fun X : NOSAugmentedState N M ↦ stateBacklog ς X i) π := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono'
      (measurable_stateBacklog ς i).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (stateBacklog_nonneg hς X i)]
    change stateBacklog ς X i ≤ 1 + (stateBacklog ς X i) ^ 2
    nlinarith [sq_nonneg (stateBacklog ς X i - 1)]
  exact ⟨hlin, hsq⟩

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) π) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) π ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂π) = ∑ i ∈ s, ∫ ω, f i ω ∂π := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) π := hf a (Finset.mem_insert_self a s)
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum_eq]
    exact ⟨hfa.add hint_s, by rw [integral_add hfa hint_s, heq_s, Finset.sum_insert ha]⟩

/-- **Mean Backlog Bound from Total Excitability Second Moment**: for any probability measure $\pi$
on `NOSAugmentedState N M`, if $\sum_{i=1}^N \mathbb{E}_\pi[v_i^2] \le M_2$, then every bearer's
mean backlog satisfies $\mathbb{E}_\pi[q_i] \le \varsigma \sqrt{M_2} = \varsigma M_2^{1/2}$. -/
theorem mean_backlog_le_of_sum_sq_le {N M : ℕ} {π : Measure (NOSAugmentedState N M)}
    [IsProbabilityMeasure π] {ς M₂ : ℝ} (hς : 0 < ς)
    (hV2 : ∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π)
    (hsum : ∑ i : Fin N, (∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂) (i : Fin N) :
    ∫ X, stateBacklog ς X i ∂π ≤ ς * Real.sqrt M₂ ∧
      ∫ X, stateBacklog ς X i ∂π ≤ ς * M₂ ^ ((1 : ℝ) / 2) := by
  obtain ⟨hQ1, hQ2⟩ := integrable_stateBacklog_and_sq_of_sq hς.le (hV2 i)
  have hVi_le : ∫ X, (stateV X i) ^ 2 ∂π ≤ M₂ :=
    (Finset.single_le_sum (fun j _ ↦ integral_nonneg fun X ↦ sq_nonneg (stateV X j))
      (Finset.mem_univ i)).trans hsum
  have hQ2_le : ∫ X, (stateBacklog ς X i) ^ 2 ∂π ≤ ς ^ 2 * M₂ := by
    calc ∫ X, (stateBacklog ς X i) ^ 2 ∂π
        ≤ ∫ X, ς ^ 2 * (stateV X i) ^ 2 ∂π :=
          integral_mono hQ2 ((hV2 i).const_mul (ς ^ 2)) (fun X ↦ sq_stateBacklog_le hς.le X i)
      _ = ς ^ 2 * ∫ X, (stateV X i) ^ 2 ∂π := integral_const_mul _ _
      _ ≤ ς ^ 2 * M₂ := mul_le_mul_of_nonneg_left hVi_le (sq_nonneg ς)
  have hjensen := integral_le_sqrt_integral_sq (fun X ↦ stateBacklog_nonneg hς.le X i) hQ1 hQ2
  have hsqrt_bound : ∫ X, stateBacklog ς X i ∂π ≤ ς * Real.sqrt M₂ := by
    calc ∫ X, stateBacklog ς X i ∂π
        ≤ Real.sqrt (∫ X, (stateBacklog ς X i) ^ 2 ∂π) := hjensen
      _ ≤ Real.sqrt (ς ^ 2 * M₂) := Real.sqrt_le_sqrt hQ2_le
      _ = Real.sqrt (ς ^ 2) * Real.sqrt M₂ := Real.sqrt_mul (sq_nonneg ς) _
      _ = ς * Real.sqrt M₂ := by rw [Real.sqrt_sq hς.le]
  exact ⟨hsqrt_bound, by rwa [← Real.sqrt_eq_rpow]⟩

/-- **Foster–Lyapunov Stationary Second-Moment and Mean-Backlog Theorem**: if a generator drift
observable $LV$ has zero stationary expectation $\int LV\,\mathrm{d}\pi = 0$ under a probability
measure $\pi$ on `NOSAugmentedState N M` and satisfies the Foster–Lyapunov quadratic drift bound
$LV(X) \le -2 C_0 \delta \sum_{i=1}^N v_i^2 + C_1$ with $\varsigma, C_0, \delta > 0$, then
$\sum_{i=1}^N \mathbb{E}_\pi[v_i^2] \le \frac{C_1}{2 C_0 \delta}$ and
$\mathbb{E}_\pi[q_i] \le \varsigma \left(\frac{C_1}{2 C_0 \delta}\right)^{1/2}$ for all $i$. -/
theorem sum_sq_and_mean_backlog_le_of_stationary_lyapunov_drift {N M : ℕ}
    {π : Measure (NOSAugmentedState N M)} [IsProbabilityMeasure π]
    {LV : NOSAugmentedState N M → ℝ} {ς C₀ C₁ δ : ℝ}
    (hς : 0 < ς) (hC₀ : 0 < C₀) (hδ : 0 < δ) (hLV_int : Integrable LV π)
    (hV2 : ∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π)
    (hstat : ∫ X, LV X ∂π = 0)
    (hdrift : ∀ X : NOSAugmentedState N M,
      LV X ≤ -2 * C₀ * δ * (∑ i : Fin N, (stateV X i) ^ 2) + C₁) :
    ∑ i : Fin N, (∫ X, (stateV X i) ^ 2 ∂π) ≤ C₁ / (2 * C₀ * δ) ∧
      ∀ i : Fin N, ∫ X, stateBacklog ς X i ∂π ≤ ς * (C₁ / (2 * C₀ * δ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_finset_sum (π := π) Finset.univ
      (f := fun i (X : NOSAugmentedState N M) ↦ (stateV X i) ^ 2) (fun i _ ↦ hV2 i)
  have hRHS_int : Integrable (fun X : NOSAugmentedState N M ↦
      -2 * C₀ * δ * (∑ i : Fin N, (stateV X i) ^ 2) + C₁) π :=
    (hsum_int.const_mul (-2 * C₀ * δ)).add (integrable_const C₁)
  have hmono : ∫ X, LV X ∂π ≤
      ∫ X, (-2 * C₀ * δ * (∑ i : Fin N, (stateV X i) ^ 2) + C₁) ∂π :=
    integral_mono hLV_int hRHS_int hdrift
  rw [hstat, integral_add (hsum_int.const_mul (-2 * C₀ * δ)) (integrable_const C₁),
    integral_const_mul, hsum_eq,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  have h2C₀δ : 0 < 2 * C₀ * δ := by positivity
  have hsum_le : ∑ i : Fin N, (∫ X, (stateV X i) ^ 2 ∂π) ≤ C₁ / (2 * C₀ * δ) := by
    rw [le_div_iff₀ h2C₀δ]; linarith
  exact ⟨hsum_le, fun i ↦ (mean_backlog_le_of_sum_sq_le hς hV2 hsum_le i).2⟩

/-- **Chernoff Sub-Gaussian Queue-Backlog and Clearing-Delay Tail Theorem**: for any probability
measure $\pi$ on `NOSAugmentedState N M`, if $\varsigma > 0$, $\theta > 0$, $\mu_i^{\min} > 0$,
$\bar{x}_i > 0$, and $K_i(\theta) = \mathbb{E}_\pi[\exp(\theta v_i^2)] < \infty$, then for all
$x \ge 0$ and $\tau \ge 0$:
* $\pi\{q_i \ge x\} \le K_i(\theta) \exp(-\theta x^2 / \varsigma^2)$, and
* $\pi\{D_i \ge \tau\} \le K_i(\theta) \exp(-\theta (\mu_i^{\min} \bar{x}_i)^2 \tau^2 /
\varsigma^2)$.
-/
theorem backlog_and_delay_subgaussian_tail_of_mgf {N M : ℕ}
    {π : Measure (NOSAugmentedState N M)} [IsProbabilityMeasure π]
    {ς θ : ℝ} {μMin xBar : Fin N → ℝ} {i : Fin N}
    (hς : 0 < ς) (hθ : 0 < θ) (hμ : 0 < μMin i) (hxBar : 0 < xBar i)
    (hmgf : Integrable (fun X : NOSAugmentedState N M ↦ Real.exp (θ * (stateV X i) ^ 2)) π) :
    (∀ x ≥ 0,
      π.real {X | x ≤ stateBacklog ς X i} ≤
        (∫ X, Real.exp (θ * (stateV X i) ^ 2) ∂π) * Real.exp (-θ * x ^ 2 / ς ^ 2)) ∧
    (∀ τ ≥ 0,
      π.real {X | τ ≤ stateDelay ς μMin xBar X i} ≤
        (∫ X, Real.exp (θ * (stateV X i) ^ 2) ∂π) *
          Real.exp (-θ * (μMin i * xBar i) ^ 2 * τ ^ 2 / ς ^ 2)) := by
  have hbacklog : ∀ x ≥ 0,
      π.real {X | x ≤ stateBacklog ς X i} ≤
        (∫ X, Real.exp (θ * (stateV X i) ^ 2) ∂π) * Real.exp (-θ * x ^ 2 / ς ^ 2) := by
    intro x hx
    have hsub : {X : NOSAugmentedState N M | x ≤ stateBacklog ς X i} ⊆
        {X : NOSAugmentedState N M | x / ς ≤ |stateV X i|} := by
      intro X hX
      exact (div_le_iff₀ hς).mpr (by linarith [hX.trans (stateBacklog_le_mul_abs hς.le X i)])
    have hmono := measureReal_mono hsub (measure_ne_top π _)
    have habs_int :
        Integrable (fun X : NOSAugmentedState N M ↦ Real.exp (θ * |stateV X i| ^ 2)) π := by
      simpa only [sq_abs] using hmgf
    have htail := chernoff_subgaussian_tail_of_integrable_exp_sq hθ
      (measurable_stateV_apply i).norm habs_int (div_nonneg hx hς.le)
    have hexp_eq : -θ * (x / ς) ^ 2 = -θ * x ^ 2 / ς ^ 2 := by ring
    rw [hexp_eq] at htail
    have htail' : π.real {X | x / ς ≤ |stateV X i|} ≤
        (∫ X, Real.exp (θ * (stateV X i) ^ 2) ∂π) * Real.exp (-θ * x ^ 2 / ς ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using htail
    exact hmono.trans htail'
  refine ⟨hbacklog, fun τ hτ ↦ ?_⟩
  have hs : 0 < μMin i * xBar i := mul_pos hμ hxBar
  have hsub : {X : NOSAugmentedState N M | τ ≤ stateDelay ς μMin xBar X i} ⊆
      {X : NOSAugmentedState N M | (μMin i * xBar i) * τ ≤ stateBacklog ς X i} := by
    intro X hX
    have hX' : τ ≤ stateBacklog ς X i / (μMin i * xBar i) := hX
    have hmul : τ * (μMin i * xBar i) ≤ stateBacklog ς X i :=
      (le_div_iff₀ hs).mp hX'
    change (μMin i * xBar i) * τ ≤ stateBacklog ς X i
    linarith
  have hmono := measureReal_mono hsub (measure_ne_top π _)
  have hq := hbacklog ((μMin i * xBar i) * τ) (mul_nonneg hs.le hτ)
  have hexp_eq : -θ * ((μMin i * xBar i) * τ) ^ 2 / ς ^ 2 =
      -θ * (μMin i * xBar i) ^ 2 * τ ^ 2 / ς ^ 2 := by ring
  rw [hexp_eq] at hq
  exact hmono.trans hq

/-! ## Section 2: Geometric Ergodicity and Moment Bounds for `nosSlotKernel` -/

private def NOSErgodicAndMomentStatement (N M : ℕ) (P : NOSParameters N) (h : ℝ)
    (μ rBar : Fin N → ℝ) (ε vTh : ℝ) (arrLaw : Measure (Fin N → ℝ)) : Prop :=
  let cξ := nosDelayLyapunovCoeff P M h
  let κ := nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw
  ∃ π : Measure (NOSAugmentedState N M),
    IsProbabilityMeasure π ∧ κ.Invariant π ∧
    (∀ π' : Measure (NOSAugmentedState N M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
    Integrable (nosLyapunovWeight P cξ) π ∧
    (∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π) ∧
    (∃ M₂ ≥ 0, (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂ ∧
      ∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤ P.ς * Real.sqrt M₂) ∧
    ∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1, ∀ (X : NOSAugmentedState N M) (n : ℕ),
      tvDist ((κ ^ n) X) π ≤ C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n ∧
        ∀ (f : NOSAugmentedState N M → ℝ), Measurable f →
          (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight P cξ Y) →
          |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
            C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n

private lemma nosSlotKernel_ergodic_and_moment_bounds_of_affine {N M : ℕ}
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw]
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) (hAff : HasAffineBoxMinorization arrLaw)
    (hMom2 : ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε) :
    NOSErgodicAndMomentStatement N M P h μ rBar ε vTh arrLaw := by
  set cξ : ℝ := nosDelayLyapunovCoeff P M h
  set κ := nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw
  have hcξ_pos : 0 < cξ := nosDelayLyapunovCoeff_pos M hh.1 hLeak hAs.a_pos
  have hV_meas : Measurable (nosLyapunovWeight (M := M) P cξ) :=
    measurable_nosLyapunovWeight P cξ
  have hV0 : ∀ X : NOSAugmentedState N M, 0 ≤ nosLyapunovWeight P cξ X :=
    fun X ↦ nosLyapunovWeight_nonneg hAs.a_pos hAs.b_pos hcξ_pos.le X
  obtain ⟨γ_V, ⟨hγ0, hγ1⟩, K_V, hK0, hdrift⟩ :=
    nosSlotKernel_foster_lyapunov_drift (M := M) μ rBar ε vTh arrLaw hAs hLeak hh hMom2
  set R : ℝ := 2 * K_V / (1 - γ_V) + 1
  have h1γ : 0 < 1 - γ_V := sub_pos.mpr hγ1
  have hR_gt : 2 * K_V / (1 - γ_V) < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (div_nonneg (by positivity) h1γ.le) hR_gt
  obtain ⟨α, hα, ν, _, hmin⟩ :=
    nosSlotKernel_pow_minorized_of_affine (M := M) μ rBar ε vTh arrLaw hAff hAs hh.1 hcξ_pos
      hμ hrBar hε hR_pos
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hVπ_le, C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization hV_meas hV0 hγ0 hγ1 hK0
      hR_gt hα hdrift (by omega : 1 ≤ M + 2) hmin
  have : IsProbabilityMeasure π := hπ_prob
  have hV2_int : ∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π :=
    fun i ↦ hVπ.mono' ((measurable_stateV_apply i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_stateV_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ_pos.le X i)
  obtain ⟨hsum_V2_int, hsum_V2_eq⟩ := integrable_and_integral_finset_sum (π := π) Finset.univ
    (f := fun i (X : NOSAugmentedState N M) ↦ (stateV X i) ^ 2) (fun i _ ↦ hV2_int i)
  have hsum_V2_le : ∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π ≤ K_V / (1 - γ_V) := by
    rw [← hsum_V2_eq]
    have hpt_sum : ∀ X : NOSAugmentedState N M,
        (∑ i : Fin N, (stateV X i) ^ 2) ≤ nosLyapunovWeight P cξ X := fun X ↦ by
      rw [nosLyapunovWeight_def]
      have ha := hAs.a_pos
      have hbp := hAs.b_pos
      have h2 : 0 ≤ (1 / (P.a * P.b)) * ∑ i : Fin N, (stateU X i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have h3 : 0 ≤ cξ * nosDelayLineEnergy (stateDelayLine X) :=
        mul_nonneg hcξ_pos.le (nosDelayLineEnergy_nonneg _)
      linarith
    exact (integral_mono hsum_V2_int hVπ hpt_sum).trans hVπ_le
  have hM2_nn : 0 ≤ K_V / (1 - γ_V) := div_nonneg hK0 h1γ.le
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hV2_int, ⟨K_V / (1 - γ_V), hM2_nn, hsum_V2_le,
    fun i ↦ (mean_backlog_le_of_sum_sq_le hAs.ς_pos hV2_int hsum_V2_le i).1⟩,
    C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩

/-- **Geometric Ergodicity and Moment Bounds for the Genuine NOS Augmented-State Markov Chain**:
under `NOSArrivalAndDriftAssumptions P`, stabilizing leak `P.β < P.χ`, admissible slot step
`IsSmallSlotStepForDrift P h`, and positive compound-Poisson arrival parameters, `nosSlotKernel`
admits a unique invariant probability measure `π`, converges geometrically in `tvDist` and against
`(1 + nosLyapunovWeight)`-bounded observables, and satisfies explicit stationary second-moment and
mean-backlog bounds. -/
theorem nosSlotKernel_geometric_ergodic_and_moment_bounds {N M : ℕ}
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (r : Fin N → ℝ≥0) (γ : Fin N → ℝ)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) (hr : ∀ i, 0 < (r i : ℝ)) (hγ : ∀ i, 0 < γ i)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε) :
    let cξ := nosDelayLyapunovCoeff P M h
    let κ := nosSlotKernel (M := M) P h μ rBar ε vTh (compoundPoissonArrivals r γ)
    ∃ π : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState N M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (nosLyapunovWeight P cξ) π ∧
      (∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π) ∧
      (∃ M₂ ≥ 0, (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂ ∧
        ∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤ P.ς * Real.sqrt M₂) ∧
      ∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1, ∀ (X : NOSAugmentedState N M) (n : ℕ),
        tvDist ((κ ^ n) X) π ≤ C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState N M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight P cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n := by
  have : IsProbabilityMeasure (compoundPoissonArrivals r γ) :=
    isProbabilityMeasure_compoundPoissonArrivals r hγ
  exact nosSlotKernel_ergodic_and_moment_bounds_of_affine μ rBar ε vTh
    (compoundPoissonArrivals r γ) hAs hLeak hh
    (hasAffineBoxMinorization_compoundPoissonArrivals r hr hγ)
    (integrable_sq_compoundPoissonArrivals r hγ) hμ hrBar hε

/-! ## Section 3: Stationary Exponential and Sub-Gaussian Backlog/Delay Tails -/

private lemma exp_sum_le_avg_exp {N : ℕ} [NeZero N] (z : Fin N → ℝ) :
    Real.exp (∑ i : Fin N, z i) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp ((N : ℝ) * z i) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin N ↦ (1 / (N : ℝ))) (p := fun i : Fin N ↦ (N : ℝ) * z i)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  have hlhs : ∑ i : Fin N, (1 / (N : ℝ)) • ((N : ℝ) * z i) = ∑ i : Fin N, z i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul]; field_simp [hN.ne']
  have hrhs : ∑ i : Fin N, (1 / (N : ℝ)) • Real.exp ((N : ℝ) * z i) =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.exp ((N : ℝ) * z i) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  rwa [hlhs, hrhs] at hconv

private lemma exp_mul_contraction_le_half {C θ ρ u : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (_hu : 0 ≤ u) :
    C * Real.exp (θ * ρ * u) ≤ (1 / 2 : ℝ) * Real.exp (θ * u) +
      C * Real.exp (θ * ρ * max 0 (Real.log (2 * max C 1) / (θ * (1 - ρ)))) := by
  set C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hCC' : C ≤ C' := le_max_left C 1
  set R_cut : ℝ := max 0 (Real.log (2 * C') / (θ * (1 - ρ)))
  by_cases hru : R_cut ≤ u
  · have h1ρ : 0 < θ * (1 - ρ) := mul_pos hθ (sub_pos.mpr hρ1)
    have hlog : Real.log (2 * C') ≤ θ * (1 - ρ) * u := by
      have hdiv := (div_le_iff₀ h1ρ).mp ((le_max_right 0 _).trans hru)
      linarith
    have hexp : 2 * C' ≤ Real.exp (θ * (1 - ρ) * u) := by
      calc 2 * C' = Real.exp (Real.log (2 * C')) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (θ * (1 - ρ) * u) := Real.exp_le_exp.mpr hlog
    have hsplit : Real.exp (θ * u) = Real.exp (θ * (1 - ρ) * u) * Real.exp (θ * ρ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfirst : C * Real.exp (θ * ρ * u) ≤ (1 / 2 : ℝ) * Real.exp (θ * u) := by
      rw [hsplit]
      have h1 : 2 * C ≤ Real.exp (θ * (1 - ρ) * u) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (θ * ρ * u)).le
      linarith
    exact le_add_of_le_of_nonneg hfirst (mul_nonneg hC (Real.exp_pos _).le)
  · have hu_lt : u ≤ R_cut := le_of_not_ge hru
    have hexp : Real.exp (θ * ρ * u) ≤ Real.exp (θ * ρ * R_cut) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_lt (mul_nonneg hθ.le hρ0))
    have hterm1 := mul_le_mul_of_nonneg_left hexp hC
    have hterm2 : 0 ≤ (1 / 2 : ℝ) * Real.exp (θ * u) := by positivity
    linarith

/-- **Stationary Exponential Tail Bounds under Compound-Poisson Arrivals**: for any invariant
probability measure $\pi$ of the compound-Poisson NOS slot kernel, both rectified queue backlogs
and clearing delays exhibit exponential tail decay. -/
theorem nosSlotKernel_exp_tail_of_compoundPoisson {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (r : Fin N → ℝ≥0) (γ : Fin N → ℝ)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) (hγ : ∀ i, 0 < γ i)
    {π : Measure (NOSAugmentedState N M)} [IsProbabilityMeasure π]
    (hπ : (nosSlotKernel (M := M) P h μ rBar ε vTh (compoundPoissonArrivals r γ)).Invariant π) :
    ∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
      (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤ K * Real.exp (-θ * x / P.ς)) ∧
      (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ≤
        K * Real.exp (-θ * (P.μMin i * P.xBar i) * τ / P.ς)) := by
  set arrLaw := compoundPoissonArrivals r γ
  have : IsProbabilityMeasure arrLaw := isProbabilityMeasure_compoundPoissonArrivals r hγ
  set cξ : ℝ := nosDelayLyapunovCoeff P M h
  have hcξ_pos : 0 < cξ := nosDelayLyapunovCoeff_pos M hh.1 hLeak hAs.a_pos
  obtain ⟨γ_V, ⟨hγ0, hγ1⟩, K_det, hK_det, hpt⟩ :=
    nosLyapunovWeight_slotStep_le (M := M) μ rBar ε vTh hAs hLeak hh
  set C_η : ℝ := nosNoiseSensitivity P h
  have hC_η_pos : 0 < C_η := nosNoiseSensitivity_pos hAs.ς_pos hh.1 hLeak hAs.a_pos
  set γ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγ_min_pos : 0 < γ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hγ i
  have hγ_min_le : ∀ i, γ_min ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set θ : ℝ := γ_min / (2 * (N : ℝ) * Real.sqrt C_η)
  have hθ_pos : 0 < θ := div_pos hγ_min_pos (by positivity)
  set t₀ : ℝ := (N : ℝ) * (θ * Real.sqrt C_η)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_lt : ∀ i : Fin N, t₀ < γ i := fun i ↦ by
    have heq : t₀ = γ_min / 2 := by
      dsimp [t₀, θ]; field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hC_η_pos).ne']
    linarith [hγ_min_pos, hγ_min_le i]
  have hexp_abs_int : ∀ i : Fin N,
      Integrable (fun η : Fin N → ℝ ↦ Real.exp (t₀ * |η i|)) arrLaw := fun i ↦ by
    have hpos := integrable_exp_mul_coord_compoundPoissonArrivals r hγ i (ht₀_lt i)
    have hneg_lt : -t₀ < γ i := by linarith [ht₀_pos, hγ i]
    have hneg := integrable_exp_mul_coord_compoundPoissonArrivals r hγ i hneg_lt
    refine (hpos.add hneg).mono'
      (((measurable_pi_apply i).norm.const_mul t₀).exp.aestronglyMeasurable)
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    rcases le_total (η i) 0 with hle | hge
    · rw [abs_of_nonpos hle, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [abs_of_nonneg hge]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  obtain ⟨havg_int, havg_eq⟩ := integrable_and_integral_finset_sum (π := arrLaw) Finset.univ
    (f := fun i (η : Fin N → ℝ) ↦ Real.exp (t₀ * |η i|)) (fun i _ ↦ hexp_abs_int i)
  set C_step : ℝ := Real.exp (θ * Real.sqrt K_det) *
    ((1 / (N : ℝ)) * ∑ i : Fin N, ∫ η, Real.exp (t₀ * |η i|) ∂arrLaw)
  have hC_step_nn : 0 ≤ C_step := by
    have hsum_nn : 0 ≤ ∑ i : Fin N, ∫ η, Real.exp (t₀ * |η i|) ∂arrLaw :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun η ↦ (Real.exp_pos _).le
    positivity
  set r_sq : ℝ := Real.sqrt γ_V
  have hr_sq0 : 0 ≤ r_sq := Real.sqrt_nonneg _
  have hr_sq1 : r_sq < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by norm_num; exact hγ1)
  set K_exp : ℝ :=
    C_step * Real.exp (θ * r_sq * max 0 (Real.log (2 * max C_step 1) / (θ * (1 - r_sq))))
  have hK_exp_nn : 0 ≤ K_exp := mul_nonneg hC_step_nn (Real.exp_pos _).le
  set fW : NOSAugmentedState N M → ℝ := fun X ↦ Real.sqrt (nosLyapunovWeight P cξ X)
  have hfW_meas : Measurable fW := (measurable_nosLyapunovWeight P cξ).sqrt
  have hdrift_exp : ∀ X : NOSAugmentedState N M,
      Integrable (fun Y ↦ Real.exp (θ * fW Y)) (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw X) ∧
      ∫ Y, Real.exp (θ * fW Y) ∂(nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw X) ≤
        (1 / 2 : ℝ) * Real.exp (θ * fW X) + K_exp := by
    intro X
    have hstep_meas := measurable_nosSlotStep_apply P h μ rBar ε vTh X
    have hpt_sqrt : ∀ η : Fin N → ℝ,
        fW (nosSlotStep P h μ rBar ε vTh η X) ≤
          r_sq * fW X + Real.sqrt K_det + Real.sqrt C_η * ∑ i : Fin N, |η i| := by
      intro η
      have hsqrt_add3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
          Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
        intro a b c ha hb hc
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hab := Real.mul_self_sqrt ha
        have hbb := Real.mul_self_sqrt hb
        have hcb := Real.mul_self_sqrt hc
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
      have h1 : Real.sqrt (nosLyapunovWeight P cξ (nosSlotStep P h μ rBar ε vTh η X)) ≤
          Real.sqrt (γ_V * nosLyapunovWeight P cξ X + K_det + C_η * ∑ i : Fin N, (η i) ^ 2) :=
        Real.sqrt_le_sqrt (hpt X η)
      have h2 := hsqrt_add3 (γ_V * nosLyapunovWeight P cξ X) K_det (C_η * ∑ i : Fin N, (η i) ^ 2)
        (mul_nonneg hγ0 (nosLyapunovWeight_nonneg hAs.a_pos hAs.b_pos hcξ_pos.le X))
        hK_det (mul_nonneg hC_η_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      have h4 : Real.sqrt (γ_V * nosLyapunovWeight P cξ X) = r_sq * fW X :=
        Real.sqrt_mul hγ0 _
      have h5 : Real.sqrt (C_η * ∑ i : Fin N, (η i) ^ 2) ≤ Real.sqrt C_η * ∑ i : Fin N, |η i| := by
        rw [Real.sqrt_mul hC_η_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]
        refine ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
        calc ∑ i : Fin N, (η i) ^ 2
            = ∑ i : Fin N, |η i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ (∑ i : Fin N, |η i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)
      change Real.sqrt (nosLyapunovWeight P cξ (nosSlotStep P h μ rBar ε vTh η X)) ≤
        r_sq * fW X + Real.sqrt K_det + Real.sqrt C_η * ∑ i : Fin N, |η i|
      linarith
    have hpt_exp : ∀ η : Fin N → ℝ,
        Real.exp (θ * fW (nosSlotStep P h μ rBar ε vTh η X)) ≤
          Real.exp (θ * Real.sqrt K_det) * Real.exp (θ * r_sq * fW X) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (t₀ * |η i|)) := by
      intro η
      have hexp1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hpt_sqrt η) hθ_pos.le)
      have hsum_id : θ * (Real.sqrt C_η * ∑ i : Fin N, |η i|) =
          ∑ i : Fin N, (θ * Real.sqrt C_η) * |η i| := by
        rw [← mul_assoc, Finset.mul_sum]
      have hmul_eq : θ * (r_sq * fW X + Real.sqrt K_det + Real.sqrt C_η * ∑ i : Fin N, |η i|) =
          θ * Real.sqrt K_det + θ * r_sq * fW X + ∑ i : Fin N, (θ * Real.sqrt C_η) * |η i| := by
        rw [← hsum_id]; ring
      rw [hmul_eq, Real.exp_add, Real.exp_add] at hexp1
      have havg := exp_sum_le_avg_exp (fun i : Fin N ↦ (θ * Real.sqrt C_η) * |η i|)
      have hterm_eq : (fun i : Fin N ↦ Real.exp ((N : ℝ) * ((θ * Real.sqrt C_η) * |η i|))) =
          fun i : Fin N ↦ Real.exp (t₀ * |η i|) := funext fun i ↦ by
        dsimp [t₀]
        simp only [mul_assoc]
      rw [hterm_eq] at havg
      exact hexp1.trans (mul_le_mul_of_nonneg_left havg (by positivity))
    set dom : (Fin N → ℝ) → ℝ := fun η ↦
      Real.exp (θ * Real.sqrt K_det) * Real.exp (θ * r_sq * fW X) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (t₀ * |η i|))
    have hdom_int : Integrable dom arrLaw :=
      (havg_int.const_mul (1 / (N : ℝ))).const_mul _
    have hcomp_int : Integrable (fun η ↦ Real.exp (θ * fW (nosSlotStep P h μ rBar ε vTh η X)))
        arrLaw := by
      refine hdom_int.mono' ((hfW_meas.const_mul θ).exp.comp hstep_meas).aestronglyMeasurable
        (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hpt_exp η
    rw [nosSlotKernel_apply P h μ rBar ε vTh arrLaw X]
    refine ⟨(integrable_map_measure (hfW_meas.const_mul θ).exp.aestronglyMeasurable
      hstep_meas.aemeasurable).mpr hcomp_int, ?_⟩
    rw [integral_map hstep_meas.aemeasurable (hfW_meas.const_mul θ).exp.aestronglyMeasurable]
    have hint_mono := integral_mono hcomp_int hdom_int hpt_exp
    have hdom_eq : ∫ η, dom η ∂arrLaw = C_step * Real.exp (θ * r_sq * fW X) := by
      dsimp [dom]
      rw [integral_const_mul, integral_const_mul, havg_eq]
      dsimp [C_step]; ring
    rw [hdom_eq] at hint_mono
    exact hint_mono.trans
      (exp_mul_contraction_le_half hC_step_nn hθ_pos hr_sq0 hr_sq1 (Real.sqrt_nonneg _))
  obtain ⟨_, htail_W⟩ :=
    integrable_exp_and_tail_of_exp_drift hfW_meas hθ_pos (by norm_num : (1 / 2 : ℝ) < 1)
      hK_exp_nn hdrift_exp hπ
  set K : ℝ := max 1 (K_exp / (1 - 1 / 2))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_le : K_exp / (1 - 1 / 2) ≤ K := le_max_right _ _
  have hbacklog : ∀ i : Fin N, ∀ x ≥ 0,
      π.real {X | x ≤ stateBacklog P.ς X i} ≤ K * Real.exp (-θ * x / P.ς) := by
    intro i x hx
    have hsub : {X : NOSAugmentedState N M | x ≤ stateBacklog P.ς X i} ⊆
        {X : NOSAugmentedState N M | x / P.ς ≤ fW X} := by
      intro X hX
      have h1 : x ≤ P.ς * |stateV X i| := hX.trans (stateBacklog_le_mul_abs hAs.ς_pos.le X i)
      have h2 : |stateV X i| ≤ fW X := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact Real.sqrt_le_sqrt (sq_stateV_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ_pos.le X i)
      have h3 : x / P.ς ≤ |stateV X i| := (div_le_iff₀ hAs.ς_pos).mpr (by linarith)
      exact h3.trans h2
    have hmono := measureReal_mono hsub (measure_ne_top π _)
    have ht := htail_W (x / P.ς)
    have hexp_eq : -θ * (x / P.ς) = -θ * x / P.ς := by ring
    rw [hexp_eq] at ht
    exact hmono.trans (ht.trans (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le))
  refine ⟨θ, hθ_pos, K, hK_pos, fun i ↦ ⟨hbacklog i, fun τ hτ ↦ ?_⟩⟩
  have hs_pos := hAs.serviceCap_pos i
  have hsub : {X : NOSAugmentedState N M | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ⊆
      {X : NOSAugmentedState N M | (P.μMin i * P.xBar i) * τ ≤ stateBacklog P.ς X i} := by
    intro X hX
    have hX' : τ ≤ stateBacklog P.ς X i / (P.μMin i * P.xBar i) := hX
    have hmul : τ * (P.μMin i * P.xBar i) ≤ stateBacklog P.ς X i :=
      (le_div_iff₀ hs_pos).mp hX'
    change (P.μMin i * P.xBar i) * τ ≤ stateBacklog P.ς X i
    linarith
  have hmono := measureReal_mono hsub (measure_ne_top π _)
  have hq := hbacklog i ((P.μMin i * P.xBar i) * τ) (mul_nonneg hs_pos.le hτ)
  have hexp_eq : -θ * ((P.μMin i * P.xBar i) * τ) / P.ς =
      -θ * (P.μMin i * P.xBar i) * τ / P.ς := by ring
  rw [hexp_eq] at hq
  exact hmono.trans hq

/-- Any random variable with `HasSubgaussianMGF` has a finite squared-exponential moment
$\mathbb{E}[\exp(s X^2)] < \infty$ for some $s > 0$. -/
theorem exists_integrable_exp_sq_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) :
    ∃ s > 0, Integrable (fun ω ↦ Real.exp (s * (X ω) ^ 2)) μ := by
  by_cases hc0 : c = 0
  · subst hc0
    have hae := hX.ae_eq_zero_of_hasSubgaussianMGF_zero
    refine ⟨1, zero_lt_one, (integrable_const (1 : ℝ)).congr ?_⟩
    filter_upwards [hae] with ω hω
    simp [hω]
  · have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    set s : ℝ := 1 / (4 * (c : ℝ))
    have hs_pos : 0 < s := by positivity
    refine ⟨s, hs_pos, ?_⟩
    have hfm : AEStronglyMeasurable (fun ω ↦ Real.exp (s * (X ω) ^ 2)) μ :=
      ((hX.aemeasurable.pow_const 2).const_mul s).exp.aestronglyMeasurable
    rw [← lintegral_ofReal_ne_top_iff_integrable hfm (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hfm.aemeasurable]
    have hsplit : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 1 ∪ Set.Ioi 1 := fun t ht ↦ by
      rcases lt_or_ge 1 t with h1 | h1
      · exact Or.inr h1
      · exact Or.inl ⟨ht, h1⟩
    have h1 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) ≤ 1 := by
      have hle1 : ∀ t, μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)} ≤ 1 :=
        fun t ↦ (measure_mono (Set.subset_univ _)).trans (by simp)
      calc (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)})
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
            setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun t _ ↦ hle1 t)
        _ = 1 := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
    have h2 : (∫⁻ t in Set.Ioi (1 : ℝ), μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) ≠ ∞ := by
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 2
      have hlt_top := hint_rpow.2
      rw [hasFiniteIntegral_iff_eNorm] at hlt_top
      refine ne_top_of_le_ne_top hlt_top.ne ?_
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t (ht : 1 < t) ↦ ?_)
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hlog_nn : 0 ≤ Real.log t / s := div_nonneg (Real.log_nonneg ht.le) hs_pos.le
      set u : ℝ := Real.sqrt (Real.log t / s)
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hsub : {ω | t ≤ Real.exp (s * (X ω) ^ 2)} ⊆
          {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
        intro ω hω
        have hlog1 : Real.log t ≤ s * (X ω) ^ 2 := by
          rw [← Real.log_exp (s * (X ω) ^ 2)]
          exact Real.log_le_log ht_pos hω
        have hdiv : Real.log t / s ≤ |X ω| ^ 2 := by
          rw [sq_abs, div_le_iff₀ hs_pos]; linarith
        have hu_le : u ≤ |X ω| := by
          rw [← Real.sqrt_sq (abs_nonneg _)]
          exact Real.sqrt_le_sqrt hdiv
        rcases le_total (X ω) 0 with hle | hge
        · exact Or.inr (by rwa [abs_of_nonpos hle] at hu_le)
        · exact Or.inl (by rwa [abs_of_nonneg hge] at hu_le)
      have htail1 : μ.real {ω | u ≤ X ω} ≤ t ^ (-2 : ℝ) := by
        have hm := hX.measure_ge_le hu_nn
        have hu_sq : u ^ 2 = Real.log t / s := Real.sq_sqrt hlog_nn
        have hexp_eq : -u ^ 2 / (2 * (c : ℝ)) = Real.log t * (-2 : ℝ) := by
          rw [hu_sq]; dsimp [s]; field_simp [hc_pos.ne']; ring
        rwa [hexp_eq, ← Real.rpow_def_of_pos ht_pos] at hm
      have htail2 : μ.real {ω | u ≤ -X ω} ≤ t ^ (-2 : ℝ) := by
        have hm := hX.neg.measure_ge_le hu_nn
        have hu_sq : u ^ 2 = Real.log t / s := Real.sq_sqrt hlog_nn
        have hexp_eq : -u ^ 2 / (2 * (c : ℝ)) = Real.log t * (-2 : ℝ) := by
          rw [hu_sq]; dsimp [s]; field_simp [hc_pos.ne']; ring
        rwa [hexp_eq, ← Real.rpow_def_of_pos ht_pos] at hm
      have hm1 : μ {ω | u ≤ X ω} = ENNReal.ofReal (μ.real {ω | u ≤ X ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      have hm2 : μ {ω | u ≤ -X ω} = ENNReal.ofReal (μ.real {ω | u ≤ -X ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      have hle_ofReal : μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)} ≤
          ENNReal.ofReal (2 * t ^ (-2 : ℝ)) := by
        calc μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}
            ≤ μ ({ω | u ≤ X ω} ∪ {ω | u ≤ -X ω}) := measure_mono hsub
          _ ≤ μ {ω | u ≤ X ω} + μ {ω | u ≤ -X ω} := measure_union_le _ _
          _ = ENNReal.ofReal (μ.real {ω | u ≤ X ω} + μ.real {ω | u ≤ -X ω}) := by
              rw [hm1, hm2, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
          _ ≤ ENNReal.ofReal (2 * t ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      have henorm_eq : ‖(2 : ℝ) * t ^ (-2 : ℝ)‖ₑ = ENNReal.ofReal (2 * t ^ (-2 : ℝ)) :=
        Real.eNorm_of_nonneg (by positivity)
      rw [henorm_eq]
      exact hle_ofReal
    have htotal : (∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) ≤
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) +
          (∫⁻ t in Set.Ioi (1 : ℝ), μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) :=
      (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
    have hsum_ne : (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) +
        (∫⁻ t in Set.Ioi (1 : ℝ), μ {ω | t ≤ Real.exp (s * (X ω) ^ 2)}) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨(h1.trans_lt ENNReal.one_lt_top).ne, h2⟩
    exact ne_top_of_le_ne_top hsum_ne htotal

/-- **Sharp Repaired Theorem 1 (Sub-Gaussian Stationary Tails under Sub-Gaussian Arrivals)**:
when the single-slot arrival distribution `arrLaw` possesses a finite squared-exponential moment
$\exists s > 0, \forall i, \mathbb{E}[\exp(s \eta_i^2)] < \infty$ (in particular, whenever
arrivals have sub-Gaussian increments `HasSubgaussianMGF`), every invariant probability measure
$\pi$ of `nosSlotKernel` satisfies genuine sub-Gaussian backlog and clearing-delay tail bounds
$\Pr\{q_i \ge x\} \le K \exp(-\theta x^2 / \varsigma^2)$ and
$\Pr\{D_i \ge \tau\} \le K \exp(-\theta (\mu_i^{\min} \bar{x}_i)^2 \tau^2 / \varsigma^2)$. -/
theorem nosSlotKernel_subgaussian_tail_of_subgaussian_arrivals {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw]
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h)
    (hSubG : ∃ s > 0, ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ Real.exp (s * (η i) ^ 2)) arrLaw)
    {π : Measure (NOSAugmentedState N M)} [IsProbabilityMeasure π]
    (hπ : (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw).Invariant π) :
    ∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
      (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
        K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
      (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ≤
        K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2)) := by
  obtain ⟨s, hs_pos, hint_sq⟩ := hSubG
  set cξ : ℝ := nosDelayLyapunovCoeff P M h
  have hcξ_pos : 0 < cξ := nosDelayLyapunovCoeff_pos M hh.1 hLeak hAs.a_pos
  obtain ⟨γ_V, ⟨hγ0, hγ1⟩, K_det, hK_det, hpt⟩ :=
    nosLyapunovWeight_slotStep_le (M := M) μ rBar ε vTh hAs hLeak hh
  set C_η : ℝ := nosNoiseSensitivity P h
  have hC_η_pos : 0 < C_η := nosNoiseSensitivity_pos hAs.ς_pos hh.1 hLeak hAs.a_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set θ : ℝ := s / ((N : ℝ) * C_η)
  have hθ_pos : 0 < θ := div_pos hs_pos (by positivity)
  obtain ⟨havg_int, havg_eq⟩ := integrable_and_integral_finset_sum (π := arrLaw) Finset.univ
    (f := fun i (η : Fin N → ℝ) ↦ Real.exp (s * (η i) ^ 2)) (fun i _ ↦ hint_sq i)
  set C_step : ℝ := Real.exp (θ * K_det) *
    ((1 / (N : ℝ)) * ∑ i : Fin N, ∫ η, Real.exp (s * (η i) ^ 2) ∂arrLaw)
  have hC_step_nn : 0 ≤ C_step := by
    have hsum_nn : 0 ≤ ∑ i : Fin N, ∫ η, Real.exp (s * (η i) ^ 2) ∂arrLaw :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun η ↦ (Real.exp_pos _).le
    positivity
  set K_subg : ℝ :=
    C_step * Real.exp (θ * γ_V * max 0 (Real.log (2 * max C_step 1) / (θ * (1 - γ_V))))
  have hK_subg_nn : 0 ≤ K_subg := mul_nonneg hC_step_nn (Real.exp_pos _).le
  have hV_meas : Measurable (nosLyapunovWeight (M := M) P cξ) :=
    measurable_nosLyapunovWeight P cξ
  have hdrift_subg : ∀ X : NOSAugmentedState N M,
      Integrable (fun Y ↦ Real.exp (θ * nosLyapunovWeight P cξ Y))
        (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw X) ∧
      ∫ Y, Real.exp (θ * nosLyapunovWeight P cξ Y)
        ∂(nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw X) ≤
        (1 / 2 : ℝ) * Real.exp (θ * nosLyapunovWeight P cξ X) + K_subg := by
    intro X
    have hstep_meas := measurable_nosSlotStep_apply P h μ rBar ε vTh X
    have hpt_exp : ∀ η : Fin N → ℝ,
        Real.exp (θ * nosLyapunovWeight P cξ (nosSlotStep P h μ rBar ε vTh η X)) ≤
          Real.exp (θ * K_det) * Real.exp (θ * γ_V * nosLyapunovWeight P cξ X) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (s * (η i) ^ 2)) := by
      intro η
      have hexp1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hpt X η) hθ_pos.le)
      have hsum_id : θ * (C_η * ∑ i : Fin N, (η i) ^ 2) =
          ∑ i : Fin N, (θ * C_η) * (η i) ^ 2 := by
        rw [← mul_assoc, Finset.mul_sum]
      have hmul_eq : θ * (γ_V * nosLyapunovWeight P cξ X + K_det + C_η * ∑ i : Fin N, (η i) ^ 2) =
          θ * K_det + θ * γ_V * nosLyapunovWeight P cξ X +
            ∑ i : Fin N, (θ * C_η) * (η i) ^ 2 := by
        rw [← hsum_id]; ring
      rw [hmul_eq, Real.exp_add, Real.exp_add] at hexp1
      have havg := exp_sum_le_avg_exp (fun i : Fin N ↦ (θ * C_η) * (η i) ^ 2)
      have hterm_eq : (fun i : Fin N ↦ Real.exp ((N : ℝ) * ((θ * C_η) * (η i) ^ 2))) =
          fun i : Fin N ↦ Real.exp (s * (η i) ^ 2) := funext fun i ↦ by
        dsimp [θ]; field_simp [hN_pos.ne', hC_η_pos.ne']
      rw [hterm_eq] at havg
      exact hexp1.trans (mul_le_mul_of_nonneg_left havg (by positivity))
    set dom : (Fin N → ℝ) → ℝ := fun η ↦
      Real.exp (θ * K_det) * Real.exp (θ * γ_V * nosLyapunovWeight P cξ X) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, Real.exp (s * (η i) ^ 2))
    have hdom_int : Integrable dom arrLaw := (havg_int.const_mul (1 / (N : ℝ))).const_mul _
    have hcomp_int : Integrable (fun η ↦
        Real.exp (θ * nosLyapunovWeight P cξ (nosSlotStep P h μ rBar ε vTh η X))) arrLaw := by
      refine hdom_int.mono' ((hV_meas.const_mul θ).exp.comp hstep_meas).aestronglyMeasurable
        (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hpt_exp η
    rw [nosSlotKernel_apply P h μ rBar ε vTh arrLaw X]
    refine ⟨(integrable_map_measure (hV_meas.const_mul θ).exp.aestronglyMeasurable
      hstep_meas.aemeasurable).mpr hcomp_int, ?_⟩
    rw [integral_map hstep_meas.aemeasurable (hV_meas.const_mul θ).exp.aestronglyMeasurable]
    have hint_mono := integral_mono hcomp_int hdom_int hpt_exp
    have hdom_eq : ∫ η, dom η ∂arrLaw = C_step * Real.exp (θ * γ_V * nosLyapunovWeight P cξ X) := by
      dsimp [dom]; rw [integral_const_mul, integral_const_mul, havg_eq]; dsimp [C_step]; ring
    rw [hdom_eq] at hint_mono
    exact hint_mono.trans (exp_mul_contraction_le_half hC_step_nn hθ_pos hγ0 hγ1
      (nosLyapunovWeight_nonneg hAs.a_pos hAs.b_pos hcξ_pos.le X))
  obtain ⟨hV_exp_int, _⟩ :=
    integrable_exp_and_tail_of_exp_drift hV_meas hθ_pos (by norm_num : (1 / 2 : ℝ) < 1)
      hK_subg_nn hdrift_subg hπ
  have hcoord_mgf : ∀ i : Fin N,
      Integrable (fun X : NOSAugmentedState N M ↦ Real.exp (θ * (stateV X i) ^ 2)) π := by
    intro i
    have hmeas : AEStronglyMeasurable
        (fun X : NOSAugmentedState N M ↦ Real.exp (θ * (stateV X i) ^ 2)) π :=
      (((measurable_stateV_apply i).pow_const 2).const_mul θ).exp.aestronglyMeasurable
    refine hV_exp_int.mono' hmeas (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sq_stateV_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ_pos.le X i) hθ_pos.le)
  set K : ℝ := max 1 (∫ X, Real.exp (θ * nosLyapunovWeight P cξ X) ∂π)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨θ, hθ_pos, K, hK_pos, fun i ↦ ?_⟩
  have hmgf_le : (∫ X, Real.exp (θ * (stateV X i) ^ 2) ∂π) ≤ K := by
    have hint_mono := integral_mono (hcoord_mgf i) hV_exp_int fun X ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sq_stateV_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ_pos.le X i) hθ_pos.le)
    exact hint_mono.trans (le_max_right _ _)
  obtain ⟨hb, hd⟩ := backlog_and_delay_subgaussian_tail_of_mgf
    (π := π) hAs.ς_pos hθ_pos (hAs.μMin_pos i) (hAs.xBar_pos i) (hcoord_mgf i)
  exact ⟨fun x hx ↦ (hb x hx).trans (mul_le_mul_of_nonneg_right hmgf_le (Real.exp_pos _).le),
    fun τ hτ ↦ (hd τ hτ).trans (mul_le_mul_of_nonneg_right hmgf_le (Real.exp_pos _).le)⟩

private lemma exists_integrable_exp_sq_of_hasSubgaussianMGF_shift {N : ℕ} [NeZero N]
    {arrLaw : Measure (Fin N → ℝ)} [IsProbabilityMeasure arrLaw]
    (m : Fin N → ℝ) (c : Fin N → ℝ≥0)
    (hMGF : ∀ i : Fin N, HasSubgaussianMGF (fun η : Fin N → ℝ ↦ η i - m i) (c i) arrLaw) :
    ∃ s > 0, ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ Real.exp (s * (η i) ^ 2)) arrLaw := by
  have hcoord : ∀ i : Fin N, ∃ s > 0,
      Integrable (fun η : Fin N → ℝ ↦ Real.exp (s * (η i) ^ 2)) arrLaw := by
    intro i
    obtain ⟨s₀, hs₀, hint₀⟩ := exists_integrable_exp_sq_of_hasSubgaussianMGF (hMGF i)
    refine ⟨s₀ / 2, half_pos hs₀, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun η : Fin N → ℝ ↦ Real.exp ((s₀ / 2) * (η i) ^ 2)) arrLaw :=
      (measurable_const.mul
        ((measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).pow_const 2)).exp.aestronglyMeasurable
    refine ((hint₀.const_mul (Real.exp (s₀ * (m i) ^ 2)))).mono' hmeas
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (η i) ^ 2 ≤ 2 * (η i - m i) ^ 2 + 2 * (m i) ^ 2 := by
      nlinarith [sq_nonneg (η i - 2 * m i)]
    nlinarith
  choose s_vec hs_pos hint_vec using hcoord
  set s_min : ℝ := Finset.univ.inf' Finset.univ_nonempty s_vec
  have hs_min_pos : 0 < s_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hs_pos i
  refine ⟨s_min, hs_min_pos, fun i ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun η : Fin N → ℝ ↦ Real.exp (s_min * (η i) ^ 2)) arrLaw :=
    (measurable_const.mul
      ((measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).pow_const 2)).exp.aestronglyMeasurable
  refine (hint_vec i).mono' hmeas (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Finset.inf'_le s_vec (Finset.mem_univ i)) (sq_nonneg _))

private lemma integrable_sq_of_hasSubgaussianMGF_shift {N : ℕ}
    {arrLaw : Measure (Fin N → ℝ)} [IsProbabilityMeasure arrLaw]
    (m : Fin N → ℝ) (c : Fin N → ℝ≥0)
    (hMGF : ∀ i : Fin N, HasSubgaussianMGF (fun η : Fin N → ℝ ↦ η i - m i) (c i) arrLaw) :
    ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw := by
  intro i
  obtain ⟨s₀, hs₀, hint₀⟩ := exists_integrable_exp_sq_of_hasSubgaussianMGF (hMGF i)
  have hmeas : AEStronglyMeasurable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw :=
    ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
  refine ((hint₀.const_mul (4 * Real.exp (s₀ * (m i) ^ 2) / s₀))).mono' hmeas
    (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : (η i) ^ 2 ≤ 2 * (η i - m i) ^ 2 + 2 * (m i) ^ 2 := by
    nlinarith [sq_nonneg (η i - 2 * m i)]
  have hexp_diff : s₀ * (η i - m i) ^ 2 ≤ Real.exp (s₀ * (η i - m i) ^ 2) := by
    linarith [Real.add_one_le_exp (s₀ * (η i - m i) ^ 2)]
  have hexp_m : (1 : ℝ) ≤ Real.exp (s₀ * (m i) ^ 2) :=
    Real.one_le_exp (mul_nonneg hs₀.le (sq_nonneg _))
  have hexp_m2 : s₀ * (m i) ^ 2 ≤ Real.exp (s₀ * (m i) ^ 2) := by
    linarith [Real.add_one_le_exp (s₀ * (m i) ^ 2)]
  have hexp_η : (1 : ℝ) ≤ Real.exp (s₀ * (η i - m i) ^ 2) :=
    Real.one_le_exp (mul_nonneg hs₀.le (sq_nonneg _))
  have hmul_le : s₀ * (η i) ^ 2 ≤
      4 * Real.exp (s₀ * (m i) ^ 2) * Real.exp (s₀ * (η i - m i) ^ 2) := by
    have ha : s₀ * (η i - m i) ^ 2 ≤
        Real.exp (s₀ * (m i) ^ 2) * Real.exp (s₀ * (η i - m i) ^ 2) := by nlinarith
    have hb : s₀ * (m i) ^ 2 ≤
        Real.exp (s₀ * (m i) ^ 2) * Real.exp (s₀ * (η i - m i) ^ 2) := by nlinarith
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]
  linarith

private lemma gaussianArrivals_hasSubgaussianMGF {N : ℕ}
    (m : Fin N → ℝ) (v : Fin N → ℝ≥0) :
    ∀ i : Fin N,
      HasSubgaussianMGF (fun η : Fin N → ℝ ↦ η i - m i) (v i) (gaussianArrivals m v) := by
  intro i
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal (m i) (v i)) (gaussianReal (m i) (v i)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hg : HasSubgaussianMGF (fun x : ℝ ↦ x - m i) (v i) (gaussianReal (m i) (v i)) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hint1 := integrable_exp_mul_gaussianReal (μ := m i) (v := v i) t
      have heq : (fun x : ℝ ↦ Real.exp (t * (x - m i))) =
          fun x : ℝ ↦ Real.exp (-t * m i) * Real.exp (t * x) :=
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact hint1.const_mul _
    · have hmgf_id := mgf_gaussianReal hlaw_id t
      have heq : (fun x : ℝ ↦ Real.exp (t * (x - m i))) =
          fun x : ℝ ↦ Real.exp (-t * m i) * Real.exp (t * x) :=
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [mgf, heq, integral_const_mul]
      change Real.exp (-t * m i) * mgf id (gaussianReal (m i) (v i)) t ≤
        Real.exp (↑(v i) * t ^ 2 / 2)
      rw [hmgf_id, ← Real.exp_add]
      refine Real.exp_le_exp.mpr (le_of_eq (by ring))
  have hmp : MeasurePreserving (Function.eval i)
      (gaussianArrivals m v) (gaussianReal (m i) (v i)) :=
    measurePreserving_eval (fun j ↦ gaussianReal (m j) (v j)) i
  have hmap : Measure.map (Function.eval i) (gaussianArrivals m v) = gaussianReal (m i) (v i) :=
    hmp.map_eq
  rw [← hmap] at hg
  exact hg.of_map hmp.measurable.aemeasurable

/-- Sub-Gaussian stationary backlog and clearing-delay tails under `HasSubgaussianMGF` single-slot
arrival increments. -/
theorem nosSlotKernel_subgaussian_tail_of_hasSubgaussianMGF {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw]
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) (m : Fin N → ℝ) (c : Fin N → ℝ≥0)
    (hMGF : ∀ i : Fin N, HasSubgaussianMGF (fun η : Fin N → ℝ ↦ η i - m i) (c i) arrLaw)
    {π : Measure (NOSAugmentedState N M)} [IsProbabilityMeasure π]
    (hπ : (nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw).Invariant π) :
    ∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
      (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
        K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
      (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ≤
        K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2)) :=
  nosSlotKernel_subgaussian_tail_of_subgaussian_arrivals μ rBar ε vTh arrLaw hAs hLeak hh
    (exists_integrable_exp_sq_of_hasSubgaussianMGF_shift m c hMGF) hπ

/-- **Complete Repaired Theorem 1 for Non-Degenerate Gaussian Arrivals**: under
`NOSArrivalAndDriftAssumptions P`, stabilizing leak `P.β < P.χ`, small slot step
`IsSmallSlotStepForDrift P h`, and independent non-degenerate Gaussian arrivals
`gaussianArrivals m v`, `nosSlotKernel` admits a unique stationary probability measure `π`,
converges geometrically in `tvDist` and against `(1 + nosLyapunovWeight)`-bounded observables,
satisfies the stationary second-moment and mean-backlog bounds, and obeys sub-Gaussian backlog and
clearing-delay tail bounds. -/
theorem nosSlotKernel_gaussian_ergodic_and_subgaussian_tails {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (m : Fin N → ℝ) (v : Fin N → ℝ≥0)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ)
    (hh : IsSmallSlotStepForDrift P h) (hv : ∀ i, v i ≠ 0)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε) :
    let cξ := nosDelayLyapunovCoeff P M h
    let κ := nosSlotKernel (M := M) P h μ rBar ε vTh (gaussianArrivals m v)
    ∃ π : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState N M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable (nosLyapunovWeight P cξ) π ∧
      (∀ i : Fin N, Integrable (fun X : NOSAugmentedState N M ↦ (stateV X i) ^ 2) π) ∧
      (∃ M₂ ≥ 0, (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ M₂ ∧
        ∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤ P.ς * Real.sqrt M₂) ∧
      (∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1, ∀ (X : NOSAugmentedState N M) (n : ℕ),
        tvDist ((κ ^ n) X) π ≤ C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState N M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight P cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n) ∧
      (∃ θ > 0, ∃ K > 0, ∀ i : Fin N,
        (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
          K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
        (∀ τ ≥ 0, π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} ≤
          K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2))) := by
  have : IsProbabilityMeasure (gaussianArrivals m v) := isProbabilityMeasure_gaussianArrivals m v
  have hMGF := gaussianArrivals_hasSubgaussianMGF m v
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hV2_int, hM2, hErg⟩ :=
    nosSlotKernel_ergodic_and_moment_bounds_of_affine μ rBar ε vTh (gaussianArrivals m v)
      hAs hLeak hh (hasAffineBoxMinorization_gaussianArrivals m hv)
      (integrable_sq_of_hasSubgaussianMGF_shift m v hMGF) hμ hrBar hε
  have : IsProbabilityMeasure π := hπ_prob
  exact ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hV2_int, hM2, hErg,
    nosSlotKernel_subgaussian_tail_of_hasSubgaussianMGF μ rBar ε vTh (gaussianArrivals m v)
      hAs hLeak hh m v hMGF hπ_inv⟩

/-- **Full Theorem 1 (`\label{thm:geo}`, Equations `\label{eq:sch_meanq}`–`\label{eq:sch_tails}`)
for Sub-Gaussian Arrivals**: under `NOSArrivalAndDriftAssumptions P`, stabilizing leak
`P.β < P.χ`, positive spectral stability margin `0 < P.margin`, small slot step
`IsSmallSlotStepForDrift P h`, uniform affine box minorization `HasAffineBoxMinorization arrLaw`,
and finite squared-exponential arrival moments, `nosSlotKernel` admits a unique invariant
probability measure `π`, satisfies the stationary second-moment and mean-backlog bounds with
explicit margin-scaled constants $C_0, C_1 > 0$, obeys sub-Gaussian stationary queue-backlog and
clearing-delay tail bounds for every $0 < \theta < \theta^\star$ with
$\theta^\star \ge (C_0 / P.\mathrm{lipConst}) \cdot P.\mathrm{margin}$, and converges
geometrically in `tvDist` and against `(1 + nosLyapunovWeight)`-bounded observables. -/
theorem nosSlotKernel_subgaussian_thm1_of_subgaussian_arrivals {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw]
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ) (hMargin : 0 < P.margin)
    (hh : IsSmallSlotStepForDrift P h) (hAff : HasAffineBoxMinorization arrLaw)
    (hSubG : ∃ s > 0, ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ Real.exp (s * (η i) ^ 2)) arrLaw)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε) :
    let cξ := nosDelayLyapunovCoeff P M h
    let κ := nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw
    ∃ π : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState N M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∃ C₀ > 0, ∃ C₁ > 0,
        (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ C₁ / (2 * C₀ * P.margin) ∧
        (∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤
          P.ς * (C₁ / (2 * C₀ * P.margin)) ^ ((1 : ℝ) / 2)) ∧
        ∃ θStar ≥ (C₀ / P.lipConst) * P.margin, 0 < θStar ∧
          ∀ θ : ℝ, 0 < θ → θ < θStar → ∃ K > 0, ∀ i : Fin N,
            (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
              K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
            (∀ τ ≥ 0, π.real {X | τ < stateDelay P.ς P.μMin P.xBar X i} ≤
              K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2))) ∧
      (∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1, ∀ (X : NOSAugmentedState N M) (n : ℕ),
        tvDist ((κ ^ n) X) π ≤ C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState N M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight P cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n) := by
  have hMom2 : ∀ i : Fin N, Integrable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw := by
    rcases hSubG with ⟨s, hs, hexp⟩
    intro i
    have hmeas : AEStronglyMeasurable (fun η : Fin N → ℝ ↦ (η i) ^ 2) arrLaw :=
      ((measurable_pi_apply (X := fun _ : Fin N ↦ ℝ) i).pow_const 2).aestronglyMeasurable
    refine ((hexp i).const_mul s⁻¹).mono' hmeas (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hy : s * (η i) ^ 2 ≤ Real.exp (s * (η i) ^ 2) := by
      linarith [Real.add_one_le_exp (s * (η i) ^ 2)]
    calc (η i) ^ 2 = s⁻¹ * (s * (η i) ^ 2) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * Real.exp (s * (η i) ^ 2) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hs.le)
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, _, _, ⟨M₂, hM2_nn, hsum_V2_le, hmean_sqrt⟩,
    ⟨C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩⟩ :=
    nosSlotKernel_ergodic_and_moment_bounds_of_affine μ rBar ε vTh arrLaw
      hAs hLeak hh hAff hMom2 hμ hrBar hε
  have : IsProbabilityMeasure π := hπ_prob
  have hmean_M2 : ∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤ P.ς * M₂ ^ ((1 : ℝ) / 2) :=
    fun i ↦ by simpa only [Real.sqrt_eq_rpow] using hmean_sqrt i
  obtain ⟨θ₀, hθ₀_pos, K, hK_pos, htail₀⟩ :=
    nosSlotKernel_subgaussian_tail_of_subgaussian_arrivals μ rBar ε vTh arrLaw hAs hLeak hh
      hSubG hπ_inv
  have hL_pos : 0 < P.lipConst := hAs.lipConst_pos
  set C₀ : ℝ := min (1 / 2 : ℝ) (θ₀ * P.lipConst / P.margin)
  have hC₀_pos : 0 < C₀ := lt_min (by norm_num) (div_pos (mul_pos hθ₀_pos hL_pos) hMargin)
  set C₁ : ℝ := 2 * C₀ * P.margin * M₂ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have h2C₀δ : 0 < 2 * C₀ * P.margin := by positivity
  have hM2_le : M₂ ≤ C₁ / (2 * C₀ * P.margin) := by
    rw [le_div_iff₀ h2C₀δ]
    dsimp [C₁]
    linarith
  have hsum_V2_bound : (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ C₁ / (2 * C₀ * P.margin) :=
    hsum_V2_le.trans hM2_le
  have hmean_bound : ∀ i : Fin N,
      ∫ X, stateBacklog P.ς X i ∂π ≤ P.ς * (C₁ / (2 * C₀ * P.margin)) ^ ((1 : ℝ) / 2) := by
    intro i
    have hrpow : M₂ ^ ((1 : ℝ) / 2) ≤ (C₁ / (2 * C₀ * P.margin)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hM2_nn hM2_le (by norm_num)
    exact (hmean_M2 i).trans (mul_le_mul_of_nonneg_left hrpow hAs.ς_pos.le)
  have hθStar_ge : (C₀ / P.lipConst) * P.margin ≤ θ₀ := by
    have h1 : C₀ ≤ θ₀ * P.lipConst / P.margin := min_le_right _ _
    have h2 : C₀ * P.margin ≤ θ₀ * P.lipConst := (le_div_iff₀ hMargin).mp h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
    linarith
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, ⟨C₀, hC₀_pos, C₁, hC₁_pos, hsum_V2_bound, hmean_bound,
    θ₀, hθStar_ge, hθ₀_pos, fun θ _ hθ_lt ↦ ⟨K, hK_pos, fun i ↦ ?_⟩⟩,
    ⟨C_erg, hC_erg, ρ_erg, hρ_erg, hgeom⟩⟩
  obtain ⟨hb, hd⟩ := htail₀ i
  refine ⟨fun x hx ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hexp_le : Real.exp (-θ₀ * x ^ 2 / P.ς ^ 2) ≤ Real.exp (-θ * x ^ 2 / P.ς ^ 2) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg P.ς))
      exact mul_le_mul_of_nonneg_right (neg_le_neg hθ_lt.le) (sq_nonneg x)
    exact (hb x hx).trans (mul_le_mul_of_nonneg_left hexp_le hK_pos.le)
  · have hsub : {X : NOSAugmentedState N M | τ < stateDelay P.ς P.μMin P.xBar X i} ⊆
        {X : NOSAugmentedState N M | τ ≤ stateDelay P.ς P.μMin P.xBar X i} :=
      fun _ (hX : τ < stateDelay P.ς P.μMin P.xBar _ i) ↦ hX.le
    have hmono : π.real {X | τ < stateDelay P.ς P.μMin P.xBar X i} ≤
        π.real {X | τ ≤ stateDelay P.ς P.μMin P.xBar X i} :=
      measureReal_mono hsub (measure_ne_top π _)
    have hexp_le : Real.exp (-θ₀ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2) ≤
        Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sq_nonneg P.ς))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg hθ_lt.le) (sq_nonneg _)) (sq_nonneg τ)
    exact (hmono.trans (hd τ hτ)).trans (mul_le_mul_of_nonneg_left hexp_le hK_pos.le)

/-- **Full Theorem 1 (`\label{thm:geo}`, Equations `\label{eq:sch_meanq}`–`\label{eq:sch_tails}`)
for Non-Degenerate Gaussian Arrivals**: instantiates
`nosSlotKernel_subgaussian_thm1_of_subgaussian_arrivals` for independent non-degenerate Gaussian
single-slot arrivals `gaussianArrivals m v`. -/
theorem nosSlotKernel_gaussian_thm1 {N M : ℕ} [NeZero N]
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (m : Fin N → ℝ) (v : Fin N → ℝ≥0)
    (hAs : NOSArrivalAndDriftAssumptions P) (hLeak : P.β < P.χ) (hMargin : 0 < P.margin)
    (hh : IsSmallSlotStepForDrift P h) (hv : ∀ i, v i ≠ 0)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε) :
    let cξ := nosDelayLyapunovCoeff P M h
    let κ := nosSlotKernel (M := M) P h μ rBar ε vTh (gaussianArrivals m v)
    ∃ π : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure (NOSAugmentedState N M), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∃ C₀ > 0, ∃ C₁ > 0,
        (∑ i : Fin N, ∫ X, (stateV X i) ^ 2 ∂π) ≤ C₁ / (2 * C₀ * P.margin) ∧
        (∀ i : Fin N, ∫ X, stateBacklog P.ς X i ∂π ≤
          P.ς * (C₁ / (2 * C₀ * P.margin)) ^ ((1 : ℝ) / 2)) ∧
        ∃ θStar ≥ (C₀ / P.lipConst) * P.margin, 0 < θStar ∧
          ∀ θ : ℝ, 0 < θ → θ < θStar → ∃ K > 0, ∀ i : Fin N,
            (∀ x ≥ 0, π.real {X | x ≤ stateBacklog P.ς X i} ≤
              K * Real.exp (-θ * x ^ 2 / P.ς ^ 2)) ∧
            (∀ τ ≥ 0, π.real {X | τ < stateDelay P.ς P.μMin P.xBar X i} ≤
              K * Real.exp (-θ * (P.μMin i * P.xBar i) ^ 2 * τ ^ 2 / P.ς ^ 2))) ∧
      (∃ C_erg > 0, ∃ ρ_erg ∈ Set.Ioo (0 : ℝ) 1, ∀ (X : NOSAugmentedState N M) (n : ℕ),
        tvDist ((κ ^ n) X) π ≤ C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n ∧
          ∀ (f : NOSAugmentedState N M → ℝ), Measurable f →
            (∀ Y, |f Y| ≤ 1 + nosLyapunovWeight P cξ Y) →
            |∫ Y, f Y ∂((κ ^ n) X) - ∫ Y, f Y ∂π| ≤
              C_erg * (1 + nosLyapunovWeight P cξ X) * ρ_erg ^ n) := by
  have : IsProbabilityMeasure (gaussianArrivals m v) := isProbabilityMeasure_gaussianArrivals m v
  have hMGF := gaussianArrivals_hasSubgaussianMGF m v
  exact nosSlotKernel_subgaussian_thm1_of_subgaussian_arrivals μ rBar ε vTh (gaussianArrivals m v)
    hAs hLeak hMargin hh (hasAffineBoxMinorization_gaussianArrivals m hv)
    (exists_integrable_exp_sq_of_hasSubgaussianMGF_shift m v hMGF) hμ hrBar hε

end Papers.arxiv_2510_11291
