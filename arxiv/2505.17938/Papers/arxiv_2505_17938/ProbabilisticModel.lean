module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2505_17938.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Validity of the Probabilistic Model for Constrained Routing

This module formalizes Section 4.2 (Assumption 4.2 and Theorem 4.3) and Appendix D.2 of
Li, Zou, Wu, and Wen, *LMask: Learn to Solve Constrained Routing Problems with Lazy Masking*
(`arXiv:2505.17938`), completely under standard Lean axioms:

1. **Discrete KL–measure KL bridge and Pinsker's inequality** (`eq:distgap`):
   bridges `InformationTheory.discreteKLDiv` to Mathlib's `InformationTheory.klDiv` on
   `IsProbDist.toPMF.toMeasure`, deriving the finite-event and total-variation Pinsker bounds
   from `TauCeti.two_mul_sq_measureReal_sub_le_klDiv` and `ProbabilityTheory.tvDistVec_eq_sup'`.
2. **Finite Markov inequality and discrete suboptimality-gap tail bound** (`eq:Markov`,
   `eq:tailbound`): proves Markov's inequality for finite probability distributions and sharpens
   the Gibbs tail probability denominator from `ε` to `max ε (P.suboptGap hC hSub)`.
3. **Gibbs expected suboptimality-gap bound** (`eq:expt`, `eq:split`, `eq:numerator`,
   `eq:exptbound`): proves antitonicity of `x ↦ x * Real.exp (-x / lam)` on `[lam, ∞)` for
   `lam > 0`, splits the Gibbs expected suboptimality gap into optimal and suboptimal routes, and
   establishes the exponential upper bound for `0 < lam ≤ Δ(P)`.
4. **Assumption 4.2 and Theorem 4.3** (`asm:KLbound`, `thm:probmodel`): states the KL
   approximation assumption `KLApproxAssumption` and proves the probabilistic suboptimality
   guarantee in both finite-sum and `PMF.toMeasure.real` forms.

## Main declarations

- `Papers.arxiv_2505_17938.eventProb`, `eventProb_eq_toMeasure_real`
- `Papers.arxiv_2505_17938.klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv`
- `Papers.arxiv_2505_17938.abs_sum_sub_le_sqrt_half_discreteKLDiv`
- `Papers.arxiv_2505_17938.tvDistVec_le_sqrt_half_discreteKLDiv`
- `Papers.arxiv_2505_17938.markov_finite`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_tail_eq_of_le_suboptGap`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_tail_le_expected_gap_div_max`
- `Papers.arxiv_2505_17938.antitoneOn_mul_exp_neg_div`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_expected_gap_eq_unshifted`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_expected_gap_eq_split`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_expected_gap_le_sdiff`
- `Papers.arxiv_2505_17938.RoutingProblem.gibbs_expected_gap_le`
- `Papers.arxiv_2505_17938.KLApproxAssumption`
- `Papers.arxiv_2505_17938.RoutingProblem.probmodel_bound_single`
- `Papers.arxiv_2505_17938.theorem_probmodel`
- `Papers.arxiv_2505_17938.theorem_probmodel_toMeasure_real`

## Source correspondence

- `camera_ready.tex`: Section 4.2 (`asm:KLbound`, `thm:probmodel`),
  Appendix D.2 (`eq:distgap`, `eq:Markov`, `eq:tailbound`, `eq:expt`, `eq:split`, `eq:numerator`,
  `eq:exptbound`).
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2505_17938

section DiscreteKLAndPinsker

/-- The probability mass `∑ x ∈ A, p x` assigned to a finite event `A` by a real-valued
distribution `p`. -/
def eventProb {X : Type*} (p : X → ℝ) (A : Finset X) : ℝ :=
  ∑ x ∈ A, p x

lemma eventProb_def {X : Type*} :
    eventProb (X := X) = fun p A ↦ ∑ x ∈ A, p x := by rfl

@[simp]
lemma eventProb_apply {X : Type*} (p : X → ℝ) (A : Finset X) :
    eventProb p A = ∑ x ∈ A, p x := by rfl

/-- The real measure of a singleton `{x}` under `hp.toPMF.toMeasure` equals `p x`. -/
theorem toMeasure_real_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    hp.toPMF.toMeasure.real {x} = p x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

/-- The finite-sum event probability `eventProb p A` coincides with the real measure of `A` under
`hp.toPMF.toMeasure`. -/
theorem eventProb_eq_toMeasure_real {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (A : Finset X) :
    eventProb p A = hp.toPMF.toMeasure.real (A : Set X) := by
  rw [eventProb_apply, Measure.real, ← sum_measure_singleton]
  have hterm : ∀ x ∈ A, hp.toPMF.toMeasure {x} = ENNReal.ofReal (p x) := fun x _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hp.toPMF_apply]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp.nonneg x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hp.nonneg x)]

/-- For a decidable predicate `P` on a finite measurable space with measurable singletons, the
real measure of `{x | P x}` under `hp.toPMF.toMeasure` equals `∑ x with P x, p x`. -/
theorem toMeasure_real_setOf_eq_sum_filter {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p)
    (P : X → Prop) [DecidablePred P] :
    hp.toPMF.toMeasure.real {x | P x} = ∑ x with P x, p x := by
  have hset : ({x | P x} : Set X) = ((Finset.univ.filter P : Finset X) : Set X) := by
    ext x
    simp
  rw [hset, ← eventProb_eq_toMeasure_real hp, eventProb_apply]

/-- Bridge between Mathlib's measure-theoretic relative entropy `InformationTheory.klDiv` on
`IsProbDist.toPMF.toMeasure` and `InformationTheory.discreteKLDiv` on a finite space when `p` is
absolutely continuous with respect to `q`. -/
theorem klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure =
      ENNReal.ofReal (InformationTheory.discreteKLDiv p q) := by
  let μ : Measure X := hp.toPMF.toMeasure
  let ν : Measure X := hq.toPMF.toMeasure
  have hμx : ∀ x : X, μ.real {x} = p x := toMeasure_real_singleton hp
  have hνx : ∀ x : X, ν.real {x} = q x := toMeasure_real_singleton hq
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hν0 : ν {x} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs
    have hq0 : q x = 0 := by
      rw [← hνx x, Measure.real, hν0]
      simp
    have hp0 : p x = 0 := hsupp x hq0
    rw [← hμx x, Measure.real] at hp0
    exact ((ENNReal.toReal_eq_zero_iff _).mp hp0).resolve_right (measure_ne_top μ _)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  have hsum : (∑ x : X, μ.real {x} • llr μ ν x) = discreteKLDiv p q := by
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hq0 : q x = 0
    · simp [hμx x, hsupp x hq0]
    · have hνne : ν {x} ≠ 0 := by
        intro hzero
        apply hq0
        rw [← hνx x, Measure.real, hzero]
        simp
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton μ ν x hνne (measure_ne_top ν _),
        hμx x, hνx x]
  rw [hsum]

/-- Eventwise Pinsker's inequality for discrete probability distributions on any finite type:
`|∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ √(KL(p ‖ q) / 2)`. -/
theorem abs_sum_sub_le_sqrt_half_discreteKLDiv {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) (A : Finset X) :
    |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ Real.sqrt (InformationTheory.discreteKLDiv p q / 2) := by
  let m : MeasurableSpace X := ⊤
  let hMS : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hpinsker :=
    TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := hp.toPMF.toMeasure)
      (ν := hq.toPMF.toMeasure) (s := (A : Set X)) trivial
  rw [klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv hp hq hsupp,
    ← eventProb_eq_toMeasure_real hp A, ← eventProb_eq_toMeasure_real hq A,
    eventProb_apply, eventProb_apply] at hpinsker
  have hkl_nn : 0 ≤ discreteKLDiv p q :=
    discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one hsupp
  have hsq : 2 * (∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2 ≤ discreteKLDiv p q :=
    (ENNReal.ofReal_le_ofReal_iff hkl_nn).mp hpinsker
  have hsq_half : (∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2 ≤ discreteKLDiv p q / 2 := by linarith
  calc
    |∑ x ∈ A, p x - ∑ x ∈ A, q x| = Real.sqrt ((∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (discreteKLDiv p q / 2) := Real.sqrt_le_sqrt hsq_half

/-- Pinsker's inequality for the finite total variation distance `tvDistVec`:
`tvDistVec p q ≤ √(KL(p ‖ q) / 2)`. -/
theorem tvDistVec_le_sqrt_half_discreteKLDiv {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    ProbabilityTheory.tvDistVec p q ≤ Real.sqrt (InformationTheory.discreteKLDiv p q / 2) := by
  have heq : ∑ x : X, p x = ∑ x : X, q x := hp.sum_eq_one.trans hq.sum_eq_one.symm
  rw [tvDistVec_eq_sup' heq, Finset.sup'_le_iff]
  intro A _
  rw [Finset.sum_sub_distrib]
  exact abs_sum_sub_le_sqrt_half_discreteKLDiv hp hq hsupp A

end DiscreteKLAndPinsker

section MarkovAndTailBound

variable {n T J K : ℕ}

/-- Markov's inequality for a finite probability distribution `p` and a function `f` that is
nonnegative on the support of `p`. -/
theorem markov_finite {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    {f : X → ℝ} (hf : ∀ x, p x ≠ 0 → 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    ∑ x with a ≤ f x, p x ≤ (∑ x, p x * f x) / a := by
  rw [le_div_iff₀ ha, Finset.sum_mul]
  have hle : ∑ x with a ≤ f x, p x * a ≤ ∑ x with a ≤ f x, p x * f x := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 (hp.nonneg x)
  refine hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ ?_)
  by_cases hp0 : p x = 0
  · simp [hp0]
  · exact mul_nonneg (hp.nonneg x) (hf x hp0)

/-- Markov tail bound for the constrained Gibbs distribution `q_λ` at any positive threshold `a`.
-/
theorem RoutingProblem.gibbs_tail_le_expected_gap_div (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) {a : ℝ} (ha : 0 < a) :
    ∑ π with P.optVal hC + a ≤ P.obj π, P.gibbsDist hC lam π ≤
      (∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC)) / a := by
  have hnn : ∀ π, P.gibbsDist hC lam π ≠ 0 → 0 ≤ P.obj π - P.optVal hC := fun π hne ↦ by
    have hπ : π ∈ P.feasibleSet := by
      by_contra hnot
      exact hne (P.gibbsDist_of_not_mem hC lam hnot)
    exact sub_nonneg.mpr (P.optVal_le hC hπ)
  have hpred : (Finset.univ.filter fun π ↦ P.optVal hC + a ≤ P.obj π) =
      (Finset.univ.filter fun π ↦ a ≤ P.obj π - P.optVal hC) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_sub_iff_add_le']
  rw [hpred]
  exact markov_finite (P.isProbDist_gibbsDist hC lam) hnn ha

/-- Because the objective takes finitely many values on `P.feasibleSet`, any positive threshold
`ε ≤ Δ(P)` defines the exact same tail event under `q_λ` as the suboptimality gap `Δ(P)`. -/
theorem RoutingProblem.gibbs_tail_eq_of_le_suboptGap (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (hεΔ : ε ≤ P.suboptGap hC hSub) :
    ∑ π with P.optVal hC + ε ≤ P.obj π, P.gibbsDist hC lam π =
      ∑ π with P.optVal hC + P.suboptGap hC hSub ≤ P.obj π, P.gibbsDist hC lam π := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hπ : π ∈ P.feasibleSet
  · by_cases hopt : π ∈ P.optSet hC
    · have hEq : P.obj π = P.optVal hC := ((P.mem_optSet_iff hC π).mp hopt).2
      have hgap : 0 < P.suboptGap hC hSub := P.suboptGap_pos hC hSub
      have h1 : ¬ (P.optVal hC + ε ≤ P.obj π) := by linarith
      have h2 : ¬ (P.optVal hC + P.suboptGap hC hSub ≤ P.obj π) := by linarith
      simp [h1, h2]
    · have hsub : π ∈ P.feasibleSet \ P.optSet hC := Finset.mem_sdiff.mpr ⟨hπ, hopt⟩
      have hleΔ : P.suboptGap hC hSub ≤ P.obj π - P.optVal hC := P.suboptGap_le hC hSub hsub
      have h1 : P.optVal hC + ε ≤ P.obj π := by linarith
      have h2 : P.optVal hC + P.suboptGap hC hSub ≤ P.obj π := by linarith
      simp [h1, h2]
  · simp [P.gibbsDist_of_not_mem hC lam hπ]

/-- Sharpened Markov tail bound for the constrained Gibbs distribution `q_λ`, dividing by
`max ε (P.suboptGap hC hSub)`. -/
theorem RoutingProblem.gibbs_tail_le_expected_gap_div_max (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ π with P.optVal hC + ε ≤ P.obj π, P.gibbsDist hC lam π ≤
      (∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC)) /
        max ε (P.suboptGap hC hSub) := by
  by_cases hεΔ : ε ≤ P.suboptGap hC hSub
  · rw [max_eq_right hεΔ, P.gibbs_tail_eq_of_le_suboptGap hC hSub lam hε hεΔ]
    exact P.gibbs_tail_le_expected_gap_div hC lam (P.suboptGap_pos hC hSub)
  · rw [max_eq_left (le_of_not_ge hεΔ)]
    exact P.gibbs_tail_le_expected_gap_div hC lam hε

end MarkovAndTailBound

section GibbsExpectedGap

variable {n T J K : ℕ}

/-- For `lam > 0`, the function `x ↦ x * Real.exp (-x / lam)` is antitone on `[lam, ∞)`. -/
theorem antitoneOn_mul_exp_neg_div {lam : ℝ} (hlam : 0 < lam) :
    AntitoneOn (fun x : ℝ ↦ x * Real.exp (-x / lam)) (Set.Ici lam) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t / lam))
        ((1 - x / lam) * Real.exp (-x / lam)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t / lam) (-1 / lam) x :=
      (hasDerivAt_id' x).neg.div_const lam
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / lam))
        (Real.exp (-x / lam) * (-1 / lam)) x := h1.exp
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t / lam))
        (1 * Real.exp (-x / lam) + x * (Real.exp (-x / lam) * (-1 / lam))) x :=
      (hasDerivAt_id' x).mul h2
    convert hmul using 1
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici lam) ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  · exact fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hdiv : 1 ≤ x / lam := (one_le_div hlam).mpr hx.le
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv) (Real.exp_pos _).le

/-- Unshifted Boltzmann-ratio representation of the expected suboptimality gap under `q_λ`:
`E_{q_λ}[f(π) - f*] = (∑_{π ∈ C} e^{-f(π)/λ} (f(π) - f*)) / (∑_{π ∈ C} e^{-f(π)/λ})`. -/
theorem RoutingProblem.gibbs_expected_gap_eq_unshifted (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      (∑ π ∈ P.feasibleSet, Real.exp (-P.obj π / lam) * (P.obj π - P.optVal hC)) /
        ∑ π ∈ P.feasibleSet, Real.exp (-P.obj π / lam) := by
  have hrestrict : ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      ∑ π ∈ P.feasibleSet, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ P.feasibleSet) fun π _ hnot ↦ ?_
    simp [P.gibbsDist_of_not_mem hC lam hnot]
  rw [hrestrict]
  have hmem : ∑ π ∈ P.feasibleSet, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      (∑ π ∈ P.feasibleSet,
        Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC)) /
        P.gibbsPartition hC lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [P.gibbsDist_of_mem hC lam hπ, div_mul_eq_mul_div]
  rw [hmem, RoutingProblem.gibbsPartition_def]
  have hexp : ∀ π, Real.exp (-(P.obj π - P.optVal hC) / lam) =
      Real.exp (-P.obj π / lam) * Real.exp (P.optVal hC / lam) := fun π ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hexp, mul_right_comm _ (Real.exp (P.optVal hC / lam)), ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Exact split of the expected suboptimality gap under `q_λ` into optimal routes (contributing
zero to the numerator and `|Π*|` to the denominator) and suboptimal feasible routes. -/
theorem RoutingProblem.gibbs_expected_gap_eq_split (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (lam : ℝ) :
    ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      (∑ π ∈ P.feasibleSet \ P.optSet hC,
        Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC)) /
        (((P.optSet hC).card : ℝ) +
          ∑ π ∈ P.feasibleSet \ P.optSet hC,
            Real.exp (-(P.obj π - P.optVal hC) / lam)) := by
  classical
  rw [← P.gibbsPartition_eq_card_optSet_add hC lam]
  have hrestrict : ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      ∑ π ∈ P.feasibleSet, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ P.feasibleSet) fun π _ hnot ↦ ?_
    simp [P.gibbsDist_of_not_mem hC lam hnot]
  rw [hrestrict]
  have hmem : ∑ π ∈ P.feasibleSet, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) =
      (∑ π ∈ P.feasibleSet,
        Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC)) /
        P.gibbsPartition hC lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [P.gibbsDist_of_mem hC lam hπ, div_mul_eq_mul_div]
  rw [hmem]
  congr 1
  rw [← Finset.sum_sdiff (P.optSet_subset_feasibleSet hC)]
  have hzero : ∑ π ∈ P.optSet hC,
      Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC) = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    have hEq : P.obj π = P.optVal hC := ((P.mem_optSet_iff hC π).mp hπ).2
    simp [hEq]
  rw [hzero, add_zero]

/-- Upper bound on the numerator of the expected suboptimality gap over suboptimal feasible routes
when `0 < lam ≤ Δ(P)`. -/
theorem RoutingProblem.sum_sdiff_exp_mul_gap_le (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamΔ : lam ≤ P.suboptGap hC hSub) :
    ∑ π ∈ P.feasibleSet \ P.optSet hC,
        Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC) ≤
      ((P.feasibleSet \ P.optSet hC).card : ℝ) * P.suboptGap hC hSub *
        Real.exp (-P.suboptGap hC hSub / lam) := by
  have hterm : ∀ π ∈ P.feasibleSet \ P.optSet hC,
      Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC) ≤
        P.suboptGap hC hSub * Real.exp (-P.suboptGap hC hSub / lam) := by
    intro π hπ
    have hgap : P.suboptGap hC hSub ≤ P.obj π - P.optVal hC := P.suboptGap_le hC hSub hπ
    have hanti := antitoneOn_mul_exp_neg_div hlam hlamΔ (hlamΔ.trans hgap) hgap
    simpa [mul_comm] using hanti
  calc
    ∑ π ∈ P.feasibleSet \ P.optSet hC,
        Real.exp (-(P.obj π - P.optVal hC) / lam) * (P.obj π - P.optVal hC)
      ≤ (P.feasibleSet \ P.optSet hC).card •
          (P.suboptGap hC hSub * Real.exp (-P.suboptGap hC hSub / lam)) :=
      Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((P.feasibleSet \ P.optSet hC).card : ℝ) * P.suboptGap hC hSub *
          Real.exp (-P.suboptGap hC hSub / lam) := by
      rw [nsmul_eq_mul, mul_assoc]

/-- Tighter expected suboptimality-gap bound with suboptimal count `|C \ Π*|`. -/
theorem RoutingProblem.gibbs_expected_gap_le_sdiff (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamΔ : lam ≤ P.suboptGap hC hSub) :
    ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) ≤
      (((P.feasibleSet \ P.optSet hC).card : ℝ) * P.suboptGap hC hSub *
        Real.exp (-P.suboptGap hC hSub / lam)) / (P.optSet hC).card := by
  rw [P.gibbs_expected_gap_eq_split hC lam, ← P.gibbsPartition_eq_card_optSet_add hC lam]
  have hnum := P.sum_sdiff_exp_mul_gap_le hC hSub hlam hlamΔ
  have hden : ((P.optSet hC).card : ℝ) ≤ P.gibbsPartition hC lam :=
    P.card_optSet_le_gibbsPartition hC lam
  have hopt_pos : (0 : ℝ) < (P.optSet hC).card := Nat.cast_pos.mpr (P.card_optSet_pos hC)
  have hrhs_nn : 0 ≤ ((P.feasibleSet \ P.optSet hC).card : ℝ) * P.suboptGap hC hSub *
      Real.exp (-P.suboptGap hC hSub / lam) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.suboptGap_pos hC hSub).le) (Real.exp_pos _).le
  exact div_le_div₀ hrhs_nn hnum hopt_pos hden

/-- Expected suboptimality-gap bound for the constrained Gibbs distribution `q_λ` when
`0 < lam ≤ Δ(P)`: `E_{q_λ}[f(π) - f*] ≤ |C| Δ e^{-Δ / λ} / |Π*|`. -/
theorem RoutingProblem.gibbs_expected_gap_le (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (hlamΔ : lam ≤ P.suboptGap hC hSub) :
    ∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC) ≤
      ((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
        Real.exp (-P.suboptGap hC hSub / lam)) / (P.optSet hC).card := by
  refine (P.gibbs_expected_gap_le_sdiff hC hSub hlam hlamΔ).trans ?_
  have hcard : ((P.feasibleSet \ P.optSet hC).card : ℝ) ≤ (P.feasibleSet.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have hgap : 0 ≤ P.suboptGap hC hSub := (P.suboptGap_pos hC hSub).le
  have hexp : 0 ≤ Real.exp (-P.suboptGap hC hSub / lam) := (Real.exp_pos _).le
  have hopt : (0 : ℝ) ≤ (P.optSet hC).card := Nat.cast_nonneg _
  gcongr

end GibbsExpectedGap

section ProbabilisticModelGuarantee

variable {n T J K : ℕ}

/-- KL approximation assumption for a parameterized policy family over a dataset `D` of feasible
routing instances: for every temperature `lam > 0` and instance `i ∈ D`, the selected policy
`policy (θStar lam) i` is a valid feasible probability distribution with
`discreteKLDiv (policy (θStar lam) i) ((inst i).gibbsDist (hC i hi) lam) ≤ c / lam`. -/
def KLApproxAssumption {ι Θ : Type*} {n T J K : ℕ}
    (inst : ι → RoutingProblem n T J K) (D : Set ι)
    (hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty)
    (policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ)
    (θStar : ℝ → Θ) (c : ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∀ i (hi : i ∈ D),
      IsProbDist (policy (θStar lam) i) ∧
        (∀ π, policy (θStar lam) i π ≠ 0 → π ∈ (inst i).feasibleSet) ∧
        discreteKLDiv (policy (θStar lam) i) ((inst i).gibbsDist (hC i hi) lam) ≤ c / lam

lemma klApproxAssumption_def {ι Θ : Type*} {n T J K : ℕ}
    (inst : ι → RoutingProblem n T J K) (D : Set ι)
    (hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty)
    (policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ)
    (θStar : ℝ → Θ) (c : ℝ) :
    KLApproxAssumption inst D hC policy θStar c =
      (∀ lam : ℝ, 0 < lam →
        ∀ i (hi : i ∈ D),
          IsProbDist (policy (θStar lam) i) ∧
            (∀ π, policy (θStar lam) i π ≠ 0 → π ∈ (inst i).feasibleSet) ∧
            discreteKLDiv (policy (θStar lam) i)
              ((inst i).gibbsDist (hC i hi) lam) ≤ c / lam) := by
  rfl

lemma klApproxAssumption_iff {ι Θ : Type*} {n T J K : ℕ}
    (inst : ι → RoutingProblem n T J K) (D : Set ι)
    (hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty)
    (policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ)
    (θStar : ℝ → Θ) (c : ℝ) :
    KLApproxAssumption inst D hC policy θStar c ↔
      ∀ lam : ℝ, 0 < lam →
        ∀ i (hi : i ∈ D),
          IsProbDist (policy (θStar lam) i) ∧
            (∀ π, policy (θStar lam) i π ≠ 0 → π ∈ (inst i).feasibleSet) ∧
            discreteKLDiv (policy (θStar lam) i)
              ((inst i).gibbsDist (hC i hi) lam) ≤ c / lam := by
  rfl

/-- Under `KLApproxAssumption`, the selected policy `policy (θStar lam) i` is a valid probability
distribution for every `lam > 0` and `i ∈ D`. -/
lemma KLApproxAssumption.isProbDist {ι Θ : Type*} {n T J K : ℕ}
    {inst : ι → RoutingProblem n T J K} {D : Set ι}
    {hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty}
    {policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ}
    {θStar : ℝ → Θ} {c : ℝ}
    (hKL : KLApproxAssumption inst D hC policy θStar c)
    {lam : ℝ} (hlam : 0 < lam) {i : ι} (hi : i ∈ D) :
    IsProbDist (policy (θStar lam) i) := by
  exact (hKL lam hlam i hi).1

/-- Under `KLApproxAssumption`, every route receiving positive probability under
`policy (θStar lam) i` belongs to `(inst i).feasibleSet`. -/
lemma KLApproxAssumption.support_subset {ι Θ : Type*} {n T J K : ℕ}
    {inst : ι → RoutingProblem n T J K} {D : Set ι}
    {hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty}
    {policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ}
    {θStar : ℝ → Θ} {c : ℝ}
    (hKL : KLApproxAssumption inst D hC policy θStar c)
    {lam : ℝ} (hlam : 0 < lam) {i : ι} (hi : i ∈ D)
    {π : Fin T → Fin (n + 1)} (hπ : policy (θStar lam) i π ≠ 0) :
    π ∈ (inst i).feasibleSet := by
  exact (hKL lam hlam i hi).2.1 π hπ

/-- Under `KLApproxAssumption`, the discrete KL divergence to the constrained Gibbs distribution
is at most `c / lam`. -/
lemma KLApproxAssumption.discreteKLDiv_le {ι Θ : Type*} {n T J K : ℕ}
    {inst : ι → RoutingProblem n T J K} {D : Set ι}
    {hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty}
    {policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ}
    {θStar : ℝ → Θ} {c : ℝ}
    (hKL : KLApproxAssumption inst D hC policy θStar c)
    {lam : ℝ} (hlam : 0 < lam) {i : ι} (hi : i ∈ D) :
    discreteKLDiv (policy (θStar lam) i) ((inst i).gibbsDist (hC i hi) lam) ≤ c / lam := by
  exact (hKL lam hlam i hi).2.2

/-- Realization of `KLApproxAssumption` by the constrained Gibbs family itself for any `c ≥ 0`
(non-vacuity witness on arbitrary feasible instance datasets). -/
theorem klApproxAssumption_gibbs {ι : Type*} {n T J K : ℕ}
    (inst : ι → RoutingProblem n T J K) (D : Set ι)
    (hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    KLApproxAssumption inst D hC
      (fun lam i ↦ by
        classical exact if hi : i ∈ D then (inst i).gibbsDist (hC i hi) lam else 0)
      id c := by
  classical
  rw [klApproxAssumption_iff]
  intro lam hlam i hi
  simp only [id_eq, hi, ↓reduceDIte]
  refine ⟨(inst i).isProbDist_gibbsDist (hC i hi) lam, fun π hne ↦ ?_, ?_⟩
  · by_contra hnot
    exact hne ((inst i).gibbsDist_of_not_mem (hC i hi) lam hnot)
  · rw [discreteKLDiv_self]
    exact div_nonneg hc hlam.le

/-- Single-instance probabilistic performance guarantee: for any feasible distribution `p` whose
discrete KL divergence to the constrained Gibbs distribution `q_λ` is at most `c / lam`, and any
`ε > 0` and `0 < lam ≤ Δ(P)`, the suboptimality tail probability under `p` is bounded by
`(|C| Δ e^{-Δ / λ}) / (|Π*| max(ε, Δ)) + √(c / (2 λ))`. -/
theorem RoutingProblem.probmodel_bound_single (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {p : (Fin T → Fin (n + 1)) → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet)
    {lam c ε : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hlamΔ : lam ≤ P.suboptGap hC hSub)
    (hkl : discreteKLDiv p (P.gibbsDist hC lam) ≤ c / lam) :
    ∑ π with P.optVal hC + ε ≤ P.obj π, p π ≤
      ((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
        Real.exp (-P.suboptGap hC hSub / lam)) /
        (((P.optSet hC).card : ℝ) * max ε (P.suboptGap hC hSub)) +
      Real.sqrt (c / (2 * lam)) := by
  let A : Finset (Fin T → Fin (n + 1)) := Finset.univ.filter fun π ↦ P.optVal hC + ε ≤ P.obj π
  have hq : IsProbDist (P.gibbsDist hC lam) := P.isProbDist_gibbsDist hC lam
  have hsupp_q : ∀ π, P.gibbsDist hC lam π = 0 → p π = 0 := fun π hq0 ↦ by
    by_contra hp0
    have hpos := (P.gibbsDist_pos_iff hC lam π).mpr (hsupp π hp0)
    linarith
  have heq_sum : ∑ π, p π = ∑ π, P.gibbsDist hC lam π :=
    hp.sum_eq_one.trans hq.sum_eq_one.symm
  have hgap_event :
      |∑ π ∈ A, p π - ∑ π ∈ A, P.gibbsDist hC lam π| ≤ Real.sqrt (c / (2 * lam)) := by
    calc
      |∑ π ∈ A, p π - ∑ π ∈ A, P.gibbsDist hC lam π|
        = |∑ π ∈ A, (p π - P.gibbsDist hC lam π)| := by rw [Finset.sum_sub_distrib]
      _ ≤ tvDistVec p (P.gibbsDist hC lam) := abs_sum_sub_le_tvDistVec heq_sum A
      _ ≤ Real.sqrt (discreteKLDiv p (P.gibbsDist hC lam) / 2) :=
        tvDistVec_le_sqrt_half_discreteKLDiv hp hq hsupp_q
      _ ≤ Real.sqrt (c / (2 * lam)) := by
        apply Real.sqrt_le_sqrt
        have hhalf : discreteKLDiv p (P.gibbsDist hC lam) / 2 ≤ (c / lam) / 2 :=
          div_le_div_of_nonneg_right hkl (by norm_num)
        rwa [div_div, mul_comm lam 2] at hhalf
  have hmax_pos : 0 < max ε (P.suboptGap hC hSub) := lt_max_of_lt_left hε
  have htail :
      ∑ π ∈ A, P.gibbsDist hC lam π ≤
        ((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
          Real.exp (-P.suboptGap hC hSub / lam)) /
          (((P.optSet hC).card : ℝ) * max ε (P.suboptGap hC hSub)) := by
    calc
      ∑ π ∈ A, P.gibbsDist hC lam π
        ≤ (∑ π, P.gibbsDist hC lam π * (P.obj π - P.optVal hC)) /
            max ε (P.suboptGap hC hSub) :=
        P.gibbs_tail_le_expected_gap_div_max hC hSub lam hε
      _ ≤ (((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
            Real.exp (-P.suboptGap hC hSub / lam)) / (P.optSet hC).card) /
            max ε (P.suboptGap hC hSub) :=
        div_le_div_of_nonneg_right (P.gibbs_expected_gap_le hC hSub hlam hlamΔ) hmax_pos.le
      _ = ((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
            Real.exp (-P.suboptGap hC hSub / lam)) /
            (((P.optSet hC).card : ℝ) * max ε (P.suboptGap hC hSub)) := by
        rw [div_div]
  have hsub_le : ∑ π ∈ A, p π - ∑ π ∈ A, P.gibbsDist hC lam π ≤ Real.sqrt (c / (2 * lam)) :=
    (le_abs_self _).trans hgap_event
  change ∑ π ∈ A, p π ≤ _
  linarith

/-- Measure-theoretic (`PMF.toMeasure.real`) form of the single-instance probabilistic performance
guarantee. -/
theorem RoutingProblem.probmodel_bound_single_toMeasure_real (P : RoutingProblem n T J K)
    (hC : P.feasibleSet.Nonempty) (hSub : (P.feasibleSet \ P.optSet hC).Nonempty)
    {p : (Fin T → Fin (n + 1)) → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet)
    {lam c ε : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hlamΔ : lam ≤ P.suboptGap hC hSub)
    (hkl : discreteKLDiv p (P.gibbsDist hC lam) ≤ c / lam) :
    hp.toPMF.toMeasure.real {π | P.optVal hC + ε ≤ P.obj π} ≤
      ((P.feasibleSet.card : ℝ) * P.suboptGap hC hSub *
        Real.exp (-P.suboptGap hC hSub / lam)) /
        (((P.optSet hC).card : ℝ) * max ε (P.suboptGap hC hSub)) +
      Real.sqrt (c / (2 * lam)) := by
  rw [toMeasure_real_setOf_eq_sum_filter hp]
  exact P.probmodel_bound_single hC hSub hp hsupp hε hlam hlamΔ hkl

/-- Probabilistic performance guarantee for a policy family satisfying `KLApproxAssumption`
(finite-sum form): for any instance `i ∈ D` with suboptimal feasible routes, any `ε > 0`, and any
`0 < lam ≤ Δ(P_i)`,
`P_{p_{θ*(λ)}}(f(π; P_i) ≥ f*(P_i) + ε) ≤ |C| Δ e^{-Δ / λ} / (|Π*| max(ε, Δ)) + √(c / (2 λ))`.
-/
theorem theorem_probmodel {ι Θ : Type*} {n T J K : ℕ}
    {inst : ι → RoutingProblem n T J K} {D : Set ι}
    {hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty}
    {policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ}
    {θStar : ℝ → Θ} {c : ℝ}
    (hKL : KLApproxAssumption inst D hC policy θStar c)
    {i : ι} (hi : i ∈ D)
    (hSub : ((inst i).feasibleSet \ (inst i).optSet (hC i hi)).Nonempty)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hlamΔ : lam ≤ (inst i).suboptGap (hC i hi) hSub) :
    ∑ π with (inst i).optVal (hC i hi) + ε ≤ (inst i).obj π, policy (θStar lam) i π ≤
      (((inst i).feasibleSet.card : ℝ) * (inst i).suboptGap (hC i hi) hSub *
        Real.exp (-(inst i).suboptGap (hC i hi) hSub / lam)) /
        ((((inst i).optSet (hC i hi)).card : ℝ) *
          max ε ((inst i).suboptGap (hC i hi) hSub)) +
      Real.sqrt (c / (2 * lam)) :=
  (inst i).probmodel_bound_single (hC i hi) hSub (hKL.isProbDist hlam hi)
    (fun _ hπ ↦ hKL.support_subset hlam hi hπ) hε hlam hlamΔ (hKL.discreteKLDiv_le hlam hi)

/-- Probabilistic performance guarantee for a policy family satisfying `KLApproxAssumption` in
`PMF.toMeasure.real` form. -/
theorem theorem_probmodel_toMeasure_real {ι Θ : Type*} {n T J K : ℕ}
    {inst : ι → RoutingProblem n T J K} {D : Set ι}
    {hC : ∀ i ∈ D, (inst i).feasibleSet.Nonempty}
    {policy : Θ → ι → (Fin T → Fin (n + 1)) → ℝ}
    {θStar : ℝ → Θ} {c : ℝ}
    (hKL : KLApproxAssumption inst D hC policy θStar c)
    {i : ι} (hi : i ∈ D)
    (hSub : ((inst i).feasibleSet \ (inst i).optSet (hC i hi)).Nonempty)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hlamΔ : lam ≤ (inst i).suboptGap (hC i hi) hSub) :
    (hKL.isProbDist hlam hi).toPMF.toMeasure.real
        {π | (inst i).optVal (hC i hi) + ε ≤ (inst i).obj π} ≤
      (((inst i).feasibleSet.card : ℝ) * (inst i).suboptGap (hC i hi) hSub *
        Real.exp (-(inst i).suboptGap (hC i hi) hSub / lam)) /
        ((((inst i).optSet (hC i hi)).card : ℝ) *
          max ε ((inst i).suboptGap (hC i hi) hSub)) +
      Real.sqrt (c / (2 * lam)) :=
  (inst i).probmodel_bound_single_toMeasure_real (hC i hi) hSub (hKL.isProbDist hlam hi)
    (fun _ hπ ↦ hKL.support_subset hlam hi hπ) hε hlam hlamΔ (hKL.discreteKLDiv_le hlam hi)

end ProbabilisticModelGuarantee

end Papers.arxiv_2505_17938

end
