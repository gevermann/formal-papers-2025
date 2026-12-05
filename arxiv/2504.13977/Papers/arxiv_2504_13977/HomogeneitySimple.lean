module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.WassersteinTransport
public import Papers.arxiv_2504_13977.HomogeneitySimpleUpper

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalProbability

/-!
# Simple-Null Homogeneity Lower Bounds and Local Minimax Theorem

Conditional lower bound, random-effects `1 / n` lower bound, $\chi^2$ critical separation lower
bound, small/medium/large-$p_0$ fixed-effects lower bounds (with reflection $p \mapsto 1 - p$),
and the local minimax theorem for simple-null homogeneity testing for Lucas Kania, Larry Wasserman,
and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`,
Section 4, Appendix G, Appendix G.2–G.3).

## Main declarations

* Conditioning and random-effects lower bound: `condObsLaw`, `condObsLaw_isProbabilityMeasure`,
  `mul_condObsLaw_real_le_iidMarginalMeasure_real`, `condObsLaw_singleton_pi_eq`,
  `conditional_lb`, `randomEffects_lowerBound`.
* $\chi^2$ lower bound corollary: `critical_sep_lb_by_chi2_prod`,
  `critical_sep_lb_by_chi2_single`, `critical_sep_lb_by_chi2`.
* Two-point constructions and fixed-effects lower bounds: `halfPoint`, `twoPointEqualMixing`,
  `twoPointSymmMixing`, `small_p0_lb`, `small_p0_lb_reflect`, `small_p0_lb_muVal`,
  `medium_p0_lb`, `medium_p0_lb_reflect`, `medium_p0_lb_muVal`, `large_p0_witness`, `large_p0_lb`,
  `large_p0_half_witness`, `large_p0_lb_half`.
* Local minimax theorem: `localMinimaxTest_rate`, `homogeneity_rate_eq_of_sqrt_le`,
  `random_effects_homogeneity_testing`.

## Source correspondence

* Section 4 (`\label{sec:homogeneity_testing}`): `\label{lemma:RandomEffectsLowerBound}`,
  `\label{lemma:RandomEffectsHomogeneityTesting}`, `\label{cor:critical_sep_lb_by_chi2}`.
* Appendix G (`\label{appx:homonegenity_testing_known_null}`): proof of
  `\label{lemma:RandomEffectsHomogeneityTesting}`.
* Appendix G.2 (`\label{sec:lower_bound_random_effects}`): `\label{conditional_lb}`,
  `\label{lemma:RandomEffectsLowerBound}`.
* Appendix G.3 (`\label{sec:homogeneity_lowerbounds}`): `\label{lemma:small_p0_lb}`,
  `\label{lemma:medium_p0_lb}`, `\label{lemma:large_p0_lb}`.

## Formalization notes

* `\label{lemma:RandomEffectsLowerBound}` (lines 1473–1479): proof writes the union
  `\bigcup_{i=1}^n {p_i = p_0}` in place of the intersection `\bigcap_{i=1}^n {p_i = p_0}`,
  omits `/ n` in `(1 - C_\alpha)^n`, and claims `(1 - C_\alpha / n)^n - \alpha > \beta` (which
  is equality at `n = 1`); using `c = C_\alpha / 2` yields `(1 - c / n)^n - \alpha > \beta` for
  all `n ≥ 1`.
* `\label{cor:critical_sep_lb_by_chi2}` (line 512): single-draw bound uses `chiSqDiv < log(1 +
  4 C_\alpha^2) / n` (aligned with `chi2bound` argument order `(P_{\pi_1}, P_{\pi_0})`).
* `\label{lemma:medium_p0_lb}` (line 1522): squared centered even moments give coefficient `1`
  rather than `1 / 4` in front of `\binom{t}{m} a^m`; the bound `\lesssim t^2 p_0^2` still holds.
* `\label{lemma:RandomEffectsHomogeneityTesting}` (lines 498–508): requires `2 ≤ t` and repairs
  `\max(1/n, \mu_{p_0}, ...)` in `(eq:small_t_rates)` (line 503) to `\max(1/n, \min(\mu_{p_0},
  \mu_{p_0}^{1/2} / (t^{1/2} n^{1/4})))`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Conditional Observation Law and Random-Effects `1 / n` Lower Bound -/

section RandomEffectsLowerBound

private lemma measurable_fstProj (n : ℕ) :
    Measurable (fun z : Fin n → unitInterval × ℕ ↦ fun i : Fin n ↦ (z i).1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_sndProj (n : ℕ) :
    Measurable (fun z : Fin n → unitInterval × ℕ ↦ fun i : Fin n ↦ (z i).2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)

private lemma two_mem_localCriticalSeparation_set {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (π₀ : MixingDist) : (2 : ℝ) ∈ {ε : ℝ | localMinimaxRisk n t α π₀ ε ≤ β} := by
  change localMinimaxRisk n t α π₀ 2 ≤ β
  calc localMinimaxRisk n t α π₀ 2
      ≤ testRisk n t (fun _ ↦ false) π₀ 2 := localMinimaxRisk_le_testRisk (validTest_false _ hα)
    _ = 0 := testRisk_eq_zero_of_one_lt n t _ π₀ one_lt_two
    _ ≤ β := hβ

private theorem localCriticalSeparation_nonneg {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α + β < 1) (π₀ : MixingDist) :
    0 ≤ localCriticalSeparation n t α β π₀ := by
  rw [localCriticalSeparation_def]
  by_cases hne : {ε : ℝ | localMinimaxRisk n t α π₀ ε ≤ β}.Nonempty
  · exact le_csInf hne fun _ hε ↦ (zero_lt_of_localMinimaxRisk_le hα hαβ hε).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Conditional observation law `P_π^n(X ∈ · | p ∈ A)` given a latent parameter event `A`. -/
def condObsLaw (n t : ℕ) (π : MixingDist) (A : Set (Fin n → unitInterval)) :
    Measure (Fin n → ℕ) :=
  ((binomialJointMeasure n t π)[|
      (fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1) ⁻¹' A]).map
    (fun z i ↦ (z i).2)

/-- Unfolding lemma for `condObsLaw`. -/
theorem condObsLaw_def (n t : ℕ) (π : MixingDist) (A : Set (Fin n → unitInterval)) :
    condObsLaw n t π A =
      ((binomialJointMeasure n t π)[|
          (fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1) ⁻¹' A]).map
        (fun z i ↦ (z i).2) := rfl

private lemma joint_preimage_fst_measure (n t : ℕ) (π : MixingDist)
    {A : Set (Fin n → unitInterval)} (hA : MeasurableSet A) :
    binomialJointMeasure n t π ((fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1) ⁻¹' A) =
      (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) A := by
  rw [← binomialJointMeasure_map_fst n t π,
    Measure.map_apply (measurable_fstProj n) hA]

/-- Whenever `(π^n) A ≠ 0`, the conditional observation law `condObsLaw n t π A` is a
probability measure. -/
theorem condObsLaw_isProbabilityMeasure (n t : ℕ) (π : MixingDist)
    {A : Set (Fin n → unitInterval)} (hA : MeasurableSet A)
    (hA_ne : (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) A ≠ 0) :
    IsProbabilityMeasure (condObsLaw n t π A) := by
  have hJ_ne : binomialJointMeasure n t π
      ((fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1) ⁻¹' A) ≠ 0 := by
    rwa [joint_preimage_fst_measure n t π hA]
  have hprob : IsProbabilityMeasure
      ((binomialJointMeasure n t π)[|
        (fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1) ⁻¹' A]) :=
    cond_isProbabilityMeasure hJ_ne
  rw [condObsLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sndProj n).aemeasurable).mpr
    hprob

/-- Law of total probability lower bound: `(π^n).real A * (condObsLaw n t π A).real B ≤
(iidMarginalMeasure n t π).real B`. -/
theorem mul_condObsLaw_real_le_iidMarginalMeasure_real (n t : ℕ) (π : MixingDist)
    {A : Set (Fin n → unitInterval)} (hA : MeasurableSet A)
    (hA_ne : (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) A ≠ 0)
    (B : Set (Fin n → ℕ)) :
    (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real A * (condObsLaw n t π A).real B ≤
      (iidMarginalMeasure n t π).real B := by
  let fst := fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1
  let J := binomialJointMeasure n t π
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have hfst_A : MeasurableSet (fst ⁻¹' A) := (measurable_fstProj n) hA
  have hJA : J (fst ⁻¹' A) = μn A := joint_preimage_fst_measure n t π hA
  have hJ_ne : J (fst ⁻¹' A) ≠ 0 := hJA ▸ hA_ne
  have hprod : μn A * condObsLaw n t π A B ≤ iidMarginalMeasure n t π B := by
    rw [condObsLaw_def, Measure.map_apply (measurable_sndProj n) hB,
      cond_apply hfst_A, ← hJA, ← mul_assoc, ENNReal.mul_inv_cancel hJ_ne (measure_ne_top J _),
      one_mul, ← binomialJointMeasure_map_snd n t π,
      Measure.map_apply (measurable_sndProj n) hB]
    exact measure_mono Set.inter_subset_right
  calc μn.real A * (condObsLaw n t π A).real B
      = (μn A * condObsLaw n t π A B).toReal := by
          simp [Measure.real, ENNReal.toReal_mul]
    _ ≤ (iidMarginalMeasure n t π B).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
    _ = (iidMarginalMeasure n t π).real B := rfl

/-- Conditioning on the constant-parameter event `{p | ∀ i, p i = p₀}` recovers the point-mass
i.i.d. binomial law `iidMarginalMeasure n t (diracMixing p₀)`. -/
theorem condObsLaw_singleton_pi_eq (n t : ℕ) (π : MixingDist) (p₀ : unitInterval)
    (hA_ne : (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval))
      {p | ∀ i : Fin n, p i = p₀} ≠ 0) :
    condObsLaw n t π {p | ∀ i : Fin n, p i = p₀} =
      iidMarginalMeasure n t (diracMixing p₀) := by
  let A : Set (Fin n → unitInterval) := {p | ∀ i : Fin n, p i = p₀}
  have hA_eq : A = Set.univ.pi fun _ : Fin n ↦ {p₀} := by ext p; simp [A]
  have hA : MeasurableSet A := hA_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton p₀
  have hμA : (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) A =
      ((π : Measure unitInterval) {p₀}) ^ n := by
    rw [hA_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hπ_ne : ((π : Measure unitInterval) {p₀}) ^ n ≠ 0 := hμA ▸ hA_ne
  refine Measure.ext_of_singleton fun x ↦ ?_
  let fst := fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).1
  let snd := fun z : Fin n → unitInterval × ℕ ↦ fun i ↦ (z i).2
  have hfst_A : MeasurableSet (fst ⁻¹' A) := (measurable_fstProj n) hA
  have hJA : binomialJointMeasure n t π (fst ⁻¹' A) = ((π : Measure unitInterval) {p₀}) ^ n := by
    rw [joint_preimage_fst_measure n t π hA, hμA]
  have hinter : fst ⁻¹' A ∩ snd ⁻¹' {x} = Set.univ.pi fun i : Fin n ↦ {(p₀, x i)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left, Prod.ext_iff, A, fst, snd, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hpair (k : ℕ) : binomialPairMeasure t π {(p₀, k)} =
      (π : Measure unitInterval) {p₀} * binomialKernel t p₀ {k} := by
    rw [binomialPairMeasure_def, Measure.compProd_apply (measurableSet_singleton (p₀, k))]
    have hpre (q : unitInterval) :
        binomialKernel t q (Prod.mk q ⁻¹' {(p₀, k)}) =
          ({p₀} : Set unitInterval).indicator (fun _ ↦ binomialKernel t p₀ {k}) q := by
      by_cases hq : q = p₀
      · subst hq; simp [Set.preimage]
      · have hemp : Prod.mk q ⁻¹' {(p₀, k)} = ∅ := by ext m; simp [hq]
        simp [hemp, hq]
    simp_rw [hpre]
    rw [lintegral_indicator_const (measurableSet_singleton p₀), mul_comm]
  have hJ_inter : binomialJointMeasure n t π (fst ⁻¹' A ∩ snd ⁻¹' {x}) =
      ((π : Measure unitInterval) {p₀}) ^ n * ∏ i : Fin n, binomialKernel t p₀ {x i} := by
    rw [hinter, binomialJointMeasure_def, Measure.pi_pi]
    simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_rhs : iidMarginalMeasure n t (diracMixing p₀) {x} =
      ∏ i : Fin n, binomialKernel t p₀ {x i} := by
    rw [iidMarginalMeasure_def, Measure.pi_singleton]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [marginalMeasure_dirac, binomialKernel_apply]
  rw [condObsLaw_def, Measure.map_apply (measurable_sndProj n) (measurableSet_singleton x),
    cond_apply hfst_A, hJA, hJ_inter, ← mul_assoc,
    ENNReal.inv_mul_cancel hπ_ne (hμA ▸ measure_ne_top _ _), one_mul, hprod_rhs]

/-- Conditional minimax risk lower bound (`\label{conditional_lb}`, lines 1452–1469):
for any measurable latent event `A : Set (Fin n → unitInterval)` satisfying `(π₁^n) A ≤ (π₀^n) A`
with both probabilities nonzero and `ε ≤ w1Dist π₁ π₀`,
`(π₁^n).real A - (π₀^n).real A * probTvDist (condObsLaw n t π₀ A) (condObsLaw n t π₁ A) - α ≤
  localMinimaxRisk n t α π₀ ε`. -/
theorem conditional_lb {n t : ℕ} {α : ℝ} (hα : 0 ≤ α) {π₀ π₁ : MixingDist}
    {A : Set (Fin n → unitInterval)} (hA : MeasurableSet A)
    (hA_le : (Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)) A ≤
      (Measure.pi fun _ : Fin n ↦ (π₀ : Measure unitInterval)) A)
    (hA₀ : (Measure.pi fun _ : Fin n ↦ (π₀ : Measure unitInterval)) A ≠ 0)
    (hA₁ : (Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)) A ≠ 0)
    {ε : ℝ} (hε : ε ≤ w1Dist π₁ π₀) :
    (Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)).real A -
      (Measure.pi fun _ : Fin n ↦ (π₀ : Measure unitInterval)).real A *
        probTvDist (condObsLaw n t π₀ A) (condObsLaw n t π₁ A) - α ≤
      localMinimaxRisk n t α π₀ ε := by
  let μ₀n := Measure.pi fun _ : Fin n ↦ (π₀ : Measure unitInterval)
  let μ₁n := Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)
  let P₀ := condObsLaw n t π₀ A
  let P₁ := condObsLaw n t π₁ A
  have hP₀ := condObsLaw_isProbabilityMeasure n t π₀ hA hA₀
  have hP₁ := condObsLaw_isProbabilityMeasure n t π₁ hA hA₁
  have hA_real_le : μ₁n.real A ≤ μ₀n.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) hA_le
  have hA₁_nn : 0 ≤ μ₁n.real A := measureReal_nonneg
  refine le_csInf
    ⟨testRisk n t (fun _ ↦ false) π₀ ε, (fun _ ↦ false), validTest_false _ hα, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  let B₁ : Set (Fin n → ℕ) := {x | ψ x = true}
  let B₀ : Set (Fin n → ℕ) := {x | ψ x = false}
  have hB₁_m : MeasurableSet B₁ := B₁.to_countable.measurableSet
  have hB₀_m : MeasurableSet B₀ := B₀.to_countable.measurableSet
  have hB_compl : B₀ = B₁ᶜ := by ext x; cases ψ x <;> simp [B₀, B₁]
  have hP₀_sum : P₀.real B₁ = 1 - P₀.real B₀ := by
    rw [hB_compl, probReal_compl_eq_one_sub hB₁_m]; ring
  have hI₀ : μ₀n.real A * P₀.real B₁ ≤ (iidMarginalMeasure n t π₀).real B₁ :=
    mul_condObsLaw_real_le_iidMarginalMeasure_real n t π₀ hA hA₀ B₁
  have hI₁ : μ₁n.real A * P₁.real B₀ ≤ (iidMarginalMeasure n t π₁).real B₀ :=
    mul_condObsLaw_real_le_iidMarginalMeasure_real n t π₁ hA hA₁ B₀
  have htype1 : (iidMarginalMeasure n t π₀).real B₁ ≤ α := hψ π₀ (Set.mem_singleton π₀)
  have htype2 : (iidMarginalMeasure n t π₁).real B₀ ≤ testRisk n t ψ π₀ ε :=
    le_csSup (bddAbove_testRisk_set n t ψ π₀ ε) ⟨π₁, hε, rfl⟩
  have htv : P₀.real B₀ - P₁.real B₀ ≤ probTvDist P₀ P₁ :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P₀ P₁ hB₀_m)
  have hmono_A : μ₁n.real A * P₀.real B₁ ≤ μ₀n.real A * P₀.real B₁ :=
    mul_le_mul_of_nonneg_right hA_real_le measureReal_nonneg
  have htv_mul : μ₁n.real A * (P₀.real B₀ - P₁.real B₀) ≤ μ₀n.real A * probTvDist P₀ P₁ :=
    (mul_le_mul_of_nonneg_left htv hA₁_nn).trans
      (mul_le_mul_of_nonneg_right hA_real_le (probTvDist_nonneg P₀ P₁))
  have h1 : μ₁n.real A * (1 - P₀.real B₀) = μ₁n.real A * P₀.real B₁ := by rw [hP₀_sum]
  have hcomb : μ₁n.real A - μ₀n.real A * probTvDist P₀ P₁ ≤
      μ₀n.real A * P₀.real B₁ + μ₁n.real A * P₁.real B₀ := by
    linarith only [h1, hmono_A, htv_mul]
  linarith only [hcomb, hI₀, hI₁, htype1, htype2]

/-- Random-effects `1 / n` local critical separation lower bound
(`\label{lemma:RandomEffectsLowerBound}`, lines 465–467 & 1471–1481). -/
theorem randomEffects_lowerBound {n t : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) (p₀ : unitInterval) :
    ((1 - (α + β)) / 4) / (n : ℝ) ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let C_α : ℝ := 1 - (α + β)
  have hC_pos : 0 < C_α := sub_pos.mpr hαβ
  have hC_le1 : C_α ≤ 1 := by dsimp only [C_α]; linarith
  let c : ℝ := C_α / 2
  let η : ℝ := c / (n : ℝ)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc_le : c ≤ 1 / 2 := by dsimp only [c, C_α]; linarith
    exact (div_le_self (by positivity : 0 ≤ c) hn1).trans hc_le
  let q : unitInterval := if (p₀ : ℝ) ≤ 1 / 2 then 1 else 0
  have hq_dist : 1 / 2 ≤ |(q : ℝ) - (p₀ : ℝ)| := by
    by_cases hp : (p₀ : ℝ) ≤ 1 / 2
    · simp only [q, hp, ↓reduceIte, Set.Icc.coe_one]
      rw [abs_of_nonneg (sub_nonneg.mpr p₀.2.2)]; linarith
    · simp only [q, hp, ↓reduceIte, Set.Icc.coe_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg p₀.2.1]; linarith
  have hqp_ne : q ≠ p₀ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hq_dist
    linarith
  let π₁ : MixingDist :=
    ⟨ENNReal.ofReal (1 - η) • Measure.dirac p₀ + ENNReal.ofReal η • Measure.dirac q, ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hη_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  have hw1 : ((1 - (α + β)) / 4) / (n : ℝ) ≤ w1Dist π₁ (diracMixing p₀) := by
    have hint1 : Integrable (fun p : unitInterval ↦ |(p : ℝ) - (p₀ : ℝ)|)
        (ENNReal.ofReal (1 - η) • Measure.dirac p₀) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun p : unitInterval ↦ |(p : ℝ) - (p₀ : ℝ)|)
        (ENNReal.ofReal η • Measure.dirac q) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hw_eq : w1Dist π₁ (diracMixing p₀) = η * |(q : ℝ) - (p₀ : ℝ)| := by
      rw [w1Dist_dirac_eq]
      change ∫ p : unitInterval, |(p : ℝ) - (p₀ : ℝ)|
          ∂(ENNReal.ofReal (1 - η) • Measure.dirac p₀ + ENNReal.ofReal η • Measure.dirac q) = _
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, sub_self, abs_zero, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add, ENNReal.toReal_ofReal hη_pos.le]
    rw [hw_eq]
    calc ((1 - (α + β)) / 4) / (n : ℝ)
        = η * (1 / 2) := by dsimp [η, c, C_α]; ring
      _ ≤ η * |(q : ℝ) - (p₀ : ℝ)| := mul_le_mul_of_nonneg_left hq_dist hη_pos.le
  let A : Set (Fin n → unitInterval) := {p | ∀ i : Fin n, p i = p₀}
  have hA_eq : A = Set.univ.pi fun _ : Fin n ↦ {p₀} := by ext p; simp [A]
  have hA : MeasurableSet A := hA_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton p₀
  let μ₀n := Measure.pi fun _ : Fin n ↦ ((diracMixing p₀ : MixingDist) : Measure unitInterval)
  let μ₁n := Measure.pi fun _ : Fin n ↦ (π₁ : Measure unitInterval)
  have hπ₁_p₀ : (π₁ : Measure unitInterval) {p₀} = ENNReal.ofReal (1 - η) := by
    change (ENNReal.ofReal (1 - η) • Measure.dirac p₀ +
      ENNReal.ofReal η • Measure.dirac q) {p₀} = _
    simp [Measure.dirac_apply' _ (measurableSet_singleton p₀), hqp_ne]
  have hμ₀_A : μ₀n A = 1 := by
    rw [hA_eq, Measure.pi_pi]
    simp [diracMixing_coe]
  have hμ₁_A : μ₁n A = ENNReal.ofReal ((1 - η) ^ n) := by
    rw [hA_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hπ₁_p₀,
      ENNReal.ofReal_pow (by linarith)]
  have hA_le : μ₁n A ≤ μ₀n A := by
    rw [hμ₀_A, hμ₁_A, ENNReal.ofReal_le_one]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hA₀_ne : μ₀n A ≠ 0 := by rw [hμ₀_A]; exact one_ne_zero
  have hA₁_ne : μ₁n A ≠ 0 := by
    rw [hμ₁_A, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (by linarith) n
  have hcond₀ := condObsLaw_singleton_pi_eq n t (diracMixing p₀) p₀ hA₀_ne
  have hcond₁ := condObsLaw_singleton_pi_eq n t π₁ p₀ hA₁_ne
  have hrisk_gt : β < localMinimaxRisk n t α (diracMixing p₀) (((1 - (α + β)) / 4) / (n : ℝ)) := by
    have hclb := conditional_lb (n := n) (t := t) hα hA hA_le hA₀_ne hA₁_ne hw1
    change μ₁n.real A - μ₀n.real A *
        probTvDist (condObsLaw n t (diracMixing p₀) A) (condObsLaw n t π₁ A) - α ≤ _ at hclb
    rw [hcond₀, hcond₁, probTvDist_self, mul_zero, sub_zero] at hclb
    have hreal_A : μ₁n.real A = (1 - η) ^ n := by
      rw [Measure.real, hμ₁_A, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
    have hbern : 1 - c ≤ (1 - η) ^ n := by
      have h1 : 1 + (n : ℝ) * (-η) ≤ (1 + -η) ^ n := one_add_mul_le_pow (by linarith) n
      have hmul : (n : ℝ) * (-η) = -c := by dsimp only [η]; field_simp [hn_pos.ne']
      rw [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact h1
    have hlow : β + c ≤ (1 - η) ^ n - α := by dsimp only [c, C_α] at *; linarith
    have hc_pos : 0 < c := by dsimp only [c]; exact half_pos hC_pos
    linarith only [hclb, hreal_A, hlow, hc_pos]
  refine le_csInf ⟨2, two_mem_localCriticalSeparation_set hα hβ (diracMixing p₀)⟩ fun ε hε ↦ ?_
  change localMinimaxRisk n t α (diracMixing p₀) ε ≤ β at hε
  by_contra hlt
  push Not at hlt
  have hmono : localMinimaxRisk n t α (diracMixing p₀) (((1 - (α + β)) / 4) / (n : ℝ)) ≤
      localMinimaxRisk n t α (diracMixing p₀) ε := by
    refine le_csInf ⟨_, (fun _ ↦ false), validTest_false _ hα, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (localMinimaxRisk_le_testRisk hψ).trans
      (testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦
        le_csSup (bddAbove_testRisk_set _ _ _ _ _) ⟨π, hlt.le.trans hπ, rfl⟩)
  linarith

end RandomEffectsLowerBound

/-! ### $\chi^2$ Lower Bound Corollary (`cor:critical_sep_lb_by_chi2`) -/

section ChiSqLowerBoundCorollary

private lemma probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_prod {n t : ℕ} {α β : ℝ}
    (hαβ : α + β < 1) {π₀ π₁ : MixingDist}
    (hχfin : chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀) ≠ ∞)
    (hχlt : (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal <
      4 * (1 - (α + β)) ^ 2) :
    probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) < 1 - (α + β) := by
  have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt
      (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal <
      1 - (α + β) := by
    have hlt := Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hχlt
    have hrhs : Real.sqrt (4 * (1 - (α + β)) ^ 2) = 2 * (1 - (α + β)) := by
      rw [show 4 * (1 - (α + β)) ^ 2 = (2 * (1 - (α + β))) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    linarith
  rw [probTvDist_comm]
  exact (probTvDist_le_half_sqrt_chiSqDiv hχfin).trans_lt hsqrt

private lemma probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_single {n t : ℕ} {α β : ℝ}
    (hαβ : α + β < 1) {π₀ π₁ : MixingDist}
    (hχfin : chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞)
    (hχlt : (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal <
      Real.log (1 + 4 * (1 - (α + β)) ^ 2) / (n : ℝ)) :
    probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) < 1 - (α + β) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero] at hχlt
    exact absurd ENNReal.toReal_nonneg (not_le.mpr hχlt)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨hfin_n, hadd_n⟩ := chiSqDiv_iidMarginalMeasure_add_one (n := n) hχfin
  have h1_lt : 1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal ≤
      Real.exp (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal := by
    linarith [Real.add_one_le_exp
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal]
  have hpow : (1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n <
      1 + 4 * (1 - (α + β)) ^ 2 := by
    calc (1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n
        ≤ (Real.exp (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n :=
          pow_le_pow_left₀ (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv
            (marginalMeasure t π₁) (marginalMeasure t π₀))]) h1_lt n
      _ = Real.exp ((n : ℝ) *
            (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) :=
          (Real.exp_nat_mul _ n).symm
      _ < Real.exp (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) :=
          Real.exp_lt_exp.mpr ((lt_div_iff₀' hn_pos).mp hχlt)
      _ = 1 + 4 * (1 - (α + β)) ^ 2 := Real.exp_log (by positivity)
  have hχn_lt : (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal <
      4 * (1 - (α + β)) ^ 2 := by
    rw [add_comm 1 _] at hpow
    linarith only [hpow, hadd_n]
  exact probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_prod hαβ hfin_n hχn_lt

/-- Product-law $\chi^2$ critical separation lower bound (`\label{cor:critical_sep_lb_by_chi2}`,
product form, aligned with `chi2bound`): if
`chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t (diracMixing p₀)) ≠ ∞` and
`.toReal < 4 * (1 - (α + β)) ^ 2`, then
`w1Dist π₁ (diracMixing p₀) ≤ localCriticalSeparation n t α β (diracMixing p₀)`. -/
theorem critical_sep_lb_by_chi2_prod {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) {p₀ : unitInterval} {π₁ : MixingDist}
    (hχfin : chiSqDiv (iidMarginalMeasure n t π₁)
      (iidMarginalMeasure n t (diracMixing p₀)) ≠ ∞)
    (hχlt : (chiSqDiv (iidMarginalMeasure n t π₁)
      (iidMarginalMeasure n t (diracMixing p₀))).toReal < 4 * (1 - (α + β)) ^ 2) :
    w1Dist π₁ (diracMixing p₀) ≤ localCriticalSeparation n t α β (diracMixing p₀) :=
  lecam_lb_prod hα hβ (probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_prod hαβ hχfin hχlt)

/-- Single-draw $\chi^2$ critical separation lower bound (`\label{cor:critical_sep_lb_by_chi2}`,
single-draw form): if
`chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀)) ≠ ∞` and
`.toReal < Real.log (1 + 4 * (1 - (α + β)) ^ 2) / n`, then
`w1Dist π₁ (diracMixing p₀) ≤ localCriticalSeparation n t α β (diracMixing p₀)`. -/
theorem critical_sep_lb_by_chi2_single {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) {p₀ : unitInterval} {π₁ : MixingDist}
    (hχfin : chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀)) ≠ ∞)
    (hχlt : (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀))).toReal <
      Real.log (1 + 4 * (1 - (α + β)) ^ 2) / (n : ℝ)) :
    w1Dist π₁ (diracMixing p₀) ≤ localCriticalSeparation n t α β (diracMixing p₀) :=
  lecam_lb_prod hα hβ (probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_single hαβ hχfin hχlt)

/-- Combined $\chi^2$ lower bound (`\label{cor:critical_sep_lb_by_chi2}`, line 512):
controls `localCriticalSeparation` whenever either the `n`-product or single-draw $\chi^2$
divergence against `diracMixing p₀` is below the corresponding threshold. -/
theorem critical_sep_lb_by_chi2 {n t : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) {p₀ : unitInterval} {π₁ : MixingDist}
    (hχ : (chiSqDiv (iidMarginalMeasure n t π₁)
        (iidMarginalMeasure n t (diracMixing p₀)) ≠ ∞ ∧
      (chiSqDiv (iidMarginalMeasure n t π₁)
        (iidMarginalMeasure n t (diracMixing p₀))).toReal < 4 * (1 - (α + β)) ^ 2) ∨
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀)) ≠ ∞ ∧
        (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀))).toReal <
          Real.log (1 + 4 * (1 - (α + β)) ^ 2) / (n : ℝ))) :
    w1Dist π₁ (diracMixing p₀) ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
  rcases hχ with ⟨hfin, hlt⟩ | ⟨hfin, hlt⟩
  · exact critical_sep_lb_by_chi2_prod hα hβ hαβ hfin hlt
  · exact critical_sep_lb_by_chi2_single hα hβ hαβ hfin hlt

end ChiSqLowerBoundCorollary

/-! ### Two-Point Mixing Distributions and Fixed-Effects Lower Bounds -/

section TwoPointMixings

/-- Midpoint `1 / 2` in `unitInterval`. -/
def halfPoint : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Unfolding lemma for `halfPoint`. -/
theorem halfPoint_def : halfPoint = ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Real coercion of `halfPoint`. -/
@[simp, grind =]
theorem halfPoint_coe : (halfPoint : ℝ) = 1 / 2 := rfl

/-- Bernoulli variance factor at `halfPoint` equals `1 / 4`. -/
theorem muVal_halfPoint : muVal (halfPoint : ℝ) = 1 / 4 := by
  norm_num [muVal_apply]

/-- `halfPoint` is fixed by `reflectUnit`. -/
theorem reflectUnit_halfPoint : reflectUnit halfPoint = halfPoint := by
  ext; simp; norm_num

/-- Equal-weight two-point mixing distribution `(1 / 2) δ_a + (1 / 2) δ_b` on `[0, 1]`. -/
def twoPointEqualMixing (a b : unitInterval) : MixingDist :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]⟩⟩

/-- Unfolding lemma for `twoPointEqualMixing`. -/
theorem twoPointEqualMixing_def (a b : unitInterval) :
    twoPointEqualMixing a b =
      ⟨ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b, ⟨by
        simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]⟩⟩ := rfl

/-- Underlying measure of `twoPointEqualMixing a b`. -/
@[simp, grind =]
theorem twoPointEqualMixing_coe (a b : unitInterval) :
    (twoPointEqualMixing a b : Measure unitInterval) =
      ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b := rfl

/-- Expectation of `f : unitInterval → ℝ` under `twoPointEqualMixing a b`. -/
theorem integral_twoPointEqualMixing (a b : unitInterval) (f : unitInterval → ℝ) :
    ∫ q, f q ∂(twoPointEqualMixing a b : Measure unitInterval) = (f a + f b) / 2 := by
  have hint₁ : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointEqualMixing_coe, integral_add_measure hint₁ hint₂, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]
  ring

/-- Centered moment of `twoPointEqualMixing a b` around `p₀`. -/
theorem centeredMoment_twoPointEqualMixing (a b : unitInterval) (p₀ : ℝ) (m : ℕ) :
    centeredMoment (twoPointEqualMixing a b) p₀ m =
      (((a : ℝ) - p₀) ^ m + ((b : ℝ) - p₀) ^ m) / 2 := by
  rw [centeredMoment_def, integral_twoPointEqualMixing]

/-- `W_1` distance between `twoPointEqualMixing a b` and `diracMixing p₀`. -/
theorem w1Dist_twoPointEqualMixing_dirac (a b p₀ : unitInterval) :
    w1Dist (twoPointEqualMixing a b) (diracMixing p₀) =
      (|(a : ℝ) - (p₀ : ℝ)| + |(b : ℝ) - (p₀ : ℝ)|) / 2 := by
  rw [w1Dist_dirac_eq, integral_twoPointEqualMixing]

/-- Symmetric two-point mixing distribution `(1 / 2) (δ_{p₀ + ε} + δ_{p₀ - ε})` on `[0, 1]`. -/
def twoPointSymmMixing (p₀ : unitInterval) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ (p₀ : ℝ) - ε) (h1 : (p₀ : ℝ) + ε ≤ 1) : MixingDist :=
  twoPointEqualMixing
    ⟨(p₀ : ℝ) + ε, add_nonneg p₀.2.1 hε, h1⟩
    ⟨(p₀ : ℝ) - ε, h0, by linarith [p₀.2.2, hε]⟩

/-- Unfolding lemma for `twoPointSymmMixing`. -/
theorem twoPointSymmMixing_def (p₀ : unitInterval) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ (p₀ : ℝ) - ε) (h1 : (p₀ : ℝ) + ε ≤ 1) :
    twoPointSymmMixing p₀ hε h0 h1 =
      twoPointEqualMixing
        ⟨(p₀ : ℝ) + ε, add_nonneg p₀.2.1 hε, h1⟩
        ⟨(p₀ : ℝ) - ε, h0, by linarith [p₀.2.2, hε]⟩ := rfl

/-- Centered moment of `twoPointSymmMixing p₀` around `p₀`. -/
theorem centeredMoment_twoPointSymmMixing (p₀ : unitInterval) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ (p₀ : ℝ) - ε) (h1 : (p₀ : ℝ) + ε ≤ 1) (m : ℕ) :
    centeredMoment (twoPointSymmMixing p₀ hε h0 h1) (p₀ : ℝ) m =
      (ε ^ m + (-ε) ^ m) / 2 := by
  rw [twoPointSymmMixing_def, centeredMoment_twoPointEqualMixing]
  simp only [add_sub_cancel_left, sub_sub_cancel_left]

/-- `W_1` distance from `twoPointSymmMixing p₀` to `diracMixing p₀` equals `ε`. -/
theorem w1Dist_twoPointSymmMixing_dirac (p₀ : unitInterval) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ (p₀ : ℝ) - ε) (h1 : (p₀ : ℝ) + ε ≤ 1) :
    w1Dist (twoPointSymmMixing p₀ hε h0 h1) (diracMixing p₀) = ε := by
  rw [twoPointSymmMixing_def, w1Dist_twoPointEqualMixing_dirac]
  simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_nonneg hε]
  ring

/-- `W_1` distance from `twoPointSymmMixing p₀` to `pointMassSet` equals `ε`. -/
theorem w1DistToSet_twoPointSymmMixing_pointMassSet (p₀ : unitInterval) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : 0 ≤ (p₀ : ℝ) - ε) (h1 : (p₀ : ℝ) + ε ≤ 1) :
    w1DistToSet (twoPointSymmMixing p₀ hε h0 h1) pointMassSet = ε := by
  refine le_antisymm
    ((w1DistToSet_pointMassSet_le _ p₀).trans_eq (w1Dist_twoPointSymmMixing_dirac p₀ hε h0 h1)) ?_
  rw [w1DistToSet_def]
  refine le_csInf ⟨ε, diracMixing p₀, mem_pointMassSet_dirac p₀,
    (w1Dist_twoPointSymmMixing_dirac p₀ hε h0 h1).symm⟩ ?_
  rintro _ ⟨π, ⟨q, rfl⟩, rfl⟩
  rw [twoPointSymmMixing_def, w1Dist_twoPointEqualMixing_dirac]
  have htri : 2 * ε ≤ |((p₀ : ℝ) + ε) - (q : ℝ)| + |((p₀ : ℝ) - ε) - (q : ℝ)| := by
    have h2 : 2 * ε = |(((p₀ : ℝ) + ε) - (q : ℝ)) + ((q : ℝ) - ((p₀ : ℝ) - ε))| := by
      rw [show ((p₀ : ℝ) + ε - (q : ℝ)) + ((q : ℝ) - ((p₀ : ℝ) - ε)) = 2 * ε by ring,
        abs_of_nonneg (by linarith)]
    rw [h2, ← abs_neg (((p₀ : ℝ) - ε) - (q : ℝ)),
      show -(((p₀ : ℝ) - ε) - (q : ℝ)) = (q : ℝ) - ((p₀ : ℝ) - ε) by ring]
    exact abs_add_le _ _
  linarith

end TwoPointMixings

section FixedEffectsLowerBounds

private lemma probTvDist_marginalMeasure_dirac_zero (t : ℕ) (p : unitInterval) :
    probTvDist (marginalMeasure t (diracMixing p)) (marginalMeasure t (diracMixing 0)) ≤
      (t : ℝ) * (p : ℝ) := by
  rw [probTvDist_marginalMeasure_eq_half_sum]
  have h0_zero : expectedFingerprint t (diracMixing 0) 0 = 1 := by
    simp [expectedFingerprint_dirac, bernsteinBasis_apply]
  have h0_succ (j : ℕ) (hj : 1 ≤ j) : expectedFingerprint t (diracMixing 0) j = 0 := by
    simp only [expectedFingerprint_dirac, bernsteinBasis_apply, Set.Icc.coe_zero]
    rw [zero_pow (by omega), mul_zero, zero_mul]
  have hIic : Finset.Iic t = insert 0 (Finset.Icc 1 t) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 t := by simp
  have hsum_all := sum_expectedFingerprint_Iic t (diracMixing p)
  rw [hIic, Finset.sum_insert h0_not] at hsum_all
  have hp_zero : expectedFingerprint t (diracMixing p) 0 = (1 - (p : ℝ)) ^ t := by
    simp [expectedFingerprint_dirac, bernsteinBasis_apply]
  have hp_le1 : expectedFingerprint t (diracMixing p) 0 ≤ 1 := by
    rw [hp_zero]; exact pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)
  have hsum_tail : ∑ j ∈ Finset.Icc 1 t, expectedFingerprint t (diracMixing p) j =
      1 - (1 - (p : ℝ)) ^ t := by
    linarith [hsum_all, hp_zero]
  have hsum_abs : ∑ j ∈ Finset.Iic t,
      |expectedFingerprint t (diracMixing p) j - expectedFingerprint t (diracMixing 0) j| =
      2 * (1 - (1 - (p : ℝ)) ^ t) := by
    rw [hIic, Finset.sum_insert h0_not, h0_zero, hp_zero,
      abs_of_nonpos (sub_nonpos.mpr (by rw [← hp_zero]; exact hp_le1)), neg_sub]
    have htail : ∑ j ∈ Finset.Icc 1 t,
        |expectedFingerprint t (diracMixing p) j - expectedFingerprint t (diracMixing 0) j| =
        ∑ j ∈ Finset.Icc 1 t, expectedFingerprint t (diracMixing p) j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [h0_succ j (Finset.mem_Icc.mp hj).1, sub_zero,
          abs_of_nonneg (expectedFingerprint_nonneg t (diracMixing p) j)]
    rw [htail, hsum_tail]; ring
  rw [hsum_abs, show (1 / 2 : ℝ) * (2 * (1 - (1 - (p : ℝ)) ^ t)) = 1 - (1 - (p : ℝ)) ^ t by ring]
  have hbern := one_add_mul_le_pow (by linarith [p.2.2] : (-2 : ℝ) ≤ -(p : ℝ)) t
  linarith [show (1 + -(p : ℝ)) ^ t = (1 - (p : ℝ)) ^ t by ring]

/-- Small-`p₀` fixed-effects lower bound (`\label{lemma:small_p0_lb}`, lines 1487–1502):
when `p₀ ≤ ((1 - (α + β)) / 8) / (t * n)` (`1 ≤ n, 1 ≤ t`),
`((1 - (α + β)) / 8) / (t * n) ≤ localCriticalSeparation n t α β (diracMixing p₀)`. -/
theorem small_p0_lb {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) ≤ ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ))) :
    ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ)) ≤
      localCriticalSeparation n t α β (diracMixing p₀) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have htn_ge1 : (1 : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  let C : ℝ := 1 - (α + β)
  have hC_pos : 0 < C := sub_pos.mpr hαβ
  have hC_le1 : C ≤ 1 := by dsimp only [C]; linarith
  let ε : ℝ := (C / 8) / ((t : ℝ) * (n : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 :=
    (div_le_self (by positivity : 0 ≤ C / 8) htn_ge1).trans (by linarith)
  have hp_le : (p₀ : ℝ) ≤ ε := hp₀
  let q : unitInterval := ⟨(p₀ : ℝ) + ε, add_nonneg p₀.2.1 hε_pos.le, by linarith⟩
  have htv_p₀ := probTvDist_marginalMeasure_dirac_zero t p₀
  have htv_q := probTvDist_marginalMeasure_dirac_zero t q
  have htv : probTvDist (marginalMeasure t (diracMixing p₀)) (marginalMeasure t (diracMixing q)) <
      (1 - (α + β)) / (2 * (n : ℝ)) := by
    have htri := probTvDist_triangle (marginalMeasure t (diracMixing p₀))
      (marginalMeasure t (diracMixing 0)) (marginalMeasure t (diracMixing q))
    rw [probTvDist_comm
      (marginalMeasure t (diracMixing 0)) (marginalMeasure t (diracMixing q))] at htri
    have hq_coe : (q : ℝ) = (p₀ : ℝ) + ε := rfl
    have hmul : (t : ℝ) * (p₀ : ℝ) + (t : ℝ) * (q : ℝ) ≤ 3 * ((t : ℝ) * ε) := by
      rw [hq_coe]; nlinarith [ht_pos]
    have h3t : 3 * ((t : ℝ) * ε) = (3 * C / 8) / (n : ℝ) := by
      dsimp only [ε]; field_simp [ht_pos.ne', hn_pos.ne']
    have hlt_n : (3 * C / 8) / (n : ℝ) < C / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ hn_pos (by positivity)]; nlinarith
    exact (htri.trans (add_le_add htv_p₀ htv_q)).trans_lt (by linarith)
  have hw1 : w1Dist (diracMixing q) (diracMixing p₀) = ε := by
    rw [w1Dist_dirac_eq, diracMixing_coe, integral_dirac]
    simp [q, abs_of_nonneg hε_pos.le]
  have hle := (lecam_lb hα hβ hαβ htv).1
  rw [hw1] at hle
  exact hle

/-- Reflected small-`p₀` lower bound (`1 - p₀ ≤ ((1 - (α + β)) / 8) / (t * n)`). -/
theorem small_p0_lb_reflect {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) {p₀ : unitInterval}
    (hp₀ : 1 - (p₀ : ℝ) ≤ ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ))) :
    ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ)) ≤
      localCriticalSeparation n t α β (diracMixing p₀) := by
  rw [← localCriticalSeparation_reflect_dirac]
  exact small_p0_lb hn ht hα hβ hαβ (by rw [reflectUnit_coe]; exact hp₀)

/-- Symmetric small-`p₀` lower bound expressed via `muVal (p₀ : ℝ)`. -/
theorem small_p0_lb_muVal {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) {p₀ : unitInterval}
    (hmu : muVal (p₀ : ℝ) ≤ ((1 - (α + β)) / 16) / ((t : ℝ) * (n : ℝ))) :
    ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ)) ≤
      localCriticalSeparation n t α β (diracMixing p₀) := by
  have hrhs : 2 * (((1 - (α + β)) / 16) / ((t : ℝ) * (n : ℝ))) =
      ((1 - (α + β)) / 8) / ((t : ℝ) * (n : ℝ)) := by ring
  by_cases hp : (p₀ : ℝ) ≤ 1 / 2
  · have hle : (p₀ : ℝ) ≤ 2 * muVal (p₀ : ℝ) := by rw [muVal_apply]; nlinarith [p₀.2.1]
    exact small_p0_lb hn ht hα hβ hαβ (hle.trans (by linarith))
  · have hle : 1 - (p₀ : ℝ) ≤ 2 * muVal (p₀ : ℝ) := by rw [muVal_apply]; nlinarith [p₀.2.2]
    exact small_p0_lb_reflect hn ht hα hβ hαβ (hle.trans (by linarith))

private lemma half_add_neg_pow_sq_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ((x ^ m + (-x) ^ m) / 2) ^ 2 ≤ (x ^ m) ^ 2 := by
  have h : |x ^ m + (-x) ^ m| ≤ |x ^ m| + |(-x) ^ m| := abs_add_le _ _
  rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg hx] at h
  have hdiv : |(x ^ m + (-x) ^ m) / 2| ≤ x ^ m := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  calc ((x ^ m + (-x) ^ m) / 2) ^ 2
      = |(x ^ m + (-x) ^ m) / 2| ^ 2 := (sq_abs _).symm
    _ ≤ (x ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv 2

private lemma two_pow_le_factorial_succ (k : ℕ) : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
  have hnat : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  exact_mod_cast hnat k

private lemma sum_choose_mul_pow_le {t : ℕ} {u : ℝ} (hu : 0 ≤ u) (htu : (t : ℝ) * u ≤ 1) :
    ∑ m ∈ Finset.Icc 2 t, (t.choose m : ℝ) * u ^ m ≤ ((t : ℝ) * u) ^ 2 := by
  have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun N ↦ by
    have hpow : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
      induction N with
      | zero => norm_num
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hpow]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  have hterm : ∀ m ∈ Finset.Icc 2 t,
      (t.choose m : ℝ) * u ^ m ≤ ((t : ℝ) * u) ^ 2 * (1 / 2 : ℝ) ^ (m - 1) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hdesc : (t.choose m : ℝ) * (m.factorial : ℝ) ≤ (t : ℝ) ^ m := by
      have h1 : t.choose m * m.factorial ≤ t ^ m := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow t m
      exact_mod_cast h1
    have hfac : (2 : ℝ) ^ (m - 1) ≤ (m.factorial : ℝ) := by
      have h2 := two_pow_le_factorial_succ (m - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2
    have hch : (t.choose m : ℝ) ≤ (t : ℝ) ^ m / (2 : ℝ) ^ (m - 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc (t.choose m : ℝ) * (2 : ℝ) ^ (m - 1)
          ≤ (t.choose m : ℝ) * (m.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
        _ ≤ (t : ℝ) ^ m := hdesc
    have htu_pow : ((t : ℝ) * u) ^ m ≤ ((t : ℝ) * u) ^ 2 := by
      rw [← Nat.add_sub_of_le hm2, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (mul_nonneg (Nat.cast_nonneg _) hu) htu)
    calc (t.choose m : ℝ) * u ^ m
        ≤ ((t : ℝ) ^ m / (2 : ℝ) ^ (m - 1)) * u ^ m :=
          mul_le_mul_of_nonneg_right hch (pow_nonneg hu m)
      _ = ((t : ℝ) * u) ^ m * (1 / 2 : ℝ) ^ (m - 1) := by
          rw [mul_pow, one_div, inv_pow]; ring
      _ ≤ ((t : ℝ) * u) ^ 2 * (1 / 2 : ℝ) ^ (m - 1) :=
          mul_le_mul_of_nonneg_right htu_pow (pow_nonneg (by norm_num) _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hemp : Finset.Icc 2 t = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, mul_zero]; positivity
  · have hsum_eq : ∑ m ∈ Finset.Icc 2 t, (1 / 2 : ℝ) ^ (m - 1) =
        ∑ k ∈ Finset.range (t - 1), (1 / 2 : ℝ) ^ (k + 1) := by
      refine Finset.sum_nbij' (· - 2) (· + 2)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun m hm ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1)
        (fun k _ ↦ Nat.add_sub_cancel k 2)
        (fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; congr 1; omega)
    rw [hsum_eq]
    exact mul_le_of_le_one_right (sq_nonneg _) (hgeom (t - 1))

/-- Medium-`p₀` fixed-effects lower bound (`\label{lemma:medium_p0_lb}`, lines 1507–1529):
when `2 ≤ t`, `1 ≤ n`, and `p₀ ≤ min (1 / 4) (√(log(1 + 4 (1 - (α + β))^2)) / 4) / (t * √n)`,
`(p₀ : ℝ) ≤ localCriticalSeparation n t α β (diracMixing p₀)`. -/
theorem medium_p0_lb {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) ≤
      min (1 / 4 : ℝ) (Real.sqrt (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) / 4) /
        ((t : ℝ) * Real.sqrt n)) :
    (p₀ : ℝ) ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
  rcases p₀.2.1.eq_or_lt with h0 | hp_pos
  · rw [← h0]; exact localCriticalSeparation_nonneg hα hαβ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  have hL : 0 < Real.log (1 + 4 * (1 - (α + β)) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_pos hC])
  let L : ℝ := Real.log (1 + 4 * (1 - (α + β)) ^ 2)
  let c₁ : ℝ := min (1 / 4 : ℝ) (Real.sqrt L / 4)
  have hc₁_nn : 0 ≤ c₁ := le_min (by norm_num) (by positivity)
  have hc₁_le : c₁ ≤ 1 / 4 := min_le_left _ _
  have hp_le8 : (p₀ : ℝ) ≤ 1 / 8 := by
    have hden : 2 ≤ (t : ℝ) * Real.sqrt n := by nlinarith
    exact hp₀.trans ((div_le_div_of_nonneg_right hc₁_le (by positivity)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans (by norm_num)))
  have hp_lt1 : (p₀ : ℝ) < 1 := by linarith
  have h1mp_pos : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp_lt1
  let q2 : unitInterval := ⟨2 * (p₀ : ℝ), by linarith, by linarith⟩
  let π₁ : MixingDist := twoPointEqualMixing q2 0
  have hw1 : w1Dist π₁ (diracMixing p₀) = (p₀ : ℝ) := by
    rw [w1Dist_twoPointEqualMixing_dirac]
    simp only [q2, Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg hp_pos.le,
      show 2 * (p₀ : ℝ) - (p₀ : ℝ) = (p₀ : ℝ) by ring]
    ring
  have hcm (m : ℕ) : centeredMoment π₁ (p₀ : ℝ) m =
      ((p₀ : ℝ) ^ m + (-(p₀ : ℝ)) ^ m) / 2 := by
    rw [centeredMoment_twoPointEqualMixing]
    simp only [q2, Set.Icc.coe_zero, zero_sub, show 2 * (p₀ : ℝ) - (p₀ : ℝ) = (p₀ : ℝ) by ring]
  have hcm1 : centeredMoment π₁ (p₀ : ℝ) 1 = 0 := by rw [hcm 1]; ring
  let a : ℝ := (p₀ : ℝ) / (1 - (p₀ : ℝ))
  have ha_nn : 0 ≤ a := div_nonneg hp_pos.le h1mp_pos.le
  have ha_le : a ≤ 2 * (p₀ : ℝ) := by
    rw [div_le_iff₀ h1mp_pos]; nlinarith [hp_pos]
  have htp_c1 : (t : ℝ) * (p₀ : ℝ) ≤ c₁ / Real.sqrt n := by
    have hmul := mul_le_mul_of_nonneg_left hp₀ ht_pos.le
    have heq : (t : ℝ) * (c₁ / ((t : ℝ) * Real.sqrt n)) = c₁ / Real.sqrt n := by
      field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    exact heq ▸ hmul
  have hta_le : (t : ℝ) * a ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left ha_le ht_pos.le
    have hc_le : c₁ / Real.sqrt n ≤ 1 / 4 := (div_le_self hc₁_nn hn1).trans hc₁_le
    linarith only [hmul, htp_c1, hc_le]
  have hmd_le : momentDist t (p₀ : ℝ) π₁ (diracMixing p₀) ≤ ((t : ℝ) * a) ^ 2 := by
    rw [momentDist_def]
    have hIcc : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 t := by simp
    rw [hIcc, Finset.sum_insert h1_not, centeredMoment_dirac_self p₀ zero_lt_one, hcm1, sub_zero,
      sq, zero_mul, mul_zero, zero_div, zero_add]
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (sum_choose_mul_pow_le ha_nn hta_le)
    have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [centeredMoment_dirac_self p₀ hm_pos, sub_zero, hcm m]
    have hnum := mul_le_mul_of_nonneg_left (half_add_neg_pow_sq_le hp_pos.le m)
      (Nat.cast_nonneg (t.choose m))
    have hmu_pos : 0 < muVal (p₀ : ℝ) ^ m := pow_pos (mul_pos hp_pos h1mp_pos) m
    refine (div_le_div_of_nonneg_right hnum hmu_pos.le).trans_eq ?_
    rw [muVal_apply, mul_pow, div_pow]
    field_simp [(pow_pos hp_pos m).ne', (pow_pos h1mp_pos m).ne']
  have htp_le : (t : ℝ) * (p₀ : ℝ) ≤ (Real.sqrt L / 4) / Real.sqrt n :=
    htp_c1.trans (div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg n))
  have hmd_lt : momentDist t (p₀ : ℝ) π₁ (diracMixing p₀) < L / (n : ℝ) := by
    have hta_sq : ((t : ℝ) * a) ^ 2 ≤ 4 * ((t : ℝ) * (p₀ : ℝ)) ^ 2 := by
      have h1 : (t : ℝ) * a ≤ 2 * ((t : ℝ) * (p₀ : ℝ)) := by nlinarith [ht_pos]
      exact (pow_le_pow_left₀ (mul_nonneg ht_pos.le ha_nn) h1 2).trans_eq (by ring)
    have htp_sq : 4 * ((t : ℝ) * (p₀ : ℝ)) ^ 2 ≤ L / (4 * (n : ℝ)) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg ht_pos.le hp_pos.le) htp_le 2
      rw [div_pow, div_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hn_pos.le,
        show L / 4 ^ 2 / (n : ℝ) = L / (16 * (n : ℝ)) by ring] at h1
      have h4 : 4 * (L / (16 * (n : ℝ))) = L / (4 * (n : ℝ)) := by ring
      linarith only [h1, h4]
    have hL4 : L / (4 * (n : ℝ)) < L / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn_pos]; nlinarith
    exact hmd_le.trans_lt ((hta_sq.trans htp_sq).trans_lt hL4)
  obtain ⟨hχfin, hχeq⟩ := chi2bound t hp_pos hp_lt1 π₁
  exact hw1 ▸ critical_sep_lb_by_chi2_single hα hβ hαβ hχfin (hχeq ▸ hmd_lt)

/-- Reflected medium-`p₀` lower bound (`1 - p₀ ≤ min (1 / 4) (√L / 4) / (t * √n)`). -/
theorem medium_p0_lb_reflect {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) {p₀ : unitInterval}
    (hp₀ : 1 - (p₀ : ℝ) ≤
      min (1 / 4 : ℝ) (Real.sqrt (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) / 4) /
        ((t : ℝ) * Real.sqrt n)) :
    1 - (p₀ : ℝ) ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
  rw [← localCriticalSeparation_reflect_dirac]
  exact medium_p0_lb hn ht hα hβ hαβ (by rw [reflectUnit_coe]; exact hp₀)

/-- Symmetric medium-`p₀` lower bound expressed via `muVal (p₀ : ℝ)`. -/
theorem medium_p0_lb_muVal {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1) {p₀ : unitInterval}
    (hmu : muVal (p₀ : ℝ) ≤
      (1 / 2) * min (1 / 4 : ℝ) (Real.sqrt (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) / 4) /
        ((t : ℝ) * Real.sqrt n)) :
    muVal (p₀ : ℝ) ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
  have hmul : 2 * ((1 / 2) * min (1 / 4 : ℝ)
      (Real.sqrt (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) / 4) / ((t : ℝ) * Real.sqrt n)) =
      min (1 / 4 : ℝ) (Real.sqrt (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) / 4) /
        ((t : ℝ) * Real.sqrt n) := by
    ring
  by_cases hp : (p₀ : ℝ) ≤ 1 / 2
  · have hmu_le : muVal (p₀ : ℝ) ≤ (p₀ : ℝ) := by
      rw [muVal_apply]; nlinarith [p₀.2.1, p₀.2.2]
    have hp_le : (p₀ : ℝ) ≤ 2 * muVal (p₀ : ℝ) := by rw [muVal_apply]; nlinarith [p₀.2.1]
    exact hmu_le.trans
      (medium_p0_lb hn ht hα hβ hαβ (hp_le.trans (by linarith only [hmu, hmul])))
  · have hmu_le : muVal (p₀ : ℝ) ≤ 1 - (p₀ : ℝ) := by
      rw [muVal_apply]; nlinarith [p₀.2.1, p₀.2.2]
    have h1mp_le : 1 - (p₀ : ℝ) ≤ 2 * muVal (p₀ : ℝ) := by
      rw [muVal_apply]; nlinarith [p₀.2.2]
    exact hmu_le.trans
      (medium_p0_lb_reflect hn ht hα hβ hαβ (h1mp_le.trans (by linarith only [hmu, hmul])))

private lemma sqrt_mul_quarter_pow_sq {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (t : ℝ) * Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
  rw [mul_pow, Real.sq_sqrt ht_pos.le, hn4]

/-- Witness construction for the large-`p₀` fixed-effects lower bound
(`\label{lemma:large_p0_lb}`, lines 1534–1551): for any `c₂ > 0` and `α + β < 1`, there exists
`c₃ > 0` such that whenever `c₂ / (t * √n) ≤ muVal (p₀ : ℝ)` (`1 ≤ n`, `1 ≤ t`), the symmetric
two-point mixture `π₁` satisfies `W₁(π₁, δ_{p₀}) = W₁(π₁, S) = c₃ √(μ_{p₀}) / (√t n^{1/4})`
and `probTvDist (P_{δ_{p₀}}^n) (P_{π₁}^n) < 1 - (α + β)`. -/
theorem large_p0_witness {α β c₂ : ℝ} (hαβ : α + β < 1) (hc₂ : 0 < c₂) :
    ∃ c₃ > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → ∀ p₀ : unitInterval,
      c₂ / ((t : ℝ) * Real.sqrt n) ≤ muVal (p₀ : ℝ) →
      ∃ π₁ : MixingDist,
        w1Dist π₁ (diracMixing p₀) =
          c₃ * Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
        w1DistToSet π₁ pointMassSet =
          c₃ * Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
        probTvDist (iidMarginalMeasure n t (diracMixing p₀)) (iidMarginalMeasure n t π₁) <
          1 - (α + β) := by
  have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  let L : ℝ := Real.log (1 + 4 * (1 - (α + β)) ^ 2)
  have hL : 0 < L := Real.log_pos (by linarith [sq_pos_of_pos hC])
  let c₃ : ℝ := min (Real.sqrt c₂) (min 1 (Real.sqrt (Real.sqrt (L / 2))))
  have hc₃_pos : 0 < c₃ := lt_min (Real.sqrt_pos.mpr hc₂)
    (lt_min one_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (half_pos hL))))
  refine ⟨c₃, hc₃_pos, fun n hn t ht p₀ hmu_ge ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let D : ℝ := Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr ht_pos) (Real.rpow_pos_of_pos hn_pos _)
  have hD_sq : D ^ 2 = (t : ℝ) * Real.sqrt n := sqrt_mul_quarter_pow_sq hn ht
  have hmu_pos : 0 < muVal (p₀ : ℝ) :=
    lt_of_lt_of_le (div_pos hc₂ (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos))) hmu_ge
  have hp_pos : 0 < (p₀ : ℝ) := by
    by_contra h
    have h0 : (p₀ : ℝ) = 0 := le_antisymm (not_lt.mp h) p₀.2.1
    simp [muVal_apply, h0] at hmu_pos
  have hp_lt1 : (p₀ : ℝ) < 1 := by
    by_contra h
    have h1 : (p₀ : ℝ) = 1 := le_antisymm p₀.2.2 (not_lt.mp h)
    simp [muVal_apply, h1] at hmu_pos
  let ε : ℝ := c₃ * Real.sqrt (muVal (p₀ : ℝ)) / D
  have hε_pos : 0 < ε := by positivity
  have hε_le_mu : ε ≤ muVal (p₀ : ℝ) := by
    have hc2_le : c₂ ≤ muVal (p₀ : ℝ) * D ^ 2 := by
      rw [hD_sq]; exact (div_le_iff₀ (mul_pos ht_pos (Real.sqrt_pos.mpr hn_pos))).mp hmu_ge
    have hsqrt_le : Real.sqrt c₂ ≤ Real.sqrt (muVal (p₀ : ℝ)) * D := by
      calc Real.sqrt c₂ ≤ Real.sqrt (muVal (p₀ : ℝ) * D ^ 2) := Real.sqrt_le_sqrt hc2_le
        _ = Real.sqrt (muVal (p₀ : ℝ)) * Real.sqrt (D ^ 2) := Real.sqrt_mul hmu_pos.le _
        _ = Real.sqrt (muVal (p₀ : ℝ)) * D := by rw [Real.sqrt_sq hD_pos.le]
    have hc3_le : c₃ ≤ Real.sqrt (muVal (p₀ : ℝ)) * D := (min_le_left _ _).trans hsqrt_le
    calc ε = c₃ * Real.sqrt (muVal (p₀ : ℝ)) / D := rfl
      _ ≤ (Real.sqrt (muVal (p₀ : ℝ)) * D) * Real.sqrt (muVal (p₀ : ℝ)) / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc3_le (Real.sqrt_nonneg _))
            hD_pos.le
      _ = muVal (p₀ : ℝ) := by
          rw [show (Real.sqrt (muVal (p₀ : ℝ)) * D) * Real.sqrt (muVal (p₀ : ℝ)) / D =
              (Real.sqrt (muVal (p₀ : ℝ)) * Real.sqrt (muVal (p₀ : ℝ))) * (D / D) by ring,
            Real.mul_self_sqrt hmu_pos.le, div_self hD_pos.ne', mul_one]
  have hmu_le_p : muVal (p₀ : ℝ) ≤ (p₀ : ℝ) := by rw [muVal_apply]; nlinarith [p₀.2.1, p₀.2.2]
  have hmu_le_1mp : muVal (p₀ : ℝ) ≤ 1 - (p₀ : ℝ) := by
    rw [muVal_apply]; nlinarith [p₀.2.1, p₀.2.2]
  have h0 : 0 ≤ (p₀ : ℝ) - ε := by linarith
  have h1 : (p₀ : ℝ) + ε ≤ 1 := by linarith
  let π₁ : MixingDist := twoPointSymmMixing p₀ hε_pos.le h0 h1
  have hw1 : w1Dist π₁ (diracMixing p₀) = ε :=
    w1Dist_twoPointSymmMixing_dirac p₀ hε_pos.le h0 h1
  have hw1S : w1DistToSet π₁ pointMassSet = ε :=
    w1DistToSet_twoPointSymmMixing_pointMassSet p₀ hε_pos.le h0 h1
  let u : ℝ := ε ^ 2 / muVal (p₀ : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_eq : u = c₃ ^ 2 / ((t : ℝ) * Real.sqrt n) := by
    dsimp only [u, ε]
    rw [div_pow, mul_pow, Real.sq_sqrt hmu_pos.le, hD_sq]
    field_simp [hmu_pos.ne', ht_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have htu_eq : (t : ℝ) * u = c₃ ^ 2 / Real.sqrt n := by
    rw [hu_eq]; field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hc3_le1 : c₃ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htu_le : (t : ℝ) * u ≤ 1 := by
    rw [htu_eq, div_le_one (Real.sqrt_pos.mpr hn_pos)]
    exact (pow_le_one₀ hc₃_pos.le hc3_le1).trans hn1
  have hcm1 : centeredMoment π₁ (p₀ : ℝ) 1 = 0 := by
    rw [centeredMoment_twoPointSymmMixing]; ring
  have hmd_le : momentDist t (p₀ : ℝ) π₁ (diracMixing p₀) ≤ ((t : ℝ) * u) ^ 2 := by
    rw [momentDist_def]
    have hIcc : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 t := by simp
    rw [hIcc, Finset.sum_insert h1_not, centeredMoment_dirac_self p₀ zero_lt_one, hcm1, sub_zero,
      sq, zero_mul, mul_zero, zero_div, zero_add]
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (sum_choose_mul_pow_le hu_nn htu_le)
    have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [centeredMoment_dirac_self p₀ hm_pos, sub_zero, centeredMoment_twoPointSymmMixing]
    have hnum := mul_le_mul_of_nonneg_left (half_add_neg_pow_sq_le hε_pos.le m)
      (Nat.cast_nonneg (t.choose m))
    have hmu_pow_pos : 0 < muVal (p₀ : ℝ) ^ m := pow_pos hmu_pos m
    refine (div_le_div_of_nonneg_right hnum hmu_pow_pos.le).trans_eq ?_
    rw [mul_div_assoc]
    congr 1
    rw [← pow_mul, mul_comm m 2, pow_mul, ← div_pow]
  have hc3_4 : c₃ ^ 4 ≤ L / 2 := by
    have h1' : c₃ ≤ Real.sqrt (Real.sqrt (L / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2' : c₃ ^ 2 ≤ Real.sqrt (L / 2) :=
      (pow_le_pow_left₀ hc₃_pos.le h1' 2).trans_eq (Real.sq_sqrt (Real.sqrt_nonneg _))
    calc c₃ ^ 4 = (c₃ ^ 2) ^ 2 := by ring
      _ ≤ (Real.sqrt (L / 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2' 2
      _ = L / 2 := Real.sq_sqrt (half_pos hL).le
  have hmd_lt : momentDist t (p₀ : ℝ) π₁ (diracMixing p₀) < L / (n : ℝ) := by
    have hsq_eq : ((t : ℝ) * u) ^ 2 = c₃ ^ 4 / (n : ℝ) := by
      rw [htu_eq, div_pow, Real.sq_sqrt hn_pos.le]; ring
    have hL2 : (L / 2) / (n : ℝ) < L / (n : ℝ) := by
      rw [div_lt_div_iff₀ hn_pos hn_pos]; nlinarith
    exact (hmd_le.trans_eq hsq_eq).trans_lt
      ((div_le_div_of_nonneg_right hc3_4 hn_pos.le).trans_lt hL2)
  obtain ⟨hχfin, hχeq⟩ := chi2bound t hp_pos hp_lt1 π₁
  exact ⟨π₁, hw1, hw1S,
    probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_single hαβ hχfin (hχeq ▸ hmd_lt)⟩

/-- Large-`p₀` fixed-effects lower bound (`\label{lemma:large_p0_lb}`, lines 1534–1551):
for any `c₂ > 0`, `0 ≤ α`, `0 ≤ β` with `α + β < 1`, there exists `c₃ > 0` such that whenever
`c₂ / (t * √n) ≤ muVal (p₀ : ℝ)` (`1 ≤ n`, `1 ≤ t`),
`c₃ * √(μ_{p₀}) / (√t * n^{1/4}) ≤ localCriticalSeparation n t α β (diracMixing p₀)`. -/
theorem large_p0_lb {α β c₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1) (hc₂ : 0 < c₂) :
    ∃ c₃ > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → ∀ p₀ : unitInterval,
      c₂ / ((t : ℝ) * Real.sqrt n) ≤ muVal (p₀ : ℝ) →
      c₃ * Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        localCriticalSeparation n t α β (diracMixing p₀) := by
  obtain ⟨c₃, hc₃, hwit⟩ := large_p0_witness hαβ hc₂
  refine ⟨c₃, hc₃, fun n hn t ht p₀ hmu_ge ↦ ?_⟩
  obtain ⟨π₁, hw1, -, htv⟩ := hwit n hn t ht p₀ hmu_ge
  exact hw1 ▸ lecam_lb_prod hα hβ htv

/-- Midpoint (`p₀ = 1 / 2`) witness for composite and simple homogeneity lower bounds. -/
theorem large_p0_half_witness {α β : ℝ} (hαβ : α + β < 1) :
    ∃ c₃ > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t →
      ∃ π₁ : MixingDist,
        w1Dist π₁ (diracMixing halfPoint) = c₃ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
        w1DistToSet π₁ pointMassSet = c₃ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
        probTvDist (iidMarginalMeasure n t (diracMixing halfPoint))
          (iidMarginalMeasure n t π₁) < 1 - (α + β) := by
  obtain ⟨c₃, hc₃, hwit⟩ := large_p0_witness hαβ (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨c₃ / 2, half_pos hc₃, fun n hn t ht ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden1 : (1 : ℝ) ≤ (t : ℝ) * Real.sqrt n := by nlinarith
  have hmu_ge : (1 / 4 : ℝ) / ((t : ℝ) * Real.sqrt n) ≤ muVal (halfPoint : ℝ) := by
    rw [muVal_halfPoint]
    exact div_le_self (by norm_num) hden1
  obtain ⟨π₁, hw1, hw1S, htv⟩ := hwit n hn t ht halfPoint hmu_ge
  have hsqrt_mu : Real.sqrt (muVal (halfPoint : ℝ)) = 1 / 2 := by
    rw [muVal_halfPoint, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : c₃ * Real.sqrt (muVal (halfPoint : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) =
      (c₃ / 2) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [hsqrt_mu]; ring
  exact ⟨π₁, hw1.trans heq, hw1S.trans heq, htv⟩

/-- Midpoint (`p₀ = 1 / 2`) critical separation lower bound (`1 ≤ n`, `1 ≤ t`). -/
theorem large_p0_lb_half {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1) :
    ∃ c₃ > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t →
      c₃ / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        localCriticalSeparation n t α β (diracMixing halfPoint) := by
  obtain ⟨c₃, hc₃, hwit⟩ := large_p0_half_witness hαβ
  refine ⟨c₃, hc₃, fun n hn t ht ↦ ?_⟩
  obtain ⟨π₁, hw1, -, htv⟩ := hwit n hn t ht
  exact hw1 ▸ lecam_lb_prod hα hβ htv

end FixedEffectsLowerBounds

/-! ### Local Minimax Homogeneity Testing Theorem (`lemma:RandomEffectsHomogeneityTesting`) -/

section LocalMinimaxTheorem

private lemma muVal_le_sqrt_div_iff {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (p₀ : unitInterval) :
    (muVal (p₀ : ℝ) ≤ 1 / ((t : ℝ) * Real.sqrt n) →
      muVal (p₀ : ℝ) ≤
        Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ∧
    (1 / ((t : ℝ) * Real.sqrt n) ≤ muVal (p₀ : ℝ) →
      Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
        muVal (p₀ : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let D : ℝ := Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr ht_pos) (Real.rpow_pos_of_pos hn_pos _)
  have hD_sq : D ^ 2 = (t : ℝ) * Real.sqrt n := sqrt_mul_quarter_pow_sq hn ht
  have hmu_nn : 0 ≤ muVal (p₀ : ℝ) := muVal_unit_nonneg p₀
  have hD_inv : 1 / D = Real.sqrt (1 / ((t : ℝ) * Real.sqrt n)) := by
    rw [← hD_sq]; simp only [one_div, Real.sqrt_inv, Real.sqrt_sq hD_pos.le]
  constructor
  · intro hle
    have hsqrt : Real.sqrt (muVal (p₀ : ℝ)) ≤ 1 / D := by
      rw [hD_inv]; exact Real.sqrt_le_sqrt hle
    calc muVal (p₀ : ℝ)
        = Real.sqrt (muVal (p₀ : ℝ)) * Real.sqrt (muVal (p₀ : ℝ)) :=
          (Real.mul_self_sqrt hmu_nn).symm
      _ ≤ Real.sqrt (muVal (p₀ : ℝ)) * (1 / D) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt (muVal (p₀ : ℝ)) / D := mul_one_div _ _
  · intro hge
    have hsqrt : 1 / D ≤ Real.sqrt (muVal (p₀ : ℝ)) := by
      rw [hD_inv]; exact Real.sqrt_le_sqrt hge
    calc Real.sqrt (muVal (p₀ : ℝ)) / D
        = Real.sqrt (muVal (p₀ : ℝ)) * (1 / D) := (mul_one_div _ _).symm
      _ ≤ Real.sqrt (muVal (p₀ : ℝ)) * Real.sqrt (muVal (p₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = muVal (p₀ : ℝ) := Real.mul_self_sqrt hmu_nn

/-- Separation upper bound for `localMinimaxTest` (`1 ≤ n`, `2 ≤ t`): attains the local minimax
rate `max (1 / n) (min μ_{p₀} (√(μ_{p₀}) / (√t n^{1/4})))`. -/
theorem localMinimaxTest_rate {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ p₀ : unitInterval,
      ∀ ε ≥ C * max (1 / (n : ℝ)) (min (muVal (p₀ : ℝ))
          (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))),
        ValidTest n t {diracMixing p₀} α (localMinimaxTest n t p₀ α) ∧
          testRisk n t (localMinimaxTest n t p₀ α) (diracMixing p₀) ε ≤ β := by
  obtain ⟨C₁, hC₁, ht1⟩ := t1_homogeneity (half_pos hα₀) (by linarith) hβ
  obtain ⟨C₂, hC₂, ht2⟩ := t2_homogeneity_truncated_p (half_pos hα₀) (by linarith) hβ
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn t ht p₀ ε hε ↦ ⟨localMinimaxTest_valid p₀ hα₀, ?_⟩⟩
  rcases le_total (muVal (p₀ : ℝ)) (1 / ((t : ℝ) * Real.sqrt n)) with hmu | hmu
  · have hmin : min (muVal (p₀ : ℝ))
        (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) =
        muVal (p₀ : ℝ) :=
      min_eq_left ((muVal_le_sqrt_div_iff hn (by omega) p₀).1 hmu)
    have hε1 : C₁ * max (muVal (p₀ : ℝ)) (1 / (n : ℝ)) ≤ ε := by
      have h1 : C₁ * max (1 / (n : ℝ)) (muVal (p₀ : ℝ)) ≤ C * max (1 / (n : ℝ)) (muVal (p₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (by positivity))
      rw [hmin] at hε
      rw [max_comm]
      exact h1.trans hε
    exact (testRisk_localMinimaxTest_le_meanTest n t p₀ α ε).trans
      (ht1 n hn t (by omega) p₀ ε hε1).2
  · have hmin : min (muVal (p₀ : ℝ))
        (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) =
        Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
      min_eq_right ((muVal_le_sqrt_div_iff hn (by omega) p₀).2 hmu)
    have hε2 : C₂ * max (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))
        (1 / (n : ℝ)) ≤ ε := by
      have h2 : C₂ * max (1 / (n : ℝ))
            (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
          C * max (1 / (n : ℝ))
            (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_of_le_left (by positivity))
      rw [hmin] at hε
      rw [max_comm]
      exact h2.trans hε
    exact (testRisk_localMinimaxTest_le_debiasedL2HomogTest n t p₀ α ε).trans
      (ht2 n hn t ht p₀ hmu ε hε2)

/-- For `Real.sqrt n ≤ (t : ℝ)` (`1 ≤ n`, `1 ≤ t`), the local minimax homogeneity rate equals
`max (1 / (n : ℝ)) (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))`. -/
theorem homogeneity_rate_eq_of_sqrt_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (ht_ge : Real.sqrt n ≤ (t : ℝ)) (p₀ : unitInterval) :
    max (1 / (n : ℝ)) (min (muVal (p₀ : ℝ))
        (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))) =
      max (1 / (n : ℝ))
        (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let D : ℝ := Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr ht_pos) (Real.rpow_pos_of_pos hn_pos _)
  have hD_sq : D ^ 2 = (t : ℝ) * Real.sqrt n := sqrt_mul_quarter_pow_sq hn ht
  rcases le_total (muVal (p₀ : ℝ)) (1 / ((t : ℝ) * Real.sqrt n)) with hmu | hmu
  · have htn_ge : (n : ℝ) ≤ (t : ℝ) * Real.sqrt n := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith [Real.sqrt_nonneg n]
    have hinv_le : 1 / ((t : ℝ) * Real.sqrt n) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos htn_ge
    have hmu_n : muVal (p₀ : ℝ) ≤ 1 / (n : ℝ) := hmu.trans hinv_le
    have hD_inv : 1 / D = Real.sqrt (1 / ((t : ℝ) * Real.sqrt n)) := by
      rw [← hD_sq]; simp only [one_div, Real.sqrt_inv, Real.sqrt_sq hD_pos.le]
    have hsqrt_le : Real.sqrt (muVal (p₀ : ℝ)) ≤ 1 / D := by
      rw [hD_inv]; exact Real.sqrt_le_sqrt hmu
    have hM_le : Real.sqrt (muVal (p₀ : ℝ)) / D ≤ 1 / (n : ℝ) := by
      calc Real.sqrt (muVal (p₀ : ℝ)) / D
          ≤ (1 / D) / D := div_le_div_of_nonneg_right hsqrt_le hD_pos.le
        _ = 1 / ((t : ℝ) * Real.sqrt n) := by rw [div_div, ← sq, hD_sq]
        _ ≤ 1 / (n : ℝ) := hinv_le
    have hmin_le : min (muVal (p₀ : ℝ)) (Real.sqrt (muVal (p₀ : ℝ)) / D) ≤ 1 / (n : ℝ) :=
      (min_le_left _ _).trans hmu_n
    rw [max_eq_left hmin_le, max_eq_left hM_le]
  · rw [min_eq_right ((muVal_le_sqrt_div_iff hn ht p₀).2 hmu)]

/-- Local minimax homogeneity testing theorem (`\label{lemma:RandomEffectsHomogeneityTesting}`,
lines 498–508 & 1338–1370): for `0 < α < 1`, `0 < β` with `α + β < 1`, `localMinimaxTest` is
valid at level `α` and attains the local critical separation
`max (1 / n) (min μ_{p₀} (√(μ_{p₀}) / (√t n^{1/4})))` for all `1 ≤ n`, `2 ≤ t`, and
`p₀ : unitInterval`; when `√n ≤ t`, the rate simplifies to
`max (1 / n) (√(μ_{p₀}) / (√t n^{1/4}))`. -/
theorem random_effects_homogeneity_testing {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hβ : 0 < β) (hαβ : α + β < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ p₀ : unitInterval,
      ValidTest n t {diracMixing p₀} α (localMinimaxTest n t p₀ α) ∧
      c₁ * max (1 / (n : ℝ)) (min (muVal (p₀ : ℝ))
        (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))) ≤
        localCriticalSeparation n t α β (diracMixing p₀) ∧
      localCriticalSeparation n t α β (diracMixing p₀) ≤
        c₂ * max (1 / (n : ℝ)) (min (muVal (p₀ : ℝ))
          (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))) ∧
      (Real.sqrt n ≤ (t : ℝ) →
        c₁ * max (1 / (n : ℝ))
            (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
          localCriticalSeparation n t α β (diracMixing p₀) ∧
        localCriticalSeparation n t α β (diracMixing p₀) ≤
          c₂ * max (1 / (n : ℝ))
            (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))) := by
  have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  let L : ℝ := Real.log (1 + 4 * (1 - (α + β)) ^ 2)
  have hL : 0 < L := Real.log_pos (by linarith [sq_pos_of_pos hC])
  let c_med : ℝ := (1 / 2) * min (1 / 4 : ℝ) (Real.sqrt L / 4)
  have hc_med_pos : 0 < c_med :=
    mul_pos (by norm_num) (lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hL) (by norm_num)))
  obtain ⟨c₃, hc₃_pos, hlarge⟩ := large_p0_lb hα₀.le hβ.le hαβ hc_med_pos
  obtain ⟨C, hC_pos, hub⟩ := localMinimaxTest_rate hα₀ hα₁ hβ
  let c₁ : ℝ := min ((1 - (α + β)) / 4) (min 1 c₃)
  have hc₁_pos : 0 < c₁ := lt_min (div_pos hC (by norm_num)) (lt_min one_pos hc₃_pos)
  refine ⟨c₁, C, hc₁_pos, hC_pos, fun n hn t ht p₀ ↦ ?_⟩
  let M : ℝ := Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))
  let R : ℝ := max (1 / (n : ℝ)) (min (muVal (p₀ : ℝ)) M)
  have hval_risk := hub n hn t ht p₀ (C * R) le_rfl
  have hupper : localCriticalSeparation n t α β (diracMixing p₀) ≤ C * R :=
    localCriticalSeparation_le_of_validTest hα₀.le hαβ hval_risk.1 hval_risk.2
  have hlower : c₁ * R ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
    rw [show c₁ * R = max (c₁ * (1 / (n : ℝ))) (c₁ * min (muVal (p₀ : ℝ)) M) from
      mul_max_of_nonneg (1 / (n : ℝ)) (min (muVal (p₀ : ℝ)) M) hc₁_pos.le]
    refine max_le ?_ ?_
    · have hc₁_rand : c₁ ≤ (1 - (α + β)) / 4 := min_le_left _ _
      calc c₁ * (1 / (n : ℝ))
          ≤ ((1 - (α + β)) / 4) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hc₁_rand (by positivity)
        _ = ((1 - (α + β)) / 4) / (n : ℝ) := mul_one_div _ _
        _ ≤ localCriticalSeparation n t α β (diracMixing p₀) :=
            randomEffects_lowerBound hn hα₀.le hβ.le hαβ p₀
    · have hmin_nn : 0 ≤ min (muVal (p₀ : ℝ)) M :=
        le_min (muVal_unit_nonneg p₀) (by positivity)
      rcases le_or_gt (muVal (p₀ : ℝ)) (c_med / ((t : ℝ) * Real.sqrt n)) with hmu | hmu
      · have hc₁_one : c₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        calc c₁ * min (muVal (p₀ : ℝ)) M
            ≤ 1 * min (muVal (p₀ : ℝ)) M := mul_le_mul_of_nonneg_right hc₁_one hmin_nn
          _ = min (muVal (p₀ : ℝ)) M := one_mul _
          _ ≤ muVal (p₀ : ℝ) := min_le_left _ _
          _ ≤ localCriticalSeparation n t α β (diracMixing p₀) :=
              medium_p0_lb_muVal hn ht hα₀.le hβ.le hαβ hmu
      · have hc₁_c₃ : c₁ ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
        calc c₁ * min (muVal (p₀ : ℝ)) M
            ≤ c₃ * min (muVal (p₀ : ℝ)) M := mul_le_mul_of_nonneg_right hc₁_c₃ hmin_nn
          _ ≤ c₃ * M := mul_le_mul_of_nonneg_left (min_le_right _ _) hc₃_pos.le
          _ ≤ localCriticalSeparation n t α β (diracMixing p₀) := by
              dsimp only [M]; rw [← mul_div_assoc]; exact hlarge n hn t (by omega) p₀ hmu.le
  refine ⟨hval_risk.1, hlower, hupper, fun ht_ge ↦ ?_⟩
  have hrate := homogeneity_rate_eq_of_sqrt_le hn (by omega) ht_ge p₀
  exact ⟨hrate ▸ hlower, hrate ▸ hupper⟩

end LocalMinimaxTheorem

end

end Papers.arxiv_2504_13977
