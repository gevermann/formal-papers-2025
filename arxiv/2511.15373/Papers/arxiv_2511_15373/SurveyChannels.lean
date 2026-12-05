module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein,
   "Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications
   to Treatment of Nonresponse", arXiv:2511.15373 (v1), https://arxiv.org/abs/2511.15373v1.
   Original paper copyright (c) 2025 Eitan Greenshtein, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2511_15373.TruncatedRegularity

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Survey Nonresponse Channels and Conditional-Mean Regularity

This module formalizes the concrete survey nonresponse observation channels and conditional-mean
regularity verifications (together with the untruncated Poisson counterexample) from Eitan
Greenshtein, *"Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with
Applications to Treatment of Nonresponse"* (`arXiv:2511.15373v1`). The Missing-Not-At-Random
(MNAR) selection-bias derivations and the super-population weighted-stratum covariate model are
formalized in `Papers.arxiv_2511_15373.MNARAndCovariates`.

## Main declarations

* Callback survey model:
  `Papers.arxiv_2511_15373.card_callbackOutcome`,
  `Papers.arxiv_2511_15373.callbackResponseSet`,
  `Papers.arxiv_2511_15373.callbackSurveyPMF`,
  `Papers.arxiv_2511_15373.callbackCoordScore`,
  `Papers.arxiv_2511_15373.responseProb_callbackSurveyPMF`,
  `Papers.arxiv_2511_15373.condResponseMean_callbackSurveyPMF`,
  `Papers.arxiv_2511_15373.CallbackParam`,
  `Papers.arxiv_2511_15373.nonempty_callbackParam`,
  `Papers.arxiv_2511_15373.isConditionalMeanRegular_callbackSurvey`.
* Stratified Binomial-Binomial model:
  `Papers.arxiv_2511_15373.binomStratumResponseSet`,
  `Papers.arxiv_2511_15373.finite_binomStratumResponseSet`,
  `Papers.arxiv_2511_15373.binomStratumPMF`,
  `Papers.arxiv_2511_15373.stratumPropScore`,
  `Papers.arxiv_2511_15373.responseProb_binomStratumPMF`,
  `Papers.arxiv_2511_15373.censoredDensity_binomStratumPMF_zero`,
  `Papers.arxiv_2511_15373.condResponseMean_binomStratumPMF`,
  `Papers.arxiv_2511_15373.BinomStratumParam`,
  `Papers.arxiv_2511_15373.nonempty_binomStratumParam`,
  `Papers.arxiv_2511_15373.isConditionalMeanRegular_binomStratum`.
* Poisson-Binomial convenience-sample model and count-cap regularity:
  `Papers.arxiv_2511_15373.poissonResponseSet`,
  `Papers.arxiv_2511_15373.infinite_poissonResponseSet`,
  `Papers.arxiv_2511_15373.poissonStratumPMF`,
  `Papers.arxiv_2511_15373.responseProb_poissonStratumPMF`,
  `Papers.arxiv_2511_15373.condResponseMean_poissonStratumPMF`,
  `Papers.arxiv_2511_15373.not_isConditionalMeanRegular_poissonStratum`,
  `Papers.arxiv_2511_15373.CappedPoissonParam`,
  `Papers.arxiv_2511_15373.nonempty_cappedPoissonParam`,
  `Papers.arxiv_2511_15373.isConditionalMeanRegular_poissonStratum_binomCap`.

## Source correspondence

* Section 1.3 (`sts.tex` lines 377–397) and Section 2.2 (`sts.tex` lines 584–590):
  callback survey model with up to `K` attempts and `S` categorical outcomes
  (`card_callbackOutcome`, `callbackResponseSet`, `callbackSurveyPMF`, `callbackCoordScore`,
  `responseProb_callbackSurveyPMF`, `condResponseMean_callbackSurveyPMF`,
  `isConditionalMeanRegular_callbackSurvey`).
* Section 1.3 (`sts.tex` lines 402–427, `\label{ex:GR}` Part a), Section 2.2 (`sts.tex` lines
  584–593), and Section 2.3 (`sts.tex` line 634): stratified Binomial-Binomial model
  (`binomStratumResponseSet`, `binomStratumPMF`, `stratumPropScore`,
  `responseProb_binomStratumPMF`, `censoredDensity_binomStratumPMF_zero`,
  `condResponseMean_binomStratumPMF`, `isConditionalMeanRegular_binomStratum`).
* Section 1.3 (`sts.tex` lines 428–448, `\label{ex:GR}` Part b) and Section 2.2 (`sts.tex` lines
  584–587): Poisson-Binomial convenience-sample model (`poissonResponseSet`, `poissonStratumPMF`,
  `responseProb_poissonStratumPMF`, `condResponseMean_poissonStratumPMF`,
  `not_isConditionalMeanRegular_poissonStratum`,
  `isConditionalMeanRegular_poissonStratum_binomCap`).

## Formalization notes

* Section 2.2 (`sts.tex` lines 584–587) remarks that Assumption 1 holds in
  both motivating examples with `A = {(x, κ*) | κ* > 0}` in Example 3. In
  Example 3 Part b (the untruncated Poisson-Binomial model), the response set
  `poissonResponseSet = {(x, k) : ℕ × ℕ | 1 ≤ k ∧ x ≤ k}` is countably infinite and therefore has
  infinite counting measure (`Measure.count poissonResponseSet = ⊤`), whereas Assumption 1(ii) and
  1(iv) force `μ A < ⊤` (`IsConditionalMeanRegular.measure_lt_top`). Accordingly,
  `IsConditionalMeanRegular` fails on the untruncated `poissonResponseSet` for every nonempty
  parameter family (`not_isConditionalMeanRegular_poissonStratum`), while it holds on any finite
  count cap `binomStratumResponseSet κ` over compact interior parameter rectangles
  (`isConditionalMeanRegular_poissonStratum_binomCap`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_15373

/-! ### Private counting-measure and binomial/Poisson summation helpers -/

section PrivateHelpers

private lemma condResponseMean_comp_param {Y Θ Θ' : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → Θ → ℝ) (A : Set Y) (h : Y → ℝ) (g : Θ' → Θ) (θ' : Θ') :
    condResponseMean μ (fun y θ ↦ f y (g θ)) A h θ' = condResponseMean μ f A h (g θ') := by
  rw [condResponseMean_def, condResponseMean_def]
  congr 1 with y
  rw [truncatedDensity_def, truncatedDensity_def, responseProb_def, responseProb_def]

private lemma setIntegral_count_finset {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Finset X) (f : X → ℝ) :
    ∫ x in (s : Set X), f x ∂Measure.count = ∑ x ∈ s, f x := by
  have hf_sum : Summable fun x : X ↦ ‖(s : Set X).indicator f x‖ :=
    summable_of_ne_finset_zero (s := s) fun x hx ↦ by
      rw [Set.indicator_of_notMem (by simpa using hx), norm_zero]
  have hf_int : IntegrableOn f (s : Set X) Measure.count := by
    rw [← integrable_indicator_iff s.measurableSet]
    exact integrable_sum_measure (fun _ ↦ integrable_dirac (by simp))
      (by simpa [integral_dirac] using hf_sum)
  rw [setIntegral_finset s hf_int]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [count_real_singleton, one_smul]

private lemma setIntegral_count_of_hasSum {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Set X} (hA : MeasurableSet A) {f : X → ℝ} {r : ℝ}
    (hf_nn : ∀ x ∈ A, 0 ≤ f x) (hsum : HasSum (A.indicator f) r) :
    ∫ x in A, f x ∂Measure.count = r := by
  have hind_nn : ∀ x : X, 0 ≤ A.indicator f x :=
    fun x ↦ Set.indicator_nonneg (fun y hy ↦ hf_nn y hy) x
  have hnorm_sum : Summable fun x : X ↦ ∫ y, ‖A.indicator f y‖ ∂Measure.dirac x := by
    have heq : (fun x : X ↦ ∫ y, ‖A.indicator f y‖ ∂Measure.dirac x) = A.indicator f :=
      funext fun x ↦ by rw [integral_dirac, Real.norm_of_nonneg (hind_nn x)]
    rw [heq]
    exact hsum.summable
  have hint : Integrable (A.indicator f) Measure.count :=
    integrable_sum_measure (fun _ ↦ integrable_dirac (by simp)) hnorm_sum
  have hhas : HasSum (A.indicator f) (∫ x, A.indicator f x ∂Measure.count) := by
    simpa [Measure.count, integral_dirac] using hasSum_integral_measure hint
  rw [← integral_indicator hA]
  exact hhas.unique hsum

private lemma continuous_uncurry_of_discrete_left {Y Θ : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] [TopologicalSpace Θ] {f : Y → Θ → ℝ}
    (hf : ∀ y : Y, Continuous fun θ ↦ f y θ) :
    Continuous f.uncurry := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, θ₀⟩
  have hnhds : ({y₀} : Set Y) ×ˢ (Set.univ : Set Θ) ∈ 𝓝 (y₀, θ₀) := by
    rw [nhds_prod_eq, nhds_discrete]
    exact Filter.prod_mem_prod (Filter.mem_pure.mpr rfl) Filter.univ_mem
  refine (((hf y₀).comp continuous_snd).continuousAt).congr (Filter.mem_of_superset hnhds ?_)
  rintro ⟨y, θ⟩ ⟨hy, -⟩
  rcases Set.mem_singleton_iff.mp hy with rfl
  rfl

private lemma pow_le_pow_mul_one_sub_pow {δ q : ℝ} {x k κ : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hq₀ : δ ≤ q) (hq₁ : δ ≤ 1 - q) (hx : x ≤ k) (hk : k ≤ κ) :
    δ ^ κ ≤ q ^ x * (1 - q) ^ (k - x) := by
  have hq_nn : 0 ≤ q := hδ₀.le.trans hq₀
  calc δ ^ κ
      ≤ δ ^ k := pow_le_pow_of_le_one hδ₀.le hδ₁ hk
    _ = δ ^ (x + (k - x)) := by rw [Nat.add_sub_of_le hx]
    _ = δ ^ x * δ ^ (k - x) := pow_add δ x (k - x)
    _ ≤ q ^ x * (1 - q) ^ (k - x) :=
        mul_le_mul (pow_le_pow_left₀ hδ₀.le hq₀ x)
          (pow_le_pow_left₀ hδ₀.le hq₁ (k - x)) (pow_nonneg hδ₀.le _) (pow_nonneg hq_nn _)

private lemma sum_one_sub_pow_mul (K : ℕ) (π : ℝ) :
    ∑ k ∈ Finset.range K, (1 - π) ^ k * π = 1 - (1 - π) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_choose_pow_one_sub_pow (k : ℕ) (p : ℝ) :
    ∑ x ∈ Finset.range (k + 1), (k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x) = 1 := by
  calc ∑ x ∈ Finset.range (k + 1), (k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x)
      = ∑ x ∈ Finset.range (k + 1), p ^ x * (1 - p) ^ (k - x) * (k.choose x : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
    _ = 1 := by ring

private lemma sum_div_mul_choose_pow_one_sub_pow {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    ∑ x ∈ Finset.range (k + 1),
      ((x : ℝ) / (k : ℝ)) * ((k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x)) = p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hcongr : ∑ j ∈ Finset.range (m + 1),
      (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1))) =
      ∑ j ∈ Finset.range (m + 1),
        p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hchoose : (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
    have hdiv : (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1).choose (j + 1) : ℝ) =
        (m.choose j : ℝ) := by
      rw [div_mul_eq_mul_div, mul_comm, hchoose, mul_div_cancel_left₀ _ hm_ne]
    rw [Nat.succ_sub_succ, pow_succ]
    calc (((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (((m + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j))
        = ((((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1).choose (j + 1) : ℝ)) *
            (p * p ^ j * (1 - p) ^ (m - j)) := by ring
      _ = p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by rw [hdiv]; ring
  rw [hcongr, ← Finset.mul_sum, sum_choose_pow_one_sub_pow, mul_one]

private lemma sum_Icc_choose_pow_one_sub_pow (κ : ℕ) (π : ℝ) :
    ∑ k ∈ Finset.Icc 1 κ, (κ.choose k : ℝ) * π ^ k * (1 - π) ^ (κ - k) = 1 - (1 - π) ^ κ := by
  have hsplit : Finset.range (κ + 1) = insert 0 (Finset.Icc 1 κ) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have htot := sum_choose_pow_one_sub_pow κ π
  rw [hsplit, Finset.sum_insert (by simp)] at htot
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at htot
  linarith

private lemma hasSum_poissonPMF (lam : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) 1 := by
  have hexp : HasSum (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable lam).hasSum
  have hmul := hexp.mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  exact hmul.congr_fun fun _ ↦ by ring

private lemma hasSum_mul_poissonPMF (lam : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hbase := (hasSum_poissonPMF lam).mul_left lam
  rw [mul_one] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  field_simp [hm_ne, (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0)]

private lemma hasSum_prod_snd_of_nonneg {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {r : ℝ}
    (hf_nn : ∀ p, 0 ≤ f p) (hfib : ∀ k, HasSum (fun x ↦ f (x, k)) (g k)) (hg : HasSum g r) :
    HasSum f r := by
  let f' : ℕ × ℕ → ℝ := fun p ↦ f p.swap
  have hfg : (fun k ↦ ∑' x, f' (k, x)) = g := funext fun k ↦ (hfib k).tsum_eq
  have hf'_sum : Summable f' := by
    rw [summable_prod_of_nonneg (fun p ↦ hf_nn p.swap)]
    exact ⟨fun k ↦ (hfib k).summable, hfg.symm ▸ hg.summable⟩
  have hf'_has : HasSum f' r := by
    have h1 : HasSum (fun k ↦ ∑' x, f' (k, x)) (∑' p, f' p) :=
      hf'_sum.hasSum.prod_fiberwise fun k ↦ (hfib k).summable.hasSum
    rw [hfg] at h1
    exact h1.unique hg ▸ hf'_sum.hasSum
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp hf'_has

end PrivateHelpers

/-! ### Callback survey model -/

section CallbackSurvey

/-- Discrete uniform structure on `Option (Fin S × Fin K)` for callback survey outcomes. -/
scoped instance instUniformSpaceOptionFinProd (S K : ℕ) :
    UniformSpace (Option (Fin S × Fin K)) := ⊥

/-- Discrete uniformity class witness on `Option (Fin S × Fin K)`. -/
scoped instance instDiscreteUniformityOptionFinProd (S K : ℕ) :
    DiscreteUniformity (Option (Fin S × Fin K)) := ⟨rfl⟩

/-- Discrete measurable-space structure on `Option (Fin S × Fin K)`. -/
scoped instance instMeasurableSpaceOptionFinProd (S K : ℕ) :
    MeasurableSpace (Option (Fin S × Fin K)) := ⊤

/-- Every subset of `Option (Fin S × Fin K)` is measurable under the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceOptionFinProd (S K : ℕ) :
    DiscreteMeasurableSpace (Option (Fin S × Fin K)) := ⟨fun _ ↦ trivial⟩

/-- Compatibility between the discrete topology and discrete σ-algebra on
`Option (Fin S × Fin K)`. -/
scoped instance instBorelSpaceOptionFinProd (S K : ℕ) :
    BorelSpace (Option (Fin S × Fin K)) :=
  ⟨borel_eq_top_of_discrete.symm⟩

/-- Total number of observed outcomes `K * S + 1` in a callback survey with `S` categorical
responses, up to `K` callback attempts, and one nonresponse outcome `none`. -/
theorem card_callbackOutcome (S K : ℕ) :
    Fintype.card (Option (Fin S × Fin K)) = K * S + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Set of observed responses `{y | y.isSome}` in the `K`-attempt callback survey model. -/
def callbackResponseSet (S K : ℕ) : Set (Option (Fin S × Fin K)) :=
  {y | y.isSome}

/-- Unfolding lemma for `callbackResponseSet`. -/
lemma callbackResponseSet_def (S K : ℕ) :
    callbackResponseSet S K = {y | y.isSome} := by rfl

@[simp, grind =]
lemma mem_callbackResponseSet {S K : ℕ} {y : Option (Fin S × Fin K)} :
    y ∈ callbackResponseSet S K ↔ y.isSome := by rfl

/-- Finiteness of `callbackResponseSet S K`. -/
theorem finite_callbackResponseSet (S K : ℕ) :
    (callbackResponseSet S K).Finite :=
  Set.toFinite _

/-- Probability mass function of the `K`-attempt callback survey model with parameter
`θ = (π, p) : ℝ × (Fin S → ℝ)`, assigning `p x * (1 - π) ^ k * π` to categorical response `x` on
attempt `k + 1` (`some (x, k)`) and `(1 - π) ^ K` to `none`. -/
def callbackSurveyPMF {S K : ℕ} (y : Option (Fin S × Fin K)) (θ : ℝ × (Fin S → ℝ)) : ℝ :=
  match y with
  | some (x, k) => θ.2 x * (1 - θ.1) ^ (k : ℕ) * θ.1
  | none => (1 - θ.1) ^ K

/-- Unfolding lemma for `callbackSurveyPMF`. -/
lemma callbackSurveyPMF_def {S K : ℕ} (y : Option (Fin S × Fin K)) (θ : ℝ × (Fin S → ℝ)) :
    callbackSurveyPMF y θ =
      match y with
      | some (x, k) => θ.2 x * (1 - θ.1) ^ (k : ℕ) * θ.1
      | none => (1 - θ.1) ^ K := by rfl

@[simp, grind =]
lemma callbackSurveyPMF_some {S K : ℕ} (x : Fin S) (k : Fin K) (θ : ℝ × (Fin S → ℝ)) :
    callbackSurveyPMF (some (x, k)) θ = θ.2 x * (1 - θ.1) ^ (k : ℕ) * θ.1 := by rfl

@[simp, grind =]
lemma callbackSurveyPMF_none {S K : ℕ} (θ : ℝ × (Fin S → ℝ)) :
    callbackSurveyPMF (S := S) (K := K) none θ = (1 - θ.1) ^ K := by rfl

/-- Coordinate indicator score equal to `1` on observed outcome `some (s, k)` and `0` otherwise. -/
def callbackCoordScore {S K : ℕ} (s : Fin S) (y : Option (Fin S × Fin K)) : ℝ :=
  match y with
  | some (x, _) => if x = s then 1 else 0
  | none => 0

/-- Unfolding lemma for `callbackCoordScore`. -/
lemma callbackCoordScore_def {S K : ℕ} (s : Fin S) (y : Option (Fin S × Fin K)) :
    callbackCoordScore s y =
      match y with
      | some (x, _) => if x = s then 1 else 0
      | none => 0 := by rfl

@[simp, grind =]
lemma callbackCoordScore_some {S K : ℕ} (s x : Fin S) (k : Fin K) :
    callbackCoordScore (K := K) s (some (x, k)) = if x = s then 1 else 0 := by rfl

@[simp, grind =]
lemma callbackCoordScore_none {S K : ℕ} (s : Fin S) :
    callbackCoordScore (K := K) s none = 0 := by rfl

/-- When the categorical probabilities sum to `1` (`∑ x, θ.2 x = 1`), the callback response
probability over `callbackResponseSet S K` equals `1 - (1 - θ.1) ^ K`. -/
theorem responseProb_callbackSurveyPMF {S K : ℕ} {θ : ℝ × (Fin S → ℝ)}
    (hsum : ∑ x, θ.2 x = 1) :
    responseProb Measure.count (callbackSurveyPMF (S := S) (K := K))
      (callbackResponseSet S K) θ = 1 - (1 - θ.1) ^ K := by
  rw [responseProb_def, ← integral_indicator MeasurableSet.of_discrete, integral_count,
    Fintype.sum_option, Set.indicator_of_notMem (by simp), zero_add]
  have hprod : ∑ p : Fin S × Fin K,
      (callbackResponseSet S K).indicator (fun z ↦ callbackSurveyPMF z θ) (some p) =
      (∑ x : Fin S, θ.2 x) * ∑ k : Fin K, (1 - θ.1) ^ (k : ℕ) * θ.1 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Set.indicator_of_mem (by simp), callbackSurveyPMF_some, mul_assoc]
  rw [hprod, hsum, one_mul, Fin.sum_univ_eq_sum_range (fun k ↦ (1 - θ.1) ^ k * θ.1) K]
  exact sum_one_sub_pow_mul K θ.1

/-- Under `1 - (1 - θ.1) ^ K ≠ 0` and `∑ x, θ.2 x = 1`, the conditional response mean of
`callbackCoordScore s` equals the `s`-th outcome probability `θ.2 s`. -/
theorem condResponseMean_callbackSurveyPMF {S K : ℕ} (s : Fin S) {θ : ℝ × (Fin S → ℝ)}
    (hne : 1 - (1 - θ.1) ^ K ≠ 0) (hsum : ∑ x, θ.2 x = 1) :
    condResponseMean Measure.count (callbackSurveyPMF (S := S) (K := K))
      (callbackResponseSet S K) (callbackCoordScore s) θ = θ.2 s := by
  rw [condResponseMean_eq_div MeasurableSet.of_discrete, responseProb_callbackSurveyPMF hsum,
    ← integral_indicator MeasurableSet.of_discrete, integral_count, Fintype.sum_option,
    Set.indicator_of_notMem (by simp), zero_add]
  have hnum : ∑ p : Fin S × Fin K,
      (callbackResponseSet S K).indicator
        (fun y ↦ callbackCoordScore s y * callbackSurveyPMF y θ) (some p) =
      θ.2 s * (1 - (1 - θ.1) ^ K) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin S,
        ∑ k : Fin K, (callbackResponseSet S K).indicator
          (fun y ↦ callbackCoordScore s y * callbackSurveyPMF y θ) (some (x, k)) =
        if x = s then θ.2 s * (1 - (1 - θ.1) ^ K) else 0 := fun x ↦ by
      by_cases hxs : x = s
      · subst hxs
        simp only [↓reduceIte, mem_callbackResponseSet, Option.isSome_some,
          Set.indicator_of_mem, callbackCoordScore_some, one_mul, callbackSurveyPMF_some,
          mul_assoc, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - θ.1) ^ k * θ.1) K, sum_one_sub_pow_mul]
      · simp [hxs]
    simp_rw [hinner]
    simp
  rw [hnum, mul_div_cancel_right₀ _ hne]

/-- Compact interior parameter subtype for the `S`-category callback survey model with margin
`δ`: `δ ≤ π ≤ 1 - δ`, `∀ x, δ ≤ p x`, and `∑ x, p x = 1`. -/
abbrev CallbackParam (S : ℕ) (δ : ℝ) : Type :=
  {θ : ℝ × (Fin S → ℝ) // δ ≤ θ.1 ∧ θ.1 ≤ 1 - δ ∧ (∀ x, δ ≤ θ.2 x) ∧ ∑ x, θ.2 x = 1}

/-- The interior callback parameter space `CallbackParam S δ` is nonempty whenever `1 ≤ S`,
`δ ≤ 1 / 2`, and `(S : ℝ) * δ ≤ 1`. -/
theorem nonempty_callbackParam {S : ℕ} {δ : ℝ}
    (hS : 1 ≤ S) (hδ : δ ≤ 1 / 2) (hSδ : (S : ℝ) * δ ≤ 1) :
    Nonempty (CallbackParam S δ) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  refine ⟨⟨(1 / 2, fun _ ↦ 1 / (S : ℝ)), hδ, by linarith,
    fun _ ↦ (le_div_iff₀ hS_pos).mpr (by linarith), ?_⟩⟩
  simp [Finset.sum_const, div_eq_inv_mul, hS_pos.ne']

/-- Conditional-mean regularity of the `s`-th categorical probability `θ ↦ θ.1.2 s` in the
callback survey model over `CallbackParam S δ` when `1 ≤ K` and `0 < δ`. -/
theorem isConditionalMeanRegular_callbackSurvey {S K : ℕ} {δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (s : Fin S) :
    IsConditionalMeanRegular Measure.count
      (fun y (θ : CallbackParam S δ) ↦ callbackSurveyPMF (K := K) y θ.1)
      (callbackResponseSet S K) (fun θ ↦ θ.1.2 s) := by
  have hcont_sum : ∀ u : Finset (Fin S),
      Continuous fun θ : ℝ × (Fin S → ℝ) ↦ ∑ x ∈ u, θ.2 x := by
    classical
    intro u
    induction u using Finset.induction_on with
    | empty => exact continuous_const
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (by fun_prop : Continuous fun θ : ℝ × (Fin S → ℝ) ↦ θ.2 a).add ih
  have hparam_comp : IsCompact
      {θ : ℝ × (Fin S → ℝ) | δ ≤ θ.1 ∧ θ.1 ≤ 1 - δ ∧ (∀ x, δ ≤ θ.2 x) ∧ ∑ x, θ.2 x = 1} := by
    let box : Set (ℝ × (Fin S → ℝ)) :=
      Set.Icc δ (1 - δ) ×ˢ Set.univ.pi (fun _ : Fin S ↦ Set.Icc δ 1)
    have hbox_comp : IsCompact box :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hsub : {θ : ℝ × (Fin S → ℝ) |
        δ ≤ θ.1 ∧ θ.1 ≤ 1 - δ ∧ (∀ x, δ ≤ θ.2 x) ∧ ∑ x, θ.2 x = 1} ⊆ box := by
      rintro ⟨π, p⟩ ⟨hπ₀, hπ₁, hp, hsum⟩
      refine ⟨⟨hπ₀, hπ₁⟩, fun x _ ↦ ⟨hp x, ?_⟩⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun z _ ↦ hδ.le.trans (hp z)) (Finset.mem_univ x)
    have hclosed : IsClosed {θ : ℝ × (Fin S → ℝ) |
        δ ≤ θ.1 ∧ θ.1 ≤ 1 - δ ∧ (∀ x, δ ≤ θ.2 x) ∧ ∑ x, θ.2 x = 1} := by
      have h1 : IsClosed {θ : ℝ × (Fin S → ℝ) | δ ≤ θ.1} :=
        isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {θ : ℝ × (Fin S → ℝ) | θ.1 ≤ 1 - δ} :=
        isClosed_le continuous_fst continuous_const
      have h3 : IsClosed {θ : ℝ × (Fin S → ℝ) | ∀ x, δ ≤ θ.2 x} := by
        simpa only [Set.ofPred_forall] using isClosed_iInter fun x ↦
          isClosed_le continuous_const
            (by fun_prop : Continuous fun θ : ℝ × (Fin S → ℝ) ↦ θ.2 x)
      have h4 : IsClosed {θ : ℝ × (Fin S → ℝ) | ∑ x, θ.2 x = 1} :=
        isClosed_eq (hcont_sum Finset.univ) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hbox_comp.of_isClosed_subset hclosed hsub
  have : CompactSpace (CallbackParam S δ) := isCompact_iff_compactSpace.mp hparam_comp
  have hA_fin := finite_callbackResponseSet S K
  have hcont : Continuous
      (fun y (θ : CallbackParam S δ) ↦ callbackSurveyPMF (K := K) y θ.1).uncurry := by
    refine continuous_uncurry_of_discrete_left fun y ↦ ?_
    cases y with
    | none => simp_rw [callbackSurveyPMF_none]; fun_prop
    | some p => rcases p with ⟨x, k⟩; simp_rw [callbackSurveyPMF_some]; fun_prop
  set c₀ : ℝ := min δ 1
  have hc₀_pos : 0 < c₀ := lt_min hδ zero_lt_one
  have hc₀_le_one : c₀ ≤ 1 := min_le_right δ 1
  have hc₀_le_δ : c₀ ≤ δ := min_le_left δ 1
  refine IsConditionalMeanRegular.of_isCompact
    hA_fin.isCompact hA_fin.measurableSet (Measure.count_apply_lt_top.mpr hA_fin)
    hcont.continuousOn ⟨c₀ ^ (K + 2), pow_pos hc₀_pos _, ?_⟩
    (h := callbackCoordScore s) continuous_of_discreteTopology ?_ ?_
  · rintro y hy θ
    rcases Option.isSome_iff_exists.mp hy with ⟨⟨x, k⟩, rfl⟩
    obtain ⟨hπ₀, hπ₁, hp, -⟩ := θ.2
    have hpx : c₀ ≤ θ.1.2 x := hc₀_le_δ.trans (hp x)
    have h1π : c₀ ≤ 1 - θ.1.1 := hc₀_le_δ.trans (by linarith)
    have hπ : c₀ ≤ θ.1.1 := hc₀_le_δ.trans hπ₀
    have hk_pow : c₀ ^ K ≤ (1 - θ.1.1) ^ (k : ℕ) :=
      (pow_le_pow_of_le_one hc₀_pos.le hc₀_le_one k.isLt.le).trans
        (pow_le_pow_left₀ hc₀_pos.le h1π (k : ℕ))
    have hpx_nn : 0 ≤ θ.1.2 x := hc₀_pos.le.trans hpx
    have h1π_pow_nn : 0 ≤ (1 - θ.1.1) ^ (k : ℕ) := (pow_pos hc₀_pos K).le.trans hk_pow
    rw [callbackSurveyPMF_some]
    calc c₀ ^ (K + 2)
        = (c₀ * c₀ ^ K) * c₀ := by ring
      _ ≤ (θ.1.2 x * (1 - θ.1.1) ^ (k : ℕ)) * θ.1.1 :=
          mul_le_mul (mul_le_mul hpx hk_pow (pow_nonneg hc₀_pos.le K) hpx_nn)
            hπ hc₀_pos.le (mul_nonneg hpx_nn h1π_pow_nn)
      _ = θ.1.2 x * (1 - θ.1.1) ^ (k : ℕ) * θ.1.1 := by ring
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    cases y with
    | none => simp
    | some p =>
      rcases p with ⟨x, k⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, callbackCoordScore_some]
      split_ifs <;> simp
  · intro θ
    obtain ⟨hπ₀, hπ₁, -, hsum⟩ := θ.2
    have hpow_lt : (1 - θ.1.1) ^ K < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (Nat.ne_of_gt hK)
    rw [condResponseMean_comp_param Measure.count (callbackSurveyPMF (S := S) (K := K))
      (callbackResponseSet S K) (callbackCoordScore s) Subtype.val θ,
      condResponseMean_callbackSurveyPMF s (by linarith) hsum]

end CallbackSurvey

/-! ### Stratified Binomial-Binomial model -/

section BinomStratum

/-- Response region `{y : ℕ × ℕ | 1 ≤ y.2 ∧ y.2 ≤ κ ∧ y.1 ≤ y.2}` for a stratum of size `κ`,
recording `(unemployed responders, total responders)` when at least one response is obtained. -/
def binomStratumResponseSet (κ : ℕ) : Set (ℕ × ℕ) :=
  {y | 1 ≤ y.2 ∧ y.2 ≤ κ ∧ y.1 ≤ y.2}

/-- Unfolding lemma for `binomStratumResponseSet`. -/
lemma binomStratumResponseSet_def (κ : ℕ) :
    binomStratumResponseSet κ = {y | 1 ≤ y.2 ∧ y.2 ≤ κ ∧ y.1 ≤ y.2} := by rfl

@[simp, grind =]
lemma mem_binomStratumResponseSet {κ : ℕ} {y : ℕ × ℕ} :
    y ∈ binomStratumResponseSet κ ↔ 1 ≤ y.2 ∧ y.2 ≤ κ ∧ y.1 ≤ y.2 := by rfl

private def binomStratumFinset (κ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (κ + 1) ×ˢ Finset.Icc 1 κ).filter fun y ↦ y.1 ≤ y.2

private lemma coe_binomStratumFinset (κ : ℕ) :
    (binomStratumFinset κ : Set (ℕ × ℕ)) = binomStratumResponseSet κ := by
  ext ⟨x, k⟩
  simp only [Finset.mem_coe, binomStratumFinset, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, mem_binomStratumResponseSet]
  omega

/-- Finiteness of `binomStratumResponseSet κ`. -/
theorem finite_binomStratumResponseSet (κ : ℕ) :
    (binomStratumResponseSet κ).Finite := by
  rw [← coe_binomStratumFinset]
  exact Finset.finite_toSet _

/-- Joint Binomial-Binomial stratum PMF for `(x, k) : ℕ × ℕ` with stratum size `κ` and parameter
`θ = (π, p)`, where `k ~ Binomial(κ, π)` and `x | k ~ Binomial(k, p)`. -/
noncomputable def binomStratumPMF (κ : ℕ) (y : ℕ × ℕ) (θ : ℝ × ℝ) : ℝ :=
  if y.2 ≤ κ ∧ y.1 ≤ y.2 then
    (κ.choose y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
      (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1)
  else 0

/-- Unfolding lemma for `binomStratumPMF`. -/
lemma binomStratumPMF_def (κ : ℕ) (y : ℕ × ℕ) (θ : ℝ × ℝ) :
    binomStratumPMF κ y θ =
      if y.2 ≤ κ ∧ y.1 ≤ y.2 then
        (κ.choose y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
          (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1)
      else 0 := by rfl

@[simp, grind =]
lemma binomStratumPMF_of_le {κ : ℕ} {y : ℕ × ℕ} (hk : y.2 ≤ κ) (hx : y.1 ≤ y.2) (θ : ℝ × ℝ) :
    binomStratumPMF κ y θ =
      (κ.choose y.2 : ℝ) * θ.1 ^ y.2 * (1 - θ.1) ^ (κ - y.2) *
        (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1) := by
  simp [binomStratumPMF, hk, hx]

@[simp, grind =]
lemma binomStratumPMF_of_gt_cap {κ : ℕ} {y : ℕ × ℕ} (hk : κ < y.2) (θ : ℝ × ℝ) :
    binomStratumPMF κ y θ = 0 := by
  simp [binomStratumPMF, hk.not_ge]

@[simp, grind =]
lemma binomStratumPMF_of_fst_gt_snd {κ : ℕ} {y : ℕ × ℕ} (hx : y.2 < y.1) (θ : ℝ × ℝ) :
    binomStratumPMF κ y θ = 0 := by
  simp [binomStratumPMF, hx.not_ge]

/-- Observed within-stratum responder proportion `(y.1 : ℝ) / (y.2 : ℝ)`. -/
noncomputable def stratumPropScore (y : ℕ × ℕ) : ℝ :=
  (y.1 : ℝ) / (y.2 : ℝ)

/-- Unfolding lemma for `stratumPropScore`. -/
lemma stratumPropScore_def (y : ℕ × ℕ) :
    stratumPropScore y = (y.1 : ℝ) / (y.2 : ℝ) := by rfl

@[simp, grind =]
lemma stratumPropScore_apply (y : ℕ × ℕ) :
    stratumPropScore y = (y.1 : ℝ) / (y.2 : ℝ) := by rfl

private lemma sum_binomStratumFinset (κ : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ y ∈ binomStratumFinset κ, F y =
      ∑ k ∈ Finset.Icc 1 κ, ∑ x ∈ Finset.range (k + 1), F (x, k) := by
  rw [binomStratumFinset, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k + 1 ≤ κ + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hk).2 1
  rw [← Finset.sum_subset (Finset.range_mono hk_le)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    simp [hxk]
  · intro x _ hx_not
    have hnot : ¬ x ≤ k := fun hxk ↦ hx_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hxk))
    simp [hnot]

/-- For all `(π, p) : ℝ × ℝ`, the probability of obtaining at least one responder in a stratum of
size `κ` under `binomStratumPMF κ` equals `1 - (1 - π) ^ κ`. -/
theorem responseProb_binomStratumPMF (κ : ℕ) (π p : ℝ) :
    responseProb Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ) (π, p) =
      1 - (1 - π) ^ κ := by
  rw [responseProb_def, ← coe_binomStratumFinset, setIntegral_count_finset, sum_binomStratumFinset]
  have hinner : ∀ k ∈ Finset.Icc 1 κ,
      ∑ x ∈ Finset.range (k + 1), binomStratumPMF κ (x, k) (π, p) =
        (κ.choose k : ℝ) * π ^ k * (1 - π) ^ (κ - k) := fun k hk ↦ by
    have hk_le : k ≤ κ := (Finset.mem_Icc.mp hk).2
    have hcongr : ∑ x ∈ Finset.range (k + 1), binomStratumPMF κ (x, k) (π, p) =
        ∑ x ∈ Finset.range (k + 1),
          ((κ.choose k : ℝ) * π ^ k * (1 - π) ^ (κ - k)) *
            ((k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [binomStratumPMF_of_le hk_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]; ring
    rw [hcongr, ← Finset.mul_sum, sum_choose_pow_one_sub_pow, mul_one]
  rw [Finset.sum_congr rfl hinner, sum_Icc_choose_pow_one_sub_pow]

/-- At the zero-responder outcome `(0, 0) ∉ binomStratumResponseSet κ`, the censored density
`censoredDensity` of `binomStratumPMF κ` evaluates to the nonresponse mass `(1 - π) ^ κ`. -/
theorem censoredDensity_binomStratumPMF_zero (κ : ℕ) (π p : ℝ) :
    censoredDensity Measure.count (binomStratumPMF κ)
      (binomStratumResponseSet κ) (0, 0) (π, p) = (1 - π) ^ κ := by
  have h00 : (0, 0) ∉ binomStratumResponseSet κ := by simp
  rw [censoredDensity_of_notMem h00, ← integral_indicator MeasurableSet.of_discrete]
  have hind : (binomStratumResponseSet κ)ᶜ.indicator (fun z ↦ binomStratumPMF κ z (π, p)) =
      (({(0, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).indicator
        (fun z ↦ binomStratumPMF κ z (π, p)) := by
    ext ⟨x, k⟩
    by_cases hzk : k = 0 ∧ x = 0
    · rcases hzk with ⟨rfl, rfl⟩; simp
    · have hnot00 : (x, k) ∉ (({(0, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
      rw [Set.indicator_of_notMem hnot00]
      by_cases hmem : (x, k) ∈ binomStratumResponseSet κ
      · exact Set.indicator_of_notMem (by simp [hmem]) _
      · rw [Set.indicator_of_mem (Set.mem_compl hmem)]
        simp only [mem_binomStratumResponseSet, not_and_or, not_le] at hmem
        rcases hmem with hk0 | hk_gt | hx_gt
        · obtain rfl : k = 0 := by omega
          exact binomStratumPMF_of_fst_gt_snd (by omega : 0 < x) (π, p)
        · exact binomStratumPMF_of_gt_cap hk_gt (π, p)
        · exact binomStratumPMF_of_fst_gt_snd hx_gt (π, p)
  rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_count_finset]
  simp

/-- When `1 - (1 - π) ^ κ ≠ 0`, the conditional response mean of `stratumPropScore` under
`binomStratumPMF κ` over `binomStratumResponseSet κ` equals `p`. -/
theorem condResponseMean_binomStratumPMF {κ : ℕ} {π p : ℝ} (hne : 1 - (1 - π) ^ κ ≠ 0) :
    condResponseMean Measure.count (binomStratumPMF κ) (binomStratumResponseSet κ)
      stratumPropScore (π, p) = p := by
  rw [condResponseMean_eq_div MeasurableSet.of_discrete, responseProb_binomStratumPMF,
    ← coe_binomStratumFinset, setIntegral_count_finset, sum_binomStratumFinset]
  have hinner : ∀ k ∈ Finset.Icc 1 κ,
      ∑ x ∈ Finset.range (k + 1), stratumPropScore (x, k) * binomStratumPMF κ (x, k) (π, p) =
        p * ((κ.choose k : ℝ) * π ^ k * (1 - π) ^ (κ - k)) := fun k hk ↦ by
    obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk
    have hcongr : ∑ x ∈ Finset.range (k + 1),
        stratumPropScore (x, k) * binomStratumPMF κ (x, k) (π, p) =
        ∑ x ∈ Finset.range (k + 1),
          ((κ.choose k : ℝ) * π ^ k * (1 - π) ^ (κ - k)) *
            (((x : ℝ) / (k : ℝ)) * ((k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x))) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [stratumPropScore_apply,
          binomStratumPMF_of_le hk_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
        ring
    rw [hcongr, ← Finset.mul_sum, sum_div_mul_choose_pow_one_sub_pow hk1, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Icc_choose_pow_one_sub_pow,
    mul_div_cancel_right₀ _ hne]

/-- Compact interior parameter square `[δ, 1 - δ] × [δ, 1 - δ]` for the stratified
Binomial-Binomial model. -/
abbrev BinomStratumParam (δ : ℝ) : Type :=
  ↥(Set.Icc δ (1 - δ) ×ˢ Set.Icc δ (1 - δ))

/-- `BinomStratumParam δ` is nonempty whenever `δ ≤ 1 / 2`. -/
theorem nonempty_binomStratumParam {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    Nonempty (BinomStratumParam δ) :=
  ⟨⟨(1 / 2, 1 / 2), ⟨hδ, by linarith⟩, ⟨hδ, by linarith⟩⟩⟩

private noncomputable def boundedStratumPropScore (y : ℕ × ℕ) : ℝ :=
  if y.1 ≤ y.2 then stratumPropScore y else 0

private lemma isBounded_range_boundedStratumPropScore :
    Bornology.IsBounded (Set.range boundedStratumPropScore) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
  rintro _ ⟨⟨x, k⟩, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, boundedStratumPropScore,
    stratumPropScore_apply]
  split_ifs with hxk
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))).mpr (Nat.cast_le.mpr hxk)
  · simp

/-- Conditional-mean regularity of `(π, p) ↦ p` in the stratified Binomial-Binomial model over
`BinomStratumParam δ` when `1 ≤ κ` and `0 < δ < 1 / 2`. -/
theorem isConditionalMeanRegular_binomStratum {κ : ℕ} {δ : ℝ}
    (hκ : 1 ≤ κ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    IsConditionalMeanRegular Measure.count
      (fun y (θ : BinomStratumParam δ) ↦ binomStratumPMF κ y θ.1)
      (binomStratumResponseSet κ) (fun θ ↦ θ.1.2) := by
  have : CompactSpace (BinomStratumParam δ) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hA_fin := finite_binomStratumResponseSet κ
  have hcont : Continuous
      (fun y (θ : BinomStratumParam δ) ↦ binomStratumPMF κ y θ.1).uncurry := by
    refine continuous_uncurry_of_discrete_left fun y ↦ ?_
    by_cases hy : y.2 ≤ κ ∧ y.1 ≤ y.2
    · simp_rw [binomStratumPMF_of_le hy.1 hy.2]; fun_prop
    · have hzero : ∀ θ : BinomStratumParam δ, binomStratumPMF κ y θ.1 = 0 :=
        fun _ ↦ by simp [binomStratumPMF, hy]
      simp_rw [hzero]; exact continuous_const
  have hδ_le_one : δ ≤ 1 := by linarith
  refine IsConditionalMeanRegular.of_isCompact
    hA_fin.isCompact hA_fin.measurableSet (Measure.count_apply_lt_top.mpr hA_fin)
    hcont.continuousOn ⟨δ ^ (2 * κ), pow_pos hδ₀ _, ?_⟩
    (h := boundedStratumPropScore) continuous_of_discreteTopology
    isBounded_range_boundedStratumPropScore ?_
  · rintro ⟨x, k⟩ hy θ
    obtain ⟨_, hk_le, hx_le⟩ := mem_binomStratumResponseSet.mp hy
    obtain ⟨⟨hπ₀, hπ₁⟩, ⟨hp₀, hp₁⟩⟩ := θ.2
    rw [binomStratumPMF_of_le hk_le hx_le]
    have hck : (1 : ℝ) ≤ (κ.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk_le
    have hcx : (1 : ℝ) ≤ (k.choose x : ℝ) := by exact_mod_cast Nat.choose_pos hx_le
    have hpow_π := pow_le_pow_mul_one_sub_pow hδ₀ hδ_le_one hπ₀ (by linarith) hk_le le_rfl
    have hpow_p := pow_le_pow_mul_one_sub_pow hδ₀ hδ_le_one hp₀ (by linarith) hx_le hk_le
    have hterm1 : δ ^ κ ≤ (κ.choose k : ℝ) * (θ.1.1 ^ k * (1 - θ.1.1) ^ (κ - k)) := by
      simpa only [one_mul] using mul_le_mul hck hpow_π (pow_nonneg hδ₀.le _) (Nat.cast_nonneg _)
    have hterm2 : δ ^ κ ≤ (k.choose x : ℝ) * (θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x)) := by
      simpa only [one_mul] using mul_le_mul hcx hpow_p (pow_nonneg hδ₀.le _) (Nat.cast_nonneg _)
    calc δ ^ (2 * κ)
        = δ ^ κ * δ ^ κ := by rw [two_mul, pow_add]
      _ ≤ ((κ.choose k : ℝ) * (θ.1.1 ^ k * (1 - θ.1.1) ^ (κ - k))) *
            ((k.choose x : ℝ) * (θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x))) :=
          mul_le_mul hterm1 hterm2 (pow_nonneg hδ₀.le _) ((pow_nonneg hδ₀.le κ).trans hterm1)
      _ = (κ.choose k : ℝ) * θ.1.1 ^ k * (1 - θ.1.1) ^ (κ - k) *
            (k.choose x : ℝ) * θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x) := by ring
  · intro θ
    obtain ⟨⟨hπ₀, hπ₁⟩, -⟩ := θ.2
    have hpow_lt : (1 - θ.1.1) ^ κ < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (Nat.ne_of_gt hκ)
    rw [condResponseMean_comp_param Measure.count (binomStratumPMF κ)
      (binomStratumResponseSet κ) boundedStratumPropScore Subtype.val θ]
    have hcongr : condResponseMean Measure.count (binomStratumPMF κ)
        (binomStratumResponseSet κ) boundedStratumPropScore θ.1 =
        condResponseMean Measure.count (binomStratumPMF κ)
          (binomStratumResponseSet κ) stratumPropScore θ.1 := by
      rw [condResponseMean_def, condResponseMean_def]
      exact setIntegral_congr_fun MeasurableSet.of_discrete fun y hy ↦ by
        simp [boundedStratumPropScore, hy.2.2]
    rw [hcongr, condResponseMean_binomStratumPMF (by linarith)]

end BinomStratum

/-! ### Poisson-Binomial convenience-sample model and count-cap regularity -/

section PoissonStratum

/-- Untruncated response region `{y : ℕ × ℕ | 1 ≤ y.2 ∧ y.1 ≤ y.2}` for the Poisson-Binomial
convenience-sample model. -/
def poissonResponseSet : Set (ℕ × ℕ) :=
  {y | 1 ≤ y.2 ∧ y.1 ≤ y.2}

/-- Unfolding lemma for `poissonResponseSet`. -/
lemma poissonResponseSet_def :
    poissonResponseSet = {y | 1 ≤ y.2 ∧ y.1 ≤ y.2} := by rfl

@[simp, grind =]
lemma mem_poissonResponseSet {y : ℕ × ℕ} :
    y ∈ poissonResponseSet ↔ 1 ≤ y.2 ∧ y.1 ≤ y.2 := by rfl

/-- `poissonResponseSet` is countably infinite. -/
theorem infinite_poissonResponseSet : poissonResponseSet.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (0, n + 1))
    (fun _ _ h ↦ by simpa using h) (fun _ ↦ by simp)

/-- Joint Poisson-Binomial stratum PMF for `(x, k) : ℕ × ℕ` with parameter `θ = (λ, p)`, where
`k ~ Poisson(λ)` and `x | k ~ Binomial(k, p)`. -/
noncomputable def poissonStratumPMF (y : ℕ × ℕ) (θ : ℝ × ℝ) : ℝ :=
  if y.1 ≤ y.2 then
    Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
      (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1)
  else 0

/-- Unfolding lemma for `poissonStratumPMF`. -/
lemma poissonStratumPMF_def (y : ℕ × ℕ) (θ : ℝ × ℝ) :
    poissonStratumPMF y θ =
      if y.1 ≤ y.2 then
        Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
          (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1)
      else 0 := by rfl

@[simp, grind =]
lemma poissonStratumPMF_of_le {y : ℕ × ℕ} (hy : y.1 ≤ y.2) (θ : ℝ × ℝ) :
    poissonStratumPMF y θ =
      Real.exp (-θ.1) * θ.1 ^ y.2 / (y.2.factorial : ℝ) *
        (y.2.choose y.1 : ℝ) * θ.2 ^ y.1 * (1 - θ.2) ^ (y.2 - y.1) := by
  simp [poissonStratumPMF, hy]

@[simp, grind =]
lemma poissonStratumPMF_of_gt {y : ℕ × ℕ} (hy : y.2 < y.1) (θ : ℝ × ℝ) :
    poissonStratumPMF y θ = 0 := by
  simp [poissonStratumPMF, hy.not_ge]

private lemma poissonStratumPMF_nonneg {lam p : ℝ} (hlam : 0 ≤ lam) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (y : ℕ × ℕ) :
    0 ≤ poissonStratumPMF y (lam, p) := by
  by_cases hy : y.1 ≤ y.2
  · rw [poissonStratumPMF_of_le hy]
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    positivity
  · rw [poissonStratumPMF_of_gt (lt_of_not_ge hy)]

private lemma hasSum_poissonPMF_pos (lam : ℝ) :
    HasSum (fun k : ℕ ↦ if 1 ≤ k then Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) else 0)
      (1 - Real.exp (-lam)) := by
  refine ((hasSum_poissonPMF lam).sub (hasSum_ite_eq 0 (Real.exp (-lam)))).congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Nat.one_le_iff_ne_zero.mpr hk]

private lemma setIntegral_poissonResponseSet {F : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {r : ℝ}
    (hF_nn : ∀ y ∈ poissonResponseSet, 0 ≤ F y)
    (hrow : ∀ k, 1 ≤ k → ∑ x ∈ Finset.range (k + 1), F (x, k) = g k)
    (hg : HasSum (fun k ↦ if 1 ≤ k then g k else 0) r) :
    ∫ y in poissonResponseSet, F y ∂Measure.count = r := by
  refine setIntegral_count_of_hasSum MeasurableSet.of_discrete hF_nn ?_
  refine hasSum_prod_snd_of_nonneg (fun y ↦ Set.indicator_nonneg hF_nn y) (fun k ↦ ?_) hg
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceIte]
    have hfin : HasSum (fun x : ℕ ↦ poissonResponseSet.indicator F (x, k))
        (∑ x ∈ Finset.range (k + 1), poissonResponseSet.indicator F (x, k)) :=
      hasSum_sum_of_ne_finset_zero fun x hx ↦ by
        have hx_gt : k < x := by simpa using hx
        exact Set.indicator_of_notMem (by simp [hx_gt.not_ge]) _
    have hcongr : ∑ x ∈ Finset.range (k + 1), poissonResponseSet.indicator F (x, k) = g k := by
      rw [← hrow k hk]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact Set.indicator_of_mem
        (mem_poissonResponseSet.mpr ⟨hk, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)⟩) _
    rwa [hcongr] at hfin
  · simp only [hk, ↓reduceIte]
    have hzero : (fun x : ℕ ↦ poissonResponseSet.indicator F (x, k)) = 0 := funext fun x ↦
      Set.indicator_of_notMem (fun h ↦ hk (mem_poissonResponseSet.mp h).1) _
    exact hzero ▸ hasSum_zero

/-- For `0 ≤ lam` and `0 ≤ p ≤ 1`, the response probability of `poissonStratumPMF` over
`poissonResponseSet` equals `1 - Real.exp (-lam)`. -/
theorem responseProb_poissonStratumPMF {lam p : ℝ}
    (hlam : 0 ≤ lam) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    responseProb Measure.count poissonStratumPMF poissonResponseSet (lam, p) =
      1 - Real.exp (-lam) := by
  rw [responseProb_def]
  refine setIntegral_poissonResponseSet (fun y _ ↦ poissonStratumPMF_nonneg hlam hp₀ hp₁ y)
    (fun k _ ↦ ?_) (hasSum_poissonPMF_pos lam)
  have hc : ∑ x ∈ Finset.range (k + 1), poissonStratumPMF (x, k) (lam, p) =
      ∑ x ∈ Finset.range (k + 1),
        (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
          ((k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x)) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [poissonStratumPMF_of_le (y := (x, k)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
      ring
  rw [hc, ← Finset.mul_sum, sum_choose_pow_one_sub_pow, mul_one]

/-- For `0 < lam` and `0 ≤ p ≤ 1`, the conditional response mean of `stratumPropScore` under
`poissonStratumPMF` over `poissonResponseSet` equals `p`. -/
theorem condResponseMean_poissonStratumPMF {lam p : ℝ}
    (hlam : 0 < lam) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    condResponseMean Measure.count poissonStratumPMF poissonResponseSet
      stratumPropScore (lam, p) = p := by
  have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - Real.exp (-lam) ≠ 0 := by linarith
  rw [condResponseMean_eq_div MeasurableSet.of_discrete,
    responseProb_poissonStratumPMF hlam.le hp₀ hp₁]
  have hnum : ∫ y in poissonResponseSet,
      stratumPropScore y * poissonStratumPMF y (lam, p) ∂Measure.count =
      p * (1 - Real.exp (-lam)) := by
    refine setIntegral_poissonResponseSet
      (g := fun k ↦ p * (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)))
      (fun y _ ↦ mul_nonneg (by rw [stratumPropScore_apply]; positivity)
        (poissonStratumPMF_nonneg hlam.le hp₀ hp₁ y))
      (fun k hk ↦ ?_)
      (((hasSum_poissonPMF_pos lam).mul_left p).congr_fun fun k ↦ by split_ifs <;> ring)
    have hc : ∑ x ∈ Finset.range (k + 1),
        stratumPropScore (x, k) * poissonStratumPMF (x, k) (lam, p) =
        ∑ x ∈ Finset.range (k + 1),
          (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
            (((x : ℝ) / (k : ℝ)) * ((k.choose x : ℝ) * p ^ x * (1 - p) ^ (k - x))) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [stratumPropScore_apply,
          poissonStratumPMF_of_le (y := (x, k)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
        ring
    rw [hc, ← Finset.mul_sum, sum_div_mul_choose_pow_one_sub_pow hk, mul_comm]
  rw [hnum, mul_div_cancel_right₀ _ hne]

/-- Over any nonempty parameter space `Θ`, `IsConditionalMeanRegular` cannot hold for
`poissonStratumPMF` on the untruncated `poissonResponseSet` under `Measure.count` because
`poissonResponseSet` is infinite (`Measure.count poissonResponseSet = ⊤`), contradicting
`IsConditionalMeanRegular.measure_lt_top`. -/
theorem not_isConditionalMeanRegular_poissonStratum {Θ : Type*} [UniformSpace Θ] [Nonempty Θ]
    (param : Θ → ℝ × ℝ) (η : Θ → ℝ) :
    ¬ IsConditionalMeanRegular Measure.count
      (fun y θ ↦ poissonStratumPMF y (param θ)) poissonResponseSet η := by
  intro hCond
  have hlt := hCond.measure_lt_top (MeasurableSet.of_discrete (s := poissonResponseSet))
  rw [Measure.count_apply_infinite infinite_poissonResponseSet] at hlt
  exact lt_irrefl ⊤ hlt

/-- Compact interior parameter rectangle `[lamMin, lamMax] × [δ, 1 - δ]` for the count-capped
Poisson-Binomial model. -/
abbrev CappedPoissonParam (lamMin lamMax δ : ℝ) : Type :=
  ↥(Set.Icc lamMin lamMax ×ˢ Set.Icc δ (1 - δ))

/-- `CappedPoissonParam lamMin lamMax δ` is nonempty whenever `lamMin ≤ lamMax` and `δ ≤ 1 / 2`. -/
theorem nonempty_cappedPoissonParam {lamMin lamMax δ : ℝ}
    (hlam : lamMin ≤ lamMax) (hδ : δ ≤ 1 / 2) :
    Nonempty (CappedPoissonParam lamMin lamMax δ) :=
  ⟨⟨(lamMin, 1 / 2), ⟨le_rfl, hlam⟩, ⟨hδ, by linarith⟩⟩⟩

/-- On any finite count cap `binomStratumResponseSet κ` (`1 ≤ κ`), `IsConditionalMeanRegular` holds
for `poissonStratumPMF` and target functional `(λ, p) ↦ p` over
`CappedPoissonParam lamMin lamMax δ` when `0 < lamMin` and `0 < δ < 1 / 2`. -/
theorem isConditionalMeanRegular_poissonStratum_binomCap {κ : ℕ} {lamMin lamMax δ : ℝ}
    (hκ : 1 ≤ κ) (hlam₀ : 0 < lamMin) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    IsConditionalMeanRegular Measure.count
      (fun y (θ : CappedPoissonParam lamMin lamMax δ) ↦ poissonStratumPMF y θ.1)
      (binomStratumResponseSet κ) (fun θ ↦ θ.1.2) := by
  have : CompactSpace (CappedPoissonParam lamMin lamMax δ) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hA_fin := finite_binomStratumResponseSet κ
  have hcont : Continuous
      (fun y (θ : CappedPoissonParam lamMin lamMax δ) ↦ poissonStratumPMF y θ.1).uncurry := by
    refine continuous_uncurry_of_discrete_left fun y ↦ ?_
    by_cases hy : y.1 ≤ y.2
    · simp_rw [poissonStratumPMF_of_le hy]; fun_prop
    · simp_rw [poissonStratumPMF_of_gt (lt_of_not_ge hy)]; exact continuous_const
  set l₀ : ℝ := min lamMin 1
  have hl₀_pos : 0 < l₀ := lt_min hlam₀ zero_lt_one
  have hl₀_le_one : l₀ ≤ 1 := min_le_right lamMin 1
  have hl₀_le_lamMin : l₀ ≤ lamMin := min_le_left lamMin 1
  have hδ_le_one : δ ≤ 1 := by linarith
  have hκ_fac_pos : (0 : ℝ) < (κ.factorial : ℝ) := Nat.cast_pos.mpr κ.factorial_pos
  have hc_pos : 0 < Real.exp (-lamMax) * l₀ ^ κ / (κ.factorial : ℝ) * δ ^ κ := by positivity
  refine IsConditionalMeanRegular.of_isCompact
    hA_fin.isCompact hA_fin.measurableSet (Measure.count_apply_lt_top.mpr hA_fin)
    hcont.continuousOn
    ⟨Real.exp (-lamMax) * l₀ ^ κ / (κ.factorial : ℝ) * δ ^ κ, hc_pos, ?_⟩
    (h := boundedStratumPropScore) continuous_of_discreteTopology
    isBounded_range_boundedStratumPropScore ?_
  · rintro ⟨x, k⟩ hy θ
    obtain ⟨_, hk_le, hx_le⟩ := mem_binomStratumResponseSet.mp hy
    obtain ⟨⟨hlam_lo, hlam_hi⟩, ⟨hp₀, hp₁⟩⟩ := θ.2
    rw [poissonStratumPMF_of_le hx_le]
    have hlam_nn : 0 ≤ θ.1.1 := (hlam₀.trans_le hlam_lo).le
    have hexp_le : Real.exp (-lamMax) ≤ Real.exp (-θ.1.1) :=
      Real.exp_le_exp.mpr (neg_le_neg hlam_hi)
    have hl_pow : l₀ ^ κ ≤ θ.1.1 ^ k :=
      (pow_le_pow_of_le_one hl₀_pos.le hl₀_le_one hk_le).trans
        (pow_le_pow_left₀ hl₀_pos.le (hl₀_le_lamMin.trans hlam_lo) k)
    have hk_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk_fac_le : (k.factorial : ℝ) ≤ (κ.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hk_le)
    have hdiv_nn : 0 ≤ Real.exp (-lamMax) * l₀ ^ κ / (κ.factorial : ℝ) := by positivity
    have hdiv_le : Real.exp (-lamMax) * l₀ ^ κ / (κ.factorial : ℝ) ≤
        Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul hexp_le hl_pow (pow_nonneg hl₀_pos.le _) (Real.exp_pos _).le)
        hκ_fac_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hk_fac_pos hk_fac_le)
    have hcx : (1 : ℝ) ≤ (k.choose x : ℝ) := by exact_mod_cast Nat.choose_pos hx_le
    have hpow_p := pow_le_pow_mul_one_sub_pow hδ₀ hδ_le_one hp₀ (by linarith) hx_le hk_le
    have hterm2 : δ ^ κ ≤ (k.choose x : ℝ) * (θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x)) := by
      simpa only [one_mul] using mul_le_mul hcx hpow_p (pow_nonneg hδ₀.le _) (Nat.cast_nonneg _)
    calc Real.exp (-lamMax) * l₀ ^ κ / (κ.factorial : ℝ) * δ ^ κ
        ≤ (Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ)) *
            ((k.choose x : ℝ) * (θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x))) :=
          mul_le_mul hdiv_le hterm2 (pow_nonneg hδ₀.le _) (hdiv_nn.trans hdiv_le)
      _ = Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ) *
            (k.choose x : ℝ) * θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x) := by ring
  · intro θ
    obtain ⟨⟨hlam_lo, -⟩, -⟩ := θ.2
    have hlam_pos : 0 < θ.1.1 := hlam₀.trans_le hlam_lo
    rw [condResponseMean_comp_param Measure.count poissonStratumPMF
      (binomStratumResponseSet κ) boundedStratumPropScore Subtype.val θ,
      condResponseMean_eq_div MeasurableSet.of_discrete, responseProb_def,
      ← coe_binomStratumFinset, setIntegral_count_finset, setIntegral_count_finset,
      sum_binomStratumFinset, sum_binomStratumFinset]
    have hden : ∑ k ∈ Finset.Icc 1 κ, ∑ x ∈ Finset.range (k + 1), poissonStratumPMF (x, k) θ.1 =
        ∑ k ∈ Finset.Icc 1 κ, Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : ∑ x ∈ Finset.range (k + 1), poissonStratumPMF (x, k) θ.1 =
          ∑ x ∈ Finset.range (k + 1),
            (Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ)) *
              ((k.choose x : ℝ) * θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [poissonStratumPMF_of_le (y := (x, k)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
          ring
      rw [hc, ← Finset.mul_sum, sum_choose_pow_one_sub_pow, mul_one]
    have hnum : ∑ k ∈ Finset.Icc 1 κ, ∑ x ∈ Finset.range (k + 1),
        boundedStratumPropScore (x, k) * poissonStratumPMF (x, k) θ.1 =
        θ.1.2 * ∑ k ∈ Finset.Icc 1 κ, Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hc : ∑ x ∈ Finset.range (k + 1),
          boundedStratumPropScore (x, k) * poissonStratumPMF (x, k) θ.1 =
          ∑ x ∈ Finset.range (k + 1),
            (Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ)) *
              (((x : ℝ) / (k : ℝ)) * ((k.choose x : ℝ) * θ.1.2 ^ x * (1 - θ.1.2) ^ (k - x))) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx_le : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          simp only [boundedStratumPropScore, hx_le, ↓reduceIte, stratumPropScore_apply,
            poissonStratumPMF_of_le (y := (x, k)) hx_le]
          ring
      rw [hc, ← Finset.mul_sum, sum_div_mul_choose_pow_one_sub_pow hk1, mul_comm]
    have hden_pos : 0 < ∑ k ∈ Finset.Icc 1 κ,
        Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ) := by
      let g : ℕ → ℝ := fun k ↦ Real.exp (-θ.1.1) * θ.1.1 ^ k / (k.factorial : ℝ)
      have hterm1 : 0 < g 1 := by dsimp only [g]; positivity
      refine lt_of_lt_of_le hterm1 (Finset.single_le_sum (f := g) (fun k _ ↦ ?_)
        (Finset.mem_Icc.mpr ⟨le_rfl, hκ⟩))
      dsimp only [g]
      have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
      positivity
    rw [hden, hnum, mul_div_cancel_right₀ _ hden_pos.ne']

end PoissonStratum

end Papers.arxiv_2511_15373
