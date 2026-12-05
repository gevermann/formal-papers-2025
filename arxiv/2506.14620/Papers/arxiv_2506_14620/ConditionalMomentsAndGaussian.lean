module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14620.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Conditional Moments and Additive Gaussian Mechanism

Formalization of Section 2.4 (lines 843–912) of Bonnéry and Jamme (*Differential Privacy and
Survey Sampling*, `arXiv:2506.14620`): conditional inclusion probabilities, leave-one-out
conditional expectations and variances of the Horvitz–Thompson estimator given `i ∈ S` or `i ∉ S`
(Result 10), coordinate independence in `x_i`, moments of the additive Gaussian mechanism
`Z_σ^{Gauss} = t̂(X, S) + σ G`, and an unconditional non-degenerate sampling model witness.

## Main declarations

* `Papers.arxiv_2506_14620.condInclProb₁GivenMem`,
  `Papers.arxiv_2506_14620.condInclProb₁GivenMem_def`,
  `Papers.arxiv_2506_14620.condInclProb₁GivenNotMem`,
  `Papers.arxiv_2506_14620.condInclProb₁GivenNotMem_def`,
  `Papers.arxiv_2506_14620.condMeanLeaveOneGivenMem`,
  `Papers.arxiv_2506_14620.condMeanLeaveOneGivenMem_def`,
  `Papers.arxiv_2506_14620.condMeanLeaveOneGivenNotMem`,
  `Papers.arxiv_2506_14620.condMeanLeaveOneGivenNotMem_def`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenMem`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenMem_def`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenNotMem`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenNotMem_def`,
  `Papers.arxiv_2506_14620.condVarLeaveOneGivenMem`,
  `Papers.arxiv_2506_14620.condVarLeaveOneGivenMem_def`,
  `Papers.arxiv_2506_14620.condVarLeaveOneGivenNotMem`,
  `Papers.arxiv_2506_14620.condVarLeaveOneGivenNotMem_def`.
* `Papers.arxiv_2506_14620.condInclProb₁GivenMem_eq_integral`,
  `Papers.arxiv_2506_14620.condInclProb₁GivenNotMem_eq_integral`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenMem_eq_integral`,
  `Papers.arxiv_2506_14620.condInclProb₂GivenNotMem_eq_integral`.
* `Papers.arxiv_2506_14620.result10_cond_exp_var_given_mem`,
  `Papers.arxiv_2506_14620.result10_cond_exp_var_given_notMem`,
  `Papers.arxiv_2506_14620.result10_cond_exp_var`,
  `Papers.arxiv_2506_14620.result10_leaveOne_indep_of_coord`.
* `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasure`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasure_def`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasureGivenMem`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasureGivenMem_def`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasureGivenNotMem`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasureGivenNotMem_def`,
  `Papers.arxiv_2506_14620.isProbabilityMeasure_gaussianPerturbedHTMeasure`,
  `Papers.arxiv_2506_14620.isProbabilityMeasure_gaussianPerturbedHTMeasureGivenMem`,
  `Papers.arxiv_2506_14620.isProbabilityMeasure_gaussianPerturbedHTMeasureGivenNotMem`,
  `Papers.arxiv_2506_14620.gaussianPerturbedHTMeasure_eq_map_add_gaussian`,
  `Papers.arxiv_2506_14620.integral_gaussianPerturbedHTMeasure`,
  `Papers.arxiv_2506_14620.variance_gaussianPerturbedHTMeasure`,
  `Papers.arxiv_2506_14620.integral_gaussianPerturbedHTMeasureGivenMem`,
  `Papers.arxiv_2506_14620.variance_gaussianPerturbedHTMeasureGivenMem`,
  `Papers.arxiv_2506_14620.integral_gaussianPerturbedHTMeasureGivenNotMem`,
  `Papers.arxiv_2506_14620.variance_gaussianPerturbedHTMeasureGivenNotMem`.
* `Papers.arxiv_2506_14620.exists_nondegenerate_sampling_model`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_14620

/-! ### 1. Conditional inclusion probabilities and leave-one-out moments -/

/-- First-order conditional inclusion probability `p_{j | i} = p_{i, j} / p_i`. -/
noncomputable def condInclProb₁GivenMem {U : Type*} [Fintype U] (p : Finset U → ℝ) (j i : U) : ℝ :=
  inclProb₂ p i j / inclProb₁ p i

theorem condInclProb₁GivenMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (j i : U) :
    condInclProb₁GivenMem p j i = inclProb₂ p i j / inclProb₁ p i := rfl

/-- First-order conditional inclusion probability given non-selection
`p_{j | -i} = (p_j - p_{i, j}) / (1 - p_i)`. -/
noncomputable def condInclProb₁GivenNotMem {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j i : U) : ℝ :=
  (inclProb₁ p j - inclProb₂ p i j) / (1 - inclProb₁ p i)

theorem condInclProb₁GivenNotMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (j i : U) :
    condInclProb₁GivenNotMem p j i = (inclProb₁ p j - inclProb₂ p i j) / (1 - inclProb₁ p i) := rfl

/-- Leave-`i`-out conditional expectation `t_{-i | i}(x)` given `i ∈ S`. -/
noncomputable def condMeanLeaveOneGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (x j / inclProb₁ p j) * condInclProb₁GivenMem p j i

theorem condMeanLeaveOneGivenMem_def {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    condMeanLeaveOneGivenMem p x i =
      ∑ j ∈ Finset.univ.erase i, (x j / inclProb₁ p j) * condInclProb₁GivenMem p j i := rfl

/-- Leave-`i`-out conditional expectation `t_{-i | -i}(x)` given `i ∉ S`. -/
noncomputable def condMeanLeaveOneGivenNotMem {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (x j / inclProb₁ p j) * condInclProb₁GivenNotMem p j i

theorem condMeanLeaveOneGivenNotMem_def {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    condMeanLeaveOneGivenNotMem p x i =
      ∑ j ∈ Finset.univ.erase i, (x j / inclProb₁ p j) * condInclProb₁GivenNotMem p j i := rfl

/-- Second-order conditional inclusion probability `p_{j, ℓ | i} = p_{i, j, ℓ} / p_i`. -/
noncomputable def condInclProb₂GivenMem {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j ℓ i : U) : ℝ :=
  inclProb₃ p i j ℓ / inclProb₁ p i

theorem condInclProb₂GivenMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (j ℓ i : U) :
    condInclProb₂GivenMem p j ℓ i = inclProb₃ p i j ℓ / inclProb₁ p i := rfl

/-- Second-order conditional inclusion probability given non-selection
`p_{j, ℓ | -i} = (p_{j, ℓ} - p_{i, j, ℓ}) / (1 - p_i)`. -/
noncomputable def condInclProb₂GivenNotMem {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j ℓ i : U) : ℝ :=
  (inclProb₂ p j ℓ - inclProb₃ p i j ℓ) / (1 - inclProb₁ p i)

theorem condInclProb₂GivenNotMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (j ℓ i : U) :
    condInclProb₂GivenNotMem p j ℓ i =
      (inclProb₂ p j ℓ - inclProb₃ p i j ℓ) / (1 - inclProb₁ p i) := rfl

/-- Leave-`i`-out conditional variance `σ^2_{-i | i}(x)` given `i ∈ S`. -/
noncomputable def condVarLeaveOneGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
    (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
      (condInclProb₂GivenMem p j ℓ i - condInclProb₁GivenMem p j i * condInclProb₁GivenMem p ℓ i)

theorem condVarLeaveOneGivenMem_def {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    condVarLeaveOneGivenMem p x i =
      ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
        (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
          (condInclProb₂GivenMem p j ℓ i -
            condInclProb₁GivenMem p j i * condInclProb₁GivenMem p ℓ i) := rfl

/-- Leave-`i`-out conditional variance `σ^2_{-i | -i}(x)` given `i ∉ S`. -/
noncomputable def condVarLeaveOneGivenNotMem {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
    (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
      (condInclProb₂GivenNotMem p j ℓ i -
        condInclProb₁GivenNotMem p j i * condInclProb₁GivenNotMem p ℓ i)

theorem condVarLeaveOneGivenNotMem_def {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    condVarLeaveOneGivenNotMem p x i =
      ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
        (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
          (condInclProb₂GivenNotMem p j ℓ i -
            condInclProb₁GivenNotMem p j i * condInclProb₁GivenNotMem p ℓ i) := rfl

private lemma inclProb₁_eq_sum_ite {U : Type*} [Fintype U] (p : Finset U → ℝ) (i : U) :
    inclProb₁ p i =
      ∑ s : Finset U, @ite ℝ (i ∈ s) (Classical.propDecidable (i ∈ s)) (p s) 0 := by
  rw [inclProb₁_def, Finset.sum_filter]

private lemma inclProb₂_eq_sum_ite {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j : U) :
    inclProb₂ p i j =
      ∑ s : Finset U,
        @ite ℝ (i ∈ s ∧ j ∈ s) (Classical.propDecidable (i ∈ s ∧ j ∈ s)) (p s) 0 := by
  rw [inclProb₂_def, Finset.sum_filter]

private lemma inclProb₃_eq_sum_ite {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j ℓ : U) :
    inclProb₃ p i j ℓ =
      ∑ s : Finset U,
        @ite ℝ (i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)
          (Classical.propDecidable (i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)) (p s) 0 := by
  rw [inclProb₃_def, Finset.sum_filter]

private noncomputable def condPlanOfPred {U : Type*}
    (p : Finset U → ℝ) (P : Finset U → Prop) (Z : ℝ) (s : Finset U) : ℝ :=
  @ite ℝ (P s) (Classical.propDecidable (P s)) (p s / Z) 0

private lemma isSamplingPlan_condPlanOfPred {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (P : Finset U → Prop) {Z : ℝ}
    (hZ : 0 < Z)
    (hsum : (∑ s : Finset U, @ite ℝ (P s) (Classical.propDecidable (P s)) (p s) 0) = Z) :
    IsSamplingPlan (condPlanOfPred p P Z) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · dsimp only [condPlanOfPred]; by_cases h : P s <;> simp [h, div_nonneg (hp.1 s) hZ.le]
  · have hcongr : (∑ s : Finset U, condPlanOfPred p P Z s) =
        (∑ s : Finset U, @ite ℝ (P s) (Classical.propDecidable (P s)) (p s) 0) / Z := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [condPlanOfPred]; by_cases h : P s <;> simp [h]
    rw [hcongr, hsum, div_self hZ.ne']

private lemma cond_planMeasure_pred_eq {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (P : Finset U → Prop) {Z : ℝ}
    (hZ : 0 < Z)
    (hsum : (∑ s : Finset U, @ite ℝ (P s) (Classical.propDecidable (P s)) (p s) 0) = Z) :
    (planMeasure p)[| {s : Finset U | P s}] = planMeasure (condPlanOfPred p P Z) := by
  have _ : IsProbabilityMeasure (planMeasure p) := isProbabilityMeasure_planMeasure hp
  rw [Measure.ext_iff_singleton]; intro s
  have hE_real : (planMeasure p).real {t : Finset U | P t} = Z := by
    rw [planMeasure_real_apply hp, ← hsum]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : P t <;> simp [ht]
  have hE : planMeasure p {t : Finset U | P t} = ENNReal.ofReal Z := by
    rw [← hE_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (planMeasure p) _)]
  have hq := isSamplingPlan_condPlanOfPred hp P hZ hsum
  have _ : IsProbabilityMeasure (planMeasure (condPlanOfPred p P Z)) :=
    isProbabilityMeasure_planMeasure hq
  have hs_rhs : planMeasure (condPlanOfPred p P Z) {s} =
      ENNReal.ofReal (condPlanOfPred p P Z s) := by
    rw [← planMeasure_real_singleton hq s, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top (planMeasure (condPlanOfPred p P Z)) _)]
  conv_rhs => rw [hs_rhs]
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hE, planMeasure_apply,
    Finset.sum_eq_single s]
  · dsimp only [condPlanOfPred]
    by_cases hs : P s
    · have hinter : {t : Finset U | P t} ∩ {s} = {s} := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          and_iff_right_iff_imp]; rintro rfl; exact hs
      rw [hinter, Set.indicator_of_mem (Set.mem_singleton s), Pi.one_apply, mul_one,
        (@ite_eq_left_iff ℝ (P s) (Classical.propDecidable (P s)) _ _).mpr (fun h ↦ absurd hs h),
        ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]
    · have hinter : {t : Finset U | P t} ∩ {s} = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; rintro ht rfl; exact hs ht
      rw [hinter]; simp [hs]
  · intro t _ hts; simp [hts]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

private lemma integral_planMeasure_eq_sum {U : Type*} [Fintype U]
    {q : Finset U → ℝ} (hq : IsSamplingPlan q) (f : Finset U → ℝ) :
    ∫ s, f s ∂(planMeasure q) = ∑ s : Finset U, q s * f s := by
  have _ : IsProbabilityMeasure (planMeasure q) := isProbabilityMeasure_planMeasure hq
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [planMeasure_real_singleton hq s, smul_eq_mul]

private lemma inclProb₁_sum_classical {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (i : U) :
    (∑ s : Finset U, @ite ℝ (i ∈ s) (Classical.propDecidable (i ∈ s)) (p s) 0) =
      inclProb₁ p i :=
  (inclProb₁_eq_sum_ite p i).symm

private lemma nonInclProb_sum_classical {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (i : U) :
    (∑ s : Finset U, @ite ℝ (i ∉ s) (Classical.propDecidable (i ∉ s)) (p s) 0) =
      1 - inclProb₁ p i := by
  have h0 := nonInclProb_eq_sum_notMem hp i
  rw [nonInclProb_def, Finset.sum_filter] at h0
  exact h0.symm

private lemma sum_condPlanOfPred_mem_ite {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j i : U) :
    (∑ s : Finset U, @ite ℝ (j ∈ s) (Classical.propDecidable (j ∈ s))
      (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s) 0) =
      condInclProb₁GivenMem p j i := by
  rw [condInclProb₁GivenMem_def, inclProb₂_eq_sum_ite, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [condPlanOfPred]
  by_cases his : i ∈ s <;> by_cases hjs : j ∈ s <;> simp [his, hjs]

private lemma sum_condPlanOfPred_mem_ite_and {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j ℓ i : U) :
    (∑ s : Finset U, @ite ℝ (j ∈ s ∧ ℓ ∈ s) (Classical.propDecidable (j ∈ s ∧ ℓ ∈ s))
      (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s) 0) =
      condInclProb₂GivenMem p j ℓ i := by
  rw [condInclProb₂GivenMem_def, inclProb₃_eq_sum_ite, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [condPlanOfPred]
  by_cases his : i ∈ s <;> by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [his, hjℓ]

private lemma sum_condPlanOfPred_notMem_ite {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j i : U) :
    (∑ s : Finset U, @ite ℝ (j ∈ s) (Classical.propDecidable (j ∈ s))
      (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s) 0) =
      condInclProb₁GivenNotMem p j i := by
  rw [condInclProb₁GivenNotMem_def, inclProb₁_eq_sum_ite p j, inclProb₂_eq_sum_ite,
    ← Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun s ↦ @ite ℝ (j ∈ s) (Classical.propDecidable (j ∈ s)) (p s) 0)
      (g := fun s ↦ @ite ℝ (i ∈ s ∧ j ∈ s) (Classical.propDecidable (i ∈ s ∧ j ∈ s)) (p s) 0),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [condPlanOfPred]
  by_cases his : i ∈ s <;> by_cases hjs : j ∈ s <;> simp [his, hjs]

private lemma sum_condPlanOfPred_notMem_ite_and {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (j ℓ i : U) :
    (∑ s : Finset U, @ite ℝ (j ∈ s ∧ ℓ ∈ s) (Classical.propDecidable (j ∈ s ∧ ℓ ∈ s))
      (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s) 0) =
      condInclProb₂GivenNotMem p j ℓ i := by
  rw [condInclProb₂GivenNotMem_def, inclProb₂_eq_sum_ite, inclProb₃_eq_sum_ite,
    ← Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun s ↦ @ite ℝ (j ∈ s ∧ ℓ ∈ s) (Classical.propDecidable (j ∈ s ∧ ℓ ∈ s)) (p s) 0)
      (g := fun s ↦ @ite ℝ (i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)
        (Classical.propDecidable (i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)) (p s) 0),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [condPlanOfPred]
  by_cases his : i ∈ s <;> by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [his, hjℓ]

/-- First-order conditional inclusion probability `p_{j | i}` equals the conditional expectation
`E[1_S(j) | i ∈ S]` whenever `p_i > 0`. -/
theorem condInclProb₁GivenMem_eq_integral {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {i : U} (hpos : 0 < inclProb₁ p i) (j : U) :
    ∫ s, (@ite ℝ (j ∈ s) (Classical.propDecidable (j ∈ s)) 1 0)
        ∂((planMeasure p)[| {s : Finset U | i ∈ s}]) =
      condInclProb₁GivenMem p j i := by
  have hsum_i := inclProb₁_sum_classical p i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∈ s) hpos hsum_i, integral_planMeasure_eq_sum hq,
    ← sum_condPlanOfPred_mem_ite p j i]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hjs : j ∈ s <;> simp [hjs]

/-- First-order conditional inclusion probability `p_{j | -i}` equals the conditional expectation
`E[1_S(j) | i ∉ S]` whenever `p_i < 1`. -/
theorem condInclProb₁GivenNotMem_eq_integral {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {i : U} (hlt : inclProb₁ p i < 1) (j : U) :
    ∫ s, (@ite ℝ (j ∈ s) (Classical.propDecidable (j ∈ s)) 1 0)
        ∂((planMeasure p)[| {s : Finset U | i ∉ s}]) =
      condInclProb₁GivenNotMem p j i := by
  have hpos' : 0 < 1 - inclProb₁ p i := sub_pos.mpr hlt
  have hsum_not := nonInclProb_sum_classical hp i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) hpos' hsum_not
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∉ s) hpos' hsum_not, integral_planMeasure_eq_sum hq,
    ← sum_condPlanOfPred_notMem_ite p j i]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hjs : j ∈ s <;> simp [hjs]

/-- Second-order conditional inclusion probability `p_{j, ℓ | i}` equals the conditional
expectation `E[1_S(j) 1_S(ℓ) | i ∈ S]` whenever `p_i > 0`. -/
theorem condInclProb₂GivenMem_eq_integral {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {i : U} (hpos : 0 < inclProb₁ p i) (j ℓ : U) :
    ∫ s, (@ite ℝ (j ∈ s ∧ ℓ ∈ s) (Classical.propDecidable (j ∈ s ∧ ℓ ∈ s)) 1 0)
        ∂((planMeasure p)[| {s : Finset U | i ∈ s}]) =
      condInclProb₂GivenMem p j ℓ i := by
  have hsum_i := inclProb₁_sum_classical p i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∈ s) hpos hsum_i, integral_planMeasure_eq_sum hq,
    ← sum_condPlanOfPred_mem_ite_and p j ℓ i]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [hjℓ]

/-- Second-order conditional inclusion probability `p_{j, ℓ | -i}` equals the conditional
expectation `E[1_S(j) 1_S(ℓ) | i ∉ S]` whenever `p_i < 1`. -/
theorem condInclProb₂GivenNotMem_eq_integral {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {i : U} (hlt : inclProb₁ p i < 1) (j ℓ : U) :
    ∫ s, (@ite ℝ (j ∈ s ∧ ℓ ∈ s) (Classical.propDecidable (j ∈ s ∧ ℓ ∈ s)) 1 0)
        ∂((planMeasure p)[| {s : Finset U | i ∉ s}]) =
      condInclProb₂GivenNotMem p j ℓ i := by
  have hpos' : 0 < 1 - inclProb₁ p i := sub_pos.mpr hlt
  have hsum_not := nonInclProb_sum_classical hp i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) hpos' hsum_not
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∉ s) hpos' hsum_not, integral_planMeasure_eq_sum hq,
    ← sum_condPlanOfPred_notMem_ite_and p j ℓ i]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [hjℓ]

private lemma htEstimatorLeaveOne_eq_sum_erase {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) (s : Finset U) :
    htEstimatorLeaveOne p x i s =
      ∑ j ∈ Finset.univ.erase i, (x j / inclProb₁ p j) * if j ∈ s then 1 else 0 := by
  rw [htEstimatorLeaveOne_def,
    ← Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ s))]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_of_mem_erase hj]
  · intro j hj hnot
    have hnot_s : j ∉ s :=
      fun hjs ↦ hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, hjs⟩)
    simp [hnot_s]

private lemma integral_htEstimatorLeaveOne_planMeasure {U : Type*} [Fintype U] [DecidableEq U]
    {q : Finset U → ℝ} (hq : IsSamplingPlan q) (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    ∫ s, htEstimatorLeaveOne p x i s ∂(planMeasure q) =
      ∑ j ∈ Finset.univ.erase i,
        (x j / inclProb₁ p j) * (∑ s : Finset U, if j ∈ s then q s else 0) := by
  rw [integral_planMeasure_eq_sum hq]
  simp_rw [htEstimatorLeaveOne_eq_sum_erase p x i, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hj : j ∈ s <;> simp [hj]; ring

private lemma variance_htEstimatorLeaveOne_planMeasure {U : Type*} [Fintype U] [DecidableEq U]
    {q : Finset U → ℝ} (hq : IsSamplingPlan q) (p : Finset U → ℝ) (x : U → ℝ) (i : U) :
    ProbabilityTheory.variance (htEstimatorLeaveOne p x i) (planMeasure q) =
      ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
        (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
          ((∑ s : Finset U, if j ∈ s ∧ ℓ ∈ s then q s else 0) -
            (∑ s : Finset U, if j ∈ s then q s else 0) *
              (∑ s : Finset U, if ℓ ∈ s then q s else 0)) := by
  have _ : IsProbabilityMeasure (planMeasure q) := isProbabilityMeasure_planMeasure hq
  rw [ProbabilityTheory.variance_eq_sub (MemLp.of_discrete),
    integral_htEstimatorLeaveOne_planMeasure hq p x i, integral_planMeasure_eq_sum hq]
  simp only [Pi.pow_apply]
  have hsq : ∀ s : Finset U,
      q s * (htEstimatorLeaveOne p x i s) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
          q s * (((x j / inclProb₁ p j) * if j ∈ s then 1 else 0) *
            ((x ℓ / inclProb₁ p ℓ) * if ℓ ∈ s then 1 else 0)) := fun s ↦ by
    rw [htEstimatorLeaveOne_eq_sum_erase p x i s, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ ↦ hsq s, Finset.sum_comm]
  have hcomm :
      (∑ j ∈ Finset.univ.erase i, ∑ s : Finset U, ∑ ℓ ∈ Finset.univ.erase i,
        q s * (((x j / inclProb₁ p j) * if j ∈ s then 1 else 0) *
          ((x ℓ / inclProb₁ p ℓ) * if ℓ ∈ s then 1 else 0))) =
        ∑ j ∈ Finset.univ.erase i, ∑ ℓ ∈ Finset.univ.erase i,
          (x j * x ℓ / (inclProb₁ p j * inclProb₁ p ℓ)) *
            (∑ s : Finset U, if j ∈ s ∧ ℓ ∈ s then q s else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hjs : j ∈ s <;> by_cases hℓs : ℓ ∈ s <;> simp [hjs, hℓs]; ring
  rw [hcomm, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Result 10 (`arXiv:2506.14620`, Section 2.4, selection case): conditional expectation and
variance of the Horvitz–Thompson estimator given `i ∈ S`. -/
theorem result10_cond_exp_var_given_mem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) {i : U}
    (hpos : 0 < inclProb₁ p i) :
    (∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset U | i ∈ s}]) =
        condMeanLeaveOneGivenMem p x i + x i / inclProb₁ p i) ∧
      (ProbabilityTheory.variance (htEstimator p x) ((planMeasure p)[| {s : Finset U | i ∈ s}]) =
        condVarLeaveOneGivenMem p x i) := by
  have hsum_i := inclProb₁_sum_classical p i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i
  have _ : IsProbabilityMeasure
      (planMeasure (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i))) :=
    isProbabilityMeasure_planMeasure hq
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∈ s) hpos hsum_i]
  have hae :
      htEstimator p x =ᵐ[planMeasure (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i))]
        fun s ↦ htEstimatorLeaveOne p x i s + x i / inclProb₁ p i := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {s : Finset U |
        ¬ htEstimator p x s = htEstimatorLeaveOne p x i s + x i / inclProb₁ p i} ⊆
        {s : Finset U | i ∉ s} := by
      intro s hs; simp only [Set.mem_ofPred_eq] at hs ⊢
      exact fun his ↦ hs (htEstimator_eq_add_of_mem p x his)
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    rw [planMeasure_apply]; refine le_of_eq (Finset.sum_eq_zero fun s _ ↦ ?_)
    dsimp only [condPlanOfPred]; split_ifs <;> simp_all
  have hj_mem : ∀ j : U,
      (∑ s : Finset U, if j ∈ s then
        condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s else 0) =
        condInclProb₁GivenMem p j i := fun j ↦ by
    rw [← sum_condPlanOfPred_mem_ite p j i]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hjs : j ∈ s <;> simp [hjs]
  have hjℓ_mem : ∀ j ℓ : U,
      (∑ s : Finset U, if j ∈ s ∧ ℓ ∈ s then
        condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s else 0) =
        condInclProb₂GivenMem p j ℓ i := fun j ℓ ↦ by
    rw [← sum_condPlanOfPred_mem_ite_and p j ℓ i]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [hjℓ]
  refine ⟨?_, ?_⟩
  · rw [integral_congr_ae hae, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul, integral_htEstimatorLeaveOne_planMeasure hq p x i,
      condMeanLeaveOneGivenMem_def]
    simp_rw [hj_mem]
  · rw [ProbabilityTheory.variance_congr hae,
      ProbabilityTheory.variance_add_const Measurable.of_discrete.aestronglyMeasurable,
      variance_htEstimatorLeaveOne_planMeasure hq p x i, condVarLeaveOneGivenMem_def]
    simp_rw [hj_mem, hjℓ_mem]

/-- Result 10 (`arXiv:2506.14620`, Section 2.4, non-selection case): conditional expectation and
variance of the Horvitz–Thompson estimator given `i ∉ S`. -/
theorem result10_cond_exp_var_given_notMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) {i : U}
    (hlt : inclProb₁ p i < 1) :
    (∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset U | i ∉ s}]) =
        condMeanLeaveOneGivenNotMem p x i) ∧
      (ProbabilityTheory.variance (htEstimator p x) ((planMeasure p)[| {s : Finset U | i ∉ s}]) =
        condVarLeaveOneGivenNotMem p x i) := by
  have hpos' : 0 < 1 - inclProb₁ p i := sub_pos.mpr hlt
  have hsum_not := nonInclProb_sum_classical hp i
  have hq := isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) hpos' hsum_not
  have _ : IsProbabilityMeasure
      (planMeasure (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i))) :=
    isProbabilityMeasure_planMeasure hq
  rw [cond_planMeasure_pred_eq hp (fun s ↦ i ∉ s) hpos' hsum_not]
  have hae :
      htEstimator p x =ᵐ[planMeasure (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i))]
        htEstimatorLeaveOne p x i := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {s : Finset U | ¬ htEstimator p x s = htEstimatorLeaveOne p x i s} ⊆
        {s : Finset U | i ∈ s} := by
      intro s hs; simp only [Set.mem_ofPred_eq] at hs ⊢
      by_contra hnot; exact hs (htEstimator_eq_of_notMem p x hnot)
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    rw [planMeasure_apply]; refine le_of_eq (Finset.sum_eq_zero fun s _ ↦ ?_)
    dsimp only [condPlanOfPred]; split_ifs <;> simp_all
  have hj_not : ∀ j : U,
      (∑ s : Finset U, if j ∈ s then
        condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s else 0) =
        condInclProb₁GivenNotMem p j i := fun j ↦ by
    rw [← sum_condPlanOfPred_notMem_ite p j i]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hjs : j ∈ s <;> simp [hjs]
  have hjℓ_not : ∀ j ℓ : U,
      (∑ s : Finset U, if j ∈ s ∧ ℓ ∈ s then
        condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s else 0) =
        condInclProb₂GivenNotMem p j ℓ i := fun j ℓ ↦ by
    rw [← sum_condPlanOfPred_notMem_ite_and p j ℓ i]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hjℓ : j ∈ s ∧ ℓ ∈ s <;> simp [hjℓ]
  refine ⟨?_, ?_⟩
  · rw [integral_congr_ae hae, integral_htEstimatorLeaveOne_planMeasure hq p x i,
      condMeanLeaveOneGivenNotMem_def]
    simp_rw [hj_not]
  · rw [ProbabilityTheory.variance_congr hae,
      variance_htEstimatorLeaveOne_planMeasure hq p x i, condVarLeaveOneGivenNotMem_def]
    simp_rw [hj_not, hjℓ_not]

/-- Result 10 (`arXiv:2506.14620`, Section 2.4, lines 845–869): combined conditional expectation and
variance identities for `t̂(X, S)` given `i ∈ S` and given `i ∉ S` under `p_i ∉ {0, 1}`. -/
theorem result10_cond_exp_var {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) {i : U}
    (hpi : inclProb₁ p i ∉ ({0, 1} : Set ℝ)) :
    (∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset U | i ∈ s}]) =
        condMeanLeaveOneGivenMem p x i + x i / inclProb₁ p i) ∧
      (ProbabilityTheory.variance (htEstimator p x) ((planMeasure p)[| {s : Finset U | i ∈ s}]) =
        condVarLeaveOneGivenMem p x i) ∧
      (∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset U | i ∉ s}]) =
        condMeanLeaveOneGivenNotMem p x i) ∧
      (ProbabilityTheory.variance (htEstimator p x) ((planMeasure p)[| {s : Finset U | i ∉ s}]) =
        condVarLeaveOneGivenNotMem p x i) := by
  have hne0 : inclProb₁ p i ≠ 0 := fun h ↦ hpi (by simp [h])
  have hne1 : inclProb₁ p i ≠ 1 := fun h ↦ hpi (by simp [h])
  have hpos : 0 < inclProb₁ p i := lt_of_le_of_ne (inclProb₁_nonneg hp i) hne0.symm
  have hlt : inclProb₁ p i < 1 := lt_of_le_of_ne (inclProb₁_le_one hp i) hne1
  obtain ⟨h1, h2⟩ := result10_cond_exp_var_given_mem hp x hpos
  obtain ⟨h3, h4⟩ := result10_cond_exp_var_given_notMem hp x hlt
  exact ⟨h1, h2, h3, h4⟩

/-- Remark (line 871 of `article_en.tex`): all four leave-`i`-out conditional moments
`t_{-i | i}(x)`, `t_{-i | -i}(x)`, `σ^2_{-i | i}(x)`, and `σ^2_{-i | -i}(x)` are independent
of the `i`-th coordinate `x_i`. -/
theorem result10_leaveOne_indep_of_coord {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) (v : ℝ) :
    condMeanLeaveOneGivenMem p (Function.update x i v) i = condMeanLeaveOneGivenMem p x i ∧
    condMeanLeaveOneGivenNotMem p (Function.update x i v) i = condMeanLeaveOneGivenNotMem p x i ∧
    condVarLeaveOneGivenMem p (Function.update x i v) i = condVarLeaveOneGivenMem p x i ∧
    condVarLeaveOneGivenNotMem p (Function.update x i v) i = condVarLeaveOneGivenNotMem p x i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
  · exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]

/-! ### 2. Additive Gaussian mechanism `Z_σ^{Gauss} = t̂(X, S) + σ G` -/

/-- Marginal distribution of the additive Gaussian mechanism `Z_σ^{Gauss} = t̂(X, S) + σ G`
given `X = x`. -/
noncomputable def gaussianPerturbedHTMeasure {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (σ : ℝ) (x : U → ℝ) : Measure ℝ :=
  ∑ s : Finset U,
    ENNReal.ofReal (p s) • ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩

theorem gaussianPerturbedHTMeasure_def {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (σ : ℝ) (x : U → ℝ) :
    gaussianPerturbedHTMeasure p σ x =
      ∑ s : Finset U,
        ENNReal.ofReal (p s) •
          ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

/-- Conditional distribution of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∈ S`. -/
noncomputable def gaussianPerturbedHTMeasureGivenMem {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (σ : ℝ) (x : U → ℝ) (i : U) : Measure ℝ :=
  ∑ s : Finset U,
    ENNReal.ofReal (@ite ℝ (i ∈ s) (Classical.propDecidable (i ∈ s)) (p s / inclProb₁ p i) 0) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩

theorem gaussianPerturbedHTMeasureGivenMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (σ : ℝ) (x : U → ℝ) (i : U) :
    gaussianPerturbedHTMeasureGivenMem p σ x i =
      ∑ s : Finset U,
        ENNReal.ofReal (@ite ℝ (i ∈ s) (Classical.propDecidable (i ∈ s))
          (p s / inclProb₁ p i) 0) •
          ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

/-- Conditional distribution of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∉ S`. -/
noncomputable def gaussianPerturbedHTMeasureGivenNotMem {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (σ : ℝ) (x : U → ℝ) (i : U) : Measure ℝ :=
  ∑ s : Finset U,
    ENNReal.ofReal (@ite ℝ (i ∉ s) (Classical.propDecidable (i ∉ s))
      (p s / (1 - inclProb₁ p i)) 0) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩

theorem gaussianPerturbedHTMeasureGivenNotMem_def {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (σ : ℝ) (x : U → ℝ) (i : U) :
    gaussianPerturbedHTMeasureGivenNotMem p σ x i =
      ∑ s : Finset U,
        ENNReal.ofReal (@ite ℝ (i ∉ s) (Classical.propDecidable (i ∉ s))
          (p s / (1 - inclProb₁ p i)) 0) •
          ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ s ∈ S, μ s) A = ∑ s ∈ S, μ s A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih => simp [Finset.sum_insert hs, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ s ∈ S, Integrable f (μ s)) :
    Integrable f (∑ s ∈ S, μ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    exact (hf s (Finset.mem_insert_self s S)).add_measure
      (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ s ∈ S, Integrable f (μ s)) :
    ∫ x, f x ∂(∑ s ∈ S, μ s) = ∑ s ∈ S, ∫ x, f x ∂(μ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs,
      integral_add_measure (hf s (Finset.mem_insert_self s S))
        (integrable_finset_sum_measure S μ fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)),
      ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht), Finset.sum_insert hs]

private lemma memLp_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) {f : α → ℝ} {p : ℝ≥0∞}
    (hf : ∀ s ∈ S, MemLp f p (μ s)) :
    MemLp f p (∑ s ∈ S, μ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    exact (hf s (Finset.mem_insert_self s S)).add_measure
      (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

private lemma integral_and_variance_gaussianMixture {U : Type*} [Fintype U]
    {q : Finset U → ℝ} (hq : IsSamplingPlan q) (m : Finset U → ℝ) (σ : ℝ) :
    let ν := ∑ s : Finset U, ENNReal.ofReal (q s) •
      ProbabilityTheory.gaussianReal (m s) ⟨σ ^ 2, sq_nonneg σ⟩
    IsProbabilityMeasure ν ∧
    (∫ z : ℝ, z ∂ν = ∫ s, m s ∂(planMeasure q)) ∧
    (ProbabilityTheory.variance id ν = σ ^ 2 + ProbabilityTheory.variance m (planMeasure q)) := by
  intro ν
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hprob_ν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩; dsimp only [ν]; rw [finset_sum_measure_apply]
    change (∑ s : Finset U, (ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v)
      Set.univ) = 1
    have h1 : ∀ s : Finset U,
        (ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v) Set.univ =
          ENNReal.ofReal (q s) := fun s ↦ by
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hq.1 s), hq.2, ENNReal.ofReal_one]
  have hprob_q : IsProbabilityMeasure (planMeasure q) := isProbabilityMeasure_planMeasure hq
  have hmemLp_each : ∀ s : Finset U, MemLp (id : ℝ → ℝ) 2
      (ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v) := fun s ↦
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).smul_measure
      ENNReal.ofReal_ne_top
  have hint1_each : ∀ s : Finset U, Integrable (id : ℝ → ℝ)
      (ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v) := fun s ↦
    ((ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable
      one_le_two).smul_measure ENNReal.ofReal_ne_top
  have hint2_each : ∀ s : Finset U, Integrable (fun z : ℝ ↦ z ^ 2)
      (ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v) := fun s ↦
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.smul_measure
      ENNReal.ofReal_ne_top
  have hmean : ∫ z : ℝ, z ∂ν = ∫ s, m s ∂(planMeasure q) := by
    change ∫ z : ℝ, id z ∂ν = _; dsimp only [ν]
    rw [integral_finset_sum_measure Finset.univ _ (fun s _ ↦ hint1_each s),
      integral_planMeasure_eq_sum hq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hq.1 s), smul_eq_mul]
    simp only [id_eq]; rw [ProbabilityTheory.integral_id_gaussianReal]
  have hsecond : ∫ z : ℝ, z ^ 2 ∂ν = σ ^ 2 + ∫ s, (m s) ^ 2 ∂(planMeasure q) := by
    dsimp only [ν]
    rw [integral_finset_sum_measure Finset.univ _ (fun s _ ↦ hint2_each s),
      integral_planMeasure_eq_sum hq]
    have hterm : ∀ s : Finset U,
        (∫ z : ℝ, z ^ 2 ∂(ENNReal.ofReal (q s) • ProbabilityTheory.gaussianReal (m s) v)) =
          q s * σ ^ 2 + q s * (m s) ^ 2 := by
      intro s; rw [integral_smul_measure, ENNReal.toReal_ofReal (hq.1 s), smul_eq_mul]
      have hvar_g := ProbabilityTheory.variance_eq_sub
        (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num) :
          MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal (m s) v))
      simp only [id_eq] at hvar_g
      rw [ProbabilityTheory.variance_id_gaussianReal,
        ProbabilityTheory.integral_id_gaussianReal] at hvar_g
      have hsq_g : ∫ z : ℝ, z ^ 2 ∂(ProbabilityTheory.gaussianReal (m s) v) =
          (v : ℝ) + (m s) ^ 2 := by
        change (ProbabilityTheory.gaussianReal (m s) v)[(id : ℝ → ℝ) ^ 2] = _; linarith
      rw [hsq_g]; change q s * (σ ^ 2 + (m s) ^ 2) = _; ring
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2,
      one_mul]
  have hvar : ProbabilityTheory.variance id ν =
      σ ^ 2 + ProbabilityTheory.variance m (planMeasure q) := by
    rw [ProbabilityTheory.variance_eq_sub
        (memLp_finset_sum_measure Finset.univ _ (fun s _ ↦ hmemLp_each s)),
      ProbabilityTheory.variance_eq_sub (MemLp.of_discrete)]
    change (∫ z : ℝ, z ^ 2 ∂ν) - (∫ z : ℝ, z ∂ν) ^ 2 =
      σ ^ 2 + ((∫ s, (m s) ^ 2 ∂(planMeasure q)) - (∫ s, m s ∂(planMeasure q)) ^ 2)
    rw [hsecond, hmean]; ring
  exact ⟨hprob_ν, hmean, hvar⟩

/-- `gaussianPerturbedHTMeasure p σ x` is a probability measure whenever `IsSamplingPlan p`. -/
theorem isProbabilityMeasure_gaussianPerturbedHTMeasure {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) :
    IsProbabilityMeasure (gaussianPerturbedHTMeasure p σ x) :=
  (integral_and_variance_gaussianMixture hp (htEstimator p x) σ).1

/-- `gaussianPerturbedHTMeasureGivenMem p σ x i` is a probability measure whenever
`IsSamplingPlan p` and `0 < inclProb₁ p i`. -/
theorem isProbabilityMeasure_gaussianPerturbedHTMeasureGivenMem {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hpos : 0 < inclProb₁ p i) :
    IsProbabilityMeasure (gaussianPerturbedHTMeasureGivenMem p σ x i) := by
  have hsum_i := inclProb₁_sum_classical p i
  have hprob := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i) (htEstimator p x) σ).1
  rw [gaussianPerturbedHTMeasureGivenMem_def]
  exact hprob

/-- `gaussianPerturbedHTMeasureGivenNotMem p σ x i` is a probability measure whenever
`IsSamplingPlan p` and `inclProb₁ p i < 1`. -/
theorem isProbabilityMeasure_gaussianPerturbedHTMeasureGivenNotMem {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hlt : inclProb₁ p i < 1) :
    IsProbabilityMeasure (gaussianPerturbedHTMeasureGivenNotMem p σ x i) := by
  have hsum_not := nonInclProb_sum_classical hp i
  have hprob := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) (sub_pos.mpr hlt) hsum_not)
    (htEstimator p x) σ).1
  rw [gaussianPerturbedHTMeasureGivenNotMem_def]
  exact hprob

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ s ∈ S, μ s) = ∑ s ∈ S, ∫⁻ x, f x ∂(μ s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, lintegral_add_measure, ih, Finset.sum_insert hs]

/-- `gaussianPerturbedHTMeasure p σ x` is the pushforward law of `t̂(x, S) + σ G` where
`S ~ planMeasure p` and `G ~ gaussianReal 0 1` are independent
(`arXiv:2506.14620`, Section 2.4). -/
theorem gaussianPerturbedHTMeasure_eq_map_add_gaussian {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) :
    gaussianPerturbedHTMeasure p σ x =
      ((planMeasure p).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun sw : Finset U × ℝ ↦ htEstimator p x sw.1 + σ * sw.2) := by
  have _ : IsProbabilityMeasure (planMeasure p) := isProbabilityMeasure_planMeasure hp
  let f : Finset U × ℝ → ℝ := fun sw ↦ htEstimator p x sw.1 + σ * sw.2
  have hf : Measurable f :=
    measurable_add.comp
      (((Measurable.of_discrete (f := htEstimator p x)).comp measurable_fst).prodMk
        (measurable_snd.const_mul σ))
  have hg : ∀ s : Finset U,
      (ProbabilityTheory.gaussianReal 0 1).map (fun w : ℝ ↦ htEstimator p x s + σ * w) =
        ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩ := fun s ↦ by
    change (ProbabilityTheory.gaussianReal 0 1).map
      ((htEstimator p x s + ·) ∘ (σ * ·)) = _
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one,
      ProbabilityTheory.gaussianReal_map_const_add, zero_add]
    rfl
  ext A hA
  rw [gaussianPerturbedHTMeasure_def, finset_sum_measure_apply,
    Measure.map_apply hf hA, Measure.prod_apply (hf hA),
    planMeasure_def, lintegral_finset_sum_measure Finset.univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac' s Measurable.of_discrete, ← hg s,
    Measure.map_apply ((measurable_const_mul σ).const_add (htEstimator p x s)) hA]
  rfl

/-- Unconditional expectation of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x`. -/
theorem integral_gaussianPerturbedHTMeasure {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) :
    ∫ z : ℝ, z ∂(gaussianPerturbedHTMeasure p σ x) = ∫ s, htEstimator p x s ∂(planMeasure p) :=
  (integral_and_variance_gaussianMixture hp (htEstimator p x) σ).2.1

/-- Unconditional variance of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x`. -/
theorem variance_gaussianPerturbedHTMeasure {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) :
    ProbabilityTheory.variance id (gaussianPerturbedHTMeasure p σ x) =
      σ ^ 2 + ProbabilityTheory.variance (htEstimator p x) (planMeasure p) :=
  (integral_and_variance_gaussianMixture hp (htEstimator p x) σ).2.2

/-- Conditional expectation of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∈ S`. -/
theorem integral_gaussianPerturbedHTMeasureGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hpos : 0 < inclProb₁ p i) :
    ∫ z : ℝ, z ∂(gaussianPerturbedHTMeasureGivenMem p σ x i) =
      condMeanLeaveOneGivenMem p x i + x i / inclProb₁ p i := by
  have hsum_i := inclProb₁_sum_classical p i
  have hmix := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i) (htEstimator p x) σ).2.1
  rw [gaussianPerturbedHTMeasureGivenMem_def]
  change ∫ z : ℝ, z ∂(∑ s : Finset U,
    ENNReal.ofReal (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩) = _
  rw [hmix, ← cond_planMeasure_pred_eq hp (fun s ↦ i ∈ s) hpos hsum_i]
  exact (result10_cond_exp_var_given_mem hp x hpos).1

/-- Conditional variance of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∈ S`. -/
theorem variance_gaussianPerturbedHTMeasureGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hpos : 0 < inclProb₁ p i) :
    ProbabilityTheory.variance id (gaussianPerturbedHTMeasureGivenMem p σ x i) =
      σ ^ 2 + condVarLeaveOneGivenMem p x i := by
  have hsum_i := inclProb₁_sum_classical p i
  have hmix := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∈ s) hpos hsum_i) (htEstimator p x) σ).2.2
  rw [gaussianPerturbedHTMeasureGivenMem_def]
  change ProbabilityTheory.variance id (∑ s : Finset U,
    ENNReal.ofReal (condPlanOfPred p (fun s ↦ i ∈ s) (inclProb₁ p i) s) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩) = _
  rw [hmix, ← cond_planMeasure_pred_eq hp (fun s ↦ i ∈ s) hpos hsum_i,
    (result10_cond_exp_var_given_mem hp x hpos).2]

/-- Conditional expectation of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∉ S`. -/
theorem integral_gaussianPerturbedHTMeasureGivenNotMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hlt : inclProb₁ p i < 1) :
    ∫ z : ℝ, z ∂(gaussianPerturbedHTMeasureGivenNotMem p σ x i) =
      condMeanLeaveOneGivenNotMem p x i := by
  have hsum_not := nonInclProb_sum_classical hp i
  have hmix := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) (sub_pos.mpr hlt) hsum_not)
    (htEstimator p x) σ).2.1
  rw [gaussianPerturbedHTMeasureGivenNotMem_def]
  change ∫ z : ℝ, z ∂(∑ s : Finset U,
    ENNReal.ofReal (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩) = _
  rw [hmix, ← cond_planMeasure_pred_eq hp (fun s ↦ i ∉ s) (sub_pos.mpr hlt) hsum_not]
  exact (result10_cond_exp_var_given_notMem hp x hlt).1

/-- Conditional variance of `Z_σ^{Gauss} = t̂(X, S) + σ G` given `X = x` and `i ∉ S`. -/
theorem variance_gaussianPerturbedHTMeasureGivenNotMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (σ : ℝ) (x : U → ℝ) {i : U}
    (hlt : inclProb₁ p i < 1) :
    ProbabilityTheory.variance id (gaussianPerturbedHTMeasureGivenNotMem p σ x i) =
      σ ^ 2 + condVarLeaveOneGivenNotMem p x i := by
  have hsum_not := nonInclProb_sum_classical hp i
  have hmix := (integral_and_variance_gaussianMixture
    (isSamplingPlan_condPlanOfPred hp (fun s ↦ i ∉ s) (sub_pos.mpr hlt) hsum_not)
    (htEstimator p x) σ).2.2
  rw [gaussianPerturbedHTMeasureGivenNotMem_def]
  change ProbabilityTheory.variance id (∑ s : Finset U,
    ENNReal.ofReal (condPlanOfPred p (fun s ↦ i ∉ s) (1 - inclProb₁ p i) s) •
      ProbabilityTheory.gaussianReal (htEstimator p x s) ⟨σ ^ 2, sq_nonneg σ⟩) = _
  rw [hmix, ← cond_planMeasure_pred_eq hp (fun s ↦ i ∉ s) (sub_pos.mpr hlt) hsum_not,
    (result10_cond_exp_var_given_notMem hp x hlt).2]

/-! ### 3. Standing-hypothesis non-vacuity witness -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ s ∈ S, Integrable (f s) μ) :
    Integrable (fun z ↦ ∑ s ∈ S, f s z) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    exact (hf s (Finset.mem_insert_self s S)).add (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ s ∈ S, Integrable (f s) μ) :
    ∫ z, (∑ s ∈ S, f s z) ∂μ = ∑ s ∈ S, ∫ z, f s z ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    rw [integral_add (hf s (Finset.mem_insert_self s S))
      (integrable_finset_sum_real S f fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)),
      ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)]

private lemma isProbabilityMeasure_perturbedHTMeasure_pos {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    IsProbabilityMeasure (perturbedHTMeasure p b x) := by
  have hker : ∀ μ z : ℝ, laplaceKernelDensity b (z - μ) =
      TauCeti.Probability.laplacePDFReal μ b z := fun μ z ↦ by
    rw [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb]
    simp
  have heq : perturbedHTDensity p b x =
      fun z ↦ ∑ s : Finset U, p s * TauCeti.Probability.laplacePDFReal (htEstimator p x s) b z := by
    ext z; rw [perturbedHTDensity_def]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hker]
  have hint : Integrable (perturbedHTDensity p b x) := by
    rw [heq]
    exact integrable_finset_sum_real Finset.univ _ fun s _ ↦
      (TauCeti.Probability.integrable_laplacePDFReal (htEstimator p x s)).const_mul (p s)
  have htot : ∫ z : ℝ, perturbedHTDensity p b x z = 1 := by
    rw [heq, integral_finset_sum_real Finset.univ]
    · simp_rw [integral_const_mul, TauCeti.Probability.integral_laplacePDFReal hb, mul_one]
      exact hp.2
    · intro s _
      exact (TauCeti.Probability.integrable_laplacePDFReal (htEstimator p x s)).const_mul _
  refine ⟨?_⟩
  rw [perturbedHTMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ perturbedHTDensity_nonneg hp b x z),
    htot, ENNReal.ofReal_one]

/-- Unconditional standing-hypothesis non-vacuity witness on the 3-unit population `Fin 3`:
constructs a uniform size-2 without-replacement sampling plan `p` (`p_i = 2/3 ∈ (0, 1)`), a
non-trivial characteristic vector `x ∈ characteristicDomain (Set.Icc 0 1) 1 2`, positive
Laplace and Gaussian noise scales `b > 0` and `σ > 0`, and verifies probability-measure
normalization together with Result 10. -/
theorem exists_nondegenerate_sampling_model :
    ∃ (p : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ) (b σ : ℝ),
      IsSamplingPlan p ∧
      (∀ i : Fin 3, 0 < inclProb₁ p i ∧ inclProb₁ p i < 1) ∧
      inclProb₁ p 0 ∉ ({0, 1} : Set ℝ) ∧
      x ∈ characteristicDomain (Set.Icc (0 : ℝ) 1) 1 2 ∧
      0 < b ∧
      0 < σ ∧
      IsProbabilityMeasure (perturbedHTMeasure p b x) ∧
      IsProbabilityMeasure (gaussianPerturbedHTMeasure p σ x) ∧
      ((∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset (Fin 3) | 0 ∈ s}]) =
          condMeanLeaveOneGivenMem p x 0 + x 0 / inclProb₁ p 0) ∧
        (ProbabilityTheory.variance (htEstimator p x)
            ((planMeasure p)[| {s : Finset (Fin 3) | 0 ∈ s}]) =
          condVarLeaveOneGivenMem p x 0) ∧
        (∫ s, htEstimator p x s ∂((planMeasure p)[| {s : Finset (Fin 3) | 0 ∉ s}]) =
          condMeanLeaveOneGivenNotMem p x 0) ∧
        (ProbabilityTheory.variance (htEstimator p x)
            ((planMeasure p)[| {s : Finset (Fin 3) | 0 ∉ s}]) =
          condVarLeaveOneGivenNotMem p x 0)) := by
  let w : Finset (Fin 3) → ℕ := fun s ↦ if s.card = 2 then 1 else 0
  let p : Finset (Fin 3) → ℝ := fun s ↦ (w s : ℝ) / 3
  let x : Fin 3 → ℝ := fun i ↦ (i : ℝ) / 2
  have hw_sum : (∑ s : Finset (Fin 3), w s) = 3 := by decide
  have hw_mem : ∀ i : Fin 3, (∑ s : Finset (Fin 3), if i ∈ s then w s else 0) = 2 := by
    decide
  have hp_sum : (∑ s : Finset (Fin 3), p s) = 1 := by
    simp only [p, ← Finset.sum_div, ← Nat.cast_sum, hw_sum]
    norm_num
  have hp : IsSamplingPlan p := ⟨fun s ↦ by positivity, hp_sum⟩
  have hincl : ∀ i : Fin 3, inclProb₁ p i = 2 / 3 := fun i ↦ by
    rw [inclProb₁_eq_sum_ite]
    have hcongr : (∑ s : Finset (Fin 3),
        @ite ℝ (i ∈ s) (Classical.propDecidable (i ∈ s)) (p s) 0) =
        (∑ s : Finset (Fin 3), ((if i ∈ s then w s else 0 : ℕ) : ℝ)) / 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases his : i ∈ s <;> simp [his, p]
    rw [hcongr, ← Nat.cast_sum, hw_mem i]
    norm_num
  have hbounds : ∀ i : Fin 3, 0 < inclProb₁ p i ∧ inclProb₁ p i < 1 := fun i ↦ by
    rw [hincl i]; norm_num
  have hpi0 : inclProb₁ p 0 ∉ ({0, 1} : Set ℝ) := by
    rw [hincl 0]; norm_num
  have hx : x ∈ characteristicDomain (Set.Icc (0 : ℝ) 1) 1 2 := by
    rw [mem_characteristicDomain_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
      norm_num
    · rw [totalChar_def, Fin.sum_univ_three]
      simp only [x, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
  refine ⟨p, x, 1, 1, hp, hbounds, hpi0, hx, one_pos, one_pos,
    isProbabilityMeasure_perturbedHTMeasure_pos hp one_pos x,
    isProbabilityMeasure_gaussianPerturbedHTMeasure hp 1 x,
    result10_cond_exp_var hp x hpi0⟩

end Papers.arxiv_2506_14620
