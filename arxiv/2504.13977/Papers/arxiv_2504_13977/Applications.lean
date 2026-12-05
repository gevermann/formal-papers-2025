module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.MultinomialL1
public import Papers.arxiv_2504_13977.HomogeneitySimple
public import Papers.arxiv_2504_13977.HomogeneityCompositeOracle

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Applications, Simulations, and Empirical Testing Procedures

Formalization of empirical testing procedures, confidence set inversion, varying study-size
extensions, and finite-sample unbiasedness identities for Lucas Kania, Larry Wasserman, and
Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`,
Section 6.1, Appendix J.2, and Appendix L).

## Source correspondence

* Appendix J.2 (`\label{sec:homogeneity_testing_unkown_simulations}`, lines 1904–1913): equal-`t`
  empirical variance `Ṽ`, finite-sample and asymptotic modified Cochran `C` (`ψ_C`, `ψ_{AC}`),
  and debiased Cochran `R₁`, `R₂` tests.
* Section 6.1 (`\label{sec:metaanalysis}`, lines 595, 609–611): `invertedConfidenceSet` and
  universal finite-sample coverage `invertedConfidenceSet_coverage`.
* Appendix L.1 (`\label{sec:gof_test_definitions}`, lines 2007–2045): fingerprint Binomial law,
  modified Pearson `χ²`, modified LRT, MLE, and MOM goodness-of-fit tests and unbiasedness.
* Appendix L.2 (`\label{appx:homogeneity_testing_simple_null}`, lines 2046–2084): varying-`t_i`
  simple-null `ℓ₂`, modified Pearson, modified LRT, MLE, and MOM tests.
* Appendix L.3 (`\label{appx:homogeneity_testing_composite_null}`, lines 2085–2118): varying-`t_i`
  finite-sample and asymptotic Cochran (`ψ_{χ²}`), `R₁`, and `R₂` tests and finite-sample
  unbiasedness of `V̂` and `μ̂` (repairing `\binom{Y_j}{2}` to `\binom{X_j}{2}` in eq. 2106 and
  `x_j` to `X_j` in eq. 2114).
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Varying-Sample-Size Product Law and Shared Analytical Helpers -/

section VaryingProductAndHelpers

/-- Product binomial mixture measure `P_π^{(t)} = ∏_{i=1}^n P_{π, t_i}` on `Fin n → ℕ` for
varying study sample sizes `t : Fin n → ℕ` (Section 6.1, Appendices L.2–L.3). -/
def varyingMarginalMeasure {n : ℕ} (t : Fin n → ℕ) (π : MixingDist) : Measure (Fin n → ℕ) :=
  Measure.pi fun i : Fin n ↦ marginalMeasure (t i) π

/-- Unfolding lemma for `varyingMarginalMeasure`. -/
theorem varyingMarginalMeasure_def {n : ℕ} (t : Fin n → ℕ) (π : MixingDist) :
    varyingMarginalMeasure t π = Measure.pi fun i : Fin n ↦ marginalMeasure (t i) π := rfl

instance instIsProbabilityMeasureVaryingMarginalMeasure {n : ℕ} (t : Fin n → ℕ)
    (π : MixingDist) : IsProbabilityMeasure (varyingMarginalMeasure t π) := by
  rw [varyingMarginalMeasure_def]; infer_instance

/-- Constant sample sizes `t i = t₀` recover `iidMarginalMeasure n t₀ π`. -/
@[simp]
theorem varyingMarginalMeasure_const (n t₀ : ℕ) (π : MixingDist) :
    varyingMarginalMeasure (fun _ : Fin n ↦ t₀) π = iidMarginalMeasure n t₀ π := by
  rw [varyingMarginalMeasure_def, iidMarginalMeasure_def]

/-- Every coordinate under `varyingMarginalMeasure t π` is almost surely at most `t i`. -/
theorem ae_le_varyingMarginalMeasure {n : ℕ} (t : Fin n → ℕ) (π : MixingDist) (i : Fin n) :
    ∀ᵐ x ∂(varyingMarginalMeasure t π), x i ≤ t i := by
  have hmap : (varyingMarginalMeasure t π).map (fun x : Fin n → ℕ ↦ x i) =
      marginalMeasure (t i) π :=
    (measurePreserving_eval (fun j : Fin n ↦ marginalMeasure (t j) π) i).map_eq
  have hm := ae_le_marginalMeasure (t i) π
  rw [← hmap] at hm
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hm

/-- Coordinate evaluation pushforward of `varyingMarginalMeasure t π` is `marginalMeasure (t i) π`.
-/
theorem map_varyingMarginalMeasure_eval {n : ℕ} (t : Fin n → ℕ) (π : MixingDist) (i : Fin n) :
    (varyingMarginalMeasure t π).map (fun x : Fin n → ℕ ↦ x i) = marginalMeasure (t i) π :=
  (measurePreserving_eval (fun j : Fin n ↦ marginalMeasure (t j) π) i).map_eq

/-- Distinct-pair pushforward of `varyingMarginalMeasure t π` is the product of marginals. -/
theorem map_varyingMarginalMeasure_pair {n : ℕ} (t : Fin n → ℕ) (π : MixingDist)
    {a b : Fin n} (hab : a ≠ b) :
    (varyingMarginalMeasure t π).map (fun x : Fin n → ℕ ↦ (x a, x b)) =
      (marginalMeasure (t a) π).prod (marginalMeasure (t b) π) := by
  let φ : (Fin n → ℕ) → ℕ × ℕ := fun x ↦ (x a, x b)
  refine Measure.ext_of_singleton fun w ↦ ?_
  let A : Fin n → Set ℕ := fun i ↦ if i = a then {w.1} else if i = b then {w.2} else Set.univ
  have hpre : φ ⁻¹' {w} = Set.univ.pi A := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, φ, A]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with ha hb; exacts [ha ▸ h ▸ rfl, hb ▸ h ▸ rfl, trivial]
    · have h1 := h a; have h2 := h b
      simp only [↓reduceIte, hab.symm, Set.mem_singleton_iff] at h1 h2; exact Prod.ext h1 h2
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), hpre,
    varyingMarginalMeasure_def, Measure.pi_pi,
    ← Finset.prod_mul_prod_compl ({a, b} : Finset (Fin n))]
  have hpair : ∏ i ∈ ({a, b} : Finset (Fin n)), marginalMeasure (t i) π (A i) =
      marginalMeasure (t a) π {w.1} * marginalMeasure (t b) π {w.2} := by
    rw [Finset.prod_pair hab]; simp [A, hab.symm]
  have hcompl : ∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, marginalMeasure (t i) π (A i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [A, hi.1, hi.2]
  rw [hpair, hcompl, mul_one,
    show ({w} : Set (ℕ × ℕ)) = {w.1} ×ˢ {w.2} by ext q; simp [Prod.ext_iff],
    Measure.prod_prod]

/-- A binary test `ψ` controls Type I error at level `α` under `varyingMarginalMeasure t π₀` over
`D₀`. -/
def ValidVaryingTest {n : ℕ} (t : Fin n → ℕ) (D₀ : Set MixingDist) (α : ℝ)
    (ψ : (Fin n → ℕ) → Bool) : Prop :=
  ∀ π₀ ∈ D₀, (varyingMarginalMeasure t π₀).real {x | ψ x = true} ≤ α

/-- Unfolding lemma for `ValidVaryingTest`. -/
theorem validVaryingTest_def {n : ℕ} (t : Fin n → ℕ) (D₀ : Set MixingDist) (α : ℝ)
    (ψ : (Fin n → ℕ) → Bool) :
    ValidVaryingTest t D₀ α ψ ↔
      ∀ π₀ ∈ D₀, (varyingMarginalMeasure t π₀).real {x | ψ x = true} ≤ α := Iff.rfl

private lemma bddAbove_quantile_varyingMarginalMeasure {n : ℕ} (t : Fin n → ℕ)
    (D₀ : Set MixingDist) (T : (Fin n → ℕ) → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    BddAbove {q : ℝ | ∃ π₀ ∈ D₀, q = quantile (varyingMarginalMeasure t π₀) T α} := by
  let S : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n ↦ Finset.Iic (t i)
  let B : ℝ := ∑ w ∈ S, |T w|
  refine ⟨B, fun q ⟨π₀, _, hq⟩ ↦ hq ▸ csInf_le (quantile_set_nonempty_bddBelow
    (P := varyingMarginalMeasure t π₀) (T := T) Measurable.of_discrete hα₀ hα₁).2 ?_⟩
  have hsub : {x : Fin n → ℕ | T x > B} ⊆ {x | ¬ (∀ i : Fin n, x i ≤ t i)} := fun x hx hle ↦
    not_lt.mpr ((le_abs_self _).trans (Finset.single_le_sum (f := fun w ↦ |T w|)
      (fun _ _ ↦ abs_nonneg _) (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hle i)))) hx
  have hnull : varyingMarginalMeasure t π₀ {x | T x > B} = 0 :=
    measure_mono_null hsub (ae_iff.mp (ae_all_iff.mpr (ae_le_varyingMarginalMeasure t π₀)))
  change (varyingMarginalMeasure t π₀).real {x | T x > B} ≤ α
  rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hα₀.le

/-- Composite quantile threshold test under `varyingMarginalMeasure t` controls Type I error over
any null class `D₀` at any level `0 < α`. -/
theorem varyingQuantileValidTest {n : ℕ} (t : Fin n → ℕ) (D₀ : Set MixingDist)
    (T : (Fin n → ℕ) → ℝ) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t D₀ α (fun x ↦ decide (T x >
      sSup {q : ℝ | ∃ π₀ ∈ D₀, q = quantile (varyingMarginalMeasure t π₀) T α})) := by
  by_cases hα₁ : 1 ≤ α
  · intro π₀ _; exact measureReal_le_one.trans hα₁
  · push Not at hα₁
    intro π₀ hπ₀
    have hqle : quantile (varyingMarginalMeasure t π₀) T α ≤
        sSup {q : ℝ | ∃ π₁ ∈ D₀, q = quantile (varyingMarginalMeasure t π₁) T α} :=
      le_csSup (bddAbove_quantile_varyingMarginalMeasure t D₀ T hα hα₁) ⟨π₀, hπ₀, rfl⟩
    have hsub : {x : Fin n → ℕ | decide (T x > sSup {q : ℝ | ∃ π₁ ∈ D₀,
        q = quantile (varyingMarginalMeasure t π₁) T α}) = true} ⊆
        {x : Fin n → ℕ | T x > quantile (varyingMarginalMeasure t π₀) T α} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hx ⊢; exact hqle.trans_lt hx
    exact (measureReal_mono hsub).trans (prob_gt_quantile_le Measurable.of_discrete hα)

private lemma iidCompositeQuantile_valid (n t : ℕ) (D₀ : Set MixingDist)
    (T : (Fin n → ℕ) → ℝ) {α : ℝ} (hα : 0 < α) :
    ValidTest n t D₀ α (fun x ↦ decide (T x >
      sSup {q : ℝ | ∃ π₀ ∈ D₀, q = quantile (iidMarginalMeasure n t π₀) T α})) := by
  by_cases hα₁ : 1 ≤ α
  · intro π₀ _; exact measureReal_le_one.trans hα₁
  · push Not at hα₁
    refine quantile_test_valid hα ?_
    simpa only [← varyingMarginalMeasure_const] using
      bddAbove_quantile_varyingMarginalMeasure (fun _ : Fin n ↦ t) D₀ T hα hα₁

private lemma continuous_unitMoment (j : ℕ) :
    Continuous (fun π : MixingDist ↦ unitMoment π j) := by
  let f : BoundedContinuousFunction unitInterval ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p : unitInterval ↦ (p : ℝ) ^ j, continuous_subtype_val.pow j⟩
  rw [show (fun π : MixingDist ↦ unitMoment π j) =
      fun π : MixingDist ↦ ∫ p, f p ∂(π : Measure unitInterval) from
    funext fun π ↦ by simp [unitMoment_def, f]]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma exists_max_mixing {F : MixingDist → ℝ} (hF : Continuous F) :
    ∃ πhat : MixingDist, ∀ π : MixingDist, F π ≤ F πhat :=
  let ⟨πhat, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (⟨diracMixing 0, Set.mem_univ _⟩ : (Set.univ : Set MixingDist).Nonempty) hF.continuousOn
  ⟨πhat, fun π ↦ hmax (Set.mem_univ π)⟩

private lemma exists_min_mixing {F : MixingDist → ℝ} (hF : Continuous F) :
    ∃ πhat : MixingDist, ∀ π : MixingDist, F πhat ≤ F π :=
  let ⟨πhat, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨diracMixing 0, Set.mem_univ _⟩ : (Set.univ : Set MixingDist).Nonempty) hF.continuousOn
  ⟨πhat, fun π ↦ hmin (Set.mem_univ π)⟩

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_choose_div_marginal {t j : ℕ} (hjt : j ≤ t) (π : MixingDist) :
    ∫ y, (y.choose j : ℝ) / (t.choose j : ℝ) ∂(marginalMeasure t π) = unitMoment π j := by
  have htpos : (0 : ℝ) < (t.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjt
  rw [integral_marginalMeasure_eq_integral_binomial]
  simp_rw [unitMoment_def]; congr 1; ext p
  rw [ProbabilityTheory.integral_binomial]
  simp_rw [smul_eq_mul]
  have hterm (k : ℕ) : ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k)) *
      ((k.choose j : ℝ) / (t.choose j : ℝ)) =
      if j ≤ k then ((t - j).choose (k - j) : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k)
      else 0 := by
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      have hch : (t.choose k : ℝ) * (k.choose j : ℝ) =
          (t.choose j : ℝ) * ((t - j).choose (k - j) : ℝ) := by exact_mod_cast Nat.choose_mul hjk
      have hdiv : (t.choose k : ℝ) * ((k.choose j : ℝ) / (t.choose j : ℝ)) =
          ((t - j).choose (k - j) : ℝ) := by
        rw [← mul_div_assoc, hch, mul_div_cancel_left₀ _ htpos.ne']
      calc _ = ((t.choose k : ℝ) * ((k.choose j : ℝ) / (t.choose j : ℝ))) *
              (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k) := by ring
        _ = _ := by rw [hdiv]
    · simp only [hjk, ↓reduceIte, Nat.choose_eq_zero_of_lt (not_le.mp hjk), Nat.cast_zero,
        zero_div, mul_zero]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.sum_filter,
    show (Finset.Iic t).filter (j ≤ ·) = Finset.Icc j t from by ext k; simp [and_comm],
    ← (by simp : (p : ℝ) ^ j * ((p : ℝ) + (1 - (p : ℝ))) ^ (t - j) = (p : ℝ) ^ j),
    add_pow, Finset.mul_sum]
  refine (Finset.sum_nbij' (· + j) (· - j)
    (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun r _ ↦ Nat.add_sub_cancel r j)
    (fun k hk ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1)
    (fun r hr ↦ ?_)).symm
  rw [Finset.mem_range] at hr
  rw [Nat.add_sub_cancel, show t - (r + j) = (t - j) - r by omega, pow_add]; ring

private lemma integrable_prod_marginal_pair {t₁ t₂ : ℕ} (π : MixingDist) (g : ℕ → ℕ → ℝ) :
    Integrable (fun q : ℕ × ℕ ↦ g q.1 q.2)
      ((marginalMeasure t₁ π).prod (marginalMeasure t₂ π)) := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ q ∈ (Finset.Iic t₁) ×ˢ (Finset.Iic t₂), |g q.1 q.2|) ?_
  have h1 := ae_iff.mp (ae_le_marginalMeasure t₁ π)
  have h2 := ae_iff.mp (ae_le_marginalMeasure t₂ π)
  have hprod : ∀ᵐ q : ℕ × ℕ ∂((marginalMeasure t₁ π).prod (marginalMeasure t₂ π)),
      q.1 ≤ t₁ ∧ q.2 ≤ t₂ := by
    rw [ae_iff, show {q : ℕ × ℕ | ¬ (q.1 ≤ t₁ ∧ q.2 ≤ t₂)} =
        ({m | ¬ m ≤ t₁} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {m | ¬ m ≤ t₂}) by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
            and_true, true_and, not_and]; tauto]
    exact measure_union_null (by rw [Measure.prod_prod, h1, zero_mul])
      (by rw [Measure.prod_prod, h2, mul_zero])
  filter_upwards [hprod] with q ⟨hq1, hq2⟩
  exact (Real.norm_eq_abs _).le.trans (Finset.single_le_sum
    (f := fun r : ℕ × ℕ ↦ |g r.1 r.2|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hq1, Finset.mem_Iic.mpr hq2⟩))

private lemma integral_varyingMarginalMeasure_pair {n : ℕ} (t : Fin n → ℕ) (π : MixingDist)
    {a b : Fin n} (hab : a ≠ b) (g : ℕ → ℕ → ℝ) :
    ∫ x, g (x a) (x b) ∂(varyingMarginalMeasure t π) =
      ∫ u, ∫ v, g u v ∂(marginalMeasure (t b) π) ∂(marginalMeasure (t a) π) := by
  calc ∫ x, g (x a) (x b) ∂(varyingMarginalMeasure t π)
      = ∫ q : ℕ × ℕ, g q.1 q.2 ∂((varyingMarginalMeasure t π).map (fun x ↦ (x a, x b))) :=
        (integral_map (φ := fun x : Fin n → ℕ ↦ (x a, x b))
          (f := fun q : ℕ × ℕ ↦ g q.1 q.2)
          Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ u, ∫ v, g u v ∂(marginalMeasure (t b) π) ∂(marginalMeasure (t a) π) := by
        rw [map_varyingMarginalMeasure_pair t π hab,
          integral_prod _ (integrable_prod_marginal_pair π g)]

private lemma memLp_varyingMarginalMeasure {n : ℕ} (t : Fin n → ℕ) (π : MixingDist)
    (F : (Fin n → ℕ) → ℝ) (r : ℝ≥0∞) : MemLp F r (varyingMarginalMeasure t π) := by
  let S : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n ↦ Finset.Iic (t i)
  refine MemLp.of_bound (measurable_of_countable F).aestronglyMeasurable (∑ w ∈ S, |F w|) ?_
  filter_upwards [ae_all_iff.mpr (ae_le_varyingMarginalMeasure t π)] with z hz
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun w ↦ |F w|) (fun _ _ ↦ abs_nonneg _)
    (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hz i))

end VaryingProductAndHelpers

/-! ### Goodness-of-Fit Test Definitions (Appendix L.1) -/

section GoodnessOfFitDefinitions

/-- Binomial law of the observed fingerprint `n_j ~ Bin(n, b_{j,t}(π))` under `iidMarginalMeasure`
(eq. 2010), proved via `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli`. -/
theorem iidMarginalMeasure_map_observedFingerprint (n t j : ℕ) (π : MixingDist) :
    (iidMarginalMeasure n t π).map (fun x : Fin n → ℕ ↦ observedFingerprint x j) =
      ProbabilityTheory.binomial n
        ⟨expectedFingerprint t π j, expectedFingerprint_nonneg t π j,
          expectedFingerprint_le_one t π j⟩ := by
  let b : unitInterval := ⟨expectedFingerprint t π j, expectedFingerprint_nonneg t π j,
    expectedFingerprint_le_one t π j⟩
  let P : Measure (Fin n → ℕ) := iidMarginalMeasure n t π
  let ind : ℕ → ℕ := fun m ↦ if m = j then 1 else 0
  let Y : Fin n → (Fin n → ℕ) → ℕ := fun i x ↦ ind (x i)
  have hindep : iIndepFun Y P := by
    rw [show P = Measure.pi (fun _ : Fin n ↦ marginalMeasure t π) from iidMarginalMeasure_def n t π]
    exact iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmap_ind : (marginalMeasure t π).map ind = Ber((1 : ℕ), 0, b) := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    rcases eq_or_ne k 1 with rfl | hk1
    · have hpre : ind ⁻¹' {1} = {j} := by ext m; simp [ind]
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t π) _),
        ← measureReal_def, marginalMeasure_real_singleton,
        bernoulliMeasure_apply_of_mem_of_notMem b (measurableSet_singleton 1) rfl (by simp),
        ← ENNReal.ofReal_coe_nnreal]; rfl
    · rcases eq_or_ne k 0 with rfl | hk0
      · have hpre : ind ⁻¹' {0} = ({j} : Set ℕ)ᶜ := by ext m; simp [ind]
        rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton j),
          ← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t π) _),
          ← measureReal_def, marginalMeasure_real_singleton,
          bernoulliMeasure_apply_of_notMem_of_mem b (measurableSet_singleton 0) (by simp) rfl,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 b.2.1, ← ENNReal.ofReal_coe_nnreal]
        congr 1
      · have hpre : ind ⁻¹' {k} = ∅ := by
          ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, ind]; split_ifs <;> omega
        rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem b
          (measurableSet_singleton k) (by simpa using hk1.symm) (by simpa using hk0.symm)]
  have hY : ∀ i : Fin n, HasLaw (Y i) Ber((1 : ℕ), 0, b) P := fun i ↦
    ⟨Measurable.of_discrete.aemeasurable, by
      rw [show Y i = ind ∘ (fun x : Fin n → ℕ ↦ x i) from rfl,
        ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        show P.map (fun x : Fin n → ℕ ↦ x i) = marginalMeasure t π from
          (measurePreserving_eval (fun _ : Fin n ↦ marginalMeasure t π) i).map_eq, hmap_ind]⟩
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hY
  have hobs : (fun x : Fin n → ℕ ↦ observedFingerprint x j) = fun x ↦ ∑ i : Fin n, Y i x := by
    ext x; simp [observedFingerprint_def, Y, ind]
  simpa only [hobs, Fintype.card_fin] using hlaw.map_eq

private lemma hasLaw_cast_observedFingerprint (n t j : ℕ) (π : MixingDist) :
    HasLaw (fun x : Fin n → ℕ ↦ (observedFingerprint x j : ℝ))
      Bin(ℝ, n, ⟨expectedFingerprint t π j, expectedFingerprint_nonneg t π j,
        expectedFingerprint_le_one t π j⟩)
      (iidMarginalMeasure n t π) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) _ _).comp
    ⟨Measurable.of_discrete.aemeasurable, iidMarginalMeasure_map_observedFingerprint n t j π⟩

/-- Expectation identity `E[n_j / n] = b_{j,t}(π)` for `1 ≤ n` (eq. 2010). -/
theorem observedFingerprint_expectation {n : ℕ} (hn : 1 ≤ n) (t j : ℕ) (π : MixingDist) :
    ∫ x, (observedFingerprint x j : ℝ) / (n : ℝ) ∂(iidMarginalMeasure n t π) =
      expectedFingerprint t π j := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [integral_div, ProbabilityTheory.integral_of_hasLaw_binomial
    (hasLaw_cast_observedFingerprint n t j π), mul_div_cancel_right₀ _ hn0]

/-- Variance identity `Var[n_j / n] = μ_{b_{j,t}(π)} / n` for `1 ≤ n` (eq. 2010). -/
theorem observedFingerprint_variance {n : ℕ} (hn : 1 ≤ n) (t j : ℕ) (π : MixingDist) :
    variance (fun x : Fin n → ℕ ↦ (observedFingerprint x j : ℝ) / (n : ℝ))
        (iidMarginalMeasure n t π) =
      muVal (expectedFingerprint t π j) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [show (fun x : Fin n → ℕ ↦ (observedFingerprint x j : ℝ) / (n : ℝ)) =
      fun x ↦ (n : ℝ)⁻¹ * (observedFingerprint x j : ℝ) from by ext x; ring,
    variance_const_mul, TauCeti.Probability.variance_of_hasLaw_binomial
      (hasLaw_cast_observedFingerprint n t j π), muVal_apply]
  field_simp [hn0]

/-- Modified Pearson's $\chi^2$ statistic with truncation floor `γ` (eq. 2014). -/
def modifiedPearsonStat (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (x : Fin n → ℕ) : ℝ :=
  (1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
    ((observedFingerprint x j : ℝ) / (n : ℝ) - expectedFingerprint t π₀ j) ^ 2 /
      max (muVal (expectedFingerprint t π₀ j)) γ

/-- Unfolding lemma for `modifiedPearsonStat`. -/
theorem modifiedPearsonStat_def (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    modifiedPearsonStat n t γ π₀ x = (1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
      ((observedFingerprint x j : ℝ) / (n : ℝ) - expectedFingerprint t π₀ j) ^ 2 /
        max (muVal (expectedFingerprint t π₀ j)) γ := rfl

/-- Nonnegativity of `modifiedPearsonStat`. -/
theorem modifiedPearsonStat_nonneg (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    0 ≤ modifiedPearsonStat n t γ π₀ x := by
  rw [modifiedPearsonStat_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) ?_)
  exact (muVal_nonneg (expectedFingerprint_nonneg t π₀ j)
    (expectedFingerprint_le_one t π₀ j)).trans (le_max_left _ _)

/-- Modified Pearson's $\chi^2$ test (eq. 2014). -/
def modifiedPearsonTest (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (modifiedPearsonStat n t γ π₀ x >
    quantile (iidMarginalMeasure n t π₀) (modifiedPearsonStat n t γ π₀) α)

/-- Level-`α` Type I error validity of `modifiedPearsonTest` for any `0 < α`. -/
theorem modifiedPearsonTest_valid (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (modifiedPearsonTest n t γ π₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Modified Likelihood Ratio Test (LRT) statistic with truncation floor `γ` (eq. 2018). -/
def modifiedLrtStat (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (x : Fin n → ℕ) : ℝ :=
  |(1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
    ((observedFingerprint x j : ℝ) / (n : ℝ)) *
      Real.log (max ((observedFingerprint x j : ℝ) / (n : ℝ)) γ /
        max (expectedFingerprint t π₀ j) γ)|

/-- Unfolding lemma for `modifiedLrtStat`. -/
theorem modifiedLrtStat_def (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    modifiedLrtStat n t γ π₀ x = |(1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
      ((observedFingerprint x j : ℝ) / (n : ℝ)) *
        Real.log (max ((observedFingerprint x j : ℝ) / (n : ℝ)) γ /
          max (expectedFingerprint t π₀ j) γ)| := rfl

/-- Modified Likelihood Ratio Test (eq. 2018). -/
def modifiedLrtTest (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (modifiedLrtStat n t γ π₀ x >
    quantile (iidMarginalMeasure n t π₀) (modifiedLrtStat n t γ π₀) α)

/-- Level-`α` Type I error validity of `modifiedLrtTest` for any `0 < α`. -/
theorem modifiedLrtTest_valid (n t : ℕ) (γ : ℝ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (modifiedLrtTest n t γ π₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Sample-sum form of the modified MLE log-likelihood objective (eq. 2024). -/
def modifiedMleSampleObj (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) : ℝ :=
  ∑ i : Fin n, Real.log (max γ (expectedFingerprint t π (x i)))

/-- Unfolding lemma for `modifiedMleSampleObj`. -/
theorem modifiedMleSampleObj_def (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) :
    modifiedMleSampleObj n t γ x π =
      ∑ i : Fin n, Real.log (max γ (expectedFingerprint t π (x i))) := rfl

/-- Fingerprint form of the modified MLE log-likelihood objective (eq. 2030). -/
def modifiedMleObj (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) : ℝ :=
  ∑ j ∈ Finset.Iic t,
    ((observedFingerprint x j : ℝ) / (n : ℝ)) * Real.log (max γ (expectedFingerprint t π j))

/-- Unfolding lemma for `modifiedMleObj`. -/
theorem modifiedMleObj_def (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) :
    modifiedMleObj n t γ x π = ∑ j ∈ Finset.Iic t,
      ((observedFingerprint x j : ℝ) / (n : ℝ)) *
        Real.log (max γ (expectedFingerprint t π j)) := rfl

/-- Equivalence of sample log-likelihood (eq. 2024) and `n` times the fingerprint objective
(eqs. 2025, 2030) whenever `∀ i, x i ≤ t`. -/
theorem modifiedMleObj_eq_fingerprint {n t : ℕ} (γ : ℝ) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t)
    (π : MixingDist) :
    modifiedMleSampleObj n t γ x π = (n : ℝ) * modifiedMleObj n t γ x π := by
  rw [modifiedMleSampleObj_def, modifiedMleObj_def, Finset.mul_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let L : ℕ → ℝ := fun j ↦ Real.log (max γ (expectedFingerprint t π j))
    have hpt : ∀ j ∈ Finset.Iic t,
        (n : ℝ) * (((observedFingerprint x j : ℝ) / (n : ℝ)) * L j) =
          ∑ i : Fin n, if x i = j then L j else 0 := fun j _ ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ hn0, observedFingerprint_def, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (x i) (fun j _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (Finset.mem_Iic.mpr (hx i)) hnot)]
    simp only [↓reduceIte]; rfl

/-- Predicate asserting that `πhat` maximizes the modified MLE objective `modifiedMleObj`. -/
def isMleEstimator (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) (πhat : MixingDist) : Prop :=
  ∀ π : MixingDist, modifiedMleObj n t γ x π ≤ modifiedMleObj n t γ x πhat

/-- Non-vacuity of the modified MLE optimization problem for `0 < γ`. -/
theorem exists_mleEstimator (n t : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : Fin n → ℕ) :
    ∃ πhat : MixingDist, isMleEstimator n t γ x πhat := by
  refine exists_max_mixing ?_
  rw [show modifiedMleObj n t γ x = fun π ↦ ∑ j ∈ Finset.Iic t,
      ((observedFingerprint x j : ℝ) / (n : ℝ)) * Real.log (max γ (expectedFingerprint t π j))
    from funext (modifiedMleObj_def n t γ x)]
  exact continuous_finset_sum' _ _ fun j _ ↦ Continuous.mul continuous_const
    (Continuous.log (continuous_const.max (continuous_expectedFingerprint t j))
      fun π ↦ ne_of_gt (lt_of_lt_of_le hγ (le_max_left _ _)))

/-- Canonical choice of modified MLE estimator for `0 < γ`. -/
def mleEstimator (n t : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : Fin n → ℕ) : MixingDist :=
  (exists_mleEstimator n t hγ x).choose

/-- `mleEstimator` satisfies `isMleEstimator`. -/
theorem mleEstimator_isMle (n t : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : Fin n → ℕ) :
    isMleEstimator n t γ x (mleEstimator n t hγ x) :=
  (exists_mleEstimator n t hγ x).choose_spec

/-- Distance-to-MLE goodness-of-fit test `W_1(π̂_MLE, π₀)` (eq. 2033). -/
def mleDistanceTest (n t : ℕ) {γ : ℝ} (hγ : 0 < γ) (π₀ : MixingDist) (α : ℝ) :
    (Fin n → ℕ) → Bool :=
  fun x ↦ decide (w1Dist (mleEstimator n t hγ x) π₀ >
    quantile (iidMarginalMeasure n t π₀) (fun y ↦ w1Dist (mleEstimator n t hγ y) π₀) α)

/-- Level-`α` Type I error validity of `mleDistanceTest` for any `0 < α`. -/
theorem mleDistanceTest_valid (n t : ℕ) {γ : ℝ} (hγ : 0 < γ) (π₀ : MixingDist)
    {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (mleDistanceTest n t hγ π₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Unbiased `j`-th moment estimator `m̂_j(X) = n⁻¹ ∑_i C(X_i, j) / C(t, j)` (eq. 2039). -/
def unbiasedMomentEst (n t : ℕ) (x : Fin n → ℕ) (j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).choose j : ℝ) / (t.choose j : ℝ)

/-- Unfolding lemma for `unbiasedMomentEst`. -/
theorem unbiasedMomentEst_def (n t : ℕ) (x : Fin n → ℕ) (j : ℕ) :
    unbiasedMomentEst n t x j =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).choose j : ℝ) / (t.choose j : ℝ) := rfl

/-- Exact finite-sample unbiasedness `E[m̂_j(X)] = m_j(π)` for `1 ≤ n` and `j ≤ t` (eq. 2039). -/
theorem unbiasedMomentEst_expectation {n : ℕ} (hn : 1 ≤ n) {t j : ℕ} (hjt : j ≤ t)
    (π : MixingDist) :
    ∫ x, unbiasedMomentEst n t x j ∂(iidMarginalMeasure n t π) = unitMoment π j := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp_rw [unbiasedMomentEst_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    (memLp_iidMarginalMeasure n t π _ 1).integrable le_rfl]
  have hterm (i : Fin n) :
      ∫ x : Fin n → ℕ, ((x i).choose j : ℝ) / (t.choose j : ℝ) ∂(iidMarginalMeasure n t π) =
        unitMoment π j := by
    have hmap : (iidMarginalMeasure n t π).map (fun x : Fin n → ℕ ↦ x i) = marginalMeasure t π :=
      varyingMarginalMeasure_const n t π ▸ map_varyingMarginalMeasure_eval (fun _ : Fin n ↦ t) π i
    calc ∫ x : Fin n → ℕ, ((x i).choose j : ℝ) / (t.choose j : ℝ) ∂(iidMarginalMeasure n t π)
        = ∫ y : ℕ, (y.choose j : ℝ) / (t.choose j : ℝ)
            ∂((iidMarginalMeasure n t π).map (fun x ↦ x i)) :=
          (integral_map (φ := fun x : Fin n → ℕ ↦ x i)
            (f := fun y : ℕ ↦ (y.choose j : ℝ) / (t.choose j : ℝ))
            Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable).symm
      _ = unitMoment π j := by rw [hmap, integral_choose_div_marginal hjt π]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Method of Moments `L_1` moment-matching objective `∑_{j=0}^t |m_j(π) - m̂_j(X)|` (eq. 2041).
-/
def momObjective (n t : ℕ) (x : Fin n → ℕ) (π : MixingDist) : ℝ :=
  ∑ j ∈ Finset.Iic t, |unitMoment π j - unbiasedMomentEst n t x j|

/-- Unfolding lemma for `momObjective`. -/
theorem momObjective_def (n t : ℕ) (x : Fin n → ℕ) (π : MixingDist) :
    momObjective n t x π =
      ∑ j ∈ Finset.Iic t, |unitMoment π j - unbiasedMomentEst n t x j| := rfl

/-- Predicate asserting that `πhat` minimizes `momObjective` (eq. 2041). -/
def isMomEstimator (n t : ℕ) (x : Fin n → ℕ) (πhat : MixingDist) : Prop :=
  ∀ π : MixingDist, momObjective n t x πhat ≤ momObjective n t x π

/-- Non-vacuity of the MOM optimization problem via compactness of `MixingDist`. -/
theorem exists_momEstimator (n t : ℕ) (x : Fin n → ℕ) :
    ∃ πhat : MixingDist, isMomEstimator n t x πhat := by
  refine exists_min_mixing ?_
  rw [show momObjective n t x = fun π ↦
      ∑ j ∈ Finset.Iic t, |unitMoment π j - unbiasedMomentEst n t x j| from
    funext (momObjective_def n t x)]
  exact continuous_finset_sum' _ _ fun j _ ↦ (continuous_unitMoment j |>.sub continuous_const).abs

/-- Canonical choice of MOM estimator. -/
def momEstimator (n t : ℕ) (x : Fin n → ℕ) : MixingDist :=
  (exists_momEstimator n t x).choose

/-- `momEstimator` satisfies `isMomEstimator`. -/
theorem momEstimator_isMom (n t : ℕ) (x : Fin n → ℕ) :
    isMomEstimator n t x (momEstimator n t x) :=
  (exists_momEstimator n t x).choose_spec

/-- Distance-to-MOM goodness-of-fit test `W_1(π̂_MOM, π₀)` (eq. 2043). -/
def momDistanceTest (n t : ℕ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (w1Dist (momEstimator n t x) π₀ >
    quantile (iidMarginalMeasure n t π₀) (fun y ↦ w1Dist (momEstimator n t y) π₀) α)

/-- Level-`α` Type I error validity of `momDistanceTest` for any `0 < α`. -/
theorem momDistanceTest_valid (n t : ℕ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (momDistanceTest n t π₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

end GoodnessOfFitDefinitions

/-! ### Confidence Set Inversion & Varying-`t_i` Simple-Null Tests (Section 6.1, App. L.2) -/

section SimpleHomogeneityVarying

/-- Confidence set obtained by inverting a family of point-mass tests `ψ p₀`
(Section 6.1, eq. 595 / lines 609–611): `C(X) = {p₀ ∈ [0, 1] | ψ p₀ X = false}`. -/
def invertedConfidenceSet {n : ℕ} (ψ : unitInterval → (Fin n → ℕ) → Bool) (x : Fin n → ℕ) :
    Set unitInterval :=
  {p₀ : unitInterval | ψ p₀ x = false}

/-- Unfolding lemma for `invertedConfidenceSet`. -/
theorem invertedConfidenceSet_def {n : ℕ} (ψ : unitInterval → (Fin n → ℕ) → Bool) (x : Fin n → ℕ) :
    invertedConfidenceSet ψ x = {p₀ : unitInterval | ψ p₀ x = false} := rfl

/-- Membership characterization for `invertedConfidenceSet`. -/
@[simp]
theorem mem_invertedConfidenceSet {n : ℕ} (ψ : unitInterval → (Fin n → ℕ) → Bool)
    (x : Fin n → ℕ) (p₀ : unitInterval) :
    p₀ ∈ invertedConfidenceSet ψ x ↔ ψ p₀ x = false := Iff.rfl

/-- Universal finite-sample coverage guarantee: if `ψ p₀` controls Type I error by `α` under
`varyingMarginalMeasure t (diracMixing p₀)`, then `invertedConfidenceSet ψ` covers `p₀` with
probability at least `1 - α`. -/
theorem invertedConfidenceSet_coverage {n : ℕ} (t : Fin n → ℕ)
    (ψ : unitInterval → (Fin n → ℕ) → Bool) {α : ℝ}
    (hψ : ∀ p₀ : unitInterval, ValidVaryingTest t {diracMixing p₀} α (ψ p₀))
    (p₀ : unitInterval) :
    1 - α ≤ (varyingMarginalMeasure t (diracMixing p₀)).real
      {x | p₀ ∈ invertedConfidenceSet ψ x} := by
  have hcompl : ({x : Fin n → ℕ | p₀ ∈ invertedConfidenceSet ψ x} : Set (Fin n → ℕ)) =
      {x : Fin n → ℕ | ψ p₀ x = true}ᶜ := by
    ext x; cases h : ψ p₀ x <;> simp [h]
  have hm : MeasurableSet {x : Fin n → ℕ | ψ p₀ x = true} :=
    {x : Fin n → ℕ | ψ p₀ x = true}.to_countable.measurableSet
  rw [hcompl, probReal_compl_eq_one_sub hm]
  linarith [hψ p₀ (diracMixing p₀) (Set.mem_singleton _)]

/-- Varying-`t_i` $\ell_2$ homogeneity statistic `n⁻¹ ∑_i (X_i / t_i - p₀)^2` (eq. 2053). -/
def varyingL2Stat {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) (x : Fin n → ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i : ℝ) / (t i : ℝ) - (p₀ : ℝ)) ^ 2

/-- Unfolding lemma for `varyingL2Stat`. -/
theorem varyingL2Stat_def {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) (x : Fin n → ℕ) :
    varyingL2Stat t p₀ x = (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i : ℝ) / (t i : ℝ) - (p₀ : ℝ)) ^ 2 := rfl

/-- Varying-`t_i` $\ell_2$ homogeneity test (eq. 2055). -/
def varyingL2Test {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingL2Stat t p₀ x >
    quantile (varyingMarginalMeasure t (diracMixing p₀)) (varyingL2Stat t p₀) α)

/-- Level-`α` Type I error validity of `varyingL2Test` for any `0 < α`. -/
theorem varyingL2Test_valid {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t {diracMixing p₀} α (varyingL2Test t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Varying-`t_i` modified Pearson's $\chi^2$ statistic `n⁻¹ ∑_i t_i * (X_i / t_i - p₀)^2`
(eq. 2062, omitting the constant factor `μ_{p₀}` of eq. 2060 for numerical stability). -/
def varyingModifiedPearsonStat {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval)
    (x : Fin n → ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (t i : ℝ) * ((x i : ℝ) / (t i : ℝ) - (p₀ : ℝ)) ^ 2

/-- Unfolding lemma for `varyingModifiedPearsonStat`. -/
theorem varyingModifiedPearsonStat_def {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval)
    (x : Fin n → ℕ) :
    varyingModifiedPearsonStat t p₀ x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (t i : ℝ) * ((x i : ℝ) / (t i : ℝ) - (p₀ : ℝ)) ^ 2 := rfl

/-- Varying-`t_i` modified Pearson's $\chi^2$ test (eq. 2062). -/
def varyingModifiedPearsonTest {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) (α : ℝ) :
    (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingModifiedPearsonStat t p₀ x >
    quantile (varyingMarginalMeasure t (diracMixing p₀)) (varyingModifiedPearsonStat t p₀) α)

/-- Level-`α` Type I error validity of `varyingModifiedPearsonTest` for any `0 < α`. -/
theorem varyingModifiedPearsonTest_valid {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval)
    {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t {diracMixing p₀} α (varyingModifiedPearsonTest t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Varying-`t_i` modified Likelihood Ratio Test (LRT) statistic (eq. 2066). -/
def varyingModifiedLrtStat {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (p₀ : unitInterval)
    (x : Fin n → ℕ) : ℝ :=
  |(n : ℝ)⁻¹ * ∑ i : Fin n,
    ((x i : ℝ) * Real.log (max ((x i : ℝ) / (t i : ℝ)) γ / max (p₀ : ℝ) γ) +
      ((t i : ℝ) - (x i : ℝ)) *
        Real.log (max (1 - (x i : ℝ) / (t i : ℝ)) γ / max (1 - (p₀ : ℝ)) γ))|

/-- Unfolding lemma for `varyingModifiedLrtStat`. -/
theorem varyingModifiedLrtStat_def {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (p₀ : unitInterval)
    (x : Fin n → ℕ) :
    varyingModifiedLrtStat t γ p₀ x = |(n : ℝ)⁻¹ * ∑ i : Fin n,
      ((x i : ℝ) * Real.log (max ((x i : ℝ) / (t i : ℝ)) γ / max (p₀ : ℝ) γ) +
        ((t i : ℝ) - (x i : ℝ)) *
          Real.log (max (1 - (x i : ℝ) / (t i : ℝ)) γ / max (1 - (p₀ : ℝ)) γ))| := rfl

/-- Varying-`t_i` modified LRT test (eq. 2068). -/
def varyingModifiedLrtTest {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (p₀ : unitInterval) (α : ℝ) :
    (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingModifiedLrtStat t γ p₀ x >
    quantile (varyingMarginalMeasure t (diracMixing p₀)) (varyingModifiedLrtStat t γ p₀) α)

/-- Level-`α` Type I error validity of `varyingModifiedLrtTest` for any `0 < α`. -/
theorem varyingModifiedLrtTest_valid {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (p₀ : unitInterval)
    {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t {diracMixing p₀} α (varyingModifiedLrtTest t γ p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Varying-`t_i` modified MLE log-likelihood objective (eq. 2071). -/
def varyingMleObj {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) : ℝ :=
  ∑ i : Fin n, Real.log (max γ (expectedFingerprint (t i) π (x i)))

/-- Unfolding lemma for `varyingMleObj`. -/
theorem varyingMleObj_def {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) (π : MixingDist) :
    varyingMleObj t γ x π =
      ∑ i : Fin n, Real.log (max γ (expectedFingerprint (t i) π (x i))) := rfl

/-- Predicate asserting that `πhat` maximizes `varyingMleObj` (eq. 2071). -/
def isVaryingMleEstimator {n : ℕ} (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ)
    (πhat : MixingDist) : Prop :=
  ∀ π : MixingDist, varyingMleObj t γ x π ≤ varyingMleObj t γ x πhat

/-- Non-vacuity of the varying-`t_i` modified MLE optimization problem for `0 < γ`. -/
theorem exists_varyingMleEstimator {n : ℕ} (t : Fin n → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (x : Fin n → ℕ) :
    ∃ πhat : MixingDist, isVaryingMleEstimator t γ x πhat := by
  refine exists_max_mixing ?_
  rw [show varyingMleObj t γ x = fun π ↦
      ∑ i : Fin n, Real.log (max γ (expectedFingerprint (t i) π (x i))) from
    funext (varyingMleObj_def t γ x)]
  exact continuous_finset_sum' _ _ fun i _ ↦ Continuous.log
    (continuous_const.max (continuous_expectedFingerprint (t i) (x i)))
    fun π ↦ ne_of_gt (lt_of_lt_of_le hγ (le_max_left _ _))

/-- Canonical choice of varying-`t_i` modified MLE estimator for `0 < γ`. -/
def varyingMleEstimator {n : ℕ} (t : Fin n → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (x : Fin n → ℕ) : MixingDist :=
  (exists_varyingMleEstimator t hγ x).choose

/-- Varying-`t_i` distance-to-MLE homogeneity test `W_1(π̂_MLE, δ_{p₀})` (eq. 2074). -/
def varyingMleDistanceTest {n : ℕ} (t : Fin n → ℕ) {γ : ℝ} (hγ : 0 < γ) (p₀ : unitInterval)
    (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (w1Dist (varyingMleEstimator t hγ x) (diracMixing p₀) >
    quantile (varyingMarginalMeasure t (diracMixing p₀))
      (fun y ↦ w1Dist (varyingMleEstimator t hγ y) (diracMixing p₀)) α)

/-- Level-`α` Type I error validity of `varyingMleDistanceTest` for any `0 < α`. -/
theorem varyingMleDistanceTest_valid {n : ℕ} (t : Fin n → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t {diracMixing p₀} α (varyingMleDistanceTest t hγ p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Varying-`t_i` unbiased `j`-th moment estimator averaging over studies with `j ≤ t_i`
(eq. 2080). -/
def varyingMomEst {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) (j : ℕ) : ℝ :=
  (∑ i : Fin n, if j ≤ t i then ((x i).choose j : ℝ) / ((t i).choose j : ℝ) else 0) /
    (∑ i : Fin n, if j ≤ t i then (1 : ℝ) else 0)

/-- Unfolding lemma for `varyingMomEst`. -/
theorem varyingMomEst_def {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) (j : ℕ) :
    varyingMomEst t x j =
      (∑ i : Fin n, if j ≤ t i then ((x i).choose j : ℝ) / ((t i).choose j : ℝ) else 0) /
        (∑ i : Fin n, if j ≤ t i then (1 : ℝ) else 0) := rfl

/-- Exact finite-sample unbiasedness `E[varyingMomEst t X j] = m_j(π)` whenever `∃ i, j ≤ t i`
(eq. 2080). -/
theorem varyingMomEst_expectation {n : ℕ} (t : Fin n → ℕ) {j : ℕ} (hj : ∃ i, j ≤ t i)
    (π : MixingDist) :
    ∫ x, varyingMomEst t x j ∂(varyingMarginalMeasure t π) = unitMoment π j := by
  let N : ℝ := ∑ i : Fin n, if j ≤ t i then (1 : ℝ) else 0
  obtain ⟨i₀, hi₀⟩ := hj
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one ((by simp [hi₀] :
      (1 : ℝ) ≤ if j ≤ t i₀ then (1 : ℝ) else 0).trans
    (Finset.single_le_sum (f := fun i : Fin n ↦ if j ≤ t i then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)))
  have hterm (i : Fin n) :
      ∫ x : Fin n → ℕ,
          (if j ≤ t i then ((x i).choose j : ℝ) / ((t i).choose j : ℝ) else 0)
        ∂(varyingMarginalMeasure t π) =
      if j ≤ t i then unitMoment π j else 0 := by
    by_cases hij : j ≤ t i
    · simp only [hij, ↓reduceIte]
      calc ∫ x : Fin n → ℕ, ((x i).choose j : ℝ) / ((t i).choose j : ℝ)
            ∂(varyingMarginalMeasure t π)
          = ∫ y : ℕ, (y.choose j : ℝ) / ((t i).choose j : ℝ)
              ∂((varyingMarginalMeasure t π).map (fun x ↦ x i)) :=
            (integral_map (φ := fun x : Fin n → ℕ ↦ x i)
              (f := fun y : ℕ ↦ (y.choose j : ℝ) / ((t i).choose j : ℝ))
              Measurable.of_discrete.aemeasurable
              Measurable.of_discrete.aestronglyMeasurable).symm
        _ = unitMoment π j := by
            rw [map_varyingMarginalMeasure_eval t π i, integral_choose_div_marginal hij π]
    · simp [hij]
  simp_rw [varyingMomEst_def]
  rw [integral_div, integral_finsetSum _ fun i _ ↦
    (memLp_varyingMarginalMeasure t π _ 1).integrable le_rfl,
    Finset.sum_congr rfl fun i _ ↦ hterm i,
    show (∑ i : Fin n, if j ≤ t i then unitMoment π j else 0) = N * unitMoment π j from by
      simp_rw [N, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp,
    mul_div_cancel_left₀ _ hN_pos.ne']

/-- Varying-`t_i` MOM `L_1` moment-matching objective over `0 ≤ j ≤ sup_i t_i` (eq. 2080). -/
def varyingMomObj {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) (π : MixingDist) : ℝ :=
  ∑ j ∈ Finset.Iic (Finset.univ.sup t), |unitMoment π j - varyingMomEst t x j|

/-- Unfolding lemma for `varyingMomObj`. -/
theorem varyingMomObj_def {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) (π : MixingDist) :
    varyingMomObj t x π =
      ∑ j ∈ Finset.Iic (Finset.univ.sup t), |unitMoment π j - varyingMomEst t x j| := rfl

/-- Predicate asserting that `πhat` minimizes `varyingMomObj` (eq. 2080). -/
def isVaryingMomEstimator {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) (πhat : MixingDist) : Prop :=
  ∀ π : MixingDist, varyingMomObj t x πhat ≤ varyingMomObj t x π

/-- Non-vacuity of the varying-`t_i` MOM optimization problem via compactness of `MixingDist`. -/
theorem exists_varyingMomEstimator {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) :
    ∃ πhat : MixingDist, isVaryingMomEstimator t x πhat := by
  refine exists_min_mixing ?_
  rw [show varyingMomObj t x = fun π ↦
      ∑ j ∈ Finset.Iic (Finset.univ.sup t), |unitMoment π j - varyingMomEst t x j| from
    funext (varyingMomObj_def t x)]
  exact continuous_finset_sum' _ _ fun j _ ↦ (continuous_unitMoment j |>.sub continuous_const).abs

/-- Canonical choice of varying-`t_i` MOM estimator. -/
def varyingMomEstimator {n : ℕ} (t : Fin n → ℕ) (x : Fin n → ℕ) : MixingDist :=
  (exists_varyingMomEstimator t x).choose

/-- Varying-`t_i` distance-to-MOM homogeneity test `W_1(π̂_MOM, δ_{p₀})` (eq. 2082). -/
def varyingMomDistanceTest {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval) (α : ℝ) :
    (Fin n → ℕ) → Bool :=
  fun x ↦ decide (w1Dist (varyingMomEstimator t x) (diracMixing p₀) >
    quantile (varyingMarginalMeasure t (diracMixing p₀))
      (fun y ↦ w1Dist (varyingMomEstimator t y) (diracMixing p₀)) α)

/-- Level-`α` Type I error validity of `varyingMomDistanceTest` for any `0 < α`. -/
theorem varyingMomDistanceTest_valid {n : ℕ} (t : Fin n → ℕ) (p₀ : unitInterval)
    {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t {diracMixing p₀} α (varyingMomDistanceTest t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

end SimpleHomogeneityVarying

/-! ### Composite-Null Homogeneity Tests and Varying-`t_i` Debiasing (App. J.2, App. L.3) -/

section CompositeHomogeneityTests

/-- Empirical sample variance `Ṽ(X) = (n - 1)⁻¹ ∑_i (X_i / t - m̂_1(X))^2` (App. J.2, l. 1905). -/
def empiricalSampleVar (n t : ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ *
    ∑ i : Fin n, ((x i : ℝ) / (t : ℝ) - (n : ℝ)⁻¹ * ∑ k : Fin n, (x k : ℝ) / (t : ℝ)) ^ 2

/-- Unfolding lemma for `empiricalSampleVar`. -/
theorem empiricalSampleVar_def (n t : ℕ) (x : Fin n → ℕ) :
    empiricalSampleVar n t x = ((n : ℝ) - 1)⁻¹ *
      ∑ i : Fin n, ((x i : ℝ) / (t : ℝ) - (n : ℝ)⁻¹ * ∑ k : Fin n, (x k : ℝ) / (t : ℝ)) ^ 2 := rfl

/-- Modified Cochran's $\chi^2$ statistic `C(X) = t * Ṽ(X) / max(μ_{m̂_1(X)}, γ)` (line 1906). -/
def modifiedCochranStat (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  (t : ℝ) * (empiricalSampleVar n t x /
    max (muVal ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i : ℝ) / (t : ℝ))) γ)

/-- Unfolding lemma for `modifiedCochranStat`. -/
theorem modifiedCochranStat_def (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    modifiedCochranStat n t γ x = (t : ℝ) * (empiricalSampleVar n t x /
      max (muVal ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i : ℝ) / (t : ℝ))) γ) := rfl

/-- Debiased Cochran (V.1) statistic `R₁(X) = t * V̂(X) / max(μ_{m̂_1(X)}, γ)` (eq. 1909). -/
def debiasedCochranV1Stat (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  (t : ℝ) * (hatV n t x / max (muVal ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i : ℝ) / (t : ℝ))) γ)

/-- Unfolding lemma for `debiasedCochranV1Stat`. -/
theorem debiasedCochranV1Stat_def (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    debiasedCochranV1Stat n t γ x = (t : ℝ) * (hatV n t x /
      max (muVal ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i : ℝ) / (t : ℝ))) γ) := rfl

/-- Debiased Cochran's $\chi^2$ (V.2) statistic `R₂(X) = t * V̂(X) / max(μ̂(X), γ)` (eq. 1911). -/
def debiasedCochranV2Stat (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  (t : ℝ) * (hatV n t x / max (hatMu n t x) γ)

/-- Unfolding lemma for `debiasedCochranV2Stat`. -/
theorem debiasedCochranV2Stat_def (n t : ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    debiasedCochranV2Stat n t γ x = (t : ℝ) * (hatV n t x / max (hatMu n t x) γ) := rfl

/-- Finite-sample modified Cochran's $\chi^2$ composite test `ψ_C` (eq. 1907). -/
def modifiedCochranTest (n t : ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (modifiedCochranStat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (iidMarginalMeasure n t π₀) (modifiedCochranStat n t γ) α})

/-- Level-`α` composite Type I error validity of `modifiedCochranTest` over `pointMassSet`. -/
theorem modifiedCochranTest_valid (n t : ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidTest n t pointMassSet α (modifiedCochranTest n t γ α) :=
  iidCompositeQuantile_valid n t pointMassSet (modifiedCochranStat n t γ) hα

/-- Normalized `1 - α` quantile `χ²_{n - 1, α} / (n - 1)` of the chi-squared distribution
`TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)` with `n - 1` degrees of freedom
(eqs. 1907, 2100). -/
def chiSqAsymptoticThreshold (n : ℕ) (α : ℝ) : ℝ :=
  quantile (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) id α / ((n : ℝ) - 1)

/-- Unfolding lemma for `chiSqAsymptoticThreshold`. -/
theorem chiSqAsymptoticThreshold_def (n : ℕ) (α : ℝ) :
    chiSqAsymptoticThreshold n α =
      quantile (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) id α / ((n : ℝ) - 1) := rfl

/-- Asymptotic modified Cochran's $\chi^2$ test `ψ_{AC}(X)` rejecting when
`C(X) > χ²_{n - 1, α} / (n - 1)` (`\label{eq:modified_cochran_chi2_test}`, eq. 1907). -/
def asymptoticModifiedCochranTest (n t : ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (modifiedCochranStat n t γ x > chiSqAsymptoticThreshold n α)

/-- Unfolding lemma for `asymptoticModifiedCochranTest`. -/
theorem asymptoticModifiedCochranTest_def (n t : ℕ) (γ α : ℝ) (x : Fin n → ℕ) :
    asymptoticModifiedCochranTest n t γ α x =
      decide (modifiedCochranStat n t γ x > chiSqAsymptoticThreshold n α) := rfl

/-- Upper-tail probability under `chiSquaredMeasure ((n : ℝ) - 1)` at the normalized threshold
`chiSqAsymptoticThreshold n α` is bounded by `α` for `2 ≤ n` and `0 < α`. -/
theorem chiSquared_gt_chiSqAsymptoticThreshold_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).real
      {u : ℝ | u / ((n : ℝ) - 1) > chiSqAsymptoticThreshold n α} ≤ α := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdf_pos : 0 < (n : ℝ) - 1 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf_pos.le
  have hset : {u : ℝ | u / ((n : ℝ) - 1) > chiSqAsymptoticThreshold n α} =
      {u : ℝ | id u > quantile (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) id α} := by
    ext u
    simp only [Set.mem_ofPred_eq, gt_iff_lt, chiSqAsymptoticThreshold_def, id_eq,
      div_lt_div_iff_of_pos_right hdf_pos]
  rw [hset]
  exact prob_gt_quantile_le measurable_id hα

/-- Debiased Cochran's $\chi^2$ (V.1) composite test `ψ_{R₁}` (eq. 1909). -/
def debiasedCochranV1Test (n t : ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (debiasedCochranV1Stat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (iidMarginalMeasure n t π₀) (debiasedCochranV1Stat n t γ) α})

/-- Level-`α` composite Type I error validity of `debiasedCochranV1Test` over `pointMassSet`. -/
theorem debiasedCochranV1Test_valid (n t : ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidTest n t pointMassSet α (debiasedCochranV1Test n t γ α) :=
  iidCompositeQuantile_valid n t pointMassSet (debiasedCochranV1Stat n t γ) hα

/-- Debiased Cochran's $\chi^2$ (V.2) composite test `ψ_{R₂}` (eq. 1912). -/
def debiasedCochranV2Test (n t : ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (debiasedCochranV2Stat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (iidMarginalMeasure n t π₀) (debiasedCochranV2Stat n t γ) α})

/-- Level-`α` composite Type I error validity of `debiasedCochranV2Test` over `pointMassSet`. -/
theorem debiasedCochranV2Test_valid (n t : ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidTest n t pointMassSet α (debiasedCochranV2Test n t γ α) :=
  iidCompositeQuantile_valid n t pointMassSet (debiasedCochranV2Stat n t γ) hα

/-- Varying-`t_i` pooled sample mean `m̂_1(X) = (∑ X_i) / (∑ t_i)` (eq. 2092). -/
def varyingHatM1 (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
  (∑ i : Fin n, (x i : ℝ)) / (∑ i : Fin n, (t i : ℝ))

/-- Unfolding lemma for `varyingHatM1`. -/
theorem varyingHatM1_def (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingHatM1 n t x = (∑ i : Fin n, (x i : ℝ)) / (∑ i : Fin n, (t i : ℝ)) := rfl

/-- Equal-`t` specialization of `varyingHatM1`. -/
theorem varyingHatM1_const (n t₀ : ℕ) (x : Fin n → ℕ) :
    varyingHatM1 n (fun _ : Fin n ↦ t₀) x = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i : ℝ) / (t₀ : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [varyingHatM1_def]
  · by_cases ht : t₀ = 0
    · subst ht; simp [varyingHatM1_def]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have ht0 : (t₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
      rw [varyingHatM1_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      field_simp [hn0, ht0]

/-- Varying-`t_i` weighted empirical variance `Ṽ(X)` (eq. 2090). -/
def varyingWeightedVar (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (t i : ℝ) * ((x i : ℝ) / (t i : ℝ) - varyingHatM1 n t x) ^ 2

/-- Unfolding lemma for `varyingWeightedVar`. -/
theorem varyingWeightedVar_def (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingWeightedVar n t x = ((n : ℝ) - 1)⁻¹ *
      ∑ i : Fin n, (t i : ℝ) * ((x i : ℝ) / (t i : ℝ) - varyingHatM1 n t x) ^ 2 := rfl

/-- Equal-`t` specialization of `varyingWeightedVar` recovers `(t₀ : ℝ) * empiricalSampleVar`. -/
theorem varyingWeightedVar_const (n t₀ : ℕ) (x : Fin n → ℕ) :
    varyingWeightedVar n (fun _ : Fin n ↦ t₀) x = (t₀ : ℝ) * empiricalSampleVar n t₀ x := by
  rw [varyingWeightedVar_def, empiricalSampleVar_def, varyingHatM1_const, ← Finset.mul_sum]
  ring

/-- Varying-`t_i` modified Cochran's $\chi^2$ statistic `χ̂^2(X)` (eq. 2090). -/
def varyingCochranStat (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  varyingWeightedVar n t x / max (muVal (varyingHatM1 n t x)) γ

/-- Unfolding lemma for `varyingCochranStat`. -/
theorem varyingCochranStat_def (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    varyingCochranStat n t γ x =
      varyingWeightedVar n t x / max (muVal (varyingHatM1 n t x)) γ := rfl

/-- Equal-`t` specialization of `varyingCochranStat` recovers `modifiedCochranStat`. -/
@[simp]
theorem varyingCochranStat_const (n t₀ : ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    varyingCochranStat n (fun _ : Fin n ↦ t₀) γ x = modifiedCochranStat n t₀ γ x := by
  rw [varyingCochranStat_def, modifiedCochranStat_def, varyingWeightedVar_const,
    varyingHatM1_const, mul_div_assoc]

/-- Varying-`t_i` modified Cochran's $\chi^2$ composite test (eq. 2096). -/
def varyingCochranTest (n : ℕ) (t : Fin n → ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingCochranStat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (varyingMarginalMeasure t π₀) (varyingCochranStat n t γ) α})

/-- Level-`α` composite Type I error validity of `varyingCochranTest` over `pointMassSet`. -/
theorem varyingCochranTest_valid (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t pointMassSet α (varyingCochranTest n t γ α) :=
  varyingQuantileValidTest t pointMassSet (varyingCochranStat n t γ) hα

/-- Varying-`t_i` asymptotic modified Cochran's $\chi^2$ test `ψ_{χ²}(X)` rejecting when
`χ̂^2(X) > χ²_{n - 1, α} / (n - 1)` (Appendix L.3, eq. 2100). -/
def varyingAsymptoticCochranTest (n : ℕ) (t : Fin n → ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingCochranStat n t γ x > chiSqAsymptoticThreshold n α)

/-- Unfolding lemma for `varyingAsymptoticCochranTest`. -/
theorem varyingAsymptoticCochranTest_def (n : ℕ) (t : Fin n → ℕ) (γ α : ℝ) (x : Fin n → ℕ) :
    varyingAsymptoticCochranTest n t γ α x =
      decide (varyingCochranStat n t γ x > chiSqAsymptoticThreshold n α) := rfl

/-- Equal-`t` specialization of `varyingAsymptoticCochranTest` recovers
`asymptoticModifiedCochranTest`. -/
@[simp]
theorem varyingAsymptoticCochranTest_const (n t₀ : ℕ) (γ α : ℝ) (x : Fin n → ℕ) :
    varyingAsymptoticCochranTest n (fun _ : Fin n ↦ t₀) γ α x =
      asymptoticModifiedCochranTest n t₀ γ α x := by
  rw [varyingAsymptoticCochranTest_def, asymptoticModifiedCochranTest_def,
    varyingCochranStat_const]

/-- Varying-`t_i` symmetric variance U-statistic kernel `h(X_i, X_j) / 2` (repaired eq. 2106). -/
def varyingVarKernel (t₁ t₂ x₁ x₂ : ℕ) : ℝ :=
  ((x₁.choose 2 : ℝ) / (t₁.choose 2 : ℝ) + (x₂.choose 2 : ℝ) / (t₂.choose 2 : ℝ) -
    2 * ((x₁ : ℝ) / (t₁ : ℝ)) * ((x₂ : ℝ) / (t₂ : ℝ))) / 2

/-- Unfolding lemma for `varyingVarKernel`. -/
theorem varyingVarKernel_def (t₁ t₂ x₁ x₂ : ℕ) :
    varyingVarKernel t₁ t₂ x₁ x₂ = ((x₁.choose 2 : ℝ) / (t₁.choose 2 : ℝ) +
      (x₂.choose 2 : ℝ) / (t₂.choose 2 : ℝ) -
      2 * ((x₁ : ℝ) / (t₁ : ℝ)) * ((x₂ : ℝ) / (t₂ : ℝ))) / 2 := rfl

/-- Symmetry of `varyingVarKernel` under exchanging `(t₁, x₁)` and `(t₂, x₂)`. -/
theorem varyingVarKernel_symm (t₁ t₂ x₁ x₂ : ℕ) :
    varyingVarKernel t₁ t₂ x₁ x₂ = varyingVarKernel t₂ t₁ x₂ x₁ := by
  rw [varyingVarKernel_def, varyingVarKernel_def]; ring

/-- Varying-`t_i` unbiased variance U-statistic `V̂(X)` (eq. 2106). -/
def varyingHatV (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varyingVarKernel (t a) (t b) (x a) (x b)

/-- Unfolding lemma for `varyingHatV`. -/
theorem varyingHatV_def (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingHatV n t x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varyingVarKernel (t a) (t b) (x a) (x b) := rfl

private lemma choose_two_cast_app (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
                  simp only [Nat.add_sub_cancel]; ring
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_add, Nat.cast_one] at hr ⊢
    linarith

private lemma uStat_ordered_eq_lt {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ a b, f a b = f b a) :
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, f a b =
      (n.choose 2 : ℝ)⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b := by
  have hsum : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, f a b =
      2 * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b := by
    have hsplit (a : Fin n) :
        ∑ b ∈ Finset.univ.erase a, f a b =
          (∑ b : Fin n, if a < b then f a b else 0) +
            (∑ b : Fin n, if b < a then f a b else 0) := by
      have h0 : ∑ b : Fin n,
          ((if a < b then f a b else 0) + (if b < a then f a b else 0)) =
          ∑ b ∈ Finset.univ.erase a,
            ((if a < b then f a b else 0) + (if b < a then f a b else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; simp
      rw [← Finset.sum_add_distrib, h0]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · exact absurd rfl (Finset.mem_erase.mp hb).1
      · simp [h, not_lt.mpr h.le]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin n, ∑ b : Fin n, if b < a then f a b else 0) =
        ∑ a : Fin n, ∑ b : Fin n, if a < b then f a b else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hsym a b]
    rw [hswap, ← two_mul]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_filter])
  rw [hsum]
  by_cases hn : 2 ≤ n
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [choose_two_cast_app n]
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]
  · have hlt : ∀ a b : Fin n, ¬ (a < b) := fun a b ↦ by omega
    simp [hlt]

/-- Ordered-pair `i < j` form of `varyingHatV` matching eq. (2106). -/
theorem varyingHatV_eq_sum_lt (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingHatV n t x = (n.choose 2 : ℝ)⁻¹ *
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·),
        varyingVarKernel (t a) (t b) (x a) (x b) :=
  uStat_ordered_eq_lt (fun a b ↦ varyingVarKernel (t a) (t b) (x a) (x b))
    fun a b ↦ varyingVarKernel_symm (t a) (t b) (x a) (x b)

/-- Equal-`t` specialization of `varyingHatV` recovers `hatV`. -/
@[simp]
theorem varyingHatV_const (n t₀ : ℕ) (x : Fin n → ℕ) :
    varyingHatV n (fun _ : Fin n ↦ t₀) x = hatV n t₀ x := by
  rw [varyingHatV_def, hatV_def]; simp only [varyingVarKernel_def, varUStatKernel_def]

private lemma varying_uStat_expectation {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℕ) (π : MixingDist)
    (K : ℕ → ℕ → ℕ → ℕ → ℝ) (μ : ℝ)
    (hK : ∀ a b : Fin n, a ≠ b →
      ∫ u, ∫ v, K (t a) (t b) u v ∂(marginalMeasure (t b) π) ∂(marginalMeasure (t a) π) = μ) :
    ∫ x, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, K (t a) (t b) (x a) (x b)
      ∂(varyingMarginalMeasure t π) = μ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hint (a b : Fin n) : Integrable (fun x : Fin n → ℕ ↦ K (t a) (t b) (x a) (x b))
      (varyingMarginalMeasure t π) := (memLp_varyingMarginalMeasure t π _ 1).integrable le_rfl
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ hint a b]
  have hinner (a : Fin n) :
      ∫ x, ∑ b ∈ Finset.univ.erase a, K (t a) (t b) (x a) (x b)
          ∂(varyingMarginalMeasure t π) =
        ((n : ℝ) - 1) * μ := by
    rw [integral_finsetSum _ fun b _ ↦ hint a b, Finset.sum_congr rfl fun b hb ↦ by
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        exact (integral_varyingMarginalMeasure_pair t π hab (K (t a) (t b))).trans (hK a b hab),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0, hn1]

private lemma integral_div_t_marginal {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) :
    ∫ u, (u : ℝ) / (t : ℝ) ∂(marginalMeasure t π) = unitMoment π 1 := by
  simpa only [Nat.choose_one_right] using integral_choose_div_marginal ht π

/-- Exact finite-sample unbiasedness `E[varyingHatV n t X] = V(π)` for `2 ≤ n` and `∀ i, 2 ≤ t i`
(eq. 2106). -/
theorem varyingHatV_expectation {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℕ} (ht : ∀ i, 2 ≤ t i)
    (π : MixingDist) :
    ∫ x, varyingHatV n t x ∂(varyingMarginalMeasure t π) = mixingVar π := by
  simp_rw [varyingHatV_def]
  refine varying_uStat_expectation hn t π varyingVarKernel (mixingVar π) fun a b _ ↦ ?_
  let νa := marginalMeasure (t a) π; let νb := marginalMeasure (t b) π
  have hia := fun f : ℕ → ℝ ↦ integrable_marginalMeasure (t a) π f
  have hib := fun f : ℕ → ℝ ↦ integrable_marginalMeasure (t b) π f
  have ha2 := integral_choose_div_marginal (ht a) π
  have hb2 := integral_choose_div_marginal (ht b) π
  have ha1 := integral_div_t_marginal (Nat.le_of_succ_le (ht a)) π
  have hb1 := integral_div_t_marginal (Nat.le_of_succ_le (ht b)) π
  have hinner (u : ℕ) :
      ∫ v, varyingVarKernel (t a) (t b) u v ∂νb =
        ((u.choose 2 : ℝ) / ((t a).choose 2 : ℝ) + unitMoment π 2 -
          2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) / 2 := by
    simp_rw [varyingVarKernel_def]
    rw [integral_div, integral_sub (hib _) (hib _),
      integral_add (hib _) (hib _), integral_const, probReal_univ, one_smul, hb2,
      show (fun v : ℕ ↦ 2 * ((u : ℝ) / (t a : ℝ)) * ((v : ℝ) / (t b : ℝ))) =
        fun v : ℕ ↦ (2 * ((u : ℝ) / (t a : ℝ))) * ((v : ℝ) / (t b : ℝ)) from by ext v; ring,
      integral_const_mul, hb1]
  rw [show (fun u : ℕ ↦ ∫ v, varyingVarKernel (t a) (t b) u v ∂(marginalMeasure (t b) π)) =
      fun u : ℕ ↦ ((u.choose 2 : ℝ) / ((t a).choose 2 : ℝ) + unitMoment π 2 -
        2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) / 2 from funext hinner]
  rw [integral_div, integral_sub (hia _) (hia _), integral_add (hia _) (hia _),
    integral_const, probReal_univ, one_smul, ha2,
    show (fun u : ℕ ↦ 2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) =
      fun u : ℕ ↦ (2 * unitMoment π 1) * ((u : ℝ) / (t a : ℝ)) from by ext u; ring,
    integral_const_mul, ha1, mixingVar_eq_moment_sub_sq π]; ring

/-- Varying-`t_i` debiased Cochran's $\chi^2$ (V.1) statistic `R₁(X)` (eq. 2104). -/
def varyingR1Stat (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  varyingHatV n t x / max (muVal (varyingHatM1 n t x)) γ

/-- Unfolding lemma for `varyingR1Stat`. -/
theorem varyingR1Stat_def (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    varyingR1Stat n t γ x = varyingHatV n t x / max (muVal (varyingHatM1 n t x)) γ := rfl

/-- Varying-`t_i` debiased Cochran's $\chi^2$ (V.1) composite test `ψ_{R₁}` (eq. 2108). -/
def varyingR1Test (n : ℕ) (t : Fin n → ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingR1Stat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (varyingMarginalMeasure t π₀) (varyingR1Stat n t γ) α})

/-- Level-`α` composite Type I error validity of `varyingR1Test` over `pointMassSet`. -/
theorem varyingR1Test_valid (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t pointMassSet α (varyingR1Test n t γ α) :=
  varyingQuantileValidTest t pointMassSet (varyingR1Stat n t γ) hα

/-- Varying-`t_i` symmetric denominator kernel `h̃(X_i, X_j) / 2` (repaired eq. 2114). -/
def varyingMuKernel (t₁ t₂ x₁ x₂ : ℕ) : ℝ :=
  ((x₁ : ℝ) / (t₁ : ℝ) + (x₂ : ℝ) / (t₂ : ℝ) -
    2 * ((x₁ : ℝ) / (t₁ : ℝ)) * ((x₂ : ℝ) / (t₂ : ℝ))) / 2

/-- Unfolding lemma for `varyingMuKernel`. -/
theorem varyingMuKernel_def (t₁ t₂ x₁ x₂ : ℕ) :
    varyingMuKernel t₁ t₂ x₁ x₂ = ((x₁ : ℝ) / (t₁ : ℝ) + (x₂ : ℝ) / (t₂ : ℝ) -
      2 * ((x₁ : ℝ) / (t₁ : ℝ)) * ((x₂ : ℝ) / (t₂ : ℝ))) / 2 := rfl

/-- Symmetry of `varyingMuKernel` under exchanging `(t₁, x₁)` and `(t₂, x₂)`. -/
theorem varyingMuKernel_symm (t₁ t₂ x₁ x₂ : ℕ) :
    varyingMuKernel t₁ t₂ x₁ x₂ = varyingMuKernel t₂ t₁ x₂ x₁ := by
  rw [varyingMuKernel_def, varyingMuKernel_def]; ring

/-- Varying-`t_i` unbiased denominator U-statistic `μ̂(X)` (eq. 2114). -/
def varyingHatMu (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varyingMuKernel (t a) (t b) (x a) (x b)

/-- Unfolding lemma for `varyingHatMu`. -/
theorem varyingHatMu_def (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingHatMu n t x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varyingMuKernel (t a) (t b) (x a) (x b) := rfl

/-- Ordered-pair `i < j` form of `varyingHatMu` matching eq. (2114). -/
theorem varyingHatMu_eq_sum_lt (n : ℕ) (t : Fin n → ℕ) (x : Fin n → ℕ) :
    varyingHatMu n t x = (n.choose 2 : ℝ)⁻¹ *
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·),
        varyingMuKernel (t a) (t b) (x a) (x b) :=
  uStat_ordered_eq_lt (fun a b ↦ varyingMuKernel (t a) (t b) (x a) (x b))
    fun a b ↦ varyingMuKernel_symm (t a) (t b) (x a) (x b)

/-- Equal-`t` specialization of `varyingHatMu` recovers `hatMu`. -/
@[simp]
theorem varyingHatMu_const (n t₀ : ℕ) (x : Fin n → ℕ) :
    varyingHatMu n (fun _ : Fin n ↦ t₀) x = hatMu n t₀ x := by
  rw [varyingHatMu_def, hatMu_def]; simp only [varyingMuKernel_def, muUStatKernel_def]

/-- Exact finite-sample unbiasedness `E[varyingHatMu n t X] = μ_{m_1(π)}` for `2 ≤ n` and
`∀ i, 1 ≤ t i` (eq. 2114). -/
theorem varyingHatMu_expectation {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℕ} (ht : ∀ i, 1 ≤ t i)
    (π : MixingDist) :
    ∫ x, varyingHatMu n t x ∂(varyingMarginalMeasure t π) = muVal (unitMoment π 1) := by
  simp_rw [varyingHatMu_def]
  refine varying_uStat_expectation hn t π varyingMuKernel (muVal (unitMoment π 1)) fun a b _ ↦ ?_
  let νa := marginalMeasure (t a) π; let νb := marginalMeasure (t b) π
  have hia := fun f : ℕ → ℝ ↦ integrable_marginalMeasure (t a) π f
  have hib := fun f : ℕ → ℝ ↦ integrable_marginalMeasure (t b) π f
  have ha1 := integral_div_t_marginal (ht a) π
  have hb1 := integral_div_t_marginal (ht b) π
  have hinner (u : ℕ) :
      ∫ v, varyingMuKernel (t a) (t b) u v ∂νb =
        ((u : ℝ) / (t a : ℝ) + unitMoment π 1 -
          2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) / 2 := by
    simp_rw [varyingMuKernel_def]
    rw [integral_div, integral_sub (hib _) (hib _),
      integral_add (hib _) (hib _), integral_const, probReal_univ, one_smul, hb1,
      show (fun v : ℕ ↦ 2 * ((u : ℝ) / (t a : ℝ)) * ((v : ℝ) / (t b : ℝ))) =
        fun v : ℕ ↦ (2 * ((u : ℝ) / (t a : ℝ))) * ((v : ℝ) / (t b : ℝ)) from by ext v; ring,
      integral_const_mul, hb1]
  rw [show (fun u : ℕ ↦ ∫ v, varyingMuKernel (t a) (t b) u v ∂(marginalMeasure (t b) π)) =
      fun u : ℕ ↦ ((u : ℝ) / (t a : ℝ) + unitMoment π 1 -
        2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) / 2 from funext hinner]
  rw [integral_div, integral_sub (hia _) (hia _), integral_add (hia _) (hia _),
    integral_const, probReal_univ, one_smul, ha1,
    show (fun u : ℕ ↦ 2 * ((u : ℝ) / (t a : ℝ)) * unitMoment π 1) =
      fun u : ℕ ↦ (2 * unitMoment π 1) * ((u : ℝ) / (t a : ℝ)) from by ext u; ring,
    integral_const_mul, ha1, muVal_apply]; ring

/-- Varying-`t_i` debiased Cochran's $\chi^2$ (V.2) statistic `R₂(X)` (eq. 2112). -/
def varyingR2Stat (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) : ℝ :=
  varyingHatV n t x / max (varyingHatMu n t x) γ

/-- Unfolding lemma for `varyingR2Stat`. -/
theorem varyingR2Stat_def (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) (x : Fin n → ℕ) :
    varyingR2Stat n t γ x = varyingHatV n t x / max (varyingHatMu n t x) γ := rfl

/-- Varying-`t_i` debiased Cochran's $\chi^2$ (V.2) composite test `ψ_{R₂}` (eq. 2116). -/
def varyingR2Test (n : ℕ) (t : Fin n → ℕ) (γ α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (varyingR2Stat n t γ x > sSup {q : ℝ | ∃ π₀ ∈ pointMassSet,
    q = quantile (varyingMarginalMeasure t π₀) (varyingR2Stat n t γ) α})

/-- Level-`α` composite Type I error validity of `varyingR2Test` over `pointMassSet`. -/
theorem varyingR2Test_valid (n : ℕ) (t : Fin n → ℕ) (γ : ℝ) {α : ℝ} (hα : 0 < α) :
    ValidVaryingTest t pointMassSet α (varyingR2Test n t γ α) :=
  varyingQuantileValidTest t pointMassSet (varyingR2Stat n t γ) hα

end CompositeHomogeneityTests

end

end Papers.arxiv_2504_13977
