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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2506_14620.Defs

/-!
# General Laplace-Perturbed Horvitz–Thompson Mechanism: Densities and Decompositions

Formalization of Section 2.2 (lines 205–318) of Bonnéry and Jamme (*Differential Privacy and
Survey Sampling*, `arXiv:2506.14620`): continuity, measurability, integrability, and mixture
representation of `Z_b`, discrete and integral hockey-stick decompositions of
`δ_{Z_b, X}(ε, x, x')`, tail-and-interior integral splitting on `[m_ht, M_ht]`, and the
support-summed counterexample.

## Main declarations (in `Papers.arxiv_2506_14620`)

* `continuous_perturbedHTDensity`, `measurable_perturbedHTDensity`,
  `integrable_perturbedHTDensity`, `integral_perturbedHTDensity`,
  `isProbabilityMeasure_perturbedHTMeasure`, `perturbedHTMeasure_real_apply_of_pos`,
  `perturbedHTMeasure_zero_real_apply`, `perturbedHTMeasure_zero_real_singleton`,
  `perturbedHTMeasure_eq_sum_laplaceMeasure`.
* `hockeyStickAt_zero_eq_sum_supp`, `hockeyStickAt_zero_eq_sum_supp_mem`,
  `hockeyStickAt_eq_minDeltaPair`, `minDeltaPair_eq_privacyLossEvent_measureReal`,
  `jointHTSupport`, `jointHTSupport_def`, `jointHTSupport_nonempty`,
  `hockeyStickAt_laplace_split`, `hockeyStickAt_laplace_split_support`,
  `counterexample_laplace_split_supp_typo`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_14620

/-! ### 1. Continuity, measurability, integrability, and law of `Z_b` -/

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ S, f i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i S)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ S, f i a) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i S)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ S, f i a) ∂μ = ∑ i ∈ S, ∫ a, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (mem_insert_self i S))
      (integrable_finset_sum_real S f fun j hj ↦ hf j (mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

private lemma laplaceKernelDensity_eq_laplacePDFReal {b : ℝ} (hb : 0 < b) (μ z : ℝ) :
    laplaceKernelDensity b (z - μ) = TauCeti.Probability.laplacePDFReal μ b z := by
  rw [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb,
    TauCeti.Probability.laplacePDFReal_of_pos hb]; simp

private lemma perturbedHTDensity_eq_sum_laplacePDFReal {U : Type*} [Fintype U]
    (p : Finset U → ℝ) {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    perturbedHTDensity p b x =
      fun z ↦ ∑ s : Finset U, p s * TauCeti.Probability.laplacePDFReal (htEstimator p x s) b z :=
  funext fun z ↦ by
    rw [perturbedHTDensity_def]
    exact sum_congr rfl fun s _ ↦ by rw [laplaceKernelDensity_eq_laplacePDFReal hb]

/-- For `b > 0`, the marginal Laplace-perturbed Horvitz–Thompson density `f_{Z_b | X = x}` is
continuous on `ℝ`. -/
theorem continuous_perturbedHTDensity {U : Type*} [Fintype U] (p : Finset U → ℝ)
    {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    Continuous (perturbedHTDensity p b x) := by
  rw [show perturbedHTDensity p b x =
      fun z ↦ ∑ s : Finset U, p s * laplaceKernelDensity b (z - htEstimator p x s) from
    funext fun z ↦ perturbedHTDensity_def p b x z]
  refine continuous_finset_sum_real univ _ fun s _ ↦ continuous_const.mul ?_
  simp only [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
  exact continuous_const.mul (Real.continuous_exp.comp
    (((continuous_id.sub continuous_const).abs.neg).div_const b))

/-- For all `b : ℝ`, the marginal density `f_{Z_b | X = x}` is Borel measurable. -/
theorem measurable_perturbedHTDensity {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b : ℝ) (x : U → ℝ) :
    Measurable (perturbedHTDensity p b x) := by
  by_cases hb : 0 < b
  · exact (continuous_perturbedHTDensity p hb x).measurable
  · rw [show perturbedHTDensity p b x =
        fun z ↦ ∑ s : Finset U, ({htEstimator p x s} : Set ℝ).indicator (fun _ ↦ p s) z from
      funext fun z ↦ by
        rw [perturbedHTDensity_def]; refine sum_congr rfl fun s _ ↦ ?_
        rw [laplaceKernelDensity_of_nonpos (not_lt.mp hb)]
        by_cases hz : z = htEstimator p x s <;> simp [hz, sub_ne_zero.mpr]]
    exact measurable_sum univ fun s _ ↦ measurable_const.indicator (measurableSet_singleton _)

/-- For `b > 0`, `perturbedHTDensity p b x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_perturbedHTDensity {U : Type*} [Fintype U] (p : Finset U → ℝ)
    {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    Integrable (perturbedHTDensity p b x) := by
  rw [perturbedHTDensity_eq_sum_laplacePDFReal p hb x]
  exact integrable_finset_sum_real univ _ fun s _ ↦
    (TauCeti.Probability.integrable_laplacePDFReal (htEstimator p x s)).const_mul (p s)

/-- Total integral of `perturbedHTDensity p b x` equals `1` when `p` is a sampling plan and
`b > 0`. -/
theorem integral_perturbedHTDensity {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    ∫ z : ℝ, perturbedHTDensity p b x z = 1 := by
  rw [perturbedHTDensity_eq_sum_laplacePDFReal p hb x, integral_finset_sum_real univ]
  · simp_rw [integral_const_mul, TauCeti.Probability.integral_laplacePDFReal hb,
    mul_one]; exact hp.2
  · exact fun s _ ↦
      (TauCeti.Probability.integrable_laplacePDFReal (htEstimator p x s)).const_mul _

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ s ∈ S, μ s) A = ∑ s ∈ S, μ s A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hi ih => simp [sum_insert hi, ih]

/-- For any sampling plan `p` and `b ≥ 0`, `perturbedHTMeasure p b x` is a probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_perturbedHTMeasure {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x : U → ℝ) :
    IsProbabilityMeasure (perturbedHTMeasure p b x) := by
  refine ⟨?_⟩; rcases lt_or_eq_of_le hb with hpos | rfl
  · rw [perturbedHTMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_perturbedHTDensity p hpos x)
        (Filter.Eventually.of_forall fun z ↦ perturbedHTDensity_nonneg hp b x z),
      integral_perturbedHTDensity hp hpos x, ENNReal.ofReal_one]
  · rw [perturbedHTMeasure_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
      measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp.1 s), hp.2, ENNReal.ofReal_one]

/-- Real measure of a Borel set `A` under `perturbedHTMeasure p b x` when `b > 0`. -/
theorem perturbedHTMeasure_real_apply_of_pos {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x : U → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (perturbedHTMeasure p b x).real A = ∫ z in A, perturbedHTDensity p b x z := by
  rw [perturbedHTMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h), Measure.real,
    withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_perturbedHTDensity p hb x).integrableOn
      (Filter.Eventually.of_forall fun z ↦ perturbedHTDensity_nonneg hp b x z)]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hA fun z _ ↦ perturbedHTDensity_nonneg hp b x z)

/-- Real measure of a set `A` under `perturbedHTMeasure p 0 x`. -/
theorem perturbedHTMeasure_zero_real_apply {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x : U → ℝ) (A : Set ℝ) :
    (perturbedHTMeasure p 0 x).real A =
      ∑ s : Finset U, A.indicator (fun _ ↦ p s) (htEstimator p x s) := by
  classical
  rw [perturbedHTMeasure_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
    Measure.real, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · refine sum_congr rfl fun s _ ↦ ?_
    by_cases hs : htEstimator p x s ∈ A <;> simp [hs, ENNReal.toReal_ofReal (hp.1 s)]
  · intro s _; by_cases hs : htEstimator p x s ∈ A <;> simp [hs]

/-- Real measure of a singleton `{z}` under `perturbedHTMeasure p 0 x` equals `perturbedHTDensity p
0 x z`. -/
theorem perturbedHTMeasure_zero_real_singleton {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x : U → ℝ) (z : ℝ) :
    (perturbedHTMeasure p 0 x).real {z} = perturbedHTDensity p 0 x z := by
  rw [perturbedHTMeasure_zero_real_apply hp, perturbedHTDensity_def]
  refine sum_congr rfl fun s _ ↦ ?_; rw [laplaceKernelDensity_of_nonpos le_rfl]
  by_cases hz : htEstimator p x s = z
  · simp [hz]
  · simp [hz, sub_ne_zero.mpr (Ne.symm hz)]

private lemma lintegral_finset_sum_ennreal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ S, AEMeasurable (f i) μ) :
    ∫⁻ a, (∑ i ∈ S, f i a) ∂μ = ∑ i ∈ S, ∫⁻ a, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left' (hf i (mem_insert_self i S)), ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- For `b > 0`, `perturbedHTMeasure p b x` equals the `p`-weighted mixture of
`TauCeti.Probability.laplaceMeasure (htEstimator p x s) b`. -/
theorem perturbedHTMeasure_eq_sum_laplaceMeasure {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x : U → ℝ) :
    perturbedHTMeasure p b x =
      ∑ s : Finset U,
        ENNReal.ofReal (p s) • TauCeti.Probability.laplaceMeasure (htEstimator p x s) b := by
  refine Measure.ext fun A hA ↦ ?_
  rw [perturbedHTMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h), withDensity_apply _ hA,
    measure_finset_sum_apply]
  have hint : (fun z ↦ ENNReal.ofReal (perturbedHTDensity p b x z)) = fun z ↦
      ∑ s : Finset U,
        ENNReal.ofReal (p s) * TauCeti.Probability.laplacePDF (htEstimator p x s) b z := by
    ext z; rw [perturbedHTDensity_def, ENNReal.ofReal_sum_of_nonneg (fun s _ ↦
      mul_nonneg (hp.1 s) (laplaceKernelDensity_nonneg b _))]
    exact sum_congr rfl fun s _ ↦ by
      rw [laplaceKernelDensity_eq_laplacePDFReal hb, ENNReal.ofReal_mul (hp.1 s),
        TauCeti.Probability.laplacePDF_eq_ofReal]
  rw [hint, lintegral_finset_sum_ennreal univ _ fun s _ ↦
    ((TauCeti.Probability.measurable_laplacePDF (htEstimator p x s) b).const_mul _).aemeasurable]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [smul_apply, TauCeti.Probability.laplaceMeasure_eq_withDensity, withDensity_apply _ hA,
    smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma planMeasure_singleton {U : Type*} [Fintype U] (p : Finset U → ℝ) (s : Finset U) :
    planMeasure p {s} = ENNReal.ofReal (p s) := by
  rw [planMeasure_apply, Finset.sum_eq_single s
    (fun t _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ s) h)]
  simp

private lemma laplaceMeasure_map_affine (μ : ℝ) {b : ℝ} (hb : 0 < b) :
    (TauCeti.Probability.laplaceMeasure 0 1).map (fun w ↦ μ + b * w) =
      TauCeti.Probability.laplaceMeasure μ b := by
  have hscale :
      (TauCeti.Probability.laplaceMeasure 0 1).map (b * ·) =
        TauCeti.Probability.laplaceMeasure 0 b := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (measurable_const_mul b) hA,
      TauCeti.Probability.laplaceMeasure_eq_withDensity,
      TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ ((measurable_const_mul b) hA), withDensity_apply _ hA,
      ← lintegral_indicator ((measurable_const_mul b) hA), ← lintegral_indicator hA]
    let g : ℝ → ℝ≥0∞ := A.indicator (fun z ↦ TauCeti.Probability.laplacePDF 0 1 (b⁻¹ * z))
    have hg : Measurable g :=
      ((TauCeti.Probability.measurable_laplacePDF 0 1).comp
        (measurable_const_mul b⁻¹)).indicator hA
    have hcomp :
        (fun w ↦ ((b * ·) ⁻¹' A).indicator (TauCeti.Probability.laplacePDF 0 1) w) =
          fun w ↦ g (b * w) := by
      ext w
      by_cases hw : b * w ∈ A
      · simp only [g, Set.indicator_of_mem (Set.mem_preimage.mpr hw), Set.indicator_of_mem hw,
          inv_mul_cancel_left₀ hb.ne']
      · simp only [g, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hw),
          Set.indicator_of_notMem hw]
    rw [hcomp, ← lintegral_map hg (measurable_const_mul b), Real.map_volume_mul_left hb.ne',
      lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hg]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ A
    · simp only [g, Set.indicator_of_mem hz,
        TauCeti.Probability.laplacePDF_of_pos zero_lt_one,
        TauCeti.Probability.laplacePDF_of_pos hb,
        abs_of_pos (inv_pos.mpr hb),
        ← ENNReal.ofReal_mul (inv_pos.mpr hb).le]
      congr 1
      have hexp : -|b⁻¹ * z - 0| / 1 = -|z - 0| / b := by
        rw [sub_zero, sub_zero, div_one, abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_eq_div,
          neg_div]
      rw [hexp, mul_one, mul_inv_rev, mul_assoc]
    · simp only [g, Set.indicator_of_notMem hz, mul_zero]
  have hfun : (fun w : ℝ ↦ μ + b * w) = (fun z : ℝ ↦ z + μ) ∘ (b * ·) := by
    ext w; simp [add_comm]
  have hadd : Measurable (fun z : ℝ ↦ z + μ) := measurable_id.add measurable_const
  rw [hfun, ← Measure.map_map hadd (measurable_const_mul b),
    hscale, TauCeti.Probability.laplaceMeasure_map_add_const, zero_add]

/-- `perturbedHTMeasure p b x` is the pushforward law of `t̂(x, S) + b W` where `S ~ planMeasure p`
and `W ~ laplaceMeasure 0 1` are independent (`arXiv:2506.14620`, Section 1.4). -/
theorem perturbedHTMeasure_eq_map_add_laplace {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x : U → ℝ) :
    perturbedHTMeasure p b x =
      ((planMeasure p).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
        (fun sw : Finset U × ℝ ↦ htEstimator p x sw.1 + b * sw.2) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  let f : Finset U × ℝ → ℝ := fun sw ↦ htEstimator p x sw.1 + b * sw.2
  have hf : Measurable f :=
    ((Measurable.of_discrete (f := htEstimator p x)).comp measurable_fst).add
      (measurable_const.mul measurable_snd)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), lintegral_fintype (μ := planMeasure p)]
  simp_rw [planMeasure_singleton, mul_comm _ (ENNReal.ofReal (p _))]
  rcases lt_or_eq_of_le hb with hpos | rfl
  · rw [perturbedHTMeasure_eq_sum_laplaceMeasure hp hpos x, measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hm : Measurable (fun w : ℝ ↦ htEstimator p x s + b * w) :=
      measurable_const.add (measurable_const_mul b)
    have hmap_s :
        TauCeti.Probability.laplaceMeasure 0 1 (Prod.mk s ⁻¹' (f ⁻¹' A)) =
          TauCeti.Probability.laplaceMeasure (htEstimator p x s) b A := by
      rw [← laplaceMeasure_map_affine (htEstimator p x s) hpos, Measure.map_apply hm hA]
      rfl
    rw [hmap_s]
  · rw [perturbedHTMeasure_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
      measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : htEstimator p x s ∈ A
    · have hpre : Prod.mk s ⁻¹' (f ⁻¹' A) = Set.univ := by
        ext w; simp [f, hs]
      rw [hpre, measure_univ, Measure.dirac_apply' _ hA, Set.indicator_of_mem hs,
        Pi.one_apply, mul_one]
    · have hpre : Prod.mk s ⁻¹' (f ⁻¹' A) = ∅ := by
        ext w; simp [f, hs]
      rw [hpre, measure_empty, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hs, mul_zero]

/-! ### 2. Discrete and integral hockey-stick decompositions -/

theorem exists_pos_plan {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) : ∃ s : Finset U, 0 < p s := by
  by_contra hall; push Not at hall
  have h0 : ∑ s : Finset U, p s = 0 := Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s) (hp.1 s)
  linarith [hp.2]

private lemma sum_indicator_perturbedHTDensity_zero {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (x : U → ℝ) (A : Set ℝ) {supp : Finset ℝ}
    (hsupp : ∀ s : Finset U, htEstimator p x s ∈ supp) :
    ∑ s : Finset U, A.indicator (fun _ ↦ p s) (htEstimator p x s) =
      ∑ z ∈ supp, A.indicator (perturbedHTDensity p 0 x) z := by
  have hpush : ∀ z : ℝ, A.indicator (perturbedHTDensity p 0 x) z =
      ∑ s : Finset U,
        A.indicator (fun w ↦ p s * if w - htEstimator p x s = 0 then 1 else 0) z := fun z ↦ by
    by_cases hzA : z ∈ A <;> simp [hzA, perturbedHTDensity_def,
      laplaceKernelDensity_of_nonpos le_rfl]
  simp_rw [hpush]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (htEstimator p x s)]
  · by_cases hsA : htEstimator p x s ∈ A <;> simp [hsA]
  · intro z _ hzne; by_cases hzA : z ∈ A <;> simp [hzA, sub_ne_zero.mpr hzne]
  · exact fun hnot ↦ absurd (hsupp s) hnot

theorem sum_perturbedHTDensity_zero_eq_one {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) {supp : Finset ℝ}
    (hsupp : ∀ s : Finset U, 0 < p s → htEstimator p x s ∈ supp) :
    ∑ z ∈ supp, perturbedHTDensity p 0 x z = 1 := by
  simp_rw [perturbedHTDensity_def, laplaceKernelDensity_of_nonpos le_rfl]; rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hp.2
  by_cases hps : 0 < p s
  · rw [← Finset.mul_sum, Finset.sum_eq_single (htEstimator p x s)
      (fun z _ hzne ↦ by simp [sub_ne_zero.mpr hzne]) (fun hnot ↦ absurd (hsupp s hps) hnot)]
    simp
  · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]

/-- At `b = 0`, the hockey-stick divergence restricts to the support of `f_{Z_0 | X = x}`. -/
theorem hockeyStickAt_zero_eq_sum_supp {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (ε : ℝ) (x x' : U → ℝ) :
    hockeyStickAt p 0 ε x x' =
      ∑ z ∈ (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x),
        max (perturbedHTDensity p 0 x z - Real.exp ε * perturbedHTDensity p 0 x' z) 0 := by
  rw [hockeyStickAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
  dsimp only; symm; refine Finset.sum_subset ?_ ?_
  · rintro z hz; rcases Finset.mem_image.mp hz with ⟨s, _, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  · intro z _ hznot
    have h0 : perturbedHTDensity p 0 x z = 0 := by
      rw [perturbedHTDensity_def]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [laplaceKernelDensity_of_nonpos le_rfl]
      by_cases hps : 0 < p s
      · have hne : z - htEstimator p x s ≠ 0 := fun heq ↦ hznot (Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps⟩, (sub_eq_zero.mp heq).symm⟩)
        simp [hne]
      · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]
    rw [h0, zero_sub]
    exact max_eq_right (neg_nonpos.mpr
      (mul_nonneg (Real.exp_pos ε).le (perturbedHTDensity_nonneg hp 0 x' z)))

/-- When `0 ≤ ε` and `x'` agrees with `x` outside unit `i`, terms with `i ∉ s` cancel in
`hockeyStickAt p 0 ε x x'`, restricting the sum to samples containing `i`. -/
theorem hockeyStickAt_zero_eq_sum_supp_mem {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {ε : ℝ} (hε : 0 ≤ ε) {x x' : U → ℝ} {i : U}
    (hx : ∀ j : U, j ≠ i → x' j = x j) :
    hockeyStickAt p 0 ε x x' =
      ∑ z ∈ (@Finset.filter (Finset U) (fun s ↦ 0 < p s ∧ i ∈ s)
        (Classical.decPred _) Finset.univ).image (htEstimator p x),
        max (perturbedHTDensity p 0 x z - Real.exp ε * perturbedHTDensity p 0 x' z) 0 := by
  let : DecidablePred (fun s : Finset U ↦ 0 < p s ∧ i ∈ s) := Classical.decPred _
  rw [hockeyStickAt_zero_eq_sum_supp hp]; symm; refine Finset.sum_subset ?_ ?_
  · rintro z hz; rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.2.1⟩, rfl⟩
  · intro z _ hznot
    have hle : perturbedHTDensity p 0 x z ≤ perturbedHTDensity p 0 x' z := by
      rw [perturbedHTDensity_def, perturbedHTDensity_def]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [laplaceKernelDensity_of_nonpos le_rfl, laplaceKernelDensity_of_nonpos le_rfl]
      by_cases his : i ∈ s
      · by_cases hps : 0 < p s
        · have hne : z - htEstimator p x s ≠ 0 := fun heq ↦ hznot (Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps, his⟩, (sub_eq_zero.mp heq).symm⟩)
          simp only [hne, ↓reduceIte, mul_zero]
          exact mul_nonneg (hp.1 s) (by split_ifs <;> norm_num)
        · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]
      · rw [show htEstimator p x' s = htEstimator p x s from by
          rw [htEstimator_def, htEstimator_def]
          exact Finset.sum_congr rfl fun j hj ↦ congrArg (· / inclProb₁ p j)
            (hx j (fun hji ↦ his (hji ▸ hj)))]
    exact max_eq_right (sub_nonpos.mpr (le_trans hle
      (le_mul_of_one_le_left (perturbedHTDensity_nonneg hp 0 x' z) (Real.one_le_exp hε))))

private lemma hockeyStickAt_nonneg {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b ε : ℝ) (x x' : U → ℝ) : 0 ≤ hockeyStickAt p b ε x x' := by
  rw [hockeyStickAt_def]; split_ifs
  · exact integral_nonneg fun _ ↦ le_max_right _ _
  · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

private lemma integrable_hockeyStick_integrand {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (ε : ℝ) (x x' : U → ℝ) :
    Integrable (fun z ↦
      max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0) := by
  refine (integrable_perturbedHTDensity p hb x).mono'
    (((measurable_perturbedHTDensity p b x).sub
      ((measurable_perturbedHTDensity p b x').const_mul _)).max
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [mul_nonneg (Real.exp_pos ε).le (perturbedHTDensity_nonneg hp b x' z)])
    (perturbedHTDensity_nonneg hp b x z)

private lemma measureReal_zero_sub_exp {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (ε : ℝ) (x x' : U → ℝ) (A : Set ℝ) :
    (perturbedHTMeasure p 0 x).real A - Real.exp ε * (perturbedHTMeasure p 0 x').real A =
      ∑ z ∈ Finset.univ.image (htEstimator p x) ∪ Finset.univ.image (htEstimator p x'),
        A.indicator (fun w ↦ perturbedHTDensity p 0 x w -
          Real.exp ε * perturbedHTDensity p 0 x' w) z := by
  rw [perturbedHTMeasure_zero_real_apply hp x A, perturbedHTMeasure_zero_real_apply hp x' A,
    sum_indicator_perturbedHTDensity_zero p x A
      (fun s ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))),
    sum_indicator_perturbedHTDensity_zero p x' A
      (fun s ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by by_cases hzA : z ∈ A <;> simp [hzA]

/-- `hockeyStickAt p b ε x x'` gives a valid `(ε, δ)`-indistinguishability bound for
`perturbedHTMeasure p b` at `(x, x')`. -/
theorem approxDPAt_perturbedHTMeasure_hockeyStickAt {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (ε : ℝ) (x x' : U → ℝ) :
    ApproxDPAt (perturbedHTMeasure p b) ε (hockeyStickAt p b ε x x') x x' := by
  intro A hA
  by_cases hpos : 0 < b
  · rw [perturbedHTMeasure_real_apply_of_pos hp hpos x hA,
      perturbedHTMeasure_real_apply_of_pos hp hpos x' hA, hockeyStickAt_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hintx := (integrable_perturbedHTDensity p hpos x).integrableOn (s := A)
    have hintx' := ((integrable_perturbedHTDensity p hpos x').const_mul (Real.exp ε)).integrableOn
      (s := A)
    have hintg := integrable_hockeyStick_integrand hp hpos ε x x'
    have h1 : (∫ z in A, perturbedHTDensity p b x z) -
        Real.exp ε * (∫ z in A, perturbedHTDensity p b x' z) =
        ∫ z in A, (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) := by
      rw [← integral_const_mul, ← integral_sub hintx hintx']
    have h2 : ∫ z in A, (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) ≤
        ∫ z in A, max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 :=
      setIntegral_mono_on (hintx.sub hintx') hintg.integrableOn hA fun z _ ↦ le_max_left _ _
    have h3 : ∫ z in A,
        max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 ≤
        ∫ z, max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 :=
      setIntegral_le_integral hintg (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    linarith
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
    have hle : ∑ z ∈ Finset.univ.image (htEstimator p x) ∪ Finset.univ.image (htEstimator p x'),
        A.indicator (fun w ↦ perturbedHTDensity p 0 x w -
          Real.exp ε * perturbedHTDensity p 0 x' w) z ≤ hockeyStickAt p 0 ε x x' := by
      rw [hockeyStickAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hzA : z ∈ A
      · simp only [Set.indicator_of_mem hzA]; exact le_max_left _ _
      · simp only [Set.indicator_of_notMem hzA]; exact le_max_right _ _
    linarith [measureReal_zero_sub_exp hp ε x x' A]

private lemma hockeyStickAt_eq_privacyLossEvent_measureReal {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (ε : ℝ) (x x' : U → ℝ) :
    hockeyStickAt p b ε x x' =
      (perturbedHTMeasure p b x).real (privacyLossEvent p b ε x x') -
        Real.exp ε * (perturbedHTMeasure p b x').real (privacyLossEvent p b ε x x') := by
  set A := privacyLossEvent p b ε x x'
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((measurable_perturbedHTDensity p b x).sub ((measurable_perturbedHTDensity p b x').const_mul _))
  by_cases hpos : 0 < b
  · rw [perturbedHTMeasure_real_apply_of_pos hp hpos x hA,
      perturbedHTMeasure_real_apply_of_pos hp hpos x' hA, hockeyStickAt_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hintg := integrable_hockeyStick_integrand hp hpos ε x x'
    have hsplit := integral_add_compl hA hintg
    have hcompl : ∫ z in Aᶜ,
        max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ max_eq_right (not_lt.mp hz)
    have hpos_int : ∫ z in A,
        max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 =
        (∫ z in A, perturbedHTDensity p b x z) -
          Real.exp ε * (∫ z in A, perturbedHTDensity p b x' z) := by
      rw [← integral_const_mul, ← integral_sub
        (integrable_perturbedHTDensity p hpos x).integrableOn
        ((integrable_perturbedHTDensity p hpos x').const_mul (Real.exp ε)).integrableOn]
      exact setIntegral_congr_fun hA fun z hz ↦ max_eq_left hz.le
    linarith
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
    rw [measureReal_zero_sub_exp hp ε x x' A, hockeyStickAt_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzA : z ∈ A
    · simp only [Set.indicator_of_mem hzA]; exact max_eq_left (le_of_lt hzA)
    · simp only [Set.indicator_of_notMem hzA]; exact max_eq_right (not_lt.mp hzA)

/-- Neyman–Pearson / Scheffé characterization of `minDeltaPair` via `hockeyStickAt`. -/
theorem hockeyStickAt_eq_minDeltaPair {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (ε : ℝ) (x x' : U → ℝ) :
    minDeltaPair (perturbedHTMeasure p b) ε x x' = hockeyStickAt p b ε x x' := by
  set S : Set ℝ := {δ : ℝ | 0 ≤ δ ∧ ApproxDPAt (perturbedHTMeasure p b) ε δ x x'}
  have hmem : hockeyStickAt p b ε x x' ∈ S :=
    ⟨hockeyStickAt_nonneg p b ε x x', approxDPAt_perturbedHTMeasure_hockeyStickAt hp hb ε x x'⟩
  refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro δ ⟨_, hdp⟩
  have hA : MeasurableSet (privacyLossEvent p b ε x x') := measurableSet_lt measurable_const
    ((measurable_perturbedHTDensity p b x).sub ((measurable_perturbedHTDensity p b x').const_mul _))
  rw [hockeyStickAt_eq_privacyLossEvent_measureReal hp hb ε x x']
  linarith [hdp (privacyLossEvent p b ε x x') hA]

/-- Exact Neyman–Pearson witness formula for `minDeltaPair` on `privacyLossEvent`. -/
theorem minDeltaPair_eq_privacyLossEvent_measureReal {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b)
    (ε : ℝ) (x x' : U → ℝ) :
    minDeltaPair (perturbedHTMeasure p b) ε x x' =
      (perturbedHTMeasure p b x).real (privacyLossEvent p b ε x x') -
        Real.exp ε * (perturbedHTMeasure p b x').real (privacyLossEvent p b ε x x') := by
  rw [hockeyStickAt_eq_minDeltaPair hp hb ε x x',
    hockeyStickAt_eq_privacyLossEvent_measureReal hp hb ε x x']

private lemma sum_plan_laplace_diff_tail {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x x' : U → ℝ) {b ε z σ : ℝ}
    (hx : ∀ s : Finset U, 0 < p s → |z - htEstimator p x s| = σ * (z - htEstimator p x s))
    (hx' : ∀ s : Finset U, 0 < p s →
      |z - htEstimator p x' s| = σ * (z - htEstimator p x' s)) :
    (∑ s : Finset U, p s *
      (Real.exp (-|z - htEstimator p x s| / b) -
        Real.exp (ε - |z - htEstimator p x' s| / b))) =
      (∑ s : Finset U, p s *
        (Real.exp (σ * htEstimator p x s / b) -
          Real.exp (ε + σ * htEstimator p x' s / b))) *
        Real.exp (-σ * z / b) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : 0 < p s
  · rw [hx s hps, hx' s hps,
      show -(σ * (z - htEstimator p x s)) / b = σ * htEstimator p x s / b + -σ * z / b by ring,
      show ε - σ * (z - htEstimator p x' s) / b =
        (ε + σ * htEstimator p x' s / b) + -σ * z / b by ring,
      Real.exp_add, Real.exp_add]; ring
  · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]

/-- Tail-and-interior integral decomposition of `hockeyStickAt p b ε x x'` for `b > 0` relative to
lower and upper bounds `m_ht ≤ t̂(y, s) ≤ M_ht` on the support of `p` for `y ∈ {x, x'}`. -/
theorem hockeyStickAt_laplace_split {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (ε : ℝ) (x x' : U → ℝ) {m_ht M_ht : ℝ}
    (hm : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ s : Finset U, 0 < p s → m_ht ≤ htEstimator p y s)
    (hM : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ s : Finset U, 0 < p s → htEstimator p y s ≤ M_ht) :
    hockeyStickAt p b ε x x' =
      (1 / 2) * max (∑ s : Finset U, p s *
        (Real.exp (-htEstimator p x s / b) - Real.exp (ε - htEstimator p x' s / b))) 0 *
        Real.exp (m_ht / b) +
      (1 / 2) * max (∑ s : Finset U, p s *
        (Real.exp (htEstimator p x s / b) - Real.exp (ε + htEstimator p x' s / b))) 0 *
        Real.exp (-M_ht / b) +
      (2 * b)⁻¹ * ∫ z in Set.Icc m_ht M_ht, max (∑ s : Finset U, p s *
        (Real.exp (-|z - htEstimator p x s| / b) -
          Real.exp (ε - |z - htEstimator p x' s| / b))) 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_plan hp
  have hmM : m_ht ≤ M_ht := le_trans (hm x (by simp) s₀ hs₀) (hM x (by simp) s₀ hs₀)
  have hdiff : ∀ z : ℝ,
      max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0 =
        (2 * b)⁻¹ * max (∑ s : Finset U, p s *
          (Real.exp (-|z - htEstimator p x s| / b) -
            Real.exp (ε - |z - htEstimator p x' s| / b))) 0 := by
    intro z; rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr (by linarith)), mul_zero]; congr 1
    rw [perturbedHTDensity_def, perturbedHTDensity_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [laplaceKernelDensity_of_pos hb, laplaceKernelDensity_of_pos hb,
      TauCeti.Probability.laplacePDFReal_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb]
    simp only [sub_zero]
    rw [← show Real.exp ε * Real.exp (-|z - htEstimator p x' s| / b) =
      Real.exp (ε - |z - htEstimator p x' s| / b) by rw [← Real.exp_add]; ring_nf]; ring
  rw [hockeyStickAt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
  set g : ℝ → ℝ := fun z ↦
    max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0
  have hintg : Integrable g := integrable_hockeyStick_integrand hp hb ε x x'
  have hsplit1 : ∫ z : ℝ, g z = (∫ z in Set.Iic m_ht, g z) + (∫ z in Set.Ioi m_ht, g z) := by
    rw [← Set.compl_Iic]; exact (integral_add_compl measurableSet_Iic hintg).symm
  have hsplit2 : ∫ z in Set.Ioi m_ht, g z =
      (∫ z in Set.Icc m_ht M_ht, g z) + (∫ z in Set.Ioi M_ht, g z) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hmM,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hintg.integrableOn hintg.integrableOn,
      setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  have hleft : ∫ z in Set.Iic m_ht, g z =
      (1 / 2) * max (∑ s : Finset U, p s *
        (Real.exp (-htEstimator p x s / b) - Real.exp (ε - htEstimator p x' s / b))) 0 *
        Real.exp (m_ht / b) := by
    set C₁ := max (∑ s : Finset U, p s *
      (Real.exp (-htEstimator p x s / b) - Real.exp (ε - htEstimator p x' s / b))) 0
    have hcongr : Set.EqOn g (fun z ↦ (C₁ * Real.exp (m_ht / b)) *
        TauCeti.Probability.laplacePDFReal m_ht b z) (Set.Iic m_ht) := fun z hz ↦ by
      rw [Set.mem_Iic] at hz; dsimp only [g]; rw [hdiff]
      have hsum_eq := sum_plan_laplace_diff_tail hp x x' (b := b) (ε := ε) (z := z) (σ := -1)
        (fun s hps ↦ by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hz (hm x (by simp) s hps)))]; ring)
        (fun s hps ↦ by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hz (hm x' (by simp) s hps)))]; ring)
      simp only [neg_mul, one_mul, neg_neg] at hsum_eq
      have hsub : ∀ s : Finset U, -htEstimator p x' s / b = -(htEstimator p x' s / b) :=
        fun _ ↦ neg_div _ _
      simp_rw [hsub, ← sub_eq_add_neg] at hsum_eq
      have hexp : Real.exp (z / b) = Real.exp (m_ht / b) * Real.exp (- -(z - m_ht) / b) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsum_eq, ← zero_mul (Real.exp (z / b)),
        ← max_mul_of_nonneg _ _ (Real.exp_pos (z / b)).le,
        TauCeti.Probability.laplacePDFReal_of_pos hb, abs_of_nonpos (sub_nonpos.mpr hz), hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      TauCeti.Probability.integral_laplacePDFReal_Iic hb le_rfl, sub_self, zero_div, Real.exp_zero]
    ring
  have hright : ∫ z in Set.Ioi M_ht, g z =
      (1 / 2) * max (∑ s : Finset U, p s *
        (Real.exp (htEstimator p x s / b) - Real.exp (ε + htEstimator p x' s / b))) 0 *
        Real.exp (-M_ht / b) := by
    set C₂ := max (∑ s : Finset U, p s *
      (Real.exp (htEstimator p x s / b) - Real.exp (ε + htEstimator p x' s / b))) 0
    have hcongr : Set.EqOn g (fun z ↦ (C₂ * Real.exp (-M_ht / b)) *
        TauCeti.Probability.laplacePDFReal M_ht b z) (Set.Ioi M_ht) := fun z hz ↦ by
      rw [Set.mem_Ioi] at hz; dsimp only [g]; rw [hdiff]
      have hsum_eq := sum_plan_laplace_diff_tail hp x x' (b := b) (ε := ε) (z := z) (σ := 1)
        (fun s hps ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (hM x (by simp) s hps) hz.le))]; ring)
        (fun s hps ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr (le_trans (hM x' (by simp) s hps) hz.le))]; ring)
      simp only [one_mul, neg_mul] at hsum_eq
      have hexp : Real.exp (-z / b) = Real.exp (-M_ht / b) * Real.exp (-(z - M_ht) / b) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsum_eq, ← zero_mul (Real.exp (-z / b)),
        ← max_mul_of_nonneg _ _ (Real.exp_pos (-z / b)).le,
        TauCeti.Probability.laplacePDFReal_of_pos hb, abs_of_nonneg (sub_nonneg.mpr hz.le), hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      TauCeti.Probability.integral_laplacePDFReal_Ioi hb le_rfl, sub_self, neg_zero, zero_div,
      Real.exp_zero]
    ring
  have hmid : ∫ z in Set.Icc m_ht M_ht, g z =
      (2 * b)⁻¹ * ∫ z in Set.Icc m_ht M_ht, max (∑ s : Finset U, p s *
        (Real.exp (-|z - htEstimator p x s| / b) -
          Real.exp (ε - |z - htEstimator p x' s| / b))) 0 := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ hdiff z
  linarith

/-- Joint finite support `T̂_{x, x'} = {t̂(x'', s) : s ⊆ U, p(s) > 0, x'' ∈ {x, x'}}`. -/
noncomputable def jointHTSupport {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (x x' : U → ℝ) : Finset ℝ :=
  ((@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
    (htEstimator p x)) ∪
  ((@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
    (htEstimator p x'))

/-- Definitional unfolding of `jointHTSupport`. -/
theorem jointHTSupport_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x x' : U → ℝ) :
    jointHTSupport p x x' =
      ((@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x)) ∪
      ((@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x')) := rfl

/-- For any sampling plan `p`, `jointHTSupport p x x'` is nonempty. -/
theorem jointHTSupport_nonempty {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x x' : U → ℝ) :
    (jointHTSupport p x x').Nonempty := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_plan hp
  exact ⟨htEstimator p x s₀, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩, rfl⟩)⟩

theorem mem_jointHTSupport_of_pos {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (x x' : U → ℝ) {y : U → ℝ} (hy : y ∈ ({x, x'} : Set (U → ℝ)))
    {s : Finset U} (hps : 0 < p s) :
    htEstimator p y s ∈ jointHTSupport p x x' := by
  rcases hy with rfl | rfl
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps⟩, rfl⟩)

private lemma sum_jointHTSupport_mul_density_diff {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (ε : ℝ) (x x' : U → ℝ) (φ : ℝ → ℝ) :
    ∑ y ∈ jointHTSupport p x x',
      φ y * (perturbedHTDensity p 0 x y - Real.exp ε * perturbedHTDensity p 0 x' y) =
      ∑ s : Finset U, p s * (φ (htEstimator p x s) - Real.exp ε * φ (htEstimator p x' s)) := by
  have hsingle : ∀ u ∈ ({x, x'} : Set (U → ℝ)),
      ∑ y ∈ jointHTSupport p x x', φ y * perturbedHTDensity p 0 u y =
        ∑ s : Finset U, p s * φ (htEstimator p u s) := by
    intro u hu
    simp_rw [perturbedHTDensity_def, laplaceKernelDensity_of_nonpos le_rfl, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hps : 0 < p s
    · rw [Finset.sum_eq_single (htEstimator p u s)
        (fun y _ hne ↦ by simp [sub_ne_zero.mpr hne])
        (fun hnot ↦ absurd (mem_jointHTSupport_of_pos x x' hu hps) hnot)]
      simp [mul_comm]
    · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]
  have hsplit : ∑ y ∈ jointHTSupport p x x',
      φ y * (perturbedHTDensity p 0 x y - Real.exp ε * perturbedHTDensity p 0 x' y) =
      (∑ y ∈ jointHTSupport p x x', φ y * perturbedHTDensity p 0 x y) -
        Real.exp ε * ∑ y ∈ jointHTSupport p x x', φ y * perturbedHTDensity p 0 x' y := by
    rw [Finset.sum_congr rfl fun y _ ↦ mul_sub (φ y) _ _, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_left_comm _ _ _
  rw [hsplit, hsingle x (by simp), hsingle x' (by simp), Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Tail-and-interior integral decomposition of `hockeyStickAt p b ε x x'` expressed over the
finite joint support `jointHTSupport p x x'`. -/
theorem hockeyStickAt_laplace_split_support {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (ε : ℝ) (x x' : U → ℝ) {m_ht M_ht : ℝ}
    (hm : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ s : Finset U, 0 < p s → m_ht ≤ htEstimator p y s)
    (hM : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ s : Finset U, 0 < p s → htEstimator p y s ≤ M_ht) :
    hockeyStickAt p b ε x x' =
      (1 / 2) * max (∑ y ∈ jointHTSupport p x x', Real.exp (-y / b) *
        (perturbedHTDensity p 0 x y - Real.exp ε * perturbedHTDensity p 0 x' y)) 0 *
        Real.exp (m_ht / b) +
      (1 / 2) * max (∑ y ∈ jointHTSupport p x x', Real.exp (y / b) *
        (perturbedHTDensity p 0 x y - Real.exp ε * perturbedHTDensity p 0 x' y)) 0 *
        Real.exp (-M_ht / b) +
      (2 * b)⁻¹ * ∫ z in Set.Icc m_ht M_ht, max (∑ y ∈ jointHTSupport p x x',
        Real.exp (-|z - y| / b) *
          (perturbedHTDensity p 0 x y - Real.exp ε * perturbedHTDensity p 0 x' y)) 0 := by
  rw [hockeyStickAt_laplace_split hp hb ε x x' hm hM]
  have hexp_sub : ∀ u : ℝ, Real.exp ε * Real.exp (-u / b) = Real.exp (ε - u / b) := fun u ↦ by
    rw [← Real.exp_add]; ring_nf
  have hexp_add : ∀ u : ℝ, Real.exp ε * Real.exp (u / b) = Real.exp (ε + u / b) := fun u ↦ by
    rw [← Real.exp_add, add_comm]
  simp_rw [sum_jointHTSupport_mul_density_diff hp ε x x', hexp_sub, hexp_add]

private noncomputable def fin1SingletonPlan : Finset (Fin 1) → ℝ :=
  fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0

private lemma isSamplingPlan_fin1SingletonPlan : IsSamplingPlan fin1SingletonPlan :=
  ⟨fun s ↦ by dsimp [fin1SingletonPlan]; split_ifs <;> norm_num, by
    rw [Finset.sum_eq_single ({0} : Finset (Fin 1))
      (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [fin1SingletonPlan]⟩

private lemma inclProb₁_fin1SingletonPlan : inclProb₁ fin1SingletonPlan 0 = 1 := by
  rw [inclProb₁_def, Finset.sum_eq_single ({0} : Finset (Fin 1))
    (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ by simp at h)]
  simp [fin1SingletonPlan]

private lemma perturbedHTDensity_fin1SingletonPlan (b : ℝ) (y : Fin 1 → ℝ) (z : ℝ) :
    perturbedHTDensity fin1SingletonPlan b y z = laplaceKernelDensity b (z - y 0) := by
  rw [perturbedHTDensity_def, Finset.sum_eq_single ({0} : Finset (Fin 1))
    (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [fin1SingletonPlan, htEstimator_def, inclProb₁_fin1SingletonPlan]

/-- Counterexample showing that restricting the sum in `hockeyStickAt_laplace_split_support` from
`jointHTSupport p x x'` to `supp(f_{Z_0 | X = x})` (as in `article_en.tex`, lines 297–316) is
invalid: for `U = Fin 1`, `p {0} = 1`, `x = ![1]`, `x' = ![0]`, `b = 1`, `ε = 0`, `m_ht = 0`,
and `M_ht = 1`, `supp(f_{Z_0 | X = x}) = {1}` omits `0 ∈ supp(f_{Z_0 | X = x'})`, yielding `1`
whereas `hockeyStickAt p 1 0 x x' < 1`. -/
theorem counterexample_laplace_split_supp_typo :
    let p : Finset (Fin 1) → ℝ := fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0
    let x : Fin 1 → ℝ := ![1]
    let x' : Fin 1 → ℝ := ![0]
    let suppX : Finset ℝ :=
      (@Finset.filter (Finset (Fin 1)) (fun s ↦ 0 < p s)
        (Classical.decPred _) Finset.univ).image (htEstimator p x)
    let typoVal : ℝ :=
      (1 / 2) * max (∑ y ∈ suppX, Real.exp (-y / 1) *
        (perturbedHTDensity p 0 x y - Real.exp 0 * perturbedHTDensity p 0 x' y)) 0 *
        Real.exp (0 / 1) +
      (1 / 2) * max (∑ y ∈ suppX, Real.exp (y / 1) *
        (perturbedHTDensity p 0 x y - Real.exp 0 * perturbedHTDensity p 0 x' y)) 0 *
        Real.exp (-1 / 1) +
      (2 * 1)⁻¹ * ∫ z in Set.Icc (0 : ℝ) 1, max (∑ y ∈ suppX,
        Real.exp (-|z - y| / 1) *
          (perturbedHTDensity p 0 x y - Real.exp 0 * perturbedHTDensity p 0 x' y)) 0
    IsSamplingPlan p ∧
      (∀ y ∈ ({x, x'} : Set (Fin 1 → ℝ)), ∀ s : Finset (Fin 1), 0 < p s →
        (0 : ℝ) ≤ htEstimator p y s) ∧
      (∀ y ∈ ({x, x'} : Set (Fin 1 → ℝ)), ∀ s : Finset (Fin 1), 0 < p s →
        htEstimator p y s ≤ 1) ∧
      (suppX : Set ℝ) = perturbedHTSupport p 0 x ∧
      suppX = {1} ∧
      typoVal = 1 ∧
      hockeyStickAt p 1 0 x x' < 1 ∧
      hockeyStickAt p 1 0 x x' < typoVal := by
  intro p x x' suppX typoVal
  have hp_eq : p = fin1SingletonPlan := rfl
  have hp : IsSamplingPlan p := isSamplingPlan_fin1SingletonPlan
  have hpi : inclProb₁ p 0 = 1 := inclProb₁_fin1SingletonPlan
  have hs_eq : ∀ s : Finset (Fin 1), 0 < p s → s = {0} := fun s hps ↦ by
    by_contra hne; simp [p, hne] at hps
  have htx : htEstimator p x {0} = 1 := by simp [htEstimator_def, x, hpi]
  have htx' : htEstimator p x' {0} = 0 := by simp [htEstimator_def, x']
  have hsupp_eq : suppX = {1} := by
    ext z; simp only [suppX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨{0}, by simp [p], htx⟩⟩
    rintro ⟨s, hps, rfl⟩; rw [hs_eq s hps, htx]
  have hsupp_set : (suppX : Set ℝ) = perturbedHTSupport p 0 x := by
    rw [hsupp_eq, Finset.coe_singleton]; ext z
    rw [mem_perturbedHTSupport_iff, hp_eq, perturbedHTDensity_fin1SingletonPlan,
      laplaceKernelDensity_of_nonpos le_rfl]
    simp only [x, Matrix.cons_val_zero]
    by_cases h : z - 1 = 0
    · simp [sub_eq_zero.mp h]
    · simp [h, sub_eq_zero.not.mp h]
  have hdiff1 : perturbedHTDensity p 0 x 1 - Real.exp 0 * perturbedHTDensity p 0 x' 1 = 1 := by
    rw [hp_eq, perturbedHTDensity_fin1SingletonPlan, perturbedHTDensity_fin1SingletonPlan,
      laplaceKernelDensity_of_nonpos le_rfl, laplaceKernelDensity_of_nonpos le_rfl]
    simp [x, x']
  have hint_icc : ∫ z in Set.Icc (0 : ℝ) 1,
      TauCeti.Probability.laplacePDFReal 1 1 z = 1 / 2 - Real.exp (-1) / 2 := by
    have hintg := TauCeti.Probability.integrable_laplacePDFReal (b := 1) 1
    have hsplit : ∫ z in Set.Iic (1 : ℝ), TauCeti.Probability.laplacePDFReal 1 1 z =
        (∫ z in Set.Iic (0 : ℝ), TauCeti.Probability.laplacePDFReal 1 1 z) +
          ∫ z in Set.Icc (0 : ℝ) 1, TauCeti.Probability.laplacePDFReal 1 1 z := by
      rw [← Set.Iic_union_Ioc_eq_Iic zero_le_one,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hintg.integrableOn hintg.integrableOn,
        setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    have hi1 := TauCeti.Probability.integral_laplacePDFReal_Iic (x := 1) (μ := 1) zero_lt_one le_rfl
    have hi0 := TauCeti.Probability.integral_laplacePDFReal_Iic (x := 0) (μ := 1)
      zero_lt_one zero_le_one
    simp only [sub_self, zero_div, Real.exp_zero, zero_sub] at hi1 hi0; linarith
  have htypo : typoVal = 1 := by
    have hint3 : (2 * 1)⁻¹ * ∫ z in Set.Icc (0 : ℝ) 1, max (∑ y ∈ suppX,
        Real.exp (-|z - y| / 1) *
          (perturbedHTDensity p 0 x y - Real.exp 0 * perturbedHTDensity p 0 x' y)) 0 =
        ∫ z in Set.Icc (0 : ℝ) 1, TauCeti.Probability.laplacePDFReal 1 1 z := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
      rw [hsupp_eq, Finset.sum_singleton, hdiff1,
        TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one]
      simp only [mul_one, div_one]; rw [max_eq_left (Real.exp_pos _).le]
    dsimp only [typoVal]; rw [hint3, hint_icc, hsupp_eq]; simp_rw [Finset.sum_singleton]
    rw [hdiff1]; simp only [mul_one, Real.exp_zero, div_one]
    rw [max_eq_left (Real.exp_pos _).le, max_eq_left (Real.exp_pos _).le]
    linarith [show Real.exp 1 * Real.exp (-1) = 1 from by rw [← Real.exp_add]; simp]
  have hhs_lt : hockeyStickAt p 1 0 x x' < 1 := by
    rw [hockeyStickAt_def, ite_eq_left_iff.mpr (fun h ↦ absurd zero_lt_one h)]
    set g : ℝ → ℝ := fun z ↦
      max (perturbedHTDensity p 1 x z - Real.exp 0 * perturbedHTDensity p 1 x' z) 0
    have hintg := integrable_hockeyStick_integrand hp zero_lt_one 0 x x'
    have hintx := integrable_perturbedHTDensity p zero_lt_one x
    have hg_iic : ∫ z in Set.Iic (0 : ℝ), g z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ max_eq_right ?_
      rw [Set.mem_Iic] at hz
      rw [hp_eq, perturbedHTDensity_fin1SingletonPlan, perturbedHTDensity_fin1SingletonPlan,
        laplaceKernelDensity_of_pos zero_lt_one, laplaceKernelDensity_of_pos zero_lt_one,
        TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
        TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one]
      simp only [x, x', Matrix.cons_val_zero, sub_zero, Real.exp_zero, one_mul, sub_nonpos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos hz]; linarith
    have hg_le : ∫ z in Set.Ioi (0 : ℝ), g z ≤
        ∫ z in Set.Ioi (0 : ℝ), perturbedHTDensity p 1 x z := by
      refine setIntegral_mono_on hintg.integrableOn hintx.integrableOn measurableSet_Ioi
        fun z _ ↦ max_le ?_ (perturbedHTDensity_nonneg hp 1 x z)
      linarith [mul_nonneg (Real.exp_pos 0).le (perturbedHTDensity_nonneg hp 1 x' z)]
    have hx_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hintx
    have hg_split := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hintg
    rw [Set.compl_Iic] at hx_split hg_split
    have hx_iic : ∫ z in Set.Iic (0 : ℝ), perturbedHTDensity p 1 x z = Real.exp (-1) / 2 := by
      have hcongr : Set.EqOn (perturbedHTDensity p 1 x)
          (TauCeti.Probability.laplacePDFReal 1 1) (Set.Iic (0 : ℝ)) := fun z _ ↦ by
        rw [hp_eq, perturbedHTDensity_fin1SingletonPlan, laplaceKernelDensity_of_pos zero_lt_one,
          TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
          TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one]
        simp [x]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr]
      simpa using TauCeti.Probability.integral_laplacePDFReal_Iic (μ := 1) (b := 1) (x := 0)
        zero_lt_one zero_le_one
    linarith [integral_perturbedHTDensity hp zero_lt_one x, Real.exp_pos (-1)]
  have hrange : ∀ y ∈ ({x, x'} : Set (Fin 1 → ℝ)), ∀ s : Finset (Fin 1), 0 < p s →
      htEstimator p y s = 0 ∨ htEstimator p y s = 1 := fun y hy s hps ↦ by
    have hs0 : s = {0} := hs_eq s hps
    subst hs0; rcases hy with rfl | rfl <;> simp [htx, htx']
  refine ⟨hp, fun y hy s hps ↦ by rcases hrange y hy s hps with h | h <;> linarith,
    fun y hy s hps ↦ by rcases hrange y hy s hps with h | h <;> linarith,
    hsupp_set, hsupp_eq, htypo, hhs_lt, htypo ▸ hhs_lt⟩

end Papers.arxiv_2506_14620
