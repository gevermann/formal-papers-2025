module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Multi-Brownian and Pure-Jump Exponential Martingale Expectations

Constant-volatility multi-Brownian stochastic exponentials (`multiBrownianExp`), compensated
pure-jump Poisson exponentials (`poissonCompExp`, `Sato (1999)`, Theorem 33.2), and independent
jump-diffusion expectation bounds and identities (`integral_expLevy_le_of_drift_le`,
`integral_expLevy_le_of_drift_nonneg`, `integral_expLevy_eq_of_drift_eq`) for the multi-agent and
mean-field HJB verification theorems of arXiv:2503.16039 (Bank & Sedrakjan).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Multi-Brownian Constant-Volatility Exponential Martingale -/

section MultiBrownianExp

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Product Brownian Doléans–Dade stochastic exponential for constant volatility `c : ι → ℝ`. -/
def multiBrownianExp (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (fun _ _ ↦ c k) t ω

theorem multiBrownianExp_def (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) :
    multiBrownianExp hB c = fun t ω ↦
      ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (fun _ _ ↦ c k) t ω := by rfl

@[simp]
theorem multiBrownianExp_apply (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) (t : ℝ≥0)
    (ω : Ω) : multiBrownianExp hB c t ω =
      ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (fun _ _ ↦ c k) t ω := by rfl

theorem multiBrownianExp_pos (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) (t : ℝ≥0)
    (ω : Ω) : 0 < multiBrownianExp hB c t ω :=
  Finset.prod_pos fun k _ ↦ (hB.coord_isFilteredPreBrownianReal k).stochasticExp_pos _ t ω

theorem multiBrownianExp_nonneg (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) (t : ℝ≥0)
    (ω : Ω) : 0 ≤ multiBrownianExp hB c t ω := (multiBrownianExp_pos hB c t ω).le

/-- Strong `ℱ`-adaptedness of `multiBrownianExp`. -/
theorem stronglyAdapted_multiBrownianExp (hB : IsFilteredIndepPreBrownian ℱ B P) (c : ι → ℝ) :
    StronglyAdapted ℱ (multiBrownianExp hB c) := fun t ↦
  Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
    (hB.coord_isFilteredPreBrownianReal k).stronglyAdapted_stochasticExp
      (show StronglyMeasurable[ℱ.predictable] (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ c k) from
        stronglyMeasurable_const) t

/-- Closed-form exponential representation of `multiBrownianExp hB c` up to indistinguishability. -/
theorem multiBrownianExp_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) :
    multiBrownianExp hB c ≡ᵐ[P] fun t ω ↦
      Real.exp ((∑ k : ι, c k * B k t ω) - (1 / 2) * (∑ k : ι, (c k) ^ 2) * (t : ℝ)) := by
  filter_upwards [ae_all_iff.mpr fun k ↦ (hB.coord_isFilteredPreBrownianReal k
    |>.stochasticExp_const_indist (hB_cont k) (c k))] with ω hω t; rw [multiBrownianExp_apply]
  calc ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (fun _ _ ↦ c k) t ω
      = ∏ k : ι, Real.exp (c k * B k t ω - (c k) ^ 2 * (t : ℝ) / 2) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [hω k t, exponentialMartingale_def]
    _ = Real.exp (∑ k : ι, (c k * B k t ω - (c k) ^ 2 * (t : ℝ) / 2)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ k : ι, c k * B k t ω) - (1 / 2) * (∑ k : ι, (c k) ^ 2) * (t : ℝ)) := by
        congr 1; rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Fixed-time almost-sure closed form of `multiBrownianExp hB c t`. -/
theorem multiBrownianExp_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) (t : ℝ≥0) :
    multiBrownianExp hB c t =ᵐ[P] fun ω ↦
      Real.exp ((∑ k : ι, c k * B k t ω) - (1 / 2) * (∑ k : ι, (c k) ^ 2) * (t : ℝ)) :=
  (multiBrownianExp_indist hB hB_cont c).ae_eq_eval t

private lemma isFilteredPreBrownianReal_sum_const_mul (hB : IsFilteredIndepPreBrownian ℱ B P)
    {a : ι → ℝ} (ha : ∑ k : ι, (a k) ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ∑ k : ι, a k * B k t ω) P := by
  have := hB.isProbabilityMeasure
  let Wc : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ k : ι, a k * B k t ω
  have hadap : Adapted ℱ Wc := fun t ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ (hB.2.2.1 k t).const_mul (a k)
  have hzero : ∀ᵐ ω ∂P, Wc 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hB.2.1 k).eval_zero_ae_eq_zero] with ω hω; simp [Wc, hω]
  refine hadap.isFilteredPreBrownianReal hzero (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · let Y : ι → Ω → ℝ := fun k ω ↦ a k * (B k t ω - B k s ω)
    have hdiff_eq : Wc t - Wc s = fun ω ↦ ∑ k : ι, Y k ω := by
      ext ω; simp only [Wc, Y, Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
    have hlaw_Y (k : ι) :
        HasLaw (Y k) (gaussianReal (a k * 0) (.mk ((a k) ^ 2) (sq_nonneg _) * (t - s))) P :=
      gaussianReal_const_mul ((hB.2.1 k).hasLaw_sub_of_le hst) (a k)
    have hgauss_Y (k : ι) : HasGaussianLaw (Y k) P := (hlaw_Y k).hasGaussianLaw
    have hind_Y : iIndepFun Y P :=
      ((hB.2.2.2 hst).1).comp (fun k x ↦ a k * x) (fun k ↦ measurable_const.mul measurable_id)
    have hgauss_sum := (hind_Y.hasGaussianLaw hgauss_Y).fun_sum
    have hmean : ∫ ω, (∑ k : ι, Y k ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ (hgauss_Y k).integrable]; exact Finset.sum_eq_zero
        fun k _ ↦ by rw [(hlaw_Y k).integral_eq, integral_id_gaussianReal, mul_zero]
    have hvar : Var[fun ω ↦ ∑ k : ι, Y k ω; P] = ((t - s : ℝ≥0) : ℝ) := by
      rw [show (fun ω ↦ ∑ k : ι, Y k ω) = ∑ k : ι, Y k by ext ω; simp,
        variance_sum fun k ↦ (hgauss_Y k).memLp_two]
      calc ∑ i : ι, ∑ j : ι, cov[Y i, Y j; P]
          = ∑ i : ι, (a i) ^ 2 * ((t - s : ℝ≥0) : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_eq_single i]
              · rw [covariance_self (hgauss_Y i).aemeasurable, (hlaw_Y i).variance_eq,
                  variance_id_gaussianReal]; simp [NNReal.coe_mul]
              · exact fun j _ hji ↦ (hind_Y.indepFun hji.symm).covariance_eq_zero
                  (hgauss_Y i).memLp_two (hgauss_Y j).memLp_two
              · exact fun hi ↦ absurd (Finset.mem_univ i) hi
        _ = (∑ i : ι, (a i) ^ 2) * ((t - s : ℝ≥0) : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = ((t - s : ℝ≥0) : ℝ) := by rw [ha, one_mul]
    rw [hdiff_eq]; refine ⟨hgauss_sum.aemeasurable, ?_⟩
    rw [hgauss_sum.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]
  · refine indep_of_indep_of_le_left (hB.2.2.2 hst).2 ?_
    have hcomp : Wc t - Wc s =
        (fun v : ι → ℝ ↦ ∑ k : ι, a k * v k) ∘ (fun ω k ↦ B k t ω - B k s ω) := by
      ext ω; simp only [Wc, Pi.sub_apply, Function.comp_apply, ← Finset.sum_sub_distrib, mul_sub]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)).comap_le

private lemma multiBrownianExp_eq_one_ae_of_sum_sq_eq_zero (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {c : ι → ℝ}
    (hS0 : ∑ k : ι, (c k) ^ 2 = 0) (t : ℝ≥0) :
    multiBrownianExp hB c t =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hc0 : ∀ k : ι, c k = 0 := fun k ↦ sq_eq_zero_iff.mp <| le_antisymm
    (hS0 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ k)) (sq_nonneg _)
  filter_upwards [multiBrownianExp_ae_eq hB hB_cont c t] with ω hω; rw [hω, hS0]; simp [hc0]

private lemma multiBrownianExp_eq_comb_ae_of_sum_sq_pos (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {c : ι → ℝ}
    (hS : 0 < ∑ k : ι, (c k) ^ 2) :
    let σ := Real.sqrt (∑ k : ι, (c k) ^ 2)
    let Wc : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ k : ι, (c k / σ) * B k t ω
    IsFilteredPreBrownianReal ℱ Wc P ∧
      ∀ t : ℝ≥0, multiBrownianExp hB c t =ᵐ[P] exponentialMartingale σ Wc t := by
  intro σ Wc
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hS
  have hσ_sq : σ ^ 2 = ∑ k : ι, (c k) ^ 2 := Real.sq_sqrt hS.le
  have ha : ∑ k : ι, (c k / σ) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div, hσ_sq]; exact div_self hS.ne'
  refine ⟨isFilteredPreBrownianReal_sum_const_mul hB ha, fun t ↦ ?_⟩
  filter_upwards [multiBrownianExp_ae_eq hB hB_cont c t] with ω hω
  rw [hω, exponentialMartingale_def]; congr 1
  have hmul : σ * Wc t ω = ∑ k : ι, c k * B k t ω := by
    simp only [Wc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hσ_pos.ne']
  rw [hmul, hσ_sq]; ring

/-- `multiBrownianExp hB c t` belongs to `L^p(P)` for every finite exponent `p ≠ ∞`. -/
theorem memLp_multiBrownianExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) (t : ℝ≥0) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (multiBrownianExp hB c t) p P := by
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg (c k)) with hS0 | hS
  · exact (memLp_const (1 : ℝ)).ae_eq
      (multiBrownianExp_eq_one_ae_of_sum_sq_eq_zero hB hB_cont hS0.symm t).symm
  · obtain ⟨hWc, hae⟩ := multiBrownianExp_eq_comb_ae_of_sum_sq_pos hB hB_cont hS
    exact (hWc.memLp_exponentialMartingale _ t hp).ae_eq (hae t).symm

/-- `multiBrownianExp hB c t` is `P`-integrable at every time `t`. -/
theorem integrable_multiBrownianExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) (t : ℝ≥0) :
    Integrable (multiBrownianExp hB c t) P :=
  memLp_one_iff_integrable.mp (memLp_multiBrownianExp hB hB_cont c t ENNReal.one_ne_top)

/-- `multiBrownianExp hB c` has unit expectation `∫ ω, multiBrownianExp hB c t ω ∂P = 1`. -/
theorem integral_multiBrownianExp_eq_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) (t : ℝ≥0) :
    ∫ ω, multiBrownianExp hB c t ω ∂P = 1 := by
  have := hB.isProbabilityMeasure
  rcases eq_or_lt_of_le (sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg (c k)) with hS0 | hS
  · rw [integral_congr_ae (multiBrownianExp_eq_one_ae_of_sum_sq_eq_zero hB hB_cont hS0.symm t)]
    simp
  · obtain ⟨hWc, hae⟩ := multiBrownianExp_eq_comb_ae_of_sum_sq_pos hB hB_cont hS
    rw [integral_congr_ae (hae t)]; exact hWc.integral_exponentialMartingale _ t

/-- `multiBrownianExp hB c` is a true `(ℱ, P)`-martingale. -/
theorem martingale_multiBrownianExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) :
    Martingale (multiBrownianExp hB c) ℱ P := by
  have := hB.isProbabilityMeasure
  refine ⟨stronglyAdapted_multiBrownianExp hB c, fun s t hst ↦ ?_⟩
  rcases eq_or_lt_of_le (sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg (c k)) with hS0 | hS
  · have ht := multiBrownianExp_eq_one_ae_of_sum_sq_eq_zero hB hB_cont hS0.symm t
    have hs := multiBrownianExp_eq_one_ae_of_sum_sq_eq_zero hB hB_cont hS0.symm s
    exact (condExp_congr_ae ht).trans ((condExp_const (ℱ.le s) (1 : ℝ)).eventuallyEq.trans hs.symm)
  · obtain ⟨hWc, hae⟩ := multiBrownianExp_eq_comb_ae_of_sum_sq_pos hB hB_cont hS
    have hmart := hWc.martingale_exponentialMartingale (Real.sqrt (∑ k : ι, (c k) ^ 2))
    exact (condExp_congr_ae (hae t)).trans ((hmart.condExp_ae_eq hst).trans (hae s).symm)

end MultiBrownianExp

/-! ### 2. Pure-Jump Compensated Poisson Exponential Martingale -/

section PoissonCompExp

private lemma measurableSet_integrable_real {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : MeasurableSet {ξ : Measure X | Integrable f ξ} := by
  have heq : {ξ : Measure X | Integrable f ξ} = {ξ : Measure X | ∫⁻ x, ‖f x‖ₑ ∂ξ < ∞} := by
    ext ξ; simp [Integrable, hf.stronglyMeasurable.aestronglyMeasurable, HasFiniteIntegral]
  exact heq ▸ measurableSet_lt (Measure.measurable_lintegral hf.eNorm) measurable_const

private lemma measurable_integral_real {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) : Measurable fun ξ : Measure X ↦ ∫ x, f x ∂ξ := by
  have hm_pos := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))
  have hm_neg := ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg))
  have hrw : (fun ξ : Measure X ↦ ∫ x, f x ∂ξ) = {ξ : Measure X | Integrable f ξ}.indicator
      fun ξ ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂ξ).toReal := by
    ext ξ; by_cases hξ : Integrable f ξ
    · rw [Set.indicator_of_mem hξ, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hξ]
    · rw [Set.indicator_of_notMem hξ, integral_undef hξ]
  exact hrw ▸ (hm_pos.sub hm_neg).indicator (measurableSet_integrable_real hf)

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable fun ξ : Measure X ↦ ξ.restrict s :=
  Measure.measurable_measure.mpr fun _ hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma integrable_and_integral_dirac_of_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (z : X) :
    Integrable f (Measure.dirac z) ∧ ∫ x, f x ∂(Measure.dirac z) = f z := by
  have hint : Integrable f (Measure.dirac z) := ⟨hf.stronglyMeasurable.aestronglyMeasurable,
    by rw [HasFiniteIntegral, lintegral_dirac' z hf.eNorm]; exact eNorm_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_dirac' z (f := fun x ↦ ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf),
    lintegral_dirac' z (f := fun x ↦ ENNReal.ofReal (-f x)) (ENNReal.measurable_ofReal.comp hf.neg)]
  rcases le_or_gt 0 (f z) with hnn | hneg
  · rw [ENNReal.toReal_ofReal hnn, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hnn),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hneg.le)]; ring

private lemma integrable_and_exp_integral_log_sum_dirac {X : Type*} [MeasurableSpace X] {g : X → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ x, 0 < g x) (n : ℕ) (x : ℕ → X) :
    Integrable (fun y ↦ Real.log (g y)) (∑ i ∈ Finset.range n, Measure.dirac (x i)) ∧
      Real.exp (∫ y, Real.log (g y) ∂(∑ i ∈ Finset.range n, Measure.dirac (x i))) =
        ∏ i ∈ Finset.range n, g (x i) := by
  have hlog_meas : Measurable (fun y ↦ Real.log (g y)) := Real.measurable_log.comp hg_meas
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    obtain ⟨hint_d, heq_d⟩ := integrable_and_integral_dirac_of_measurable hlog_meas (x n)
    exact ⟨ih.1.add_measure hint_d, by
      rw [integral_add_measure ih.1 hint_d, Real.exp_add, ih.2, heq_d, Real.exp_log (hg_pos (x n))]⟩

private lemma setIntegral_const_time {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (f : E → ℝ) (T : ℝ≥0) :
    ∫ p in Set.Ioc 0 T ×ˢ Set.univ, f p.2 ∂(nnvolume.prod ν) = (T : ℝ) * ∫ e, f e ∂ν := by
  have hprod := setIntegral_prod_mul (μ := nnvolume) (ν := ν)
    (fun _ : ℝ≥0 ↦ (1 : ℝ)) f (Set.Ioc 0 T) Set.univ
  simp only [one_mul, Measure.restrict_univ] at hprod
  rw [hprod, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal]

section Def

variable {Ω E : Type*} [MeasurableSpace E]

/-- Compensated pure-jump Poisson exponential process (`Sato (1999)`, Theorem 33.2). -/
def poissonCompExp (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
    ∫ p in Set.Ioc 0 t ×ˢ Set.univ, (h p.1 p.2 - 1) ∂(nnvolume.prod ν))

theorem poissonCompExp_def (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ) :
    poissonCompExp N ν h = fun t ω ↦
      Real.exp ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)) := by rfl

@[simp]
theorem poissonCompExp_apply (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : poissonCompExp N ν h t ω =
      Real.exp ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) -
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)) := by rfl

theorem poissonCompExp_pos (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ) (t : ℝ≥0)
    (ω : Ω) : 0 < poissonCompExp N ν h t ω := Real.exp_pos _

theorem poissonCompExp_nonneg (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ poissonCompExp N ν h t ω := (poissonCompExp_pos N ν h t ω).le

theorem poissonCompExp_zero_time (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (h : ℝ≥0 → E → ℝ)
    (ω : Ω) : poissonCompExp N ν h 0 ω = 1 := by simp

/-- Time-independent compensator formula for `poissonCompExp`. -/
theorem poissonCompExp_const_time_eq (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) [SFinite ν]
    (h : E → ℝ) (t : ℝ≥0) (ω : Ω) :
    poissonCompExp N ν (fun _ e ↦ h e) t ω =
      Real.exp ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (h p.2) ∂(N ω)) -
        (t : ℝ) * ∫ e, (h e - 1) ∂ν) := by
  rw [poissonCompExp_apply, setIntegral_const_time ν (fun e ↦ h e - 1) t]

end Def

/-- Finite-intensity Poisson exponential formula: on `s` with `Λ s < ∞`, `exp (∫_s log g dN)` has
expectation `exp (∫_s (g - 1) dΛ)` when `0 < g` on `s` and `g - 1` is `Λ`-integrable on `s`. -/
theorem integral_exp_setIntegral_log_poisson {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {s : Set X} (hs : MeasurableSet s) (hfin : Λ s < ∞)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ x ∈ s, 0 < g x)
    (hg_int : IntegrableOn (fun x ↦ g x - 1) s Λ) :
    (∀ᵐ ω ∂P, IntegrableOn (fun x ↦ Real.log (g x)) s (N ω)) ∧
      Integrable (fun ω ↦ Real.exp (∫ x in s, Real.log (g x) ∂(N ω))) P ∧
      ∫ ω, Real.exp (∫ x in s, Real.log (g x) ∂(N ω)) ∂P = Real.exp (∫ x in s, (g x - 1) ∂Λ) := by
  classical
  have := hN.isProbabilityMeasure
  let g' : X → ℝ := s.piecewise g (fun _ ↦ 1)
  have hg'_eq : ∀ x ∈ s, g' x = g x := fun _ hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hg'_meas : Measurable g' := Measurable.piecewise hs hg_meas measurable_const
  have hg'_pos : ∀ x, 0 < g' x := fun x ↦ if hx : x ∈ s then (hg'_eq x hx).symm ▸ hg_pos x hx
    else by simp [g', Set.piecewise_eq_of_notMem _ _ _ hx]
  let Λs : Measure X := Λ.restrict s
  have : IsFiniteMeasure Λs := isFiniteMeasure_restrict.mpr hfin.ne
  have hNs : IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict s) Λs := hN.restrict hs
  have hg'_sub_int : Integrable (fun x ↦ g' x - 1) Λs :=
    (integrableOn_congr_fun (fun x hx ↦ by simp [hg'_eq x hx]) hs).mpr hg_int
  have hg'_int : Integrable g' Λs :=
    (hg'_sub_int.add (integrable_const (1 : ℝ))).congr (.of_forall fun x ↦ by simp)
  have hcomp_eq : ∫ x, (g' x - 1) ∂Λs = ∫ x in s, (g x - 1) ∂Λ :=
    setIntegral_congr_fun hs fun x hx ↦ by simp [hg'_eq x hx]
  have hint_iff (ω : Ω) : Integrable (fun x ↦ Real.log (g' x)) ((N ω).restrict s) ↔
      IntegrableOn (fun x ↦ Real.log (g x)) s (N ω) :=
    integrableOn_congr_fun (fun x hx ↦ by simp [hg'_eq x hx]) hs
  let F : Measure X → ℝ := fun ξ ↦ Real.exp (∫ x, Real.log (g' x) ∂ξ)
  have hF_meas : Measurable F :=
    Real.measurable_exp.comp (measurable_integral_real (Real.measurable_log.comp hg'_meas))
  have hF_eval (ω : Ω) : F ((N ω).restrict s) = Real.exp (∫ x in s, Real.log (g x) ∂(N ω)) :=
    congrArg Real.exp (setIntegral_congr_fun hs fun x hx ↦ by simp [hg'_eq x hx])
  simp_rw [← hint_iff, ← hF_eval, ← hcomp_eq]
  by_cases hΛ0 : Λs Set.univ = 0
  · have hlaw0 := hNs.hasLaw MeasurableSet.univ (measure_lt_top Λs Set.univ)
    rw [hΛ0, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac' Measurable.of_discrete,
      Nat.cast_zero] at hlaw0
    have hae_zero : ∀ᵐ ω ∂P, (N ω).restrict s = 0 := by
      refine (ae_iff.mpr ?_).mono fun _ hω ↦ Measure.measure_univ_eq_zero.mp hω
      change P ((fun ω ↦ ((N ω).restrict s) Set.univ) ⁻¹' {(0 : ℝ≥0∞)}ᶜ) = 0
      rw [← Measure.map_apply_of_aemeasurable hlaw0.aemeasurable
        (measurableSet_singleton 0).compl, hlaw0.map_eq]; simp
    have hae_F1 : (fun ω ↦ F ((N ω).restrict s)) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      hae_zero.mono fun _ hω ↦ by simp [F, hω]
    refine ⟨hae_zero.mono fun _ hω ↦ hω ▸ integrable_zero_measure,
      (integrable_const (1 : ℝ)).congr hae_F1.symm, ?_⟩
    rw [integral_congr_ae hae_F1, Measure.measure_univ_eq_zero.mp hΛ0]; simp
  · let r : ℝ≥0 := (Λs Set.univ).toNNReal
    let Q : Measure X := (Λs Set.univ)⁻¹ • Λs
    have hQ_prob : IsProbabilityMeasure Q :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 (measure_ne_top Λs Set.univ)]⟩
    have hrQ : (r : ℝ≥0∞) • Q = Λs := by
      ext A _; simp [r, Q, smul_smul, ENNReal.coe_toNNReal (measure_ne_top Λs Set.univ),
        ENNReal.mul_inv_cancel hΛ0 (measure_ne_top Λs Set.univ)]
    have hident : IdentDistrib (fun ω ↦ (N ω).restrict s) id P (finitePoissonLaw r Q) :=
      hNs.identDistrib (hrQ ▸ isPoissonRandomMeasure_finitePoissonLaw r Q)
    have hm_set : MeasurableSet {ξ : Measure X | Integrable (fun x ↦ Real.log (g' x)) ξ} :=
      measurableSet_integrable_real (Real.measurable_log.comp hg'_meas)
    have hae_int : ∀ᵐ ω ∂P, Integrable (fun x ↦ Real.log (g' x)) ((N ω).restrict s) := by
      refine hident.symm.ae_snd hm_set (ae_iff.mpr ?_)
      change finitePoissonLaw r Q {ξ : Measure X | Integrable (fun x ↦ Real.log (g' x)) ξ}ᶜ = 0
      rw [finitePoissonLaw_apply r Q hm_set.compl]
      exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun n ↦ measure_mono_null
        (fun x hx ↦ hx (integrable_and_exp_integral_log_sum_dirac hg'_meas hg'_pos n x).1)
        measure_empty)
    have hg'_Q : Integrable g' Q := hg'_int.smul_measure (ENNReal.inv_ne_top.mpr hΛ0)
    let a : ℝ := ∫ y, g' y ∂Q
    have ha_nn : 0 ≤ a := integral_nonneg fun y ↦ (hg'_pos y).le
    have hlint : ∫⁻ ξ, ENNReal.ofReal (F ξ) ∂finitePoissonLaw r Q =
        ENNReal.ofReal (Real.exp ((a - 1) * (r : ℝ))) := by
      rw [lintegral_finitePoissonLaw r Q (g := fun ξ ↦ ENNReal.ofReal (F ξ))
        (ENNReal.measurable_ofReal.comp hF_meas)]
      have hinner (n : ℕ) : ∫⁻ x, ENNReal.ofReal (F (∑ i ∈ Finset.range n, Measure.dirac (x i)))
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = ENNReal.ofReal (a ^ n) := by
        have hprod_eq (x : ℕ → X) :
            ENNReal.ofReal (F (∑ i ∈ Finset.range n, Measure.dirac (x i))) =
              ∏ i ∈ Finset.range n, ENNReal.ofReal (g' (x i)) := by
          dsimp only [F]; rw [(integrable_and_exp_integral_log_sum_dirac hg'_meas hg'_pos n x).2]
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ,
              ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hg'_pos (x i)).le), ih]
        simp_rw [hprod_eq]
        have hm_of : Measurable fun y : X ↦ ENNReal.ofReal (g' y) :=
          ENNReal.measurable_ofReal.comp hg'_meas
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _
          (iIndepFun_infinitePi fun _ ↦ hm_of) (fun i ↦ hm_of.comp (measurable_pi_apply i))]
        simp only [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) _).lintegral_comp hm_of,
          Finset.prod_const, Finset.card_range]
        rw [← ofReal_integral_eq_lintegral_ofReal hg'_Q (.of_forall fun y ↦ (hg'_pos y).le),
          ← ENNReal.ofReal_pow ha_nn n]
      simp_rw [hinner]
      exact lintegral_ofReal_poissonMeasure (fun n ↦ pow_nonneg ha_nn n) r
        (hasSum_pow_poissonMeasure r a)
    have hF_int_fin : Integrable F (finitePoissonLaw r Q) := ⟨hF_meas.stronglyMeasurable
      |>.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ξ ↦ ‖F ξ‖ₑ) = fun ξ ↦ ENNReal.ofReal (F ξ) from
        funext fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le, hlint]
      exact ENNReal.ofReal_lt_top⟩
    have hrate_eq : (a - 1) * (r : ℝ) = ∫ x, (g' x - 1) ∂Λs := by
      have ha_sub : a - 1 = ∫ y, (g' y - 1) ∂Q := by
        rw [integral_sub hg'_Q (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
      have hr_real : (r : ℝ) = (Λs Set.univ).toReal := by
        rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top Λs Set.univ)]
      have hr_ne : (Λs Set.univ).toReal ≠ 0 :=
        (ENNReal.toReal_pos hΛ0 (measure_ne_top Λs Set.univ)).ne'
      rw [ha_sub, show Q = (Λs Set.univ)⁻¹ • Λs from rfl, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, hr_real]; field_simp [hr_ne]
    refine ⟨hae_int, (hident.comp hF_meas).symm.integrable_snd hF_int_fin, ?_⟩
    rw [show (fun ω ↦ F ((N ω).restrict s)) = F ∘ (fun ω ↦ (N ω).restrict s) from rfl,
      (hident.comp hF_meas).integral_eq, Function.comp_id]
    have hof := ofReal_integral_eq_lintegral_ofReal hF_int_fin
      (.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [hlint] at hof
    rw [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp hof, hrate_eq]

private lemma prod_Ioc_univ_lt_top {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] (a b : ℝ≥0) : (nnvolume.prod ν) (Set.Ioc a b ×ˢ Set.univ) < ∞ := by
  rw [Measure.prod_prod, nnvolume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)

/-- Time-independent `L¹(ν)` integrability lifts to `IntegrableOn` on `(0, T] × E`. -/
theorem integrableOn_const_time {E : Type*} [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    {f : E → ℝ} (hf : Integrable f ν) (T : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × E ↦ f p.2) (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν) := by
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  simpa only [one_mul] using
    (integrable_const (1 : ℝ) (μ := nnvolume.restrict (Set.Ioc 0 T))).mul_prod hf

/-- Bounded positive jump factors satisfy positivity and `L¹((0, T] × E)`-integrability. -/
theorem pos_and_integrableOn_of_bdd {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {h : ℝ≥0 → E → ℝ} {T : ℝ≥0} (hh_meas : Measurable (Function.uncurry h))
    (hh_bdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ s ≤ T, ∀ e, δ ≤ h s e ∧ h s e ≤ M) :
    (∀ s ≤ T, ∀ e, 0 < h s e) ∧
      IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|) (Set.Ioc 0 T ×ˢ Set.univ)
        (nnvolume.prod ν) := by
  obtain ⟨δ, M, hδ, hbdd⟩ := hh_bdd
  have : IsFiniteMeasure ((nnvolume.prod ν).restrict (Set.Ioc 0 T ×ˢ Set.univ)) :=
    isFiniteMeasure_restrict.mpr (prod_Ioc_univ_lt_top ν 0 T).ne
  refine ⟨fun s hs e ↦ hδ.trans_le (hbdd s hs e).1, Integrable.of_bound
    ((continuous_abs.measurable.comp (hh_meas.sub measurable_const))
      |>.stronglyMeasurable.aestronglyMeasurable) (max |δ - 1| |M - 1|) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
  obtain ⟨hlo, hhi⟩ := hbdd p.1 hp.1.2 p.2
  exact ⟨(neg_le_neg (le_max_of_le_left (neg_le_abs (δ - 1)))).trans (by linarith),
    (by linarith : h p.1 p.2 - 1 ≤ M - 1).trans ((le_abs_self _).trans (le_max_right _ _))⟩

section Expectation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]

/-- Exponential jump-moment integrability (`\eqref{eq:unif_bdd_mean_wealth}`). -/
theorem integrable_exp_mul_setIntegral_log_poisson
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ e, 0 < f e) (q : ℝ) (hf_int : Integrable (fun e ↦ (f e) ^ q) ν) (T : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (q * ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (f p.2) ∂(N ω))) P ∧
      ∫ ω, Real.exp (q * ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (f p.2) ∂(N ω)) ∂P =
        Real.exp ((T : ℝ) * ∫ e, ((f e) ^ q - 1) ∂ν) := by
  obtain ⟨_, hint, heq⟩ := integral_exp_setIntegral_log_poisson hN
    (measurableSet_Ioc.prod MeasurableSet.univ) (prod_Ioc_univ_lt_top ν 0 T)
    (g := fun p : ℝ≥0 × E ↦ (f p.2) ^ q) ((hf_meas.comp measurable_snd).pow_const q)
    (fun p _ ↦ Real.rpow_pos_of_pos (hf_pos p.2) q)
    (integrableOn_const_time (hf_int.sub (integrable_const 1)) T)
  have hlog_eq (ω : Ω) : ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log ((f p.2) ^ q) ∂(N ω) =
      q * ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (f p.2) ∂(N ω) := by
    rw [show (fun p : ℝ≥0 × E ↦ Real.log ((f p.2) ^ q)) = fun p ↦ q * Real.log (f p.2) from
      funext fun p ↦ Real.log_rpow (hf_pos p.2) q, integral_const_mul]
  simp_rw [hlog_eq] at hint heq; rw [setIntegral_const_time ν (fun e ↦ (f e) ^ q - 1) T] at heq
  exact ⟨hint, heq⟩

/-- Unit expectation of `poissonCompExp N ν h t` (`t ≤ T`) under `L¹`-integrability of `|h - 1|`. -/
theorem integral_poissonCompExp_eq_one_of_integrableOn
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν)) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (poissonCompExp N ν h t) P ∧ ∫ ω, poissonCompExp N ν h t ω ∂P = 1 := by
  have hh_int_t : IntegrableOn (fun p : ℝ≥0 × E ↦ h p.1 p.2 - 1)
      (Set.Ioc 0 t ×ˢ Set.univ) (nnvolume.prod ν) :=
    (hh_int.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_right ht) Set.Subset.rfl)).mono'
      ((hh_meas.sub measurable_const).stronglyMeasurable.aestronglyMeasurable) (.of_forall fun _ ↦
        le_rfl)
  obtain ⟨_, hint, heq⟩ := integral_exp_setIntegral_log_poisson hN
    (measurableSet_Ioc.prod MeasurableSet.univ) (prod_Ioc_univ_lt_top ν 0 t) hh_meas
    (fun p hp ↦ hh_pos p.1 (hp.1.2.trans ht) p.2) hh_int_t
  dsimp only [Function.uncurry] at hint heq
  let C : ℝ := ∫ p in Set.Ioc 0 t ×ˢ Set.univ, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)
  have hrew : poissonCompExp N ν h t = fun ω ↦ Real.exp (-C) *
      Real.exp (∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (h p.1 p.2) ∂(N ω)) := by
    ext ω; rw [poissonCompExp_apply, sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [hrew]; exact ⟨hint.const_mul (Real.exp (-C)), by
    rw [integral_const_mul, heq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]⟩

/-- Unit expectation of `poissonCompExp N ν h t` (`t ≤ T`) for uniformly `(δ, M)`-bounded `h`. -/
theorem integral_poissonCompExp_eq_one (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    {h : ℝ≥0 → E → ℝ} {T : ℝ≥0} (hh_meas : Measurable (Function.uncurry h))
    (hh_bdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ s ≤ T, ∀ e, δ ≤ h s e ∧ h s e ≤ M) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (poissonCompExp N ν h t) P ∧ ∫ ω, poissonCompExp N ν h t ω ∂P = 1 :=
  let ⟨hpos, hint⟩ := pos_and_integrableOn_of_bdd (ν := ν) hh_meas hh_bdd
  integral_poissonCompExp_eq_one_of_integrableOn hN hh_meas hpos hint ht

/-- Unit expectation of `poissonCompExp N ν (fun _ e ↦ h e) t` for time-independent `h : E → ℝ`. -/
theorem integral_poissonCompExp_const_time_eq_one (hN : IsPoissonRandomMeasure P N
    (nnvolume.prod ν)) {h : E → ℝ} (hh_meas : Measurable h) (hh_pos : ∀ e, 0 < h e)
    (hh_int : Integrable (fun e ↦ |h e - 1|) ν) (t : ℝ≥0) :
    Integrable (poissonCompExp N ν (fun _ e ↦ h e) t) P ∧
      ∫ ω, poissonCompExp N ν (fun _ e ↦ h e) t ω ∂P = 1 :=
  integral_poissonCompExp_eq_one_of_integrableOn (h := fun _ e ↦ h e) (T := t) hN
    (hh_meas.comp measurable_snd) (fun _ _ e ↦ hh_pos e) (integrableOn_const_time hh_int t) le_rfl

end Expectation

/-- Pure-jump exponential martingale theorem (`Sato (1999)`, Theorem 33.2). -/
theorem martingale_poissonCompExp {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
    [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    {h : ℝ≥0 → E → ℝ} (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s e, 0 < h s e)
    (hh_int : ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 t ×ˢ Set.univ) (nnvolume.prod ν)) :
    Martingale (poissonCompExp N ν h) ℱ P := by
  have := hN.isProbabilityMeasure
  have hadap : StronglyAdapted ℱ (poissonCompExp N ν h) := fun s ↦ by
    have hm_rest : Measurable[ℱ s] (fun ω ↦ (N ω).restrict (Set.Ioc 0 s ×ˢ Set.univ)) :=
      Measure.measurable_measure.mpr fun A hA ↦ by
        simpa only [Measure.restrict_apply hA] using hN_adap s _
          (hA.inter (measurableSet_Ioc.prod MeasurableSet.univ)) Set.inter_subset_right
    exact ((Real.measurable_exp.comp ((measurable_integral_real
      (Real.measurable_log.comp hh_meas)).sub_const _)).comp hm_rest).stronglyMeasurable
  refine ⟨hadap, fun s t hst ↦ ?_⟩
  let S_s : Set (ℝ≥0 × E) := Set.Ioc 0 s ×ˢ Set.univ
  let S_t : Set (ℝ≥0 × E) := Set.Ioc 0 t ×ˢ Set.univ
  let S_st : Set (ℝ≥0 × E) := Set.Ioc s t ×ˢ Set.univ
  have hS_st : MeasurableSet S_st := measurableSet_Ioc.prod MeasurableSet.univ
  have hsub_int (u : ℝ≥0) : IntegrableOn (fun p : ℝ≥0 × E ↦ h p.1 p.2 - 1)
      (Set.Ioc 0 u ×ˢ Set.univ) (nnvolume.prod ν) :=
    (hh_int u).mono' ((hh_meas.sub measurable_const).stronglyMeasurable.aestronglyMeasurable)
      (.of_forall fun _ ↦ le_rfl)
  have hsub_st : IntegrableOn (fun p : ℝ≥0 × E ↦ h p.1 p.2 - 1) S_st (nnvolume.prod ν) :=
    (hsub_int t).mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_left zero_le) Set.Subset.rfl)
  obtain ⟨hae_log_t, _, _⟩ := integral_exp_setIntegral_log_poisson hN
    (measurableSet_Ioc.prod MeasurableSet.univ) (prod_Ioc_univ_lt_top ν 0 t) hh_meas
    (fun p _ ↦ hh_pos p.1 p.2) (hsub_int t)
  obtain ⟨_, hint_st_raw, heq_st_raw⟩ := integral_exp_setIntegral_log_poisson hN hS_st
    (prod_Ioc_univ_lt_top ν s t) hh_meas (fun p _ ↦ hh_pos p.1 p.2) hsub_st
  dsimp only [Function.uncurry] at hae_log_t hint_st_raw heq_st_raw
  let C_st : ℝ := ∫ p in S_st, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)
  let Y : Ω → ℝ := fun ω ↦ Real.exp ((∫ p in S_st, Real.log (h p.1 p.2) ∂(N ω)) - C_st)
  have hY_rew : Y = fun ω ↦
      Real.exp (-C_st) * Real.exp (∫ p in S_st, Real.log (h p.1 p.2) ∂(N ω)) := by
    ext ω; simp only [Y]; rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hY_int : Integrable Y P := hY_rew ▸ hint_st_raw.const_mul (Real.exp (-C_st))
  have hY_mean : ∫ ω, Y ω ∂P = 1 := by
    rw [hY_rew, integral_const_mul, heq_st_raw, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hdisj : Disjoint S_s S_st := Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp1.1.2.not_gt hp2.1.1
  have hunion : S_s ∪ S_st = S_t := by
    dsimp only [S_s, S_st, S_t]; rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc zero_le hst]
  have hprod_ae : poissonCompExp N ν h t =ᵐ[P] poissonCompExp N ν h s * Y := by
    filter_upwards [hae_log_t] with ω hlogω
    have hlog_split : ∫ p in S_t, Real.log (h p.1 p.2) ∂(N ω) =
        (∫ p in S_s, Real.log (h p.1 p.2) ∂(N ω)) + ∫ p in S_st, Real.log (h p.1 p.2) ∂(N ω) := by
      rw [← hunion, setIntegral_union hdisj hS_st
        (hlogω.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) Set.Subset.rfl))
        (hlogω.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_left zero_le) Set.Subset.rfl))]
    have hcomp_split : ∫ p in S_t, (h p.1 p.2 - 1) ∂(nnvolume.prod ν) =
        (∫ p in S_s, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)) + C_st := by
      rw [← hunion, setIntegral_union hdisj hS_st (hsub_int s) hsub_st]
    simp only [Pi.mul_apply, poissonCompExp_apply, Y]; rw [← Real.exp_add]
    change Real.exp ((∫ p in S_t, Real.log (h p.1 p.2) ∂(N ω)) -
        ∫ p in S_t, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)) = _
    rw [hlog_split, hcomp_split]; congr 1; ring
  have ht_int : Integrable (poissonCompExp N ν h t) P :=
    (integral_poissonCompExp_eq_one_of_integrableOn hN hh_meas (fun u _ e ↦ hh_pos u e)
      (hh_int t) le_rfl).1
  have hY_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict S_st) inferInstance] Y :=
    ((Real.measurable_exp.comp ((measurable_integral_real
      (Real.measurable_log.comp hh_meas)).sub_const _)).comp
      (comap_measurable (fun ω ↦ (N ω).restrict S_st))).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hadap s)
    (ht_int.congr hprod_ae) hY_int
  have hind := condExp_indep_eq ((measurable_restrict_set hS_st).comp hN.measurable).comap_le
    (ℱ.le s) hY_sm (hN_indep hst)
  filter_upwards [condExp_congr_ae hprod_ae, hpull, hind] with ω h0 h1 h2
  rw [h0, h1, Pi.mul_apply, h2, hY_mean, mul_one]

end PoissonCompExp

/-! ### 3. Jump-Diffusion Expectation Bounds and Identities -/

section JumpDiffusionExpectation

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- Independence of `(B, N)` transfers to `multiBrownianExp hB c T` and `poissonCompExp N ν h T`. -/
theorem indepFun_multiBrownianExp_poissonCompExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ) {h : ℝ≥0 → E → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P)
    (T : ℝ≥0) : IndepFun (multiBrownianExp hB c T) (poissonCompExp N ν h T) P := by
  have hfB : Measurable fun w : ι → ℝ≥0 → ℝ ↦
      Real.exp ((∑ k : ι, c k * w k T) - (1 / 2) * (∑ k : ι, (c k) ^ 2) * (T : ℝ)) :=
    Real.measurable_exp.comp <| (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply T).comp (measurable_pi_apply k))).sub_const _
  have hfJ : Measurable fun ξ : Measure (ℝ≥0 × E) ↦
      Real.exp ((∫ p, Real.log (h p.1 p.2) ∂(ξ.restrict (Set.Ioc 0 T ×ˢ Set.univ))) -
        ∫ p in Set.Ioc 0 T ×ˢ Set.univ, (h p.1 p.2 - 1) ∂(nnvolume.prod ν)) :=
    Real.measurable_exp.comp <| ((measurable_integral_real (Real.measurable_log.comp hh_meas)).comp
      (measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ))).sub_const _
  exact (h_indep.comp hfB hfJ).congr (multiBrownianExp_ae_eq hB hB_cont c T).symm .rfl

/-- Product of `multiBrownianExp hB c T` and `poissonCompExp N ν h T` has unit expectation. -/
theorem integral_multiBrownianExp_mul_poissonCompExp_eq_one [IsFiniteMeasure ν]
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (c : ι → ℝ) (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν)) :
    Integrable (fun ω ↦ multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P ∧
      ∫ ω, multiBrownianExp hB c T ω * poissonCompExp N ν h T ω ∂P = 1 := by
  have hind := indepFun_multiBrownianExp_poissonCompExp (ν := ν) hB hB_cont c hh_meas h_indep T
  have hMB := integrable_multiBrownianExp hB hB_cont c T
  obtain ⟨hMJ, hMJ_eq⟩ := integral_poissonCompExp_eq_one_of_integrableOn hN hh_meas hh_pos hh_int
    le_rfl
  exact ⟨hind.integrable_mul hMB hMJ, by rw [hind.integral_fun_mul_eq_mul_integral
    hMB.aestronglyMeasurable hMJ.aestronglyMeasurable,
    integral_multiBrownianExp_eq_one hB hB_cont c T, hMJ_eq, mul_one]⟩

private lemma integral_mul_expLevy_le [IsFiniteMeasure ν] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν)) {g : Ω → ℝ} (V₀ C : ℝ)
    (hg_sm : StronglyMeasurable g) (hg_norm : ∀ ω, ‖g ω‖ ≤ C) (hg_le : ∀ ω, g ω ≤ V₀) :
    Integrable (fun ω ↦ g ω * multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P ∧
      ∫ ω, g ω * multiBrownianExp hB c T ω * poissonCompExp N ν h T ω ∂P ≤ V₀ := by
  obtain ⟨hprod_int, hprod_eq⟩ := integral_multiBrownianExp_mul_poissonCompExp_eq_one hB hB_cont c
    hN h_indep hh_meas hh_pos hh_int
  have hf_asm : AEStronglyMeasurable
      (fun ω ↦ g ω * multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P :=
    (hg_sm.aestronglyMeasurable.mul hprod_int.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hf_int : Integrable (fun ω ↦ g ω * multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P :=
    (hprod_int.const_mul C).mono' hf_asm (.of_forall fun ω ↦ by
      have hM_nn := mul_nonneg (multiBrownianExp_nonneg hB c T ω) (poissonCompExp_nonneg N ν h T ω)
      rw [mul_assoc, norm_mul, Real.norm_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_right (hg_norm ω) hM_nn)
  refine ⟨hf_int, (integral_mono hf_int (hprod_int.const_mul V₀) fun ω ↦ ?_).trans_eq ?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hg_le ω)
      (mul_nonneg (multiBrownianExp_nonneg hB c T ω) (poissonCompExp_nonneg N ν h T ω))
  · rw [integral_const_mul, hprod_eq, mul_one]

/-- Jump-diffusion expectation upper bound under nonpositive drift (`0 ≤ V₀`, `drift ≤ 0`). -/
theorem integral_expLevy_le_of_drift_le [IsFiniteMeasure ν] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν)) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) {drift : ℝ≥0 → Ω → ℝ}
    (hdrift_meas : Measurable (Function.uncurry drift))
    (hdrift_le : ∀ s ∈ Set.Ioc 0 T, ∀ ω, drift s ω ≤ 0) :
    Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
        multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
          multiBrownianExp hB c T ω * poissonCompExp N ν h T ω ∂P ≤ V₀ := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hexp_le (ω : Ω) : Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) ≤ 1 := by
    classical exact Real.exp_le_one_iff.mpr <|
      if hi : IntegrableOn (fun s ↦ drift s ω) (Set.Ioc 0 T) nnvolume
      then setIntegral_nonpos measurableSet_Ioc fun s hs ↦ hdrift_le s hs ω
      else (integral_undef hi).le
  refine integral_mul_expLevy_le hB hB_cont c hN h_indep hh_meas hh_pos hh_int V₀ V₀
    ((Real.continuous_exp.comp_stronglyMeasurable
      hdrift_meas.stronglyMeasurable.integral_prod_left).const_mul V₀)
    (fun ω ↦ by rw [Real.norm_of_nonneg (mul_nonneg hV₀ (Real.exp_pos _).le)]; simpa using
      mul_le_mul_of_nonneg_left (hexp_le ω) hV₀)
    (fun ω ↦ by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hexp_le ω) hV₀)

/-- Jump-diffusion expectation upper bound for nonpositive prefactor (`V₀ ≤ 0`, `α > 1` regime)
under nonnegative bounded drift (`0 ≤ drift s ω ≤ K`). -/
theorem integral_expLevy_le_of_drift_nonneg [IsFiniteMeasure ν]
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (c : ι → ℝ) (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν)) {V₀ K : ℝ} (hV₀ : V₀ ≤ 0) {drift : ℝ≥0 → Ω → ℝ}
    (hdrift_meas : Measurable (Function.uncurry drift))
    (hdrift_nn : ∀ s ∈ Set.Ioc 0 T, ∀ ω, 0 ≤ drift s ω)
    (hdrift_le : ∀ s ∈ Set.Ioc 0 T, ∀ ω, drift s ω ≤ K) :
    Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
        multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
          multiBrownianExp hB c T ω * poissonCompExp N ν h T ω ∂P ≤ V₀ := by
  have hT_fin : nnvolume (Set.Ioc 0 T) < ∞ := by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := isFiniteMeasure_restrict.mpr hT_fin.ne
  have hexp_ge (ω : Ω) : 1 ≤ Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) := by
    classical exact Real.one_le_exp_iff.mpr <|
      if hi : IntegrableOn (fun s ↦ drift s ω) (Set.Ioc 0 T) nnvolume
      then setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hdrift_nn s hs ω
      else (integral_undef hi).symm.le
  have hexp_le (ω : Ω) :
      Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) ≤ Real.exp (max K 0 * (T : ℝ)) := by
    rw [Real.exp_le_exp]
    have hd_int : IntegrableOn (fun s ↦ drift s ω) (Set.Ioc 0 T) nnvolume := by
      refine Integrable.of_bound ((hdrift_meas.comp (measurable_id.prodMk measurable_const))
        |>.stronglyMeasurable.aestronglyMeasurable) (max K 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hdrift_nn s hs ω)]; exact (hdrift_le s hs ω).trans (le_max_left K 0)
    calc ∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 T, max K 0 ∂nnvolume := setIntegral_mono_on hd_int
            (integrableOn_const hT_fin.ne) measurableSet_Ioc
            fun s hs ↦ (hdrift_le s hs ω).trans (le_max_left K 0)
      _ = max K 0 * (T : ℝ) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]
  refine integral_mul_expLevy_le hB hB_cont c hN h_indep hh_meas hh_pos hh_int
    V₀ (-V₀ * Real.exp (max K 0 * (T : ℝ)))
    ((Real.continuous_exp.comp_stronglyMeasurable
      hdrift_meas.stronglyMeasurable.integral_prod_left).const_mul V₀) (fun ω ↦ ?_)
    (fun ω ↦ by simpa only [mul_one] using mul_le_mul_of_nonpos_left (hexp_ge ω) hV₀)
  rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hV₀ (Real.exp_pos _).le), neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonpos_left (hexp_le ω) hV₀)

/-- Jump-diffusion expectation identity under zero drift (`drift = 0` on `(0, T]`). -/
theorem integral_expLevy_eq_of_drift_eq [IsFiniteMeasure ν] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) (c : ι → ℝ)
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (h_indep : IndepFun (fun ω k t ↦ B k t ω) N P) {h : ℝ≥0 → E → ℝ} {T : ℝ≥0}
    (hh_meas : Measurable (Function.uncurry h)) (hh_pos : ∀ s ≤ T, ∀ e, 0 < h s e)
    (hh_int : IntegrableOn (fun p : ℝ≥0 × E ↦ |h p.1 p.2 - 1|)
      (Set.Ioc 0 T ×ˢ Set.univ) (nnvolume.prod ν))
    (V₀ : ℝ) {drift : ℝ≥0 → Ω → ℝ} (hdrift_eq : ∀ s ∈ Set.Ioc 0 T, ∀ ω, drift s ω = 0) :
    Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
        multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
          multiBrownianExp hB c T ω * poissonCompExp N ν h T ω ∂P = V₀ := by
  obtain ⟨hprod_int, hprod_eq⟩ := integral_multiBrownianExp_mul_poissonCompExp_eq_one hB hB_cont c
    hN h_indep hh_meas hh_pos hh_int
  have hd_zero (ω : Ω) : ∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ hdrift_eq s hs ω), integral_zero]
  have heq : (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift s ω ∂nnvolume) *
        multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) =
      fun ω ↦ V₀ * (multiBrownianExp hB c T ω * poissonCompExp N ν h T ω) := by
    ext ω; rw [hd_zero ω, Real.exp_zero]; ring
  rw [heq]; exact ⟨hprod_int.const_mul V₀, by rw [integral_const_mul, hprod_eq, mul_one]⟩

end JumpDiffusionExpectation

end Papers.arxiv_2503_16039

end
