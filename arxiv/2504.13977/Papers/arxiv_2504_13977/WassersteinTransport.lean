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

public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Wasserstein Transport, Concentration, and Empirical Coupling

`1`-Wasserstein transport identities, affine rescaling, Kantorovich–Rubinstein duality on
`[0, 1]`, Bobkov–Ledoux `1`-Wasserstein empirical concentration, binomial-vs-latent empirical
coupling, locality, and the variance–Wasserstein lower bound for Lucas Kania, Larry Wasserman,
and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`).

## Main declarations

* Affine translation and rescaling: `I_ab`, `I_symm`, `rescaleMap`, `invRescaleMap`,
  `w1_translation_real`, `rescaleMixing`, `w1_translation_mixing`.
* Kantorovich–Rubinstein duality on `unitInterval`: `w1Dist_eq_iSup_lipschitzWith`,
  `w1Dist_eq_iSup_lipschitzWith_apply_eq_zero`.
* Bobkov–Ledoux functional and `W_1` concentration: `bobkovConstant`, `bobkovConstant_le_half`,
  `bobkovConstant_dirac`, `bobkovConstant_le_add_sqrt_w1`,
  `bobkovConstant_le_add_sqrt_three_mul_sqrt_w1`,
  `integral_sq_w1Dist_empiricalMixingMeasure_le`, `integral_w1Dist_empiricalMixingMeasure_le`,
  `variance_w1Dist_empiricalMixingMeasure_le`.
* Empirical binomial coupling and locality: `abs_integral_mu_sub_le_w1`,
  `abs_integral_mu_sub_le_three_mul_w1`,
  `w1Dist_empiricalBinomialMeasure_empiricalMixingMeasure_le`,
  `integral_sq_w1Dist_empiricalBinomial_empiricalMixing_le`,
  `integral_w1Dist_empiricalBinomial_empiricalMixing_le`,
  `sqrt_variance_w1Dist_empiricalBinomial_le`, `abs_integral_w1Dist_empiricalBinomial_sub_le`.
* Variance–Wasserstein lower bound: `meanPoint`, `w1Dist_dirac_mean_eq`,
  `w1Dist_dirac_mean_le_sqrt_mixingVar`, `w1Dist_dirac_mean_sq_le_mixingVar`,
  `w1DistToSet_pointMassSet_sq_le_mixingVar`, `sq_le_mixingVar_of_le_w1DistToSet_pointMassSet`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### General $L^2$ and Measurability Helpers -/

section L2Helpers

private lemma memLp_of_meas_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hbd : ∀ ω, |f ω| ≤ C)
    (q : ℝ≥0∞) : MemLp f q μ :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)

private lemma integrable_of_meas_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hbd : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)

private lemma ae_zero_of_integral_sq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hu : Integrable (fun ω ↦ u ω ^ 2) μ) (h0 : ∫ ω, u ω ^ 2 ∂μ = 0) :
    u =ᵐ[μ] fun _ ↦ 0 := by
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu).mp h0] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- Cauchy–Schwarz inequality in integral form: for `L^2` functions `u` and `v`,
`∫ u * v ≤ √(∫ u^2) * √(∫ v^2)`. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ ω, u ω * v ω ∂μ ≤
      Real.sqrt (∫ ω, u ω ^ 2 ∂μ) * Real.sqrt (∫ ω, v ω ^ 2 ∂μ) := by
  have hu2 : Integrable (fun ω ↦ u ω ^ 2) μ := hu.integrable_sq
  have hv2 : Integrable (fun ω ↦ v ω ^ 2) μ := hv.integrable_sq
  have huv : Integrable (fun ω ↦ u ω * v ω) μ := hu.integrable_mul hv
  set A := Real.sqrt (∫ ω, u ω ^ 2 ∂μ)
  set B := Real.sqrt (∫ ω, v ω ^ 2 ∂μ)
  have hAsq : A ^ 2 = ∫ ω, u ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hBsq : B ^ 2 = ∫ ω, v ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rcases (Real.sqrt_nonneg (∫ ω, u ω ^ 2 ∂μ)).eq_or_lt with hAe | hAp
  · have hA0 : A = 0 := hAe.symm
    have huae := ae_zero_of_integral_sq_zero hu2 (by rw [← hAsq, hA0]; norm_num)
    have huv0 : (fun ω ↦ u ω * v ω) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [huae] with ω hω; simp [hω]
    rw [integral_congr_ae huv0, integral_zero, hA0, zero_mul]
  rcases (Real.sqrt_nonneg (∫ ω, v ω ^ 2 ∂μ)).eq_or_lt with hBe | hBp
  · have hB0 : B = 0 := hBe.symm
    have hvae := ae_zero_of_integral_sq_zero hv2 (by rw [← hBsq, hB0]; norm_num)
    have huv0 : (fun ω ↦ u ω * v ω) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hvae] with ω hω; simp [hω]
    rw [integral_congr_ae huv0, integral_zero, hB0, mul_zero]
  have hsq : 0 ≤ ∫ ω, (B * u ω - A * v ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun ω ↦ B ^ 2 * u ω ^ 2) μ := hu2.const_mul (B ^ 2)
  have h2 : Integrable (fun ω ↦ 2 * (A * B) * (u ω * v ω)) μ := huv.const_mul (2 * (A * B))
  have h3 : Integrable (fun ω ↦ A ^ 2 * v ω ^ 2) μ := hv2.const_mul (A ^ 2)
  have hexp : ∫ ω, (B * u ω - A * v ω) ^ 2 ∂μ =
      B ^ 2 * (∫ ω, u ω ^ 2 ∂μ) - 2 * (A * B) * (∫ ω, u ω * v ω ∂μ) +
        A ^ 2 * (∫ ω, v ω ^ 2 ∂μ) := by
    have hpt : (fun ω ↦ (B * u ω - A * v ω) ^ 2) = fun ω ↦
        (B ^ 2 * u ω ^ 2 - 2 * (A * B) * (u ω * v ω)) + A ^ 2 * v ω ^ 2 :=
      funext fun _ ↦ by ring
    have h12 : Integrable (fun ω ↦ B ^ 2 * u ω ^ 2 - 2 * (A * B) * (u ω * v ω)) μ := h1.sub h2
    have hadd : ∫ ω, (B ^ 2 * u ω ^ 2 - 2 * (A * B) * (u ω * v ω)) + A ^ 2 * v ω ^ 2 ∂μ =
        ∫ ω, (B ^ 2 * u ω ^ 2 - 2 * (A * B) * (u ω * v ω)) ∂μ + ∫ ω, A ^ 2 * v ω ^ 2 ∂μ :=
      integral_add h12 h3
    have hsub : ∫ ω, (B ^ 2 * u ω ^ 2 - 2 * (A * B) * (u ω * v ω)) ∂μ =
        ∫ ω, B ^ 2 * u ω ^ 2 ∂μ - ∫ ω, 2 * (A * B) * (u ω * v ω) ∂μ :=
      integral_sub h1 h2
    rw [hpt, hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hexp, ← hAsq, ← hBsq] at hsq
  have hAB : 0 < A * B := mul_pos hAp hBp
  nlinarith

/-- Jensen / Cauchy–Schwarz inequality `(∫ f)^2 ≤ ∫ f^2` on a probability space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hcs := integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hf
  have hcs2 := integral_mul_le_sqrt_mul_sqrt (memLp_const (-1 : ℝ)) hf
  simp only [one_mul, neg_mul, one_pow, even_two, Even.neg_pow, integral_const, probReal_univ,
    smul_eq_mul, Real.sqrt_one, integral_neg] at hcs hcs2
  have habs : |∫ ω, f ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := abs_le.mpr ⟨by linarith, hcs⟩
  calc (∫ ω, f ω ∂μ) ^ 2 = |∫ ω, f ω ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (∫ ω, f ω ^ 2 ∂μ)) ^ 2 := by gcongr
    _ = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegative integral square-root bound `∫ f ≤ √(∫ f^2)` on a probability space. -/
theorem integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (hf0 : ∀ ω, 0 ≤ f ω) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (integral_nonneg hf0)]
  exact Real.sqrt_le_sqrt (sq_integral_le_integral_sq hf)

/-- Variance is bounded above by the second moment around any centering constant `c`. -/
theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : MemLp T 2 P) (c : ℝ) :
    variance T P ≤ ∫ x, (T x - c) ^ 2 ∂P := by
  have hsub : MemLp (fun x ↦ T x - c) 2 P := hT.sub (memLp_const c)
  rw [← variance_sub_const hT.aestronglyMeasurable c, variance_eq_sub hsub]
  have hsq : 0 ≤ (∫ x, (T x - c) ∂P) ^ 2 := sq_nonneg _
  simp only [Pi.pow_apply]
  linarith

end L2Helpers

/-! ### Affine Translation and Rescaling (`lemma:w1_translation`) -/

section AffineTranslation

/-- Closed interval `[a, b]` inside `ℝ`. -/
def I_ab (a b : ℝ) : Set ℝ := Set.Icc a b

/-- Unfolding lemma for `I_ab`. -/
theorem I_ab_def (a b : ℝ) : I_ab a b = Set.Icc a b := rfl

/-- Symmetric unit interval `[-1, 1]` inside `ℝ`. -/
def I_symm : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Unfolding lemma for `I_symm`. -/
theorem I_symm_def : I_symm = Set.Icc (-1 : ℝ) 1 := rfl

/-- Affine bijection sending `[-1, 1]` onto `[a, b]`. -/
def rescaleMap (a b u : ℝ) : ℝ := (a + b) / 2 + ((b - a) / 2) * u

/-- Unfolding lemma for `rescaleMap`. -/
theorem rescaleMap_def (a b u : ℝ) :
    rescaleMap a b u = (a + b) / 2 + ((b - a) / 2) * u := rfl

/-- Evaluation lemma for `rescaleMap`. -/
@[simp, grind =]
theorem rescaleMap_apply (a b u : ℝ) :
    rescaleMap a b u = (a + b) / 2 + ((b - a) / 2) * u := rfl

/-- Inverse affine map sending `[a, b]` onto `[-1, 1]` when `a < b`. -/
def invRescaleMap (a b x : ℝ) : ℝ := (2 * x - (a + b)) / (b - a)

/-- Unfolding lemma for `invRescaleMap`. -/
theorem invRescaleMap_def (a b x : ℝ) :
    invRescaleMap a b x = (2 * x - (a + b)) / (b - a) := rfl

/-- Evaluation lemma for `invRescaleMap`. -/
@[simp, grind =]
theorem invRescaleMap_apply (a b x : ℝ) :
    invRescaleMap a b x = (2 * x - (a + b)) / (b - a) := rfl

/-- Continuity of `rescaleMap a b`. -/
theorem continuous_rescaleMap (a b : ℝ) : Continuous (rescaleMap a b) := by
  unfold rescaleMap; fun_prop

/-- Measurability of `rescaleMap a b`. -/
theorem measurable_rescaleMap (a b : ℝ) : Measurable (rescaleMap a b) :=
  (continuous_rescaleMap a b).measurable

/-- Continuity of `invRescaleMap a b`. -/
theorem continuous_invRescaleMap (a b : ℝ) : Continuous (invRescaleMap a b) := by
  unfold invRescaleMap; fun_prop

/-- Measurability of `invRescaleMap a b`. -/
theorem measurable_invRescaleMap (a b : ℝ) : Measurable (invRescaleMap a b) :=
  (continuous_invRescaleMap a b).measurable

/-- `rescaleMap a b` maps `[-1, 1]` into `[a, b]` whenever `a ≤ b`. -/
theorem rescaleMap_mem_I_ab {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ I_symm) :
    rescaleMap a b u ∈ I_ab a b := by
  rw [I_symm_def, Set.mem_Icc] at hu
  rw [I_ab_def, Set.mem_Icc, rescaleMap_apply]
  have hba : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith

/-- Left inverse identity `invRescaleMap a b (rescaleMap a b u) = u` when `a < b`. -/
theorem invRescaleMap_rescaleMap {a b : ℝ} (hab : a < b) (u : ℝ) :
    invRescaleMap a b (rescaleMap a b u) = u := by
  rw [invRescaleMap_apply, rescaleMap_apply]
  field_simp [(sub_pos.mpr hab).ne']; ring

/-- Lipschitz property of `rescaleMap a b` with constant `(b - a) / 2` for `a ≤ b`. -/
theorem lipschitzWith_rescaleMap {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith ⟨(b - a) / 2, by linarith⟩ (rescaleMap a b) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [Real.dist_eq, rescaleMap_apply]
  rw [show (a + b) / 2 + (b - a) / 2 * u - ((a + b) / 2 + (b - a) / 2 * v) =
      ((b - a) / 2) * (u - v) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2)]
  rfl

/-- Lipschitz property of `invRescaleMap a b` with constant `2 / (b - a)` for `a < b`. -/
theorem lipschitzWith_invRescaleMap {a b : ℝ} (hab : a < b) :
    LipschitzWith ⟨2 / (b - a), by positivity [sub_pos.mpr hab]⟩ (invRescaleMap a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, invRescaleMap_apply]
  rw [show (2 * x - (a + b)) / (b - a) - (2 * y - (a + b)) / (b - a) =
      (2 / (b - a)) * (x - y) by ring, abs_mul,
    abs_of_pos (by positivity [sub_pos.mpr hab] : 0 < 2 / (b - a))]
  rfl

/-- Monomials `x ↦ x ^ l` are integrable under any finite measure supported on `[c, d]`. -/
theorem integrable_pow_of_support_Icc {ν : Measure ℝ} [IsFiniteMeasure ν] {c d : ℝ}
    (hν : ν (Set.Icc c d)ᶜ = 0) (l : ℕ) : Integrable (fun x : ℝ ↦ x ^ l) ν := by
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc c d := by rwa [ae_iff]
  refine Integrable.of_bound (continuous_pow l).aestronglyMeasurable ((max |c| |d|) ^ l) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [neg_abs_le c, le_max_left |c| |d|, hx.1],
     by linarith [le_abs_self d, le_max_right |c| |d|, hx.2]⟩) l

/-- Real-line affine translation and rescaling lemma: pushing forward two probability measures
supported on `[-1, 1]` with matching first `k` moments along `rescaleMap a b` (`a < b`) produces
probability measures supported on `[a, b]` with matching first `k` moments and `1`-Wasserstein
distance scaled by `(b - a) / 2`. -/
theorem w1_translation_real {a b : ℝ} (hab : a < b) {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hν₀ : ν₀ I_symmᶜ = 0) (hν₁ : ν₁ I_symmᶜ = 0) {k : ℕ}
    (hmom : ∀ l ≤ k, ∫ x, x ^ l ∂ν₁ = ∫ x, x ^ l ∂ν₀) :
    let μ₀ := ν₀.map (rescaleMap a b)
    let μ₁ := ν₁.map (rescaleMap a b)
    (IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁) ∧
      (μ₀ (I_ab a b)ᶜ = 0 ∧ μ₁ (I_ab a b)ᶜ = 0) ∧
      (∀ l ≤ k, ∫ x, x ^ l ∂μ₁ = ∫ x, x ^ l ∂μ₀) ∧
      (TauCeti.wassersteinEDist 1 μ₁ μ₀).toReal =
        ((b - a) / 2) * (TauCeti.wassersteinEDist 1 ν₁ ν₀).toReal := by
  intro μ₀ μ₁
  have hprob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      IsProbabilityMeasure (ν.map (rescaleMap a b)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rescaleMap a b).aemeasurable).mpr
      inferInstance
  have hsupp (ν : Measure ℝ) (hν : ν I_symmᶜ = 0) :
      (ν.map (rescaleMap a b)) (I_ab a b)ᶜ = 0 := by
    rw [I_ab_def, Measure.map_apply (measurable_rescaleMap a b) measurableSet_Icc.compl]
    exact measure_mono_null (show rescaleMap a b ⁻¹' (Set.Icc a b)ᶜ ⊆ I_symmᶜ from
      fun u hu hmem ↦ hu (rescaleMap_mem_I_ab hab.le hmem)) hν
  have hmom_map : ∀ l ≤ k, ∫ x, x ^ l ∂μ₁ = ∫ x, x ^ l ∂μ₀ := by
    intro l hl
    have hmap (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν I_symmᶜ = 0) :
        ∫ x, x ^ l ∂(ν.map (rescaleMap a b)) =
          ∑ j ∈ Finset.range (l + 1),
            ((l.choose j : ℝ) * ((b - a) / 2) ^ j * ((a + b) / 2) ^ (l - j)) *
              ∫ u, u ^ j ∂ν := by
      rw [integral_map (measurable_rescaleMap a b).aemeasurable
        (continuous_pow l).aestronglyMeasurable]
      have hexp (u : ℝ) : rescaleMap a b u ^ l = ∑ j ∈ Finset.range (l + 1),
          ((l.choose j : ℝ) * ((b - a) / 2) ^ j * ((a + b) / 2) ^ (l - j)) * u ^ j := by
        rw [rescaleMap_apply, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow]; ring
      simp_rw [hexp]
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_pow_of_support_Icc (by simpa [I_symm_def] using hν) j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hmap ν₁ hν₁, hmap ν₀ hν₀]
    exact Finset.sum_congr rfl fun j hj ↦
      by rw [hmom j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hl)]
  have hw1 : (TauCeti.wassersteinEDist 1 μ₁ μ₀).toReal =
      ((b - a) / 2) * (TauCeti.wassersteinEDist 1 ν₁ ν₀).toReal := by
    let K : ℝ≥0 := ⟨(b - a) / 2, by linarith⟩
    let Kinv : ℝ≥0 := ⟨2 / (b - a), by positivity [sub_pos.mpr hab]⟩
    have hKKinv : (K : ℝ≥0∞) * (Kinv : ℝ≥0∞) = 1 := by
      have hnn : K * Kinv = 1 := by
        ext; change ((b - a) / 2) * (2 / (b - a)) = 1; field_simp [(sub_pos.mpr hab).ne']
      exact_mod_cast hnn
    have hle1 : TauCeti.wassersteinEDist 1 μ₁ μ₀ ≤
        (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν₁ ν₀ :=
      TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_rescaleMap a b)
        (lipschitzWith_rescaleMap hab.le) ν₁ ν₀
    have hcomp (ρ : Measure ℝ) : (ρ.map (rescaleMap a b)).map (invRescaleMap a b) = ρ := by
      rw [Measure.map_map (measurable_invRescaleMap a b) (measurable_rescaleMap a b),
        show invRescaleMap a b ∘ rescaleMap a b = id from funext (invRescaleMap_rescaleMap hab),
        Measure.map_id]
    have hle2 : TauCeti.wassersteinEDist 1 ν₁ ν₀ ≤
        (Kinv : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ₁ μ₀ := by
      have h1 := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
        (measurable_invRescaleMap a b) (lipschitzWith_invRescaleMap hab) μ₁ μ₀
      rwa [hcomp ν₁, hcomp ν₀] at h1
    have hge1 : (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν₁ ν₀ ≤
        TauCeti.wassersteinEDist 1 μ₁ μ₀ := calc
      (K : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν₁ ν₀
          ≤ (K : ℝ≥0∞) * ((Kinv : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ₁ μ₀) := by gcongr
        _ = ((K : ℝ≥0∞) * (Kinv : ℝ≥0∞)) * TauCeti.wassersteinEDist 1 μ₁ μ₀ := by ring
        _ = TauCeti.wassersteinEDist 1 μ₁ μ₀ := by rw [hKKinv, one_mul]
    rw [le_antisymm hle1 hge1, ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
  exact ⟨⟨hprob ν₀, hprob ν₁⟩, ⟨hsupp ν₀ hν₀, hsupp ν₁ hν₁⟩, hmom_map, hw1⟩

/-- Affine map from `[-1, 1]` into `[0, 1]` with image inside `[a, b] ⊆ [0, 1]`. -/
def rescaleUnitMap (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (u : Set.Icc (-1 : ℝ) 1) : unitInterval :=
  ⟨rescaleMap a b u,
    ha.trans (rescaleMap_mem_I_ab hab u.2).1,
    (rescaleMap_mem_I_ab hab u.2).2.trans hb⟩

/-- Real coercion lemma for `rescaleUnitMap`. -/
theorem rescaleUnitMap_coe (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (u : Set.Icc (-1 : ℝ) 1) :
    (rescaleUnitMap a b ha hab hb u : ℝ) = rescaleMap a b u := rfl

/-- Measurability of `rescaleUnitMap`. -/
theorem measurable_rescaleUnitMap (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Measurable (rescaleUnitMap a b ha hab hb) :=
  (Continuous.subtype_mk ((continuous_rescaleMap a b).comp continuous_subtype_val) _).measurable

/-- Pushforward of a probability measure on `[-1, 1]` to a `MixingDist` supported on `[a, b]`. -/
def rescaleMixing (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) : MixingDist :=
  ν.map (rescaleUnitMap a b ha hab hb)

/-- Unfolding lemma for `rescaleMixing`. -/
theorem rescaleMixing_def (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
    (rescaleMixing a b ha hab hb ν : Measure unitInterval) =
      (ν : Measure (Set.Icc (-1 : ℝ) 1)).map (rescaleUnitMap a b ha hab hb) :=
  ProbabilityMeasure.toMeasure_map ν

/-- Rescaled mixing distribution version of `w1_translation`: probability measures on `[-1, 1]`
sharing `k` moments map to `MixingDist`s supported on `[a, b] ⊆ [0, 1]` sharing `k` moments with
`W_1` distance scaled by `(b - a) / 2`. -/
theorem w1_translation_mixing {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {ν₀ ν₁ : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)} {k : ℕ}
    (hmom : ∀ l ≤ k,
      ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ^ l ∂(ν₁ : Measure (Set.Icc (-1 : ℝ) 1)) =
        ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ^ l ∂(ν₀ : Measure (Set.Icc (-1 : ℝ) 1))) :
    ∃ π₀ π₁ : MixingDist,
      (∀ᵐ (p : unitInterval) ∂(π₀ : Measure unitInterval), (p : ℝ) ∈ Set.Icc a b) ∧
      (∀ᵐ (p : unitInterval) ∂(π₁ : Measure unitInterval), (p : ℝ) ∈ Set.Icc a b) ∧
      (∀ l ≤ k, unitMoment π₁ l = unitMoment π₀ l) ∧
      w1Dist π₁ π₀ = ((b - a) / 2) *
        (TauCeti.wassersteinEDist 1
          (ν₁ : Measure (Set.Icc (-1 : ℝ) 1))
          (ν₀ : Measure (Set.Icc (-1 : ℝ) 1))).toReal := by
  let ν₀ℝ : Measure ℝ := (ν₀ : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val
  let ν₁ℝ : Measure ℝ := (ν₁ : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val
  have hprob (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
      IsProbabilityMeasure ((ν : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hsuppℝ (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
      ((ν : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val) I_symmᶜ = 0 := by
    rw [I_symm_def, Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hempty : (Subtype.val ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ : Set (Set.Icc (-1 : ℝ) 1)) = ∅ := by
      ext u; simp
    simp [hempty]
  have hmomℝ : ∀ l ≤ k, ∫ x, x ^ l ∂ν₁ℝ = ∫ x, x ^ l ∂ν₀ℝ := by
    intro l hl
    have hm (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
        ∫ x : ℝ, x ^ l ∂((ν : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val) =
          ∫ x : Set.Icc (-1 : ℝ) 1, (x : ℝ) ^ l ∂(ν : Measure (Set.Icc (-1 : ℝ) 1)) :=
      integral_map measurable_subtype_coe.aemeasurable (continuous_pow l).aestronglyMeasurable
    rw [hm ν₁, hm ν₀]; exact hmom l hl
  obtain ⟨_, _, hmom_res, hw_res⟩ :=
    w1_translation_real hab (hsuppℝ ν₀) (hsuppℝ ν₁) hmomℝ
  have hreal_eq (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
      realMeasure (rescaleMixing a b ha hab.le hb ν) =
        ((ν : Measure (Set.Icc (-1 : ℝ) 1)).map Subtype.val).map (rescaleMap a b) := by
    rw [realMeasure_def, rescaleMixing_def,
      Measure.map_map measurable_subtype_coe (measurable_rescaleUnitMap a b ha hab.le hb),
      Measure.map_map (measurable_rescaleMap a b) measurable_subtype_coe]; rfl
  have hae (ν : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)) :
      ∀ᵐ (p : unitInterval) ∂(rescaleMixing a b ha hab.le hb ν : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc a b := by
    rw [rescaleMixing_def]
    exact (ae_map_iff (measurable_rescaleUnitMap a b ha hab.le hb).aemeasurable
      (continuous_subtype_val.measurable measurableSet_Icc)).mpr
      (ae_of_all _ fun u ↦ rescaleMap_mem_I_ab hab.le u.2)
  refine ⟨rescaleMixing a b ha hab.le hb ν₀, rescaleMixing a b ha hab.le hb ν₁,
    hae ν₀, hae ν₁, ?_, ?_⟩
  · intro l hl
    have hu (π : MixingDist) : unitMoment π l = ∫ x : ℝ, x ^ l ∂(realMeasure π) := by
      rw [unitMoment_def, realMeasure_def,
        integral_map measurable_subtype_coe.aemeasurable (continuous_pow l).aestronglyMeasurable]
    rw [hu _, hu _, hreal_eq ν₁, hreal_eq ν₀]; exact hmom_res l hl
  · rw [w1Dist_eq_realMeasure, hreal_eq ν₁, hreal_eq ν₀, hw_res]
    rw [TauCeti.wassersteinEDist_map_eq (p := 1)
      (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1)))
      isometry_subtype_coe _ _]

/-- Kantorovich–Rubinstein duality on `unitInterval`: `w1Dist π₁ π₀` equals the supremum of
`∫ f dπ₁ - ∫ f dπ₀` over `1`-Lipschitz functions `f : unitInterval → ℝ`. -/
theorem w1Dist_eq_iSup_lipschitzWith (π₁ π₀ : MixingDist) :
    w1Dist π₁ π₀ = sSup {r : ℝ | ∃ f : unitInterval → ℝ, LipschitzWith 1 f ∧
      r = ∫ p, f p ∂(π₁ : Measure unitInterval) - ∫ p, f p ∂(π₀ : Measure unitInterval)} := by
  let S : Set ℝ := {r : ℝ | ∃ f : unitInterval → ℝ, LipschitzWith 1 f ∧
    r = ∫ p, f p ∂(π₁ : Measure unitInterval) - ∫ p, f p ∂(π₀ : Measure unitInterval)}
  have hzero_mem : (0 : ℝ) ∈ S :=
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), by simp⟩
  have hbdd : BddAbove S := ⟨w1Dist π₁ π₀, fun _ ⟨f, hf, hr⟩ ↦ by
    rw [hr]; exact (le_abs_self _).trans (abs_integral_sub_integral_le_w1Dist hf)⟩
  refine le_antisymm ?_ (csSup_le ⟨0, hzero_mem⟩ fun _ ⟨f, hf, hr⟩ ↦ by
    rw [hr]; exact (le_abs_self _).trans (abs_integral_sub_integral_le_w1Dist hf))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hw0 : w1Dist π₁ π₀ ≤ ε
  · exact hw0.trans (le_add_of_nonneg_left (le_csSup hbdd hzero_mem))
  push Not at hw0
  have hlt : ENNReal.ofReal (w1Dist π₁ π₀ - ε) <
      TauCeti.wassersteinEDist 1 (π₁ : Measure unitInterval) (π₀ : Measure unitInterval) := by
    rw [← ENNReal.ofReal_toReal (wassersteinEDist_one_mixing_ne_top π₁ π₀), ← w1Dist_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace] at hlt
  obtain ⟨f, hf1, hflt⟩ : ∃ f : unitInterval → ℝ, LipschitzWith 1 f ∧
      ENNReal.ofReal (w1Dist π₁ π₀ - ε) <
        ENNReal.ofReal (∫ p, f p ∂(π₁ : Measure unitInterval) -
          ∫ p, f p ∂(π₀ : Measure unitInterval)) := by
    simpa [lt_iSup_iff] using hlt
  have hrlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr hw0.le)).mp hflt
  linarith [le_csSup hbdd ⟨f, hf1, rfl⟩]

/-- Normalized Kantorovich–Rubinstein duality on `unitInterval`, restricting to `1`-Lipschitz
functions vanishing at a basepoint `p₀ : unitInterval`. -/
theorem w1Dist_eq_iSup_lipschitzWith_apply_eq_zero (π₁ π₀ : MixingDist) (p₀ : unitInterval) :
    w1Dist π₁ π₀ = sSup {r : ℝ | ∃ f : unitInterval → ℝ, LipschitzWith 1 f ∧ f p₀ = 0 ∧
      r = ∫ p, f p ∂(π₁ : Measure unitInterval) - ∫ p, f p ∂(π₀ : Measure unitInterval)} := by
  rw [w1Dist_eq_iSup_lipschitzWith]
  congr 1; ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    let g : unitInterval → ℝ := fun p ↦ f p - f p₀
    have hg : LipschitzWith 1 g := LipschitzWith.of_le_add fun x y ↦ by
      have hxy := hf.le_add_mul x y
      simp only [NNReal.coe_one, one_mul] at hxy
      dsimp only [g]; linarith
    refine ⟨g, hg, sub_self _, ?_⟩
    simp only [g, integral_sub (integrable_continuous_mixing π₁ hf.continuous) (integrable_const _),
      integral_sub (integrable_continuous_mixing π₀ hf.continuous) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    ring
  · rintro ⟨f, hf, _, rfl⟩; exact ⟨f, hf, rfl⟩

end AffineTranslation

/-! ### Bobkov–Ledoux Functional and `1`-Wasserstein Concentration (`lemma:w1_concentration`) -/

section BobkovAndConcentration

/-- Bobkov–Ledoux functional `J(π) = ∫_{0}^{1} √(F_π(x) * (1 - F_π(x))) dx`. -/
def bobkovConstant (π : MixingDist) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.sqrt (muVal (cdf (realMeasure π) x))

/-- Unfolding lemma for `bobkovConstant`. -/
theorem bobkovConstant_def (π : MixingDist) :
    bobkovConstant π = ∫ x in (0 : ℝ)..1, Real.sqrt (muVal (cdf (realMeasure π) x)) := rfl

private lemma sqrt_one_div_four : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

/-- Interval integrability of the Bobkov–Ledoux integrand `x ↦ √(μ(F_π(x)))` on `[0, 1]`. -/
theorem intervalIntegrable_sqrt_muVal_cdf (π : MixingDist) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (muVal (cdf (realMeasure π) x))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (1 / 2) (ae_of_all _ fun x ↦ ?_)
  · exact (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id))).measurable.comp
        (cdf (realMeasure π)).mono.measurable |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← sqrt_one_div_four]
    exact Real.sqrt_le_sqrt (muVal_le_quarter _)

/-- Nonnegativity of `bobkovConstant`. -/
theorem bobkovConstant_nonneg (π : MixingDist) : 0 ≤ bobkovConstant π := by
  rw [bobkovConstant_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _

/-- Uniform upper bound `bobkovConstant π ≤ 1 / 2`. -/
theorem bobkovConstant_le_half (π : MixingDist) : bobkovConstant π ≤ 1 / 2 := by
  rw [bobkovConstant_def]
  calc ∫ x in (0 : ℝ)..1, Real.sqrt (muVal (cdf (realMeasure π) x))
      ≤ ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_sqrt_muVal_cdf π) intervalIntegrable_const fun x _ ↦ ?_
        rw [← sqrt_one_div_four]; exact Real.sqrt_le_sqrt (muVal_le_quarter _)
    _ = 1 / 2 := by simp

/-- Bobkov–Ledoux functional vanishes on point masses (`bobkovConstant (diracMixing p₀) = 0`). -/
@[simp]
theorem bobkovConstant_dirac (p₀ : unitInterval) :
    bobkovConstant (diracMixing p₀) = 0 := by
  rw [bobkovConstant_def]
  have hzero : ∀ x : ℝ, Real.sqrt (muVal (cdf (realMeasure (diracMixing p₀)) x)) = 0 := by
    intro x
    rw [realMeasure_dirac, cdf_eq_real, Measure.real]
    by_cases hx : (p₀ : ℝ) ≤ x <;> simp [Measure.dirac_apply' _ measurableSet_Iic, hx]
  simp_rw [hzero]; simp

/-- `muVal` is `1`-Lipschitz on `[0, 1]`. -/
theorem abs_muVal_sub_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |muVal u - muVal v| ≤ |u - v| := by
  rw [show muVal u - muVal v = (u - v) * (1 - u - v) by simp only [muVal_apply]; ring, abs_mul]
  have h1 : |1 - u - v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |u - v| * |1 - u - v| ≤ |u - v| * 1 := by gcongr
    _ = |u - v| := mul_one _

/-- Square-root Hölder inequality `|√a - √b| ≤ √|a - b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  refine Real.sqrt_le_sqrt ?_
  wlog hab : b ≤ a
  · have hba := le_of_not_ge hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba), sub_sq]
    have h1 := this hb ha hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), sub_sq] at h1
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have h0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
  calc (Real.sqrt a - Real.sqrt b) ^ 2
      ≤ (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by nlinarith
    _ = (Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2 := by ring
    _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Perturbation bound `bobkovConstant π ≤ bobkovConstant π₀ + √(W_1(π, π₀))`. -/
theorem bobkovConstant_le_add_sqrt_w1 (π π₀ : MixingDist) :
    bobkovConstant π ≤ bobkovConstant π₀ + Real.sqrt (w1Dist π π₀) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let g : ℝ → ℝ := fun x ↦ Real.sqrt |cdf (realMeasure π) x - cdf (realMeasure π₀) x|
  have hg_meas : Measurable g := Real.continuous_sqrt.measurable.comp
    (continuous_abs.measurable.comp ((cdf (realMeasure π)).mono.measurable.sub
      (cdf (realMeasure π₀)).mono.measurable))
  have hg_mem : MemLp g 2 ν := memLp_of_meas_bd hg_meas (Real.sqrt 2) (fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (abs_le.mpr
      ⟨by linarith [cdf_nonneg (realMeasure π) x, cdf_le_one (realMeasure π₀) x],
       by linarith [cdf_le_one (realMeasure π) x, cdf_nonneg (realMeasure π₀) x]⟩)) 2
  have hpt : ∀ x : ℝ, Real.sqrt (muVal (cdf (realMeasure π) x)) ≤
      Real.sqrt (muVal (cdf (realMeasure π₀) x)) + g x := fun x ↦ by
    have hdiff := (le_abs_self _).trans (abs_sqrt_sub_sqrt_le
      (muVal_nonneg (cdf_nonneg (realMeasure π) x) (cdf_le_one (realMeasure π) x))
      (muVal_nonneg (cdf_nonneg (realMeasure π₀) x) (cdf_le_one (realMeasure π₀) x)))
    have hlip := Real.sqrt_le_sqrt (abs_muVal_sub_le
      (cdf_nonneg (realMeasure π) x) (cdf_le_one (realMeasure π) x)
      (cdf_nonneg (realMeasure π₀) x) (cdf_le_one (realMeasure π₀) x))
    linarith
  have hint_g : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg_mem.integrable one_le_two)
  have hadd : bobkovConstant π ≤ bobkovConstant π₀ + ∫ x in (0 : ℝ)..1, g x := by
    rw [bobkovConstant_def, bobkovConstant_def,
      ← intervalIntegral.integral_add (intervalIntegrable_sqrt_muVal_cdf π₀) hint_g]
    exact intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_sqrt_muVal_cdf π)
      ((intervalIntegrable_sqrt_muVal_cdf π₀).add hint_g) fun x _ ↦ hpt x
  have hcs : ∫ x in (0 : ℝ)..1, g x ≤ Real.sqrt (w1Dist π π₀) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcs0 := integral_le_sqrt_integral_sq hg_mem (fun x ↦ Real.sqrt_nonneg _)
    have hw1 : ∫ x, g x ^ 2 ∂ν = w1Dist π π₀ := by
      have hsq : (fun x : ℝ ↦ g x ^ 2) =
          fun x : ℝ ↦ |cdf (realMeasure π) x - cdf (realMeasure π₀) x| :=
        funext fun x ↦ Real.sq_sqrt (abs_nonneg _)
      rw [hsq, w1Dist_eq_integral_cdf_sub, intervalIntegral.integral_of_le zero_le_one]
    rwa [hw1] at hcs0
  linarith

/-- Perturbation bound `bobkovConstant π ≤ bobkovConstant π₀ + √3 * √(W_1(π, π₀))`. -/
theorem bobkovConstant_le_add_sqrt_three_mul_sqrt_w1 (π π₀ : MixingDist) :
    bobkovConstant π ≤ bobkovConstant π₀ + Real.sqrt 3 * Real.sqrt (w1Dist π π₀) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (w1Dist π π₀) := Real.sqrt_nonneg _
  calc bobkovConstant π
      ≤ bobkovConstant π₀ + 1 * Real.sqrt (w1Dist π π₀) := by
        simpa using bobkovConstant_le_add_sqrt_w1 π π₀
    _ ≤ bobkovConstant π₀ + Real.sqrt 3 * Real.sqrt (w1Dist π π₀) := by gcongr

/-- Closed form for the empirical CDF of `empiricalMixingMeasure p`. -/
theorem cdf_realMeasure_empiricalMixingMeasure {n : ℕ} [NeZero n]
    (p : Fin n → unitInterval) (s : ℝ) :
    cdf (realMeasure (empiricalMixingMeasure p)) s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if (p i : ℝ) ≤ s then (1 : ℝ) else 0 := by
  rw [cdf_eq_real, Measure.real, realMeasure_def, empiricalMixingMeasure_def,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic,
    TauCeti.Probability.empiricalMeasureOfFintype_apply (measurable_subtype_coe measurableSet_Iic),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ ↦ by by_cases hi : (p i : ℝ) ≤ s <;> simp [Set.indicator, hi])]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (p i : ℝ) ≤ s <;> simp [Set.indicator, hi]

/-- Empirical Wasserstein distance bound `W_1(π̃(q), π̃(p)) ≤ n⁻¹ ∑ |q_i - p_i|`. -/
theorem w1Dist_empiricalMixingMeasure_le_sum {n : ℕ} [NeZero n]
    (q p : Fin n → unitInterval) :
    w1Dist (empiricalMixingMeasure q) (empiricalMixingMeasure p) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, |(q i : ℝ) - (p i : ℝ)| := by
  rw [w1Dist_eq_iSup_lipschitzWith]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  have hint (r : Fin n → unitInterval) :
      ∫ x, f x ∂(empiricalMixingMeasure r : Measure unitInterval) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, f (r i) := by
    rw [empiricalMixingMeasure_def,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hf.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  rw [hint q, hint p, ← mul_sub, ← Finset.sum_sub_distrib]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (f (q i) - f (p i))
      ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (f (q i) - f (p i))| := le_abs_self _
    _ = (n : ℝ)⁻¹ * |∑ i : Fin n, (f (q i) - f (p i))| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (q i) - f (p i)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(q i : ℝ) - (p i : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
        simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul] using
          hf.dist_le_mul (q i) (p i)

private lemma w1Dist_empiricalMixingMeasure_le_dist {n : ℕ} [NeZero n]
    (a b : Fin n → unitInterval) :
    w1Dist (empiricalMixingMeasure a) (empiricalMixingMeasure b) ≤ dist a b := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc w1Dist (empiricalMixingMeasure a) (empiricalMixingMeasure b)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(a i : ℝ) - (b i : ℝ)| :=
        w1Dist_empiricalMixingMeasure_le_sum a b
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, dist a b := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
        rw [← Real.dist_eq, ← Subtype.dist_eq]; exact dist_le_pi_dist a b i
    _ = dist a b := by simp [hn.ne']

/-- Continuity of `(q, p) ↦ w1Dist (empiricalMixingMeasure q) (empiricalMixingMeasure p)`. -/
theorem continuous_w1Dist_empiricalMixingMeasure_pair {n : ℕ} [NeZero n] :
    Continuous (fun qp : (Fin n → unitInterval) × (Fin n → unitInterval) ↦
      w1Dist (empiricalMixingMeasure qp.1) (empiricalMixingMeasure qp.2)) := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ ↦ ?_)
  rw [Real.dist_eq, NNReal.coe_two]
  have h1 := w1Dist_triangle (empiricalMixingMeasure q₁) (empiricalMixingMeasure q₂)
    (empiricalMixingMeasure p₁)
  have h2 := w1Dist_triangle (empiricalMixingMeasure q₂) (empiricalMixingMeasure p₂)
    (empiricalMixingMeasure p₁)
  have h3 := w1Dist_triangle (empiricalMixingMeasure q₂) (empiricalMixingMeasure q₁)
    (empiricalMixingMeasure p₂)
  have h4 := w1Dist_triangle (empiricalMixingMeasure q₁) (empiricalMixingMeasure p₁)
    (empiricalMixingMeasure p₂)
  rw [w1Dist_comm (empiricalMixingMeasure p₂) (empiricalMixingMeasure p₁)] at h2
  rw [w1Dist_comm (empiricalMixingMeasure q₂) (empiricalMixingMeasure q₁)] at h3
  have htri : |w1Dist (empiricalMixingMeasure q₁) (empiricalMixingMeasure p₁) -
      w1Dist (empiricalMixingMeasure q₂) (empiricalMixingMeasure p₂)| ≤
      w1Dist (empiricalMixingMeasure q₁) (empiricalMixingMeasure q₂) +
        w1Dist (empiricalMixingMeasure p₁) (empiricalMixingMeasure p₂) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |w1Dist (empiricalMixingMeasure q₁) (empiricalMixingMeasure p₁) -
        w1Dist (empiricalMixingMeasure q₂) (empiricalMixingMeasure p₂)|
      ≤ w1Dist (empiricalMixingMeasure q₁) (empiricalMixingMeasure q₂) +
        w1Dist (empiricalMixingMeasure p₁) (empiricalMixingMeasure p₂) := htri
    _ ≤ dist q₁ q₂ + dist p₁ p₂ :=
        add_le_add (w1Dist_empiricalMixingMeasure_le_dist q₁ q₂)
          (w1Dist_empiricalMixingMeasure_le_dist p₁ p₂)
    _ ≤ dist (q₁, p₁) (q₂, p₂) + dist (q₁, p₁) (q₂, p₂) :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 * dist (q₁, p₁) (q₂, p₂) := by ring

/-- Continuity of `p ↦ w1Dist (empiricalMixingMeasure p) π`. -/
theorem continuous_w1Dist_empiricalMixingMeasure {n : ℕ} [NeZero n] (π : MixingDist) :
    Continuous (fun p : Fin n → unitInterval ↦ w1Dist (empiricalMixingMeasure p) π) := by
  refine Metric.continuous_iff.mpr fun p₀ ε hε ↦ ⟨ε, hε, fun {p} hp ↦ ?_⟩
  have h1 := w1Dist_triangle (empiricalMixingMeasure p) (empiricalMixingMeasure p₀) π
  have h2 := w1Dist_triangle (empiricalMixingMeasure p₀) (empiricalMixingMeasure p) π
  rw [w1Dist_comm (empiricalMixingMeasure p₀) (empiricalMixingMeasure p)] at h2
  have htri : |w1Dist (empiricalMixingMeasure p) π - w1Dist (empiricalMixingMeasure p₀) π| ≤
      w1Dist (empiricalMixingMeasure p) (empiricalMixingMeasure p₀) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  change |w1Dist (empiricalMixingMeasure p) π - w1Dist (empiricalMixingMeasure p₀) π| < ε
  exact htri.trans_lt ((w1Dist_empiricalMixingMeasure_le_dist p p₀).trans_lt hp)

/-- Measurability of `p ↦ w1Dist (empiricalMixingMeasure p) π`. -/
theorem measurable_w1Dist_empiricalMixingMeasure {n : ℕ} [NeZero n] (π : MixingDist) :
    Measurable (fun p : Fin n → unitInterval ↦ w1Dist (empiricalMixingMeasure p) π) :=
  (continuous_w1Dist_empiricalMixingMeasure π).measurable

/-- `L^q` membership of `p ↦ w1Dist (empiricalMixingMeasure p) π` under any finite measure. -/
theorem memLp_w1Dist_empiricalMixingMeasure {n : ℕ} [NeZero n] (π : MixingDist)
    (μ : Measure (Fin n → unitInterval)) [IsFiniteMeasure μ] (q : ℝ≥0∞) :
    MemLp (fun p ↦ w1Dist (empiricalMixingMeasure p) π) q μ :=
  memLp_of_meas_bd (measurable_w1Dist_empiricalMixingMeasure π) 1
    (fun p ↦ by rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) q

private lemma integral_indicator_unit_eq_cdf (π : MixingDist) (s : ℝ) :
    ∫ q : unitInterval, (if (q : ℝ) ≤ s then (1 : ℝ) else 0) ∂(π : Measure unitInterval) =
      cdf (realMeasure π) s := by
  have hind : (fun q : unitInterval ↦ if (q : ℝ) ≤ s then (1 : ℝ) else 0) =
      (Subtype.val ⁻¹' Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) := by
    ext q; by_cases hq : (q : ℝ) ≤ s <;> simp [hq]
  rw [hind, integral_indicator (measurable_subtype_coe measurableSet_Iic),
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    ← Measure.map_apply measurable_subtype_coe measurableSet_Iic, ← realMeasure_def,
    ← Measure.real_def, ← cdf_eq_real]

private lemma l2_integral_Ioc_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_bd : ∀ ω s, 0 ≤ g ω s ∧ g ω s ≤ 1) (B : ℝ → ℝ)
    (hB_int : IntegrableOn B (Set.Ioc 0 1)) (hB0 : ∀ s, 0 ≤ B s)
    (hvar : ∀ s : ℝ, ∫ ω, g ω s ^ 2 ∂μ ≤ B s ^ 2) :
    ∫ ω, (∫ s in (0 : ℝ)..1, g ω s) ^ 2 ∂μ ≤ (∫ s in (0 : ℝ)..1, B s) ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hsq_eq (ω : Ω) : (∫ s in (0 : ℝ)..1, g ω s) ^ 2 =
      ∫ st : ℝ × ℝ, g ω st.1 * g ω st.2 ∂(ν.prod ν) := by
    rw [intervalIntegral.integral_of_le zero_le_one, sq]
    exact (integral_prod_mul (μ := ν) (ν := ν) (g ω) (g ω)).symm
  have hint : Integrable (fun wst : Ω × (ℝ × ℝ) ↦ g wst.1 wst.2.1 * g wst.1 wst.2.2)
      (μ.prod (ν.prod ν)) :=
    integrable_of_meas_bd ((hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp
      measurable_snd))).mul (hg_meas.comp (measurable_fst.prodMk (measurable_snd.comp
      measurable_snd)))) 1 fun ⟨ω, s, t⟩ ↦ by
        rw [abs_of_nonneg (mul_nonneg (hg_bd ω s).1 (hg_bd ω t).1)]
        exact (mul_le_of_le_one_left (hg_bd ω t).1 (hg_bd ω s).2).trans (hg_bd ω t).2
  have hslice_mem (s : ℝ) : MemLp (fun ω ↦ g ω s) 2 μ :=
    memLp_of_meas_bd (hg_meas.comp (measurable_id.prodMk measurable_const)) 1
      (fun ω ↦ by
        dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
        rw [abs_of_nonneg (hg_bd ω s).1]; exact (hg_bd ω s).2) 2
  have hcs (st : ℝ × ℝ) : ∫ ω, g ω st.1 * g ω st.2 ∂μ ≤ B st.1 * B st.2 := by
    calc ∫ ω, g ω st.1 * g ω st.2 ∂μ
        ≤ Real.sqrt (∫ ω, g ω st.1 ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω st.2 ^ 2 ∂μ) :=
          integral_mul_le_sqrt_mul_sqrt (hslice_mem st.1) (hslice_mem st.2)
      _ ≤ Real.sqrt (B st.1 ^ 2) * Real.sqrt (B st.2 ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hvar st.1)) (Real.sqrt_le_sqrt (hvar st.2))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B st.1 * B st.2 := by rw [Real.sqrt_sq (hB0 st.1), Real.sqrt_sq (hB0 st.2)]
  calc ∫ ω, (∫ s in (0 : ℝ)..1, g ω s) ^ 2 ∂μ
      = ∫ ω, (∫ st : ℝ × ℝ, g ω st.1 * g ω st.2 ∂(ν.prod ν)) ∂μ := by simp_rw [hsq_eq]
    _ = ∫ st : ℝ × ℝ, (∫ ω, g ω st.1 * g ω st.2 ∂μ) ∂(ν.prod ν) :=
        integral_integral_swap (f := fun ω (st : ℝ × ℝ) ↦ g ω st.1 * g ω st.2) hint
    _ ≤ ∫ st : ℝ × ℝ, B st.1 * B st.2 ∂(ν.prod ν) :=
        integral_mono hint.integral_prod_right (hB_int.mul_prod hB_int) hcs
    _ = (∫ s in (0 : ℝ)..1, B s) ^ 2 := by
        rw [integral_prod_mul, ← sq, intervalIntegral.integral_of_le zero_le_one]

private lemma empiricalCdf_sub_sq_integral {n : ℕ} [NeZero n] (π : MixingDist) (s : ℝ) :
    ∫ p : Fin n → unitInterval,
        |cdf (realMeasure (empiricalMixingMeasure p)) s - cdf (realMeasure π) s| ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) =
      muVal (cdf (realMeasure π) s) / n := by
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let F := cdf (realMeasure π) s
  let f₀ : unitInterval → ℝ := fun q ↦ (if (q : ℝ) ≤ s then (1 : ℝ) else 0) - F
  have hset : MeasurableSet {q : unitInterval | (q : ℝ) ≤ s} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hf₀_meas : Measurable f₀ :=
    (Measurable.ite hset measurable_const measurable_const).sub measurable_const
  have hind_int : Integrable (fun q : unitInterval ↦ if (q : ℝ) ≤ s then (1 : ℝ) else 0)
      (π : Measure unitInterval) :=
    integrable_of_meas_bd (Measurable.ite hset measurable_const measurable_const) 1
      fun q ↦ by by_cases hq : (q : ℝ) ≤ s <;> simp [hq]
  have hf₀_bd : ∀ q : unitInterval, |f₀ q| ≤ 1 := fun q ↦ by
    have hF0 := cdf_nonneg (realMeasure π) s; have hF1 := cdf_le_one (realMeasure π) s
    by_cases hq : (q : ℝ) ≤ s <;> simp only [f₀, hq, ↓reduceIte] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let Y : Fin n → (Fin n → unitInterval) → ℝ := fun i p ↦ f₀ (p i)
  have hY_meas (i : Fin n) : Measurable (Y i) := hf₀_meas.comp (measurable_pi_apply i)
  have hY_mean (i : Fin n) : ∫ p, Y i p ∂μn = 0 := by
    dsimp only [Y, μn]
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ (π : Measure unitInterval)) (i := i)
        hf₀_meas.aestronglyMeasurable,
      integral_sub hind_int (integrable_const F), integral_indicator_unit_eq_cdf,
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_sq (i : Fin n) : ∫ p, Y i p ^ 2 ∂μn = muVal F := by
    have heq : ∫ p, Y i p ^ 2 ∂μn = ∫ q, f₀ q ^ 2 ∂(π : Measure unitInterval) :=
      integral_comp_eval (μ := fun _ : Fin n ↦ (π : Measure unitInterval)) (i := i)
        (f := fun q ↦ f₀ q ^ 2) (hf₀_meas.pow_const 2).aestronglyMeasurable
    rw [heq]
    simp_rw [show ∀ q : unitInterval,
        f₀ q ^ 2 = (1 - 2 * F) * (if (q : ℝ) ≤ s then (1 : ℝ) else 0) + F ^ 2 from
      fun q ↦ by by_cases hq : (q : ℝ) ≤ s <;> simp [f₀, hq]; ring]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_unit_eq_cdf, integral_const, probReal_univ, one_smul, muVal_apply]; ring
  have hindep := iIndepFun_pi (μ := fun _ : Fin n ↦ (π : Measure unitInterval))
    (X := fun _ ↦ f₀) (fun _ ↦ hf₀_meas.aemeasurable)
  have hY_cross {i j : Fin n} (hij : i ≠ j) : ∫ p, Y i p * Y j p ∂μn = 0 := by
    have h12 : ∫ p, Y i p * Y j p ∂μn = (∫ p, Y i p ∂μn) * (∫ p, Y j p ∂μn) :=
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hindep.indepFun hij)
        (hY_meas i).aestronglyMeasurable (hY_meas j).aestronglyMeasurable
    rw [h12, hY_mean i, zero_mul]
  have hterm_int (i j : Fin n) : Integrable (fun p ↦ Y i p * Y j p) μn :=
    integrable_of_meas_bd ((hY_meas i).mul (hY_meas j)) 1 fun p ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf₀_bd (p i))).trans (hf₀_bd (p j))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpt_sq (p : Fin n → unitInterval) :
      |cdf (realMeasure (empiricalMixingMeasure p)) s - F| ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Y i p * Y j p := by
    have heq : cdf (realMeasure (empiricalMixingMeasure p)) s - F =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i p := by
      rw [cdf_realMeasure_empiricalMixingMeasure]
      simp only [Y, f₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn]
    rw [sq_abs, heq, mul_pow, sq (∑ i : Fin n, Y i p), Finset.sum_mul_sum]
  change ∫ p, |cdf (realMeasure (empiricalMixingMeasure p)) s - F| ^ 2 ∂μn = muVal F / n
  simp_rw [hpt_sq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  have hdiag (i : Fin n) : ∫ p, ∑ j : Fin n, Y i p * Y j p ∂μn = muVal F := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j, Finset.sum_eq_single i]
    · simp_rw [← sq]; exact hY_sq i
    · intro j _ hji; exact hY_cross hji.symm
    · intro hni; exact absurd (Finset.mem_univ i) hni
  simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn]

/-- Second-moment concentration: `E[W_1(π̃, π)^2] ≤ (bobkovConstant π / √n)^2`. -/
theorem integral_sq_w1Dist_empiricalMixingMeasure_le {n : ℕ} [NeZero n] (π : MixingDist) :
    ∫ p, w1Dist (empiricalMixingMeasure p) π ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) ≤
      (bobkovConstant π / Real.sqrt n) ^ 2 := by
  let g : (Fin n → unitInterval) → ℝ → ℝ := fun p s ↦
    |cdf (realMeasure (empiricalMixingMeasure p)) s - cdf (realMeasure π) s|
  have hg_meas : Measurable (Function.uncurry g) := by
    have hsum : Measurable (fun ps : (Fin n → unitInterval) × ℝ ↦
        ∑ i : Fin n, if (ps.1 i : ℝ) ≤ ps.2 then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (isClosed_le (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))
          continuous_snd).measurableSet measurable_const measurable_const
    have heq : Function.uncurry g = fun ps : (Fin n → unitInterval) × ℝ ↦
        |(n : ℝ)⁻¹ * (∑ i : Fin n, if (ps.1 i : ℝ) ≤ ps.2 then (1 : ℝ) else 0) -
          cdf (realMeasure π) ps.2| := by
      ext ⟨p, s⟩; exact congrArg abs (congrArg (· - cdf (realMeasure π) s)
        (cdf_realMeasure_empiricalMixingMeasure p s))
    rw [heq]
    exact continuous_abs.measurable.comp ((measurable_const.mul hsum).sub
      ((cdf (realMeasure π)).mono.measurable.comp measurable_snd))
  have hg_bd (p : Fin n → unitInterval) (s : ℝ) : 0 ≤ g p s ∧ g p s ≤ 1 := by
    have h1 := cdf_nonneg (realMeasure (empiricalMixingMeasure p)) s
    have h2 := cdf_le_one (realMeasure (empiricalMixingMeasure p)) s
    have h3 := cdf_nonneg (realMeasure π) s
    have h4 := cdf_le_one (realMeasure π) s
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  let B : ℝ → ℝ := fun s ↦ (Real.sqrt n)⁻¹ * Real.sqrt (muVal (cdf (realMeasure π) s))
  have hB_int : IntegrableOn B (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_sqrt_muVal_cdf π)).const_mul _
  have hvar (s : ℝ) : ∫ p, g p s ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) ≤ B s ^ 2 := by
    rw [empiricalCdf_sub_sq_integral π s, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt
        (muVal_nonneg (cdf_nonneg (realMeasure π) s) (cdf_le_one (realMeasure π) s)),
      inv_mul_eq_div]
  have hmain := l2_integral_Ioc_sq_le (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval))
    g hg_meas hg_bd B hB_int (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) hvar
  dsimp only [g, B] at hmain
  simp_rw [← w1Dist_eq_integral_cdf_sub] at hmain
  rwa [intervalIntegral.integral_const_mul, ← bobkovConstant_def, inv_mul_eq_div] at hmain

/-- Second-moment concentration in `J(π)^2 / n` form. -/
theorem integral_sq_w1Dist_empiricalMixingMeasure_le_div {n : ℕ} [NeZero n] (π : MixingDist) :
    ∫ p, w1Dist (empiricalMixingMeasure p) π ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) ≤
      bobkovConstant π ^ 2 / n := by
  have h := integral_sq_w1Dist_empiricalMixingMeasure_le (n := n) π
  rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h

/-- First-moment concentration: `E[W_1(π̃, π)] ≤ bobkovConstant π / √n`. -/
theorem integral_w1Dist_empiricalMixingMeasure_le {n : ℕ} [NeZero n] (π : MixingDist) :
    ∫ p, w1Dist (empiricalMixingMeasure p) π
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) ≤
      bobkovConstant π / Real.sqrt n := by
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  have h1 := integral_le_sqrt_integral_sq (memLp_w1Dist_empiricalMixingMeasure π μn 2)
    (fun p ↦ w1Dist_nonneg _ _)
  have h2 := Real.sqrt_le_sqrt (integral_sq_w1Dist_empiricalMixingMeasure_le (n := n) π)
  rw [Real.sqrt_sq (div_nonneg (bobkovConstant_nonneg π) (Real.sqrt_nonneg n))] at h2
  exact h1.trans h2

/-- Variance concentration: `Var[W_1(π̃, π)] ≤ (bobkovConstant π / √n)^2`. -/
theorem variance_w1Dist_empiricalMixingMeasure_le {n : ℕ} [NeZero n] (π : MixingDist) :
    variance (fun p ↦ w1Dist (empiricalMixingMeasure p) π)
        (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) ≤
      (bobkovConstant π / Real.sqrt n) ^ 2 := by
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  have hv := variance_le_integral_sub_sq (memLp_w1Dist_empiricalMixingMeasure π μn 2) 0
  simp only [sub_zero] at hv
  exact hv.trans (integral_sq_w1Dist_empiricalMixingMeasure_le (n := n) π)

end BobkovAndConcentration

/-! ### Empirical Binomial Coupling, Locality, and Variance Lower Bound -/

section EmpiricalBinomialCoupling

/-- On `unitInterval`, `p ↦ muVal p` is `1`-Lipschitz. -/
theorem lipschitzWith_muVal_unit :
    LipschitzWith 1 (fun p : unitInterval ↦ muVal (p : ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul]
  exact abs_muVal_sub_le p.2.1 p.2.2 q.2.1 q.2.2

/-- Tighter `1`-Lipschitz localization bound on `E_π[μ_p]`. -/
theorem abs_integral_mu_sub_le_w1 (π₁ π₀ : MixingDist) :
    |(∫ p : unitInterval, muVal (p : ℝ) ∂(π₁ : Measure unitInterval)) -
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval))| ≤ w1Dist π₁ π₀ :=
  abs_integral_sub_integral_le_w1Dist lipschitzWith_muVal_unit

/-- `3`-Lipschitz localization bound on `E_π[μ_p]`. -/
theorem abs_integral_mu_sub_le_three_mul_w1 (π₁ π₀ : MixingDist) :
    |(∫ p : unitInterval, muVal (p : ℝ) ∂(π₁ : Measure unitInterval)) -
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval))| ≤
      3 * w1Dist π₁ π₀ := by
  linarith [abs_integral_mu_sub_le_w1 π₁ π₀, w1Dist_nonneg π₁ π₀]

/-- Deterministic coupling bound between `empiricalBinomialMeasure t x` and
`empiricalMixingMeasure p`. -/
theorem w1Dist_empiricalBinomialMeasure_empiricalMixingMeasure_le {n : ℕ} [NeZero n]
    (t : ℕ) (x : Fin n → ℕ) (p : Fin n → unitInterval) :
    w1Dist (empiricalBinomialMeasure t x) (empiricalMixingMeasure p) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, |(min 1 ((x i : ℝ) / t)) - (p i : ℝ)| :=
  w1Dist_empiricalMixingMeasure_le_sum
    (fun i ↦ ⟨min 1 ((x i : ℝ) / t), by positivity, min_le_left _ _⟩) p

private lemma sum_binomial_weights_eq_one (t : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (t + 1), (t.choose k : ℝ) * p ^ k * (1 - p) ^ (t - k) = 1 := by
  calc ∑ k ∈ Finset.range (t + 1), (t.choose k : ℝ) * p ^ k * (1 - p) ^ (t - k)
      = ∑ k ∈ Finset.range (t + 1), p ^ k * (1 - p) ^ (t - k) * (t.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (p + (1 - p)) ^ t := (add_pow p (1 - p) t).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

/-- Binomial first-moment identity `∑ k ≤ t, (t.choose k) * p^k * (1 - p)^(t - k) * k = t * p`. -/
theorem sum_choose_mul_pow_mul_nat (t : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic t, (t.choose k : ℝ) * p ^ k * (1 - p) ^ (t - k) * (k : ℝ) =
      (t : ℝ) * p := by
  cases t with
  | zero => rw [← Nat.range_succ_eq_Iic]; simp
  | succ m =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm (j : ℕ) :
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ ((m + 1) - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
      have hchR : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc ((m + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j) * ((j + 1 : ℕ) : ℝ)
          = (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p *
              (p ^ j * (1 - p) ^ (m - j)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
            rw [hchR]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_binomial_weights_eq_one, mul_one]

/-- Binomial second factorial moment identity
`∑ k ≤ t, (t.choose k) * p^k * (1 - p)^(t - k) * k * (k - 1) = t * (t - 1) * p^2`. -/
theorem sum_choose_mul_pow_mul_nat_sub_one (t : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic t,
        (t.choose k : ℝ) * p ^ k * (1 - p) ^ (t - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
      (t : ℝ) * ((t : ℝ) - 1) * p ^ 2 := by
  rcases t with _ | _ | m
  · rw [← Nat.range_succ_eq_Iic]; simp
  · rw [← Nat.range_succ_eq_Iic]; simp [Finset.sum_range_succ]
  · rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, add_zero]
    have hterm (j : ℕ) :
        ((m + 2).choose (j + 1 + 1) : ℝ) * p ^ (j + 1 + 1) * (1 - p) ^ (m + 2 - (j + 1 + 1)) *
            (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1)) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
            ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
      have h1 : (m + 2).choose (j + 2) * (j + 2) = (m + 2) * (m + 1).choose (j + 1) :=
        (Nat.add_one_mul_choose_eq (m + 1) (j + 1)).symm
      have h2 : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j :=
        (Nat.add_one_mul_choose_eq m j).symm
      have hchR : ((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (by calc (m + 2).choose (j + 2) * (j + 2) * (j + 1)
            = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by rw [h1]; ring
          _ = (m + 2) * (m + 1) * m.choose j := by rw [h2]; ring)
      have hsub1 : (((j + 1 + 1 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hexp : m + 2 - (j + 1 + 1) = m - j := by omega
      rw [hsub1, hexp, show p ^ (j + 1 + 1) = p ^ j * p ^ 2 by ring]
      calc ((m + 2).choose (j + 1 + 1) : ℝ) * (p ^ j * p ^ 2) * (1 - p) ^ (m - j) *
            (((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
          = (((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              p ^ 2 * (p ^ j * (1 - p) ^ (m - j)) := by ring
        _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
              ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by rw [hchR]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_binomial_weights_eq_one, mul_one]; push_cast; ring

/-- Exact second moment `E_{X ~ Bin(t, p)}[(min 1 (X / t) - p)^2] = μ_p / t` for `1 ≤ t`. -/
theorem integral_binomial_div_sub_sq {t : ℕ} (ht : 1 ≤ t) (p : unitInterval) :
    ∫ x : ℕ, (min 1 ((x : ℝ) / t) - (p : ℝ)) ^ 2 ∂ProbabilityTheory.binomial t p =
      muVal (p : ℝ) / t := by
  rw [ProbabilityTheory.integral_binomial]
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ k ∈ Finset.Iic t,
      ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k)) •
          (min 1 ((k : ℝ) / t) - (p : ℝ)) ^ 2 =
        (t : ℝ)⁻¹ ^ 2 * ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k) *
            ((k : ℝ) * ((k : ℝ) - 1))) +
        ((1 - 2 * (t : ℝ) * (p : ℝ)) / (t : ℝ) ^ 2) *
          ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k) * (k : ℝ)) +
        (p : ℝ) ^ 2 * ((t.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (t - k)) := by
    intro k hk
    rw [smul_eq_mul, min_eq_right ((div_le_one htpos).mpr (Nat.cast_le.mpr (Finset.mem_Iic.mp hk)))]
    field_simp [htpos.ne']; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_choose_mul_pow_mul_nat_sub_one t p, sum_choose_mul_pow_mul_nat t p,
    ← Nat.range_succ_eq_Iic, sum_binomial_weights_eq_one, muVal_apply]
  field_simp [htpos.ne']; ring

private lemma joint_proj_fst_measurable {n : ℕ} :
    Measurable (fun (z : Fin n → unitInterval × ℕ) (i : Fin n) ↦ (z i).1) :=
  Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)

private lemma joint_proj_snd_measurable {n : ℕ} :
    Measurable (fun (z : Fin n → unitInterval × ℕ) (i : Fin n) ↦ (z i).2) :=
  Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)

/-- Measurability of the joint empirical coupling distance under `binomialJointMeasure`. -/
theorem measurable_w1Dist_empiricalBinomial_empiricalMixing {n : ℕ} [NeZero n] (t : ℕ) :
    Measurable (fun z : Fin n → unitInterval × ℕ ↦
      w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1))) := by
  let clampUnit : ℕ → unitInterval := fun k ↦ ⟨min 1 ((k : ℝ) / t), by positivity, min_le_left _ _⟩
  have hq : Measurable (fun z : Fin n → unitInterval × ℕ ↦ fun i : Fin n ↦ clampUnit (z i).2) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable clampUnit).comp (measurable_snd.comp (measurable_pi_apply i))
  exact (continuous_w1Dist_empiricalMixingMeasure_pair (n := n)).measurable.comp
    (hq.prodMk joint_proj_fst_measurable)

private lemma measurable_clamp_sub_sq (t : ℕ) :
    Measurable (fun w : unitInterval × ℕ ↦ (min 1 ((w.2 : ℝ) / t) - (w.1 : ℝ)) ^ 2) :=
  ((measurable_of_countable (fun k : ℕ ↦ min 1 ((k : ℝ) / t))).comp measurable_snd |>.sub
    (continuous_subtype_val.measurable.comp measurable_fst)).pow_const 2

private lemma abs_clamp_sub_sq_le_one (t : ℕ) (w : unitInterval × ℕ) :
    |(min 1 ((w.2 : ℝ) / t) - (w.1 : ℝ)) ^ 2| ≤ 1 := by
  have h1 : 0 ≤ min 1 ((w.2 : ℝ) / t) := by positivity
  have h2 : min 1 ((w.2 : ℝ) / t) ≤ 1 := min_le_left _ _
  have h3 : 0 ≤ (w.1 : ℝ) := w.1.2.1
  have h4 : (w.1 : ℝ) ≤ 1 := w.1.2.2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma integral_pair_div_sub_sq {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) :
    ∫ w : unitInterval × ℕ, (min 1 ((w.2 : ℝ) / t) - (w.1 : ℝ)) ^ 2 ∂(binomialPairMeasure t π) =
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t := by
  let φ : unitInterval × ℕ → ℝ := fun w ↦ (min 1 ((w.2 : ℝ) / t) - (w.1 : ℝ)) ^ 2
  have hφ_int : Integrable φ (binomialPairMeasure t π) :=
    integrable_of_meas_bd (measurable_clamp_sub_sq t) 1 (abs_clamp_sub_sq_le_one t)
  change ∫ w, φ w ∂(binomialPairMeasure t π) = _
  rw [binomialPairMeasure_def, Measure.integral_compProd hφ_int]
  have hinner : ∀ p : unitInterval, ∫ x : ℕ, φ (p, x) ∂binomialKernel t p = muVal (p : ℝ) / t :=
    fun p ↦ by rw [binomialKernel_apply]; exact integral_binomial_div_sub_sq ht p
  simp_rw [hinner, integral_div]

private lemma integral_eval_binomialJoint {n t : ℕ} (π : MixingDist) (i : Fin n)
    {φ : unitInterval × ℕ → ℝ} (hφ : Measurable φ) :
    ∫ z : Fin n → unitInterval × ℕ, φ (z i) ∂(binomialJointMeasure n t π) =
      ∫ w : unitInterval × ℕ, φ w ∂(binomialPairMeasure t π) := by
  rw [binomialJointMeasure_def]
  exact integral_comp_eval hφ.aestronglyMeasurable

/-- Joint second-moment coupling bound: under `binomialJointMeasure n t π` (`1 ≤ t`, `[NeZero n]`),
`E[W_1(π̂, π̃)^2] ≤ E_π[μ_p] / t`. -/
theorem integral_sq_w1Dist_empiricalBinomial_empiricalMixing_le {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π : MixingDist) :
    ∫ z, w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2 ∂(binomialJointMeasure n t π) ≤
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t := by
  let γ := binomialJointMeasure n t π
  let φ : unitInterval × ℕ → ℝ := fun w ↦ (min 1 ((w.2 : ℝ) / t) - (w.1 : ℝ)) ^ 2
  have hpt : ∀ z : Fin n → unitInterval × ℕ,
      w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) := fun z ↦ by
    have hdet := w1Dist_empiricalBinomialMeasure_empiricalMixingMeasure_le t
      (fun i ↦ (z i).2) (fun i ↦ (z i).1)
    have hsq1 : w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2 ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |min 1 (((z i).2 : ℝ) / t) - ((z i).1 : ℝ)|) ^ 2 := by
      gcongr; exact w1Dist_nonneg _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
      (fun i ↦ |min 1 (((z i).2 : ℝ) / t) - ((z i).1 : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    calc w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
          (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2
        ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, |min 1 (((z i).2 : ℝ) / t) - ((z i).1 : ℝ)|) ^ 2 := hsq1
      _ = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, |min 1 (((z i).2 : ℝ) / t) - ((z i).1 : ℝ)|) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, φ (z i)) := by gcongr
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) := by field_simp [hn.ne']
  have hd_int (i : Fin n) : Integrable (fun z : Fin n → unitInterval × ℕ ↦ φ (z i)) γ :=
    integrable_of_meas_bd ((measurable_clamp_sub_sq t).comp (measurable_pi_apply i)) 1
      (fun z ↦ abs_clamp_sub_sq_le_one t (z i))
  have hint_lhs : Integrable (fun z ↦ w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
      (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2) γ :=
    integrable_of_meas_bd
      ((measurable_w1Dist_empiricalBinomial_empiricalMixing t).pow_const 2) 1 fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (w1Dist_nonneg _ _) (w1Dist_le_one _ _)
  have hterm (i : Fin n) : ∫ z, φ (z i) ∂γ =
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t := by
    dsimp only [γ]
    rw [integral_eval_binomialJoint π i (measurable_clamp_sub_sq t)]
    exact integral_pair_div_sub_sq ht π
  calc ∫ z, w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ^ 2 ∂γ
      ≤ ∫ z, (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i) ∂γ :=
        integral_mono hint_lhs ((integrable_finsetSum Finset.univ fun i _ ↦ hd_int i).const_mul _)
          hpt
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, φ (z i) ∂γ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hd_int i]
    _ = (∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t := by
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn]

/-- Joint first-moment coupling bound: under `binomialJointMeasure n t π` (`1 ≤ t`, `[NeZero n]`),
`E[W_1(π̂, π̃)] ≤ √(E_π[μ_p] / t)`. -/
theorem integral_w1Dist_empiricalBinomial_empiricalMixing_le {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π : MixingDist) :
    ∫ z, w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ∂(binomialJointMeasure n t π) ≤
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) :=
  (integral_le_sqrt_integral_sq (memLp_of_meas_bd
    (measurable_w1Dist_empiricalBinomial_empiricalMixing t) 1 (fun z ↦ by
      rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) 2)
    (fun _ ↦ w1Dist_nonneg _ _)).trans
    (Real.sqrt_le_sqrt (integral_sq_w1Dist_empiricalBinomial_empiricalMixing_le ht π))

/-- Localized joint coupling bound:
`E[W_1(π̂, π̃)] ≤ √(E_{π₀}[μ_p] / t) + √(3 * W_1(π, π₀) / t)`. -/
theorem integral_w1Dist_empiricalBinomial_empiricalMixing_le_local {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π π₀ : MixingDist) :
    ∫ z, w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1)) ∂(binomialJointMeasure n t π) ≤
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
        Real.sqrt (3 * w1Dist π π₀ / t) := by
  have h1 := integral_w1Dist_empiricalBinomial_empiricalMixing_le (n := n) ht π
  have hloc : ∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval) ≤
      ∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval) + 3 * w1Dist π π₀ := by
    linarith [(le_abs_self _).trans (abs_integral_mu_sub_le_three_mul_w1 π π₀)]
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hdiv : (∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t ≤
      (∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t +
        3 * w1Dist π π₀ / t := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hloc ht0.le
  set a := (∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t
  set b := 3 * w1Dist π π₀ / t
  have ha0 : 0 ≤ a := div_nonneg (integral_nonneg fun p ↦ muVal_unit_nonneg p) ht0.le
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) (w1Dist_nonneg π π₀)) ht0.le
  have hsqrt_add : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  exact h1.trans ((Real.sqrt_le_sqrt hdiv).trans hsqrt_add)

/-- Variance of `x ↦ W_1(π̂(x), π₀)` under `iidMarginalMeasure n t π` is bounded by
`E[W_1(π̂(x), π)^2]`. -/
theorem variance_w1Dist_empiricalBinomial_le_integral_sq {n t : ℕ} [NeZero n]
    (π π₀ : MixingDist) :
    variance (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π₀)
        (iidMarginalMeasure n t π) ≤
      ∫ x : Fin n → ℕ, (w1Dist (empiricalBinomialMeasure t x) π) ^ 2
        ∂(iidMarginalMeasure n t π) := by
  let P := iidMarginalMeasure n t π
  let T : (Fin n → ℕ) → ℝ := fun x ↦ w1Dist (empiricalBinomialMeasure t x) π₀
  have hT_mem : MemLp T 2 P := memLp_of_meas_bd (measurable_of_countable T) 1
    (fun x ↦ by rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) 2
  have hv := variance_le_integral_sub_sq hT_mem (w1Dist π π₀)
  have hpt : ∀ x : Fin n → ℕ, (T x - w1Dist π π₀) ^ 2 ≤
      w1Dist (empiricalBinomialMeasure t x) π ^ 2 := fun x ↦ by
    have h1 := w1Dist_triangle (empiricalBinomialMeasure t x) π π₀
    have h2 := w1Dist_triangle π (empiricalBinomialMeasure t x) π₀
    rw [w1Dist_comm π (empiricalBinomialMeasure t x)] at h2
    rw [← sq_abs (T x - w1Dist π π₀)]; gcongr; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint2 : Integrable (fun x ↦ w1Dist (empiricalBinomialMeasure t x) π ^ 2) P :=
    integrable_of_meas_bd (measurable_of_countable
      (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π ^ 2)) 1 fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (w1Dist_nonneg _ _) (w1Dist_le_one _ _)
  exact hv.trans (integral_mono (hT_mem.sub (memLp_const _)).integrable_sq hint2 hpt)

private lemma memLp_joint_coupling {n t : ℕ} [NeZero n] (π : MixingDist) :
    MemLp (fun z : Fin n → unitInterval × ℕ ↦
      w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
        (empiricalMixingMeasure (fun i ↦ (z i).1))) 2 (binomialJointMeasure n t π) :=
  memLp_of_meas_bd (measurable_w1Dist_empiricalBinomial_empiricalMixing t) 1
    (fun z ↦ by rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) 2

private lemma memLp_joint_mixing {n t : ℕ} [NeZero n] (π : MixingDist) :
    MemLp (fun z : Fin n → unitInterval × ℕ ↦
      w1Dist (empiricalMixingMeasure (fun i ↦ (z i).1)) π) 2 (binomialJointMeasure n t π) :=
  memLp_of_meas_bd ((measurable_w1Dist_empiricalMixingMeasure π).comp joint_proj_fst_measurable) 1
    (fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) 2

private lemma memLp_joint_binomial {n t : ℕ} [NeZero n] (π : MixingDist) :
    MemLp (fun z : Fin n → unitInterval × ℕ ↦
      w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2)) π) 2 (binomialJointMeasure n t π) :=
  memLp_of_meas_bd
    ((measurable_of_countable (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π)).comp
      joint_proj_snd_measurable) 1
    (fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) 2

/-- Second-moment bound `E[W_1(π̂(X), π)^2] ≤ (J(π) / √n + √(E_π[μ_p] / t))^2` under
`iidMarginalMeasure n t π`. -/
theorem integral_sq_w1Dist_empiricalBinomial_le {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π : MixingDist) :
    ∫ x : Fin n → ℕ, (w1Dist (empiricalBinomialMeasure t x) π) ^ 2
        ∂(iidMarginalMeasure n t π) ≤
      (bobkovConstant π / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t)) ^ 2 := by
  let γ := binomialJointMeasure n t π
  let A : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
      (empiricalMixingMeasure (fun i ↦ (z i).1))
  let B : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalMixingMeasure (fun i ↦ (z i).1)) π
  let C : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2)) π
  have hA_mem : MemLp A 2 γ := memLp_joint_coupling π
  have hB_mem : MemLp B 2 γ := memLp_joint_mixing π
  have hC_mem : MemLp C 2 γ := memLp_joint_binomial π
  have hC_map : ∫ x : Fin n → ℕ, (w1Dist (empiricalBinomialMeasure t x) π) ^ 2
      ∂(iidMarginalMeasure n t π) = ∫ z, C z ^ 2 ∂γ := by
    rw [← binomialJointMeasure_map_snd n t π,
      integral_map joint_proj_snd_measurable.aemeasurable
        (measurable_of_countable
          (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π ^ 2)).aestronglyMeasurable]
  have hB_map : ∫ z, B z ^ 2 ∂γ =
      ∫ p : Fin n → unitInterval, w1Dist (empiricalMixingMeasure p) π ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) := by
    rw [← binomialJointMeasure_map_fst n t π,
      integral_map joint_proj_fst_measurable.aemeasurable
        ((measurable_w1Dist_empiricalMixingMeasure π).pow_const 2).aestronglyMeasurable]
  have hsB : Real.sqrt (∫ z, B z ^ 2 ∂γ) ≤ bobkovConstant π / Real.sqrt n := by
    rw [hB_map, ← Real.sqrt_sq (div_nonneg (bobkovConstant_nonneg π) (Real.sqrt_nonneg n))]
    exact Real.sqrt_le_sqrt (integral_sq_w1Dist_empiricalMixingMeasure_le π)
  have hsA : Real.sqrt (∫ z, A z ^ 2 ∂γ) ≤
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) :=
    Real.sqrt_le_sqrt (integral_sq_w1Dist_empiricalBinomial_empiricalMixing_le ht π)
  have hC_le : ∀ z, C z ^ 2 ≤ A z ^ 2 + 2 * (A z * B z) + B z ^ 2 := fun z ↦ by
    have htri : C z ≤ A z + B z := w1Dist_triangle _ _ _
    have hsq : C z ^ 2 ≤ (A z + B z) ^ 2 := by gcongr; exact w1Dist_nonneg _ _
    linarith
  have hAB : Integrable (fun z ↦ 2 * (A z * B z)) γ :=
    (hA_mem.integrable_mul hB_mem).const_mul 2
  have hAB2 : Integrable (fun z ↦ A z ^ 2 + 2 * (A z * B z)) γ := hA_mem.integrable_sq.add hAB
  rw [hC_map]
  calc ∫ z, C z ^ 2 ∂γ
      ≤ ∫ z, (A z ^ 2 + 2 * (A z * B z) + B z ^ 2) ∂γ :=
        integral_mono hC_mem.integrable_sq (hAB2.add hB_mem.integrable_sq) hC_le
    _ = (∫ z, A z ^ 2 ∂γ) + 2 * (∫ z, A z * B z ∂γ) + (∫ z, B z ^ 2 ∂γ) := by
        have ha1 : ∫ z, (A z ^ 2 + 2 * (A z * B z)) + B z ^ 2 ∂γ =
            ∫ z, (A z ^ 2 + 2 * (A z * B z)) ∂γ + ∫ z, B z ^ 2 ∂γ :=
          integral_add hAB2 hB_mem.integrable_sq
        have ha2 : ∫ z, A z ^ 2 + 2 * (A z * B z) ∂γ =
            ∫ z, A z ^ 2 ∂γ + ∫ z, 2 * (A z * B z) ∂γ :=
          integral_add hA_mem.integrable_sq hAB
        rw [ha1, ha2, integral_const_mul]
    _ ≤ (Real.sqrt (∫ z, A z ^ 2 ∂γ) + Real.sqrt (∫ z, B z ^ 2 ∂γ)) ^ 2 := by
        have hsqA := Real.sq_sqrt (integral_nonneg (μ := γ) fun z ↦ sq_nonneg (A z))
        have hsqB := Real.sq_sqrt (integral_nonneg (μ := γ) fun z ↦ sq_nonneg (B z))
        have hcs := integral_mul_le_sqrt_mul_sqrt hA_mem hB_mem
        rw [add_sq, hsqA, hsqB]
        linarith
    _ ≤ (bobkovConstant π / Real.sqrt n +
          Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t)) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by linarith [hsA, hsB]) 2

/-- Standard deviation bound `√(Var(W_1(π̂, π₀))) ≤ J(π) / √n + √(E_π[μ_p] / t)`. -/
theorem sqrt_variance_w1Dist_empiricalBinomial_le {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π π₀ : MixingDist) :
    Real.sqrt (variance (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π₀)
        (iidMarginalMeasure n t π)) ≤
      bobkovConstant π / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) := by
  have h1 := Real.sqrt_le_sqrt
    ((variance_w1Dist_empiricalBinomial_le_integral_sq (n := n) (t := t) π π₀).trans
      (integral_sq_w1Dist_empiricalBinomial_le ht π))
  have hnn : 0 ≤ bobkovConstant π / Real.sqrt n +
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) :=
    add_nonneg (div_nonneg (bobkovConstant_nonneg π) (Real.sqrt_nonneg n)) (Real.sqrt_nonneg _)
  rwa [Real.sqrt_sq hnn] at h1

/-- Expectation bias bound `|E[W_1(π̂, π₀)] - W_1(π, π₀)| ≤ J(π) / √n + √(E_π[μ_p] / t)`. -/
theorem abs_integral_w1Dist_empiricalBinomial_sub_le {n t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (π π₀ : MixingDist) :
    |∫ x : Fin n → ℕ, w1Dist (empiricalBinomialMeasure t x) π₀ ∂(iidMarginalMeasure n t π) -
        w1Dist π π₀| ≤
      bobkovConstant π / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) := by
  let P := iidMarginalMeasure n t π
  let γ := binomialJointMeasure n t π
  have hint : Integrable (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π₀) P :=
    integrable_of_meas_bd (measurable_of_countable
      (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π₀)) 1
      fun x ↦ by rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _
  have hsub : ∫ x, w1Dist (empiricalBinomialMeasure t x) π₀ ∂P - w1Dist π π₀ =
      ∫ x, (w1Dist (empiricalBinomialMeasure t x) π₀ - w1Dist π π₀) ∂P := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have habs_int : |∫ x, (w1Dist (empiricalBinomialMeasure t x) π₀ - w1Dist π π₀) ∂P| ≤
      ∫ x, w1Dist (empiricalBinomialMeasure t x) π ∂P := by
    refine abs_integral_le_integral_abs.trans (integral_mono (hint.sub (integrable_const _)).abs
      (integrable_of_meas_bd (measurable_of_countable
        (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π)) 1 fun x ↦ by
        rw [abs_of_nonneg (w1Dist_nonneg _ _)]; exact w1Dist_le_one _ _) fun x ↦ ?_)
    have h1 := w1Dist_triangle (empiricalBinomialMeasure t x) π π₀
    have h2 := w1Dist_triangle π (empiricalBinomialMeasure t x) π₀
    rw [w1Dist_comm π (empiricalBinomialMeasure t x)] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let A : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2))
      (empiricalMixingMeasure (fun i ↦ (z i).1))
  let B : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalMixingMeasure (fun i ↦ (z i).1)) π
  let C : (Fin n → unitInterval × ℕ) → ℝ := fun z ↦
    w1Dist (empiricalBinomialMeasure t (fun i ↦ (z i).2)) π
  have hA_int : Integrable A γ := (memLp_joint_coupling π).integrable one_le_two
  have hB_int : Integrable B γ := (memLp_joint_mixing π).integrable one_le_two
  have hC_int : Integrable C γ := (memLp_joint_binomial π).integrable one_le_two
  have hC_map : ∫ x, w1Dist (empiricalBinomialMeasure t x) π ∂P = ∫ z, C z ∂γ := by
    dsimp only [P, γ, C]
    rw [← binomialJointMeasure_map_snd n t π,
      integral_map joint_proj_snd_measurable.aemeasurable
        (measurable_of_countable
          (fun x : Fin n → ℕ ↦ w1Dist (empiricalBinomialMeasure t x) π)).aestronglyMeasurable]
  have hB_map : ∫ z, B z ∂γ =
      ∫ p : Fin n → unitInterval, w1Dist (empiricalMixingMeasure p) π
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) := by
    dsimp only [γ, B]
    rw [← binomialJointMeasure_map_fst n t π,
      integral_map joint_proj_fst_measurable.aemeasurable
        (measurable_w1Dist_empiricalMixingMeasure π).aestronglyMeasurable]
  rw [hsub]
  calc |∫ x, (w1Dist (empiricalBinomialMeasure t x) π₀ - w1Dist π π₀) ∂P|
      ≤ ∫ x, w1Dist (empiricalBinomialMeasure t x) π ∂P := habs_int
    _ = ∫ z, C z ∂γ := hC_map
    _ ≤ ∫ z, (A z + B z) ∂γ :=
        integral_mono hC_int (hA_int.add hB_int) fun z ↦ w1Dist_triangle _ _ _
    _ = (∫ z, A z ∂γ) + (∫ z, B z ∂γ) := integral_add hA_int hB_int
    _ ≤ Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) +
          bobkovConstant π / Real.sqrt n := by
        gcongr
        · exact integral_w1Dist_empiricalBinomial_empiricalMixing_le ht π
        · rw [hB_map]; exact integral_w1Dist_empiricalMixingMeasure_le π
    _ = bobkovConstant π / Real.sqrt n +
          Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)) / t) :=
        add_comm _ _

/-! ### Variance–Wasserstein Lower Bound (`V(π) ≥ W_1(π, S)^2`) -/

/-- Mean parameter `m_1(π) ∈ [0, 1]` as an element of `unitInterval`. -/
def meanPoint (π : MixingDist) : unitInterval :=
  ⟨unitMoment π 1, unitMoment_nonneg π 1, unitMoment_le_one π 1⟩

/-- Unfolding lemma for `meanPoint`. -/
theorem meanPoint_def (π : MixingDist) :
    meanPoint π = ⟨unitMoment π 1, unitMoment_nonneg π 1, unitMoment_le_one π 1⟩ := rfl

/-- Real coercion of `meanPoint π` equals `unitMoment π 1`. -/
@[simp, grind =]
theorem meanPoint_coe (π : MixingDist) : (meanPoint π : ℝ) = unitMoment π 1 := rfl

/-- `W_1(π, δ_{m_1(π)}) = ∫ |p - m_1(π)| dπ`. -/
theorem w1Dist_dirac_mean_eq (π : MixingDist) :
    w1Dist π (diracMixing (meanPoint π)) =
      ∫ p : unitInterval, |(p : ℝ) - unitMoment π 1| ∂(π : Measure unitInterval) := by
  refine le_antisymm ?_ ?_
  · rw [w1Dist_eq_iSup_lipschitzWith]
    refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [diracMixing_coe, integral_dirac]
    have hint1 : Integrable f (π : Measure unitInterval) :=
      integrable_continuous_mixing π hf.continuous
    have hint2 : Integrable (fun p : unitInterval ↦ |(p : ℝ) - unitMoment π 1|)
        (π : Measure unitInterval) :=
      integrable_continuous_mixing π
        (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
    calc ∫ p, f p ∂(π : Measure unitInterval) - f (meanPoint π)
        = ∫ p, (f p - f (meanPoint π)) ∂(π : Measure unitInterval) := by
          rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ p, |f p - f (meanPoint π)| ∂(π : Measure unitInterval) :=
          integral_mono (hint1.sub (integrable_const _))
            (hint1.sub (integrable_const _)).abs fun _ ↦ le_abs_self _
      _ ≤ ∫ p, |(p : ℝ) - unitMoment π 1| ∂(π : Measure unitInterval) := by
          refine integral_mono (hint1.sub (integrable_const _)).abs hint2 fun p ↦ ?_
          simpa only [Real.dist_eq, Subtype.dist_eq, meanPoint_coe, NNReal.coe_one, one_mul] using
            hf.dist_le_mul p (meanPoint π)
  · let f : unitInterval → ℝ := fun p ↦ |(p : ℝ) - unitMoment π 1|
    have hf : LipschitzWith 1 f := LipschitzWith.of_le_add fun p q ↦ by
      simp only [f, Subtype.dist_eq, Real.dist_eq]
      have h1 : |(p : ℝ) - unitMoment π 1| - |(q : ℝ) - unitMoment π 1| ≤
          |(p : ℝ) - (q : ℝ)| :=
        (abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
      linarith
    have hdual := abs_integral_sub_integral_le_w1Dist (π₁ := π)
      (π₀ := diracMixing (meanPoint π)) hf
    rw [diracMixing_coe, integral_dirac] at hdual
    simp only [f, meanPoint_coe, sub_self, abs_zero, sub_zero] at hdual
    exact (le_abs_self _).trans hdual

/-- `W_1(π, δ_{m_1(π)}) ≤ √(V(π))`. -/
theorem w1Dist_dirac_mean_le_sqrt_mixingVar (π : MixingDist) :
    w1Dist π (diracMixing (meanPoint π)) ≤ Real.sqrt (mixingVar π) := by
  rw [w1Dist_dirac_mean_eq]
  have hmem : MemLp (fun p : unitInterval ↦ |(p : ℝ) - unitMoment π 1|) 2
      (π : Measure unitInterval) :=
    memLp_continuous_mixing π (continuous_abs.comp (continuous_subtype_val.sub continuous_const)) 2
  have h1 := integral_le_sqrt_integral_sq hmem (fun _ ↦ abs_nonneg _)
  have hsq : ∫ p : unitInterval, |(p : ℝ) - unitMoment π 1| ^ 2 ∂(π : Measure unitInterval) =
      mixingVar π := by
    simp_rw [sq_abs]
    rw [← centeredMoment_def, ← mixingVar_eq_centeredMoment]
  rwa [hsq] at h1

/-- `W_1(π, δ_{m_1(π)})^2 ≤ V(π)`. -/
theorem w1Dist_dirac_mean_sq_le_mixingVar (π : MixingDist) :
    w1Dist π (diracMixing (meanPoint π)) ^ 2 ≤ mixingVar π := by
  have hsq := pow_le_pow_left₀ (w1Dist_nonneg _ _) (w1Dist_dirac_mean_le_sqrt_mixingVar π) 2
  rwa [Real.sq_sqrt (mixingVar_nonneg π)] at hsq

/-- `W_1(π, S)^2 ≤ V(π)` for the point-mass null set `S = pointMassSet`. -/
theorem w1DistToSet_pointMassSet_sq_le_mixingVar (π : MixingDist) :
    w1DistToSet π pointMassSet ^ 2 ≤ mixingVar π := by
  have hnn : 0 ≤ w1DistToSet π pointMassSet :=
    w1DistToSet_nonneg π ⟨diracMixing (meanPoint π), mem_pointMassSet_dirac _⟩
  exact (pow_le_pow_left₀ hnn (w1DistToSet_pointMassSet_le π (meanPoint π)) 2).trans
    (w1Dist_dirac_mean_sq_le_mixingVar π)

/-- Separation implication `ε ≤ W_1(π, S)` (`0 ≤ ε`) implies `ε^2 ≤ V(π)`. -/
theorem sq_le_mixingVar_of_le_w1DistToSet_pointMassSet {π : MixingDist} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ w1DistToSet π pointMassSet) :
    ε ^ 2 ≤ mixingVar π :=
  (pow_le_pow_left₀ hε0 hε 2).trans (w1DistToSet_pointMassSet_sq_le_mixingVar π)

end EmpiricalBinomialCoupling

end

end Papers.arxiv_2504_13977
