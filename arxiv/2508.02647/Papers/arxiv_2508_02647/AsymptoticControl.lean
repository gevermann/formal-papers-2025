module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.MinimumDistance
public import Papers.arxiv_2508_02647.ClassicalMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Cdf.QuantileConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Logistic.Moments

/-!
# Asymptotic Type I Error Control for Discrete `p`-Value Combination Tests

Formalizes asymptotic Type I error control for minimum-distance adjusted `p`-value combination
statistics and moment-matched surrogates in Contador and Wu (`arXiv:2508.02647v1`) under standard
Lean axioms: standardized-normal quantile convergence, Lyapunov bound and non-i.i.d. Lemma 3,
i.i.d. Lemma 2,
Eq. (7a)–(7e), and a two-atom witness.
-/

public section
namespace Papers.arxiv_2508_02647
open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Standardized normal convergence to surrogate quantile levels -/
section StandardizedQuantile
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {W S : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
  {ν_surr : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν_surr n)] {μ_n σ_n t : ℕ → ℝ}
  {t₀ p α : ℝ}

private lemma cdf_std_cont : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- If `W n` tends in law to `N(0, 1)` and `t n → t₀`, then `(P n).real {W n ≤ t n} → Φ(t₀)`. -/
theorem tendsto_prob_le_of_tendstoInDistribution_gaussianReal
    (hW : TendstoInDistribution W atTop Z P P') (hZ : HasLaw Z (gaussianReal 0 1) P')
    (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n ↦ (P n).real {ω | W n ω ≤ t n}) atTop (𝓝 (cdf (gaussianReal 0 1) t₀)) := by
  have hd : Tendsto (fun n ↦ (P n).real {ω | W n ω ≤ t n} - cdf (gaussianReal 0 1) (t n))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ Real.norm_eq_abs _ ▸ le_csSup (bddAbove_range_abs_sub_of_Icc
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) fun x ↦ ⟨cdf_nonneg _ x, cdf_le_one _ x⟩)
      ⟨t n, rfl⟩) ((tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
        hW.forall_aemeasurable hZ).mp hW)
  simpa using hd.add ((cdf_std_cont.tendsto t₀).comp ht)

/-- If `W n` tends in law to `N(0, 1)` and `t n → t₀`, then `(P n).real {W n < t n} → Φ(t₀)`. -/
theorem tendsto_prob_lt_of_tendstoInDistribution_gaussianReal
    (hW : TendstoInDistribution W atTop Z P P') (hZ : HasLaw Z (gaussianReal 0 1) P')
    (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n ↦ (P n).real {ω | W n ω < t n}) atTop (𝓝 (cdf (gaussianReal 0 1) t₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp
    (cdf_std_cont.continuousAt (x := t₀)) (ε / 2) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_prob_le_of_tendstoInDistribution_gaussianReal
    hW hZ ht)) (ε / 2) (by positivity), (Metric.tendsto_nhds.mp
    (tendsto_prob_le_of_tendstoInDistribution_gaussianReal hW hZ
      (ht.sub (tendsto_const_nhds (x := η / 2))))) (ε / 2) (by positivity)] with n hhi hlo
  have hdl : |cdf (gaussianReal 0 1) (t₀ - η / 2) - cdf (gaussianReal 0 1) t₀| < ε / 2 := by
    simpa [Real.dist_eq] using hηc (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hη)]
      exact half_lt_self hη)
  have hm1 : (P n).real {ω | W n ω ≤ t n - η / 2} ≤ (P n).real {ω | W n ω < t n} :=
    measureReal_mono fun _ (h : W n _ ≤ t n - η / 2) ↦ h.trans_lt (sub_lt_self _ (half_pos hη))
  have hm2 : (P n).real {ω | W n ω < t n} ≤ (P n).real {ω | W n ω ≤ t n} :=
    measureReal_mono fun _ (h : W n _ < t n) ↦ h.le
  rw [Real.dist_eq] at hhi hlo ⊢
  exact abs_lt.mpr
    ⟨by linarith [(abs_lt.mp hlo).1, (abs_lt.mp hdl).1], by linarith [(abs_lt.mp hhi).2]⟩

private lemma tendsto_std_q (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hsurr : TendstoInDistribution (fun n (x : ℝ) ↦ (σ_n n)⁻¹ * (x - μ_n n)) atTop Z ν_surr P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (σ_n n)⁻¹ * ((ν_surr n).quantile p - μ_n n)) atTop
      (𝓝 (stdNormalQuantile p)) := by
  have : NullSingletonClass (P'.map Z) :=
    hZ.map_eq.symm ▸ nullSingletonClass_gaussianReal one_ne_zero
  refine (tendsto_genInvCdf_stdNormal_of_tendsto_kolmogorovCdfDist (fun n ↦ isCdf_cdf _)
    (by simpa only [hZ.map_eq] using (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
      hsurr.forall_aemeasurable hZ.aemeasurable).mp hsurr) hp.1 hp.2).congr'
    (hσ.mono fun n hn ↦ ?_)
  rw [genInvCdf_cdf, show (fun x : ℝ ↦ (σ_n n)⁻¹ * (x - μ_n n)) =
      fun x : ℝ ↦ -((σ_n n)⁻¹ * μ_n n) + (σ_n n)⁻¹ * x from funext fun _ ↦ by ring,
    quantile_map_affine_pos (inv_pos.mpr hn) hp.1 hp.2]; ring

/-- If standardized `S n` and `ν_surr n` tend in law to `N(0, 1)`, `(P n).real {S n ≤ q} → p`. -/
theorem tendsto_prob_le_quantile_of_standardized_normal (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hS : TendstoInDistribution (fun n ω ↦ (σ_n n)⁻¹ * (S n ω - μ_n n)) atTop Z P P')
    (hsurr : TendstoInDistribution (fun n (x : ℝ) ↦ (σ_n n)⁻¹ * (x - μ_n n)) atTop Z ν_surr P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | S n ω ≤ (ν_surr n).quantile p}) atTop (𝓝 p) :=
  (cdf_gaussianReal_stdNormalQuantile hp.1 hp.2 ▸
    tendsto_prob_le_of_tendstoInDistribution_gaussianReal hS hZ
      (tendsto_std_q hσ hsurr hZ hp)).congr'
    (hσ.mono fun _ hn ↦ by congr 1; ext; simp [mul_le_mul_iff_right₀ (inv_pos.mpr hn)])

/-- Strict-inequality counterpart of `tendsto_prob_le_quantile_of_standardized_normal`. -/
theorem tendsto_prob_lt_quantile_of_standardized_normal (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hS : TendstoInDistribution (fun n ω ↦ (σ_n n)⁻¹ * (S n ω - μ_n n)) atTop Z P P')
    (hsurr : TendstoInDistribution (fun n (x : ℝ) ↦ (σ_n n)⁻¹ * (x - μ_n n)) atTop Z ν_surr P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | S n ω < (ν_surr n).quantile p}) atTop (𝓝 p) :=
  (cdf_gaussianReal_stdNormalQuantile hp.1 hp.2 ▸
    tendsto_prob_lt_of_tendstoInDistribution_gaussianReal hS hZ
      (tendsto_std_q hσ hsurr hZ hp)).congr'
    (hσ.mono fun _ hn ↦ by congr 1; ext; simp [mul_lt_mul_iff_right₀ (inv_pos.mpr hn)])

private lemma tendsto_prob_compl {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {P' : (n : ℕ) → Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
    {f : (n : ℕ) → Ω' n → ℝ} {A : ℕ → Set ℝ} {α : ℝ} (hf : ∀ᶠ n in atTop, AEMeasurable (f n) (P' n))
    (hAm : ∀ n, MeasurableSet (A n))
    (hlim : Tendsto (fun n ↦ (P' n).real (f n ⁻¹' A n)) atTop (𝓝 (1 - α))) :
    Tendsto (fun n ↦ (P' n).real (f n ⁻¹' (A n)ᶜ)) atTop (𝓝 α) :=
  (show Tendsto (fun n ↦ 1 - (P' n).real (f n ⁻¹' A n)) atTop (𝓝 α) by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim).congr'
    (hf.mono fun n hn ↦ by
      dsimp only
      rw [Set.preimage_compl, measureReal_compl₀ (hn.nullMeasurable (hAm n)), probReal_univ])

private lemma compl_quantile_tendsto (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hS : TendstoInDistribution (fun n ω ↦ (σ_n n)⁻¹ * (S n ω - μ_n n)) atTop Z P P')
    {A : ℕ → Set ℝ} (hAm : ∀ n, MeasurableSet (A n))
    (hlim : Tendsto (fun n ↦ (P n).real (S n ⁻¹' A n)) atTop (𝓝 (1 - α))) :
    Tendsto (fun n ↦ (P n).real (S n ⁻¹' (A n)ᶜ)) atTop (𝓝 α) :=
  tendsto_prob_compl (hσ.mono fun n hn ↦ by
    rw [show S n = fun ω ↦ μ_n n + σ_n n * ((σ_n n)⁻¹ * (S n ω - μ_n n)) from
      funext fun _ ↦ by field_simp [hn.ne']; ring]
    exact aemeasurable_const.add (aemeasurable_const.mul (hS.forall_aemeasurable n))) hAm hlim

/-- Upper-tail exceedance `(P n).real {ω | (ν_surr n).quantile (1 - α) ≤ S n ω} → α`. -/
theorem tendsto_prob_quantile_one_sub_le_of_standardized_normal (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hS : TendstoInDistribution (fun n ω ↦ (σ_n n)⁻¹ * (S n ω - μ_n n)) atTop Z P P')
    (hsurr : TendstoInDistribution (fun n (x : ℝ) ↦ (σ_n n)⁻¹ * (x - μ_n n)) atTop Z ν_surr P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | (ν_surr n).quantile (1 - α) ≤ S n ω}) atTop (𝓝 α) := by
  simpa only [Set.preimage, Set.mem_compl_iff, Set.mem_Iio, not_lt] using
    compl_quantile_tendsto hσ hS (fun _ ↦ measurableSet_Iio)
      (tendsto_prob_lt_quantile_of_standardized_normal hσ hS hsurr hZ
        ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩)

/-- Strict upper-tail exceedance `(P n).real {ω | (ν_surr n).quantile (1 - α) < S n ω} → α`. -/
theorem tendsto_prob_quantile_one_sub_lt_of_standardized_normal (hσ : ∀ᶠ n in atTop, 0 < σ_n n)
    (hS : TendstoInDistribution (fun n ω ↦ (σ_n n)⁻¹ * (S n ω - μ_n n)) atTop Z P P')
    (hsurr : TendstoInDistribution (fun n (x : ℝ) ↦ (σ_n n)⁻¹ * (x - μ_n n)) atTop Z ν_surr P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | (ν_surr n).quantile (1 - α) < S n ω}) atTop (𝓝 α) := by
  simpa only [Set.preimage, Set.mem_compl_iff, Set.mem_Iic, not_le] using
    compl_quantile_tendsto hσ hS (fun _ ↦ measurableSet_Iic)
      (tendsto_prob_le_quantile_of_standardized_normal hσ hS hsurr hZ
        ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩)
end StandardizedQuantile

/-! ### Lyapunov variance bound and Lemma 3 (non-i.i.d. asymptotic control) -/
section LyapunovControl
private lemma memLp_two_of_rpow {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X : Ω₀ → ℝ} {δ m : ℝ} (hδ : 0 < δ)
    (hX : AEStronglyMeasurable X P₀) (hint : Integrable (fun ω ↦ |X ω - m| ^ (2 + δ)) P₀) :
    MemLp (fun ω ↦ X ω - m) 2 P₀ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ X ω - m) P₀ := hX.sub aestronglyMeasurable_const
  refine (memLp_two_iff_integrable_sq hsm).mpr <|
    ((integrable_const (1 : ℝ)).add hint).mono' (hsm.pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hnn : 0 ≤ |X ω - m| ^ (2 + δ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt |X ω - m| 1 with hle | hgt
  · linarith [show (X ω - m) ^ 2 ≤ 1 by rw [← sq_abs]; nlinarith [abs_nonneg (X ω - m)]]
  · linarith [show (X ω - m) ^ 2 ≤ |X ω - m| ^ (2 + δ) by
      rw [← sq_abs, ← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)]

/-- Moment monotonicity on a probability space: `(Var(X)) ^ (1 + δ / 2) ≤ E[|X - E[X]| ^ (2 + δ)]`
for `δ > 0`. -/
theorem variance_rpow_le_integral_abs_sub_rpow {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {X : Ω₀ → ℝ} {δ m : ℝ} (hδ : 0 < δ)
    (hX : AEStronglyMeasurable X P₀) (hint : Integrable (fun ω ↦ |X ω - m| ^ (2 + δ)) P₀)
    (hm : ∫ ω, X ω ∂P₀ = m) :
    (variance X P₀) ^ (1 + δ / 2) ≤ ∫ ω, |X ω - m| ^ (2 + δ) ∂P₀ := by
  have hmem2 := memLp_two_of_rpow hδ hX hint; rw [variance_eq_integral hX.aemeasurable, hm]
  have hpow := ENNReal.rpow_le_rpow (eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun ω ↦ X ω - m)
    zero_lt_two (by linarith : (2 : ℝ) ≤ 2 + δ) P₀ (hX.sub aestronglyMeasurable_const))
    (by positivity : 0 ≤ 2 + δ)
  rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * (2 + δ) = 1 + δ / 2 by ring,
    show (1 / (2 + δ)) * (2 + δ) = 1 by field_simp [(by linarith : 2 + δ ≠ 0)],
    ENNReal.rpow_one] at hpow
  have hl : ∀ {q : ℝ} (g : Ω₀ → ℝ), (∀ ω, 0 ≤ g ω) → Integrable g P₀ →
      (∀ ω, ‖X ω - m‖ₑ ^ q = ENNReal.ofReal (g ω)) →
      (∫⁻ ω, ‖X ω - m‖ₑ ^ q ∂P₀) = ENNReal.ofReal (∫ ω, g ω ∂P₀) := fun _ h0 hi he ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]; exact lintegral_congr he
  rw [hl (fun ω ↦ (X ω - m) ^ 2) (fun _ ↦ sq_nonneg _) hmem2.integrable_sq (fun _ ↦ by
        simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]),
      hl (fun ω ↦ |X ω - m| ^ (2 + δ)) (fun _ ↦ by positivity) hint (fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)] at hpow
  exact hpow

private lemma sum_sub_const_eq {ι Ω₀ : Type*} (s : Finset ι) (c : ℝ) (f : ι → Ω₀ → ℝ)
    (m : ℝ) (ω : Ω₀) : ∑ j ∈ s, c * (f j ω - m) = c * ((∑ j ∈ s, f j ω) - (s.card : ℝ) * m) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

private lemma noniid_clt_aux {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {F : ℕ → ℕ → ℝ} {P : ℕ → Ω → ℝ} {m₀ δ : ℝ}
    (hne : ∃ j₀, F j₀ 1 < 1) (hP : ∀ j, HasLaw (P j) (discretePValueMeasure (F j)) P₀)
    (hindep : iIndepFun P P₀) {Z_map : (ℕ → ℝ) → ℝ → ℝ} {ν : (ℕ → ℝ) → ℝ}
    (hZ_meas : ∀ j, Measurable (Z_map (F j)))
    (hZ_mean : ∀ j, ∫ x, Z_map (F j) x ∂discretePValueMeasure (F j) = m₀)
    (hZ_var : ∀ j, variance (Z_map (F j)) (discretePValueMeasure (F j)) = ν (F j))
    (hν_pos : ∀ j, F j 1 < 1 → 0 < ν (F j)) (hδ : 0 < δ)
    (hint : ∀ j, Integrable (fun ω ↦ |Z_map (F j) (P j ω) - m₀| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |Z_map (F j) (P j ω) - m₀| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, ν (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    let V := fun n ↦ ∑ j ∈ Finset.range n, ν (F j)
    (∀ᶠ n in atTop, 0 < V n) ∧ (∀ᶠ n in atTop, 0 < √(V n)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
          (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Z_map (F j) (P j ω)) - (n : ℝ) * m₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, √(ν (F j)) / √(V n) ≤ ε) := by
  intro V; let Z : ℕ → Ω → ℝ := fun j ω ↦ Z_map (F j) (P j ω)
  have hZ_m : ∀ j, AEStronglyMeasurable (Z j) P₀ :=
    fun j ↦ ((hZ_meas j).aemeasurable.comp_aemeasurable (hP j).aemeasurable).aestronglyMeasurable
  have hZ_mn : ∀ j, ∫ ω, Z j ω ∂P₀ = m₀ := fun j ↦ by
    change ∫ ω, (Z_map (F j) ∘ P j) ω ∂P₀ = m₀
    rw [(hP j).integral_comp (hZ_meas j).aestronglyMeasurable, hZ_mean j]
  have hZ_v : ∀ j, variance (Z j) P₀ = ν (F j) := fun j ↦ by
    change variance (Z_map (F j) ∘ P j) P₀ = ν (F j)
    rw [← variance_map (hZ_meas j).aemeasurable (hP j).aemeasurable, (hP j).map_eq, hZ_var j]
  obtain ⟨j₀, hj₀⟩ := hne; have hν_nn : ∀ j, 0 ≤ ν (F j) := fun j ↦ hZ_v j ▸ variance_nonneg _ _
  have hV : ∀ᶠ n in atTop, 0 < V n := (eventually_gt_atTop j₀).mono fun n hn ↦
    (hν_pos j₀ hj₀).trans_le (Finset.single_le_sum (fun j _ ↦ hν_nn j) (Finset.mem_range.mpr hn))
  let X : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (√(V n))⁻¹ * (Z j ω - m₀)
  have hXa : ∀ n j ω, |X n j ω| ^ (2 + δ) = |(√(V n))⁻¹| ^ (2 + δ) * |Z j ω - m₀| ^ (2 + δ) :=
    fun n j ω ↦ by dsimp only [X]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hXl : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, |X n j ω| ^ (2 + δ) ∂P₀) atTop (𝓝 0) :=
    hlyap.congr' (hV.mono fun n hn ↦ by
      have hp : |(√(V n))⁻¹| ^ (2 + δ) = ((V n) ^ (1 + δ / 2))⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn)), Real.sqrt_eq_rpow,
          ← Real.rpow_neg hn.le, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]; congr 1; ring
      dsimp only; simp_rw [hXa, integral_const_mul, hp, ← Finset.mul_sum, ← div_eq_inv_mul]; rfl)
  have hXd := isLindebergArray_of_lyapunov hδ (fun n j _ ↦ ((hZ_m j).sub
    aestronglyMeasurable_const).const_mul _)
    (fun n j _ ↦ (by simp_rw [hXa]; exact (hint j).const_mul _ :
      Integrable (fun ω ↦ |X n j ω| ^ (2 + δ)) P₀)) hXl
  have hXs : ∀ n j, ∫ ω, X n j ω ^ 2 ∂P₀ = (V n)⁻¹ * ν (F j) := fun n j ↦ by
    rw [show (fun ω ↦ X n j ω ^ 2) = fun ω ↦ (V n)⁻¹ * (Z j ω - m₀) ^ 2 from funext fun _ ↦ by
      dsimp only [X]; rw [mul_pow, inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ hν_nn _)],
      integral_const_mul, ← hZ_v j, variance_eq_integral (hZ_m j).aemeasurable, hZ_mn j]
  have hclt := hXd.tendstoInDistribution_sum
    (fun n ↦ ((hindep.comp (fun j ↦ Z_map (F j)) hZ_meas).restrict (Finset.range n)).comp
      (fun _ y ↦ (√(V n))⁻¹ * (y - m₀)) (fun _ ↦ by fun_prop))
    (fun n j _ ↦ by
      have hZ2 : Integrable (Z j) P₀ := (((memLp_two_of_rpow hδ (hZ_m j) (hint j)).add
        (memLp_const m₀)).ae_eq (.of_forall fun _ ↦ sub_add_cancel _ _)).integrable one_le_two
      change ∫ ω, (√(V n))⁻¹ * (Z j ω - m₀) ∂P₀ = 0
      rw [integral_const_mul, integral_sub hZ2 (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hZ_mn j, sub_self, mul_zero])
    (tendsto_const_nhds.congr' (hV.mono fun n hn ↦ by
      change (1 : ℝ≥0) = ∑ j ∈ Finset.range n, ∫ ω, X n j ω ^ 2 ∂P₀
      simp_rw [hXs]; rw [← Finset.mul_sum, inv_mul_cancel₀ hn.ne', NNReal.coe_one]))
    (HasLaw.id (μ := gaussianReal 0 1))
  refine ⟨hV, hV.mono fun _ h ↦ Real.sqrt_pos.mpr h, (funext₂ fun n ω ↦ by
    simpa using sum_sub_const_eq (Finset.range n) (√(V n))⁻¹ Z m₀ ω) ▸ hclt, fun ε hε ↦ ?_⟩
  filter_upwards [hV, (Metric.tendsto_nhds.mp hXd.tendsto_fold_max_integral_sq)
    (ε ^ 2) (sq_pos_of_pos hε)] with n _ hmx j hj
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl))] at hmx
  rw [← Real.sqrt_div (hν_nn j), div_eq_inv_mul, ← hXs]
  exact (Real.sqrt_le_sqrt (((Finset.le_fold_max _).mpr
    (Or.inr ⟨j, Finset.mem_range.mpr hj, le_rfl⟩)).trans hmx.le)).trans_eq (Real.sqrt_sq hε.le)

private lemma locScale_clt {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {η : Measure ℝ} [IsProbabilityMeasure η] (hη2 : MemLp id 2 η)
    (hη0 : ∫ x, x ∂η = 0) (hη1 : variance id η = 1) {ν : ℕ → ℝ} (hν_nn : ∀ j, 0 ≤ ν j)
    (hν_pos : ∃ j₀, 0 < ν j₀) (m : ℝ) {Ytilde : ℕ → Ω₁ → ℝ} (hindep : iIndepFun Ytilde P₁)
    (hY : ∀ j, HasLaw (Ytilde j) (η.map fun x ↦ m + √(ν j) * x) P₁)
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, √(ν j) / √(∑ i ∈ Finset.range n, ν i) ≤ ε) :
    let V := fun n ↦ ∑ j ∈ Finset.range n, ν j
    TendstoInDistribution (fun n ω₁ ↦ (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Ytilde j ω₁) - n * m))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₁) (gaussianReal 0 1) := by
  intro V; obtain ⟨j₀, hj₀⟩ := hν_pos
  have hV : ∀ᶠ n in atTop, 0 < V n := (eventually_gt_atTop j₀).mono fun n hn ↦
    hj₀.trans_le (Finset.single_le_sum (fun j _ ↦ hν_nn j) (Finset.mem_range.mpr hn))
  let c : ℕ → ℕ → ℝ := fun n j ↦ √(ν j) / √(V n)
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (hV.mono fun n hn ↦ by
      have hVnn : ∀ m, 0 ≤ V m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ hν_nn _
      have hsq : ∀ n j, c n j ^ 2 = (V n)⁻¹ * ν j := fun n j ↦ by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt (hν_nn _), Real.sq_sqrt (hVnn _), div_eq_inv_mul]
      simp_rw [hsq]; rw [← Finset.mul_sum, inv_mul_cancel₀ hn.ne', NNReal.coe_one])
  have h_base := isLindebergArray_mul_of_identDistrib hη2
    (fun _ ↦ IdentDistrib.refl aemeasurable_id) hc_sq fun ε hε ↦ (hmax ε hε).mono fun n hn j hj ↦
    (abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm ▸ hn j hj
  let X : ℕ → ℕ → Ω₁ → ℝ := fun n j ω₁ ↦ (√(V n))⁻¹ * (Ytilde j ω₁ - m)
  have hX_law : ∀ n j, HasLaw (X n j) (η.map fun x : ℝ ↦ c n j * x) P₁ := fun n j ↦
    ⟨(by fun_prop : Measurable fun y : ℝ ↦ (√(V n))⁻¹ * (y - m)).comp_aemeasurable
      (hY j).aemeasurable,
     by rw [show X n j = (fun y : ℝ ↦ (√(V n))⁻¹ * (y - m)) ∘ Ytilde j from rfl,
          ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY j).aemeasurable,
          (hY j).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; ext; dsimp only [c, Function.comp_def]; ring⟩
  have hX_lind : IsLindebergArray X (fun n ↦ n) (fun _ ↦ P₁) :=
    isLindebergArray_iff.mpr ⟨fun n j _ ↦ (memLp_map_measure_iff aestronglyMeasurable_id
      (hX_law n j).aemeasurable).mp ((hX_law n j).map_eq ▸
        (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr (hη2.const_mul _)),
      fun ε hε ↦ (h_base.tendsto_sum_setIntegral hε).congr fun n ↦
        Finset.sum_congr rfl fun j _ ↦ by
          have hB : MeasurableSet {x : ℝ | ε < |x|} :=
            (isOpen_lt continuous_const continuous_abs).measurableSet
          have h2 := setIntegral_map (μ := η) (f := fun x : ℝ ↦ x ^ 2) hB
            (continuous_pow 2).aestronglyMeasurable (by fun_prop : Measurable fun x : ℝ ↦
              c n j * x).aemeasurable
          rw [← (hX_law n j).map_eq] at h2
          exact h2.symm.trans (setIntegral_map hB (continuous_pow 2).aestronglyMeasurable
            (hX_law n j).aemeasurable)⟩
  have hη_sq : ∫ x : ℝ, x ^ 2 ∂η = 1 := by
    have hv := variance_eq_sub hη2
    simp only [Pi.pow_apply, id_eq, hη0, zero_pow two_ne_zero, sub_zero] at hv; linarith [hη1]
  have hclt := hX_lind.tendstoInDistribution_sum
    (fun n ↦ (hindep.restrict (Finset.range n)).comp (fun _ y ↦ (√(V n))⁻¹ * (y - m))
      (fun _ ↦ by fun_prop))
    (fun n j _ ↦ by
      rw [(hX_law n j).integral_eq, integral_map (μ := η) (f := fun x : ℝ ↦ x)
        (by fun_prop) (by fun_prop), integral_const_mul, hη0, mul_zero])
    (hc_sq.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show (fun ω₁ ↦ X n j ω₁ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X n j from rfl,
        (hX_law n j).integral_comp (continuous_pow 2).aestronglyMeasurable,
        integral_map (μ := η) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
          (continuous_pow 2).aestronglyMeasurable]
      simp_rw [mul_pow, integral_const_mul, hη_sq, mul_one])
    (HasLaw.id (μ := gaussianReal 0 1))
  exact (funext₂ fun n ω₁ ↦ by
    simpa using sum_sub_const_eq (Finset.range n) (√(V n))⁻¹ Ytilde m ω₁) ▸ hclt

private lemma prob_q_both {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Z : ℕ → Ω → ℝ} {Ytilde : ℕ → Ω₁ → ℝ} {V : ℕ → ℝ} {m p : ℝ} (hσ : ∀ᶠ n in atTop, 0 < √(V n))
    (hZ_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Z j ω) -
      (n : ℝ) * m)) atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1))
    (hY_clt : TendstoInDistribution (fun (n : ℕ) ω₁ ↦ (√(V n))⁻¹ *
      ((∑ j ∈ Finset.range n, Ytilde j ω₁) - (n : ℝ) * m)) atTop (id : ℝ → ℝ) (fun _ ↦ P₁)
      (gaussianReal 0 1))
    (hY_aem : ∀ j, AEMeasurable (Ytilde j) P₁) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω <
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω ≤
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) := by
  have hsumY : ∀ n, AEMeasurable (fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁) P₁ :=
    fun n ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hY_aem j
  have : ∀ n, IsProbabilityMeasure (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hsumY n)).mpr inferInstance
  have hmap : ∀ n, ((P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).map
      fun x : ℝ ↦ (√(V n))⁻¹ * (x - (n : ℝ) * m)) =
      P₁.map fun ω₁ ↦ (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Ytilde j ω₁) - (n : ℝ) * m) :=
    fun n ↦ AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hsumY n)
  have hsurr : TendstoInDistribution (fun (n : ℕ) (x : ℝ) ↦ (√(V n))⁻¹ * (x - (n : ℝ) * m)) atTop
      (id : ℝ → ℝ) (fun n ↦ P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁)
      (gaussianReal 0 1) :=
    ⟨fun _ ↦ (by fun_prop : Measurable _).aemeasurable, aemeasurable_id, by
      simpa only [hmap] using hY_clt.tendsto⟩
  exact ⟨tendsto_prob_lt_quantile_of_standardized_normal hσ hZ_clt hsurr HasLaw.id hp,
    tendsto_prob_le_quantile_of_standardized_normal hσ hZ_clt hsurr HasLaw.id hp⟩

private lemma lyapunov_opt_both {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {μ η : Measure ℝ} [IsProbabilityMeasure η]
    (hη2 : MemLp id 2 η) (hη0 : ∫ x, x ∂η = 0) (hη1 : variance id η = 1)
    {F : ℕ → ℕ → ℝ} (hne : ∃ j₀, F j₀ 1 < 1) {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
    (hP : ∀ j, HasLaw (P j) (discretePValueMeasure (F j)) P₀) {optMap : (ℕ → ℝ) → ℝ → ℝ}
    (hmeas : ∀ j, Measurable (optMap (F j)))
    (hmean : ∀ j, ∫ x, optMap (F j) x ∂discretePValueMeasure (F j) = ∫ y, y ∂μ)
    (hpos : ∀ j, F j 1 < 1 → 0 < variance (optMap (F j)) (discretePValueMeasure (F j)))
    {Ytilde : ℕ → Ω₁ → ℝ} (hindepY : iIndepFun Ytilde P₁)
    (hY : ∀ j, HasLaw (Ytilde j) (η.map fun x ↦ (∫ y, y ∂μ) +
      √(variance (fun ω ↦ optMap (F j) (P j ω)) P₀) * x) P₁) {δ : ℝ} (hδ : 0 < δ)
    (hint : ∀ j, Integrable (fun ω ↦ |optMap (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |optMap (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, variance (fun ω ↦ optMap (F j) (P j ω)) P₀) ^ (1 + δ / 2))
      atTop (𝓝 0)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optMap (F j) (P j ω) <
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optMap (F j) (P j ω) ≤
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) := by
  have hν_eq : ∀ j, variance (fun ω ↦ optMap (F j) (P j ω)) P₀ =
      variance (optMap (F j)) (discretePValueMeasure (F j)) := fun j ↦ by
    rw [show (fun ω ↦ optMap (F j) (P j ω)) = optMap (F j) ∘ P j from rfl,
      ← variance_map (hmeas j).aemeasurable (hP j).aemeasurable, (hP j).map_eq]
  obtain ⟨_, hσ, hZ_clt, hmax⟩ := noniid_clt_aux (ν := fun g ↦
    variance (optMap g) (discretePValueMeasure g)) hne hP hindep hmeas hmean (fun _ ↦ rfl) hpos
    hδ hint (by simpa only [← hν_eq] using hlyap)
  exact prob_q_both hσ hZ_clt (locScale_clt hη2 hη0 hη1 (ν := fun j ↦
    variance (optMap (F j)) (discretePValueMeasure (F j))) (fun _ ↦ variance_nonneg _ _)
    ⟨hne.choose, hpos _ hne.choose_spec⟩ (∫ y, y ∂μ) hindepY
    (fun j ↦ by rw [← hν_eq j]; exact hY j) hmax) (fun j ↦ (hY j).aemeasurable) hp

section Lemma3
variable {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P₀ : Measure Ω}
  [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {μ η : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (hcont : Continuous (cdf μ))
  (hμ2 : MemLp id 2 μ) (hη2 : MemLp id 2 η) (hη0 : ∫ x, x ∂η = 0) (hη1 : variance id η = 1)
  {F : ℕ → ℕ → ℝ} (hF : ∀ j, IsDiscretePValueSeq (F j)) (hne : ∃ j₀, F j₀ 1 < 1)
  {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
  (hP : ∀ j, HasLaw (P j) (discretePValueMeasure (F j)) P₀) {Ytilde : ℕ → Ω₁ → ℝ}
  (hindepY : iIndepFun Ytilde P₁) {δ : ℝ} (hδ : 0 < δ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
include hcont hμ2 hη2 hη0 hη1 hF hne hindep hP hindepY hδ hp

section OptLower
variable (hY : ∀ j, HasLaw (Ytilde j) (η.map fun x ↦ (∫ y, y ∂μ) +
    √(variance (fun ω ↦ optLowerMap μ (F j) (P j ω)) P₀) * x) P₁)
  (hint : ∀ j, Integrable (fun ω ↦ |optLowerMap μ (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ)) P₀)
  (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
      ∫ ω, |optLowerMap μ (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ) ∂P₀) /
    (∑ j ∈ Finset.range n, variance (fun ω ↦ optLowerMap μ (F j) (P j ω)) P₀) ^ (1 + δ / 2))
    atTop (𝓝 0))
include hY hint hlyap

/-- **Lemma 3**: non-i.i.d. asymptotic Type I error control
for `optLowerMap` under Lyapunov's `2 + δ` condition and a location-scale surrogate family. -/
theorem tendsto_prob_lt_quantile_optLowerMap_of_lyapunov :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optLowerMap μ (F j) (P j ω) <
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (lyapunov_opt_both hη2 hη0 hη1 hne hindep hP (fun j ↦ measurable_optLowerMap μ (F j))
    (fun j ↦ integral_optLowerMap (hF j) hμ2) (fun j hj ↦ variance_optLowerMap_pos (hF j) hcont
    hμ2 hj) hindepY hY hδ hint hlyap hp).1

/-- Weak-inequality counterpart of `tendsto_prob_lt_quantile_optLowerMap_of_lyapunov`. -/
theorem tendsto_prob_le_quantile_optLowerMap_of_lyapunov :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optLowerMap μ (F j) (P j ω) ≤
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (lyapunov_opt_both hη2 hη0 hη1 hne hindep hP (fun j ↦ measurable_optLowerMap μ (F j))
    (fun j ↦ integral_optLowerMap (hF j) hμ2) (fun j hj ↦ variance_optLowerMap_pos (hF j) hcont
    hμ2 hj) hindepY hY hδ hint hlyap hp).2
end OptLower

section OptUpper
variable (hY : ∀ j, HasLaw (Ytilde j) (η.map fun x ↦ (∫ y, y ∂μ) +
    √(variance (fun ω ↦ optUpperMap μ (F j) (P j ω)) P₀) * x) P₁)
  (hint : ∀ j, Integrable (fun ω ↦ |optUpperMap μ (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ)) P₀)
  (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
      ∫ ω, |optUpperMap μ (F j) (P j ω) - ∫ y, y ∂μ| ^ (2 + δ) ∂P₀) /
    (∑ j ∈ Finset.range n, variance (fun ω ↦ optUpperMap μ (F j) (P j ω)) P₀) ^ (1 + δ / 2))
    atTop (𝓝 0))
include hY hint hlyap

/-- Upper-map counterpart of `tendsto_prob_lt_quantile_optLowerMap_of_lyapunov`. -/
theorem tendsto_prob_lt_quantile_optUpperMap_of_lyapunov :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optUpperMap μ (F j) (P j ω) <
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (lyapunov_opt_both hη2 hη0 hη1 hne hindep hP (fun j ↦ measurable_optUpperMap μ (F j))
    (fun j ↦ integral_optUpperMap (hF j) hμ2) (fun j hj ↦ variance_optUpperMap_pos (hF j) hcont
    hμ2 hj) hindepY hY hδ hint hlyap hp).1

/-- Weak-inequality counterpart of `tendsto_prob_lt_quantile_optUpperMap_of_lyapunov`. -/
theorem tendsto_prob_le_quantile_optUpperMap_of_lyapunov :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optUpperMap μ (F j) (P j ω) ≤
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (lyapunov_opt_both hη2 hη0 hη1 hne hindep hP (fun j ↦ measurable_optUpperMap μ (F j))
    (fun j ↦ integral_optUpperMap (hF j) hμ2) (fun j hj ↦ variance_optUpperMap_pos (hF j) hcont
    hμ2 hj) hindepY hY hδ hint hlyap hp).2
end OptUpper
end Lemma3
end LyapunovControl

/-! ### Lemma 2: I.I.D. asymptotic control under finite second moments -/
section IidControl
private lemma iid_std_clt {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X : ℕ → Ω₀ → ℝ} {m ν : ℝ} (hindep : iIndepFun X P₀)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P₀ P₀) (hX0 : MemLp (X 0) 2 P₀)
    (hm : ∫ ω, X 0 ω ∂P₀ = m) (hν : variance (X 0) P₀ = ν) (hν_pos : 0 < ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√((n : ℝ) * ν))⁻¹ * ((∑ j ∈ Finset.range n, X j ω) - (n : ℝ) * m))
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
  let Y : ℕ → Ω₀ → ℝ := fun j ω ↦ (√ν)⁻¹ * (X j ω - m)
  have hY0 : ∫ ω, Y 0 ω ∂P₀ = 0 := by
    dsimp only [Y]; rw [integral_const_mul, integral_sub (hX0.integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul, hm, sub_self,
      mul_zero]
  have hY1 : ∫ ω, Y 0 ω ^ 2 ∂P₀ = 1 := by
    rw [show (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ ν⁻¹ * (X 0 ω - m) ^ 2 from funext fun _ ↦ by
      dsimp only [Y]; rw [mul_pow, inv_pow, Real.sq_sqrt hν_pos.le],
      integral_const_mul, ← hm, ← variance_eq_integral hX0.aemeasurable, hν,
      inv_mul_cancel₀ hν_pos.ne']
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ _j ∈ Finset.range n, ((√(n : ℝ))⁻¹) ^ 2)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono
    fun n hn ↦ by have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
                  simp [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne'])
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ _j < n, |(√(n : ℝ))⁻¹| ≤ ε := fun ε hε ↦ by
    filter_upwards [eventually_gt_atTop ⌊ε⁻¹ ^ 2⌋₊] with n hn _ _
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr hp)).mp ?_).le
    rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hn))
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib (v := 1) hY0 hY1
    (hindep.comp (fun _ y ↦ (√ν)⁻¹ * (y - m)) (fun _ ↦ by fun_prop))
    (fun j ↦ (hident j).comp (u := fun y ↦ (√ν)⁻¹ * (y - m)) (by fun_prop))
    hc_sq hc_max (HasLaw.id (μ := gaussianReal 0 1))
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
  dsimp only [id_eq, Y]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n), mul_inv_rev]; ring

private lemma iid_clt_aux {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {F : ℕ → ℝ} {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
    (hP : ∀ j, HasLaw (P j) (discretePValueMeasure F) P₀) {Z_map : ℝ → ℝ} {m₀ ν : ℝ}
    (hZ_meas : Measurable Z_map) (hZ_mem : MemLp Z_map 2 (discretePValueMeasure F))
    (hZ_mean : ∫ x, Z_map x ∂discretePValueMeasure F = m₀)
    (hZ_var : variance Z_map (discretePValueMeasure F) = ν) (hν_pos : 0 < ν) :
    (∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ν) ∧ (∀ᶠ n : ℕ in atTop, 0 < √((n : ℝ) * ν)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√((n : ℝ) * ν))⁻¹ *
          ((∑ j ∈ Finset.range n, Z_map (P j ω)) - (n : ℝ) * m₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Z_map (P j ω)
  have hZl : ∀ j, HasLaw (Z j) ((discretePValueMeasure F).map Z_map) P₀ :=
    fun j ↦ HasLaw.comp ⟨hZ_meas.aemeasurable, rfl⟩ (hP j)
  have hV : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ν :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_pos (Nat.cast_pos.mpr hn) hν_pos
  exact ⟨hV, hV.mono fun _ h ↦ Real.sqrt_pos.mpr h, iid_std_clt
    (hindep.comp (fun _ ↦ Z_map) fun _ ↦ hZ_meas) (fun j ↦ (hZl j).identDistrib (hZl 0))
    ((memLp_map_measure_iff hZ_meas.aestronglyMeasurable (hP 0).aemeasurable).mp
      ((hP 0).map_eq ▸ hZ_mem))
    (by change ∫ ω, (Z_map ∘ P 0) ω ∂P₀ = m₀
        rw [(hP 0).integral_comp hZ_meas.aestronglyMeasurable, hZ_mean])
    (by change variance (Z_map ∘ P 0) P₀ = ν
        rw [← variance_map hZ_meas.aemeasurable (hP 0).aemeasurable, (hP 0).map_eq, hZ_var]) hν_pos⟩

private lemma iid_opt_both {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {μ : Measure ℝ} {F : ℕ → ℝ} {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
    (hP : ∀ j, HasLaw (P j) (discretePValueMeasure F) P₀) {optMap : ℝ → ℝ}
    (hmeas : Measurable optMap) (hmem : MemLp optMap 2 (discretePValueMeasure F))
    (hmean : ∫ x, optMap x ∂discretePValueMeasure F = ∫ y, y ∂μ)
    (hpos : 0 < variance optMap (discretePValueMeasure F))
    {Ytilde : ℕ → Ω₁ → ℝ} (hindepY : iIndepFun Ytilde P₁)
    (hidentY : ∀ j, IdentDistrib (Ytilde j) (Ytilde 0) P₁ P₁) (hY0 : MemLp (Ytilde 0) 2 P₁)
    (hY_mean : ∫ ω₁, Ytilde 0 ω₁ ∂P₁ = ∫ y, y ∂μ)
    (hY_var : variance (Ytilde 0) P₁ = variance optMap (discretePValueMeasure F))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optMap (P j ω) <
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optMap (P j ω) ≤
        (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) := by
  obtain ⟨_, hσ, hZ_clt⟩ := iid_clt_aux hindep hP hmeas hmem hmean rfl hpos
  exact prob_q_both hσ hZ_clt (iid_std_clt hindepY hidentY hY0 hY_mean hY_var hpos)
    (fun j ↦ (hidentY j).aemeasurable_fst) hp

section Lemma2
variable {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P₀ : Measure Ω}
  [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {μ : Measure ℝ}
  [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ) {F : ℕ → ℝ}
  (hF : IsDiscretePValueSeq F) (hF1 : F 1 < 1) {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
  (hP : ∀ j, HasLaw (P j) (discretePValueMeasure F) P₀) {Ytilde : ℕ → Ω₁ → ℝ}
  (hindepY : iIndepFun Ytilde P₁) (hidentY : ∀ j, IdentDistrib (Ytilde j) (Ytilde 0) P₁ P₁)
  (hY0 : MemLp (Ytilde 0) 2 P₁) (hY_mean : ∫ ω₁, Ytilde 0 ω₁ ∂P₁ = ∫ y, y ∂μ) {p : ℝ}
  (hp : p ∈ Ioo (0 : ℝ) 1)
include hcont hμ2 hF hF1 hindep hP hindepY hidentY hY0 hY_mean hp

/-- **Lemma 2**: i.i.d. asymptotic Type I error control for
`optLowerMap` under finite second moments alone and any moment-matched i.i.d. surrogate. -/
theorem tendsto_prob_lt_quantile_iid_optLowerMap
    (hY_var : variance (Ytilde 0) P₁ = variance (optLowerMap μ F) (discretePValueMeasure F)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optLowerMap μ F (P j ω) <
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (iid_opt_both hindep hP (measurable_optLowerMap μ F) (memLp_optLowerMap_two hF hμ2)
    (integral_optLowerMap hF hμ2) (variance_optLowerMap_pos hF hcont hμ2 hF1)
    hindepY hidentY hY0 hY_mean hY_var hp).1

/-- Weak-inequality counterpart of `tendsto_prob_lt_quantile_iid_optLowerMap`. -/
theorem tendsto_prob_le_quantile_iid_optLowerMap
    (hY_var : variance (Ytilde 0) P₁ = variance (optLowerMap μ F) (discretePValueMeasure F)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optLowerMap μ F (P j ω) ≤
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (iid_opt_both hindep hP (measurable_optLowerMap μ F) (memLp_optLowerMap_two hF hμ2)
    (integral_optLowerMap hF hμ2) (variance_optLowerMap_pos hF hcont hμ2 hF1)
    hindepY hidentY hY0 hY_mean hY_var hp).2

/-- Upper-map counterpart of `tendsto_prob_lt_quantile_iid_optLowerMap`. -/
theorem tendsto_prob_lt_quantile_iid_optUpperMap
    (hY_var : variance (Ytilde 0) P₁ = variance (optUpperMap μ F) (discretePValueMeasure F)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optUpperMap μ F (P j ω) <
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (iid_opt_both hindep hP (measurable_optUpperMap μ F) (memLp_optUpperMap_two hF hμ2)
    (integral_optUpperMap hF hμ2) (variance_optUpperMap_pos hF hcont hμ2 hF1)
    hindepY hidentY hY0 hY_mean hY_var hp).1

/-- Weak-inequality counterpart of `tendsto_prob_lt_quantile_iid_optUpperMap`. -/
theorem tendsto_prob_le_quantile_iid_optUpperMap
    (hY_var : variance (Ytilde 0) P₁ = variance (optUpperMap μ F) (discretePValueMeasure F)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, optUpperMap μ F (P j ω) ≤
      (P₁.map fun ω₁ ↦ ∑ j ∈ Finset.range n, Ytilde j ω₁).quantile p}) atTop (𝓝 p) :=
  (iid_opt_both hindep hP (measurable_optUpperMap μ F) (memLp_optUpperMap_two hF hμ2)
    (integral_optUpperMap hF hμ2) (variance_optUpperMap_pos hF hcont hμ2 hF1)
    hindepY hidentY hY0 hY_mean hY_var hp).2
end Lemma2
end IidControl

/-! ### Concrete surrogate testing procedures Eq. (7a)–(7e) and non-vacuity -/
section SurrogateTesting
private lemma chiSq2_props :
    MemLp id 2 (chiSquaredMeasure 2) ∧ Continuous (cdf (chiSquaredMeasure 2)) :=
  ⟨(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (((integrable_rpow_chiSquaredMeasure_iff zero_lt_two 2).mpr (by norm_num)).congr
      (.of_forall fun _ ↦ by simp [Real.rpow_ofNat])),
    chiSquaredMeasure_eq_gammaMeasure zero_lt_two ▸
      continuous_cdf_gammaMeasure (by norm_num) (by norm_num)⟩

private lemma lower_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hc : Continuous (cdf μ)) (hm : MemLp id 2 μ) {Z : ℝ → ℝ}
    {ν : ℝ} (hZ : optLowerMap μ F = Z) (hv : variance Z (discretePValueMeasure F) = ν) :
    Measurable Z ∧ (F 1 < 1 → 0 < ν) :=
  ⟨hZ ▸ measurable_optLowerMap _ _, fun h ↦ by
    rw [← hv, ← hZ]; exact variance_optLowerMap_pos hF hc hm h⟩

private lemma fisher_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Measurable (fisherZMap F) ∧ (F 1 < 1 → 0 < fisherNu F) :=
  ⟨optUpperMap_chiSquared_two_eq_fisherZMap hF ▸ measurable_optUpperMap _ _, fun h ↦ by
    have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
    rw [← variance_fisherZMap hF, ← optUpperMap_chiSquared_two_eq_fisherZMap hF]
    exact variance_optUpperMap_pos hF chiSq2_props.2 chiSq2_props.1 h⟩

private lemma pearson_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Measurable (pearsonZMap F) ∧ (F 1 < 1 → 0 < pearsonNu F) :=
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  lower_props hF chiSq2_props.2 chiSq2_props.1 (optLowerMap_chiSquared_two_eq_pearsonZMap hF)
    (variance_pearsonZMap hF)

private lemma stouffer_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Measurable (stoufferZMap F) ∧ (F 1 < 1 → 0 < stoufferNu F) :=
  lower_props hF cdf_std_cont (memLp_id_gaussianReal 2)
    (optLowerMap_gaussian_eq_stoufferZMap hF) (variance_stoufferZMap hF)

private lemma george_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Measurable (georgeZMap F) ∧ (F 1 < 1 → 0 < georgeNu F) :=
  have := isProbabilityMeasure_logisticMeasure zero_lt_one 0
  lower_props hF (continuous_cdf_logisticMeasure zero_lt_one 0)
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_logisticMeasure 0 1 2))
    (optLowerMap_logistic_eq_georgeZMap hF) (variance_georgeZMap hF)

private lemma edgington_props {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Measurable (edgingtonZMap F) ∧ (F 1 < 1 → 0 < edgingtonNu F) :=
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  lower_props hF (@Measure.continuous_cdf_of_noAtoms _ _ ⟨fun x ↦ by
      rw [uniformMeasure_apply]; simp [measure_mono_null Set.inter_subset_left
        (measure_singleton x)]⟩)
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_uniformMeasure (continuous_id.pow 2).integrableOn_Ioc))
    (optLowerMap_uniform_eq_edgingtonZMap hF) (variance_edgingtonZMap hF)

private lemma isProb_chiSqGammaSumSurrogate (n : ℕ) (ν : ℝ) :
    IsProbabilityMeasure (chiSqGammaSumSurrogate n ν) := by
  rw [chiSqGammaSumSurrogate_def]; split_ifs with h
  · exact isProbabilityMeasure_gammaMeasure
      (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr h.2)) h.1) (div_pos two_pos h.1)
  · infer_instance

private lemma tendstoInDistribution_chiSqGammaSumSurrogate {V : ℕ → ℝ}
    [∀ n, IsProbabilityMeasure (chiSqGammaSumSurrogate n (V n / n))]
    (hV_pos : ∀ᶠ n in atTop, 0 < V n) (hV_ub : ∀ n, V n ≤ 4 * (n : ℝ)) :
    TendstoInDistribution (fun n (x : ℝ) ↦ (√(V n))⁻¹ * (x - (n : ℝ) * 2)) atTop
      (id : ℝ → ℝ) (fun n ↦ chiSqGammaSumSurrogate n (V n / n)) (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ (by fun_prop : Measurable _).aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]; simp only [Complex.ofReal_zero, mul_zero, zero_mul,
    NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub]
  let a : ℕ → ℝ := fun n ↦ 4 * (n : ℝ) ^ 2 / V n
  have hsqrt_top : Tendsto (fun n ↦ √(a n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp <| tendsto_atTop_mono' atTop
      (by filter_upwards [hV_pos, eventually_ge_atTop 1] with n hn hn1
          have := Nat.cast_pos (α := ℝ).mpr hn1; dsimp [a]; rw [le_div_iff₀ hn]
          nlinarith [hV_ub n]) tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n ↦ -((t : ℂ) ^ 2 / 2) - (a n : ℂ) *
      (Complex.log (1 - ((t / √(a n) : ℝ) : ℂ) * Complex.I) + ((t / √(a n) : ℝ) : ℂ) * Complex.I -
        ((t / √(a n) : ℝ) : ℂ) ^ 2 / 2)) atTop (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
    refine (tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (hsqrt_top.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul (2 * |t| ^ 3)))).trans
      (by simp)
    filter_upwards [hV_pos, eventually_ge_atTop 1,
      eventually_atTop.mpr (tendsto_atTop_atTop.mp hsqrt_top (2 * |t| + 1))] with n _ _ hs_big
    have ha_pos : 0 < a n := by dsimp [a]; positivity
    have hsa : 0 < √(a n) := Real.sqrt_pos.mpr ha_pos
    let z : ℂ := -(((t / √(a n) : ℝ) : ℂ) * Complex.I)
    have hzn : ‖z‖ = |t| / √(a n) := by
      simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsa]
    have hz_half : ‖z‖ ≤ 1 / 2 := by rw [hzn, div_le_iff₀ hsa]; linarith
    have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hlt : Complex.log (1 + z) - Complex.logTaylor (2 + 1) z =
        Complex.log (1 - ((t / √(a n) : ℝ) : ℂ) * Complex.I) +
          ((t / √(a n) : ℝ) : ℂ) * Complex.I - ((t / √(a n) : ℝ) : ℂ) ^ 2 / 2 := by
      simp only [z, Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [← hlt, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    refine (mul_le_mul_of_nonneg_left ((Complex.norm_log_sub_logTaylor_le 2
      (hz_half.trans_lt (by norm_num))).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)) ha_pos.le).trans_eq ?_
    rw [hzn, div_pow, show (√(a n)) ^ 3 = (√(a n)) ^ 2 * √(a n) by ring,
      Real.sq_sqrt ha_pos.le]; field_simp [ha_pos.ne', hsa.ne']; ring
  refine ((Complex.continuous_exp.tendsto _).comp hexp).congr' ?_
  filter_upwards [hV_pos, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hσ_pos : 0 < √(V n) := Real.sqrt_pos.mpr hn
  have ha_pos : 0 < a n := by dsimp [a]; positivity
  have hsa_eq : √(a n) = 2 * (n : ℝ) / √(V n) := by
    dsimp only [a]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, Real.sqrt_sq hnpos.le]
  rw [show chiSqGammaSumSurrogate n (V n / n) = gammaMeasure (a n) (2 * (n : ℝ) / V n) by
      rw [chiSqGammaSumSurrogate_of_pos (div_pos hn hnpos) hn1]; dsimp [a]
      congr 1 <;> field_simp [hn.ne', hnpos.ne'],
    charFun_apply_real, integral_map (by fun_prop : Measurable fun x : ℝ ↦
      (√(V n))⁻¹ * (x - (n : ℝ) * 2)).aemeasurable (by fun_prop)]
  have hv_sq : (√(V n) : ℂ) ^ 2 = (V n : ℂ) := by exact_mod_cast Real.sq_sqrt hn.le
  have ha_sq : (√(a n) : ℂ) ^ 2 = (a n : ℂ) := by exact_mod_cast Real.sq_sqrt ha_pos.le
  have hpull (x : ℝ) : Complex.exp ((t : ℂ) * (((√(V n))⁻¹ * (x - (n : ℝ) * 2) : ℝ) : ℂ) *
      Complex.I) = Complex.exp (-((t * √(a n) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t * (√(V n))⁻¹ : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [hsa_eq]; push_cast; ring
  have hchar : (∫ x : ℝ, Complex.exp (((t * (√(V n))⁻¹ : ℝ) : ℂ) * (x : ℂ) * Complex.I)
        ∂gammaMeasure (a n) (2 * (n : ℝ) / V n)) =
      (1 - ((t / √(a n) : ℝ) : ℂ) * Complex.I) ^ (-(a n : ℂ)) := by
    have heq :=
      charFun_gammaMeasure ha_pos (by positivity : 0 < 2 * (n : ℝ) / V n) (t * (√(V n))⁻¹)
    rw [charFun_apply_real] at heq; rw [heq]; congr 1; rw [hsa_eq]; push_cast
    field_simp [hσ_pos.ne', hn.ne', hnpos.ne']; rw [← hv_sq]; ring
  simp_rw [hpull, integral_const_mul, hchar]
  rw [Function.comp_apply, Complex.cpow_def_of_ne_zero
    (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))),
    ← Complex.exp_add]
  congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ha_pos)]; rw [← ha_sq]; ring

private lemma tendstoInDistribution_gaussianSumSurrogate (m₀ : ℝ) {V : ℕ → ℝ}
    (hV_pos : ∀ᶠ n in atTop, 0 < V n) :
    TendstoInDistribution (fun n (x : ℝ) ↦ (√(V n))⁻¹ * (x - (n : ℝ) * m₀)) atTop
      (id : ℝ → ℝ) (fun n ↦ gaussianReal ((n : ℝ) * m₀) (Real.toNNReal (V n)))
      (gaussianReal 0 1) := by
  refine ⟨fun _ ↦ (by fun_prop : Measurable _).aemeasurable, aemeasurable_id,
    tendsto_const_nhds.congr' (hV_pos.mono fun n hn ↦ ?_)⟩
  ext1; simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_id, show (fun x : ℝ ↦ (√(V n))⁻¹ * (x - (n : ℝ) * m₀)) =
      (fun y : ℝ ↦ y + -((√(V n))⁻¹ * ((n : ℝ) * m₀))) ∘ (fun x : ℝ ↦ (√(V n))⁻¹ * x) from
      funext fun _ ↦ by simp only [Function.comp_def]; ring,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 2; · ring
  · ext; simp [hn.le, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']

private lemma surr_both {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Z : ℕ → Ω → ℝ} {ν_surr : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν_surr n)] {V : ℕ → ℝ}
    {m₀ p : ℝ} (hσ : ∀ᶠ n in atTop, 0 < √(V n))
    (hZ : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Z j ω) -
      (n : ℝ) * m₀)) atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1))
    (hsurr : TendstoInDistribution (fun (n : ℕ) (x : ℝ) ↦ (√(V n))⁻¹ * (x - (n : ℝ) * m₀)) atTop
      (id : ℝ → ℝ) ν_surr (gaussianReal 0 1)) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω ≤ (ν_surr n).quantile p})
        atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω < (ν_surr n).quantile p})
        atTop (𝓝 p) :=
  ⟨tendsto_prob_le_quantile_of_standardized_normal hσ hZ hsurr HasLaw.id hp,
    tendsto_prob_lt_quantile_of_standardized_normal hσ hZ hsurr HasLaw.id hp⟩

private lemma fisher_compl {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {Z : ℕ → Ω → ℝ} {q : ℕ → ℝ} {α : ℝ}
    (hZ : ∀ j, AEMeasurable (Z j) P₀)
    (hb : Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω ≤ q n}) atTop (𝓝 (1 - α)) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω < q n}) atTop (𝓝 (1 - α))) :
    Tendsto (fun n ↦ P₀.real {ω | q n ≤ ∑ j ∈ Finset.range n, Z j ω}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | q n < ∑ j ∈ Finset.range n, Z j ω}) atTop (𝓝 α) :=
  let ha : ∀ᶠ n in atTop, AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, Z j ω) P₀ :=
    .of_forall fun _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hZ j
  ⟨by simpa only [Set.preimage, Set.mem_compl_iff, Set.mem_Iio, not_lt] using
      tendsto_prob_compl (A := fun n ↦ Iio (q n)) ha (fun _ ↦ measurableSet_Iio) hb.2,
    by simpa only [Set.preimage, Set.mem_compl_iff, Set.mem_Iic, not_le] using
      tendsto_prob_compl (A := fun n ↦ Iic (q n)) ha (fun _ ↦ measurableSet_Iic) hb.1⟩

private lemma gamma_surr_both {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {Z : ℕ → Ω → ℝ} {V : ℕ → ℝ} {p : ℝ}
    (hV : ∀ᶠ n in atTop, 0 < V n) (hσ : ∀ᶠ n in atTop, 0 < √(V n))
    (hZc : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(V n))⁻¹ * ((∑ j ∈ Finset.range n, Z j ω) -
      (n : ℝ) * 2)) atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1))
    (hV_ub : ∀ n, V n ≤ 4 * (n : ℝ)) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω ≤
        (chiSqGammaSumSurrogate n (V n / n)).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z j ω <
        (chiSqGammaSumSurrogate n (V n / n)).quantile p}) atTop (𝓝 p) :=
  have : ∀ n, IsProbabilityMeasure (chiSqGammaSumSurrogate n (V n / n)) :=
    fun n ↦ isProb_chiSqGammaSumSurrogate n _
  surr_both hσ hZc (tendstoInDistribution_chiSqGammaSumSurrogate hV hV_ub) hp

section IidSurrogates
variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (hF1 : F 1 < 1) {P : ℕ → Ω → ℝ}
  (hindep : iIndepFun P P₀) (hP : ∀ j, HasLaw (P j) (discretePValueMeasure F) P₀)
  {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
include hindep hP

private lemma iid_gamma_both {Z_map : ℝ → ℝ} {ν p : ℝ} (hZm : Measurable Z_map)
    (hZ2 : MemLp Z_map 2 (discretePValueMeasure F))
    (hZmn : ∫ x, Z_map x ∂discretePValueMeasure F = 2)
    (hZv : variance Z_map (discretePValueMeasure F) = ν) (hνp : 0 < ν) (hνu : ν ≤ 4)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (P j ω) ≤
        (chiSqGammaSumSurrogate n ν).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (P j ω) <
        (chiSqGammaSumSurrogate n ν).quantile p}) atTop (𝓝 p) := by
  obtain ⟨hV, hσ, hZc⟩ := iid_clt_aux hindep hP hZm hZ2 hZmn hZv hνp
  have := gamma_surr_both hV hσ hZc
    (fun n ↦ (mul_le_mul_of_nonneg_left hνu (Nat.cast_nonneg n)).trans_eq (mul_comm _ _)) hp
  refine ⟨this.1.congr' ?_, this.2.congr' ?_⟩ <;>
    exact (eventually_ge_atTop 1).mono fun n hn ↦ by
      simp [mul_div_cancel_left₀ ν (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

private lemma iid_gauss_both {Z_map : ℝ → ℝ} {m₀ ν : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hZm : Measurable Z_map) (hZ2 : MemLp Z_map 2 (discretePValueMeasure F))
    (hZmn : ∫ x, Z_map x ∂discretePValueMeasure F = m₀)
    (hZv : variance Z_map (discretePValueMeasure F) = ν) (hνp : 0 < ν) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (P j ω) ≤
        (gaussianReal ((n : ℝ) * m₀) (Real.toNNReal ((n : ℝ) * ν))).quantile α}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (P j ω) <
        (gaussianReal ((n : ℝ) * m₀) (Real.toNNReal ((n : ℝ) * ν))).quantile α}) atTop (𝓝 α) := by
  obtain ⟨hV, hσ, hZc⟩ := iid_clt_aux hindep hP hZm hZ2 hZmn hZv hνp
  exact surr_both hσ hZc (tendstoInDistribution_gaussianSumSurrogate m₀ hV) hα

include hF hF1 hα

/-- Eq. (7a) Fisher i.i.d. asymptotic Type I error control (weak and strict upper-tail). -/
theorem tendsto_fisher_iid_surrogate :
    Tendsto (fun n ↦ P₀.real {ω | (chiSqGammaSumSurrogate n (fisherNu F)).quantile (1 - α) ≤
        ∑ j ∈ Finset.range n, fisherZMap F (P j ω)}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | (chiSqGammaSumSurrogate n (fisherNu F)).quantile (1 - α) <
        ∑ j ∈ Finset.range n, fisherZMap F (P j ω)}) atTop (𝓝 α) :=
  fisher_compl (fun j ↦ (fisher_props hF).1.aemeasurable.comp_aemeasurable (hP j).aemeasurable)
    (iid_gamma_both hindep hP (fisher_props hF).1 (memLp_fisherZMap hF) (integral_fisherZMap hF)
      (variance_fisherZMap hF) ((fisher_props hF).2 hF1) (fisherNu_lt_four hF).le
      ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩)

/-- Eq. (7b) Pearson i.i.d. asymptotic Type I error control (weak and strict lower-tail). -/
theorem tendsto_pearson_iid_surrogate :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, pearsonZMap F (P j ω) ≤
        (chiSqGammaSumSurrogate n (pearsonNu F)).quantile α}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, pearsonZMap F (P j ω) <
        (chiSqGammaSumSurrogate n (pearsonNu F)).quantile α}) atTop (𝓝 α) :=
  iid_gamma_both hindep hP (pearson_props hF).1 (memLp_pearsonZMap hF) (integral_pearsonZMap hF)
    (variance_pearsonZMap hF) ((pearson_props hF).2 hF1) (pearsonNu_lt_four hF).le hα

/-- Eq. (7c) Stouffer i.i.d. asymptotic Type I error control (weak and strict lower-tail). -/
theorem tendsto_stouffer_iid_surrogate :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, stoufferZMap F (P j ω) ≤
        (centeredNormalSumSurrogate n (stoufferNu F)).quantile α}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, stoufferZMap F (P j ω) <
        (centeredNormalSumSurrogate n (stoufferNu F)).quantile α}) atTop (𝓝 α) := by
  simpa only [centeredNormalSumSurrogate_def, mul_zero] using
    iid_gauss_both hindep hP hα (stouffer_props hF).1 (memLp_stoufferZMap hF)
      (integral_stoufferZMap hF) (variance_stoufferZMap hF) ((stouffer_props hF).2 hF1)

/-- Eq. (7d) George i.i.d. asymptotic Type I error control (weak and strict lower-tail). -/
theorem tendsto_george_iid_surrogate :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, georgeZMap F (P j ω) ≤
        (centeredNormalSumSurrogate n (georgeNu F)).quantile α}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, georgeZMap F (P j ω) <
        (centeredNormalSumSurrogate n (georgeNu F)).quantile α}) atTop (𝓝 α) := by
  simpa only [centeredNormalSumSurrogate_def, mul_zero] using
    iid_gauss_both hindep hP hα (george_props hF).1 (memLp_georgeZMap hF)
      (integral_georgeZMap hF) (variance_georgeZMap hF) ((george_props hF).2 hF1)

/-- Eq. (7e) Edgington i.i.d. asymptotic Type I error control (weak and strict lower-tail). -/
theorem tendsto_edgington_iid_surrogate :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, edgingtonZMap F (P j ω) ≤
        (edgingtonNormalSumSurrogate n (edgingtonNu F)).quantile α}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, edgingtonZMap F (P j ω) <
        (edgingtonNormalSumSurrogate n (edgingtonNu F)).quantile α}) atTop (𝓝 α) := by
  simpa only [edgingtonNormalSumSurrogate_def, mul_one_div] using
    iid_gauss_both hindep hP hα (edgington_props hF).1 (memLp_edgingtonZMap hF)
      (integral_edgingtonZMap hF) (variance_edgingtonZMap hF) ((edgington_props hF).2 hF1)
end IidSurrogates

section NonIidSurrogates
variable {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
  {F : ℕ → ℕ → ℝ} (hF : ∀ j, IsDiscretePValueSeq (F j)) (hne : ∃ j₀, F j₀ 1 < 1)
  {P : ℕ → Ω → ℝ} (hindep : iIndepFun P P₀)
  (hP : ∀ j, HasLaw (P j) (discretePValueMeasure (F j)) P₀)
  {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
include hne hindep hP hδ

private lemma noniid_gamma {Z_map : (ℕ → ℝ) → ℝ → ℝ} {ν : (ℕ → ℝ) → ℝ} {p : ℝ}
    (hZm : ∀ j, Measurable (Z_map (F j)))
    (hZmn : ∀ j, ∫ x, Z_map (F j) x ∂discretePValueMeasure (F j) = 2)
    (hZv : ∀ j, variance (Z_map (F j)) (discretePValueMeasure (F j)) = ν (F j))
    (hνp : ∀ j, F j 1 < 1 → 0 < ν (F j)) (hνu : ∀ j, ν (F j) ≤ 4) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hint : ∀ j, Integrable (fun ω ↦ |Z_map (F j) (P j ω) - 2| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |Z_map (F j) (P j ω) - 2| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, ν (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (F j) (P j ω) ≤
        (chiSqGammaSumSurrogate n ((∑ j ∈ Finset.range n, ν (F j)) / n)).quantile p}) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (F j) (P j ω) <
        (chiSqGammaSumSurrogate n ((∑ j ∈ Finset.range n, ν (F j)) / n)).quantile p}) atTop
          (𝓝 p) := by
  obtain ⟨hV, hσ, hZc, _⟩ := noniid_clt_aux hne hP hindep hZm hZmn hZv hνp hδ hint hlyap
  exact gamma_surr_both hV hσ hZc
    (fun n ↦ (Finset.sum_le_sum fun j _ ↦ hνu j).trans_eq (by simp [mul_comm])) hp

private lemma noniid_gauss {Z_map : (ℕ → ℝ) → ℝ → ℝ} {ν : (ℕ → ℝ) → ℝ} {m₀ : ℝ}
    (hZm : ∀ j, Measurable (Z_map (F j)))
    (hZmn : ∀ j, ∫ x, Z_map (F j) x ∂discretePValueMeasure (F j) = m₀)
    (hZv : ∀ j, variance (Z_map (F j)) (discretePValueMeasure (F j)) = ν (F j))
    (hνp : ∀ j, F j 1 < 1 → 0 < ν (F j)) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hint : ∀ j, Integrable (fun ω ↦ |Z_map (F j) (P j ω) - m₀| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |Z_map (F j) (P j ω) - m₀| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, ν (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (F j) (P j ω) ≤
        (gaussianReal ((n : ℝ) * m₀) (Real.toNNReal (∑ j ∈ Finset.range n, ν (F j)))).quantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, Z_map (F j) (P j ω) <
        (gaussianReal ((n : ℝ) * m₀) (Real.toNNReal (∑ j ∈ Finset.range n, ν (F j)))).quantile α})
        atTop (𝓝 α) := by
  obtain ⟨hV, hσ, hZc, _⟩ := noniid_clt_aux hne hP hindep hZm hZmn hZv hνp hδ hint hlyap
  exact surr_both hσ hZc (tendstoInDistribution_gaussianSumSurrogate m₀ hV) hα

include hF hα

/-- Non-i.i.d. Fisher asymptotic Type I error control under Lyapunov's `2 + δ` condition. -/
theorem tendsto_fisher_noniid_surrogate
    (hint : ∀ j, Integrable (fun ω ↦ |fisherZMap (F j) (P j ω) - 2| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |fisherZMap (F j) (P j ω) - 2| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, fisherNu (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | (chiSqGammaSumSurrogate n
        ((∑ j ∈ Finset.range n, fisherNu (F j)) / n)).quantile (1 - α) ≤
        ∑ j ∈ Finset.range n, fisherZMap (F j) (P j ω)}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | (chiSqGammaSumSurrogate n
        ((∑ j ∈ Finset.range n, fisherNu (F j)) / n)).quantile (1 - α) <
        ∑ j ∈ Finset.range n, fisherZMap (F j) (P j ω)}) atTop (𝓝 α) :=
  fisher_compl (fun j ↦ (fisher_props (hF j)).1.aemeasurable.comp_aemeasurable (hP j).aemeasurable)
    (noniid_gamma hne hindep hP hδ (fun j ↦ (fisher_props (hF j)).1)
      (fun j ↦ integral_fisherZMap (hF j)) (fun j ↦ variance_fisherZMap (hF j))
      (fun j hj ↦ (fisher_props (hF j)).2 hj) (fun j ↦ (fisherNu_lt_four (hF j)).le)
      ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩ hint hlyap)

/-- Non-i.i.d. Pearson asymptotic Type I error control under Lyapunov's `2 + δ` condition. -/
theorem tendsto_pearson_noniid_surrogate
    (hint : ∀ j, Integrable (fun ω ↦ |pearsonZMap (F j) (P j ω) - 2| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |pearsonZMap (F j) (P j ω) - 2| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, pearsonNu (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, pearsonZMap (F j) (P j ω) ≤
        (chiSqGammaSumSurrogate n ((∑ j ∈ Finset.range n, pearsonNu (F j)) / n)).quantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, pearsonZMap (F j) (P j ω) <
        (chiSqGammaSumSurrogate n ((∑ j ∈ Finset.range n, pearsonNu (F j)) / n)).quantile α})
        atTop (𝓝 α) :=
  noniid_gamma hne hindep hP hδ (fun j ↦ (pearson_props (hF j)).1)
    (fun j ↦ integral_pearsonZMap (hF j)) (fun j ↦ variance_pearsonZMap (hF j))
    (fun j hj ↦ (pearson_props (hF j)).2 hj) (fun j ↦ (pearsonNu_lt_four (hF j)).le) hα hint hlyap

/-- Non-i.i.d. Stouffer asymptotic Type I error control under Lyapunov's `2 + δ` condition. -/
theorem tendsto_stouffer_noniid_surrogate
    (hint : ∀ j, Integrable (fun ω ↦ |stoufferZMap (F j) (P j ω)| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |stoufferZMap (F j) (P j ω)| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, stoufferNu (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, stoufferZMap (F j) (P j ω) ≤
        (centeredNormalSumSurrogate 1 (∑ j ∈ Finset.range n, stoufferNu (F j))).quantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, stoufferZMap (F j) (P j ω) <
        (centeredNormalSumSurrogate 1 (∑ j ∈ Finset.range n, stoufferNu (F j))).quantile α})
        atTop (𝓝 α) := by
  simpa only [centeredNormalSumSurrogate_def, Nat.cast_one, one_mul, mul_zero] using
    noniid_gauss hne hindep hP hδ (fun j ↦ (stouffer_props (hF j)).1)
      (fun j ↦ integral_stoufferZMap (hF j)) (fun j ↦ variance_stoufferZMap (hF j))
      (fun j hj ↦ (stouffer_props (hF j)).2 hj) hα (by simpa only [sub_zero] using hint)
      (by simpa only [sub_zero] using hlyap)

/-- Non-i.i.d. George asymptotic Type I error control under Lyapunov's `2 + δ` condition. -/
theorem tendsto_george_noniid_surrogate
    (hint : ∀ j, Integrable (fun ω ↦ |georgeZMap (F j) (P j ω)| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |georgeZMap (F j) (P j ω)| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, georgeNu (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, georgeZMap (F j) (P j ω) ≤
        (centeredNormalSumSurrogate 1 (∑ j ∈ Finset.range n, georgeNu (F j))).quantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, georgeZMap (F j) (P j ω) <
        (centeredNormalSumSurrogate 1 (∑ j ∈ Finset.range n, georgeNu (F j))).quantile α})
        atTop (𝓝 α) := by
  simpa only [centeredNormalSumSurrogate_def, Nat.cast_one, one_mul, mul_zero] using
    noniid_gauss hne hindep hP hδ (fun j ↦ (george_props (hF j)).1)
      (fun j ↦ integral_georgeZMap (hF j)) (fun j ↦ variance_georgeZMap (hF j))
      (fun j hj ↦ (george_props (hF j)).2 hj) hα (by simpa only [sub_zero] using hint)
      (by simpa only [sub_zero] using hlyap)

/-- Non-i.i.d. Edgington asymptotic Type I error control under Lyapunov's `2 + δ` condition. -/
theorem tendsto_edgington_noniid_surrogate
    (hint : ∀ j, Integrable (fun ω ↦ |edgingtonZMap (F j) (P j ω) - 1 / 2| ^ (2 + δ)) P₀)
    (hlyap : Tendsto (fun n ↦ (∑ j ∈ Finset.range n,
        ∫ ω, |edgingtonZMap (F j) (P j ω) - 1 / 2| ^ (2 + δ) ∂P₀) /
      (∑ j ∈ Finset.range n, edgingtonNu (F j)) ^ (1 + δ / 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, edgingtonZMap (F j) (P j ω) ≤
        (gaussianReal ((n : ℝ) / 2)
          (Real.toNNReal (∑ j ∈ Finset.range n, edgingtonNu (F j)))).quantile α})
        atTop (𝓝 α) ∧
      Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, edgingtonZMap (F j) (P j ω) <
        (gaussianReal ((n : ℝ) / 2)
          (Real.toNNReal (∑ j ∈ Finset.range n, edgingtonNu (F j)))).quantile α})
        atTop (𝓝 α) := by
  simpa only [mul_one_div] using
    noniid_gauss hne hindep hP hδ (fun j ↦ (edgington_props (hF j)).1)
      (fun j ↦ integral_edgingtonZMap (hF j)) (fun j ↦ variance_edgingtonZMap (hF j))
      (fun j hj ↦ (edgington_props (hF j)).2 hj) hα hint hlyap
end NonIidSurrogates

/-- Non-vacuity witness: on a two-atom discrete `p`-value sequence (`0, 1/2, 1`), all five i.i.d.
surrogate tests attain asymptotic Type I error `α` for every `α ∈ (0, 1)`. -/
theorem nonvacuity_twoAtom_iid_asymptotic_control :
    let F : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 / 2 else 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (P : ℕ → Ω → ℝ), IsDiscretePValueSeq F ∧ F 1 < 1 ∧ iIndepFun P P₀ ∧
      (∀ j, HasLaw (P j) (discretePValueMeasure F) P₀) ∧ ∀ α ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ P₀.real {ω | (chiSqGammaSumSurrogate n (fisherNu F)).quantile (1 - α) ≤
            ∑ j ∈ Finset.range n, fisherZMap F (P j ω)}) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, pearsonZMap F (P j ω) ≤
            (chiSqGammaSumSurrogate n (pearsonNu F)).quantile α}) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, stoufferZMap F (P j ω) ≤
            (centeredNormalSumSurrogate n (stoufferNu F)).quantile α}) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, georgeZMap F (P j ω) ≤
            (centeredNormalSumSurrogate n (georgeNu F)).quantile α}) atTop (𝓝 α) ∧
        Tendsto (fun n ↦ P₀.real {ω | ∑ j ∈ Finset.range n, edgingtonZMap F (P j ω) ≤
            (edgingtonNormalSumSurrogate n (edgingtonNu F)).quantile α}) atTop (𝓝 α) := by
  intro F
  have hF : IsDiscretePValueSeq F := isDiscretePValueSeq_iff.mpr ⟨rfl,
    fun j k hjk ↦ by dsimp [F]; split_ifs <;> first | omega | norm_num,
    tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ by
      dsimp [F]; split_ifs <;> first | omega | norm_num,
    fun k hk ↦ by dsimp [F] at hk ⊢; split_ifs at hk ⊢ <;> first | omega | norm_num⟩
  have hF1 : F 1 < 1 := by norm_num [F]
  have := hF.isProbabilityMeasure
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ discretePValueMeasure F
  let P : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hind : iIndepFun P P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hP : ∀ j, HasLaw (P j) (discretePValueMeasure F) P₀ :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ discretePValueMeasure F) j).hasLaw
  exact ⟨ℕ → ℝ, inferInstance, P₀, inferInstance, P, hF, hF1, hind, hP, fun α hα ↦
    ⟨(tendsto_fisher_iid_surrogate hF hF1 hind hP hα).1,
     (tendsto_pearson_iid_surrogate hF hF1 hind hP hα).1,
     (tendsto_stouffer_iid_surrogate hF hF1 hind hP hα).1,
     (tendsto_george_iid_surrogate hF hF1 hind hP hα).1,
     (tendsto_edgington_iid_surrogate hF hF1 hind hP hα).1⟩⟩
end SurrogateTesting
end Papers.arxiv_2508_02647
