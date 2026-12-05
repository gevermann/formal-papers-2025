module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12447.Exclusivity
public import Papers.arxiv_2507_12447.HuberExclusivity
public import Papers.arxiv_2507_12447.Setup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Huber Threshold Collapse under Bounded Posterior Residuals

Section 5.2 (`\label{subsec:huber-collapse}`, Proposition 7 `\label{prop:huber-collapse}`,
lines 703–735) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): strict radial monotonicity of the Huber loss
(`huberLoss_lt_huberLoss_of_abs_lt`), posterior Bayes risk reduction onto a bounded support
interval (`integral_huberLoss_r_lt_of_gt`, `integral_huberLoss_l_lt_of_lt`), quadratic collapse on
bounded intervals (`integral_huberLoss_eq_half_sq_of_mem_Icc`, `lintegral_huberLoss_mean_lt`),
Proposition 7 (`prop_huber_bounded_posterior_collapse`), and the unconditional non-vacuity
witness `exists_huber_collapse_witness`.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Strict radial monotonicity of the Huber loss (`\label{prop:huber-collapse}`) -/

/-- The Huber loss $\ell_\kappa(u)$ is strictly increasing in $|u|$ for every $\kappa > 0$
(`\label{prop:huber-collapse}`). -/
theorem huberLoss_lt_huberLoss_of_abs_lt {κ u v : ℝ} (hκ : 0 < κ) (huv : |u| < |v|) :
    huberLoss κ u < huberLoss κ v := by
  have hu0 : 0 ≤ |u| := abs_nonneg u
  by_cases hv : |v| ≤ κ
  · have hu : |u| ≤ κ := huv.le.trans hv
    rw [huberLoss_of_abs_le hu, huberLoss_of_abs_le hv, ← sq_abs u, ← sq_abs v]
    have hsq : |u| ^ 2 < |v| ^ 2 := by nlinarith
    linarith
  · have hkv : κ < |v| := lt_of_not_ge hv
    rw [huberLoss_of_lt_abs hkv]
    by_cases hu : |u| ≤ κ
    · rw [huberLoss_of_abs_le hu, ← sq_abs u]
      have hsq : |u| ^ 2 ≤ κ ^ 2 := by nlinarith
      nlinarith
    · have hku : κ < |u| := lt_of_not_ge hu
      rw [huberLoss_of_lt_abs hku]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right huv _) hκ

/-! ### Single-measure bounded-support posterior Huber optimality -/

private theorem ae_mem_Icc_of_compl_eq_zero {ν : Measure ℝ} {l r : ℝ}
    (hsupp : ν (Set.Icc l r)ᶜ = 0) : ∀ᵐ θ : ℝ ∂ν, θ ∈ Set.Icc l r :=
  ae_iff.mpr hsupp

/-- A probability measure supported on a closed bounded interval `[l, r]` has integrable identity
`id`. -/
theorem integrable_id_of_supported_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {l r : ℝ}
    (hsupp : ν (Set.Icc l r)ᶜ = 0) : Integrable id ν := by
  refine Integrable.of_bound continuous_id.aestronglyMeasurable (max |l| |r|) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hθ.1),
    hθ.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩

/-- A probability measure supported on a closed bounded interval `[l, r]` has finite second moment.
-/
theorem integrable_sq_of_supported_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {l r : ℝ}
    (hsupp : ν (Set.Icc l r)ᶜ = 0) : Integrable (fun θ : ℝ ↦ θ ^ 2) ν := by
  refine Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((max |l| |r|) ^ 2) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]
  have hθ_abs : |θ| ≤ max |l| |r| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hθ.1),
      hθ.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  rw [← sq_abs θ]
  exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2

/-- The mean of a probability measure supported on `[l, r]` lies in `[l, r]`. -/
theorem integral_mem_Icc_of_supported_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {l r : ℝ}
    (hsupp : ν (Set.Icc l r)ᶜ = 0) : (∫ θ : ℝ, θ ∂ν) ∈ Set.Icc l r := by
  have hid : Integrable id ν := integrable_id_of_supported_Icc hsupp
  have hae : ∀ᵐ θ : ℝ ∂ν, θ ∈ Set.Icc l r := ae_mem_Icc_of_compl_eq_zero hsupp
  constructor
  · have hle : ∫ _ : ℝ, l ∂ν ≤ ∫ θ : ℝ, θ ∂ν :=
      integral_mono_ae (integrable_const l) hid (hae.mono fun _ h ↦ h.1)
    simpa using hle
  · have hle : ∫ θ : ℝ, θ ∂ν ≤ ∫ _ : ℝ, r ∂ν :=
      integral_mono_ae hid (integrable_const r) (hae.mono fun _ h ↦ h.2)
    simpa using hle

/-- Integrability of $θ \mapsto \ell_\kappa(a - \theta)$ under a probability measure supported on
`[l, r]`. -/
theorem integrable_huberLoss_of_supported_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r κ : ℝ} (hκ : 0 ≤ κ) (hsupp : ν (Set.Icc l r)ᶜ = 0) (a : ℝ) :
    Integrable (fun θ : ℝ ↦ huberLoss κ (a - θ)) ν := by
  have hsub := integrable_huberLoss_sub ν hκ (integrable_id_of_supported_Icc hsupp) a
  refine hsub.congr (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← huberLoss_neg κ (θ - a), neg_sub]

private theorem integral_lt_of_ae_lt {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hlt : ∀ᵐ θ : ℝ ∂ν, f θ < g θ) :
    ∫ θ : ℝ, f θ ∂ν < ∫ θ : ℝ, g θ ∂ν := by
  have hle : ∫ θ : ℝ, f θ ∂ν ≤ ∫ θ : ℝ, g θ ∂ν :=
    integral_mono_ae hf hg (hlt.mono fun _ h ↦ h.le)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff0 : ∫ θ : ℝ, (g θ - f θ) ∂ν = 0 := by
    rw [integral_sub hg hf, heq, sub_self]
  have hnn : ∀ᵐ θ : ℝ ∂ν, 0 ≤ g θ - f θ := hlt.mono fun _ h ↦ sub_nonneg.mpr h.le
  have hzero : (fun θ : ℝ ↦ g θ - f θ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp hdiff0
  have hbot : ∀ᵐ θ : ℝ ∂ν, False := by
    filter_upwards [hlt, hzero] with θ h1 h2
    simp only [Pi.zero_apply] at h2
    linarith
  simp only [ae_iff, not_false_eq_true, Set.ofPred_true] at hbot
  exact IsProbabilityMeasure.ne_zero ν (Measure.measure_univ_eq_zero.mp hbot)

/-- For $a > r$, the posterior Huber risk at $r$ is strictly smaller than at $a$. -/
theorem integral_huberLoss_r_lt_of_gt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r κ a : ℝ} (hκ : 0 < κ) (hsupp : ν (Set.Icc l r)ᶜ = 0) (hra : r < a) :
    (∫ θ : ℝ, huberLoss κ (r - θ) ∂ν) < ∫ θ : ℝ, huberLoss κ (a - θ) ∂ν := by
  refine integral_lt_of_ae_lt
    (integrable_huberLoss_of_supported_Icc hκ.le hsupp r)
    (integrable_huberLoss_of_supported_Icc hκ.le hsupp a) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  refine huberLoss_lt_huberLoss_of_abs_lt hκ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_pos (sub_pos.mpr (hθ.2.trans_lt hra))]
  linarith

/-- For $a < l$, the posterior Huber risk at $l$ is strictly smaller than at $a$. -/
theorem integral_huberLoss_l_lt_of_lt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r κ a : ℝ} (hκ : 0 < κ) (hsupp : ν (Set.Icc l r)ᶜ = 0) (hal : a < l) :
    (∫ θ : ℝ, huberLoss κ (l - θ) ∂ν) < ∫ θ : ℝ, huberLoss κ (a - θ) ∂ν := by
  refine integral_lt_of_ae_lt
    (integrable_huberLoss_of_supported_Icc hκ.le hsupp l)
    (integrable_huberLoss_of_supported_Icc hκ.le hsupp a) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
  refine huberLoss_lt_huberLoss_of_abs_lt hκ ?_
  rw [abs_sub_comm l θ, abs_sub_comm a θ, abs_of_nonneg (sub_nonneg.mpr hθ.1),
    abs_of_pos (sub_pos.mpr (hal.trans_le hθ.1))]
  linarith

private theorem integrable_sub_sq_of_supported_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r : ℝ} (hsupp : ν (Set.Icc l r)ᶜ = 0) (a : ℝ) :
    Integrable (fun θ : ℝ ↦ (a - θ) ^ 2) ν := by
  have hid := integrable_id_of_supported_Icc hsupp
  have hsq := integrable_sq_of_supported_Icc hsupp
  have hlin : Integrable (fun θ : ℝ ↦ a ^ 2 - 2 * a * θ + θ ^ 2) ν :=
    ((integrable_const (a ^ 2)).sub (hid.const_mul (2 * a))).add hsq
  refine hlin.congr (Eventually.of_forall fun θ ↦ by dsimp only; ring)

/-- When $\nu$ is supported on `[l, r]` of length at most $\kappa$ and $a \in [l, r]$, the Huber
posterior risk equals the half squared-error risk and admits the bias-variance decomposition around
$\int \theta\,d\nu$. -/
theorem integral_huberLoss_eq_half_sq_of_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r κ a : ℝ} (hsupp : ν (Set.Icc l r)ᶜ = 0) (hrl : r - l ≤ κ) (ha : a ∈ Set.Icc l r) :
    (∫ θ : ℝ, huberLoss κ (a - θ) ∂ν = (1 / 2) * ∫ θ : ℝ, (a - θ) ^ 2 ∂ν) ∧
    ((1 / 2) * ∫ θ : ℝ, (a - θ) ^ 2 ∂ν =
      (1 / 2) * (a - ∫ θ : ℝ, θ ∂ν) ^ 2 +
        (1 / 2) * ∫ θ : ℝ, ((∫ t : ℝ, t ∂ν) - θ) ^ 2 ∂ν) := by
  have h1 : ∫ θ : ℝ, huberLoss κ (a - θ) ∂ν = (1 / 2) * ∫ θ : ℝ, (a - θ) ^ 2 ∂ν := by
    calc ∫ θ : ℝ, huberLoss κ (a - θ) ∂ν
        = ∫ θ : ℝ, (1 / 2) * (a - θ) ^ 2 ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with θ hθ
          refine huberLoss_of_abs_le (abs_le.mpr ⟨?_, ?_⟩)
          · linarith [ha.1, ha.2, hθ.1, hθ.2]
          · linarith [ha.1, ha.2, hθ.1, hθ.2]
      _ = (1 / 2) * ∫ θ : ℝ, (a - θ) ^ 2 ∂ν := integral_const_mul _ _
  refine ⟨h1, ?_⟩
  set m : ℝ := ∫ θ : ℝ, θ ∂ν
  have hid : Integrable (fun θ : ℝ ↦ θ) ν := integrable_id_of_supported_Icc hsupp
  have hm_sq : Integrable (fun θ : ℝ ↦ (m - θ) ^ 2) ν := integrable_sub_sq_of_supported_Icc hsupp m
  have hcross : Integrable (fun θ : ℝ ↦ 2 * (a - m) * (m - θ)) ν :=
    ((integrable_const m).sub hid).const_mul (2 * (a - m))
  have hsum : Integrable (fun θ : ℝ ↦ (a - m) ^ 2 + 2 * (a - m) * (m - θ)) ν :=
    (integrable_const ((a - m) ^ 2)).add hcross
  have hcross0 : ∫ θ : ℝ, 2 * (a - m) * (m - θ) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const m) hid]
    simp only [integral_const, probReal_univ, one_smul]
    rw [show m = ∫ θ : ℝ, θ ∂ν from rfl, sub_self, mul_zero]
  have hsq_eq : ∫ θ : ℝ, (a - θ) ^ 2 ∂ν =
      (a - m) ^ 2 + ∫ θ : ℝ, (m - θ) ^ 2 ∂ν := by
    have hfun : (fun θ : ℝ ↦ (a - θ) ^ 2) =
        fun θ : ℝ ↦ ((a - m) ^ 2 + 2 * (a - m) * (m - θ)) + (m - θ) ^ 2 := by
      ext θ; ring
    rw [hfun, integral_add hsum hm_sq, integral_add (integrable_const ((a - m) ^ 2)) hcross,
      hcross0, add_zero]
    simp only [integral_const, probReal_univ, one_smul]
  rw [hsq_eq]
  ring

/-- Strict uniqueness of the posterior mean as the `ENNReal` Huber risk minimizer when the
posterior support has length at most $\kappa$. -/
theorem lintegral_huberLoss_mean_lt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {l r κ a : ℝ} (hκ : 0 < κ) (hsupp : ν (Set.Icc l r)ᶜ = 0) (hrl : r - l ≤ κ)
    (ha : a ≠ ∫ θ : ℝ, θ ∂ν) :
    (∫⁻ θ : ℝ, ENNReal.ofReal (huberLoss κ ((∫ t : ℝ, t ∂ν) - θ)) ∂ν) <
      ∫⁻ θ : ℝ, ENNReal.ofReal (huberLoss κ (a - θ)) ∂ν := by
  set m : ℝ := ∫ θ : ℝ, θ ∂ν
  have hm_mem : m ∈ Set.Icc l r := integral_mem_Icc_of_supported_Icc hsupp
  have hm_int : Integrable (fun θ : ℝ ↦ huberLoss κ (m - θ)) ν :=
    integrable_huberLoss_of_supported_Icc hκ.le hsupp m
  have ha_int : Integrable (fun θ : ℝ ↦ huberLoss κ (a - θ)) ν :=
    integrable_huberLoss_of_supported_Icc hκ.le hsupp a
  have hreal_lt :
      (∫ θ : ℝ, huberLoss κ (m - θ) ∂ν) < ∫ θ : ℝ, huberLoss κ (a - θ) ∂ν := by
    by_cases ha_mem : a ∈ Set.Icc l r
    · have hm_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl hm_mem
      have ha_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl ha_mem
      have hpos : 0 < (1 / 2 : ℝ) * (a - m) ^ 2 := by
        have hne : a - m ≠ 0 := sub_ne_zero.mpr ha
        positivity
      rw [hm_eq.1, hm_eq.2, ha_eq.1, ha_eq.2, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
      linarith
    · simp only [Set.mem_Icc, not_and_or, not_le] at ha_mem
      rcases ha_mem with hal | hra
      · have hl_mem : l ∈ Set.Icc l r := ⟨le_rfl, hm_mem.1.trans hm_mem.2⟩
        have hm_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl hm_mem
        have hl_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl hl_mem
        have hle_l :
            (∫ θ : ℝ, huberLoss κ (m - θ) ∂ν) ≤ ∫ θ : ℝ, huberLoss κ (l - θ) ∂ν := by
          rw [hm_eq.1, hm_eq.2, hl_eq.1, hl_eq.2, sub_self, zero_pow two_ne_zero, mul_zero,
            zero_add]
          linarith [sq_nonneg (l - m)]
        exact hle_l.trans_lt (integral_huberLoss_l_lt_of_lt hκ hsupp hal)
      · have hr_mem : r ∈ Set.Icc l r := ⟨hm_mem.1.trans hm_mem.2, le_rfl⟩
        have hm_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl hm_mem
        have hr_eq := integral_huberLoss_eq_half_sq_of_mem_Icc hsupp hrl hr_mem
        have hle_r :
            (∫ θ : ℝ, huberLoss κ (m - θ) ∂ν) ≤ ∫ θ : ℝ, huberLoss κ (r - θ) ∂ν := by
          rw [hm_eq.1, hm_eq.2, hr_eq.1, hr_eq.2, sub_self, zero_pow two_ne_zero, mul_zero,
            zero_add]
          linarith [sq_nonneg (r - m)]
        exact hle_r.trans_lt (integral_huberLoss_r_lt_of_gt hκ hsupp hra)
  rw [← ofReal_integral_eq_lintegral_ofReal hm_int
      (Eventually.of_forall fun θ ↦ huberLoss_nonneg hκ.le _),
    ← ofReal_integral_eq_lintegral_ofReal ha_int
      (Eventually.of_forall fun θ ↦ huberLoss_nonneg hκ.le _)]
  have hm_nonneg : 0 ≤ ∫ θ : ℝ, huberLoss κ (m - θ) ∂ν :=
    integral_nonneg fun θ ↦ huberLoss_nonneg hκ.le _
  exact (ENNReal.ofReal_lt_ofReal_iff (hm_nonneg.trans_lt hreal_lt)).mpr hreal_lt

/-! ### Proposition 7: bounded posterior residuals (`\label{prop:huber-collapse}`) -/

/-- Bounded posterior residuals (`\label{prop:huber-collapse}`, Proposition 7): if for $P_X$-a.e.
$x$ the posterior $\Pi_x$ is supported on a closed interval of length at most $\bar\kappa > 0$
and $\mathscr{D}$ contains the posterior-mean rule $\delta_{\mathrm{mean}}$, then every canonical
Huber loss $L_\kappa$ with $\kappa \ge \bar\kappa$ has $\mathcal{O}_\Pi(L_\kappa) =
\{\delta_{\mathrm{mean}}\}$, so all scaled thresholds $\{c L_\kappa : c > 0, \kappa \ge
\bar\kappa\}$ collapse into a single compatibility component. -/
theorem prop_huber_bounded_posterior_collapse {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} {π_post : 𝒳 → Measure ℝ} {D : Set (DecisionRuleAE P_X ℝ)}
    {κbar : ℝ} (hκbar : 0 < κbar)
    (hprob : ∀ᵐ x ∂P_X, IsProbabilityMeasure (π_post x))
    (hsupp : ∀ᵐ x ∂P_X, ∃ l r : ℝ, l ≤ r ∧ r - l ≤ κbar ∧ (π_post x) (Set.Icc l r)ᶜ = 0)
    {δ_mean : DecisionRule 𝒳 ℝ} (hD : δ_mean.toAE P_X ∈ D)
    (hmean : ∀ᵐ x ∂P_X, δ_mean x = ∫ θ : ℝ, θ ∂(π_post x)) :
    (∀ {κ : ℝ} (hκ : 0 < κ), κbar ≤ κ →
      posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ hκ) =
        {δ_mean.toAE P_X}) ∧
    (∀ {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ'), κbar ≤ κ → κbar ≤ κ' →
      posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ hκ) =
        posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ' hκ') ∧
      IsCompatible (posteriorBayesOptimality P_X π_post D)
        (canonicalHuberLoss κ hκ) (canonicalHuberLoss κ' hκ')) ∧
    (∃ c : (compatibilityGraph (posteriorBayesOptimality P_X π_post D)
        CanonicalHuberCone).ConnectedComponent,
      ∀ {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : 0 < s), κbar ≤ κ →
        (canonicalHuberLoss κ hκ).smulPos s hs ∈
          componentSet (posteriorBayesOptimality P_X π_post D) CanonicalHuberCone c) := by
  have hsing : ∀ {κ : ℝ} (hκ : 0 < κ), κbar ≤ κ →
      posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ hκ) =
        {δ_mean.toAE P_X} := by
    intro κ hκ hκ_le
    ext d
    refine DecisionRuleAE.inductionOn d fun δ ↦ ?_
    rw [Set.mem_singleton_iff]
    constructor
    · rw [toAE_mem_posteriorBayesOptimality_iff]
      rintro ⟨_, hmin⟩
      rw [DecisionRule.toAE_eq_iff]
      filter_upwards [hprob, hsupp, hmean, hmin] with x hxprob hxsupp hxmean hxmin
      have : IsProbabilityMeasure (π_post x) := hxprob
      obtain ⟨l, r, _, hrl, hxIcc⟩ := hxsupp
      by_contra hne
      have hne' : δ x ≠ ∫ θ : ℝ, θ ∂(π_post x) := by rwa [← hxmean]
      have hlt := lintegral_huberLoss_mean_lt hκ hxIcc (hrl.trans hκ_le) hne'
      have hle := hxmin (δ_mean x)
      simp only [posteriorRisk_def, canonicalHuberLoss_apply] at hle
      rw [hxmean] at hle
      exact (not_le_of_gt hlt) hle
    · intro heq
      rw [heq, toAE_mem_posteriorBayesOptimality_iff]
      refine ⟨hD, ?_⟩
      filter_upwards [hprob, hsupp, hmean] with x hxprob hxsupp hxmean a
      have : IsProbabilityMeasure (π_post x) := hxprob
      obtain ⟨l, r, _, hrl, hxIcc⟩ := hxsupp
      simp only [posteriorRisk_def, canonicalHuberLoss_apply]
      rw [hxmean]
      by_cases ha : a = ∫ θ : ℝ, θ ∂(π_post x)
      · rw [ha]
      · exact (lintegral_huberLoss_mean_lt hκ hxIcc (hrl.trans hκ_le) ha).le
  refine ⟨hsing, ?_, ?_⟩
  · intro κ κ' hκ hκ' hκ_le hκ'_le
    have hO : posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ hκ) =
        {δ_mean.toAE P_X} := hsing hκ hκ_le
    have hO' : posteriorBayesOptimality P_X π_post D (canonicalHuberLoss κ' hκ') =
        {δ_mean.toAE P_X} := hsing hκ' hκ'_le
    refine ⟨hO.trans hO'.symm, ?_⟩
    rw [isCompatible_iff, hO, hO']
    exact ⟨δ_mean.toAE P_X, rfl, rfl⟩
  · let O := posteriorBayesOptimality P_X π_post D
    let L₀ := canonicalHuberLoss κbar hκbar
    have hL₀ : L₀ ∈ CanonicalHuberCone :=
      canonicalHuberRay_subset_cone κbar hκbar (canonicalHuberLoss_mem_canonicalHuberRay κbar hκbar)
    let c := (compatibilityGraph O CanonicalHuberCone).connectedComponentMk ⟨L₀, hL₀⟩
    refine ⟨c, fun {κ} hκ {s} hs hκ_le ↦ ?_⟩
    let L := (canonicalHuberLoss κ hκ).smulPos s hs
    have hL : L ∈ CanonicalHuberCone :=
      mem_canonicalHuberCone_iff.mpr ⟨κ, hκ, s, hs, rfl⟩
    refine mem_componentSet_iff.mpr ⟨hL, ?_⟩
    by_cases hEq : (⟨L, hL⟩ : ↥CanonicalHuberCone) = ⟨L₀, hL₀⟩
    · rw [hEq]
    · have hOL : O L = {δ_mean.toAE P_X} := by
        change posteriorBayesOptimality P_X π_post D ((canonicalHuberLoss κ hκ).smulPos s hs) = _
        rw [isScaleInvariant_iff.mp (isScaleInvariant_posteriorBayesOptimality P_X π_post D)
          (canonicalHuberLoss κ hκ) s hs]
        exact hsing hκ hκ_le
      have hOL₀ : O L₀ = {δ_mean.toAE P_X} := hsing hκbar le_rfl
      have hadj : (compatibilityGraph O CanonicalHuberCone).Adj ⟨L, hL⟩ ⟨L₀, hL₀⟩ :=
        compatibilityGraph_adj.mpr ⟨hEq, δ_mean.toAE P_X, by rw [hOL]; rfl, by rw [hOL₀]; rfl⟩
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj

/-! ### Unconditional non-vacuity witness (`\label{prop:huber-collapse}`) -/

private theorem integral_id_uniform_Icc_shift (x : ℝ) :
    ∫ θ : ℝ, θ ∂(volume.restrict (Set.Icc x (x + 1))) = x + 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t _ ↦ by
    have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
    simpa only [sq, Pi.mul_apply, id_eq, show (1 * t + t * 1) / 2 = t by ring] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable x (x + 1))]
  ring

/-- Unconditional non-vacuity witness instantiating Proposition 7
(`prop_huber_bounded_posterior_collapse`) on $P_X = \mathrm{Unif}[0, 1]$,
$\Pi_x = \mathrm{Unif}[x, x + 1]$ ($\bar\kappa = 1$), $\mathscr{D} = \mathrm{Set.univ}$, and
$\delta_{\mathrm{mean}}(x) = x + 1/2$, showing in particular that $L_1$ and $L_2$ share the
unique optimal rule $\delta_{\mathrm{mean}}$ and lie in the same compatibility component. -/
theorem exists_huber_collapse_witness :
    ∃ (P_X : Measure ℝ) (π_post : ℝ → Measure ℝ) (D : Set (DecisionRuleAE P_X ℝ))
      (δ_mean : DecisionRule ℝ ℝ),
      IsProbabilityMeasure P_X ∧
      (∀ x : ℝ, IsProbabilityMeasure (π_post x)) ∧
      (∀ x : ℝ, (π_post x) (Set.Icc x (x + 1))ᶜ = 0) ∧
      δ_mean.toAE P_X ∈ D ∧
      (∀ x : ℝ, δ_mean x = ∫ θ : ℝ, θ ∂(π_post x)) ∧
      posteriorBayesOptimality P_X π_post D (canonicalHuberLoss 1 zero_lt_one) =
        {δ_mean.toAE P_X} ∧
      posteriorBayesOptimality P_X π_post D (canonicalHuberLoss 2 zero_lt_two) =
        {δ_mean.toAE P_X} ∧
      IsCompatible (posteriorBayesOptimality P_X π_post D)
        (canonicalHuberLoss 1 zero_lt_one) (canonicalHuberLoss 2 zero_lt_two) ∧
      ∃ c : (compatibilityGraph (posteriorBayesOptimality P_X π_post D)
          CanonicalHuberCone).ConnectedComponent,
        canonicalHuberLoss 1 zero_lt_one ∈
          componentSet (posteriorBayesOptimality P_X π_post D) CanonicalHuberCone c ∧
        canonicalHuberLoss 2 zero_lt_two ∈
          componentSet (posteriorBayesOptimality P_X π_post D) CanonicalHuberCone c := by
  let P_X : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hPX : IsProbabilityMeasure P_X :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let π_post : ℝ → Measure ℝ := fun x ↦ volume.restrict (Set.Icc x (x + 1))
  have hprob : ∀ x : ℝ, IsProbabilityMeasure (π_post x) := fun x ↦
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hsupp : ∀ x : ℝ, (π_post x) (Set.Icc x (x + 1))ᶜ = 0 := fun x ↦ by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  let D : Set (DecisionRuleAE P_X ℝ) := Set.univ
  let δ_mean : DecisionRule ℝ ℝ :=
    ⟨fun x ↦ x + 1 / 2, measurable_id.add measurable_const⟩
  have hD : δ_mean.toAE P_X ∈ D := Set.mem_univ _
  have hmean : ∀ x : ℝ, δ_mean x = ∫ θ : ℝ, θ ∂(π_post x) := fun x ↦ by
    change x + 1 / 2 = ∫ θ : ℝ, θ ∂(volume.restrict (Set.Icc x (x + 1)))
    rw [integral_id_uniform_Icc_shift x]
  obtain ⟨hsing, hcompat, c, hc⟩ := prop_huber_bounded_posterior_collapse (P_X := P_X)
    (π_post := π_post) (D := D) (κbar := 1) zero_lt_one
    (Eventually.of_forall hprob)
    (Eventually.of_forall fun x ↦ ⟨x, x + 1, by linarith, by linarith, hsupp x⟩)
    hD (Eventually.of_forall hmean)
  have h1 : posteriorBayesOptimality P_X π_post D (canonicalHuberLoss 1 zero_lt_one) =
      {δ_mean.toAE P_X} := hsing zero_lt_one le_rfl
  have h2 : posteriorBayesOptimality P_X π_post D (canonicalHuberLoss 2 zero_lt_two) =
      {δ_mean.toAE P_X} := hsing zero_lt_two (by norm_num)
  have h12 : IsCompatible (posteriorBayesOptimality P_X π_post D)
      (canonicalHuberLoss 1 zero_lt_one) (canonicalHuberLoss 2 zero_lt_two) :=
    (hcompat zero_lt_one zero_lt_two le_rfl (by norm_num)).2
  have hsmul1 : (canonicalHuberLoss 1 zero_lt_one).smulPos 1 zero_lt_one =
      canonicalHuberLoss 1 zero_lt_one := by ext θ a; simp
  have hsmul2 : (canonicalHuberLoss 2 zero_lt_two).smulPos 1 zero_lt_one =
      canonicalHuberLoss 2 zero_lt_two := by ext θ a; simp
  refine ⟨P_X, π_post, D, δ_mean, hPX, hprob, hsupp, hD, hmean, h1, h2, h12, c, ?_, ?_⟩
  · simpa only [hsmul1] using hc zero_lt_one zero_lt_one le_rfl
  · simpa only [hsmul2] using hc zero_lt_two zero_lt_one (by norm_num)

end Papers.arxiv_2507_12447
