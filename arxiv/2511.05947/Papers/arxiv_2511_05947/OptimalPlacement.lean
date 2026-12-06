module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huimin Hu, Ruihong Jiang, Yanqing Xu,
Jiarui Ma, Fang Fang, "Average AoI in Pinching Antenna-assisted WPCNs with Probabilistic
LoS Blockage", arXiv:2511.05947 (v1), https://arxiv.org/abs/2511.05947.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_05947.ChannelModel
public import Papers.arxiv_2511_05947.AverageAoI

/-!
# Optimal PA Placement, Monotonicity, and Section IV Benchmark

This module formalizes the one-dimensional pinching-antenna (PA) placement optimization problem
(Eq. (18), `AoI_PA_WPCN.tex:386-391`), analytical monotonicity properties in blockage density
$\beta$, capacitor capacity $B_{\max}$, and PA-to-device distance $d(x_p)$ (§IV, Figs. 4–5), and
concrete Section IV benchmark verifications and discrepancy counterexamples for `arXiv:2511.05947v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05947.IsOptimalPAPosition`,
  `Papers.arxiv_2511_05947.effectiveWaveguideDomain`,
  `Papers.arxiv_2511_05947.IsOptimalEffectivePAPosition`, and
  `Papers.arxiv_2511_05947.IsOptimalPAPositionEReal`: 1D PA placement optimality predicates on
  $[0, L]$, on the effective feasible domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$, and
  for extended-real objectives on $[0, L]$.
* `Papers.arxiv_2511_05947.requiredLosSlots_monotone_B_max`,
  `Papers.arxiv_2511_05947.requiredLosSlots_le_of_dist_le`,
  `Papers.arxiv_2511_05947.averageAoI_monotone_beta`,
  `Papers.arxiv_2511_05947.extendedAverageAoI_monotone_beta`,
  `Papers.arxiv_2511_05947.prop1QuotientAverageAoI_monotone_beta`,
  `Papers.arxiv_2511_05947.averageAoI_monotone_B_max`,
  `Papers.arxiv_2511_05947.prop1QuotientAverageAoI_monotone_B_max`,
  `Papers.arxiv_2511_05947.averageAoI_le_of_dist_le`,
  `Papers.arxiv_2511_05947.averageAoI_lt_of_dist_lt`,
  `Papers.arxiv_2511_05947.extendedAverageAoI_le_of_dist_le`,
  `Papers.arxiv_2511_05947.extendedAverageAoI_lt_of_dist_lt`, and
  `Papers.arxiv_2511_05947.prop1QuotientAverageAoI_le_of_dist_le`: monotonicity and strict
  distance monotonicity of the steady-state average AoI.
* `Papers.arxiv_2511_05947.isOptimalPAPositionEReal_closestWaveguidePos_extendedAverageAoI`,
  `Papers.arxiv_2511_05947.isOptimalPAPositionEReal_unique_closestWaveguidePos_extendedAverageAoI`,
  `Papers.arxiv_2511_05947.isOptimalEffectivePAPosition_closestWaveguidePos_averageAoI`,
  `Papers.arxiv_2511_05947.isOptimalEffectivePAPosition_unique_closestWaveguidePos_averageAoI`,
  `Papers.arxiv_2511_05947.isOptimalPAPosition_closestWaveguidePos_averageAoI`,
  `Papers.arxiv_2511_05947.isOptimalPAPosition_unique_closestWaveguidePos_averageAoI`, and
  `Papers.arxiv_2511_05947.isOptimalPAPosition_closestWaveguidePos_prop1QuotientAverageAoI`:
  global optimality and strict uniqueness of `closestWaveguidePos L x_u` on $[0, L]$.
* `Papers.arxiv_2511_05947.benchmark_paIotDist_le_maxEffectiveDist`,
  `Papers.arxiv_2511_05947.benchmark_isOptimalPAPosition_averageAoI`,
  `Papers.arxiv_2511_05947.benchmark_isOptimalPAPosition_unique_averageAoI`,
  `Papers.arxiv_2511_05947.benchmark_ae_tendsto_paIntervalIntegral_staircaseAoI_div`,
  `Papers.arxiv_2511_05947.benchmark_erratum_secondMomentInterArrivalSlots`,
  `Papers.arxiv_2511_05947.benchmark_erratum_averageAoI`, and
  `Papers.arxiv_2511_05947.benchmark_erratum_eq14_lhs`: Section IV benchmark instantiations and
  compiling discrepancy counterexamples.

## Source correspondence

* §III, Eq. (18) (`AoI_PA_WPCN.tex:386-391`) and §IV (`AoI_PA_WPCN.tex:416,437-441`):
  `IsOptimalPAPosition`, `effectiveWaveguideDomain`, `IsOptimalEffectivePAPosition`,
  `IsOptimalPAPositionEReal`, `isOptimalPAPositionEReal_closestWaveguidePos_extendedAverageAoI`,
  `isOptimalPAPositionEReal_unique_closestWaveguidePos_extendedAverageAoI`,
  `isOptimalEffectivePAPosition_closestWaveguidePos_averageAoI`,
  `isOptimalEffectivePAPosition_unique_closestWaveguidePos_averageAoI`,
  `isOptimalPAPosition_closestWaveguidePos_averageAoI`,
  `isOptimalPAPosition_unique_closestWaveguidePos_averageAoI`,
  `isOptimalPAPosition_closestWaveguidePos_prop1QuotientAverageAoI`.
* §IV, Figs. 4–5 (`AoI_PA_WPCN.tex:323-335,396-441`):
  `averageAoI_monotone_beta`, `averageAoI_monotone_B_max`, `averageAoI_le_of_dist_le`,
  `averageAoI_lt_of_dist_lt`, `extendedAverageAoI_le_of_dist_le`,
  `extendedAverageAoI_lt_of_dist_lt`, Section IV benchmark parameters, and
  `benchmark_isOptimalPAPosition_averageAoI`.
* Eqs. (14), (16), (17) (`AoI_PA_WPCN.tex:309,350-351,367-368`):
  `benchmark_erratum_secondMomentInterArrivalSlots`, `benchmark_erratum_averageAoI`,
  `benchmark_erratum_eq14_lhs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. 1D PA Position Optimization and Monotonicity Properties -/

/-- Optimal pinching-antenna position predicate along a waveguide of length $L$: $x_p^* \in [0, L]$
minimizes the objective $f$ over $[0, L]$. -/
@[nolint defsWithUnderscore]
def IsOptimalPAPosition (L : ℝ) (f : ℝ → ℝ) (x_star : ℝ) : Prop :=
  x_star ∈ Set.Icc 0 L ∧ ∀ x_p ∈ Set.Icc 0 L, f x_star ≤ f x_p

/-- Equivalence characterization of `IsOptimalPAPosition`. -/
@[simp, grind =]
theorem isOptimalPAPosition_iff (L : ℝ) (f : ℝ → ℝ) (x_star : ℝ) :
    IsOptimalPAPosition L f x_star ↔
      x_star ∈ Set.Icc 0 L ∧ ∀ x_p ∈ Set.Icc 0 L, f x_star ≤ f x_p :=
  Iff.rfl

/-- Effective feasible waveguide domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$ on which the
packet transmission success probability $p_{\mathrm{s}}(x_p)$ is strictly positive. -/
@[nolint defsWithUnderscore]
def effectiveWaveguideDomain (L B_max η D B Δ_T σ_sq x_u y_u h_w : ℝ) : Set ℝ :=
  {x_p ∈ Set.Icc 0 L | paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq}

/-- Unfolding definition of `effectiveWaveguideDomain`. -/
theorem effectiveWaveguideDomain_def (L B_max η D B Δ_T σ_sq x_u y_u h_w : ℝ) :
    effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w =
      {x_p ∈ Set.Icc 0 L | paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq} := by
  rfl

/-- Equivalence characterization of membership in `effectiveWaveguideDomain`. -/
theorem mem_effectiveWaveguideDomain_iff (L B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    x_p ∈ effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w ↔
      x_p ∈ Set.Icc 0 L ∧ paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq := by
  exact Iff.rfl

/-- Optimal pinching-antenna position predicate restricted to the effective feasible waveguide
domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$. -/
@[nolint defsWithUnderscore]
def IsOptimalEffectivePAPosition
    (L B_max η D B Δ_T σ_sq x_u y_u h_w : ℝ) (f : ℝ → ℝ) (x_star : ℝ) : Prop :=
  x_star ∈ effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w ∧
    ∀ x_p ∈ effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w, f x_star ≤ f x_p

/-- Equivalence characterization of `IsOptimalEffectivePAPosition`. -/
theorem isOptimalEffectivePAPosition_iff
    (L B_max η D B Δ_T σ_sq x_u y_u h_w : ℝ) (f : ℝ → ℝ) (x_star : ℝ) :
    IsOptimalEffectivePAPosition L B_max η D B Δ_T σ_sq x_u y_u h_w f x_star ↔
      x_star ∈ effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w ∧
        ∀ x_p ∈ effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w, f x_star ≤ f x_p := by
  exact Iff.rfl

/-- Optimal pinching-antenna position predicate along a waveguide $[0, L]$ for an extended-real
objective `f : ℝ → EReal` (taking value `⊤` outside $d(x_p) \le d_{\max}$). -/
@[nolint defsWithUnderscore]
def IsOptimalPAPositionEReal (L : ℝ) (f : ℝ → EReal) (x_star : ℝ) : Prop :=
  x_star ∈ Set.Icc 0 L ∧ ∀ x_p ∈ Set.Icc 0 L, f x_star ≤ f x_p

/-- Equivalence characterization of `IsOptimalPAPositionEReal`. -/
theorem isOptimalPAPositionEReal_iff (L : ℝ) (f : ℝ → EReal) (x_star : ℝ) :
    IsOptimalPAPositionEReal L f x_star ↔
      x_star ∈ Set.Icc 0 L ∧ ∀ x_p ∈ Set.Icc 0 L, f x_star ≤ f x_p := by
  exact Iff.rfl

private lemma aoi_core_ratio_decomp {p K : ℝ} (hp : p ≠ 0) (hpK : p + K ≠ 0) :
    K * (1 - p) / (p * (p + K)) + (p + K) * (2 - p) / p ^ 2 =
      ((1 - p) / p) * (1 + K / (p + K)) + (2 - p) * K / p ^ 2 + 1 / p := by
  field_simp [hp, hpK]
  ring

private lemma aoi_core_ratio_le_of_le {p₁ p₂ K₁ K₂ : ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1)
    (hK₂ : 0 ≤ K₂) (hK : K₂ ≤ K₁) :
    K₂ * (1 - p₂) / (p₂ * (p₂ + K₂)) + (p₂ + K₂) * (2 - p₂) / p₂ ^ 2 ≤
      K₁ * (1 - p₁) / (p₁ * (p₁ + K₁)) + (p₁ + K₁) * (2 - p₁) / p₁ ^ 2 := by
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp₁ hp
  have hpK₂_pos : 0 < p₂ + K₂ := add_pos_of_pos_of_nonneg hp₂_pos hK₂
  have hK₁_nonneg : 0 ≤ K₁ := le_trans hK₂ hK
  have hpK₁_pos : 0 < p₁ + K₁ := add_pos_of_pos_of_nonneg hp₁ hK₁_nonneg
  rw [aoi_core_ratio_decomp hp₂_pos.ne' hpK₂_pos.ne',
    aoi_core_ratio_decomp hp₁.ne' hpK₁_pos.ne']
  have h1 : (1 - p₂) / p₂ ≤ (1 - p₁) / p₁ := by
    rw [div_le_div_iff₀ hp₂_pos hp₁]
    nlinarith
  have h2 : 1 + K₂ / (p₂ + K₂) ≤ 1 + K₁ / (p₁ + K₁) := by
    have hdiv : K₂ / (p₂ + K₂) ≤ K₁ / (p₁ + K₁) := by
      rw [div_le_div_iff₀ hpK₂_pos hpK₁_pos]
      nlinarith
    linarith
  have h12 : ((1 - p₂) / p₂) * (1 + K₂ / (p₂ + K₂)) ≤
      ((1 - p₁) / p₁) * (1 + K₁ / (p₁ + K₁)) := by
    apply mul_le_mul h1 h2
    · positivity
    · exact div_nonneg (by linarith) (le_of_lt hp₁)
  have h3 : (2 - p₂) * K₂ / p₂ ^ 2 ≤ (2 - p₁) * K₁ / p₁ ^ 2 := by
    have hnum : (2 - p₂) * K₂ ≤ (2 - p₁) * K₁ := by
      apply mul_le_mul (by linarith) hK hK₂ (by linarith)
    have hden : p₁ ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ (le_of_lt hp₁) hp 2
    exact div_le_div₀ (mul_nonneg (by linarith) hK₁_nonneg) hnum (sq_pos_of_pos hp₁) hden
  have h4 : 1 / p₂ ≤ 1 / p₁ := one_div_le_one_div_of_le hp₁ hp
  linarith

private lemma aoi_core_ratio_lt_of_lt {p₁ p₂ K₁ K₂ : ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hp₂ : p₂ ≤ 1)
    (hK₂ : 0 ≤ K₂) (hK : K₂ ≤ K₁) :
    K₂ * (1 - p₂) / (p₂ * (p₂ + K₂)) + (p₂ + K₂) * (2 - p₂) / p₂ ^ 2 <
      K₁ * (1 - p₁) / (p₁ * (p₁ + K₁)) + (p₁ + K₁) * (2 - p₁) / p₁ ^ 2 := by
  have hp₂_pos : 0 < p₂ := lt_trans hp₁ hp
  have hpK₂_pos : 0 < p₂ + K₂ := add_pos_of_pos_of_nonneg hp₂_pos hK₂
  have hK₁_nonneg : 0 ≤ K₁ := le_trans hK₂ hK
  have hpK₁_pos : 0 < p₁ + K₁ := add_pos_of_pos_of_nonneg hp₁ hK₁_nonneg
  rw [aoi_core_ratio_decomp hp₂_pos.ne' hpK₂_pos.ne',
    aoi_core_ratio_decomp hp₁.ne' hpK₁_pos.ne']
  have h1 : (1 - p₂) / p₂ ≤ (1 - p₁) / p₁ := by
    rw [div_le_div_iff₀ hp₂_pos hp₁]
    nlinarith
  have h2 : 1 + K₂ / (p₂ + K₂) ≤ 1 + K₁ / (p₁ + K₁) := by
    have hdiv : K₂ / (p₂ + K₂) ≤ K₁ / (p₁ + K₁) := by
      rw [div_le_div_iff₀ hpK₂_pos hpK₁_pos]
      nlinarith
    linarith
  have h12 : ((1 - p₂) / p₂) * (1 + K₂ / (p₂ + K₂)) ≤
      ((1 - p₁) / p₁) * (1 + K₁ / (p₁ + K₁)) := by
    apply mul_le_mul h1 h2
    · positivity
    · exact div_nonneg (by linarith) (le_of_lt hp₁)
  have h3 : (2 - p₂) * K₂ / p₂ ^ 2 ≤ (2 - p₁) * K₁ / p₁ ^ 2 := by
    have hnum : (2 - p₂) * K₂ ≤ (2 - p₁) * K₁ := by
      apply mul_le_mul (by linarith) hK hK₂ (by linarith)
    have hden : p₁ ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ (le_of_lt hp₁) (le_of_lt hp) 2
    exact div_le_div₀ (mul_nonneg (by linarith) hK₁_nonneg) hnum (sq_pos_of_pos hp₁) hden
  have h4 : 1 / p₂ < 1 / p₁ := one_div_lt_one_div_of_lt hp₁ hp
  linarith

private lemma aoi_extra_term_le_of_le {p₁ p₂ K₁ K₂ : ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hK₂ : 0 ≤ K₂) (hK : K₂ ≤ K₁) :
    K₂ ^ 2 / (p₂ * (p₂ + K₂)) ≤ K₁ ^ 2 / (p₁ * (p₁ + K₁)) := by
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp₁ hp
  have hK₁_nonneg : 0 ≤ K₁ := le_trans hK₂ hK
  have hden₂ : 0 < p₂ * (p₂ + K₂) := mul_pos hp₂_pos (add_pos_of_pos_of_nonneg hp₂_pos hK₂)
  have hden₁ : 0 < p₁ * (p₁ + K₁) := mul_pos hp₁ (add_pos_of_pos_of_nonneg hp₁ hK₁_nonneg)
  rw [div_le_div_iff₀ hden₂ hden₁]
  have hsqK : K₂ ^ 2 ≤ K₁ ^ 2 := pow_le_pow_left₀ hK₂ hK 2
  have hsqp : p₁ ^ 2 ≤ p₂ ^ 2 := pow_le_pow_left₀ (le_of_lt hp₁) hp 2
  have hterm1 : K₂ ^ 2 * p₁ ^ 2 ≤ K₁ ^ 2 * p₂ ^ 2 :=
    mul_le_mul hsqK hsqp (sq_nonneg p₁) (sq_nonneg K₁)
  have hKp : K₂ * p₁ ≤ K₁ * p₂ :=
    mul_le_mul hK hp (le_of_lt hp₁) hK₁_nonneg
  have hterm2 : (K₂ * K₁) * (K₂ * p₁) ≤ (K₂ * K₁) * (K₁ * p₂) :=
    mul_le_mul_of_nonneg_left hKp (mul_nonneg hK₂ hK₁_nonneg)
  linarith

/-- Increasing the blockage density parameter $\beta$ increases the true steady-state average AoI
`averageAoI` inside the effective transmission region $d(x_p) \le d_{\max}$. -/
theorem averageAoI_monotone_beta
    {β₁ β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hΔ : 0 ≤ Δ_T)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoI β₁ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      averageAoI β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [averageAoI_def, averageAoI_def,
    txSuccessProb_eq_losProb_of_dist_le β₁ hd, txSuccessProb_eq_losProb_of_dist_le β₂ hd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcore := aoi_core_ratio_le_of_le
    (losProb_pos β₂ x_p x_u y_u h_w)
    (losProb_antitone_beta hβ x_p x_u y_u h_w)
    (losProb_le_one hβ₁ x_p x_u y_u h_w)
    (Nat.cast_nonneg (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w))
    le_rfl
  simp only [sq] at hcore
  linarith

/-- Increasing the blockage density parameter $\beta$ increases `prop1QuotientAverageAoI` inside
the effective transmission region $d(x_p) \le d_{\max}$. -/
theorem prop1QuotientAverageAoI_monotone_beta
    {β₁ β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hΔ : 0 ≤ Δ_T)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    prop1QuotientAverageAoI β₁ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      prop1QuotientAverageAoI β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  have h1 := averageAoI_monotone_beta (η_eh := η_eh) (P_w := P_w) hβ₁ hβ hΔ hd
  have hextra : (Δ_T / 2) *
      ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
        (losProb β₁ x_p x_u y_u h_w *
          (losProb β₁ x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)))) ≤
      (Δ_T / 2) *
      ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
        (losProb β₂ x_p x_u y_u h_w *
          (losProb β₂ x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact aoi_extra_term_le_of_le
      (losProb_pos β₂ x_p x_u y_u h_w)
      (losProb_antitone_beta hβ x_p x_u y_u h_w)
      (Nat.cast_nonneg _)
      le_rfl
  linarith [prop1QuotientAverageAoI_sub_averageAoI β₁ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w,
    prop1QuotientAverageAoI_sub_averageAoI β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w]

/-- Increasing the capacitor capacity $B_{\max}$ increases the required LoS charging slot count
`requiredLosSlots` for nonnegative energy-harvesting parameters. -/
theorem requiredLosSlots_monotone_B_max
    {B_max₁ B_max₂ η_eh P_w η Δ_T : ℝ} (hB : B_max₁ ≤ B_max₂)
    (hden : 0 ≤ η_eh * P_w * η * Δ_T) (x_p x_u y_u h_w : ℝ) :
    requiredLosSlots B_max₁ η_eh P_w η Δ_T x_p x_u y_u h_w ≤
      requiredLosSlots B_max₂ η_eh P_w η Δ_T x_p x_u y_u h_w := by
  rw [requiredLosSlots_def, requiredLosSlots_def]
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hden
  exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)

/-- Increasing the PA-to-IoT Euclidean distance increases the required LoS charging slot count
`requiredLosSlots` for nonnegative capacitor capacity and energy-harvesting parameters. -/
theorem requiredLosSlots_le_of_dist_le
    {B_max η_eh P_w η Δ_T x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hB : 0 ≤ B_max) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w) :
    requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w ≤
      requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w := by
  rw [requiredLosSlots_def, requiredLosSlots_def]
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hden
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (paIotDist_nonneg _ _ _ _) hd 2) hB

/-- Increasing the capacitor capacity $B_{\max}$ increases the steady-state average AoI
`averageAoI` whenever the PA position lies within the effective transmission region for both
capacities. -/
theorem averageAoI_monotone_B_max
    {β B_max₁ B_max₂ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : B_max₁ ≤ B_max₂) (hΔ : 0 ≤ Δ_T)
    (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd₁ : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max₁ η D B Δ_T σ_sq)
    (hd₂ : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max₂ η D B Δ_T σ_sq) :
    averageAoI β B_max₁ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      averageAoI β B_max₂ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [averageAoI_def, averageAoI_def,
    txSuccessProb_eq_losProb_of_dist_le β hd₁, txSuccessProb_eq_losProb_of_dist_le β hd₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hK : (requiredLosSlots B_max₁ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ≤
      (requiredLosSlots B_max₂ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :=
    Nat.cast_le.mpr (requiredLosSlots_monotone_B_max hB hden x_p x_u y_u h_w)
  have hcore := aoi_core_ratio_le_of_le
    (losProb_pos β x_p x_u y_u h_w)
    le_rfl
    (losProb_le_one hβ x_p x_u y_u h_w)
    (Nat.cast_nonneg _)
    hK
  simp only [sq] at hcore
  linarith

/-- Increasing the capacitor capacity $B_{\max}$ increases `prop1QuotientAverageAoI` whenever the
PA position lies within the effective transmission region for both capacities. -/
theorem prop1QuotientAverageAoI_monotone_B_max
    {β B_max₁ B_max₂ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : B_max₁ ≤ B_max₂) (hΔ : 0 ≤ Δ_T)
    (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd₁ : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max₁ η D B Δ_T σ_sq)
    (hd₂ : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max₂ η D B Δ_T σ_sq) :
    prop1QuotientAverageAoI β B_max₁ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      prop1QuotientAverageAoI β B_max₂ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  have h1 := averageAoI_monotone_B_max hβ hB hΔ hden hd₁ hd₂
  have hK : (requiredLosSlots B_max₁ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ≤
      (requiredLosSlots B_max₂ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :=
    Nat.cast_le.mpr (requiredLosSlots_monotone_B_max hB hden x_p x_u y_u h_w)
  have hextra : (Δ_T / 2) *
      ((requiredLosSlots B_max₁ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
        (losProb β x_p x_u y_u h_w *
          (losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max₁ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)))) ≤
      (Δ_T / 2) *
      ((requiredLosSlots B_max₂ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
        (losProb β x_p x_u y_u h_w *
          (losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max₂ η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact aoi_extra_term_le_of_le (losProb_pos β x_p x_u y_u h_w) le_rfl (Nat.cast_nonneg _) hK
  linarith [prop1QuotientAverageAoI_sub_averageAoI β B_max₁ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w,
    prop1QuotientAverageAoI_sub_averageAoI β B_max₂ η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w]

/-- Inside the effective transmission region $d(x_p) \le d_{\max}$, a pinching-antenna position
closer to the IoT device achieves at most as large a steady-state average AoI `averageAoI`. -/
theorem averageAoI_le_of_dist_le
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w)
    (hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w ≤
      averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  have hd₁ : paIotDist x_p₁ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq :=
    le_trans hd hd₂
  rw [averageAoI_def, averageAoI_def,
    txSuccessProb_eq_losProb_of_dist_le β hd₁, txSuccessProb_eq_losProb_of_dist_le β hd₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hK : (requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w : ℝ) ≤
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w : ℝ) :=
    Nat.cast_le.mpr (requiredLosSlots_le_of_dist_le hB hden hd)
  have hcore := aoi_core_ratio_le_of_le
    (losProb_pos β x_p₂ x_u y_u h_w)
    (losProb_le_of_dist_le hβ hd)
    (losProb_le_one hβ x_p₁ x_u y_u h_w)
    (Nat.cast_nonneg _)
    hK
  simp only [sq] at hcore
  linarith

/-- Inside the effective transmission region $d(x_p) \le d_{\max}$, when $\beta > 0$ and
$\Delta_T > 0$, a strictly closer pinching-antenna position achieves a strictly smaller
steady-state average AoI `averageAoI`. -/
theorem averageAoI_lt_of_dist_lt
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 < β) (hB : 0 ≤ B_max) (hΔ : 0 < Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w < paIotDist x_p₂ x_u y_u h_w)
    (hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w <
      averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  have hd₁ : paIotDist x_p₁ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq :=
    le_trans hd.le hd₂
  rw [averageAoI_def, averageAoI_def,
    txSuccessProb_eq_losProb_of_dist_le β hd₁, txSuccessProb_eq_losProb_of_dist_le β hd₂]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hK : (requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w : ℝ) ≤
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w : ℝ) :=
    Nat.cast_le.mpr (requiredLosSlots_le_of_dist_le hB hden hd.le)
  have hcore := aoi_core_ratio_lt_of_lt
    (losProb_pos β x_p₂ x_u y_u h_w)
    (losProb_lt_of_dist_lt hβ hd)
    (losProb_le_one hβ.le x_p₁ x_u y_u h_w)
    (Nat.cast_nonneg _)
    hK
  simp only [sq] at hcore
  linarith

/-- Inside the effective transmission region $d(x_p) \le d_{\max}$, a pinching-antenna position
closer to the IoT device achieves at most as large a value of `prop1QuotientAverageAoI`. -/
theorem prop1QuotientAverageAoI_le_of_dist_le
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w)
    (hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w ≤
      prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  have h1 := averageAoI_le_of_dist_le hβ hB hΔ hden hd hd₂
  have hK : (requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w : ℝ) ≤
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w : ℝ) :=
    Nat.cast_le.mpr (requiredLosSlots_le_of_dist_le hB hden hd)
  have hextra : (Δ_T / 2) *
      ((requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w : ℝ) ^ 2 /
        (losProb β x_p₁ x_u y_u h_w *
          (losProb β x_p₁ x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p₁ x_u y_u h_w : ℝ)))) ≤
      (Δ_T / 2) *
      ((requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w : ℝ) ^ 2 /
        (losProb β x_p₂ x_u y_u h_w *
          (losProb β x_p₂ x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p₂ x_u y_u h_w : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact aoi_extra_term_le_of_le
      (losProb_pos β x_p₂ x_u y_u h_w)
      (losProb_le_of_dist_le hβ hd)
      (Nat.cast_nonneg _)
      hK
  linarith [prop1QuotientAverageAoI_sub_averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w,
    prop1QuotientAverageAoI_sub_averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w]

/-- Whenever the waveguide interval $[0, L]$ ($L \ge 0$) lies inside the effective transmission
region $d(x_p) \le d_{\max}$, the projected user coordinate `closestWaveguidePos L x_u` is an
optimal pinching-antenna position on $[0, L]$ minimizing `averageAoI`. -/
theorem isOptimalPAPosition_closestWaveguidePos_averageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (heff : ∀ x_p ∈ Set.Icc 0 L,
      paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    IsOptimalPAPosition L
      (fun x_p ↦ averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_Icc hL x_u, fun x_p hx ↦
    averageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx y_u h_w) (heff x_p hx)⟩

/-- Whenever $\beta > 0$, $\Delta_T > 0$, and the waveguide interval $[0, L]$ ($L \ge 0$) lies
inside the effective transmission region $d(x_p) \le d_{\max}$, `closestWaveguidePos L x_u` is the
unique optimal pinching-antenna position on $[0, L]$ minimizing `averageAoI`. -/
theorem isOptimalPAPosition_unique_closestWaveguidePos_averageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w x_star : ℝ}
    (hL : 0 ≤ L) (hβ : 0 < β) (hB : 0 ≤ B_max) (hΔ : 0 < Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (heff : ∀ x_p ∈ Set.Icc 0 L,
      paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq)
    (hopt : IsOptimalPAPosition L
      (fun x_p ↦ averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) x_star) :
    x_star = closestWaveguidePos L x_u := by
  by_contra hne
  have hlt := averageAoI_lt_of_dist_lt hβ hB hΔ hden
    (paIotDist_closestWaveguidePos_lt_of_ne hopt.1 hne y_u h_w) (heff x_star hopt.1)
  have hle := hopt.2 (closestWaveguidePos L x_u) (closestWaveguidePos_mem_Icc hL x_u)
  linarith

/-- Whenever the waveguide interval $[0, L]$ ($L \ge 0$) lies inside the effective transmission
region $d(x_p) \le d_{\max}$, the projected user coordinate `closestWaveguidePos L x_u` is an
optimal pinching-antenna position on $[0, L]$ minimizing `prop1QuotientAverageAoI`. -/
theorem isOptimalPAPosition_closestWaveguidePos_prop1QuotientAverageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (heff : ∀ x_p ∈ Set.Icc 0 L,
      paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    IsOptimalPAPosition L
      (fun x_p ↦ prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_Icc hL x_u, fun x_p hx ↦
    prop1QuotientAverageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx y_u h_w) (heff x_p hx)⟩

/-- Increasing the blockage density parameter $\beta$ increases `extendedAverageAoI` across all
PA positions (with no restriction to the effective transmission range). -/
theorem extendedAverageAoI_monotone_beta
    {β₁ β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hΔ : 0 ≤ Δ_T) :
    extendedAverageAoI β₁ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≤
      extendedAverageAoI β₂ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  by_cases hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq
  · rw [extendedAverageAoI_eq_coe β₁ η_eh P_w hd, extendedAverageAoI_eq_coe β₂ η_eh P_w hd]
    exact_mod_cast averageAoI_monotone_beta hβ₁ hβ hΔ hd
  · rw [extendedAverageAoI_eq_top β₂ η_eh P_w (lt_of_not_ge hd)]
    exact le_top

/-- A PA position closer to the IoT device achieves at most as large an `extendedAverageAoI` across
the entire waveguide (taking value `⊤` outside $d(x_p) \le d_{\max}$). -/
theorem extendedAverageAoI_le_of_dist_le
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w) :
    extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w ≤
      extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  by_cases hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq
  · have hd₁ : paIotDist x_p₁ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq :=
      le_trans hd hd₂
    rw [extendedAverageAoI_eq_coe β η_eh P_w hd₁, extendedAverageAoI_eq_coe β η_eh P_w hd₂]
    exact_mod_cast averageAoI_le_of_dist_le hβ hB hΔ hden hd hd₂
  · rw [extendedAverageAoI_eq_top β η_eh P_w (lt_of_not_ge hd₂)]
    exact le_top

/-- When $\beta > 0$, $\Delta_T > 0$, and the closer position $x_{p,1}$ lies within the effective
transmission range $d(x_{p,1}) \le d_{\max}$, a strictly closer PA position achieves a strictly
smaller `extendedAverageAoI` (even if $x_{p,2}$ lies outside $d_{\max}$). -/
theorem extendedAverageAoI_lt_of_dist_lt
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 < β) (hB : 0 ≤ B_max) (hΔ : 0 < Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w < paIotDist x_p₂ x_u y_u h_w)
    (hd₁ : paIotDist x_p₁ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w <
      extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  rw [extendedAverageAoI_eq_coe β η_eh P_w hd₁]
  by_cases hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq
  · rw [extendedAverageAoI_eq_coe β η_eh P_w hd₂]
    exact_mod_cast averageAoI_lt_of_dist_lt hβ hB hΔ hden hd hd₂
  · rw [extendedAverageAoI_eq_top β η_eh P_w (lt_of_not_ge hd₂)]
    exact EReal.coe_lt_top _

/-- A PA position closer to the IoT device achieves at most as large an
`extendedProp1QuotientAverageAoI` across the entire waveguide. -/
theorem extendedProp1QuotientAverageAoI_le_of_dist_le
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_p₂ x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hd : paIotDist x_p₁ x_u y_u h_w ≤ paIotDist x_p₂ x_u y_u h_w) :
    extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₁ x_u y_u h_w ≤
      extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p₂ x_u y_u h_w := by
  by_cases hd₂ : paIotDist x_p₂ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq
  · have hd₁ : paIotDist x_p₁ x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq :=
      le_trans hd hd₂
    rw [extendedProp1QuotientAverageAoI_eq_coe β η_eh P_w hd₁,
      extendedProp1QuotientAverageAoI_eq_coe β η_eh P_w hd₂]
    exact_mod_cast prop1QuotientAverageAoI_le_of_dist_le hβ hB hΔ hden hd hd₂
  · rw [extendedProp1QuotientAverageAoI_eq_top β η_eh P_w (lt_of_not_ge hd₂)]
    exact le_top

/-- Whenever the effective feasible domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$ is
nonempty, the projected position `closestWaveguidePos L x_u` belongs to it. -/
theorem closestWaveguidePos_mem_effectiveWaveguideDomain
    {L B_max η D B Δ_T σ_sq x_u y_u h_w : ℝ} (hL : 0 ≤ L)
    (hne : (effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w).Nonempty) :
    closestWaveguidePos L x_u ∈
      effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w := by
  rcases hne with ⟨x₀, hx₀⟩
  exact ⟨closestWaveguidePos_mem_Icc hL x_u,
    le_trans (paIotDist_closestWaveguidePos_le hx₀.1 y_u h_w) hx₀.2⟩

/-- Whenever the effective feasible domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$ is
nonempty, `closestWaveguidePos L x_u` minimizes `averageAoI` over that effective domain. -/
theorem isOptimalEffectivePAPosition_closestWaveguidePos_averageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hne : (effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w).Nonempty) :
    IsOptimalEffectivePAPosition L B_max η D B Δ_T σ_sq x_u y_u h_w
      (fun x_p ↦ averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_effectiveWaveguideDomain hL hne, fun _ hx ↦
    averageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx.1 y_u h_w) hx.2⟩

/-- Whenever $\beta > 0$, $\Delta_T > 0$, and the effective feasible domain is nonempty,
`closestWaveguidePos L x_u` is the unique minimizer of `averageAoI` on that domain. -/
theorem isOptimalEffectivePAPosition_unique_closestWaveguidePos_averageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w x_star : ℝ}
    (hL : 0 ≤ L) (hβ : 0 < β) (hB : 0 ≤ B_max) (hΔ : 0 < Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hne : (effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w).Nonempty)
    (hopt : IsOptimalEffectivePAPosition L B_max η D B Δ_T σ_sq x_u y_u h_w
      (fun x_p ↦ averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) x_star) :
    x_star = closestWaveguidePos L x_u := by
  by_contra hne_pos
  have hlt := averageAoI_lt_of_dist_lt hβ hB hΔ hden
    (paIotDist_closestWaveguidePos_lt_of_ne hopt.1.1 hne_pos y_u h_w) hopt.1.2
  have hle := hopt.2 (closestWaveguidePos L x_u)
    (closestWaveguidePos_mem_effectiveWaveguideDomain hL hne)
  linarith

/-- Whenever the effective feasible domain $\{x_p \in [0, L] \mid d(x_p) \le d_{\max}\}$ is
nonempty, `closestWaveguidePos L x_u` minimizes `prop1QuotientAverageAoI` over that domain. -/
theorem isOptimalEffectivePAPosition_closestWaveguidePos_prop1QuotientAverageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hne : (effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w).Nonempty) :
    IsOptimalEffectivePAPosition L B_max η D B Δ_T σ_sq x_u y_u h_w
      (fun x_p ↦ prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_effectiveWaveguideDomain hL hne, fun _ hx ↦
    prop1QuotientAverageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx.1 y_u h_w) hx.2⟩

/-- Over the entire waveguide $[0, L]$ ($L \ge 0$), with no assumption restricting $[0, L]$ inside
$d_{\max}$, `closestWaveguidePos L x_u` is an optimal pinching-antenna position minimizing
`extendedAverageAoI` (Eq. (18), `AoI_PA_WPCN.tex:388`). -/
theorem isOptimalPAPositionEReal_closestWaveguidePos_extendedAverageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T) :
    IsOptimalPAPositionEReal L
      (fun x_p ↦ extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_Icc hL x_u, fun _ hx ↦
    extendedAverageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx y_u h_w)⟩

/-- Whenever $\beta > 0$, $\Delta_T > 0$, and at least one position in $[0, L]$ lies in the
effective transmission range $d(x_p) \le d_{\max}$, `closestWaveguidePos L x_u` is the unique
optimal pinching-antenna position on $[0, L]$ minimizing `extendedAverageAoI`. -/
theorem isOptimalPAPositionEReal_unique_closestWaveguidePos_extendedAverageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w x_star : ℝ}
    (hL : 0 ≤ L) (hβ : 0 < β) (hB : 0 ≤ B_max) (hΔ : 0 < Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T)
    (hne : (effectiveWaveguideDomain L B_max η D B Δ_T σ_sq x_u y_u h_w).Nonempty)
    (hopt : IsOptimalPAPositionEReal L
      (fun x_p ↦ extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      x_star) :
    x_star = closestWaveguidePos L x_u := by
  by_contra hne_pos
  have hc : paIotDist (closestWaveguidePos L x_u) x_u y_u h_w ≤
      maxEffectiveDist B_max η D B Δ_T σ_sq :=
    (closestWaveguidePos_mem_effectiveWaveguideDomain hL hne).2
  have hlt := extendedAverageAoI_lt_of_dist_lt hβ hB hΔ hden
    (paIotDist_closestWaveguidePos_lt_of_ne hopt.1 hne_pos y_u h_w) hc
  have hle := hopt.2 (closestWaveguidePos L x_u) (closestWaveguidePos_mem_Icc hL x_u)
  exact absurd hle hlt.not_ge

/-- Over the entire waveguide $[0, L]$ ($L \ge 0$), with no assumption restricting $[0, L]$ inside
$d_{\max}$, `closestWaveguidePos L x_u` minimizes `extendedProp1QuotientAverageAoI`. -/
theorem isOptimalPAPositionEReal_closestWaveguidePos_extendedProp1QuotientAverageAoI
    {L β B_max η_eh P_w η D B Δ_T σ_sq x_u y_u h_w : ℝ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hB : 0 ≤ B_max) (hΔ : 0 ≤ Δ_T) (hden : 0 ≤ η_eh * P_w * η * Δ_T) :
    IsOptimalPAPositionEReal L
      (fun x_p ↦ extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (closestWaveguidePos L x_u) :=
  ⟨closestWaveguidePos_mem_Icc hL x_u, fun _ hx ↦
    extendedProp1QuotientAverageAoI_le_of_dist_le hβ hB hΔ hden
      (paIotDist_closestWaveguidePos_le hx y_u h_w)⟩

/-! ### 2. Section IV Numerical Benchmark Verification and Discrepancy Counterexamples -/

/-- Waveguide length $L = 35\text{ m}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkWaveguideLength : ℝ := 35

/-- Unfolding definition of `benchmarkWaveguideLength`. -/
theorem benchmarkWaveguideLength_def : benchmarkWaveguideLength = 35 := by rfl

/-- Waveguide height $h_w = 10\text{ m}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkWaveguideHeight : ℝ := 10

/-- Unfolding definition of `benchmarkWaveguideHeight`. -/
theorem benchmarkWaveguideHeight_def : benchmarkWaveguideHeight = 10 := by rfl

/-- IoT device $x$-coordinate $x_u = 10\text{ m}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkUserX : ℝ := 10

/-- Unfolding definition of `benchmarkUserX`. -/
theorem benchmarkUserX_def : benchmarkUserX = 10 := by rfl

/-- IoT device $y$-coordinate $y_u = 3\text{ m}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkUserY : ℝ := 3

/-- Unfolding definition of `benchmarkUserY`. -/
theorem benchmarkUserY_def : benchmarkUserY = 3 := by rfl

/-- Time-slot duration $\Delta_T = 1\text{ s}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkSlotDuration : ℝ := 1

/-- Unfolding definition of `benchmarkSlotDuration`. -/
theorem benchmarkSlotDuration_def : benchmarkSlotDuration = 1 := by rfl

/-- Speed of light $c = 3 \times 10^8\text{ m/s}$ used in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkSpeedOfLight : ℝ := 300000000

/-- Unfolding definition of `benchmarkSpeedOfLight`. -/
theorem benchmarkSpeedOfLight_def : benchmarkSpeedOfLight = 300000000 := by rfl

/-- Carrier frequency $f_c = 28\text{ GHz} = 28 \times 10^9\text{ Hz}$ in the Section IV numerical
benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkCarrierFreq : ℝ := 28000000000

/-- Unfolding definition of `benchmarkCarrierFreq`. -/
theorem benchmarkCarrierFreq_def : benchmarkCarrierFreq = 28000000000 := by rfl

/-- Free-space antenna gain factor $\eta = (c / (4\pi f_c))^2$ in the Section IV numerical
benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkAntennaGain : ℝ :=
  antennaGainFactor benchmarkSpeedOfLight benchmarkCarrierFreq

/-- Unfolding definition of `benchmarkAntennaGain`. -/
theorem benchmarkAntennaGain_def :
    benchmarkAntennaGain = antennaGainFactor benchmarkSpeedOfLight benchmarkCarrierFreq := by
  rfl

/-- Transmit power $P_w = 10\text{ W}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkTransmitPower : ℝ := 10

/-- Unfolding definition of `benchmarkTransmitPower`. -/
theorem benchmarkTransmitPower_def : benchmarkTransmitPower = 10 := by rfl

/-- Energy conversion efficiency $\eta_{\mathrm{eh}} = 0.7$ in the Section IV numerical benchmark.
-/
@[nolint defsWithUnderscore]
def benchmarkEhEfficiency : ℝ := 7 / 10

/-- Unfolding definition of `benchmarkEhEfficiency`. -/
theorem benchmarkEhEfficiency_def : benchmarkEhEfficiency = 7 / 10 := by rfl

/-- Capacitor capacity $B_{\max} = 2^{-5}\text{ J} = 1 / 32\text{ J}$ in the Section IV numerical
benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkBatteryCapacity : ℝ := 1 / 32

/-- Unfolding definition of `benchmarkBatteryCapacity`. -/
theorem benchmarkBatteryCapacity_def : benchmarkBatteryCapacity = 1 / 32 := by rfl

/-- Packet data size $D = 1000\text{ bits}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkDataSize : ℝ := 1000

/-- Unfolding definition of `benchmarkDataSize`. -/
theorem benchmarkDataSize_def : benchmarkDataSize = 1000 := by rfl

/-- System bandwidth $B = 1000\text{ Hz}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkBandwidth : ℝ := 1000

/-- Unfolding definition of `benchmarkBandwidth`. -/
theorem benchmarkBandwidth_def : benchmarkBandwidth = 1000 := by rfl

/-- Noise power $\sigma^2 = -120\text{ dBm} = 10^{-15}\text{ W}$ in the Section IV numerical
benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkNoisePower : ℝ := 1 / 1000000000000000

/-- Unfolding definition of `benchmarkNoisePower`. -/
theorem benchmarkNoisePower_def : benchmarkNoisePower = 1 / 1000000000000000 := by rfl

/-- LoS blockage density parameter $\beta = 10^{-4}$ in the Section IV numerical benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkBlockageParam : ℝ := 1 / 10000

/-- Unfolding definition of `benchmarkBlockageParam`. -/
theorem benchmarkBlockageParam_def : benchmarkBlockageParam = 1 / 10000 := by rfl

/-- At the optimal PA position $x_p = x_u = 10$, the squared PA-to-IoT distance on the Section IV
benchmark equals $109\text{ m}^2$. -/
theorem benchmark_paIotDist_sq_at_user :
    paIotDist benchmarkUserX benchmarkUserX benchmarkUserY benchmarkWaveguideHeight ^ 2 = 109 := by
  rw [paIotDist_sq, benchmarkUserX, benchmarkUserY, benchmarkWaveguideHeight]
  norm_num

private lemma benchmark_paIotDist_sq_le {x_p : ℝ}
    (hx : x_p ∈ Set.Icc 0 benchmarkWaveguideLength) :
    paIotDist x_p benchmarkUserX benchmarkUserY benchmarkWaveguideHeight ^ 2 ≤ 734 := by
  rw [paIotDist_sq, benchmarkUserX, benchmarkUserY, benchmarkWaveguideHeight]
  rw [benchmarkWaveguideLength] at hx
  nlinarith [hx.1, hx.2]

private lemma benchmark_antennaGain_ge :
    (1 / 2250000 : ℝ) ≤ benchmarkAntennaGain := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [benchmarkAntennaGain, antennaGainFactor_def, benchmarkSpeedOfLight, benchmarkCarrierFreq]
  have h1 : (1 / 1500 : ℝ) ≤ (300000000 : ℝ) / (4 * Real.pi * 28000000000) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h2 : (1 / 1500 : ℝ) ^ 2 ≤ ((300000000 : ℝ) / (4 * Real.pi * 28000000000)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  linarith

private lemma benchmark_maxEffectiveDist_radicand_ge :
    (734 : ℝ) ≤
      benchmarkBatteryCapacity * benchmarkAntennaGain /
        ((2 ^ rateThreshold benchmarkDataSize benchmarkBandwidth benchmarkSlotDuration - 1) *
          benchmarkSlotDuration * benchmarkNoisePower) := by
  have htheta : rateThreshold benchmarkDataSize benchmarkBandwidth benchmarkSlotDuration = 1 := by
    rw [rateThreshold_def, benchmarkDataSize, benchmarkBandwidth, benchmarkSlotDuration]
    norm_num
  have hgain_ge := benchmark_antennaGain_ge
  rw [htheta, Real.rpow_one, benchmarkBatteryCapacity, benchmarkSlotDuration,
    benchmarkNoisePower, le_div_iff₀ (by norm_num)]
  linarith

/-- Every pinching-antenna position $x_p \in [0, 35]$ along the Section IV benchmark waveguide lies
within the effective transmission range `maxEffectiveDist`. -/
theorem benchmark_paIotDist_le_maxEffectiveDist {x_p : ℝ}
    (hx : x_p ∈ Set.Icc 0 benchmarkWaveguideLength) :
    paIotDist x_p benchmarkUserX benchmarkUserY benchmarkWaveguideHeight ≤
      maxEffectiveDist benchmarkBatteryCapacity benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower := by
  have hmax_ge := benchmark_maxEffectiveDist_radicand_ge
  rw [maxEffectiveDist_def,
    Real.le_sqrt (paIotDist_nonneg _ _ _ _) (le_trans (by norm_num : (0 : ℝ) ≤ 734) hmax_ge)]
  exact le_trans (benchmark_paIotDist_sq_le hx) hmax_ge

/-- On the Section IV numerical benchmark, $x_p^* = 10\text{ m}$ is an optimal pinching-antenna
position along the waveguide $[0, 35]$ minimizing the steady-state average AoI `averageAoI`. -/
theorem benchmark_isOptimalPAPosition_averageAoI :
    IsOptimalPAPosition benchmarkWaveguideLength
      (fun x_p ↦ averageAoI benchmarkBlockageParam benchmarkBatteryCapacity benchmarkEhEfficiency
        benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize benchmarkBandwidth
        benchmarkSlotDuration benchmarkNoisePower x_p benchmarkUserX benchmarkUserY
        benchmarkWaveguideHeight)
      benchmarkUserX := by
  have hproj : closestWaveguidePos benchmarkWaveguideLength benchmarkUserX = benchmarkUserX := by
    apply closestWaveguidePos_eq_self
    rw [benchmarkWaveguideLength, benchmarkUserX]
    constructor <;> norm_num
  have hgain_nonneg : 0 ≤ benchmarkAntennaGain := by
    rw [benchmarkAntennaGain, antennaGainFactor_def]
    positivity
  have hopt := isOptimalPAPosition_closestWaveguidePos_averageAoI
    (β := benchmarkBlockageParam) (η_eh := benchmarkEhEfficiency) (P_w := benchmarkTransmitPower)
    (x_u := benchmarkUserX) (y_u := benchmarkUserY) (h_w := benchmarkWaveguideHeight)
    (by rw [benchmarkWaveguideLength]; norm_num)
    (by rw [benchmarkBlockageParam]; norm_num)
    (by rw [benchmarkBatteryCapacity]; norm_num)
    (by rw [benchmarkSlotDuration]; norm_num)
    (by rw [benchmarkEhEfficiency, benchmarkTransmitPower, benchmarkSlotDuration]; positivity)
    (fun x_p hx ↦ benchmark_paIotDist_le_maxEffectiveDist hx)
  rwa [hproj] at hopt

/-- On the Section IV numerical benchmark, $x_p^* = 10\text{ m}$ is the unique optimal
pinching-antenna position along $[0, 35]$ minimizing `averageAoI`. -/
theorem benchmark_isOptimalPAPosition_unique_averageAoI {x_star : ℝ}
    (hopt : IsOptimalPAPosition benchmarkWaveguideLength
      (fun x_p ↦ averageAoI benchmarkBlockageParam benchmarkBatteryCapacity benchmarkEhEfficiency
        benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize benchmarkBandwidth
        benchmarkSlotDuration benchmarkNoisePower x_p benchmarkUserX benchmarkUserY
        benchmarkWaveguideHeight)
      x_star) :
    x_star = benchmarkUserX := by
  have hproj : closestWaveguidePos benchmarkWaveguideLength benchmarkUserX = benchmarkUserX := by
    apply closestWaveguidePos_eq_self
    rw [benchmarkWaveguideLength, benchmarkUserX]
    constructor <;> norm_num
  have hgain_nonneg : 0 ≤ benchmarkAntennaGain := by
    rw [benchmarkAntennaGain, antennaGainFactor_def]
    positivity
  have huniq := isOptimalPAPosition_unique_closestWaveguidePos_averageAoI
    (β := benchmarkBlockageParam) (η_eh := benchmarkEhEfficiency) (P_w := benchmarkTransmitPower)
    (x_u := benchmarkUserX) (y_u := benchmarkUserY) (h_w := benchmarkWaveguideHeight)
    (by rw [benchmarkWaveguideLength]; norm_num)
    (by rw [benchmarkBlockageParam]; norm_num)
    (by rw [benchmarkBatteryCapacity]; norm_num)
    (by rw [benchmarkSlotDuration]; norm_num)
    (by rw [benchmarkEhEfficiency, benchmarkTransmitPower, benchmarkSlotDuration]; positivity)
    (fun x_p hx ↦ benchmark_paIotDist_le_maxEffectiveDist hx)
    hopt
  rwa [hproj] at huniq

private lemma benchmark_antennaGain_pos : 0 < benchmarkAntennaGain :=
  antennaGainFactor_pos
    (by rw [benchmarkSpeedOfLight]; norm_num)
    (by rw [benchmarkCarrierFreq]; norm_num)

private lemma benchmark_user_mem_Icc : benchmarkUserX ∈ Set.Icc 0 benchmarkWaveguideLength := by
  rw [benchmarkUserX, benchmarkWaveguideLength]
  constructor <;> norm_num

private lemma benchmark_requiredLosSlots_pos :
    1 ≤ requiredLosSlots benchmarkBatteryCapacity benchmarkEhEfficiency
      benchmarkTransmitPower benchmarkAntennaGain benchmarkSlotDuration benchmarkUserX
      benchmarkUserX benchmarkUserY benchmarkWaveguideHeight :=
  requiredLosSlots_pos
    (by rw [benchmarkBatteryCapacity]; norm_num)
    (by rw [benchmarkEhEfficiency]; norm_num)
    (by rw [benchmarkTransmitPower]; norm_num)
    benchmark_antennaGain_pos
    (by rw [benchmarkSlotDuration]; norm_num)
    (by rw [benchmarkWaveguideHeight]; norm_num)
    benchmarkUserX benchmarkUserX benchmarkUserY

/-- Non-vacuity instantiation on the Section IV numerical benchmark at $x_p = 10\text{ m}$: the
continuous-time staircase AoI time average converges almost surely to `averageAoI`. -/
theorem benchmark_ae_tendsto_paIntervalIntegral_staircaseAoI_div :
    ∀ᵐ ω ∂(paRenewalSampleMeasure
        (by rw [benchmarkBlockageParam]; norm_num : (0 : ℝ) ≤ benchmarkBlockageParam)
        benchmarkBatteryCapacity benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain
        benchmarkDataSize benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower
        benchmarkUserX benchmarkUserX benchmarkUserY benchmarkWaveguideHeight),
      Tendsto (fun t : ℝ≥0 ↦
          (∫ τ in (0 : ℝ)..(t : ℝ),
            staircaseAoI paCycleSlotsSeq benchmarkSlotDuration
              (by rw [benchmarkSlotDuration]; norm_num : (0 : ℝ) < benchmarkSlotDuration) τ ω) /
            (t : ℝ)) atTop
        (𝓝 (averageAoI benchmarkBlockageParam benchmarkBatteryCapacity benchmarkEhEfficiency
          benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize benchmarkBandwidth
          benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight)) := by
  exact ae_tendsto_paIntervalIntegral_staircaseAoI_div
    (by rw [benchmarkBlockageParam]; norm_num)
    (by rw [benchmarkSlotDuration]; norm_num)
    (benchmark_paIotDist_le_maxEffectiveDist benchmark_user_mem_Icc)

/-- Counterexample on the Section IV numerical benchmark at $x_p = 10\text{ m}$ showing that the
printed second-moment formula `printedSecondMomentInterArrivalSlots` strictly exceeds the true
Bochner-integrated second moment of the compound inter-reception slot count $S$. -/
theorem benchmark_erratum_secondMomentInterArrivalSlots :
    (∫ z, (cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1) ^ 2
      ∂(paCycleSampleMeasure
        (by rw [benchmarkBlockageParam]; norm_num : (0 : ℝ) ≤ benchmarkBlockageParam)
        benchmarkBatteryCapacity benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain
        benchmarkDataSize benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower
        benchmarkUserX benchmarkUserX benchmarkUserY benchmarkWaveguideHeight)) <
      printedSecondMomentInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
        benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
        benchmarkUserY benchmarkWaveguideHeight := by
  have hd := benchmark_paIotDist_le_maxEffectiveDist benchmark_user_mem_Icc
  rw [integral_sq_paCycleSlots_eq_secondMomentInterArrivalSlots _ hd]
  exact secondMomentInterArrivalSlots_lt_printedSecondMomentInterArrivalSlots
    benchmarkBlockageParam
    (by rw [benchmarkBatteryCapacity]; norm_num)
    (by rw [benchmarkEhEfficiency]; norm_num)
    (by rw [benchmarkTransmitPower]; norm_num)
    benchmark_antennaGain_pos
    (by rw [benchmarkSlotDuration]; norm_num)
    (by rw [benchmarkWaveguideHeight]; norm_num)
    hd

/-- Counterexample on the Section IV numerical benchmark at $x_p = 10\text{ m}$ showing the full
three-way strict separation `averageAoI < printedBraceTypoAverageAoI < prop1QuotientAverageAoI`:
the true renewal-reward average AoI is strictly smaller than the literally printed Eq. (17)
expression, which in turn is strictly smaller than the algebraic quotient of the printed
Proposition 1 moments. -/
theorem benchmark_erratum_averageAoI :
    averageAoI benchmarkBlockageParam benchmarkBatteryCapacity
        benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
        benchmarkUserY benchmarkWaveguideHeight <
      printedBraceTypoAverageAoI benchmarkBlockageParam benchmarkBatteryCapacity
        benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
        benchmarkUserY benchmarkWaveguideHeight ∧
    printedBraceTypoAverageAoI benchmarkBlockageParam benchmarkBatteryCapacity
        benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
        benchmarkUserY benchmarkWaveguideHeight <
      prop1QuotientAverageAoI benchmarkBlockageParam benchmarkBatteryCapacity
        benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
        benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
        benchmarkUserY benchmarkWaveguideHeight := by
  have hd := benchmark_paIotDist_le_maxEffectiveDist benchmark_user_mem_Icc
  have hp9 : (9 / 10 : ℝ) ≤ losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX
      benchmarkUserY benchmarkWaveguideHeight := by
    rw [losProb_def, benchmark_paIotDist_sq_at_user, benchmarkBlockageParam]
    have hexp := Real.add_one_le_exp (-(1 / 10000 : ℝ) * 109)
    linarith
  exact ⟨averageAoI_lt_printedBraceTypoAverageAoI
      (by rw [benchmarkBlockageParam]; norm_num)
      (by rw [benchmarkSlotDuration]; norm_num)
      benchmark_requiredLosSlots_pos hp9 hd,
    printedBraceTypoAverageAoI_lt_prop1QuotientAverageAoI
      benchmarkEhEfficiency benchmarkTransmitPower
      (by rw [benchmarkBlockageParam]; norm_num)
      (by rw [benchmarkSlotDuration]; norm_num)
      (by rw [benchmarkWaveguideHeight]; norm_num)
      hd⟩

/-- Counterexample on the Section IV numerical benchmark at $x_p = 10\text{ m}$ illustrating the
Eq. (14) left-hand-side discrepancy: the unnormalized expected cycle area `expectedCycleAoIArea`
strictly exceeds the normalized average AoI `averageAoIFromMoments` (by a factor of
$\Delta_T \mathbb{E}[S] > 1$). -/
theorem benchmark_erratum_eq14_lhs :
    averageAoIFromMoments
        (expectedInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
          benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
          benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
          benchmarkUserY benchmarkWaveguideHeight)
        (secondMomentInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
          benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
          benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
          benchmarkUserY benchmarkWaveguideHeight)
        benchmarkSlotDuration <
      expectedCycleAoIArea
        (expectedInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
          benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
          benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
          benchmarkUserY benchmarkWaveguideHeight)
        (secondMomentInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
          benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
          benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
          benchmarkUserY benchmarkWaveguideHeight)
        benchmarkSlotDuration := by
  have hd := benchmark_paIotDist_le_maxEffectiveDist benchmark_user_mem_Icc
  set ES := expectedInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
    benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
    benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
    benchmarkUserY benchmarkWaveguideHeight
  set ES2 := secondMomentInterArrivalSlots benchmarkBlockageParam benchmarkBatteryCapacity
    benchmarkEhEfficiency benchmarkTransmitPower benchmarkAntennaGain benchmarkDataSize
    benchmarkBandwidth benchmarkSlotDuration benchmarkNoisePower benchmarkUserX benchmarkUserX
    benchmarkUserY benchmarkWaveguideHeight
  have hES_gt_one : 1 < ES := by
    dsimp only [ES]
    rw [expectedInterArrivalSlots_def,
      txSuccessProb_eq_losProb_of_dist_le benchmarkBlockageParam hd]
    have hp_pos := losProb_pos benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
      benchmarkWaveguideHeight
    have hp_le := losProb_le_one
      (by rw [benchmarkBlockageParam]; norm_num : (0 : ℝ) ≤ benchmarkBlockageParam)
      benchmarkUserX benchmarkUserX benchmarkUserY benchmarkWaveguideHeight
    have hK_pos : (0 : ℝ) < (requiredLosSlots benchmarkBatteryCapacity benchmarkEhEfficiency
        benchmarkTransmitPower benchmarkAntennaGain benchmarkSlotDuration benchmarkUserX
        benchmarkUserX benchmarkUserY benchmarkWaveguideHeight : ℝ) :=
      Nat.cast_pos.mpr benchmark_requiredLosSlots_pos
    rw [one_lt_div (mul_pos hp_pos hp_pos)]
    nlinarith
  have hES_pos : 0 < ES := lt_trans zero_lt_one hES_gt_one
  have hES2_nonneg : 0 ≤ ES2 := by
    dsimp only [ES2]
    rw [secondMomentInterArrivalSlots_def,
      txSuccessProb_eq_losProb_of_dist_le benchmarkBlockageParam hd]
    have hp_pos := losProb_pos benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
      benchmarkWaveguideHeight
    have hp_le := losProb_le_one
      (by rw [benchmarkBlockageParam]; norm_num : (0 : ℝ) ≤ benchmarkBlockageParam)
      benchmarkUserX benchmarkUserX benchmarkUserY benchmarkWaveguideHeight
    have hK_nonneg : (0 : ℝ) ≤ (requiredLosSlots benchmarkBatteryCapacity benchmarkEhEfficiency
        benchmarkTransmitPower benchmarkAntennaGain benchmarkSlotDuration benchmarkUserX
        benchmarkUserX benchmarkUserY benchmarkWaveguideHeight : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (requiredLosSlots benchmarkBatteryCapacity benchmarkEhEfficiency
        benchmarkTransmitPower benchmarkAntennaGain benchmarkSlotDuration benchmarkUserX
        benchmarkUserX benchmarkUserY benchmarkWaveguideHeight : ℝ) *
        (1 - losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight) /
        (losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight ^ 2 *
          losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
            benchmarkWaveguideHeight) :=
      div_nonneg (mul_nonneg hK_nonneg (sub_nonneg.mpr hp_le)) (by positivity)
    have h2 : 0 ≤ (losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight +
          (requiredLosSlots benchmarkBatteryCapacity benchmarkEhEfficiency
            benchmarkTransmitPower benchmarkAntennaGain benchmarkSlotDuration benchmarkUserX
            benchmarkUserX benchmarkUserY benchmarkWaveguideHeight : ℝ)) ^ 2 *
        (2 - losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight) /
        (losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
          benchmarkWaveguideHeight ^ 2 *
          losProb benchmarkBlockageParam benchmarkUserX benchmarkUserX benchmarkUserY
            benchmarkWaveguideHeight ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    linarith
  have hQ_pos : 0 < expectedCycleAoIArea ES ES2 1 := by
    rw [expectedCycleAoIArea_def]
    linarith
  rw [averageAoIFromMoments_def, timeAverageAoI_def, benchmarkSlotDuration, one_mul,
    div_lt_iff₀ hES_pos]
  nlinarith

end Papers.arxiv_2511_05947

end
