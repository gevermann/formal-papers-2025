module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02123.LinearBanditCovering
public import Papers.arxiv_2511_02123.PosteriorSampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2511_02123.PosteriorAnalysis

/-!
# Expected Regret Upper Bounds for Variance-Aware Feel-Good Thompson Sampling

Formalization of the general and specialized expected regret upper bounds for Variance-Aware
Feel-Good Thompson Sampling (`FGTS-VA`) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`),
derived under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_02123.expected_regret_general_le_of_bound`,
  `Papers.arxiv_2511_02123.expected_regret_general_le`: general expected regret bound
  (Appendix B, Theorem B.1).
* `Papers.arxiv_2511_02123.uniformOfFinset_univ_eq_uniformOn`,
  `Papers.arxiv_2511_02123.expected_regret_finite_le_three_le`,
  `Papers.arxiv_2511_02123.expected_regret_finite_le`,
  `Papers.arxiv_2511_02123.expected_regret_finite_le_uniformOfFinset`: finite function-class
  regret upper bound under uniform priors (Section 5, Theorem 5.4).
* `Papers.arxiv_2511_02123.banditRegret_le_add_of_sup_close`,
  `Papers.arxiv_2511_02123.expected_regret_linear_eps_net_le`: linear contextual bandit
  regret via finite `ε`-nets and off-net uniform approximation (Section 5, Remark 5.5).
* `Papers.arxiv_2511_02123.expected_regret_linear_continuous_le`,
  `Papers.arxiv_2511_02123.expected_regret_linear_continuous_le_of_ball_lower`: continuous
  linear contextual bandit regret via `supNormBall` log-partition bounds (Appendix B, Lemma B.3,
  line 669).
* `Papers.arxiv_2511_02123.expected_regret_deterministic_le`,
  `Papers.arxiv_2511_02123.expected_regret_deterministic_small_alpha_le`: deterministic
  reward specialization and minimax-optimal small-`α` bound (Section 5, Remark 5.6).
* `Papers.arxiv_2511_02123.invVarWeight_homoscedastic`,
  `Papers.arxiv_2511_02123.feelGoodCoeff_homoscedastic`,
  `Papers.arxiv_2511_02123.expected_regret_homoscedastic_le`,
  `Papers.arxiv_2511_02123.expected_regret_homoscedastic_two_mul_le`: horizon-free schedule
  and standard contextual bandit regret specialization when $\sigma_t = 1$ (Section 5, Remark 5.7).

## Source correspondence

* `camera_ready.tex`:
  * Appendix B, Theorem B.1 (`\label{theorem:general}`, lines 606–655):
    `expected_regret_general_le_of_bound`, `expected_regret_general_le`.
  * Section 5, Theorem 5.4 (`\label{theorem:regret_upper_bound}`, lines 364–373) and Appendix B
    (line 657): `expected_regret_finite_le_three_le`, `expected_regret_finite_le`,
    `expected_regret_finite_le_uniformOfFinset`.
  * Section 5, Remark 5.5 (lines 375–377): `banditRegret_le_add_of_sup_close`,
    `expected_regret_linear_eps_net_le`.
  * Appendix B, Lemma B.3 (line 669): `expected_regret_linear_continuous_le`,
    `expected_regret_linear_continuous_le_of_ball_lower`.
  * Section 5, Remark 5.6 (lines 378–380): `expected_regret_deterministic_le`,
    `expected_regret_deterministic_small_alpha_le`.
  * Section 5, Remark 5.7 (lines 381–385): `invVarWeight_homoscedastic`,
    `feelGoodCoeff_homoscedastic`, `expected_regret_homoscedastic_le`,
    `expected_regret_homoscedastic_two_mul_le`.

## Formalization Notes

See `Papers/arxiv_2511_02123/PosteriorAnalysis.lean` and
`Papers/arxiv_2511_02123/LogPartitionBound.lean`.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Filtration, Integrability, and Core Posterior-Regret Glue Helpers -/

section Helpers

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra hemp
  have : IsEmpty Ω := not_nonempty_iff.mp hemp
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
  exact zero_ne_one h1

private lemma hr_prev_G_of_H {Ω : Type*} {T : ℕ} {H G : Fin T → MeasurableSpace Ω}
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) {r : Fin T → Ω → ℝ}
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩)) :
    ∀ s₁ s₂ : Fin T, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁) := by
  intro s₁ s₂ hs
  exact (hr_prev_H s₂ ⟨s₁.1, hs⟩).stronglyMeasurable.mono (hH_le_G s₂)

private lemma integrable_banditRegret {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (H G : Fin T → MeasurableSpace Ω) (hH_le_G : ∀ t : Fin T, H t ≤ G t)
    (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty) :
    Integrable (banditRegret actSet f_star.1 x a) P := by
  have hsm_term : ∀ t : Fin T, StronglyMeasurable
      (fun ω ↦ maxActReward (actSet t (x t ω)) f_star.1 (x t ω) - f_star.1 (x t ω, a t ω)) := by
    intro t
    have hmax_sm : StronglyMeasurable
        (fun ω ↦ maxActReward (actSet t (x t ω)) f_star.1 (x t ω)) :=
      (measurable_maxActReward_of_prod (H t) (hmax_prod_H t) f_star).stronglyMeasurable.mono
        ((hH_le_G t).trans (hG_le t))
    exact hmax_sm.sub ((hf_eval_G t f_star).mono (hG_le t))
  have hsm : StronglyMeasurable (banditRegret actSet f_star.1 x a) := by
    have heq : banditRegret actSet f_star.1 x a = fun ω ↦
        ∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_star.1 (x t ω) -
          f_star.1 (x t ω, a t ω)) := funext fun ω ↦ banditRegret_def actSet f_star.1 x a ω
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun t _ ↦ hsm_term t
  refine (integrable_const (T : ℝ)).mono' hsm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, banditRegret_def]
  calc |∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_star.1 (x t ω) -
        f_star.1 (x t ω, a t ω))|
      ≤ ∑ t : Fin T, |maxActReward (actSet t (x t ω)) f_star.1 (x t ω) -
          f_star.1 (x t ω, a t ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        obtain ⟨h10, h11⟩ := maxActReward_mem_Icc (hact_ne t ω) (hℱ f_star.1 f_star.2) (x t ω)
        obtain ⟨h20, h21⟩ := hℱ f_star.1 f_star.2 (x t ω, a t ω)
        rw [abs_le]; constructor <;> linarith
    _ = (T : ℝ) := by simp

private lemma expected_regret_le_of_c_and_logPartitionMax {𝒳 𝒜 Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (halpha : 0 < alpha) (hc : 0 < c) {sigma : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    {Z_bound : ℝ}
    (hZ_le : logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤ Z_bound) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (1 / (2 * c) + 2 * Z_bound / c +
        c * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T / 2) *
        Real.sqrt (cumRegVar alpha sigma T) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  set dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T
  set ΛT : ℝ := cumRegVar alpha sigma T
  have hΛT_pos : 0 < ΛT := by
    have hT_eq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
    dsimp only [ΛT]; rw [hT_eq]; exact cumRegVar_succ_pos halpha sigma (T - 1)
  have hsqrtΛT_pos : 0 < Real.sqrt ΛT := Real.sqrt_pos.mpr hΛT_pos
  set γ : ℝ := 1 / (2 * c * Real.sqrt ΛT)
  have hγ_pos : 0 < γ := by positivity
  let β : Fin T → ℝ := fun t ↦ invVarWeight alpha sigma t.1
  have hβ_pos : ∀ t : Fin T, 0 < β t := fun t ↦ by
    change 0 < ((regStd alpha sigma t.1) ^ 2)⁻¹
    have hreg := regStd_pos halpha sigma t.1; positivity
  have hβ_le : ∀ t : Fin T, β t ≤ (alpha ^ 2)⁻¹ := fun t ↦ by
    change ((regStd alpha sigma t.1) ^ 2)⁻¹ ≤ (alpha ^ 2)⁻¹
    exact inv_anti₀ (sq_pos_of_pos halpha)
      (pow_le_pow_left₀ halpha.le (le_regStd alpha sigma t.1) 2)
  have hH_le : ∀ t : Fin T, H t ≤ mΩ := fun t ↦ (hH_le_G t).trans (hG_le t)
  have hprob : ∀ t ω, IsProbabilityMeasure (fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) :=
    fun t ω ↦ isProbabilityMeasure_fgtsVaPosterior hℱ f_star alpha c sigma actSet x a r t ω
      (hact_ne t ω) (measurable_fgtsVaCenteredPotential_apply (H t) f_star alpha c sigma actSet
        x a r t (hr_prev_H t) (hf_prod_H t) (hmax_prod_H t) ω).aemeasurable
  have hκ_meas : ∀ t (B : Set ℱ), MeasurableSet B →
      Measurable[H t] (fun ω ↦ fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω B) :=
    fun t B hB ↦ measurable_fgtsVaPosterior_apply (H t) hℱ f_star alpha c sigma
      actSet x a r t (hact_ne t) (hr_prev_H t) (hf_prod_H t) (hmax_prod_H t) hB
  have hreg_int : Integrable (banditRegret actSet f_star.1 x a) P :=
    integrable_banditRegret hℱ f_star actSet x a H G hH_le_G hG_le hf_eval_G hmax_prod_H hact_ne
  have hdecomp := integral_banditRegret_le_of_hasCondDistrib (P := P) hℱ f_star H hH_le actSet
    x a f_samp (fun t ↦ fgtsVaPosterior p₀ alpha c sigma actSet x a r t) hact_ne hprob hcond
    hκ_meas hf_prod_H hmax_prod_H hreg_int zero_lt_one hγ_pos hβ_pos hβ_le hopt
  have hr_prev_G : ∀ s₁ s₂ : Fin T, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁) :=
    hr_prev_G_of_H hH_le_G hr_prev_H
  have hf_prod_amb : ∀ (t : Fin T) (s : Fin t.1), Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) :=
    fun t s ↦ measurable_prod_mono_left (hH_le t) (hf_prod_H t s)
  have hmax_prod_amb : ∀ t : Fin T, Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)) :=
    fun t ↦ measurable_prod_mono_left (hH_le t) (hmax_prod_H t)
  have hstep_le : ∀ t : Fin T,
      ∫ ω, (∫ f : ℱ, ((γ / β t) *
        (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
        ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P ≤
      (Z_bound / c) *
        ((regStd alpha sigma t.1) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t.1 + 1))) := by
    intro t
    have hpost := (expected_posterior_step_le (P := P) (p₀ := p₀) hℱ f_star halpha hc
      hsigma_nonneg actSet x a r eps hr G hG_le hG_mono hf_eval_G hr_prev_G hsub t
      (hact_ne t) (hf_prod_amb t) (hmax_prod_amb t)).2
    have hγβ : γ / β t = (regStd alpha sigma t.1) ^ 2 / (2 * c * Real.sqrt ΛT) := by
      change (1 / (2 * c * Real.sqrt ΛT)) / ((regStd alpha sigma t.1) ^ 2)⁻¹ = _
      rw [div_inv_eq_mul]; ring
    have hpost' : ∫ ω, (∫ f : ℱ, ((γ / β t) *
          (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
            leastSqErr f.1 f_star.1
              (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
          feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
          ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P ≤
        ((regStd alpha sigma t.1) ^ 2 / (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)))) *
          logPartitionStep P p₀ f_star alpha c sigma actSet x a r t := by
      simpa only [hγβ, β] using hpost
    have hcoeff_nonneg : 0 ≤ (regStd alpha sigma t.1) ^ 2 /
        (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1))) := by
      have hΛt_pos : 0 < cumRegVar alpha sigma (t.1 + 1) := cumRegVar_succ_pos halpha sigma t.1
      positivity
    have hZ_step := (logPartitionStep_le_logPartitionMax P p₀ f_star alpha c sigma actSet x a r t
      ).trans hZ_le
    refine hpost'.trans ((mul_le_mul_of_nonneg_left hZ_step hcoeff_nonneg).trans_eq ?_)
    ring
  have hsum_step : ∑ t : Fin T, ∫ ω, (∫ f : ℱ, ((γ / β t) *
        (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
        ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P ≤
      (2 * Z_bound / c) * Real.sqrt ΛT := by
    have hZ_pos : 0 ≤ Z_bound := (one_le_logPartitionMax P p₀ f_star alpha c sigma actSet x a r
      |>.trans hZ_le).trans' zero_le_one
    calc ∑ t : Fin T, _
        ≤ ∑ t : Fin T, (Z_bound / c) *
            ((regStd alpha sigma t.1) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t.1 + 1))) :=
          Finset.sum_le_sum fun t _ ↦ hstep_le t
      _ = (Z_bound / c) * ∑ t : Fin T,
            (regStd alpha sigma t.1) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) := by
          rw [← Finset.mul_sum]
      _ = (Z_bound / c) * ∑ t ∈ Finset.range T,
            (regStd alpha sigma t) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t + 1)) := by
          rw [Fin.sum_univ_eq_sum_range (fun t ↦
            (regStd alpha sigma t) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t + 1))) T]
      _ ≤ (Z_bound / c) * (2 * Real.sqrt ΛT) :=
          mul_le_mul_of_nonneg_left (sum_regVar_div_sqrt_cumRegVar_le halpha sigma T)
            (div_nonneg hZ_pos hc.le)
      _ = (2 * Z_bound / c) * Real.sqrt ΛT := by ring
  have hpen_eq : γ * 1 * (∑ t : Fin T, 1 / β t) = (1 / (2 * c)) * Real.sqrt ΛT := by
    have hsum_inv : ∑ t : Fin T, 1 / β t = ΛT := by
      have h1 : ∀ t : Fin T, 1 / β t = (regStd alpha sigma t.1) ^ 2 := fun t ↦ by
        change 1 / ((regStd alpha sigma t.1) ^ 2)⁻¹ = _
        rw [one_div, inv_inv]
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ (regStd alpha sigma t) ^ 2) T]
      rfl
    rw [hsum_inv, mul_one]
    dsimp only [γ]
    have hsq : Real.sqrt ΛT ^ 2 = ΛT := Real.sq_sqrt hΛT_pos.le
    field_simp [hc.ne', hsqrtΛT_pos.ne']
    exact hsq.symm
  have hdc_eq : (1 + 1 / (4 * γ)) * dc = (c * dc / 2) * Real.sqrt ΛT + dc := by
    dsimp only [γ]; field_simp [hc.ne', hsqrtΛT_pos.ne']; ring
  calc ∫ ω, banditRegret actSet f_star.1 x a ω ∂P
      ≤ _ := hdecomp
    _ ≤ (2 * Z_bound / c) * Real.sqrt ΛT + (1 / (2 * c)) * Real.sqrt ΛT +
          ((c * dc / 2) * Real.sqrt ΛT + dc) := by
        rw [hpen_eq, hdc_eq]; exact add_le_add (add_le_add hsum_step le_rfl) le_rfl
    _ = (1 / (2 * c) + 2 * Z_bound / c + c * dc / 2) * Real.sqrt ΛT + dc := by ring

end Helpers

/-! ### General Regret Upper Bound -/

section GeneralRegret

/-- **General Expected Regret Upper Bound (parameterized by log-partition envelope `Z_bound`)**:
handles zero-horizon, nonpositive decoupling coefficient, and positive decoupling coefficient
regimes uniformly under standard Lean axioms. -/
theorem expected_regret_general_le_of_bound {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (halpha : 0 < alpha) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    {Z_bound : ℝ} (hZ_one : 1 ≤ Z_bound)
    (hZ_le : logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤ Z_bound)
    (hc_eq : c = 2 * Real.sqrt (Z_bound / genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (9 / 4 : ℝ) * Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        Z_bound * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  set dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T
  have heps_pos : 0 < (alpha ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos halpha)
  by_cases hT : T = 0
  · subst hT
    have hdc0 : 0 ≤ genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) 0 :=
      genDecouplingCoeff_nonneg hℱ zero_le_one heps_pos (Or.inr rfl)
    have h0 : ∫ ω, banditRegret actSet f_star.1 x a ω ∂P = 0 := by simp
    rw [h0]
    positivity
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h𝒳 : Nonempty (𝒳 × 𝒜) := ⟨(x ⟨0, hT_pos⟩ ω₀, a ⟨0, hT_pos⟩ ω₀)⟩
  have hdc_nonneg : 0 ≤ dc := genDecouplingCoeff_nonneg hℱ zero_le_one heps_pos (Or.inl h𝒳)
  by_cases hdc_pos : 0 < dc
  · have hc_pos : 0 < c := by
      rw [hc_eq]; exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (by linarith) hdc_pos))
    have hbase := expected_regret_le_of_c_and_logPartitionMax hℱ f_star halpha hc_pos hT_pos
      hsigma_nonneg actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G
      hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hZ_le
    set S : ℝ := Real.sqrt (Z_bound * dc)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos (by linarith) hdc_pos)
    have hc_prod : c * dc / 2 = S := by
      rw [hc_eq]
      have hsq : Real.sqrt (Z_bound / dc) * dc = S := by
        calc Real.sqrt (Z_bound / dc) * dc
            = Real.sqrt (Z_bound / dc) * Real.sqrt (dc ^ 2) := by rw [Real.sqrt_sq hdc_nonneg]
          _ = Real.sqrt ((Z_bound / dc) * dc ^ 2) :=
              (Real.sqrt_mul (div_nonneg (by linarith) hdc_nonneg) (dc ^ 2)).symm
          _ = S := by dsimp only [S]; congr 1; field_simp [hdc_pos.ne']
      linarith
    have hmul_S : Real.sqrt (Z_bound / dc) * S = Z_bound := by
      dsimp only [S]
      rw [← Real.sqrt_mul (div_nonneg (by linarith) hdc_nonneg)]
      have heq : (Z_bound / dc) * (Z_bound * dc) = Z_bound ^ 2 := by field_simp [hdc_pos.ne']
      rw [heq, Real.sqrt_sq (by linarith)]
    have hsqrt_ne : Real.sqrt (Z_bound / dc) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (by linarith) hdc_pos)).ne'
    have h2Z : 2 * Z_bound / c = S := by
      rw [hc_eq]
      calc 2 * Z_bound / (2 * Real.sqrt (Z_bound / dc))
          = Z_bound / Real.sqrt (Z_bound / dc) := by ring
        _ = (Real.sqrt (Z_bound / dc) * S) / Real.sqrt (Z_bound / dc) := by rw [hmul_S]
        _ = S := mul_div_cancel_left₀ S hsqrt_ne
    have h12c : 1 / (2 * c) = S / (4 * Z_bound) := by
      rw [hc_eq, div_eq_div_iff (by positivity) (by positivity)]
      calc 1 * (4 * Z_bound) = 4 * (Real.sqrt (Z_bound / dc) * S) := by rw [one_mul, hmul_S]
        _ = S * (2 * (2 * Real.sqrt (Z_bound / dc))) := by ring
    have h12c_le : 1 / (2 * c) ≤ S / 4 := by
      rw [h12c]; exact div_le_div_of_nonneg_left hS_pos.le (by positivity) (by linarith)
    have hcoeff : 1 / (2 * c) + 2 * Z_bound / c + c * dc / 2 ≤ (9 / 4 : ℝ) * S := by linarith
    have hcum_le := cumRegVar_le_alpha_sq_mul_add_sum alpha sigma T
    have hsqrt_prod : S * Real.sqrt (cumRegVar alpha sigma T) =
        Real.sqrt (cumRegVar alpha sigma T * Z_bound * dc) := by
      rw [mul_comm S, ← Real.sqrt_mul (cumRegVar_nonneg alpha sigma T), mul_assoc]
    have hsqrt_le : Real.sqrt (cumRegVar alpha sigma T * Z_bound * dc) ≤
        Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
          Z_bound * dc) := by
      refine Real.sqrt_le_sqrt ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcum_le (mul_nonneg (by linarith) hdc_nonneg)
    have hstep1 := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg (cumRegVar alpha sigma T))
    linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  · push Not at hdc_pos
    have hreg0 : ∀ ω : Ω, banditRegret actSet f_star.1 x a ω = 0 := fun ω ↦
      banditRegret_eq_zero_of_genDecouplingCoeff_le_zero hℱ f_star hT_pos actSet x a f_samp
        zero_le_one heps_pos hdc_pos ω (hopt ω)
    have h0 : ∫ ω, banditRegret actSet f_star.1 x a ω ∂P = 0 := by simp [hreg0]
    rw [h0]
    positivity

/-- **General Expected Regret Upper Bound**:
specializes `expected_regret_general_le_of_bound` to the exact log-partition horizon envelope
`logPartitionMax`. -/
theorem expected_regret_general_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (halpha : 0 < alpha) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (logPartitionMax P p₀ f_star alpha c sigma actSet x a r /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (9 / 4 : ℝ) * Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        logPartitionMax P p₀ f_star alpha c sigma actSet x a r *
        genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T :=
  expected_regret_general_le_of_bound hℱ f_star halpha hsigma_nonneg actSet x a r eps f_samp H G
    hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt
    (one_le_logPartitionMax P p₀ f_star alpha c sigma actSet x a r) le_rfl hc_eq

end GeneralRegret

/-! ### Finite Function Class Regret Bound -/

section FiniteRegret

/-- Equivalence between `Measure.uniformOfFinset Finset.univ` and `ProbabilityTheory.uniformOn` on
`Set.univ` for any nonempty finite measurable space with measurable singletons. -/
theorem uniformOfFinset_univ_eq_uniformOn {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    Measure.uniformOfFinset (Finset.univ : Finset α) =
      ProbabilityTheory.uniformOn (.univ : Set α) := by
  classical
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) :=
    isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty
  ext S hS
  have hunion : S = ⋃ a ∈ S.toFinset, ({a} : Set α) := by ext x; simp
  have hdisj : (S.toFinset : Set α).PairwiseDisjoint fun a ↦ ({a} : Set α) :=
    fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
  rw [hunion, measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a),
    measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul, mul_one]

private lemma alpha_sq_mul_T_eq_one {alpha : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) :
    alpha ^ 2 * (T : ℝ) = 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [halpha_eq, one_div, inv_pow, Real.sq_sqrt hT_pos.le, inv_mul_cancel₀ hT_pos.ne']

/-- **Finite-Class Uniform-Prior Expected Regret Bound (at least 3 hypotheses)**:
achieves the sharper leading constant `9 / 4` when `3 ≤ Fintype.card ℱ`. -/
theorem expected_regret_finite_le_three_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hcard : 3 ≤ Fintype.card ℱ)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (9 / 4 : ℝ) * Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T * Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  subst hp₀
  have : Nonempty ℱ := ⟨f_star⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have halpha : 0 < alpha := by rw [halpha_eq]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hT_pos)
  have hexp_lt : Real.exp 1 ≤ (Fintype.card ℱ : ℝ) := by
    have h3 : (3 : ℝ) ≤ Fintype.card ℱ := by exact_mod_cast hcard
    linarith [Real.exp_one_lt_d9]
  have hone_le_log : 1 ≤ Real.log (Fintype.card ℱ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp_lt
  have hZ_le : logPartitionMax P (ProbabilityTheory.uniformOn (.univ : Set ℱ))
      f_star alpha c sigma actSet x a r ≤ Real.log (Fintype.card ℱ) := by
    have hub := logPartitionMax_le_of_uniformOn (P := P) hℱ f_star alpha c sigma
      actSet x a r hact_ne
    rwa [max_eq_right hone_le_log] at hub
  have hgen := expected_regret_general_le_of_bound hℱ f_star halpha hsigma_nonneg actSet x a r eps
    f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub
    hcond hopt hone_le_log hZ_le hc_eq
  rw [alpha_sq_mul_T_eq_one hT halpha_eq] at hgen
  refine hgen.trans_eq ?_; ring_nf

/-- **Finite-Class Uniform-Prior Expected Regret Bound**:
for any nonempty finite `[0, 1]`-bounded reward class `ℱ` under uniform prior
`p₀ = ProbabilityTheory.uniformOn Set.univ`, `1 ≤ T`, and `alpha = 1 / √T`. -/
theorem expected_regret_finite_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T * Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have : Nonempty ℱ := ⟨f_star⟩
  have hT_pos_nat : 0 < T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos_nat
  have halpha : 0 < alpha := by rw [halpha_eq]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hT_pos)
  have heps_pos : 0 < (alpha ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos halpha)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h𝒳 : Nonempty (𝒳 × 𝒜) := ⟨(x ⟨0, hT_pos_nat⟩ ω₀, a ⟨0, hT_pos_nat⟩ ω₀)⟩
  set dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T
  have hdc_nonneg : 0 ≤ dc := genDecouplingCoeff_nonneg hℱ zero_le_one heps_pos (Or.inl h𝒳)
  have hcard_pos : 1 ≤ Fintype.card ℱ := Fintype.card_pos
  rcases Nat.lt_trichotomy (Fintype.card ℱ) 2 with hlt2 | heq2 | hgt2
  · have : Subsingleton ℱ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hreg0 : ∀ ω, banditRegret actSet f_star.1 x a ω = 0 := fun ω ↦ by
      rw [banditRegret_def]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hopt_t := hopt ω t
      have hf_eq : f_samp t ω = f_star := Subsingleton.elim _ _
      rw [hf_eq] at hopt_t
      rw [maxActReward_eq_of_isMaxOn hopt_t.1 hopt_t.2, sub_self]
    have h0 : ∫ ω, banditRegret actSet f_star.1 x a ω ∂P = 0 := by simp [hreg0]
    rw [h0]
    positivity
  · by_cases hdc_pos : 0 < dc
    · subst hp₀
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_card : Real.log (Fintype.card ℱ) = Real.log 2 := by rw [heq2]; norm_num
      have hc_pos : 0 < c := by
        rw [hc_eq, hlog_card]
        exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hlog2_pos hdc_pos))
      have hZ_le : logPartitionMax P (ProbabilityTheory.uniformOn (.univ : Set ℱ))
          f_star alpha c sigma actSet x a r ≤ 1 := by
        have hub := logPartitionMax_le_of_uniformOn (P := P) hℱ f_star alpha c sigma
          actSet x a r hact_ne
        have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        rwa [hlog_card, max_eq_left hlog2_lt1.le] at hub
      have hbase := expected_regret_le_of_c_and_logPartitionMax hℱ f_star halpha hc_pos hT_pos_nat
        hsigma_nonneg actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G
        hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hZ_le
      set W : ℝ := Real.log 2
      set S : ℝ := Real.sqrt (dc * W)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hdc_pos hlog2_pos)
      have hc_eq2 : c = 2 * Real.sqrt (W / dc) := by rw [hc_eq, hlog_card]
      have hc_dc : c * dc / 2 = S := by
        rw [hc_eq2]
        have hsq : Real.sqrt (W / dc) * dc = S := by
          calc Real.sqrt (W / dc) * dc
              = Real.sqrt (W / dc) * Real.sqrt (dc ^ 2) := by rw [Real.sqrt_sq hdc_nonneg]
            _ = Real.sqrt ((W / dc) * dc ^ 2) :=
                (Real.sqrt_mul (div_nonneg hlog2_pos.le hdc_nonneg) (dc ^ 2)).symm
            _ = S := by dsimp only [S]; congr 1; field_simp [hdc_pos.ne']
        linarith
      have hinv_c : 1 / (2 * c) + 2 * 1 / c = (5 / (4 * W)) * S := by
        rw [hc_eq2]
        have hsq : Real.sqrt (W / dc) ≠ 0 :=
          (Real.sqrt_pos.mpr (div_pos hlog2_pos hdc_pos)).ne'
        have hmul : Real.sqrt (W / dc) * S = W := by
          dsimp only [S]; rw [← Real.sqrt_mul (div_nonneg hlog2_pos.le hdc_nonneg)]
          have heq : (W / dc) * (dc * W) = W ^ 2 := by field_simp [hdc_pos.ne']
          rw [heq, Real.sqrt_sq hlog2_pos.le]
        calc 1 / (2 * (2 * Real.sqrt (W / dc))) + 2 * 1 / (2 * Real.sqrt (W / dc))
            = (5 * S) / (4 * (Real.sqrt (W / dc) * S)) := by
              field_simp [hsq, hS_pos.ne']; ring
          _ = (5 / (4 * W)) * S := by rw [hmul]; ring
      have hconst_le : 5 / (4 * W) + 1 ≤ 3 := by
        have hW_gt : (0.6931471803 : ℝ) < W := Real.log_two_gt_d9
        have hle2 : 5 / (4 * W) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hcoeff : 1 / (2 * c) + 2 * 1 / c + c * dc / 2 ≤ 3 * S := by
        rw [hinv_c, hc_dc]; nlinarith [hS_pos]
      have hcum_le : cumRegVar alpha sigma T ≤ 1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2 := by
        have h1 := cumRegVar_le_alpha_sq_mul_add_sum alpha sigma T
        rwa [alpha_sq_mul_T_eq_one hT halpha_eq] at h1
      have hsqrt_le : S * Real.sqrt (cumRegVar alpha sigma T) ≤
          Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) * dc * W) := by
        rw [mul_comm S, ← Real.sqrt_mul (cumRegVar_nonneg alpha sigma T)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcum_le (mul_nonneg hdc_nonneg hlog2_pos.le)
      have hstep1 := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg (cumRegVar alpha sigma T))
      rw [hlog_card]
      linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 3)]
    · push Not at hdc_pos
      have hreg0 : ∀ ω, banditRegret actSet f_star.1 x a ω = 0 := fun ω ↦
        banditRegret_eq_zero_of_genDecouplingCoeff_le_zero hℱ f_star hT_pos_nat actSet x a f_samp
          zero_le_one heps_pos hdc_pos ω (hopt ω)
      have h0 : ∫ ω, banditRegret actSet f_star.1 x a ω ∂P = 0 := by simp [hreg0]
      rw [h0]
      positivity
  · have h3 := expected_regret_finite_le_three_le hp₀ hℱ f_star hT (by omega) halpha_eq
      hsigma_nonneg actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G
      hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hc_eq
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        dc * Real.log (Fintype.card ℱ)) := Real.sqrt_nonneg _
    linarith

/-- **Finite-Class Uniform-Prior Expected Regret Bound (`Measure.uniformOfFinset`)**:
variant of `expected_regret_finite_le` using Mathlib's `Measure.uniformOfFinset Finset.univ`. -/
theorem expected_regret_finite_le_uniformOfFinset {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = Measure.uniformOfFinset (Finset.univ : Finset ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T * Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have : Nonempty ℱ := ⟨f_star⟩
  exact expected_regret_finite_le (hp₀.trans uniformOfFinset_univ_eq_uniformOn) hℱ f_star hT
    halpha_eq hsigma_nonneg actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H
    hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hc_eq

end FiniteRegret

/-! ### Linear Contextual Bandits (`ε`-Net and Continuous Prior) -/

section LinearRegret

private lemma measurableSingletonClass_of_finite_set {𝒳 𝒜 : Type*}
    (ℱ : Set (𝒳 × 𝒜 → ℝ)) (hfin : ℱ.Finite) :
    MeasurableSingletonClass ℱ := by
  classical
  let _instFin : Fintype ℱ := hfin.fintype
  refine ⟨fun f₀ ↦ ?_⟩
  have hchoose : ∀ g : ℱ, g ≠ f₀ → ∃ z : 𝒳 × 𝒜, g.1 z ≠ f₀.1 z := fun g hg ↦ by
    by_contra h; push Not at h; exact hg (Subtype.ext (funext h))
  choose z_of hz_of using fun g : {g : ℱ // g ≠ f₀} ↦ hchoose g.1 g.2
  have heq : ({f₀} : Set ℱ) =
      ⋂ g : {g : ℱ // g ≠ f₀}, (fun f : ℱ ↦ f.1 (z_of g)) ⁻¹' {f₀.1 (z_of g)} := by
    ext f
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun hf g ↦ by rw [hf], fun hf ↦ ?_⟩
    by_contra hne
    exact hz_of ⟨f, hne⟩ (hf ⟨f, hne⟩)
  rw [heq]
  exact MeasurableSet.iInter fun g ↦ (measurableSet_singleton _).preimage
    ((measurable_pi_apply (z_of g)).comp measurable_subtype_coe)

/-- **Off-Net Uniform Approximation Regret Transfer**:
if `f_true` and `f_net` are uniformly within `ε_net` on `𝒳 × 𝒜` and `f_net` is bounded above on
every available action set, then cumulative regret relative to `f_true` exceeds cumulative regret
relative to `f_net` by at most `2 * T * ε_net`. -/
theorem banditRegret_le_add_of_sup_close {𝒳 𝒜 Ω : Type*} {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (f_true f_net : 𝒳 × 𝒜 → ℝ)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (ω : Ω)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hbdd : ∀ t ω, BddAbove ((fun b ↦ f_net (x t ω, b)) '' actSet t (x t ω)))
    {ε_net : ℝ} (hclose : ∀ z : 𝒳 × 𝒜, |f_true z - f_net z| ≤ ε_net) :
    banditRegret actSet f_true x a ω ≤
      banditRegret actSet f_net x a ω + 2 * (T : ℝ) * ε_net := by
  rw [banditRegret_def, banditRegret_def]
  have hstep : ∀ t : Fin T,
      (maxActReward (actSet t (x t ω)) f_true (x t ω) - f_true (x t ω, a t ω)) ≤
      (maxActReward (actSet t (x t ω)) f_net (x t ω) - f_net (x t ω, a t ω)) + 2 * ε_net := by
    intro t
    obtain ⟨a₀, ha₀⟩ := hact_ne t ω
    have hmax_le : maxActReward (actSet t (x t ω)) f_true (x t ω) ≤
        maxActReward (actSet t (x t ω)) f_net (x t ω) + ε_net := by
      rw [maxActReward_def]
      refine csSup_le ⟨f_true (x t ω, a₀), a₀, ha₀, rfl⟩ ?_
      rintro _ ⟨b, hb, rfl⟩
      have h1 : f_true (x t ω, b) ≤ f_net (x t ω, b) + ε_net := by
        linarith [(abs_sub_le_iff.mp (hclose (x t ω, b))).1]
      have h2 : f_net (x t ω, b) ≤ maxActReward (actSet t (x t ω)) f_net (x t ω) := by
        rw [maxActReward_def]
        exact le_csSup (hbdd t ω) ⟨b, hb, rfl⟩
      linarith
    have hpt : -f_true (x t ω, a t ω) ≤ -f_net (x t ω, a t ω) + ε_net := by
      linarith [(abs_sub_le_iff.mp (hclose (x t ω, a t ω))).2]
    linarith
  calc ∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_true (x t ω) - f_true (x t ω, a t ω))
      ≤ ∑ t : Fin T, ((maxActReward (actSet t (x t ω)) f_net (x t ω) -
          f_net (x t ω, a t ω)) + 2 * ε_net) := Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (∑ t : Fin T, (maxActReward (actSet t (x t ω)) f_net (x t ω) -
          f_net (x t ω, a t ω))) + 2 * (T : ℝ) * ε_net := by
        rw [Finset.sum_add_distrib]; simp; ring

/-- **Linear Contextual Bandit Expected Regret via Finite `ε`-Nets**:
for a `d`-dimensional linear contextual bandit instantiated on a finite `ε`-net `N`
inside `Metric.closedBall 0 1` with `(N.card : ℝ) ≤ (1 + 2 / ε_net) ^ d`, unit-norm features,
uniform prior on `linRewardClass (N : Set _) phi`, `1 ≤ T`, and `alpha = 1 / √T`. -/
theorem expected_regret_linear_eps_net_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 1)
    (phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d))
    (hbound : ∀ θ ∈ N, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {ε_net : ℝ≥0} (hN_card : (N.card : ℝ) ≤ (1 + 2 / (ε_net : ℝ)) ^ d)
    {p₀ : Measure (linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi)}
    (hp₀ : p₀ = ProbabilityTheory.uniformOn
      (.univ : Set (linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi)))
    (f_star : linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (halpha_eq : alpha = 1 / Real.sqrt T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ)
    (f_samp : Fin T → Ω → linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi)
    (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T)
      (f : linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi),
      StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1),
      @Measurable (Ω × linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi) ℝ
        ((H t).prod inferInstance) _
        (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T,
      @Measurable (Ω × linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi) ℝ
        ((H t).prod inferInstance) _
        (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt
      (Real.log ((linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi).ncard : ℝ) /
        genDecouplingCoeff (linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi) 1
          ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ))) *
        ((d : ℝ) * Real.log (1 + 2 / (ε_net : ℝ)))) +
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ)) := by
  let ℱ : Set (𝒳 × 𝒜 → ℝ) := linRewardClass (N : Set (EuclideanSpace ℝ (Fin d))) phi
  have hℱ_img : ℱ = (linRewardFn phi) '' (N : Set (EuclideanSpace ℝ (Fin d))) := by
    ext f
    simp only [ℱ, mem_linRewardClass_iff, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨θ, hθ, hf⟩ ↦ ⟨θ, hθ, hf.symm⟩, fun ⟨θ, hθ, hf⟩ ↦ ⟨θ, hθ, hf.symm⟩⟩
  have hℱ_fin : ℱ.Finite := by rw [hℱ_img]; exact N.finite_toSet.image _
  let _instFin : Fintype ℱ := hℱ_fin.fintype
  have _instSing : MeasurableSingletonClass ℱ := measurableSingletonClass_of_finite_set ℱ hℱ_fin
  have hℱ_unit : IsUnitIntervalBoundedClass ℱ := by
    intro f hf z
    rw [mem_linRewardClass_iff] at hf
    rcases hf with ⟨θ, hθ, rfl⟩
    exact hbound θ (Finset.mem_coe.mp hθ) z
  have hcard_eq : (Fintype.card ℱ : ℝ) = (ℱ.ncard : ℝ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hc_eq' : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T) := by rwa [hcard_eq]
  have hfin_bound := expected_regret_finite_le hp₀ hℱ_unit f_star hT halpha_eq hsigma_nonneg
    actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H
    hmax_prod_H hact_ne hsub hcond hopt hc_eq'
  have hT_pos_nat : 0 < T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos_nat
  have halpha : 0 < alpha := by rw [halpha_eq]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hT_pos)
  have heps_pos : 0 < (alpha ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos halpha)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h𝒳 : Nonempty (𝒳 × 𝒜) := ⟨(x ⟨0, hT_pos_nat⟩ ω₀, a ⟨0, hT_pos_nat⟩ ω₀)⟩
  set dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T
  have hdc_nonneg : 0 ≤ dc := genDecouplingCoeff_nonneg hℱ_unit zero_le_one heps_pos (Or.inl h𝒳)
  have hdc_le : dc ≤ 2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ)) := by
    have hlin := genDecouplingCoeff_linRewardClass_le hN_sub
      (fun θ hθ z ↦ hbound θ (Finset.mem_coe.mp hθ) z) hphi zero_lt_one heps_pos T (Or.inl h𝒳)
    have ha2 : (alpha ^ 2)⁻¹ = (T : ℝ) := by
      rw [halpha_eq, one_div, inv_pow, inv_inv, Real.sq_sqrt hT_pos.le]
    dsimp only [dc, ℱ]
    rw [ha2]
    rw [ha2, mul_one, ← sq] at hlin
    exact hlin
  have hcard_le_N : Fintype.card ℱ ≤ N.card := by
    have hncard_le : ℱ.ncard ≤ (N : Set (EuclideanSpace ℝ (Fin d))).ncard := by
      rw [hℱ_img]; exact Set.ncard_image_le N.finite_toSet
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hncard_le
    exact hncard_le
  have : Nonempty ℱ := ⟨f_star⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ℱ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_card_nonneg : 0 ≤ Real.log (Fintype.card ℱ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hlog_card_le : Real.log (Fintype.card ℱ) ≤ (d : ℝ) * Real.log (1 + 2 / (ε_net : ℝ)) := by
    have hcast_le : (Fintype.card ℱ : ℝ) ≤ (1 + 2 / (ε_net : ℝ)) ^ d :=
      (Nat.cast_le.mpr hcard_le_N).trans hN_card
    exact (Real.log_le_log hcard_pos hcast_le).trans_eq (Real.log_pow _ d)
  have hvar_nonneg : 0 ≤ 1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdc_ub_nonneg : 0 ≤ 2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ)) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d))
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hsqrt_le : Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        dc * Real.log (Fintype.card ℱ)) ≤
      Real.sqrt ((1 + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (2 * (d : ℝ) * Real.log (1 + (T : ℝ) ^ 2 / (d : ℝ))) *
        ((d : ℝ) * Real.log (1 + 2 / (ε_net : ℝ)))) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdc_le hvar_nonneg) hlog_card_le
      hlog_card_nonneg (mul_nonneg hvar_nonneg hdc_ub_nonneg)
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Continuous Linear Contextual Bandit Expected Regret**:
combines `expected_regret_general_le_of_bound`, `logPartitionMax_le_of_supNormBall`, and
`genDecouplingCoeff_linRewardClass_le` for any `[0, 1]`-bounded linear reward class
`linRewardClass Θ phi` with `Θ ⊆ Metric.closedBall 0 1`, resolving the `c / √T` coupling in the
log-partition envelope algebraically without an auxiliary free bound parameter. -/
theorem expected_regret_linear_continuous_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hΘ : Θ ⊆ Metric.closedBall 0 1)
    (hbound : ∀ θ ∈ Θ, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {p₀ : Measure (linRewardClass Θ phi)} [IsProbabilityMeasure p₀]
    (θ_star : EuclideanSpace ℝ (Fin d)) (hθ_star : θ_star ∈ Θ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall (ℱ := linRewardClass Θ phi)
      ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
      (logPartitionRadius alpha sigmaMax T)))
    (hball_pos : 0 < (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
      ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
      (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → linRewardClass Θ phi)
    (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = linRewardFn phi θ_star (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : linRewardClass Θ phi),
      StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1),
      @Measurable (Ω × linRewardClass Θ phi) ℝ ((H t).prod inferInstance) _
        (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T,
      @Measurable (Ω × linRewardClass Θ phi) ℝ ((H t).prod inferInstance) _
        (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt ((2 * max 1 (Real.log (1 / (p₀ (supNormBall
        (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        (logPartitionRadius alpha sigmaMax T))).toReal) + alpha / 2) +
      4 / ((T : ℝ) * genDecouplingCoeff (linRewardClass Θ phi) 1 ((alpha ^ 2)⁻¹) T)) /
      genDecouplingCoeff (linRewardClass Θ phi) 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet (linRewardFn phi θ_star) x a ω ∂P ≤
      (9 / 4 : ℝ) * Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (2 * max 1 (Real.log (1 / (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
            ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
            (logPartitionRadius alpha sigmaMax T))).toReal) + alpha / 2) *
          (2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ))) + 4 / (T : ℝ))) +
      2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) := by
  let f_star : linRewardClass Θ phi :=
    ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
  have hℱ_unit : IsUnitIntervalBoundedClass (linRewardClass Θ phi) := by
    intro f hf z; rw [mem_linRewardClass_iff] at hf; rcases hf with ⟨θ, hθ, rfl⟩
    exact hbound θ hθ z
  set L : ℝ := Real.log (1 / (p₀ (supNormBall f_star (logPartitionRadius alpha sigmaMax T))).toReal)
  set M : ℝ := max 1 (L + alpha / 2)
  set dc : ℝ := genDecouplingCoeff (linRewardClass Θ phi) 1 ((alpha ^ 2)⁻¹) T
  have hT_pos_nat : 0 < T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos_nat
  have heps_pos : 0 < (alpha ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos halpha_pos)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h𝒳 : Nonempty (𝒳 × 𝒜) := ⟨(x ⟨0, hT_pos_nat⟩ ω₀, a ⟨0, hT_pos_nat⟩ ω₀)⟩
  have hdc_nonneg : 0 ≤ dc :=
    genDecouplingCoeff_nonneg hℱ_unit zero_le_one heps_pos (Or.inl h𝒳)
  have hM_one : 1 ≤ M := le_max_left _ _
  by_cases hdc_pos : 0 < dc
  · set Z_bound : ℝ := 2 * M + 4 / ((T : ℝ) * dc)
    have hZ_one : 1 ≤ Z_bound := by
      have : 0 < 4 / ((T : ℝ) * dc) := by positivity
      linarith [hM_one]
    have hZ_sup : L + alpha / 2 + c / Real.sqrt T ≤ Z_bound := by
      have hc_div : c / Real.sqrt T = 2 * Real.sqrt (Z_bound / ((T : ℝ) * dc)) := by
        rw [hc_eq]
        rw [mul_div_assoc, ← Real.sqrt_div (div_nonneg (by linarith) hdc_nonneg),
          div_div, mul_comm dc]
      have hamgm : 2 * Real.sqrt (Z_bound / ((T : ℝ) * dc)) ≤
          Z_bound / 2 + 2 / ((T : ℝ) * dc) := by
        set u := Real.sqrt (Z_bound / 2)
        set v := Real.sqrt (2 / ((T : ℝ) * dc))
        have huv : 2 * (u * v) = 2 * Real.sqrt (Z_bound / ((T : ℝ) * dc)) := by
          rw [← Real.sqrt_mul (by linarith)]; congr 2; field_simp [hT_pos.ne', hdc_pos.ne']
        have hu2 : u ^ 2 = Z_bound / 2 := Real.sq_sqrt (by linarith)
        have hv2 : v ^ 2 = 2 / ((T : ℝ) * dc) := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (u - v)]
      have hL_le : L + alpha / 2 ≤ Z_bound / 2 - 2 / ((T : ℝ) * dc) := by
        have : L + alpha / 2 ≤ M := le_max_right _ _
        have heq : Z_bound / 2 - 2 / ((T : ℝ) * dc) = M := by dsimp only [Z_bound]; ring
        linarith
      linarith
    have hc_nonneg : 0 ≤ c := by rw [hc_eq]; positivity
    have heps_meas : ∀ s : Fin T, AEStronglyMeasurable (eps s) P := fun s ↦
      aestronglyMeasurable_of_isCondSubgaussianNoise (hsub s)
    have hmeas_cent : ∀ (t : Fin T) (ω : Ω),
        AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀ :=
      fun t ω ↦ (measurable_fgtsVaCenteredPotential_apply (H t) f_star alpha c sigma actSet
        x a r t (hr_prev_H t) (hf_prod_H t) (hmax_prod_H t) ω).aemeasurable
    have hZ_log := (logPartitionMax_le_of_supNormBall hℱ_unit f_star halpha_pos halpha_le hc_nonneg
      hsigmaMax hT hsigma_nonneg hsigma_le hball_meas hball_pos actSet x a r eps hr G hG_le
      heps_meas hsub hact_ne hmeas_cent).trans (max_le hZ_one hZ_sup)
    have hgen := expected_regret_general_le_of_bound hℱ_unit f_star halpha_pos hsigma_nonneg
      actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H
      hmax_prod_H hact_ne hsub hcond hopt hZ_one hZ_log hc_eq
    have hdc_le : dc ≤ 2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) := by
      have hlin := genDecouplingCoeff_linRewardClass_le hΘ hbound hphi zero_lt_one heps_pos T
        (Or.inl h𝒳)
      rwa [mul_one] at hlin
    have hZdc : Z_bound * dc ≤ 2 * M *
        (2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ))) + 4 / (T : ℝ) := by
      have heq : Z_bound * dc = 2 * M * dc + 4 / (T : ℝ) := by
        dsimp only [Z_bound]; field_simp [hT_pos.ne', hdc_pos.ne']
      rw [heq]; gcongr
    have hvar_nonneg : 0 ≤ alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg T))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt_le : Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
          Z_bound * dc) ≤
        Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
          (2 * M * (2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ))) +
            4 / (T : ℝ))) := by
      refine Real.sqrt_le_sqrt ?_; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hZdc hvar_nonneg
    linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  · push Not at hdc_pos
    have hreg0 : ∀ ω, banditRegret actSet (linRewardFn phi θ_star) x a ω = 0 := fun ω ↦
      banditRegret_eq_zero_of_genDecouplingCoeff_le_zero hℱ_unit f_star hT_pos_nat actSet x a
        f_samp zero_le_one heps_pos hdc_pos ω (hopt ω)
    have h0 : ∫ ω, banditRegret actSet (linRewardFn phi θ_star) x a ω ∂P = 0 := by simp [hreg0]
    rw [h0]
    have hdc_ub_nonneg : 0 ≤ 2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d))
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    positivity

/-- **Continuous Linear Contextual Bandit Expected Regret under Volumetric Prior-Mass Bound**:
specializes `expected_regret_linear_continuous_le` when `p₀` assigns at least `(δ / 2) ^ d` mass
to `supNormBall f_star δ`. -/
theorem expected_regret_linear_continuous_le_of_ball_lower {𝒳 𝒜 Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {phi : 𝒳 × 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hΘ : Θ ⊆ Metric.closedBall 0 1)
    (hbound : ∀ θ ∈ Θ, ∀ z : 𝒳 × 𝒜, linRewardFn phi θ z ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ z : 𝒳 × 𝒜, ‖phi z‖ ≤ 1)
    {p₀ : Measure (linRewardClass Θ phi)} [IsProbabilityMeasure p₀]
    (θ_star : EuclideanSpace ℝ (Fin d)) (hθ_star : θ_star ∈ Θ)
    {alpha c sigmaMax : ℝ} (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1)
    (hsigmaMax : 0 < sigmaMax) {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1) (hsigma_le : ∀ s : Fin T, sigma s.1 ≤ sigmaMax)
    (hball_meas : MeasurableSet (supNormBall (ℱ := linRewardClass Θ phi)
      ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
      (logPartitionRadius alpha sigmaMax T)))
    (hball_ge : (logPartitionRadius alpha sigmaMax T / 2) ^ d ≤
      (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        (logPartitionRadius alpha sigmaMax T))).toReal)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → linRewardClass Θ phi)
    (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = linRewardFn phi θ_star (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : linRewardClass Θ phi),
      StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1),
      @Measurable (Ω × linRewardClass Θ phi) ℝ ((H t).prod inferInstance) _
        (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T,
      @Measurable (Ω × linRewardClass Θ phi) ℝ ((H t).prod inferInstance) _
        (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt ((2 * max 1 (Real.log (1 / (p₀ (supNormBall
        (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
        (logPartitionRadius alpha sigmaMax T))).toReal) + alpha / 2) +
      4 / ((T : ℝ) * genDecouplingCoeff (linRewardClass Θ phi) 1 ((alpha ^ 2)⁻¹) T)) /
      genDecouplingCoeff (linRewardClass Θ phi) 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet (linRewardFn phi θ_star) x a ω ∂P ≤
      (9 / 4 : ℝ) * Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (8 * (d : ℝ) ^ 2 * Real.log (2 / logPartitionRadius alpha sigmaMax T) *
          Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) + 4 / (T : ℝ))) +
      2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) := by
  set δ := logPartitionRadius alpha sigmaMax T
  have hδ_pos : 0 < δ := logPartitionRadius_pos hT halpha_pos hsigmaMax
  have hpow_pos : 0 < (δ / 2) ^ d := pow_pos (half_pos hδ_pos) d
  have hball_pos : 0 < (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
      ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩ δ)).toReal :=
    lt_of_lt_of_le hpow_pos hball_ge
  have hcont := expected_regret_linear_continuous_le hΘ hbound hphi θ_star hθ_star halpha_pos
    halpha_le hsigmaMax hT hsigma_nonneg hsigma_le hball_meas hball_pos actSet x a r eps f_samp
    H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt
    hc_eq
  have hL_le : Real.log (1 / (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
      ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩ δ)).toReal) ≤
      (d : ℝ) * Real.log (2 / δ) := by
    have hinv : 1 / (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩ δ)).toReal ≤
        (2 / δ) ^ d := by
      refine (one_div_le_one_div_of_le hpow_pos hball_ge).trans_eq ?_
      rw [one_div, ← inv_pow, inv_div]
    exact (Real.log_le_log (one_div_pos.mpr hball_pos) hinv).trans_eq (Real.log_pow _ d)
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [logPartitionRadius_def]
    have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h1 : alpha ^ 2 / (2 * (T : ℝ)) ≤ 1 / 2 :=
      div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by linarith)
    have hmin_nonneg : 0 ≤ min (1 : ℝ) sigmaMax⁻¹ := (lt_min zero_lt_one (inv_pos.mpr hsigmaMax)).le
    exact (mul_le_mul h1 (min_le_left _ _) hmin_nonneg (by norm_num)).trans_eq (mul_one _)
  have h2δ_ge4 : 4 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
  have hlog_ge1 : 1 ≤ Real.log (2 / δ) := by
    have : Real.exp 1 ≤ 2 / δ := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdlog_ge1 : 1 ≤ (d : ℝ) * Real.log (2 / δ) := by nlinarith
  have hM_le : max 1 (Real.log (1 / (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
        ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩ δ)).toReal) +
      alpha / 2) ≤ 2 * (d : ℝ) * Real.log (2 / δ) := max_le (by linarith) (by linarith)
  have hvar_nonneg : 0 ≤ alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdc_ub_nonneg : 0 ≤ 2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d))
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hsqrt_le : Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (2 * max 1 (Real.log (1 / (p₀ (supNormBall (ℱ := linRewardClass Θ phi)
            ⟨linRewardFn phi θ_star, mem_linRewardClass_iff.mpr ⟨θ_star, hθ_star, rfl⟩⟩
            δ)).toReal) + alpha / 2) *
          (2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ))) + 4 / (T : ℝ))) ≤
      Real.sqrt ((alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2) *
        (8 * (d : ℝ) ^ 2 * Real.log (2 / δ) *
          Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) + 4 / (T : ℝ))) := by
    refine Real.sqrt_le_sqrt ?_
    have hprod_eq : 2 * (2 * (d : ℝ) * Real.log (2 / δ)) *
        (2 * (d : ℝ) * Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ))) =
        8 * (d : ℝ) ^ 2 * Real.log (2 / δ) *
          Real.log (1 + (alpha ^ 2)⁻¹ * (T : ℝ) / (d : ℝ)) := by ring
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hvar_nonneg
    rw [← hprod_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le zero_le_two) hdc_ub_nonneg
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 9 / 4)]

end LinearRegret

/-! ### Deterministic and Homoscedastic Specializations -/

section Specializations

private lemma sum_sigma_sq_eq_zero {T : ℕ} {sigma : ℕ → ℝ}
    (hsigma_zero : ∀ s : Fin T, sigma s.1 = 0) :
    ∑ t ∈ Finset.range T, (sigma t) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [hsigma_zero ⟨t, Finset.mem_range.mp ht⟩, sq, mul_zero]

/-- **Deterministic-Reward Expected Regret Bound**:
when every noise scale vanishes (`sigma s = 0`), the total-variance term drops out and
regret scales as `O(√(dc * log |ℱ|) + dc)`. -/
theorem expected_regret_deterministic_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_zero : ∀ s : Fin T, sigma s.1 = 0)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt (genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T * Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have hfin := expected_regret_finite_le hp₀ hℱ f_star hT halpha_eq
    (fun s ↦ (hsigma_zero s).symm.le) actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr
    hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hc_eq
  rwa [sum_sigma_sq_eq_zero hsigma_zero, add_zero, one_mul] at hfin

/-- **Deterministic Small-`α` Minimax-Optimal Expected Regret Bound**:
when `sigma s = 0` and `alpha` is small enough that `alpha ^ 2 * T * Z_bound ≤ dc`, regret is
`O(dc)` with explicit constant `13 / 4`. -/
theorem expected_regret_deterministic_small_alpha_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (halpha : 0 < alpha) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_zero : ∀ s : Fin T, sigma s.1 = 0)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    {Z_bound : ℝ} (hZ_one : 1 ≤ Z_bound)
    (hZ_le : logPartitionMax P p₀ f_star alpha c sigma actSet x a r ≤ Z_bound)
    (hc_eq : c = 2 * Real.sqrt (Z_bound / genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T))
    (hsmall : alpha ^ 2 * (T : ℝ) * Z_bound ≤ genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (13 / 4 : ℝ) * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have hgen := expected_regret_general_le_of_bound hℱ f_star halpha
    (fun s ↦ (hsigma_zero s).symm.le) actSet x a r eps f_samp H G hH_le_G hG_le hG_mono hr
    hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hZ_one hZ_le hc_eq
  rw [sum_sigma_sq_eq_zero hsigma_zero, add_zero] at hgen
  set dc : ℝ := genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T
  have heps_pos : 0 < (alpha ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos halpha)
  have hdc_nonneg : 0 ≤ dc := by
    by_cases hT : T = 0
    · subst hT; exact genDecouplingCoeff_nonneg hℱ zero_le_one heps_pos (Or.inr rfl)
    · obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
      exact genDecouplingCoeff_nonneg hℱ zero_le_one heps_pos
        (Or.inl ⟨(x ⟨0, Nat.pos_of_ne_zero hT⟩ ω₀, a ⟨0, Nat.pos_of_ne_zero hT⟩ ω₀)⟩)
  have hsqrt_le : Real.sqrt (alpha ^ 2 * (T : ℝ) * Z_bound * dc) ≤ dc := by
    calc Real.sqrt (alpha ^ 2 * (T : ℝ) * Z_bound * dc)
        ≤ Real.sqrt (dc * dc) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsmall hdc_nonneg)
      _ = dc := by rw [← sq, Real.sqrt_sq hdc_nonneg]
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 9 / 4)]

private lemma regStd_homoscedastic {T : ℕ} (hT : 1 ≤ T) {sigma : ℕ → ℝ}
    (hsigma_one : ∀ s : Fin T, sigma s.1 = 1) (s : Fin T) :
    regStd (1 / Real.sqrt T) sigma s.1 = 1 := by
  have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt_ge : 1 ≤ Real.sqrt T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_one
  have halpha_le : 1 / Real.sqrt T ≤ 1 := div_le_one_of_le₀ hsqrt_ge (Real.sqrt_nonneg T)
  change max (sigma s.1) (1 / Real.sqrt T) = 1
  rw [hsigma_one s, max_eq_left halpha_le]

/-- **Homoscedastic Likelihood Precision Weight**:
when `sigma s = 1` for all `s < T` (`1 ≤ T`) and `alpha = 1 / √T`, `invVarWeight = 1`
independently of the horizon `T`. -/
theorem invVarWeight_homoscedastic {T : ℕ} (hT : 1 ≤ T) {sigma : ℕ → ℝ}
    (hsigma_one : ∀ s : Fin T, sigma s.1 = 1) (t : Fin T) :
    invVarWeight (1 / Real.sqrt T) sigma t.1 = 1 := by
  change ((regStd (1 / Real.sqrt T) sigma t.1) ^ 2)⁻¹ = 1
  rw [regStd_homoscedastic hT hsigma_one t]; norm_num

/-- **Homoscedastic Feel-Good Coefficient (Horizon-Free Schedule)**:
when `sigma s = 1` for all `s < T` (`1 ≤ T`) and `alpha = 1 / √T`,
`feelGoodCoeff c (1 / √T) sigma t = c * √(t + 1)`, independent of `T` once `c` is fixed. -/
theorem feelGoodCoeff_homoscedastic {T : ℕ} (hT : 1 ≤ T) {sigma : ℕ → ℝ}
    (hsigma_one : ∀ s : Fin T, sigma s.1 = 1) (c : ℝ) (t : Fin T) :
    feelGoodCoeff c (1 / Real.sqrt T) sigma t.1 = c * Real.sqrt ((t.1 : ℝ) + 1) := by
  have hcum : cumRegVar (1 / Real.sqrt T) sigma (t.1 + 1) = (t.1 : ℝ) + 1 := by
    have hsum : ∀ s ∈ Finset.range (t.1 + 1), (regStd (1 / Real.sqrt T) sigma s) ^ 2 = 1 := by
      intro s hs
      have hs_lt : s < T := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt t.2)
      rw [regStd_homoscedastic hT hsigma_one ⟨s, hs_lt⟩, one_pow]
    calc cumRegVar (1 / Real.sqrt T) sigma (t.1 + 1)
        = ∑ s ∈ Finset.range (t.1 + 1), (1 : ℝ) := Finset.sum_congr rfl hsum
      _ = (t.1 : ℝ) + 1 := by simp
  change c * Real.sqrt (cumRegVar (1 / Real.sqrt T) sigma (t.1 + 1)) /
    (regStd (1 / Real.sqrt T) sigma t.1) ^ 2 = _
  rw [hcum, regStd_homoscedastic hT hsigma_one t, one_pow, div_one]

/-- **Homoscedastic Standard Contextual Bandit Regret Bound (`(1 + T)` form)**:
when `sigma s = 1` for all `s < T`, reduces the total-variance sum to `T`. -/
theorem expected_regret_homoscedastic_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_one : ∀ s : Fin T, sigma s.1 = 1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt ((1 + (T : ℝ)) * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T *
        Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have hsum : ∑ t ∈ Finset.range T, (sigma t) ^ 2 = (T : ℝ) := by
    have hterm : ∀ t ∈ Finset.range T, (sigma t) ^ 2 = 1 := fun t ht ↦ by
      rw [hsigma_one ⟨t, Finset.mem_range.mp ht⟩, one_pow]
    calc ∑ t ∈ Finset.range T, (sigma t) ^ 2
        = ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_congr rfl hterm
      _ = (T : ℝ) := by simp
  have hfin := expected_regret_finite_le hp₀ hℱ f_star hT halpha_eq
    (fun s ↦ by rw [hsigma_one s]; norm_num) actSet x a r eps f_samp H G hH_le_G hG_le hG_mono
    hr hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne hsub hcond hopt hc_eq
  rwa [hsum] at hfin

/-- **Homoscedastic Standard Contextual Bandit Regret Bound (`2 * T` form)**:
bounds `1 + T ≤ 2 * T` for `1 ≤ T`, giving the standard `O(√(T * dc * log |ℱ|) + dc)` form. -/
theorem expected_regret_homoscedastic_two_mul_le {𝒳 𝒜 Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] [Fintype ℱ] [MeasurableSingletonClass ℱ]
    {p₀ : Measure ℱ} (hp₀ : p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ))
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} {sigma : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (halpha_eq : alpha = 1 / Real.sqrt T) (hsigma_one : ∀ s : Fin T, sigma s.1 = 1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (f_samp : Fin T → Ω → ℱ) (H G : Fin T → MeasurableSpace Ω)
    (hH_le_G : ∀ t : Fin T, H t ≤ G t) (hG_le : ∀ t : Fin T, G t ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (hr_prev_H : ∀ (t : Fin T) (s : Fin t.1),
      Measurable[H t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hf_prod_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (hcond : ∀ t : Fin T, HasCondDistrib (H t) (f_samp t)
      (fgtsVaPosterior p₀ alpha c sigma actSet x a r t) P)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω))
    (hc_eq : c = 2 * Real.sqrt (Real.log (Fintype.card ℱ) /
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      3 * Real.sqrt (2 * (T : ℝ) * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T *
        Real.log (Fintype.card ℱ)) +
      genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T := by
  have hbase := expected_regret_homoscedastic_le hp₀ hℱ f_star hT halpha_eq hsigma_one actSet x a
    r eps f_samp H G hH_le_G hG_le hG_mono hr hr_prev_H hf_eval_G hf_prod_H hmax_prod_H hact_ne
    hsub hcond hopt hc_eq
  have hT_pos_nat : 0 < T := by omega
  have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have halpha : 0 < alpha := by
    rw [halpha_eq]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos_nat))
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have h𝒳 : Nonempty (𝒳 × 𝒜) := ⟨(x ⟨0, hT_pos_nat⟩ ω₀, a ⟨0, hT_pos_nat⟩ ω₀)⟩
  have hdc_nonneg : 0 ≤ genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T :=
    genDecouplingCoeff_nonneg hℱ zero_le_one (inv_pos.mpr (sq_pos_of_pos halpha)) (Or.inl h𝒳)
  have : Nonempty ℱ := ⟨f_star⟩
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card ℱ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hsqrt_le : Real.sqrt ((1 + (T : ℝ)) * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T *
        Real.log (Fintype.card ℱ)) ≤
      Real.sqrt (2 * (T : ℝ) * genDecouplingCoeff ℱ 1 ((alpha ^ 2)⁻¹) T *
        Real.log (Fintype.card ℱ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hdc_nonneg) hlog_nonneg)
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 3)]

end Specializations

end Papers.arxiv_2511_02123
