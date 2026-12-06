module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03794.Interpolation
public import Papers.arxiv_2501_03794.Lemmas

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor

/-!
# Balducci Net Single Premium Moments and Asymptotics

Formalization of Section 2 (Propositions 1–4, Remarks 1–5, and the exponential-integral series
expansion) of Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
*Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single
premiums under their mortality assumption* (`arXiv:2501.03794v1`).

## Main declarations

- `Papers.arxiv_2501_03794.expectation_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.tendsto_expectation_discountFactor_pow_indicator`,
  `Papers.arxiv_2501_03794.tendsto_expectation_discountFactor_pow_indicator_of_nonneg`,
  `Papers.arxiv_2501_03794.tendsto_expectation_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.tendsto_expectation_discountFactor_pow_balducci_of_pos`:
  $m$-th moments of $\nu^{T_x}$ over finite deferred windows and infinite-horizon limits.
- `Papers.arxiv_2501_03794.tendsto_mul_cauchyExpIntegral_zero`,
  `Papers.arxiv_2501_03794.tendsto_discountFactor_pow_mul_condSurvival_atTop`,
  `Papers.arxiv_2501_03794.tendsto_balducciEiDiff_limit`,
  `Papers.arxiv_2501_03794.tendsto_propMain_summand_at_zero_mort`,
  `Papers.arxiv_2501_03794.cauchyExpIntegral_neg_eq_series`:
  boundary limits at zero survival and zero mortality, and alternating series of $\mathrm{Ei}(-z)$.
- `Papers.arxiv_2501_03794.expectation_futureLifetime_pow_balducci`,
  `Papers.arxiv_2501_03794.expectation_indicator_futureLifetime_eq`,
  `Papers.arxiv_2501_03794.expectation_indicator_futureLifetime_eq_cohort`,
  `Papers.arxiv_2501_03794.expectation_futureLifetime_balducci`,
  `Papers.arxiv_2501_03794.expectation_futureLifetime_sq_balducci`,
  `Papers.arxiv_2501_03794.tendsto_log_one_sub_div_zero`,
  `Papers.arxiv_2501_03794.tendsto_second_moment_term_zero`,
  `Papers.arxiv_2501_03794.tendsto_condSurvival_mul_pow_atTop`:
  moments of $T_x$, cohort zero-th moment, first and second moments, zero-mortality limits,
  and tail decay.
- `Papers.arxiv_2501_03794.expectation_futureLifetime_mul_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.expectation_futureLifetime_mul_discountFactor_balducci`,
  `Papers.arxiv_2501_03794.expectation_futureLifetime_mul_discountFactor_sq_balducci`,
  `Papers.arxiv_2501_03794.tendsto_increasing_m1_sum_at_zero_mort`,
  `Papers.arxiv_2501_03794.tendsto_increasing_m2_sum_at_zero_mort`:
  moments of $T_x \nu^{T_x}$ and zero-mortality limits for $m = 1, 2$.
- `Papers.arxiv_2501_03794.expectation_floor_add_one_mul_discountFactor_pow_balducci`,
  `Papers.arxiv_2501_03794.tendsto_propFour_ei_summand_at_zero_mort`,
  `Papers.arxiv_2501_03794.tendsto_propFour_total_summand_at_zero_mort`:
  $m$-th moments of $\lfloor T_x + 1 \rfloor \nu^{T_x}$ and zero-mortality summand limits.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`, Section 2):
- Proposition 1, Eqs. (11)–(12) (`sn-article.tex:200-216`), Remarks 1–2 (`sn-article.tex:218-238`),
  and Eq. (14) (`sn-article.tex:242-244`): Section `PropositionOne`.
- Proposition 2, Eqs. (15)–(18) (`sn-article.tex:251-270`), and Remark 3 (`sn-article.tex:272-278`):
  Section `PropositionTwo`.
- Proposition 3, Eqs. (19)–(21) (`sn-article.tex:286-316`), and Remark 4 (`sn-article.tex:318-322`):
  Section `PropositionThree`.
- Proposition 4, Eq. (22) (`sn-article.tex:330-344`), and Remark 5 (`sn-article.tex:346-349`):
  Section `PropositionFour`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2501_03794

/-! ### Shared integral, integrability, telescoping, and asymptotic helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_indicator_Ico_condAtAge_of_bounded (P : Measure Ω)
    (X : Ω → ℝ) [HasPDF X P volume] (x l n : ℕ) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ t ∈ Set.Ico (l : ℝ) ((l : ℝ) + n), ‖g t‖ ≤ C) :
    Integrable (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω))
      (condAtAge P X x) := by
  have hfin : IsFiniteMeasure (condAtAge P X x) := by rw [condAtAge_def]; infer_instance
  obtain ⟨C, hC⟩ := hg_bdd
  refine Integrable.of_bound ((hg_meas.indicator measurableSet_Ico).comp_aemeasurable
    (aemeasurable_futureLifetime_condAtAge P X x)).aestronglyMeasurable (max C 0)
    (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : futureLifetime X x ω ∈ Set.Ico (l : ℝ) ((l : ℝ) + n)
  · rw [Set.indicator_of_mem hω]; exact (hC _ hω).trans (le_max_left C 0)
  · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_max_right C 0

private lemma integrable_indicator_Ico_condAtAge_of_continuous (P : Measure Ω)
    (X : Ω → ℝ) [HasPDF X P volume] (x l n : ℕ) {g : ℝ → ℝ} (hg_cont : Continuous g) :
    Integrable (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω))
      (condAtAge P X x) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (l : ℝ) ((l : ℝ) + n)) hg_cont.continuousOn
  exact integrable_indicator_Ico_condAtAge_of_bounded P X x l n hg_cont.measurable
    ⟨C, fun t ht ↦ hC t (Set.Ico_subset_Icc_self ht)⟩

private lemma sum_Ico_sub_real (f : ℝ → ℝ) (l n : ℕ) :
    ∑ k ∈ Finset.Ico l (l + n), (f (k : ℝ) - f ((k : ℝ) + 1)) = f (l : ℝ) - f ((l : ℝ) + n) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
    Finset.sum_range_sub' (fun k ↦ f ((l : ℝ) + k)) n

private lemma integral_condAtAge_Ico_balducci_eq_interval {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l n : ℕ}
    (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hint : Integrable (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g
      (futureLifetime X x ω)) (condAtAge P X x)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator g (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n), condSurvival P X x ((k : ℝ) + 1) * (oneYrMort P X (x + k) *
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          g t / (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) := by
  rw [integral_condAtAge_indicator_Ico_eq_sum_balducci hBal l n hx hp
    hg_meas.aestronglyMeasurable hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm (k : ℝ) 1]; ring

private lemma balducciDen_pure_pos {k : ℕ} {q : ℝ} (hq1 : q < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) : 0 < 1 - ((k : ℝ) + 1 - t) * q := by
  rcases le_or_gt q 0 with hq0 | hq0
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2] : 0 ≤ (k : ℝ) + 1 - t) hq0]
  · nlinarith [ht.1, ht.2]

private lemma ibp_balducci_sq_condSurvival {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (x k : ℕ) (hp : 0 < oneYrSurv P X (x + k)) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1), HasDerivAt u (u' t) t)
    (hu' : ContinuousOn u' (Set.Icc (k : ℝ) ((k : ℝ) + 1))) :
    condSurvival P X x ((k : ℝ) + 1) * (oneYrMort P X (x + k) *
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          u t / (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) =
      (condSurvival P X x k * u k - condSurvival P X x ((k : ℝ) + 1) * u ((k : ℝ) + 1)) +
        condSurvival P X x ((k : ℝ) + 1) * ∫ t in (k : ℝ)..((k : ℝ) + 1),
          u' t / (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) := by
  set q := oneYrMort P X (x + k)
  have hq1 : q < 1 := oneYrMort_lt_one_iff.mpr hp
  let v : ℝ → ℝ := fun t ↦ -(1 - ((k : ℝ) + 1 - t) * q)⁻¹
  let v' : ℝ → ℝ := fun t ↦ q / (1 - ((k : ℝ) + 1 - t) * q) ^ 2
  have hv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1), HasDerivAt v (v' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hden := balducciDen_pure_pos hq1 ht
    exact (((((hasDerivAt_id t).const_sub ((k : ℝ) + 1)).mul_const q).const_sub (1 : ℝ)).inv
      hden.ne').neg.congr_deriv (by dsimp [v']; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'.intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_const.div (by fun_prop) fun t ht ↦
      pow_ne_zero 2 (balducciDen_pure_pos hq1 ht).ne').intervalIntegrable_of_Icc (by linarith))
  have hlhs : q * ∫ t in (k : ℝ)..((k : ℝ) + 1), u t / (1 - (1 + (k : ℝ) - t) * q) ^ 2 =
      ∫ t in (k : ℝ)..((k : ℝ) + 1), u t * v' t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [v']; rw [add_comm 1 (k : ℝ)]; ring
  have hrhs1 : u ((k : ℝ) + 1) * v ((k : ℝ) + 1) - u k * v k = u k / (1 - q) - u ((k : ℝ) + 1) := by
    dsimp [v]; rw [show 1 - ((k : ℝ) + 1 - ((k : ℝ) + 1)) * q = 1 by ring,
      show 1 - ((k : ℝ) + 1 - (k : ℝ)) * q = 1 - q by ring]; ring
  have hrhs2 : ∫ t in (k : ℝ)..((k : ℝ) + 1), u' t * v t =
      -∫ t in (k : ℝ)..((k : ℝ) + 1), u' t / (1 - ((k : ℝ) + 1 - t) * q) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [v]; ring
  rw [← hlhs, hrhs1, hrhs2] at hibp
  have h1q : 1 - q = oneYrSurv P X (x + k) := by
    rw [show q = oneYrMort P X (x + k) from rfl, oneYrMort_def]; ring
  have hq_eq : q * ∫ t in (k : ℝ)..((k : ℝ) + 1), u t / (1 - (1 + (k : ℝ) - t) * q) ^ 2 =
      u k / oneYrSurv P X (x + k) - u ((k : ℝ) + 1) +
        ∫ t in (k : ℝ)..((k : ℝ) + 1), u' t / (1 - ((k : ℝ) + 1 - t) * q) := by
    rw [← h1q]; linarith
  have hdiv : condSurvival P X x ((k : ℝ) + 1) * (u k / oneYrSurv P X (x + k)) =
      condSurvival P X x k * u k := by
    rw [condSurvival_add_one_eq_mul P X x k]; field_simp [hp.ne']
  rw [hq_eq, mul_add, mul_sub, hdiv]

private lemma tendsto_integral_div_balducci_at_zero (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1))) :
    Tendsto (fun q : ℝ ↦ ∫ t in (k : ℝ)..((k : ℝ) + 1), f t / (1 - ((k : ℝ) + 1 - t) * q))
      (𝓝[>] 0) (𝓝 (∫ t in (k : ℝ)..((k : ℝ) + 1), f t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (k : ℝ) ((k : ℝ) + 1)) hf
  have hM0 : 0 ≤ M := (norm_nonneg (f k)).trans (hM k (left_mem_Icc.mpr (by linarith)))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / (4 * (M + 1))), lt_min (by norm_num) (by positivity),
    fun {q} hq hqd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hq] at hqd
  have hq_half : q < 1 / 2 := hqd.trans_le (min_le_left _ _)
  have hfq_cont : ContinuousOn (fun t ↦ f t / (1 - ((k : ℝ) + 1 - t) * q))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    hf.div (by fun_prop) fun t ht ↦ (balducciDen_pure_pos (by linarith) ht).ne'
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (hfq_cont.intervalIntegrable_of_Icc (by linarith)) (hf.intervalIntegrable_of_Icc (by linarith))]
  have hbd : ∀ t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1),
      ‖f t / (1 - ((k : ℝ) + 1 - t) * q) - f t‖ ≤ 2 * M * q := fun t ht ↦ by
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht_cc := Set.Ioc_subset_Icc_self ht
    have hpos : 0 ≤ (k : ℝ) + 1 - t := by linarith [ht_cc.2]
    have hmul_le : ((k : ℝ) + 1 - t) * q ≤ q := mul_le_of_le_one_left hq.le (by linarith [ht_cc.1])
    have hden : (1 / 2 : ℝ) ≤ 1 - ((k : ℝ) + 1 - t) * q := by linarith
    have hden_pos : 0 < 1 - ((k : ℝ) + 1 - t) * q := by linarith
    rw [show f t / (1 - ((k : ℝ) + 1 - t) * q) - f t =
        f t * (((k : ℝ) + 1 - t) * q) / (1 - ((k : ℝ) + 1 - t) * q) by
      field_simp [hden_pos.ne']; ring, norm_div, norm_mul,
      Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg (mul_nonneg hpos hq.le)]
    calc ‖f t‖ * (((k : ℝ) + 1 - t) * q) / (1 - ((k : ℝ) + 1 - t) * q)
      _ ≤ (M * q) / (1 / 2) := div_le_div₀ (mul_nonneg hM0 hq.le)
          (mul_le_mul (hM t ht_cc) hmul_le (mul_nonneg hpos hq.le) hM0) (by norm_num) hden
      _ = 2 * M * q := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [show |(k : ℝ) + 1 - (k : ℝ)| = 1 by norm_num, mul_one, Real.norm_eq_abs] at hint_le
  have h4 : 4 * (M + 1) * q < ε := by
    rw [mul_comm, ← lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
    exact hqd.trans_le (min_le_right _ _)
  nlinarith [hint_le, hq.le, hM0, h4]

private lemma tendsto_mul_condSurvival_atTop_of_dominated {P : Measure Ω}
    {X : Ω → ℝ} [HasPDF X P volume] {x l : ℕ} {h : ℕ → ℝ} {G : Ω → ℝ}
    (hh_nonneg : ∀ n, 0 ≤ h n) (hint : Integrable G (condAtAge P X x))
    (hdom : ∀ n, ∀ᵐ ω ∂(condAtAge P X x),
      ((l + n : ℕ) : ℝ) ≤ futureLifetime X x ω → h n ≤ G ω) :
    Tendsto (fun n : ℕ ↦ h n * condSurvival P X x (l + n)) atTop (𝓝 0) := by
  let s : ℕ → Set Ω := fun n ↦ futureLifetime X x ⁻¹' Set.Ici (((l + n : ℕ) : ℝ))
  have hs_nm : ∀ n, NullMeasurableSet (s n) (condAtAge P X x) := fun n ↦
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ici
  have heq : ∀ n : ℕ, h n * condSurvival P X x (l + n) =
      ∫ ω, (s n).indicator (fun _ ↦ h n) ω ∂(condAtAge P X x) := fun n ↦ by
    have hprob : condSurvival P X x ((l + n : ℕ) : ℝ) = (condAtAge P X x).real (s n) :=
      (prob_futureLifetime_ge_eq_condSurvival x (Nat.cast_nonneg (l + n))).symm
    rw [← Nat.cast_add, hprob, integral_indicator₀ (hs_nm n), setIntegral_const, smul_eq_mul,
      mul_comm]
  simp_rw [heq]
  rw [← integral_zero (μ := condAtAge P X x) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖G ω‖)
    (fun n ↦ aestronglyMeasurable_const.indicator₀ (hs_nm n)) hint.norm (fun n ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_)
  · filter_upwards [hdom n] with ω hω
    by_cases hmem : ω ∈ s n
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hh_nonneg n)]
      exact (hω hmem).trans (le_abs_self _)
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
  · obtain ⟨N, hN⟩ := exists_nat_gt (futureLifetime X x ω - l)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hnot : ω ∉ s n := by
      simp only [s, Set.mem_preimage, Set.mem_Ici, Nat.cast_add, not_le]
      linarith [(Nat.cast_le.mpr hn : (N : ℝ) ≤ n)]
    rw [Set.indicator_of_notMem hnot]

private lemma tendsto_condSurvival_atTop {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] {x l : ℕ} (hx : 0 < lifetimeSurvival P X x) :
    Tendsto (fun n : ℕ ↦ condSurvival P X x (l + n)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (condAtAge P X x) := isProbabilityMeasure_condAtAge hx
  simpa using tendsto_mul_condSurvival_atTop_of_dominated (h := fun _ ↦ (1 : ℝ))
    (G := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (integrable_const 1)
    (fun _ ↦ ae_of_all _ fun _ _ ↦ le_rfl)

private lemma integral_exp_neg_mul_unit (k : ℕ) {α : ℝ} (hα : α ≠ 0) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), Real.exp (-α * t) =
      (Real.exp (-α * k) - Real.exp (-α * ((k : ℝ) + 1))) / α := by
  have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun u ↦ -Real.exp (-α * u) / α) (Real.exp (-α * t)) t := fun t _ ↦
    ((((hasDerivAt_id' t).const_mul (-α)).exp.neg).div_const α).congr_deriv (by simp [hα])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t)).intervalIntegrable _ _)]; ring

private lemma integral_exp_neg_mul_div_balducci_pure {α : ℝ} (hα : α ≠ 0) {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), Real.exp (-α * t) / (1 - ((k : ℝ) + 1 - t) * q) =
      Real.exp (-α * (1 + (k : ℝ) - 1 / q)) / q *
        (Real.cauchyExpIntegral (-α / q) - Real.cauchyExpIntegral (-α * (1 - q) / q)) := by
  let z : ℝ → ℝ := fun t ↦ -α * ((1 - q) / q + t - k)
  let C : ℝ := Real.exp (-α * (1 + (k : ℝ) - 1 / q)) / q
  have hz_ne : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1), z t ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact mul_ne_zero (neg_ne_zero.mpr hα)
      (by linarith [ht.1, div_pos (sub_pos.mpr hq1) hq0] : (1 - q) / q + t - k ≠ 0)
  have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun u ↦ C * Real.cauchyExpIntegral (z u))
        (Real.exp (-α * t) / (1 - ((k : ℝ) + 1 - t) * q)) t := fun t ht ↦ by
    have hz_d : HasDerivAt z (-α) t := by
      simpa only [mul_one] using
        (((hasDerivAt_id' t).const_add ((1 - q) / q)).sub_const (k : ℝ)).const_mul (-α)
    refine ((Real.hasDerivAt_cauchyExpIntegral (hz_ne t ht)).comp t hz_d |>.const_mul C).congr_deriv
      ?_
    have hexp : Real.exp (-α * (1 + (k : ℝ) - 1 / q)) * Real.exp (z t) = Real.exp (-α * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [z]; field_simp [hq0.ne']; ring
    have hden : q * ((1 - q) / q + t - k) = 1 - ((k : ℝ) + 1 - t) * q := by
      field_simp [hq0.ne']; ring
    have hzt : z t ≠ 0 := hz_ne t ht
    calc C * (Real.exp (z t) / z t * -α)
      _ = (Real.exp (-α * (1 + (k : ℝ) - 1 / q)) * Real.exp (z t)) * (-α / (q * z t)) := by
            dsimp [C]; field_simp [hq0.ne', hzt]
      _ = Real.exp (-α * t) / (1 - ((k : ℝ) + 1 - t) * q) := by
            rw [hexp, ← hden]; dsimp [z]; field_simp [hq0.ne', hα]
  have hint : IntervalIntegrable
      (fun t ↦ Real.exp (-α * t) / (1 - ((k : ℝ) + 1 - t) * q)) volume k ((k : ℝ) + 1) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      (balducciDen_pure_pos hq1 ht).ne').intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub]
  congr 1
  rw [show z ((k : ℝ) + 1) = -α / q by dsimp [z]; field_simp [hq0.ne']; ring,
    show z (k : ℝ) = -α * (1 - q) / q by dsimp [z]; field_simp [hq0.ne']; ring]

private lemma intervalIntegrable_exp_neg_mul_div_balducci (k : ℕ) {α q : ℝ} (hq1 : q < 1) :
    IntervalIntegrable (fun t ↦ Real.exp (-α * t) / (1 - ((k : ℝ) + 1 - t) * q))
      volume k ((k : ℝ) + 1) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
    (balducciDen_pure_pos hq1 ht).ne').intervalIntegrable_of_Icc (by linarith)

end Helpers

/-! ### Proposition 1, infinite-horizon limits, Remarks 1–2, and series expansion -/

section PropositionOne

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-form $m$-th moment of $\nu^{T_x}$ over $l \le T_x < l + n$ under Balducci interpolation
for arbitrary $m, n \in \mathbb{N}$ and $i > -1$ when $p_{x+k}, q_{x+k} > 0$ on $[l, l + n)$. -/
theorem expectation_discountFactor_pow_balducci {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l m n : ℕ} {i : ℝ}
    (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x) =
      discountFactor i ^ (m * l) * condSurvival P X x l -
        discountFactor i ^ (m * (l + n)) * condSurvival P X x (l + n) +
        (m : ℝ) * forceOfInterest i * ∑ k ∈ Finset.Ico l (l + n),
          discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
            (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i) := by
  have hcont : Continuous (fun t : ℝ ↦ discountFactor i ^ ((m : ℝ) * t)) :=
    continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_ne_zero hi))
  rw [integral_condAtAge_Ico_balducci_eq_interval hBal hx hp hcont.measurable
    (integrable_indicator_Ico_condAtAge_of_continuous P X x l n hcont)]
  have hterm : ∀ k ∈ Finset.Ico l (l + n),
      condSurvival P X x ((k : ℝ) + 1) * (oneYrMort P X (x + k) *
          ∫ t in (k : ℝ)..((k : ℝ) + 1), discountFactor i ^ ((m : ℝ) * t) /
            (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) =
        (discountFactor i ^ ((m : ℝ) * (k : ℝ)) * condSurvival P X x (k : ℝ) -
          discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) * condSurvival P X x ((k : ℝ) + 1)) +
        (m : ℝ) * forceOfInterest i *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
            (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i)) := fun k hk ↦ by
    rw [oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit hi (hp k hk) (hq k hk)]
    have hcs1 : condSurvival P X x ((k : ℝ) + 1) *
        (discountFactor i ^ ((m : ℝ) * (k : ℝ)) / oneYrSurv P X (x + k)) =
        discountFactor i ^ ((m : ℝ) * (k : ℝ)) * condSurvival P X x (k : ℝ) := by
      rw [condSurvival_add_one_eq_mul P X x k]; field_simp [(hp k hk).ne']
    rw [mul_add, mul_sub, hcs1]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_Ico_sub_real (fun t ↦ discountFactor i ^ ((m : ℝ) * t) * condSurvival P X x t) l n,
    ← Finset.mul_sum, show (m : ℝ) * (l : ℝ) = ((m * l : ℕ) : ℝ) by push_cast; ring,
    show (m : ℝ) * ((l : ℝ) + n) = ((m * (l + n) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]

/-- Tail expectation limit as $n \to \infty$ for the finite-window discounted payoff
$\nu^{m T_x} \mathbbm{1}_{\{l \le T_x < l + n\}}$ under general tail integrability. -/
theorem tendsto_expectation_discountFactor_pow_indicator (P : Measure Ω) (X : Ω → ℝ)
    [HasPDF X P volume] (x l m : ℕ) (i : ℝ)
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator
      (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω)) (condAtAge P X x)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))
      atTop (𝓝 (∫ ω, (Set.Ici (l : ℝ)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))) :=
  tendsto_integral_condAtAge_indicator_Ico P X x l hint

private lemma integrable_Ici_discountFactor_pow_of_nonneg (P : Measure Ω)
    (X : Ω → ℝ) [HasPDF X P volume] (x l m : ℕ) {i : ℝ} (hi : 0 ≤ i) :
    Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator
      (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω)) (condAtAge P X x) := by
  have hfin : IsFiniteMeasure (condAtAge P X x) := by rw [condAtAge_def]; infer_instance
  have hcont : Continuous (fun t : ℝ ↦ discountFactor i ^ ((m : ℝ) * t)) :=
    continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_ne_zero (by linarith)))
  have hle1 : discountFactor i ≤ 1 := by
    rw [discountFactor_def]; exact inv_le_one_of_one_le₀ (by linarith)
  refine Integrable.of_bound ((hcont.measurable.indicator measurableSet_Ici).comp_aemeasurable
    (aemeasurable_futureLifetime_condAtAge P X x)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : futureLifetime X x ω ∈ Set.Ici (l : ℝ)
  · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg
      (Real.rpow_nonneg (discountFactor_nonneg (by linarith)) _)]
    exact Real.rpow_le_one (discountFactor_nonneg (by linarith)) hle1
      (mul_nonneg (Nat.cast_nonneg m) ((Nat.cast_nonneg l).trans hω))
  · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one

/-- Unconditional tail expectation limit as $n \to \infty$ for $\nu^{m T_x}$ when $i \ge 0$. -/
theorem tendsto_expectation_discountFactor_pow_indicator_of_nonneg (P : Measure Ω)
    (X : Ω → ℝ) [HasPDF X P volume] (x l m : ℕ) {i : ℝ} (hi : 0 ≤ i) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))
      atTop (𝓝 (∫ ω, (Set.Ici (l : ℝ)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))) :=
  tendsto_expectation_discountFactor_pow_indicator P X x l m i
    (integrable_Ici_discountFactor_pow_of_nonneg P X x l m hi)

/-- Infinite-horizon limit as $n \to \infty$ of the Balducci closed-form formula for the $m$-th
moment of $\nu^{T_x}$, under general tail integrability. -/
theorem tendsto_expectation_discountFactor_pow_balducci {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l m : ℕ} {i : ℝ}
    (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i)
    (hp : ∀ k : ℕ, l ≤ k → 0 < oneYrSurv P X (x + k))
    (hq : ∀ k : ℕ, l ≤ k → 0 < oneYrMort P X (x + k))
    (hint : Integrable (fun ω ↦ (Set.Ici (l : ℝ)).indicator
      (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω)) (condAtAge P X x)) :
    Tendsto
      (fun n : ℕ ↦
        discountFactor i ^ (m * l) * condSurvival P X x l -
          discountFactor i ^ (m * (l + n)) * condSurvival P X x (l + n) +
          (m : ℝ) * forceOfInterest i * ∑ k ∈ Finset.Ico l (l + n),
            discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
              (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
              balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i))
      atTop (𝓝 (∫ ω, (Set.Ici (l : ℝ)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))) :=
  (tendsto_integral_condAtAge_indicator_Ico P X x l hint).congr fun _ ↦
    expectation_discountFactor_pow_balducci hBal hx hi (fun k hk ↦ hp k (Finset.mem_Ico.mp hk).1)
      (fun k hk ↦ hq k (Finset.mem_Ico.mp hk).1)

/-- Unconditional infinite-horizon limit as $n \to \infty$ of the Balducci closed-form formula for
the $m$-th moment of $\nu^{T_x}$ when $i > 0$. -/
theorem tendsto_expectation_discountFactor_pow_balducci_of_pos {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l m : ℕ} {i : ℝ}
    (hx : 0 < lifetimeSurvival P X x) (hi : 0 < i)
    (hp : ∀ k : ℕ, l ≤ k → 0 < oneYrSurv P X (x + k))
    (hq : ∀ k : ℕ, l ≤ k → 0 < oneYrMort P X (x + k)) :
    Tendsto
      (fun n : ℕ ↦
        discountFactor i ^ (m * l) * condSurvival P X x l -
          discountFactor i ^ (m * (l + n)) * condSurvival P X x (l + n) +
          (m : ℝ) * forceOfInterest i * ∑ k ∈ Finset.Ico l (l + n),
            discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
              (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
              balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i))
      atTop (𝓝 (∫ ω, (Set.Ici (l : ℝ)).indicator
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t)) (futureLifetime X x ω) ∂(condAtAge P X x))) :=
  tendsto_expectation_discountFactor_pow_balducci hBal hx (by linarith) hp hq
    (integrable_Ici_discountFactor_pow_of_nonneg P X x l m hi.le)

/-- Boundary limit $\lim_{p \to 0^+} p \cdot \mathrm{Ei}(-\delta p / (1 - p)) = 0$ for any
$\delta \ne 0$. -/
theorem tendsto_mul_cauchyExpIntegral_zero {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (fun p : ℝ ↦ p * Real.cauchyExpIntegral (-δ * p / (1 - p))) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun p : ℝ ↦ p * Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul (((Real.continuousAt_log (by norm_num)).comp
      (by fun_prop : ContinuousAt (fun p : ℝ ↦ 1 - p) 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have h5 : Tendsto (fun p : ℝ ↦ p * Real.expIntegralSeries (-δ * p / (1 - p))) (𝓝[>] 0)
      (𝓝 0) := by
    simpa [Real.expIntegralSeries_zero] using hid.mul
      ((Real.differentiable_expIntegralSeries.continuous.continuousAt.comp
        (by fun_prop (disch := norm_num))).tendsto.mono_left nhdsWithin_le_nhds)
  have hsum : Tendsto (fun p : ℝ ↦
        p * Real.eulerMascheroniConstant + p * Real.log |δ| + p * Real.log p -
          p * Real.log (1 - p) + p * Real.expIntegralSeries (-δ * p / (1 - p)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hid.mul_const Real.eulerMascheroniConstant).add
      (hid.mul_const (Real.log |δ|))).add
      ((Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds)).sub h4 |>.add h5
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [Real.cauchyExpIntegral_of_ne_zero
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hδ) hp.1.ne') h1p.ne'),
    show |-δ * p / (1 - p)| = |δ| * p / (1 - p) by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hp.1, abs_of_pos h1p],
    Real.log_div (mul_ne_zero (abs_ne_zero.mpr hδ) hp.1.ne') h1p.ne',
    Real.log_mul (abs_ne_zero.mpr hδ) hp.1.ne']
  ring

/-- Vanishing of the boundary term $\nu^{m(l+n)} \cdot {}_{l+n} p_x \to 0$ as $n \to \infty$
whenever $\nu^{m T_x}$ is integrable under `condAtAge P X x`. -/
theorem tendsto_discountFactor_pow_mul_condSurvival_atTop {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x l m : ℕ} {i : ℝ} (hx : 0 < lifetimeSurvival P X x)
    (hi : -1 < i)
    (hint : Integrable (fun ω ↦ discountFactor i ^ ((m : ℝ) * futureLifetime X x ω))
      (condAtAge P X x)) :
    Tendsto (fun n : ℕ ↦ discountFactor i ^ (m * (l + n)) * condSurvival P X x (l + n))
      atTop (𝓝 0) := by
  rcases le_or_gt 0 i with hi0 | hi0
  · have hle1 : discountFactor i ≤ 1 := by
      rw [discountFactor_def]; exact inv_le_one_of_one_le₀ (by linarith)
    refine squeeze_zero (fun n ↦ mul_nonneg (pow_nonneg (discountFactor_nonneg (by linarith)) _)
        (condSurvival_nonneg P X x (l + n))) (fun n ↦ ?_)
      (tendsto_condSurvival_atTop (l := l) hx)
    exact mul_le_of_le_one_left (condSurvival_nonneg P X x (l + n))
      (pow_le_one₀ (discountFactor_nonneg (by linarith)) hle1)
  · have h1le : 1 ≤ discountFactor i := by
      rw [discountFactor_def]; exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
    refine tendsto_mul_condSurvival_atTop_of_dominated
      (fun n ↦ pow_nonneg (discountFactor_nonneg (by linarith)) _) hint fun n ↦ ?_
    filter_upwards with ω hω
    rw [← Real.rpow_natCast, show ((m * (l + n) : ℕ) : ℝ) = (m : ℝ) * ((l + n : ℕ) : ℝ) by
      push_cast; ring]
    exact Real.rpow_le_rpow_of_exponent_le h1le (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg m))

/-- Zero-mortality limit of the exponential-integral difference prefactor:
$\lim_{q \to 0^+} \frac{m \delta}{q} e^{m \delta / q}
\left(\mathrm{Ei}\left(-\frac{m \delta}{q} + m \delta\right) -
\mathrm{Ei}\left(-\frac{m \delta}{q}\right)\right) = 1 - \nu^{-m}$. -/
theorem tendsto_balducciEiDiff_limit {i : ℝ} {m : ℕ} (hi : -1 < i) (hi0 : i ≠ 0) (hm : 1 ≤ m) :
    Tendsto
      (fun q : ℝ ↦
        ((m : ℝ) * forceOfInterest i / q) * Real.exp ((m : ℝ) * forceOfInterest i / q) *
          (Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i / q + (m : ℝ) * forceOfInterest i) -
            Real.cauchyExpIntegral (-(m : ℝ) * forceOfInterest i / q)))
      (𝓝[>] 0) (𝓝 (1 - discountFactor i ^ (-(m : ℝ)))) := by
  set α : ℝ := (m : ℝ) * forceOfInterest i
  have hα0 : α ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    ((forceOfInterest_eq_zero_iff hi).not.mpr hi0)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (α * (1 - t)))
      (Set.Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1)) := by fun_prop
  have hlim := (tendsto_integral_div_balducci_at_zero 0 hcont).const_mul (-α)
  have hlim_val : -α * ∫ t in ((0 : ℕ) : ℝ)..((0 : ℕ) + 1), Real.exp (α * (1 - t)) =
      1 - discountFactor i ^ (-(m : ℝ)) := by
    simp only [Nat.cast_zero, zero_add]
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun s : ℝ ↦ Real.exp (α * s))
      (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_self, sub_zero] at hsub
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u ↦ Real.exp (α * u) / α)
        (Real.exp (α * s)) s := fun s _ ↦
      (((hasDerivAt_id' s).const_mul α).exp.div_const α).congr_deriv (by simp [hα0])
    rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).intervalIntegrable 0 1),
      mul_zero, Real.exp_zero, mul_one, discountFactor_rpow_eq_exp_neg hi,
      show -forceOfInterest i * -(m : ℝ) = α by dsimp [α]; ring]
    field_simp [hα0]; ring
  rw [hlim_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  have heq_int : ∫ t in ((0 : ℕ) : ℝ)..((0 : ℕ) + 1),
      Real.exp (α * (1 - t)) / (1 - ((0 : ℕ) + 1 - t) * q) =
      ∫ s in (0 : ℝ)..1, Real.exp (α * s) / (1 - s * q) := by
    simpa only [Nat.cast_zero, zero_add, sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (f := fun s : ℝ ↦ Real.exp (α * s) / (1 - s * q))
        (a := (0 : ℝ)) (b := 1) 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ Real.cauchyExpIntegral (-α / q + α * u))
        (-(q / Real.exp (α / q)) * (Real.exp (α * s) / (1 - s * q))) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hsq : 0 < 1 - s * q := by nlinarith [hs.1, hs.2, hq.1, hq.2]
    have hfac : -α / q + α * s = -α * (1 - s * q) / q := by field_simp [hq.1.ne']; ring
    have hne : -α / q + α * s ≠ 0 := by
      rw [hfac]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα0) hsq.ne') hq.1.ne'
    have hlin : HasDerivAt (fun u ↦ -α / q + α * u) α s := by
      simpa using ((hasDerivAt_id' s).const_mul α).const_add (-α / q)
    refine ((Real.hasDerivAt_cauchyExpIntegral hne).comp s hlin).congr_deriv ?_
    rw [Real.exp_add, show Real.exp (-α / q) = (Real.exp (α / q))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, hfac]
    field_simp [hq.1.ne', hα0, hsq.ne', (Real.exp_pos (α / q)).ne']
  have hint_s : IntervalIntegrable (fun s : ℝ ↦ -(q / Real.exp (α / q)) *
      (Real.exp (α * s) / (1 - s * q))) volume 0 1 :=
    (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
      (by nlinarith [hs.1, hs.2, hq.1, hq.2] : 0 < 1 - s * q).ne')).intervalIntegrable_of_Icc
      (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s
  rw [intervalIntegral.integral_const_mul, mul_one, mul_zero, add_zero] at hftc
  have hmul := congrArg (fun v ↦ (α / q) * Real.exp (α / q) * v) hftc
  set J := ∫ s in (0 : ℝ)..1, Real.exp (α * s) / (1 - s * q)
  have hJ : -α * J = (α / q) * Real.exp (α / q) * (-(q / Real.exp (α / q)) * J) := by
    field_simp [hq.1.ne', (Real.exp_pos (α / q)).ne']
  rw [heq_int, hJ, hmul]
  dsimp [α]; congr 3 <;> ring

/-- Zero-mortality limit of the $k$-th exponential-integral summand in the discounted $m$-th moment:
as $q \to 0^+$, $m \delta \nu^{m(1 + k - 1/q)} \frac{(1 - q) c}{q}
(\mathrm{Ei}(-m\delta(1-q)/q) - \mathrm{Ei}(-m\delta/q)) \to \nu^{mk} (\nu^m - 1) c$. -/
theorem tendsto_propMain_summand_at_zero_mort {i c : ℝ} {k m : ℕ} (hi : -1 < i) (hi0 : i ≠ 0)
    (hm : 1 ≤ m) :
    Tendsto
      (fun q : ℝ ↦
        (m : ℝ) * forceOfInterest i *
          discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) * ((1 - q) * c / q) *
          (Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) * (1 - q) / q) -
            Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) / q)))
      (𝓝[>] 0) (𝓝 (discountFactor i ^ (m * k) * (discountFactor i ^ m - 1) * c)) := by
  have hc0 : ContinuousAt (fun q : ℝ ↦ (1 - q) * c) 0 := by fun_prop
  have hprod := ((tendsto_const_nhds (x := discountFactor i ^ (m * k) * discountFactor i ^ m)).mul
    (by simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun q : ℝ ↦ (1 - q) * c) (𝓝[>] 0) (𝓝 c))).mul
    (tendsto_balducciEiDiff_limit hi hi0 hm)
  have hval : discountFactor i ^ (m * k) * discountFactor i ^ m * c *
      (1 - discountFactor i ^ (-(m : ℝ))) =
      discountFactor i ^ (m * k) * (discountFactor i ^ m - 1) * c := by
    rw [← Real.rpow_natCast (discountFactor i) m, show discountFactor i ^ (m * k) *
        discountFactor i ^ (m : ℝ) * c * (1 - discountFactor i ^ (-(m : ℝ))) =
        discountFactor i ^ (m * k) * c * (discountFactor i ^ (m : ℝ) -
          discountFactor i ^ (m : ℝ) * discountFactor i ^ (-(m : ℝ))) by ring,
      ← Real.rpow_add (discountFactor_pos hi), add_neg_cancel, Real.rpow_zero]
    ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have hexp : discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) =
      discountFactor i ^ (m * k) * discountFactor i ^ m *
        Real.exp ((m : ℝ) * forceOfInterest i / q) := by
    rw [discountFactor_rpow_eq_exp_neg hi, discountFactor_pow_eq_exp_neg hi,
      discountFactor_pow_eq_exp_neg hi, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hexp, show -((m : ℝ) * forceOfInterest i) * (1 - q) / q =
      -(m : ℝ) * forceOfInterest i / q + (m : ℝ) * forceOfInterest i by
    field_simp [hq.ne']; ring,
    show -((m : ℝ) * forceOfInterest i) / q = -(m : ℝ) * forceOfInterest i / q by ring]
  ring

/-- Series representation of the negative-argument Cauchy exponential integral: for $z > 0$,
$\mathrm{Ei}(-z) = -\mathrm{E}_1(z)$ and
$\mathrm{E}_1(z) = -\gamma - \log z - \sum_{k=1}^{\infty} \frac{(-1)^k z^k}{k \cdot k!}$. -/
theorem cauchyExpIntegral_neg_eq_series {z : ℝ} (hz : 0 < z) :
    Real.cauchyExpIntegral (-z) = -Real.expIntegralE1 z ∧
      Real.expIntegralE1 z = -Real.eulerMascheroniConstant - Real.log z -
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * z ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) := by
  refine ⟨Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hz, ?_⟩
  rw [Real.expIntegralE1_eq_tsum hz, ← sub_neg_eq_add, ← tsum_neg]
  congr 1
  exact tsum_congr fun k ↦ by rw [pow_succ (-1 : ℝ) k]; ring

end PropositionOne

/-! ### Proposition 2 and Remark 3: moments of future lifetime -/

section PropositionTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reduction formula for the $m$-th moment of the future lifetime $T_x$ over $l \le T_x < l + n$
under Balducci interpolation when $p_{x+k} > 0$ on $[l, l + n)$. -/
theorem expectation_futureLifetime_pow_balducci {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l m n : ℕ}
    (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun t ↦ t ^ m)
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      condSurvival P X x l * (l : ℝ) ^ m -
        condSurvival P X x (l + n) * ((l : ℝ) + n) ^ m +
        (m : ℝ) * ∑ k ∈ Finset.Ico l (l + n),
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            condSurvival P X x ((k : ℝ) + 1) * t ^ (m - 1) /
              (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ m) := continuous_pow m
  rw [integral_condAtAge_Ico_balducci_eq_interval hBal hx hp hcont.measurable
    (integrable_indicator_Ico_condAtAge_of_continuous P X x l n hcont)]
  have hterm : ∀ k ∈ Finset.Ico l (l + n),
      condSurvival P X x ((k : ℝ) + 1) * (oneYrMort P X (x + k) *
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            t ^ m / (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) =
        (condSurvival P X x (k : ℝ) * (k : ℝ) ^ m -
          condSurvival P X x ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ m) +
        (m : ℝ) * ∫ t in (k : ℝ)..((k : ℝ) + 1),
          condSurvival P X x ((k : ℝ) + 1) * t ^ (m - 1) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) := fun k hk ↦ by
    rw [ibp_balducci_sq_condSurvival x k (hp k hk) (u := fun t ↦ t ^ m)
      (u' := fun t ↦ (m : ℝ) * t ^ (m - 1)) (fun t _ ↦ hasDerivAt_pow m t) (by fun_prop),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_Ico_sub_real (fun t ↦ condSurvival P X x t * t ^ m) l n, ← Finset.mul_sum]

/-- Interpolation-independent zero-th moment identity on $l \le T_x < l + n$:
$\mathbb{E} \mathbbm{1}_{\{l \le T_x < l + n\}} = \sum_{k=l}^{l+n-1} {}_k p_x q_{x+k}$. -/
theorem expectation_indicator_futureLifetime_eq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] {x l n : ℕ} :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun _ ↦ (1 : ℝ))
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n), condSurvival P X x k * oneYrMort P X (x + k) := by
  have hpre : (fun ω ↦ (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun _ ↦ (1 : ℝ))
      (futureLifetime X x ω)) =
      (futureLifetime X x ⁻¹' Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator]
  have hnm : NullMeasurableSet (futureLifetime X x ⁻¹' Set.Ico (l : ℝ) ((l : ℝ) + n))
      (condAtAge P X x) :=
    (aemeasurable_futureLifetime_condAtAge P X x).nullMeasurable measurableSet_Ico
  rw [hpre, integral_indicator₀ hnm, setIntegral_const, smul_eq_mul, mul_one]
  have hprob : (condAtAge P X x).real (futureLifetime X x ⁻¹' Set.Ico (l : ℝ) ((l : ℝ) + n)) =
      condSurvival P X x (l : ℝ) - condSurvival P X x ((l : ℝ) + n) := by
    simpa [Set.preimage, Set.mem_Ico] using
      prob_futureLifetime_Ico_eq_sub (P := P) (X := X) x (Nat.cast_nonneg l) (by linarith)
  rw [hprob, ← sum_Ico_sub_real (fun t ↦ condSurvival P X x t) l n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← deferredOneYrMort_def, deferredOneYrMort_eq_mul]

/-- Cohort representation of the zero-th moment on $l \le T_x < l + n$:
$\mathbb{E} \mathbbm{1}_{\{l \le T_x < l + n\}} = (l_{x+l} - l_{x+l+n}) / l_x$ for $l_0 \ne 0$. -/
theorem expectation_indicator_futureLifetime_eq_cohort {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] {x l n : ℕ} {l₀ : ℝ} (hl₀ : l₀ ≠ 0) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun _ ↦ (1 : ℝ))
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      (expectedSurvivors P X l₀ (x + l) - expectedSurvivors P X l₀ (x + l + n)) /
        expectedSurvivors P X l₀ x := by
  rw [expectation_indicator_futureLifetime_eq]
  have hsum : ∑ k ∈ Finset.Ico l (l + n), condSurvival P X x k * oneYrMort P X (x + k) =
      ∑ k ∈ Finset.Ico l (l + n),
        expectedDeaths P X l₀ (x + k) / expectedSurvivors P X l₀ x :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [expectedDeaths_div_expectedSurvivors hl₀ x k, deferredOneYrMort_eq_mul]
  rw [hsum, ← Finset.sum_div]
  simp_rw [expectedDeaths_def, add_assoc]
  rw [sum_Ico_sub_real (fun t ↦ expectedSurvivors P X l₀ ((x : ℝ) + t)) l n]

private lemma integral_inv_balducci_pure {k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), 1 / (1 - ((k : ℝ) + 1 - t) * q) = -Real.log (1 - q) / q := by
  have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun s : ℝ ↦ Real.log (1 - ((k : ℝ) + 1 - s) * q) / q)
        (1 / (1 - ((k : ℝ) + 1 - t) * q)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hden := balducciDen_pure_pos hq1 ht
    exact (((((hasDerivAt_id' t).const_sub ((k : ℝ) + 1)).mul_const q).const_sub (1 : ℝ)).log
      hden.ne').div_const q |>.congr_deriv (by field_simp [hq0.ne', hden.ne'])
  have hint : IntervalIntegrable (fun t ↦ 1 / (1 - ((k : ℝ) + 1 - t) * q)) volume k
      ((k : ℝ) + 1) :=
    (continuousOn_const.div (by fun_prop) fun t ht ↦
      (balducciDen_pure_pos hq1 ht).ne').intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show 1 - ((k : ℝ) + 1 - ((k : ℝ) + 1)) * q = 1 by ring,
    show 1 - ((k : ℝ) + 1 - (k : ℝ)) * q = 1 - q by ring, Real.log_one, zero_div, zero_sub,
    neg_div]

/-- Closed-form first moment of $T_x$ over $l \le T_x < l + n$ under Balducci interpolation. -/
theorem expectation_futureLifetime_balducci {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l n : ℕ}
    (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun t ↦ t)
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      (l : ℝ) * condSurvival P X x l - ((l : ℝ) + n) * condSurvival P X x (l + n) -
        ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) * Real.log (oneYrSurv P X (x + k)) /
            oneYrMort P X (x + k) := by
  have hgen := expectation_futureLifetime_pow_balducci hBal hx (m := 1) hp
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hgen
  rw [hgen]
  have hsum : ∑ k ∈ Finset.Ico l (l + n),
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        condSurvival P X x ((k : ℝ) + 1) / (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) =
      -∑ k ∈ Finset.Ico l (l + n),
        condSurvival P X x ((k : ℝ) + 1) * Real.log (oneYrSurv P X (x + k)) /
          oneYrMort P X (x + k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show (fun t : ℝ ↦ condSurvival P X x ((k : ℝ) + 1) /
        (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) =
        fun t ↦ condSurvival P X x ((k : ℝ) + 1) *
          (1 / (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) by ext t; ring,
      intervalIntegral.integral_const_mul,
      integral_inv_balducci_pure (hq k hk) (oneYrMort_lt_one_iff.mpr (hp k hk)),
      show 1 - oneYrMort P X (x + k) = oneYrSurv P X (x + k) by rw [oneYrMort_def]; ring]
    ring
  rw [hsum]; ring

/-- Closed-form second moment of $T_x$ over $l \le T_x < l + n$ under Balducci interpolation. -/
theorem expectation_futureLifetime_sq_balducci {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l n : ℕ}
    (hx : 0 < lifetimeSurvival P X x)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator (fun t ↦ t ^ 2)
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      (l : ℝ) ^ 2 * condSurvival P X x l - ((l : ℝ) + n) ^ 2 * condSurvival P X x (l + n) +
        2 * ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) *
            (oneYrMort P X (x + k) +
              (oneYrSurv P X (x + k) - (k : ℝ) * oneYrMort P X (x + k)) *
                Real.log (oneYrSurv P X (x + k))) /
            oneYrMort P X (x + k) ^ 2 := by
  have hgen := expectation_futureLifetime_pow_balducci hBal hx (m := 2) hp
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hgen
  rw [hgen]
  have hsum : ∑ k ∈ Finset.Ico l (l + n),
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        condSurvival P X x ((k : ℝ) + 1) * t / (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) =
      ∑ k ∈ Finset.Ico l (l + n), condSurvival P X x ((k : ℝ) + 1) *
        (oneYrMort P X (x + k) + (oneYrSurv P X (x + k) - (k : ℝ) * oneYrMort P X (x + k)) *
          Real.log (oneYrSurv P X (x + k))) / oneYrMort P X (x + k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    set p := oneYrSurv P X (x + k); set q := oneYrMort P X (x + k)
    have hq_k : 0 < q := hq k hk
    have hq1 : q < 1 := oneYrMort_lt_one_iff.mpr (hp k hk)
    have hpq : p + q = 1 := oneYrSurv_add_oneYrMort P X (x + k)
    have hpull : ∫ t in (k : ℝ)..((k : ℝ) + 1),
        condSurvival P X x ((k : ℝ) + 1) * t / (1 - ((k : ℝ) + 1 - t) * q) =
        condSurvival P X x ((k : ℝ) + 1) *
          ∫ t in (k : ℝ)..((k : ℝ) + 1), t / (1 - ((k : ℝ) + 1 - t) * q) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have heq_int : ∫ t in (k : ℝ)..((k : ℝ) + 1), t / (1 - ((k : ℝ) + 1 - t) * q) =
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          (1 / q - ((p - (k : ℝ) * q) / q) * (1 / (1 - ((k : ℝ) + 1 - t) * q))) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        field_simp [hq_k.ne', (balducciDen_pure_pos hq1 ht).ne']; linarith
    have hint_inv : IntervalIntegrable
        (fun t ↦ ((p - (k : ℝ) * q) / q) * (1 / (1 - ((k : ℝ) + 1 - t) * q)))
        volume k ((k : ℝ) + 1) :=
      (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun t ht ↦
        (balducciDen_pure_pos hq1 ht).ne')).intervalIntegrable_of_Icc (by linarith)
    rw [hpull, heq_int, intervalIntegral.integral_sub intervalIntegrable_const hint_inv,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_inv_balducci_pure hq_k hq1, show 1 - q = p by linarith]
    field_simp [hq_k.ne']; ring
  rw [hsum]; ring

/-- Limit $\lim_{q \to 0^+} \frac{\log(1 - q)}{q} = -1$. -/
theorem tendsto_log_one_sub_div_zero :
    Tendsto (fun q : ℝ ↦ Real.log (1 - q) / q) (𝓝[>] 0) (𝓝 (-1)) := by
  have hd : HasDerivAt (fun q : ℝ ↦ Real.log (1 - q)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num : (1 : ℝ) - 0 ≠ 0)
  exact hd.tendsto_slope_zero_right.congr fun q ↦ by simp [div_eq_mul_inv, mul_comm]

/-- Zero-mortality limit of the second-moment kernel:
$\lim_{q \to 0^+} \frac{q + (1 - q - k q) \log(1 - q)}{q^2} = \frac{1}{2} + k$. -/
theorem tendsto_second_moment_term_zero (k : ℕ) :
    Tendsto (fun q : ℝ ↦ (q + (1 - q - (k : ℝ) * q) * Real.log (1 - q)) / q ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2 + (k : ℝ))) := by
  have hpart1 : Tendsto (fun q : ℝ ↦ (q + Real.log (1 - q)) / q ^ 2) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (by positivity), fun {q} hq hqd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hq] at hqd
    have hq_half : q < 1 / 2 := hqd.trans_le (min_le_left _ _)
    have hq_eps : q < ε / 4 := hqd.trans_le (min_le_right _ _)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) q,
        HasDerivAt (fun s : ℝ ↦ s + Real.log (1 - s)) (-t / (1 - t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hq.le] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hq_half]
      exact ((hasDerivAt_id' t).add (((hasDerivAt_id' t).const_sub 1).log h1t.ne')).congr_deriv
        (by field_simp [h1t.ne']; ring)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ -t / (1 - t)) volume 0 q :=
      (ContinuousOn.div (by fun_prop : ContinuousOn (fun t : ℝ ↦ -t) (Set.Icc 0 q))
        (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc 0 q))
        fun t ht ↦ (by linarith [ht.2, hq_half] : 1 - t ≠ 0)).intervalIntegrable_of_Icc hq.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
    rw [show (0 : ℝ) + Real.log (1 - 0) = 0 by simp, sub_zero] at hftc
    have hsub := intervalIntegral.integral_sub hint1 (continuous_neg.intervalIntegrable 0 q)
    rw [hftc, show ∫ t in (0 : ℝ)..q, (-t : ℝ) = -q ^ 2 / 2 by
      rw [intervalIntegral.integral_neg, integral_id]; ring] at hsub
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) q, ‖-t / (1 - t) - -t‖ ≤ 2 * q ^ 2 := fun t ht ↦ by
      rw [Set.uIoc_of_le hq.le] at ht
      have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, hq_half]
      rw [show -t / (1 - t) - -t = -(t ^ 2 / (1 - t)) by
        field_simp [(by linarith : 1 - t ≠ 0)]; ring, norm_neg,
        Real.norm_of_nonneg (div_nonneg (sq_nonneg t) (by linarith))]
      calc t ^ 2 / (1 - t)
        _ ≤ q ^ 2 / (1 / 2) := div_le_div₀ (sq_nonneg q)
            (sq_le_sq' (by linarith [ht.1, hq.le]) ht.2) (by norm_num) h1t
        _ = 2 * q ^ 2 := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [hsub, sub_zero, abs_of_pos hq, Real.norm_eq_abs] at hint_bd
    rw [Real.dist_eq, show (q + Real.log (1 - q)) / q ^ 2 - (-1 / 2 : ℝ) =
        (q + Real.log (1 - q) - -q ^ 2 / 2) / q ^ 2 by field_simp [hq.ne'],
      abs_div, abs_of_pos (sq_pos_of_pos hq), div_lt_iff₀ (sq_pos_of_pos hq)]
    nlinarith [hint_bd, sq_pos_of_pos hq, hq_eps]
  have hcomb := hpart1.sub (tendsto_log_one_sub_div_zero.const_mul (1 + (k : ℝ)))
  rw [show (-1 / 2 : ℝ) - (1 + (k : ℝ)) * (-1) = 1 / 2 + (k : ℝ) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  field_simp [hq.ne']; ring

/-- Vanishing of the boundary term ${}_{l+n} p_x \cdot (l + n)^m \to 0$ as $n \to \infty$
whenever $T_x^m$ is integrable under `condAtAge P X x`. -/
theorem tendsto_condSurvival_mul_pow_atTop {P : Measure Ω} {X : Ω → ℝ}
    [HasPDF X P volume] {x l m : ℕ}
    (hint : Integrable (fun ω ↦ futureLifetime X x ω ^ m) (condAtAge P X x)) :
    Tendsto (fun n : ℕ ↦ condSurvival P X x (l + n) * ((l : ℝ) + n) ^ m) atTop (𝓝 0) := by
  have h := tendsto_mul_condSurvival_atTop_of_dominated (x := x) (l := l)
    (h := fun n : ℕ ↦ ((l : ℝ) + n) ^ m) (G := fun ω ↦ futureLifetime X x ω ^ m)
    (fun n ↦ pow_nonneg (by positivity) m) hint fun n ↦ by
      filter_upwards with ω hω
      rw [Nat.cast_add] at hω
      exact pow_le_pow_left₀ (by positivity) hω m
  simpa [mul_comm] using h

end PropositionTwo

/-! ### Proposition 3 and Remark 4: moments of continuously increasing insurance -/

section PropositionThree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reduction formula for the $m$-th moment of $T_x \nu^{T_x}$ over $l \le T_x < l + n$ under
Balducci interpolation when $i > -1$, $m \ge 1$, and $p_{x+k} > 0$ on $[l, l + n)$. -/
theorem expectation_futureLifetime_mul_discountFactor_pow_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x l m n : ℕ} {i : ℝ} (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i) (hm : 1 ≤ m)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ (t * discountFactor i ^ t) ^ m) (futureLifetime X x ω) ∂(condAtAge P X x) =
      (l : ℝ) ^ m * discountFactor i ^ (m * l) * condSurvival P X x l -
        ((l : ℝ) + n) ^ m * discountFactor i ^ (m * (l + n)) * condSurvival P X x (l + n) +
        (m : ℝ) * ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) *
            ∫ t in (k : ℝ)..((k : ℝ) + 1),
              t ^ (m - 1) * discountFactor i ^ ((m : ℝ) * t) * (1 - forceOfInterest i * t) /
                (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) := by
  have hcont_df : Continuous (fun t : ℝ ↦ discountFactor i ^ t) :=
    continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_ne_zero hi))
  have hcont : Continuous (fun t : ℝ ↦ (t * discountFactor i ^ t) ^ m) :=
    (continuous_id.mul hcont_df).pow m
  rw [integral_condAtAge_Ico_balducci_eq_interval hBal hx hp hcont.measurable
    (integrable_indicator_Ico_condAtAge_of_continuous P X x l n hcont)]
  set δ := forceOfInterest i
  let u : ℝ → ℝ := fun t ↦ (t * discountFactor i ^ t) ^ m
  let u' : ℝ → ℝ := fun t ↦ (m : ℝ) * t ^ (m - 1) * discountFactor i ^ ((m : ℝ) * t) * (1 - δ * t)
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    rw [show u = fun s : ℝ ↦ s ^ m * Real.exp (-((m : ℝ) * δ) * s) by
      ext s; dsimp [u, δ]
      rw [mul_pow, discountFactor_rpow_eq_exp_neg hi, ← Real.exp_nat_mul]; congr 2; ring]
    refine ((hasDerivAt_pow m t).mul
      (((hasDerivAt_id' t).const_mul (-((m : ℝ) * δ))).exp)).congr_deriv ?_
    have hpow_m : t ^ m = t ^ (m - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    dsimp [u', δ]
    rw [discountFactor_rpow_eq_exp_neg hi,
      show -forceOfInterest i * ((m : ℝ) * t) = -((m : ℝ) * forceOfInterest i) * t by ring, hpow_m]
    ring
  have hu' : Continuous u' :=
    ((continuous_const.mul (continuous_pow (m - 1))).mul
      (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl (discountFactor_ne_zero hi)))).mul
      (continuous_const.sub (continuous_const.mul continuous_id))
  have hterm : ∀ k ∈ Finset.Ico l (l + n),
      condSurvival P X x ((k : ℝ) + 1) * (oneYrMort P X (x + k) *
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            u t / (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2) =
        ((k : ℝ) ^ m * discountFactor i ^ ((m : ℝ) * (k : ℝ)) * condSurvival P X x (k : ℝ) -
          ((k : ℝ) + 1) ^ m * discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) *
            condSurvival P X x ((k : ℝ) + 1)) +
        (m : ℝ) * (condSurvival P X x ((k : ℝ) + 1) *
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            t ^ (m - 1) * discountFactor i ^ ((m : ℝ) * t) * (1 - δ * t) /
              (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) := fun k hk ↦ by
    rw [ibp_balducci_sq_condSurvival x k (hp k hk) (fun t _ ↦ hu t) hu'.continuousOn,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hpow : ∀ s : ℝ, (discountFactor i ^ s) ^ m = discountFactor i ^ ((m : ℝ) * s) := fun s ↦ by
      rw [← Real.rpow_natCast (discountFactor i ^ s),
        ← Real.rpow_mul (discountFactor_nonneg (by linarith)), mul_comm s (m : ℝ)]
    rw [show u (k : ℝ) = (k : ℝ) ^ m * discountFactor i ^ ((m : ℝ) * (k : ℝ)) by
        dsimp [u]; rw [mul_pow, hpow],
      show u ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ m * discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) by
        dsimp [u]; rw [mul_pow, hpow]]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [u']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_Ico_sub_real (fun t ↦ t ^ m * discountFactor i ^ ((m : ℝ) * t) * condSurvival P X x t) l n,
    ← Finset.mul_sum, show (m : ℝ) * (l : ℝ) = ((m * l : ℕ) : ℝ) by push_cast; ring,
    show (m : ℝ) * ((l : ℝ) + n) = ((m * (l + n) : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast]

private lemma integral_discountFactor_mul_one_sub_div_balducci_pure {i : ℝ} {k : ℕ} {q : ℝ}
    (hi : -1 < i) (hi0 : i ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        discountFactor i ^ t * (1 - forceOfInterest i * t) / (1 - ((k : ℝ) + 1 - t) * q) =
      -i / q * discountFactor i ^ (k + 1) -
        (1 - forceOfInterest i * (1 + (k : ℝ) - 1 / q)) / q *
          discountFactor i ^ (1 + (k : ℝ) - 1 / q) *
          (Real.cauchyExpIntegral (-forceOfInterest i * (1 - q) / q) -
            Real.cauchyExpIntegral (-forceOfInterest i / q)) := by
  set δ := forceOfInterest i
  have hδ0 : δ ≠ 0 := (forceOfInterest_eq_zero_iff hi).not.mpr hi0
  let C1 : ℝ := 1 - δ * (1 + (k : ℝ) - 1 / q)
  have hsplit : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      discountFactor i ^ t * (1 - δ * t) / (1 - ((k : ℝ) + 1 - t) * q) =
        C1 * (Real.exp (-δ * t) / (1 - ((k : ℝ) + 1 - t) * q)) -
          (δ / q) * Real.exp (-δ * t) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [discountFactor_rpow_eq_exp_neg hi]
    dsimp [C1, δ]; field_simp [hq0.ne', (balducciDen_pure_pos hq1 ht).ne']; ring
  have hint1 : IntervalIntegrable
      (fun t ↦ C1 * (Real.exp (-δ * t) / (1 - ((k : ℝ) + 1 - t) * q))) volume k ((k : ℝ) + 1) :=
    (intervalIntegrable_exp_neg_mul_div_balducci k hq1).const_mul C1
  have hint2 : IntervalIntegrable (fun t ↦ (δ / q) * Real.exp (-δ * t)) volume k ((k : ℝ) + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (δ / q) * Real.exp (-δ * t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_div_balducci_pure hδ0 hq0 hq1, integral_exp_neg_mul_unit k hδ0,
    ← discountFactor_pow_eq_exp_neg hi k, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    ← discountFactor_pow_eq_exp_neg hi (k + 1),
    show Real.exp (-δ * (1 + (k : ℝ) - 1 / q)) = discountFactor i ^ (1 + (k : ℝ) - 1 / q) from
      (discountFactor_rpow_eq_exp_neg hi _).symm,
    show discountFactor i ^ k = (1 + i) * discountFactor i ^ (k + 1) by
      rw [pow_succ', discountFactor_def]; have h1i : 1 + i ≠ 0 := by linarith
      field_simp [h1i],
    show -forceOfInterest i * (1 - q) / q = -δ * (1 - q) / q by rfl,
    show -forceOfInterest i / q = -δ / q by rfl]
  set E := discountFactor i ^ (1 + (k : ℝ) - 1 / q)
  set Ei1 := Real.cauchyExpIntegral (-δ / q)
  set Ei2 := Real.cauchyExpIntegral (-δ * (1 - q) / q)
  dsimp [C1]; field_simp [hq0.ne', hδ0]; ring

/-- Closed-form first moment of $T_x \nu^{T_x}$ over $l \le T_x < l + n$ under Balducci
interpolation. -/
theorem expectation_futureLifetime_mul_discountFactor_balducci {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X) {x l n : ℕ} {i : ℝ}
    (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i) (hi0 : i ≠ 0)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ t * discountFactor i ^ t) (futureLifetime X x ω) ∂(condAtAge P X x) =
      condSurvival P X x l * (l : ℝ) * discountFactor i ^ l -
        condSurvival P X x (l + n) * ((l : ℝ) + n) * discountFactor i ^ (l + n) -
        i * ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k) *
            discountFactor i ^ (k + 1) -
        ∑ k ∈ Finset.Ico l (l + n),
          (1 - forceOfInterest i * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
            (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
            discountFactor i ^ (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) *
            balducciEiDiff P X x k (forceOfInterest i) := by
  have hgen := expectation_futureLifetime_mul_discountFactor_pow_balducci hBal hx hi le_rfl hp
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at hgen
  rw [hgen]
  have hterm : ∀ k ∈ Finset.Ico l (l + n),
      condSurvival P X x ((k : ℝ) + 1) * ∫ t in (k : ℝ)..((k : ℝ) + 1),
          discountFactor i ^ t * (1 - forceOfInterest i * t) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) =
        (-i * (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k) *
          discountFactor i ^ (k + 1))) -
        ((1 - forceOfInterest i * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) *
          (condSurvival P X x ((k : ℝ) + 1) / oneYrMort P X (x + k)) *
          discountFactor i ^ (1 + (k : ℝ) - 1 / oneYrMort P X (x + k)) *
          balducciEiDiff P X x k (forceOfInterest i)) := fun k hk ↦ by
    rw [integral_discountFactor_mul_one_sub_div_balducci_pure hi hi0 (hq k hk)
      (oneYrMort_lt_one_iff.mpr (hp k hk)), balducciEiDiff_def,
      show oneYrSurv P X (x + k) = 1 - oneYrMort P X (x + k) by rw [oneYrMort_def]; ring]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma exp_neg_two_mul_delta_helpers {i q : ℝ} (hi : -1 < i) (k : ℕ) (A : ℝ)
    (hA : A = 1 + (k : ℝ) - 1 / q) :
    Real.exp (-(2 * forceOfInterest i) * (k : ℝ)) = discountFactor i ^ (2 * k) ∧
      Real.exp (-(2 * forceOfInterest i) * ((k : ℝ) + 1)) =
        discountFactor i ^ (2 * k) * discountFactor i ^ 2 ∧
      Real.exp (-(2 * forceOfInterest i) * A) =
        discountFactor i ^ (2 * k) * discountFactor i ^ ((2 : ℝ) - 2 / q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [discountFactor_pow_eq_exp_neg hi]; congr 1; push_cast; ring
  · rw [discountFactor_pow_eq_exp_neg hi, discountFactor_pow_eq_exp_neg hi, ← Real.exp_add]
    congr 1; push_cast; ring
  · rw [discountFactor_pow_eq_exp_neg hi, discountFactor_rpow_eq_exp_neg hi, ← Real.exp_add]
    congr 1; rw [hA]; push_cast; ring

private lemma integral_two_mul_id_mul_discountFactor_sq_div_balducci_pure {i : ℝ} {k : ℕ} {q : ℝ}
    (hi : -1 < i) (hi0 : i ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        2 * t * discountFactor i ^ ((2 : ℝ) * t) / (1 - ((k : ℝ) + 1 - t) * q) =
      discountFactor i ^ (2 * k) / q *
        ((1 - discountFactor i ^ 2) / forceOfInterest i +
          2 * (1 + (k : ℝ) - 1 / q) * discountFactor i ^ ((2 : ℝ) - 2 / q) *
            (Real.cauchyExpIntegral (-2 * forceOfInterest i / q) -
              Real.cauchyExpIntegral (-2 * forceOfInterest i * (1 - q) / q))) := by
  set δ := forceOfInterest i
  have hδ0 : δ ≠ 0 := (forceOfInterest_eq_zero_iff hi).not.mpr hi0
  have h2δ0 : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ0
  let A : ℝ := 1 + (k : ℝ) - 1 / q
  have hsplit : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      2 * t * discountFactor i ^ ((2 : ℝ) * t) / (1 - ((k : ℝ) + 1 - t) * q) =
        (2 / q) * Real.exp (-(2 * δ) * t) +
          (2 * A) * (Real.exp (-(2 * δ) * t) / (1 - ((k : ℝ) + 1 - t) * q)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [discountFactor_rpow_eq_exp_neg hi, show -δ * ((2 : ℝ) * t) = -(2 * δ) * t by ring]
    dsimp [A, δ]; field_simp [hq0.ne', (balducciDen_pure_pos hq1 ht).ne']; ring
  obtain ⟨he1, he2, hexp_split⟩ := exp_neg_two_mul_delta_helpers (q := q) hi k A rfl
  have hint1 : IntervalIntegrable (fun t ↦ (2 / q) * Real.exp (-(2 * δ) * t)) volume k
      ((k : ℝ) + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (2 / q) * Real.exp (-(2 * δ) * t)).intervalIntegrable
      _ _
  have hint2 : IntervalIntegrable
      (fun t ↦ (2 * A) * (Real.exp (-(2 * δ) * t) / (1 - ((k : ℝ) + 1 - t) * q))) volume k
      ((k : ℝ) + 1) :=
    (intervalIntegrable_exp_neg_mul_div_balducci k hq1).const_mul (2 * A)
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_div_balducci_pure h2δ0 hq0 hq1, integral_exp_neg_mul_unit k h2δ0,
    he1, he2, hexp_split, show -(2 * δ) / q = -2 * δ / q by ring,
    show -(2 * δ) * (1 - q) / q = -2 * δ * (1 - q) / q by ring]
  set E := discountFactor i ^ ((2 : ℝ) - 2 / q)
  set Ei1 := Real.cauchyExpIntegral (-2 * δ / q)
  set Ei2 := Real.cauchyExpIntegral (-2 * δ * (1 - q) / q)
  dsimp [A]; field_simp [hq0.ne', hδ0]

private lemma neg_two_mul_delta_integral_sq_mul_discountFactor_sq_div_balducci_pure {i : ℝ} {k : ℕ}
    {q : ℝ} (hi : -1 < i) (hi0 : i ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        (-2 * forceOfInterest i) * t ^ 2 * discountFactor i ^ ((2 : ℝ) * t) /
          (1 - ((k : ℝ) + 1 - t) * q) =
      discountFactor i ^ (2 * k) / q *
        ((1 - discountFactor i ^ 2) / q +
          (-1 + discountFactor i ^ 2 + forceOfInterest i * (-2 + 4 * discountFactor i ^ 2 +
            4 * (k : ℝ) * (-1 + discountFactor i ^ 2))) / (2 * forceOfInterest i) -
          2 * forceOfInterest i * (1 + (k : ℝ) - 1 / q) ^ 2 *
            discountFactor i ^ ((2 : ℝ) - 2 / q) *
            (Real.cauchyExpIntegral (-2 * forceOfInterest i / q) -
              Real.cauchyExpIntegral (-2 * forceOfInterest i * (1 - q) / q))) := by
  set δ := forceOfInterest i
  have hδ0 : δ ≠ 0 := (forceOfInterest_eq_zero_iff hi).not.mpr hi0
  have h2δ0 : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ0
  let A : ℝ := 1 + (k : ℝ) - 1 / q
  have hsplit : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      (-2 * δ) * t ^ 2 * discountFactor i ^ ((2 : ℝ) * t) / (1 - ((k : ℝ) + 1 - t) * q) =
        (-(2 * δ) * A ^ 2) * (Real.exp (-(2 * δ) * t) / (1 - ((k : ℝ) + 1 - t) * q)) +
          (-(2 * δ) * A / q) * Real.exp (-(2 * δ) * t) +
          (1 / q) * (-(2 * δ) * t * Real.exp (-(2 * δ) * t)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [discountFactor_rpow_eq_exp_neg hi, show -δ * ((2 : ℝ) * t) = -(2 * δ) * t by ring]
    dsimp [A, δ]; field_simp [hq0.ne', (balducciDen_pure_pos hq1 ht).ne']; ring
  obtain ⟨he1, he2, hexp_split⟩ := exp_neg_two_mul_delta_helpers (q := q) hi k A rfl
  have hint_texp : ∫ t in (k : ℝ)..((k : ℝ) + 1), -(2 * δ) * t * Real.exp (-(2 * δ) * t) =
      discountFactor i ^ (2 * k) * (((k : ℝ) + 1) * discountFactor i ^ 2 - (k : ℝ) +
        (-1 + discountFactor i ^ 2) / (2 * δ)) := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun u ↦ (u + 1 / (2 * δ)) * Real.exp (-(2 * δ) * u))
          (-(2 * δ) * t * Real.exp (-(2 * δ) * t)) t := fun t _ ↦
      (((hasDerivAt_id' t).add_const (1 / (2 * δ))).mul
        (((hasDerivAt_id' t).const_mul (-(2 * δ))).exp)).congr_deriv (by
          field_simp [h2δ0]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ -(2 * δ) * t * Real.exp (-(2 * δ) * t))
          |>.intervalIntegrable _ _), he1, he2]
    field_simp [h2δ0]; ring
  have hint1 : IntervalIntegrable
      (fun t ↦ (-(2 * δ) * A ^ 2) * (Real.exp (-(2 * δ) * t) / (1 - ((k : ℝ) + 1 - t) * q)))
      volume k ((k : ℝ) + 1) :=
    (intervalIntegrable_exp_neg_mul_div_balducci k hq1).const_mul (-(2 * δ) * A ^ 2)
  have hint2 : IntervalIntegrable (fun t ↦ (-(2 * δ) * A / q) * Real.exp (-(2 * δ) * t)) volume k
      ((k : ℝ) + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (-(2 * δ) * A / q) * Real.exp (-(2 * δ) * t))
      |>.intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun t ↦ (1 / q) * (-(2 * δ) * t * Real.exp (-(2 * δ) * t)))
      volume k ((k : ℝ) + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 / q) * (-(2 * δ) * t * Real.exp (-(2 * δ) * t)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_div_balducci_pure h2δ0 hq0 hq1,
    integral_exp_neg_mul_unit k h2δ0, hint_texp, he1, he2, hexp_split,
    show -(2 * δ) / q = -2 * δ / q by ring,
    show -(2 * δ) * (1 - q) / q = -2 * δ * (1 - q) / q by ring]
  set E := discountFactor i ^ ((2 : ℝ) - 2 / q)
  set Ei1 := Real.cauchyExpIntegral (-2 * δ / q)
  set Ei2 := Real.cauchyExpIntegral (-2 * δ * (1 - q) / q)
  dsimp [A]; field_simp [hq0.ne', hδ0]; ring

private lemma intervalIntegrable_balducci_sq_parts {i : ℝ} {k : ℕ} {q : ℝ} (hi : -1 < i)
    (hq1 : q < 1) :
    IntervalIntegrable
        (fun t ↦ 2 * t * discountFactor i ^ ((2 : ℝ) * t) / (1 - ((k : ℝ) + 1 - t) * q))
        volume k ((k : ℝ) + 1) ∧
      IntervalIntegrable
        (fun t ↦ (-2 * forceOfInterest i) * t ^ 2 * discountFactor i ^ ((2 : ℝ) * t) /
          (1 - ((k : ℝ) + 1 - t) * q)) volume k ((k : ℝ) + 1) := by
  have hdf : Continuous (fun t : ℝ ↦ discountFactor i ^ ((2 : ℝ) * t)) :=
    continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_ne_zero hi))
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      (ContinuousOn.div ((continuous_const.mul continuous_id).mul hdf).continuousOn
        (by fun_prop) fun t ht ↦ (balducciDen_pure_pos hq1 ht).ne'),
    ContinuousOn.intervalIntegrable_of_Icc (by linarith)
      (ContinuousOn.div ((continuous_const.mul (continuous_pow 2)).mul hdf).continuousOn
        (by fun_prop) fun t ht ↦ (balducciDen_pure_pos hq1 ht).ne')⟩

/-- Closed-form second moment of $T_x \nu^{T_x}$ over $l \le T_x < l + n$ under Balducci
interpolation, expressed in terms of `increasingMomentI1` and `increasingMomentI2`. -/
theorem expectation_futureLifetime_mul_discountFactor_sq_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x l n : ℕ} {i : ℝ} (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i) (hi0 : i ≠ 0)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ (t * discountFactor i ^ t) ^ 2) (futureLifetime X x ω) ∂(condAtAge P X x) =
      (l : ℝ) ^ 2 * discountFactor i ^ (2 * l) * condSurvival P X x l -
        ((l : ℝ) + n) ^ 2 * discountFactor i ^ (2 * (l + n)) * condSurvival P X x (l + n) +
        ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) *
            (increasingMomentI1 P X i x k + increasingMomentI2 P X i x k) := by
  have hgen := expectation_futureLifetime_mul_discountFactor_pow_balducci hBal hx hi
    (by omega : 1 ≤ 2) hp
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hgen
  rw [hgen, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hq1 : oneYrMort P X (x + k) < 1 := oneYrMort_lt_one_iff.mpr (hp k hk)
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_balducci_sq_parts (k := k) hi hq1
  rw [show (2 : ℝ) * (condSurvival P X x ((k : ℝ) + 1) *
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        t * discountFactor i ^ ((2 : ℝ) * t) * (1 - forceOfInterest i * t) /
          (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) =
      condSurvival P X x ((k : ℝ) + 1) *
        ((∫ t in (k : ℝ)..((k : ℝ) + 1), 2 * t * discountFactor i ^ ((2 : ℝ) * t) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) +
          ∫ t in (k : ℝ)..((k : ℝ) + 1), (-2 * forceOfInterest i) * t ^ 2 *
            discountFactor i ^ ((2 : ℝ) * t) /
              (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k))) by
    rw [← intervalIntegral.integral_add hint1 hint2, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by ring),
    integral_two_mul_id_mul_discountFactor_sq_div_balducci_pure hi hi0 (hq k hk) hq1,
    neg_two_mul_delta_integral_sq_mul_discountFactor_sq_div_balducci_pure hi hi0 (hq k hk) hq1,
    increasingMomentI1_def, increasingMomentI2_def,
    show oneYrSurv P X (x + k) = 1 - oneYrMort P X (x + k) by rw [oneYrMort_def]; ring]

/-- Zero-mortality limit of the $k$-th combined summand in the first moment of $T_x \nu^{T_x}$:
as $q \to 0^+$, the $k$-th term tends to $\nu^{k+1} c (1 - i k)$. -/
theorem tendsto_increasing_m1_sum_at_zero_mort {i c : ℝ} {k : ℕ} (hi : -1 < i) (hi0 : i ≠ 0) :
    Tendsto
      (fun q : ℝ ↦
        -i * ((1 - q) * c / q * discountFactor i ^ (k + 1)) -
          (1 - forceOfInterest i * (1 + (k : ℝ) - 1 / q)) *
            ((1 - q) * c / q) * discountFactor i ^ (1 + (k : ℝ) - 1 / q) *
            (Real.cauchyExpIntegral (-forceOfInterest i * (1 - q) / q) -
              Real.cauchyExpIntegral (-forceOfInterest i / q)))
      (𝓝[>] 0) (𝓝 (discountFactor i ^ (k + 1) * c * (1 - i * (k : ℝ)))) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ discountFactor i ^ t * (1 - forceOfInterest i * t))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    ((continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_ne_zero hi))).mul
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hc0 : ContinuousAt (fun q : ℝ ↦ (1 - q) * c) 0 := by fun_prop
  have hprod := (by simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun q : ℝ ↦ (1 - q) * c) (𝓝[>] 0) (𝓝 c)).mul
    (tendsto_integral_div_balducci_at_zero k hcont)
  have hint_val : c * ∫ t in (k : ℝ)..((k : ℝ) + 1),
      discountFactor i ^ t * (1 - forceOfInterest i * t) =
      discountFactor i ^ (k + 1) * c * (1 - i * (k : ℝ)) := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun u ↦ u * discountFactor i ^ u)
          (discountFactor i ^ t * (1 - forceOfInterest i * t)) t := fun t _ ↦ by
      rw [show (fun u : ℝ ↦ u * discountFactor i ^ u) =
          fun u ↦ u * Real.exp (-forceOfInterest i * u) by
        ext u; rw [discountFactor_rpow_eq_exp_neg hi]]
      refine ((hasDerivAt_id' t).mul
        (((hasDerivAt_id' t).const_mul (-forceOfInterest i)).exp)).congr_deriv ?_
      rw [discountFactor_rpow_eq_exp_neg hi]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc (by linarith)),
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      Real.rpow_natCast, pow_succ', discountFactor_def]
    field_simp [(by linarith : (1 + i : ℝ) ≠ 0)]; push_cast; ring
  rw [hint_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  rw [integral_discountFactor_mul_one_sub_div_balducci_pure hi hi0 hq.1 hq.2]; ring

/-- Zero-mortality limit of the $k$-th combined summand in the second moment of $T_x \nu^{T_x}$:
as $q \to 0^+$, $(1 - q) c (I_1(q) + I_2(q)) \to \nu^{2k + 2} c (1 + 2k - k^2 (i^2 + 2i))$. -/
theorem tendsto_increasing_m2_sum_at_zero_mort {i c : ℝ} {k : ℕ} (hi : -1 < i) (hi0 : i ≠ 0) :
    Tendsto
      (fun q : ℝ ↦
        (1 - q) * c *
          (discountFactor i ^ (2 * k) / q *
              ((1 - discountFactor i ^ 2) / forceOfInterest i +
                2 * (1 + (k : ℝ) - 1 / q) * discountFactor i ^ ((2 : ℝ) - 2 / q) *
                  (Real.cauchyExpIntegral (-2 * forceOfInterest i / q) -
                    Real.cauchyExpIntegral (-2 * forceOfInterest i * (1 - q) / q))) +
            discountFactor i ^ (2 * k) / q *
              ((1 - discountFactor i ^ 2) / q +
                (-1 + discountFactor i ^ 2 + forceOfInterest i * (-2 + 4 * discountFactor i ^ 2 +
                  4 * (k : ℝ) * (-1 + discountFactor i ^ 2))) / (2 * forceOfInterest i) -
                2 * forceOfInterest i * (1 + (k : ℝ) - 1 / q) ^ 2 *
                  discountFactor i ^ ((2 : ℝ) - 2 / q) *
                  (Real.cauchyExpIntegral (-2 * forceOfInterest i / q) -
                    Real.cauchyExpIntegral (-2 * forceOfInterest i * (1 - q) / q)))))
      (𝓝[>] 0)
      (𝓝 (discountFactor i ^ (2 * k + 2) * c *
        (1 + 2 * (k : ℝ) - (k : ℝ) ^ 2 * (i ^ 2 + 2 * i)))) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ 2 * t * discountFactor i ^ ((2 : ℝ) * t) * (1 - forceOfInterest i * t))
      (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    (((continuous_const.mul continuous_id).mul (continuous_const.rpow
      (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_ne_zero hi)))).mul
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hc0 : ContinuousAt (fun q : ℝ ↦ (1 - q) * c) 0 := by fun_prop
  have hprod := (by simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun q : ℝ ↦ (1 - q) * c) (𝓝[>] 0) (𝓝 c)).mul
    (tendsto_integral_div_balducci_at_zero k hcont)
  have hint_val : c * ∫ t in (k : ℝ)..((k : ℝ) + 1),
      2 * t * discountFactor i ^ ((2 : ℝ) * t) * (1 - forceOfInterest i * t) =
      discountFactor i ^ (2 * k + 2) * c *
        (1 + 2 * (k : ℝ) - (k : ℝ) ^ 2 * (i ^ 2 + 2 * i)) := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun u ↦ u ^ 2 * discountFactor i ^ ((2 : ℝ) * u))
          (2 * t * discountFactor i ^ ((2 : ℝ) * t) * (1 - forceOfInterest i * t)) t :=
      fun t _ ↦ by
        rw [show (fun u : ℝ ↦ u ^ 2 * discountFactor i ^ ((2 : ℝ) * u)) =
            fun u ↦ u ^ 2 * Real.exp (-(2 * forceOfInterest i) * u) by
          ext u; rw [discountFactor_rpow_eq_exp_neg hi]; congr 2; ring]
        refine ((hasDerivAt_pow 2 t).mul
          (((hasDerivAt_id' t).const_mul (-(2 * forceOfInterest i))).exp)).congr_deriv ?_
        rw [discountFactor_rpow_eq_exp_neg hi,
          show -forceOfInterest i * ((2 : ℝ) * t) = -(2 * forceOfInterest i) * t by ring]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc (by linarith)),
      show discountFactor i ^ ((2 : ℝ) * ((k : ℝ) + 1)) = discountFactor i ^ (2 * k + 2) by
        rw [show (2 : ℝ) * ((k : ℝ) + 1) = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast],
      show discountFactor i ^ ((2 : ℝ) * (k : ℝ)) = discountFactor i ^ (2 * k) by
        rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ', pow_succ', discountFactor_def]
    simp only [inv_pow]; field_simp [(by linarith : (1 + i : ℝ) ≠ 0)]; ring
  rw [hint_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_balducci_sq_parts (k := k) hi hq.2
  rw [show (∫ t in (k : ℝ)..((k : ℝ) + 1), 2 * t * discountFactor i ^ ((2 : ℝ) * t) *
        (1 - forceOfInterest i * t) / (1 - ((k : ℝ) + 1 - t) * q)) =
      (∫ t in (k : ℝ)..((k : ℝ) + 1), 2 * t * discountFactor i ^ ((2 : ℝ) * t) /
          (1 - ((k : ℝ) + 1 - t) * q)) +
        ∫ t in (k : ℝ)..((k : ℝ) + 1), (-2 * forceOfInterest i) * t ^ 2 *
          discountFactor i ^ ((2 : ℝ) * t) / (1 - ((k : ℝ) + 1 - t) * q) by
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring,
    integral_two_mul_id_mul_discountFactor_sq_div_balducci_pure hi hi0 hq.1 hq.2,
    neg_two_mul_delta_integral_sq_mul_discountFactor_sq_div_balducci_pure hi hi0 hq.1 hq.2]

end PropositionThree

/-! ### Proposition 4 and Remark 5: moments of annually increasing insurance -/

section PropositionFour

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-form $m$-th moment of the annually increasing payoff $\lfloor T_x + 1 \rfloor \nu^{T_x}$
over $l \le T_x < l + n$ under Balducci interpolation. -/
theorem expectation_floor_add_one_mul_discountFactor_pow_balducci {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x l m n : ℕ} {i : ℝ} (hx : 0 < lifetimeSurvival P X x) (hi : -1 < i)
    (hp : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrSurv P X (x + k))
    (hq : ∀ k ∈ Finset.Ico l (l + n), 0 < oneYrMort P X (x + k)) :
    ∫ ω, (Set.Ico (l : ℝ) ((l : ℝ) + n)).indicator
        (fun t ↦ ((⌊t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m)
        (futureLifetime X x ω) ∂(condAtAge P X x) =
      ∑ k ∈ Finset.Ico l (l + n),
        condSurvival P X x k * ((k : ℝ) + 1) ^ m * discountFactor i ^ (m * k) *
          (1 - oneYrSurv P X (x + k) * discountFactor i ^ m) +
        forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico l (l + n),
          condSurvival P X x ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ m *
            (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
              oneYrMort P X (x + k)) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i) := by
  have hcont_df : Continuous (fun t : ℝ ↦ discountFactor i ^ t) :=
    continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_ne_zero hi))
  have hmeas : Measurable (fun t : ℝ ↦ ((⌊t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m) :=
    ((Measurable.of_discrete.comp (Measurable.nat_floor
      (measurable_id.add_const (1 : ℝ)))).mul hcont_df.measurable).pow_const m
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (l : ℝ) ((l : ℝ) + n)) hcont_df.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC l (left_mem_Icc.mpr (by linarith)))
  have hbdd : ∃ B : ℝ, ∀ t ∈ Set.Ico (l : ℝ) ((l : ℝ) + n),
      ‖((⌊t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m‖ ≤ B := ⟨(((l : ℝ) + n + 1) * C) ^ m,
    fun t ht ↦ by
      rw [norm_pow, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul
        ((Nat.floor_le (by linarith [(Nat.cast_nonneg l).trans ht.1])).trans
          (by linarith [ht.2])) (hC t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)
        (by positivity)) m⟩
  rw [integral_condAtAge_indicator_Ico_eq_sum_balducci hBal l n hx hp hmeas.aestronglyMeasurable
    (integrable_indicator_Ico_condAtAge_of_bounded P X x l n hmeas hbdd)]
  have hterm : ∀ k ∈ Finset.Ico l (l + n),
      ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ((⌊t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) =
        condSurvival P X x k * ((k : ℝ) + 1) ^ m * discountFactor i ^ (m * k) *
          (1 - oneYrSurv P X (x + k) * discountFactor i ^ m) +
        forceOfInterest i * (m : ℝ) *
          (condSurvival P X x ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ m *
            (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
              oneYrMort P X (x + k)) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i)) := fun k hk ↦ by
    have hcongr : ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
        ((⌊t + 1⌋₊ : ℝ) * discountFactor i ^ t) ^ m *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2) =
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
          ((k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
            (oneYrMort P X (x + k) * (discountFactor i ^ ((m : ℝ) * t) /
              (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      have hfl : ⌊t + 1⌋₊ = k + 1 := by
        rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg k).trans ht.1])]
        push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hfl, mul_pow, ← Real.rpow_natCast (discountFactor i ^ t),
        ← Real.rpow_mul (discountFactor_nonneg (by linarith)), mul_comm t (m : ℝ),
        add_comm (k : ℝ) 1]
      push_cast; ring
    rw [hcongr, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit hi (hp k hk) (hq k hk),
      show discountFactor i ^ ((m : ℝ) * (k : ℝ)) = discountFactor i ^ (m * k) by
        rw [← Nat.cast_mul, Real.rpow_natCast],
      show discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) =
          discountFactor i ^ (m * k) * discountFactor i ^ m by
        rw [show (m : ℝ) * ((k : ℝ) + 1) = ((m * k + m : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_add],
      condSurvival_add_one_eq_mul P X x k]
    field_simp [(hp k hk).ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Zero-mortality limit of the $k$-th exponential-integral summand in the $m$-th moment of
$\lfloor T_x + 1 \rfloor \nu^{T_x}$: as $q \to 0^+$, the $k$-th term of the second sum converges to
$c (k + 1)^m \nu^{mk} (\nu^m - 1)$. -/
theorem tendsto_propFour_ei_summand_at_zero_mort {i c : ℝ} {k m : ℕ} (hi : -1 < i) (hi0 : i ≠ 0)
    (hm : 1 ≤ m) :
    Tendsto
      (fun q : ℝ ↦
        forceOfInterest i * (m : ℝ) * ((1 - q) * c) * ((k + 1 : ℝ) ^ m) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) / q) *
          (Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) * (1 - q) / q) -
            Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) / q)))
      (𝓝[>] 0)
      (𝓝 (c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (discountFactor i ^ m - 1))) := by
  have h := (tendsto_propMain_summand_at_zero_mort (i := i) (c := c) (k := k) (m := m)
    hi hi0 hm).const_mul ((k + 1 : ℝ) ^ m)
  rw [show (k + 1 : ℝ) ^ m * (discountFactor i ^ (m * k) * (discountFactor i ^ m - 1) * c) =
      c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (discountFactor i ^ m - 1) by ring] at h
  exact h.congr fun q ↦ by ring

/-- Zero-mortality limit of the combined $k$-th summand (first sum plus second sum) in the $m$-th
moment of $\lfloor T_x + 1 \rfloor \nu^{T_x}$: as $q \to 0^+$, the sum of the two $k$-th terms
converges to $0$. -/
theorem tendsto_propFour_total_summand_at_zero_mort {i c : ℝ} {k m : ℕ} (hi : -1 < i)
    (hi0 : i ≠ 0) (hm : 1 ≤ m) :
    Tendsto
      (fun q : ℝ ↦
        c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (1 - (1 - q) * discountFactor i ^ m) +
          forceOfInterest i * (m : ℝ) * ((1 - q) * c) * ((k + 1 : ℝ) ^ m) *
            (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) / q) *
            (Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) * (1 - q) / q) -
              Real.cauchyExpIntegral (-((m : ℝ) * forceOfInterest i) / q)))
      (𝓝[>] 0) (𝓝 0) := by
  have hfirst : Tendsto
      (fun q : ℝ ↦
        c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (1 - (1 - q) * discountFactor i ^ m))
      (𝓝[>] 0)
      (𝓝 (c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (1 - discountFactor i ^ m))) := by
    simpa using (by fun_prop : ContinuousAt
      (fun q : ℝ ↦ c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) *
        (1 - (1 - q) * discountFactor i ^ m)) 0).tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hfirst.add (tendsto_propFour_ei_summand_at_zero_mort (c := c) (k := k) hi hi0 hm)
  rwa [show c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (1 - discountFactor i ^ m) +
      c * ((k + 1 : ℝ) ^ m) * discountFactor i ^ (m * k) * (discountFactor i ^ m - 1) = 0 by
    ring] at hsum

end PropositionFour

end Papers.arxiv_2501_03794
