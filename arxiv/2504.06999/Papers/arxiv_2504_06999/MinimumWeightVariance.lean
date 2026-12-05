module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.MinimumWeight
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Inv

/-!
# Minimum Weight Variance Bound, Theorem 2 Summary, and Power-Law Example

This module completes the formalization of Section 3 Theorem 2(c) (Eq. (3.5)) and the power-law
edge-weight example (Eq. (3.6)) of Ganesan (`arXiv:2504.06999v1`).

## Main declarations

* `Papers.arxiv_2504_06999.variance_minWeightPlanarMatching_le`: Efron–Stein variance upper
  bound `Var[M_n(τ)] ≤ 2 * M₂ * E[N_tot]` (Eq. (3.20)).
* `Papers.arxiv_2504_06999.one_le_minWeightVarianceScale`: strict lower bound
  `1 ≤ minWeightVarianceScale n τ D F_low F_up` under standing hypotheses.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_variance_le`: Theorem 2(c) (Eq. (3.5)):
  `Var[M_n(τ)] ≤ γ * c_n.toReal` for all `n ≥ 1` and `(log n)^6 ≤ τ ≤ n` with `1 ≤ τ`.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_theorem_two`: combined Theorem 2 with
  constants `α₁, α₂, β₁, β₂, γ > 0` independent of `n, τ`.
* `Papers.arxiv_2504_06999.powerLawCDF`,
  `Papers.arxiv_2504_06999.powerLaw_concentration`,
  `Papers.arxiv_2504_06999.powerLaw_expectation_bounds`,
  `Papers.arxiv_2504_06999.powerLaw_variance_and_l2`,
  `Papers.arxiv_2504_06999.tendsto_l2_powerLaw_minWeightPlanarMatching`: power-law example
  (`F(x) = x^α` on `[0, 1]`, Eq. (3.6), and `L²` convergence for `θ > 4/(4+α)`).

## Source correspondence

* Section 3, Theorem 2(c) (Eqs. (3.5), (3.17)–(3.23)) and the power-law example (Eq. (3.6)) in
  `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06999

/-! ### 1. Efron–Stein Variance Bound in Terms of `E[N_tot]` -/

section EfronSteinVariance

private lemma measurable_optPlanar_indicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (τ : ℝ) {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (e : Fin n × Fin n) :
    Measurable
      (fun ω ↦ if e ∈ optPlanarMatching n τ (fun f ↦ w f ω) then (1 : ℝ) else 0) :=
  (Measurable.ite (measurable_mem_optPlanarMatching n τ e) measurable_const measurable_const).comp
    (Measurable.of_eval hw_meas)

private lemma integrable_optPlanar_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (τ : ℝ) {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (e : Fin n × Fin n) :
    Integrable
      (fun ω ↦ if e ∈ optPlanarMatching n τ (fun f ↦ w f ω) then (1 : ℝ) else 0) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_optPlanar_indicator τ hw_meas e).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma integral_sum_optPlanar_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (τ : ℝ) {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) :
    ∑ e : Fin n × Fin n,
        ∫ ω, (if e ∈ optPlanarMatching n τ (fun f ↦ w f ω) then (1 : ℝ) else 0) ∂P =
      ∫ ω, ((optPlanarMatching n τ (fun f ↦ w f ω)).card : ℝ) ∂P := by
  rw [← integral_finsetSum Finset.univ fun e _ ↦ integrable_optPlanar_indicator τ hw_meas e]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp

/-- Efron–Stein variance bound for `M_n(τ)`: whenever `τ ≤ n`, edge weights are mutually
independent and nonnegative a.s. with second moment at most `M₂`,
`Var[M_n(τ)] ≤ 2 * M₂ * E[(optPlanarMatching n τ w).card]`. -/
theorem variance_minWeightPlanarMatching_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ} (hτn : τ ≤ (n : ℝ))
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) (hw_nn : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω)
    {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂) :
    Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P] ≤
      2 * M₂ * ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P := by
  let f : (Fin n × Fin n → ℝ) → ℝ := minWeightPlanarMatching n τ
  let h : (Fin n × Fin n) → ℝ → ℝ := fun _ x ↦ x
  let g : (Fin n × Fin n) → (Fin n × Fin n → ℝ) → ℝ :=
    fun e x ↦ if e ∈ optPlanarMatching n τ x then 1 else 0
  have hf : Measurable f := measurable_minWeightPlanarMatching n τ
  have hL2 : MemLp (fun ω ↦ f (fun e ↦ w e ω)) 2 P :=
    memLp_minWeightPlanarMatching τ hw_meas hw_mem2
  have hgm : ∀ e, Measurable (g e) := fun e ↦
    Measurable.ite (measurable_mem_optPlanarMatching n τ e) measurable_const measurable_const
  have hg01 : ∀ e x, 0 ≤ g e x ∧ g e x ≤ 1 := fun e x ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hdiff : ∀ e x y, (∀ f', x f' ∈ Set.Ici (0 : ℝ)) → y ∈ Set.Ici (0 : ℝ) →
      |f x - f (Function.update x e y)| ≤
        h e (x e) * g e (Function.update x e y) + h e y * g e x := fun e x y hx hy ↦ by
    dsimp only [f, h, g]
    exact abs_minWeightPlanarMatching_sub_update_le hτn (hx e) hy
  have hbd := iIndepFun_variance_le_two_sum_efronStein_bound_on
    (fun e ↦ (hw_meas e).aemeasurable) hw_indep (fun _ ↦ measurableSet_Ici) hw_nn hf hL2
    (fun _ ↦ measurable_id) hw_mem2 hgm hg01 hdiff
  have hsum_le :
      ∑ e : Fin n × Fin n, (∫ ω, w e ω ^ 2 ∂P) * ∫ ω, g e (fun f' ↦ w f' ω) ∂P ≤
        M₂ * ∑ e : Fin n × Fin n, ∫ ω, g e (fun f' ↦ w f' ω) ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hg_nn : 0 ≤ ∫ ω, g e (fun f' ↦ w f' ω) ∂P :=
      integral_nonneg fun ω ↦ (hg01 e _).1
    exact mul_le_mul_of_nonneg_right (hM₂ e) hg_nn
  have hsum_eq : ∑ e : Fin n × Fin n, ∫ ω, g e (fun f' ↦ w f' ω) ∂P =
      ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P :=
    integral_sum_optPlanar_indicator τ hw_meas
  calc Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P]
      ≤ 2 * ∑ e : Fin n × Fin n,
          (∫ ω, w e ω ^ 2 ∂P) * ∫ ω, g e (fun f' ↦ w f' ω) ∂P := hbd
    _ ≤ 2 * (M₂ * ∑ e : Fin n × Fin n, ∫ ω, g e (fun f' ↦ w f' ω) ∂P) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 2 * M₂ * ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P := by
        rw [hsum_eq]; ring

end EfronSteinVariance

/-! ### 2. Theorem 2(c) (`var_bound_ax`) and Combined Theorem 2 (`thm_weight_ax`) -/

section Theorem2c

/-- Under `1 ≤ τ ≤ n`, `1 ≤ D`, `HasWeightCdfBounds`, and finite second moments, the variance
scale `c_n := minWeightVarianceScale n τ D F_low F_up` satisfies `1 ≤ c_n` (and `1 ≤ c_n.toReal`).
-/
theorem one_le_minWeightVarianceScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ D : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) (hD1 : 1 ≤ D) {F_low F_up : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hbounds : HasWeightCdfBounds F_low F_up w P) :
    1 ≤ minWeightVarianceScale n τ D F_low F_up ∧
      1 ≤ (minWeightVarianceScale n τ D F_low F_up).toReal := by
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  let s_n : ℝ≥0∞ := minWeightLowerQuantile n τ F_up
  let t_n : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
  have hs_fin : s_n ≠ ∞ :=
    minWeightLowerQuantile_ne_top hτ1 hτn hw_meas hw_mem2 hM₂ hbounds.cdf_le_up
  have ht_pos : 0 < t_n := minWeightUpperQuantile_pos hn1 hτ1 hw_meas hbounds
  have hst : s_n ≤ t_n := minWeightLowerQuantile_le_minWeightUpperQuantile n τ hbounds.le_up
  have hD_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hD1
  have hτ_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal τ := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτ1
  have hnum_ge : t_n ≤ ENNReal.ofReal D * ENNReal.ofReal τ * t_n := by
    calc t_n = (1 : ℝ≥0∞) * 1 * t_n := by ring
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal τ * t_n := by gcongr
  have hratio_ge1 : 1 ≤ ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n := by
    by_cases hs0 : s_n = 0
    · rw [hs0, ENNReal.div_zero]
      · exact le_top
      · exact (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne') ht_pos.ne')
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hs_fin), one_mul]
      exact hst.trans hnum_ge
  have h1_le : 1 ≤ minWeightVarianceScale n τ D F_low F_up := by
    rw [minWeightVarianceScale_def]
    exact le_min (by exact_mod_cast hn1) hratio_ge1
  refine ⟨h1_le, ?_⟩
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (minWeightVarianceScale_ne_top n τ D F_low F_up) h1_le

private lemma nat_mul_exp_neg_alpha_beta_le_thirty {n : ℕ} (hn1 : 1 ≤ n) {τ : ℝ}
    (hlog : (Real.log (n : ℝ)) ^ 6 ≤ τ) :
    (n : ℝ) * (Real.exp (-(31 / 1024 * τ)) + Real.exp (-(1 / 4 * (Real.log (n : ℝ)) ^ 2))) ≤
      30 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let u : ℝ := Real.log (n : ℝ)
  have hu0 : 0 ≤ u := Real.log_nonneg hn1R
  have hn_exp : (n : ℝ) = Real.exp u := (Real.exp_log hn_pos).symm
  have hterm1 : (n : ℝ) * Real.exp (-(31 / 1024 * τ)) ≤ 27 := by
    have h1 : (n : ℝ) * Real.exp (-(31 / 1024 * τ)) ≤ Real.exp (u - 31 / 1024 * u ^ 6) := by
      rw [hn_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [u]; linarith)
    have h2 : Real.exp (u - 31 / 1024 * u ^ 6) ≤ 27 := by
      rcases le_or_gt u 3 with hu3 | hu3
      · have hexp_le : u - 31 / 1024 * u ^ 6 ≤ 3 := by
          have : 0 ≤ 31 / 1024 * u ^ 6 := by positivity
          linarith
        have he3 : Real.exp 3 ≤ 27 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
                pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
            _ = 27 := by norm_num
        exact (Real.exp_le_exp.mpr hexp_le).trans he3
      · have hu5 : (243 : ℝ) ≤ u ^ 5 := by
          calc (243 : ℝ) = (3 : ℝ) ^ 5 := by norm_num
            _ ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu3.le 5
        have hle0 : u - 31 / 1024 * u ^ 6 ≤ 0 := by
          have hmul : u ≤ 31 / 1024 * u ^ 6 := by
            calc u = 1 * u := (one_mul u).symm
              _ ≤ (31 / 1024 * 243) * u := by linarith
              _ ≤ (31 / 1024 * u ^ 5) * u := by gcongr
              _ = 31 / 1024 * u ^ 6 := by ring
          linarith
        exact (Real.exp_le_exp.mpr hle0).trans (by norm_num)
    exact h1.trans h2
  have hterm2 : (n : ℝ) * Real.exp (-(1 / 4 * u ^ 2)) ≤ 3 := by
    have hquad : u - 1 / 4 * u ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (u / 2 - 1)]
    rw [hn_exp, ← Real.exp_add]
    have h1 : Real.exp (u + -(1 / 4 * u ^ 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    exact h1.trans Real.exp_one_lt_three.le
  rw [mul_add]
  change (n : ℝ) * Real.exp (-(31 / 1024 * τ)) + (n : ℝ) * Real.exp (-(1 / 4 * u ^ 2)) ≤ 30
  linarith

private lemma integral_optPlanarMatching_card_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) (hlog : (Real.log (n : ℝ)) ^ 6 ≤ τ)
    {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hbounds : HasWeightCdfBounds F_low F_up w P) :
    let α₁ : ℝ := max 4 (Real.sqrt M₂)
    let β₁ : ℝ := 1 / 32
    let D : ℝ := max 1 (2 * α₁ / β₁)
    ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P ≤
      31 * (minWeightVarianceScale n τ D F_low F_up).toReal := by
  intro α₁ β₁ D
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hD1 : 1 ≤ D := le_max_left _ _
  have hc_ge1 : 1 ≤ (minWeightVarianceScale n τ D F_low F_up).toReal :=
    (one_le_minWeightVarianceScale hτ1 hτn hD1 hw_meas hw_mem2 hM₂ hbounds).2
  let N_tot : Ω → ℝ := fun ω ↦ ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ)
  have hN_meas : Measurable N_tot :=
    (measurable_card_optPlanarMatching n τ).comp (Measurable.of_eval hw_meas)
  have hN_le_n : ∀ ω, N_tot ω ≤ (n : ℝ) := fun ω ↦ by
    change ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ≤ (n : ℝ)
    exact_mod_cast (optPlanarMatching_spec hτn (fun e ↦ w e ω)).1.card_le
  have hN_int : Integrable N_tot P := by
    refine (integrable_const (n : ℝ)).mono' hN_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hN_le_n ω
  change ∫ ω, N_tot ω ∂P ≤ 31 * (minWeightVarianceScale n τ D F_low F_up).toReal
  by_cases hcn : minWeightVarianceScale n τ D F_low F_up = (n : ℝ≥0∞)
  · have hcr : (minWeightVarianceScale n τ D F_low F_up).toReal = (n : ℝ) := by
      rw [hcn, ENNReal.toReal_natCast]
    calc ∫ ω, N_tot ω ∂P
        ≤ ∫ _ω, (n : ℝ) ∂P := integral_mono hN_int (integrable_const _) hN_le_n
      _ = (n : ℝ) := by simp [Measure.real, measure_univ]
      _ ≤ 31 * (minWeightVarianceScale n τ D F_low F_up).toReal := by rw [hcr]; linarith
  · let s_n : ℝ≥0∞ := minWeightLowerQuantile n τ F_up
    let t_n : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
    let c_n : ℝ := (minWeightVarianceScale n τ D F_low F_up).toReal
    have hs_fin : s_n ≠ ∞ :=
      minWeightLowerQuantile_ne_top hτ1 hτn hw_meas hw_mem2 hM₂ hbounds.cdf_le_up
    have ht_pos : 0 < t_n := minWeightUpperQuantile_pos hn1 hτ1 hw_meas hbounds
    have hratio_lt : ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n < (n : ℝ≥0∞) := by
      by_contra hge
      push Not at hge
      have hceq : minWeightVarianceScale n τ D F_low F_up = (n : ℝ≥0∞) := by
        rw [minWeightVarianceScale_def]
        exact min_eq_left hge
      exact hcn hceq
    have hratio_fin : ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n ≠ ∞ :=
      ne_top_of_lt hratio_lt
    have hs_pos : 0 < s_n := by
      by_contra hle0
      have hs0 : s_n = 0 := le_antisymm (not_lt.mp hle0) zero_le
      have hdiv_top : ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n = ∞ := by
        rw [hs0, ENNReal.div_zero]
        exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne') ht_pos.ne'
      exact hratio_fin hdiv_top
    have ht_fin : t_n ≠ ∞ := by
      intro ht_top
      have hnum_top : ENNReal.ofReal D * ENNReal.ofReal τ * t_n = ∞ := by
        rw [ht_top]
        exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne')
      have hdiv_top : ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n = ∞ := by
        rw [hnum_top]
        exact ENNReal.top_div_of_ne_top hs_fin
      exact hratio_fin hdiv_top
    have hce_eq : minWeightVarianceScale n τ D F_low F_up =
        ENNReal.ofReal D * ENNReal.ofReal τ * t_n / s_n := by
      rw [minWeightVarianceScale_def]
      exact min_eq_right hratio_lt.le
    have hcr_eq : c_n = D * τ * t_n.toReal / s_n.toReal := by
      change (minWeightVarianceScale n τ D F_low F_up).toReal = _
      rw [hce_eq, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    have hs_rpos : 0 < s_n.toReal := ENNReal.toReal_pos hs_pos.ne' hs_fin
    have ht_rpos : 0 < t_n.toReal := ENNReal.toReal_pos ht_pos.ne' ht_fin
    have hst_r : s_n.toReal ≤ t_n.toReal :=
      ENNReal.toReal_mono ht_fin
        (minWeightLowerQuantile_le_minWeightUpperQuantile n τ hbounds.le_up)
    have hc_ge_tau : τ ≤ c_n := by
      rw [hcr_eq, mul_div_assoc]
      have hts : 1 ≤ t_n.toReal / s_n.toReal := (one_le_div hs_rpos).mpr hst_r
      have h1 : 1 ≤ D * (t_n.toReal / s_n.toReal) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ D * (t_n.toReal / s_n.toReal) := by gcongr
      calc τ = τ * 1 := (mul_one τ).symm
        _ ≤ τ * (D * (t_n.toReal / s_n.toReal)) := by gcongr
        _ = D * τ * (t_n.toReal / s_n.toReal) := by ring
    have hc_le_n : c_n ≤ (n : ℝ) :=
      ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
        (minWeightVarianceScale_le_nat n τ D F_low F_up)
    have hlog_c : (Real.log (n : ℝ)) ^ 6 ≤ c_n := hlog.trans hc_ge_tau
    have hc_ge1' : 1 ≤ c_n := hc_ge1
    have h2a := (minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top
      hτ1 hτn hw_meas hw_indep hw_mem2 hM₂ hbounds ht_fin).1
    have h2b := (minWeightPlanarMatching_lower_tail_and_expectation
      hc_ge1' hc_le_n hlog_c hw_meas hw_indep
      (fun e ↦ (hw_mem2 e).integrable one_le_two) hbounds).1
    let E₁ : Set Ω := {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_n.toReal}
    let E₂ : Set Ω :=
      {ω | β₁ * c_n * (minWeightLowerQuantile n c_n F_up).toReal ≤
        minWeightPlanarMatching n c_n (fun e ↦ w e ω)}
    have hE₁_m : MeasurableSet E₁ :=
      ((measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas)) measurableSet_Iic
    have hE₂_m : MeasurableSet E₂ :=
      ((measurable_minWeightPlanarMatching n c_n).comp (Measurable.of_eval hw_meas))
        measurableSet_Ici
    let E_bad : Set Ω := E₁ᶜ ∪ E₂ᶜ
    have hE_bad_m : MeasurableSet E_bad := hE₁_m.compl.union hE₂_m.compl
    have hP_bad : P.real E_bad ≤
        Real.exp (-(31 / 1024 * τ)) + Real.exp (-(1 / 4 * (Real.log (n : ℝ)) ^ 2)) := by
      have h1 : P.real E₁ᶜ ≤ Real.exp (-(31 / 1024 * τ)) := by
        rw [measureReal_compl hE₁_m, measureReal_def, measure_univ, ENNReal.toReal_one]
        linarith
      have h2 : P.real E₂ᶜ ≤ Real.exp (-(1 / 4 * (Real.log (n : ℝ)) ^ 2)) := by
        rw [measureReal_compl hE₂_m, measureReal_def, measure_univ, ENNReal.toReal_one]
        linarith
      exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add h1 h2)
    have hs_mono_c : s_n.toReal ≤ (minWeightLowerQuantile n c_n F_up).toReal :=
      ENNReal.toReal_mono
        (minWeightLowerQuantile_ne_top hc_ge1' hc_le_n hw_meas hw_mem2 hM₂ hbounds.cdf_le_up)
        (minWeightLowerQuantile_mono_size (zero_le_one.trans hτ1) hc_ge_tau F_up)
    have hgood_N : ∀ ω, ω ∉ E_bad → N_tot ω ≤ c_n := fun ω hω ↦ by
      have hω₁ : ω ∈ E₁ := by
        by_contra hnot
        exact hω (Set.mem_union_left _ hnot)
      have hω₂ : ω ∈ E₂ := by
        by_contra hnot
        exact hω (Set.mem_union_right _ hnot)
      have hD_ge : 2 * α₁ / β₁ ≤ D := le_max_right _ _
      have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
      have hβ₁_pos : 0 < β₁ := by dsimp only [β₁]; norm_num
      have hlo_M : β₁ * c_n * s_n.toReal ≤ minWeightPlanarMatching n c_n (fun e ↦ w e ω) :=
        (mul_le_mul_of_nonneg_left hs_mono_c (by positivity)).trans hω₂
      have hbc : β₁ * c_n * s_n.toReal = β₁ * D * τ * t_n.toReal := by
        rw [hcr_eq]; field_simp [hs_rpos.ne']
      have h2a_ge : 2 * α₁ * τ * t_n.toReal ≤ β₁ * D * τ * t_n.toReal := by
        have hcoef : 2 * α₁ ≤ β₁ * D := by
          rw [mul_comm β₁ D]
          exact (div_le_iff₀ hβ₁_pos).mp hD_ge
        have hnn : 0 ≤ τ * t_n.toReal := mul_nonneg (by linarith) ht_rpos.le
        calc 2 * α₁ * τ * t_n.toReal = (2 * α₁) * (τ * t_n.toReal) := by ring
          _ ≤ (β₁ * D) * (τ * t_n.toReal) := mul_le_mul_of_nonneg_right hcoef hnn
          _ = β₁ * D * τ * t_n.toReal := by ring
      have h2gt1 : α₁ * τ * t_n.toReal < 2 * α₁ * τ * t_n.toReal := by
        have : 0 < α₁ * τ * t_n.toReal := by positivity
        linarith
      have hstrict : minWeightPlanarMatching n τ (fun e ↦ w e ω) <
          minWeightPlanarMatching n c_n (fun e ↦ w e ω) :=
        lt_of_le_of_lt hω₁ (lt_of_lt_of_le h2gt1 (h2a_ge.trans (hbc ▸ hlo_M)))
      by_contra hgt
      push Not at hgt
      have hspec := optPlanarMatching_spec hτn (fun e ↦ w e ω)
      have hle := minWeightPlanarMatching_le (n := n) (τ := c_n) (fun e ↦ w e ω) hspec.1 hgt.le
      rw [hspec.2.2.1] at hle
      exact not_le_of_gt hstrict hle
    have hpt_bd : ∀ ω, N_tot ω ≤ c_n + (n : ℝ) * E_bad.indicator (fun _ ↦ (1 : ℝ)) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ E_bad
        · rw [Set.indicator_of_mem hω, mul_one]
          have hc0 : 0 ≤ c_n := by linarith
          linarith [hN_le_n ω]
        · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
          exact hgood_N ω hω
    have hrhs_int :
        Integrable (fun ω ↦ c_n + (n : ℝ) * E_bad.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hE_bad_m).const_mul _)
    have hint_mono := integral_mono hN_int hrhs_int hpt_bd
    rw [integral_add (integrable_const _)
        (((integrable_const (1 : ℝ)).indicator hE_bad_m).const_mul _),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      integral_const_mul, show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl,
      integral_indicator_one hE_bad_m] at hint_mono
    have hnP_le : (n : ℝ) * P.real E_bad ≤ 30 :=
      (mul_le_mul_of_nonneg_left hP_bad (Nat.cast_nonneg n)).trans
        (nat_mul_exp_neg_alpha_beta_le_thirty hn1 hlog)
    calc ∫ ω, N_tot ω ∂P
        ≤ c_n + (n : ℝ) * P.real E_bad := hint_mono
      _ ≤ c_n + 30 := add_le_add_right hnP_le c_n
      _ ≤ c_n + 30 * c_n := add_le_add_right (by linarith) c_n
      _ = 31 * c_n := by ring

/-- Quantile-scale variance bound for `M_n(τ)`: for all `n ≥ 1` and `(log n)^6 ≤ τ ≤ n` with
`1 ≤ τ`, with `α₁ = max 4 √M₂`, `β₁ = 1 / 32`, `D = max 1 (2 * α₁ / β₁)`, and
`γ = 62 * max 1 M₂`, we have `Var[M_n(τ)] ≤ γ * c_n.toReal`. -/
theorem minWeightPlanarMatching_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) (hlog : (Real.log (n : ℝ)) ^ 6 ≤ τ)
    {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hbounds : HasWeightCdfBounds F_low F_up w P) :
    let α₁ : ℝ := max 4 (Real.sqrt M₂)
    let β₁ : ℝ := 1 / 32
    let D : ℝ := max 1 (2 * α₁ / β₁)
    let c_n : ℝ := (minWeightVarianceScale n τ D F_low F_up).toReal
    let γ : ℝ := 62 * max 1 M₂
    Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P] ≤ γ * c_n := by
  intro α₁ β₁ D c_n γ
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hw_nn : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦ by
    have hr : P.real {ω | w e ω ≤ 0} = 0 :=
      le_antisymm ((hbounds.cdf_le_up e 0).trans_eq hbounds.up_zero) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    have hnull : P {ω | w e ω ≤ 0} = 0 := hr.resolve_right (measure_ne_top P _)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    exact le_of_lt (lt_of_not_ge hω)
  have hvar := variance_minWeightPlanarMatching_le hτn hw_meas hw_indep hw_mem2 hw_nn hM₂
  have hEN_le :=
    integral_optPlanarMatching_card_le hτ1 hτn hlog hw_meas hw_indep hw_mem2 hM₂ hbounds
  have hM₂_nn : 0 ≤ M₂ :=
    le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hM₂ (⟨0, hn1⟩, ⟨0, hn1⟩))
  have hEN_nn : 0 ≤ ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  calc Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P]
      ≤ 2 * M₂ * ∫ ω, ((optPlanarMatching n τ (fun e ↦ w e ω)).card : ℝ) ∂P := hvar
    _ ≤ 2 * (max 1 M₂) * (31 * c_n) := by
        have h1 : M₂ ≤ max 1 M₂ := le_max_right _ _
        have h2 : 0 ≤ max 1 M₂ := le_trans zero_le_one (le_max_left _ _)
        gcongr
    _ = γ * c_n := by dsimp only [γ]; ring

/-- Combined deviation, expectation, and variance bounds for `M_n(τ)`: for any uniform
second-moment bound `M₂`, there exist constants `α₁, α₂, β₁, β₂, γ > 0` independent of `n, τ`
(and of the particular weights and CDF envelopes) satisfying the upper tail, upper expectation,
lower tail, lower expectation, and variance bounds uniformly for every `n ≥ 1` and
`(log n)^6 ≤ τ ≤ n` with `1 ≤ τ`. -/
theorem minWeightPlanarMatching_theorem_two (M₂ : ℝ) :
    ∃ α₁ α₂ β₁ β₂ γ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < γ ∧
      let D : ℝ := max 1 (2 * α₁ / β₁)
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} {τ : ℝ}, 1 ≤ τ → τ ≤ (n : ℝ) → (Real.log (n : ℝ)) ^ 6 ≤ τ →
        ∀ {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ},
        (∀ e, Measurable (w e)) → iIndepFun w P → (∀ e, MemLp (w e) 2 P) →
        (∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂) → HasWeightCdfBounds F_low F_up w P →
        let t_n : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
        let s_real : ℝ := (minWeightLowerQuantile n τ F_up).toReal
        let c_n : ℝ := (minWeightVarianceScale n τ D F_low F_up).toReal
        (1 - Real.exp (-(α₂ * τ)) ≤
            P.real {ω | ENNReal.ofReal (minWeightPlanarMatching n τ (fun e ↦ w e ω)) ≤
              ENNReal.ofReal (α₁ * τ) * t_n} ∧
          ENNReal.ofReal (∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P) ≤
            ENNReal.ofReal (α₁ * τ) * t_n +
              ENNReal.ofReal (α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ)))) ∧
        (t_n ≠ ∞ →
          1 - Real.exp (-(α₂ * τ)) ≤
            P.real {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_n.toReal} ∧
          ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P ≤
            α₁ * τ * t_n.toReal + α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ))) ∧
        (1 - Real.exp (-(β₂ * (Real.log (n : ℝ)) ^ 2)) ≤
            P.real {ω | β₁ * τ * s_real ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} ∧
          β₁ * τ * s_real ≤ ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P) ∧
        Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P] ≤ γ * c_n := by
  let α₁ : ℝ := max 4 (Real.sqrt M₂)
  let α₂ : ℝ := 31 / 1024
  let β₁ : ℝ := 1 / 32
  let β₂ : ℝ := 1 / 4
  let γ : ℝ := 62 * max 1 M₂
  refine ⟨α₁, α₂, β₁, β₂, γ, lt_of_lt_of_le (by norm_num) (le_max_left 4 _), by norm_num,
    by norm_num, by norm_num, mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)),
    ?_⟩
  intro D Ω _ P _ n τ hτ1 hτn hlog F_low F_up w hw_meas hw_indep hw_mem2 hM₂ hbounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact minWeightPlanarMatching_upper_tail_and_expectation_ennreal
      hτ1 hτn hw_meas hw_indep hw_mem2 hM₂ hbounds
  · intro ht_fin
    exact minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top
      hτ1 hτn hw_meas hw_indep hw_mem2 hM₂ hbounds ht_fin
  · exact minWeightPlanarMatching_lower_tail_and_expectation
      hτ1 hτn hlog hw_meas hw_indep (fun e ↦ (hw_mem2 e).integrable one_le_two) hbounds
  · exact minWeightPlanarMatching_variance_le
      hτ1 hτn hlog hw_meas hw_indep hw_mem2 hM₂ hbounds

end Theorem2c

/-! ### 3. Power-Law Example (`exp_mn_bounds` and `L²` Convergence) -/

section PowerLawExample

/-- Power-law CDF `F(x) = x^α` on `[0, 1]`, extended by `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
noncomputable def powerLawCDF (α x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else x ^ α

/-- Definitional expansion of `powerLawCDF`. -/
theorem powerLawCDF_def (α x : ℝ) :
    powerLawCDF α x = if x ≤ 0 then 0 else if 1 ≤ x then 1 else x ^ α := by
  rfl

/-- `powerLawCDF α` is monotone for `0 < α`. -/
theorem monotone_powerLawCDF {α : ℝ} (hα : 0 < α) : Monotone (powerLawCDF α) := by
  intro x y hxy
  simp only [powerLawCDF_def]
  split_ifs with hx0 hx1 hy0 hy1 hy0 hy1
  · exact le_rfl
  · exact zero_le_one
  · exact Real.rpow_nonneg (by linarith) _
  · linarith
  · exact le_rfl
  · linarith
  · linarith
  · exact Real.rpow_le_one (by linarith) (by linarith) hα.le
  · exact Real.rpow_le_rpow (by linarith) hxy hα.le

/-- Bounds `0 ≤ powerLawCDF α x ≤ 1` for `0 < α`. -/
theorem powerLawCDF_mem_Icc {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 ≤ powerLawCDF α x ∧ powerLawCDF α x ≤ 1 := by
  simp only [powerLawCDF_def]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one (by linarith) (by linarith) hα.le⟩

/-- `powerLawCDF α 0 = 0`. -/
@[simp]
theorem powerLawCDF_zero (α : ℝ) : powerLawCDF α 0 = 0 := by
  simp [powerLawCDF_def]

/-- `powerLawCDF α 1 = 1`. -/
@[simp]
theorem powerLawCDF_one (α : ℝ) : powerLawCDF α 1 = 1 := by
  simp [powerLawCDF_def]

private lemma ae_mem_Ioc_zero_one_of_powerLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {α : ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e))
    (hbounds : HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P)
    (e : Fin n × Fin n) : ∀ᵐ ω ∂P, 0 < w e ω ∧ w e ω ≤ 1 := by
  have hpos : ∀ᵐ ω ∂P, 0 < w e ω := by
    have hr : P.real {ω | w e ω ≤ 0} = 0 :=
      le_antisymm ((hbounds.cdf_le_up e 0).trans_eq hbounds.up_zero) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
    have hnull : P {ω | w e ω ≤ 0} = 0 := hr.resolve_right (measure_ne_top P _)
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ le_of_not_gt hω) hnull
  have hle1 : ∀ᵐ ω ∂P, w e ω ≤ 1 := by
    have hlow : powerLawCDF α 1 ≤ P.real {ω | w e ω ≤ 1} := hbounds.cdf_low_le e 1
    rw [powerLawCDF_one] at hlow
    have h1 : P.real {ω | w e ω ≤ 1} = 1 := le_antisymm measureReal_le_one hlow
    have hmeas1 : MeasurableSet {ω | w e ω ≤ 1} := (hw_meas e) measurableSet_Iic
    have hcomp : P.real {ω | w e ω ≤ 1}ᶜ = 0 := by
      rw [measureReal_compl hmeas1, measureReal_def, measure_univ, ENNReal.toReal_one, h1, sub_self]
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hcomp
    have hnull : P {ω | w e ω ≤ 1}ᶜ = 0 := hcomp.resolve_right (measure_ne_top P _)
    rw [ae_iff]
    exact measure_mono_null (fun ω hω ↦ hω) hnull
  exact hpos.and hle1

private lemma memLp_two_and_sq_le_one_of_powerLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {α : ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e))
    (hbounds : HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P) (e : Fin n × Fin n) :
    MemLp (w e) 2 P ∧ ∫ ω, (w e ω) ^ 2 ∂P ≤ 1 := by
  have hae := ae_mem_Ioc_zero_one_of_powerLaw hw_meas hbounds e
  have hmem : MemLp (w e) 2 P := by
    refine (memLp_const (1 : ℝ)).mono' (hw_meas e).aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg hω.1.le]
    exact hω.2
  have hsq : ∫ ω, (w e ω) ^ 2 ∂P ≤ 1 := by
    calc ∫ ω, (w e ω) ^ 2 ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hmem.integrable_sq (integrable_const _)
          (hae.mono fun _ hω ↦ by nlinarith)
      _ = 1 := by simp [Measure.real, measure_univ]
  exact ⟨hmem, hsq⟩

/-- Exact formula for `minWeightLowerQuantile n τ (powerLawCDF α)` when `1 ≤ τ ≤ n` and `0 < α`.
-/
theorem minWeightLowerQuantile_powerLawCDF {n : ℕ} {τ α : ℝ} (hα : 0 < α)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) :
    minWeightLowerQuantile n τ (powerLawCDF α) =
      ENNReal.ofReal ((τ / (64 * (n : ℝ))) ^ (2 / α)) := by
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let q : ℝ := τ / (64 * (n : ℝ))
  have hq0 : 0 < q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let x₀ : ℝ := q ^ (2 / α)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hq0 _
  have hx₀_lt1 : x₀ < 1 := Real.rpow_lt_one hq0.le hq_lt1 (by positivity)
  have hF_x₀ : powerLawCDF α x₀ = q ^ 2 := by
    rw [powerLawCDF_def]
    split_ifs <;> try linarith
    dsimp only [x₀]
    rw [← Real.rpow_mul hq0.le, show (2 / α) * α = 2 by field_simp [hα.ne'], Real.rpow_two]
  apply le_antisymm
  · rw [minWeightLowerQuantile_def]
    refine sInf_le ⟨ENNReal.ofReal_pos.mpr hx₀_pos, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal hx₀_pos.le, hF_x₀]
  · rw [minWeightLowerQuantile_def]
    refine le_sInf fun x ⟨hx_pos, hx_top, hxF⟩ ↦ ?_
    have hxr_pos : 0 < x.toReal := ENNReal.toReal_pos hx_pos.ne' hx_top
    have hx₀_le : x₀ ≤ x.toReal := by
      rcases le_or_gt 1 x.toReal with hx1 | hx1
      · exact hx₀_lt1.le.trans hx1
      · have hFx : powerLawCDF α x.toReal = x.toReal ^ α := by
          rw [powerLawCDF_def]; split_ifs <;> linarith
        rw [hFx, ← hF_x₀, powerLawCDF_def] at hxF
        split_ifs at hxF <;> try linarith
        by_contra hlt
        push Not at hlt
        have hbad : x.toReal ^ α < x₀ ^ α := Real.rpow_lt_rpow hxr_pos.le hlt hα
        linarith
    exact (ENNReal.ofReal_le_ofReal hx₀_le).trans_eq (ENNReal.ofReal_toReal hx_top)

/-- Exact formula for `minWeightUpperQuantile n τ (powerLawCDF α)` when `1 ≤ τ < n / 8` and
`0 < α`. -/
theorem minWeightUpperQuantile_powerLawCDF {n : ℕ} {τ α : ℝ} (hα : 0 < α)
    (hτ1 : 1 ≤ τ) (hτ8 : τ < (n : ℝ) / 8) :
    minWeightUpperQuantile n τ (powerLawCDF α) =
      ENNReal.ofReal ((8 * τ / (n : ℝ)) ^ (2 / α)) := by
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let q : ℝ := 8 * τ / (n : ℝ)
  have hq0 : 0 < q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one hn_pos).mpr (by linarith)
  let x₀ : ℝ := q ^ (2 / α)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hq0 _
  have hx₀_lt1 : x₀ < 1 := Real.rpow_lt_one hq0.le hq_lt1 (by positivity)
  have hF_x₀ : powerLawCDF α x₀ = q ^ 2 := by
    rw [powerLawCDF_def]
    split_ifs <;> try linarith
    dsimp only [x₀]
    rw [← Real.rpow_mul hq0.le, show (2 / α) * α = 2 by field_simp [hα.ne'], Real.rpow_two]
  apply le_antisymm
  · rw [minWeightUpperQuantile_def]
    refine sSup_le fun x ⟨hx_pos, hx_top, hxF⟩ ↦ ?_
    have hxr_pos : 0 < x.toReal := ENNReal.toReal_pos hx_pos.ne' hx_top
    have hx_lt1 : x.toReal < 1 := by
      by_contra hx1
      push Not at hx1
      have hFx1 : powerLawCDF α x.toReal = 1 := by
        rw [powerLawCDF_def]; split_ifs <;> linarith
      rw [hFx1] at hxF
      have hq_sq_lt1 : q ^ 2 < 1 := by nlinarith
      linarith
    have hx_le : x.toReal ≤ x₀ := by
      have hFx : powerLawCDF α x.toReal = x.toReal ^ α := by
        rw [powerLawCDF_def]; split_ifs <;> linarith
      rw [hFx, ← hF_x₀, powerLawCDF_def] at hxF
      split_ifs at hxF <;> try linarith
      by_contra hlt
      push Not at hlt
      have hbad : x₀ ^ α < x.toReal ^ α := Real.rpow_lt_rpow hx₀_pos.le hlt hα
      linarith
    exact (ENNReal.ofReal_toReal hx_top).symm.trans_le (ENNReal.ofReal_le_ofReal hx_le)
  · rw [minWeightUpperQuantile_def]
    refine le_sSup ⟨ENNReal.ofReal_pos.mpr hx₀_pos, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal hx₀_pos.le, hF_x₀]

/-- High-probability concentration for power-law edge weights `F(x) = x^α` on `[0, 1]`: for
every `α > 0`, with `C₁ = (1 / 32) * (1 / 64)^(2 / α)`, `C₂ = 8 * 8^(2 / α)`, and
`C₃ = 31 / 1024`,
`1 - 2 exp (-C₃ (log n)^2) ≤ P(C₁ τ (τ/n)^{2/α} ≤ M_n(τ) ≤ C₂ τ (τ/n)^{2/α})` for all
`n ≥ 1` and `(log n)^6 ≤ τ ≤ n` with `1 ≤ τ`. -/
theorem powerLaw_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {τ α : ℝ} (hα : 0 < α)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) (hlog : (Real.log (n : ℝ)) ^ 6 ≤ τ)
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_indep : iIndepFun w P)
    (hbounds : HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P) :
    let C₁ : ℝ := (1 / 32 : ℝ) * (1 / 64 : ℝ) ^ (2 / α)
    let C₂ : ℝ := 8 * (8 : ℝ) ^ (2 / α)
    let C₃ : ℝ := 31 / 1024
    1 - 2 * Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) ≤
      P.real {ω | C₁ * τ * (τ / (n : ℝ)) ^ (2 / α) ≤
          minWeightPlanarMatching n τ (fun e ↦ w e ω) ∧
        minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤
          C₂ * τ * (τ / (n : ℝ)) ^ (2 / α)} := by
  intro C₁ C₂ C₃
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hw_mem : ∀ e, MemLp (w e) 2 P := fun e ↦
    (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).1
  have hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ (1 : ℝ) := fun e ↦
    (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).2
  have hs_eq : (minWeightLowerQuantile n τ (powerLawCDF α)).toReal =
      (τ / (64 * (n : ℝ))) ^ (2 / α) := by
    rw [minWeightLowerQuantile_powerLawCDF hα hτ1 hτn, ENNReal.toReal_ofReal (by positivity)]
  have hmul_lo : (1 / 32 : ℝ) * τ * (minWeightLowerQuantile n τ (powerLawCDF α)).toReal =
      C₁ * τ * (τ / (n : ℝ)) ^ (2 / α) := by
    rw [hs_eq, show τ / (64 * (n : ℝ)) = (1 / 64 : ℝ) * (τ / (n : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    dsimp only [C₁]; ring
  have h2b := (minWeightPlanarMatching_lower_tail_and_expectation hτ1 hτn hlog hw_meas hw_indep
    (fun e ↦ (hw_mem e).integrable one_le_two) hbounds).1
  rw [hmul_lo] at h2b
  let A_lo : Set Ω :=
    {ω | C₁ * τ * (τ / (n : ℝ)) ^ (2 / α) ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)}
  let A_hi : Set Ω :=
    {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ C₂ * τ * (τ / (n : ℝ)) ^ (2 / α)}
  have hA_lo_m : MeasurableSet A_lo :=
    ((measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas)) measurableSet_Ici
  have hA_hi_m : MeasurableSet A_hi :=
    ((measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas)) measurableSet_Iic
  have hA_lo_c : P.real A_loᶜ ≤ Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) := by
    have hr1 : Real.exp (-(1 / 4 * (Real.log (n : ℝ)) ^ 2)) ≤
        Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) :=
      Real.exp_le_exp.mpr (by dsimp only [C₃]; nlinarith [sq_nonneg (Real.log (n : ℝ))])
    rw [measureReal_compl hA_lo_m, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hA_hi_c : P.real A_hiᶜ ≤ Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) := by
    by_cases hτ8 : τ < (n : ℝ) / 8
    · have ht_fin : minWeightUpperQuantile n τ (powerLawCDF α) ≠ ∞ := by
        rw [minWeightUpperQuantile_powerLawCDF hα hτ1 hτ8]; exact ENNReal.ofReal_ne_top
      have h2a := (minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top
        hτ1 hτn hw_meas hw_indep hw_mem hM₂ hbounds ht_fin).1
      have ht_eq : (minWeightUpperQuantile n τ (powerLawCDF α)).toReal =
          (8 * τ / (n : ℝ)) ^ (2 / α) := by
        rw [minWeightUpperQuantile_powerLawCDF hα hτ1 hτ8, ENNReal.toReal_ofReal (by positivity)]
      have hmax4 : max 4 (Real.sqrt (1 : ℝ)) = 4 := by
        rw [Real.sqrt_one]; norm_num
      have hsub : {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤
          max 4 (Real.sqrt (1 : ℝ)) * τ *
            (minWeightUpperQuantile n τ (powerLawCDF α)).toReal} ⊆ A_hi := by
        intro ω hω
        rw [hmax4, ht_eq, show 8 * τ / (n : ℝ) = 8 * (τ / (n : ℝ)) by ring,
          Real.mul_rpow (by norm_num) (by positivity)] at hω
        have h48 : 4 * τ * ((8 : ℝ) ^ (2 / α) * (τ / (n : ℝ)) ^ (2 / α)) ≤
            C₂ * τ * (τ / (n : ℝ)) ^ (2 / α) := by
          have hnn : 0 ≤ τ * (τ / (n : ℝ)) ^ (2 / α) := by positivity
          have h8p : 0 ≤ (8 : ℝ) ^ (2 / α) := by positivity
          dsimp only [C₂]; nlinarith
        exact hω.trans h48
      have hprob_hi : 1 - Real.exp (-(C₃ * τ)) ≤ P.real A_hi :=
        h2a.trans (measureReal_mono hsub)
      have hlog_sq_le : (Real.log (n : ℝ)) ^ 2 ≤ τ := by
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · simp [Real.log_one]; linarith
        · by_cases hn2_eq : n = 2
          · subst hn2_eq
            have h1 : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
            have h0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
            nlinarith
          · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
            have hlog1 : 1 ≤ Real.log (n : ℝ) :=
              (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
                (Real.log_le_log (by norm_num) hn3)
            have h1 : 1 ≤ (Real.log (n : ℝ)) ^ 4 := one_le_pow₀ hlog1
            nlinarith [sq_nonneg (Real.log (n : ℝ))]
      have hexp_mono : Real.exp (-(C₃ * τ)) ≤ Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) :=
        Real.exp_le_exp.mpr (by dsimp only [C₃]; linarith)
      rw [measureReal_compl hA_hi_m, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    · push Not at hτ8
      have hae_le1 : ∀ᵐ ω ∂P, ∀ e : Fin n × Fin n, w e ω ≤ 1 :=
        ae_all_iff.mpr fun e ↦ (ae_mem_Ioc_zero_one_of_powerLaw hw_meas hbounds e).mono
          fun _ h ↦ h.2
      have hae_A_hi : ∀ᵐ ω ∂P, ω ∈ A_hi := hae_le1.mono fun ω hω ↦ by
        have hdiag := diagPlanarMatching_spec n
        have hM_le_n : minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ (n : ℝ) := by
          have h1 := minWeightPlanarMatching_le (n := n) (τ := τ) (fun e ↦ w e ω)
            hdiag.1 (hdiag.2.symm ▸ hτn)
          rw [matchingWeight_def] at h1
          calc minWeightPlanarMatching n τ (fun e ↦ w e ω)
              ≤ ∑ _e ∈ diagPlanarMatching n, (1 : ℝ) :=
                h1.trans (Finset.sum_le_sum fun e _ ↦ hω e)
            _ = (n : ℝ) := by rw [Finset.sum_const, hdiag.2, nsmul_eq_mul, mul_one]
        have hn_le_8τ : (n : ℝ) ≤ 8 * τ := by linarith
        have h1_le_ratio : 1 ≤ (8 * τ / (n : ℝ)) ^ (2 / α) :=
          Real.one_le_rpow ((one_le_div hn_pos).mpr hn_le_8τ) (by positivity)
        have hC₂_eq : C₂ * τ * (τ / (n : ℝ)) ^ (2 / α) =
            (8 * τ) * (8 * τ / (n : ℝ)) ^ (2 / α) := by
          rw [show 8 * τ / (n : ℝ) = 8 * (τ / (n : ℝ)) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
          dsimp only [C₂]; ring
        change minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ C₂ * τ * (τ / (n : ℝ)) ^ (2 / α)
        rw [hC₂_eq]
        exact hM_le_n.trans (hn_le_8τ.trans
          (le_mul_of_one_le_right (by positivity) h1_le_ratio))
      have hAc0 : P A_hiᶜ = 0 := ae_iff.mp hae_A_hi
      have hPr0 : P.real A_hiᶜ = 0 := by rw [measureReal_def, hAc0, ENNReal.toReal_zero]
      rw [hPr0]
      exact (Real.exp_pos _).le
  have hinter : P.real (A_lo ∩ A_hi) = 1 - P.real (A_loᶜ ∪ A_hiᶜ) := by
    have heq : (A_lo ∩ A_hi) = (A_loᶜ ∪ A_hiᶜ)ᶜ := by rw [Set.compl_union, compl_compl, compl_compl]
    rw [heq, measureReal_compl (hA_lo_m.compl.union hA_hi_m.compl), measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hunion := (measureReal_union_le A_loᶜ A_hiᶜ).trans (add_le_add hA_lo_c hA_hi_c)
  change 1 - 2 * Real.exp (-(C₃ * (Real.log (n : ℝ)) ^ 2)) ≤ P.real (A_lo ∩ A_hi)
  linarith

/-- Expectation bounds for power-law edge weights `F(x) = x^α` on `[0, 1]`: for any `α > 0`,
there exist `D₁, D₂ > 0` (explicitly `D₁ = (1/32)*(1/64)^(2/α)`, `D₂ = 8 * 8^(2/α)`) such that
eventually in `n`, for all `(log n)^6 ≤ τ ≤ n` with `1 ≤ τ`,
`D₁ * τ * (τ / n)^(2/α) ≤ E[M_n(τ)] ≤ D₂ * τ * (τ / n)^(2/α)`. -/
theorem powerLaw_expectation_bounds {α : ℝ} (hα : 0 < α) :
    let D₁ : ℝ := (1 / 32 : ℝ) * (1 / 64 : ℝ) ^ (2 / α)
    let D₂ : ℝ := 8 * (8 : ℝ) ^ (2 / α)
    0 < D₁ ∧ 0 < D₂ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {τ : ℝ}, 1 ≤ τ → τ ≤ (n : ℝ) → (Real.log (n : ℝ)) ^ 6 ≤ τ →
        ∀ {w : Fin n × Fin n → Ω → ℝ}, (∀ e, Measurable (w e)) →
        iIndepFun w P →
        HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P →
        D₁ * τ * (τ / (n : ℝ)) ^ (2 / α) ≤
          ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P ∧
        ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P ≤
          D₂ * τ * (τ / (n : ℝ)) ^ (2 / α) := by
  intro D₁ D₂
  refine ⟨by positivity, by positivity, ?_⟩
  have hlog_small : ∀ᶠ n : ℕ in atTop,
      4 * (n : ℝ) ^ (2 + 2 / α) * Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6)) ≤
        4 * (8 : ℝ) ^ (2 / α) := by
    have hpow_ge : ∀ᶠ n : ℕ in atTop,
        (2 + 2 / α) * Real.log (n : ℝ) ≤ 31 / 1024 * (Real.log (n : ℝ)) ^ 6 := by
      have htend : Tendsto (fun n : ℕ ↦ 31 / 1024 * (Real.log (n : ℝ)) ^ 5) atTop atTop :=
        (Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
      filter_upwards [htend.eventually_ge_atTop (2 + 2 / α), eventually_ge_atTop (2 : ℕ)]
        with n hn hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      calc (2 + 2 / α) * Real.log (n : ℝ)
          ≤ (31 / 1024 * (Real.log (n : ℝ)) ^ 5) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hn hlog_nn
        _ = 31 / 1024 * (Real.log (n : ℝ)) ^ 6 := by ring
    filter_upwards [hpow_ge, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_le :
        (n : ℝ) ^ (2 + 2 / α) * Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6)) ≤ 1 := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
      linarith
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (2 / α) := Real.one_le_rpow (by norm_num) (by positivity)
    calc 4 * (n : ℝ) ^ (2 + 2 / α) * Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6))
        = 4 * ((n : ℝ) ^ (2 + 2 / α) *
            Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6))) := by ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ ≤ 4 * (8 : ℝ) ^ (2 / α) := by linarith
  filter_upwards [hlog_small, eventually_ge_atTop (1 : ℕ)] with n hn_exp hn1
  intro Ω _ P _ τ hτ1 hτn hlog w hw_meas hw_indep hbounds
  have hw_mem : ∀ e, MemLp (w e) 2 P := fun e ↦
    (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).1
  have hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ (1 : ℝ) := fun e ↦
    (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).2
  have hs_eq : (minWeightLowerQuantile n τ (powerLawCDF α)).toReal =
      (τ / (64 * (n : ℝ))) ^ (2 / α) := by
    rw [minWeightLowerQuantile_powerLawCDF hα hτ1 hτn, ENNReal.toReal_ofReal (by positivity)]
  have h2b := (minWeightPlanarMatching_lower_tail_and_expectation hτ1 hτn hlog hw_meas hw_indep
    (fun e ↦ (hw_mem e).integrable one_le_two) hbounds).2
  have hlo : D₁ * τ * (τ / (n : ℝ)) ^ (2 / α) ≤
      ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P := by
    rw [hs_eq, show τ / (64 * (n : ℝ)) = (1 / 64 : ℝ) * (τ / (n : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)] at h2b
    simpa [D₁, mul_assoc, mul_left_comm, mul_comm] using h2b
  refine ⟨hlo, ?_⟩
  by_cases hτ8 : τ < (n : ℝ) / 8
  · have ht_fin : minWeightUpperQuantile n τ (powerLawCDF α) ≠ ∞ := by
      rw [minWeightUpperQuantile_powerLawCDF hα hτ1 hτ8]; exact ENNReal.ofReal_ne_top
    have h2a := (minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top
      hτ1 hτn hw_meas hw_indep hw_mem hM₂ hbounds ht_fin).2
    have ht_eq : (minWeightUpperQuantile n τ (powerLawCDF α)).toReal =
        (8 * τ / (n : ℝ)) ^ (2 / α) := by
      rw [minWeightUpperQuantile_powerLawCDF hα hτ1 hτ8, ENNReal.toReal_ofReal (by positivity)]
    have hmax4 : max 4 (Real.sqrt (1 : ℝ)) = 4 := by rw [Real.sqrt_one]; norm_num
    rw [hmax4, ht_eq] at h2a
    have hterm1 : 4 * τ * (8 * τ / (n : ℝ)) ^ (2 / α) =
        4 * (8 : ℝ) ^ (2 / α) * τ * (τ / (n : ℝ)) ^ (2 / α) := by
      rw [show 8 * τ / (n : ℝ) = 8 * (τ / (n : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hterm2 : 4 * (n : ℝ) ^ 2 * Real.exp (-(31 / 1024 * τ)) ≤
        4 * (8 : ℝ) ^ (2 / α) * τ * (τ / (n : ℝ)) ^ (2 / α) := by
      have hexp_τ :
          Real.exp (-(31 / 1024 * τ)) ≤ Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpow_n : (n : ℝ) ^ (-(2 / α)) ≤ τ * (τ / (n : ℝ)) ^ (2 / α) := by
        have h2 : (1 / (n : ℝ)) ^ (2 / α) ≤ (τ / (n : ℝ)) ^ (2 / α) :=
          Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right hτ1 hn_pos.le) (by positivity)
        have h3 : (n : ℝ) ^ (-(2 / α)) = (1 / (n : ℝ)) ^ (2 / α) := by
          rw [one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
        rw [h3]
        calc (1 / (n : ℝ)) ^ (2 / α) ≤ (τ / (n : ℝ)) ^ (2 / α) := h2
          _ = 1 * (τ / (n : ℝ)) ^ (2 / α) := (one_mul _).symm
          _ ≤ τ * (τ / (n : ℝ)) ^ (2 / α) := mul_le_mul_of_nonneg_right hτ1 (by positivity)
      have hn2_eq : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 + 2 / α) * (n : ℝ) ^ (-(2 / α)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc 4 * (n : ℝ) ^ 2 * Real.exp (-(31 / 1024 * τ))
          ≤ 4 * ((n : ℝ) ^ (2 + 2 / α) * (n : ℝ) ^ (-(2 / α))) *
              Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6)) := by
            rw [← hn2_eq]; gcongr
        _ = (4 * (n : ℝ) ^ (2 + 2 / α) * Real.exp (-(31 / 1024 * (Real.log (n : ℝ)) ^ 6))) *
              (n : ℝ) ^ (-(2 / α)) := by ring
        _ ≤ (4 * (8 : ℝ) ^ (2 / α)) * (τ * (τ / (n : ℝ)) ^ (2 / α)) :=
            mul_le_mul hn_exp hpow_n (by positivity) (by positivity)
        _ = 4 * (8 : ℝ) ^ (2 / α) * τ * (τ / (n : ℝ)) ^ (2 / α) := by ring
    calc ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P
        ≤ 4 * τ * (8 * τ / (n : ℝ)) ^ (2 / α) + 4 * (n : ℝ) ^ 2 * Real.exp (-(31 / 1024 * τ)) := h2a
      _ ≤ 4 * (8 : ℝ) ^ (2 / α) * τ * (τ / (n : ℝ)) ^ (2 / α) +
            4 * (8 : ℝ) ^ (2 / α) * τ * (τ / (n : ℝ)) ^ (2 / α) :=
          add_le_add hterm1.le hterm2
      _ = D₂ * τ * (τ / (n : ℝ)) ^ (2 / α) := by dsimp only [D₂]; ring
  · push Not at hτ8
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hae_le1 : ∀ᵐ ω ∂P, ∀ e : Fin n × Fin n, w e ω ≤ 1 :=
      ae_all_iff.mpr fun e ↦ (ae_mem_Ioc_zero_one_of_powerLaw hw_meas hbounds e).mono
        fun _ h ↦ h.2
    have hM_int : Integrable (fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)) P :=
      (memLp_minWeightPlanarMatching τ hw_meas hw_mem).integrable one_le_two
    have hae_bd : ∀ᵐ ω ∂P, minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ (n : ℝ) :=
      hae_le1.mono fun ω hω ↦ by
        have hdiag := diagPlanarMatching_spec n
        have h1 := minWeightPlanarMatching_le (n := n) (τ := τ) (fun e ↦ w e ω)
          hdiag.1 (hdiag.2.symm ▸ hτn)
        rw [matchingWeight_def] at h1
        calc minWeightPlanarMatching n τ (fun e ↦ w e ω)
            ≤ ∑ _e ∈ diagPlanarMatching n, (1 : ℝ) :=
              h1.trans (Finset.sum_le_sum fun e _ ↦ hω e)
          _ = (n : ℝ) := by rw [Finset.sum_const, hdiag.2, nsmul_eq_mul, mul_one]
    have hE_le_n : ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P ≤ (n : ℝ) :=
      (integral_mono_ae hM_int (integrable_const _) hae_bd).trans_eq
        (by simp [Measure.real, measure_univ])
    have hn_le_8τ : (n : ℝ) ≤ 8 * τ := by linarith
    have h1_le_ratio : 1 ≤ (8 * τ / (n : ℝ)) ^ (2 / α) :=
      Real.one_le_rpow ((one_le_div hn_pos).mpr hn_le_8τ) (by positivity)
    have hD₂_eq : D₂ * τ * (τ / (n : ℝ)) ^ (2 / α) =
        (8 * τ) * (8 * τ / (n : ℝ)) ^ (2 / α) := by
      rw [show 8 * τ / (n : ℝ) = 8 * (τ / (n : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      dsimp only [D₂]; ring
    rw [hD₂_eq]
    exact hE_le_n.trans (hn_le_8τ.trans (le_mul_of_one_le_right (by positivity) h1_le_ratio))

private lemma minWeightVarianceScale_powerLaw_le {n : ℕ} {τ α : ℝ} (hα : 0 < α)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) :
    (minWeightVarianceScale n τ 256 (powerLawCDF α) (powerLawCDF α)).toReal ≤
      256 * 512 ^ (2 / α) * τ := by
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  by_cases hτ8 : τ < (n : ℝ) / 8
  · have hs_eq : minWeightLowerQuantile n τ (powerLawCDF α) =
        ENNReal.ofReal ((τ / (64 * (n : ℝ))) ^ (2 / α)) :=
      minWeightLowerQuantile_powerLawCDF hα hτ1 hτn
    have ht_eq : minWeightUpperQuantile n τ (powerLawCDF α) =
        ENNReal.ofReal ((8 * τ / (n : ℝ)) ^ (2 / α)) :=
      minWeightUpperQuantile_powerLawCDF hα hτ1 hτ8
    have hnum : ENNReal.ofReal 256 * ENNReal.ofReal τ *
          ENNReal.ofReal ((8 * τ / (n : ℝ)) ^ (2 / α)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    have hden : ENNReal.ofReal ((τ / (64 * (n : ℝ))) ^ (2 / α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have h1 : minWeightVarianceScale n τ 256 (powerLawCDF α) (powerLawCDF α) ≤
        ENNReal.ofReal 256 * ENNReal.ofReal τ * ENNReal.ofReal ((8 * τ / (n : ℝ)) ^ (2 / α)) /
          ENNReal.ofReal ((τ / (64 * (n : ℝ))) ^ (2 / α)) := by
      rw [minWeightVarianceScale_def, hs_eq, ht_eq]
      exact min_le_right _ _
    have h2 := ENNReal.toReal_mono (ENNReal.div_ne_top hnum hden) h1
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
    refine h2.trans_eq ?_
    rw [mul_div_assoc, ← Real.div_rpow (by positivity) (by positivity),
      show (8 * τ / (n : ℝ)) / (τ / (64 * (n : ℝ))) = 512 by
        field_simp [hn_pos.ne', (zero_lt_one.trans_le hτ1).ne']; norm_num]
    ring
  · push Not at hτ8
    have h1 : (minWeightVarianceScale n τ 256 (powerLawCDF α) (powerLawCDF α)).toReal ≤
        (n : ℝ) := by
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
        (minWeightVarianceScale_le_nat n τ 256 (powerLawCDF α) (powerLawCDF α))
    have h512 : (1 : ℝ) ≤ 512 ^ (2 / α) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (n : ℝ) ≤ 256 * 512 ^ (2 / α) * τ := by nlinarith
    exact h1.trans h2

/-- Variance bound `Var[M_n(τ)] ≤ D₄ * τ` and `L²` deviation ratio
`E[(M_n(τ) / E[M_n(τ)] - 1)^2] ≤ D₅ * (n^(4/α) / τ^(4/α + 1))` for power-law edge weights
`F(x) = x^α` on `[0, 1]`. -/
theorem powerLaw_variance_and_l2 {α : ℝ} (hα : 0 < α) :
    let D₄ : ℝ := 62 * (256 * 512 ^ (2 / α))
    let D₁ : ℝ := (1 / 32 : ℝ) * (1 / 64 : ℝ) ^ (2 / α)
    let D₅ : ℝ := D₄ / D₁ ^ 2
    0 < D₄ ∧ 0 < D₅ ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} {τ : ℝ}, 1 ≤ τ → τ ≤ (n : ℝ) → (Real.log (n : ℝ)) ^ 6 ≤ τ →
        ∀ {w : Fin n × Fin n → Ω → ℝ}, (∀ e, Measurable (w e)) →
        iIndepFun w P →
        HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P →
        Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P] ≤ D₄ * τ) ∧
    (∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {τ : ℝ}, 1 ≤ τ → τ ≤ (n : ℝ) → (Real.log (n : ℝ)) ^ 6 ≤ τ →
        ∀ {w : Fin n × Fin n → Ω → ℝ}, (∀ e, Measurable (w e)) →
        iIndepFun w P →
        HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) w P →
        let M_n : Ω → ℝ := fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)
        ∫ ω, (M_n ω / (∫ ω', M_n ω' ∂P) - 1) ^ 2 ∂P ≤
          D₅ * ((n : ℝ) ^ (4 / α) / τ ^ (4 / α + 1))) := by
  intro D₄ D₁ D₅
  have hD₄_pos : 0 < D₄ := by positivity
  have hD₁_pos : 0 < D₁ := by positivity
  have hD₅_pos : 0 < D₅ := div_pos hD₄_pos (sq_pos_of_pos hD₁_pos)
  refine ⟨hD₄_pos, hD₅_pos, ?_, ?_⟩
  · intro Ω _ P _ n τ hτ1 hτn hlog w hw_meas hw_indep hbounds
    have hw_mem : ∀ e, MemLp (w e) 2 P := fun e ↦
      (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).1
    have hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ (1 : ℝ) := fun e ↦
      (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).2
    have hvar :=
      minWeightPlanarMatching_variance_le hτ1 hτn hlog hw_meas hw_indep hw_mem hM₂ hbounds
    have hmax1 : max 1 (1 : ℝ) = 1 := max_self 1
    have hD_eq : max 1 (2 * max 4 (Real.sqrt (1 : ℝ)) / (1 / 32 : ℝ)) = 256 := by
      rw [Real.sqrt_one]; norm_num
    have hc_le := minWeightVarianceScale_powerLaw_le hα hτ1 hτn
    calc Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P]
        ≤ 62 * max 1 1 * (minWeightVarianceScale n τ
            (max 1 (2 * max 4 (Real.sqrt 1) / (1 / 32)))
            (powerLawCDF α) (powerLawCDF α)).toReal := hvar
      _ ≤ 62 * 1 * (256 * 512 ^ (2 / α) * τ) := by rw [hmax1, hD_eq]; gcongr
      _ = D₄ * τ := by dsimp only [D₄]; ring
  · obtain ⟨_, _, hexp_ev⟩ := powerLaw_expectation_bounds hα
    filter_upwards [hexp_ev, eventually_ge_atTop (1 : ℕ)] with n hexp_bd hn1
    intro Ω _ P _ τ hτ1 hτn hlog w hw_meas hw_indep hbounds M_n
    have hM_meas : Measurable M_n :=
      (measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas)
    have hE_ge := (hexp_bd hτ1 hτn hlog hw_meas hw_indep hbounds).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hμ_pos : 0 < ∫ ω', M_n ω' ∂P := lt_of_lt_of_le (by positivity) hE_ge
    have hrew : ∀ ω, (M_n ω / (∫ ω', M_n ω' ∂P) - 1) ^ 2 =
        (M_n ω - ∫ ω', M_n ω' ∂P) ^ 2 / (∫ ω', M_n ω' ∂P) ^ 2 := fun ω ↦ by
      field_simp [hμ_pos.ne']
    have hl2_eq : ∫ ω, (M_n ω / (∫ ω', M_n ω' ∂P) - 1) ^ 2 ∂P =
        Var[M_n; P] / (∫ ω', M_n ω' ∂P) ^ 2 := by
      simp_rw [hrew, integral_div, ProbabilityTheory.variance_eq_integral hM_meas.aemeasurable]
    have hvar_bd : Var[M_n; P] ≤ D₄ * τ := by
      have hw_mem : ∀ e, MemLp (w e) 2 P := fun e ↦
        (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).1
      have hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ (1 : ℝ) := fun e ↦
        (memLp_two_and_sq_le_one_of_powerLaw hw_meas hbounds e).2
      have hvar0 :=
        minWeightPlanarMatching_variance_le hτ1 hτn hlog hw_meas hw_indep hw_mem hM₂ hbounds
      have hmax1 : max 1 (1 : ℝ) = 1 := max_self 1
      have hD_eq : max 1 (2 * max 4 (Real.sqrt (1 : ℝ)) / (1 / 32 : ℝ)) = 256 := by
        rw [Real.sqrt_one]; norm_num
      have hc_le := minWeightVarianceScale_powerLaw_le hα hτ1 hτn
      calc Var[M_n; P]
          ≤ 62 * max 1 1 * (minWeightVarianceScale n τ
              (max 1 (2 * max 4 (Real.sqrt 1) / (1 / 32)))
              (powerLawCDF α) (powerLawCDF α)).toReal := hvar0
        _ ≤ 62 * 1 * (256 * 512 ^ (2 / α) * τ) := by rw [hmax1, hD_eq]; gcongr
        _ = D₄ * τ := by dsimp only [D₄]; ring
    have hE_sq_ge : D₁ ^ 2 * (τ ^ (4 / α + 2) / (n : ℝ) ^ (4 / α)) ≤
        (∫ ω', M_n ω' ∂P) ^ 2 := by
      have hsq : (D₁ * τ * (τ / (n : ℝ)) ^ (2 / α)) ^ 2 ≤ (∫ ω', M_n ω' ∂P) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hE_ge 2
      have halg : (D₁ * τ * (τ / (n : ℝ)) ^ (2 / α)) ^ 2 =
          D₁ ^ 2 * (τ ^ (4 / α + 2) / (n : ℝ) ^ (4 / α)) := by
        have hτ0 : 0 < τ := by linarith
        rw [mul_pow, mul_pow, Real.div_rpow hτ0.le hn_pos.le, div_pow,
          ← Real.rpow_natCast (τ ^ (2 / α)) 2, ← Real.rpow_natCast ((n : ℝ) ^ (2 / α)) 2,
          ← Real.rpow_mul hτ0.le, ← Real.rpow_mul hn_pos.le,
          show (2 / α) * (2 : ℕ) = 4 / α by ring,
          Real.rpow_add hτ0, Real.rpow_two]
        ring
      exact halg ▸ hsq
    have hden_pos : 0 < D₁ ^ 2 * (τ ^ (4 / α + 2) / (n : ℝ) ^ (4 / α)) := by positivity
    have hdiv_le : Var[M_n; P] / (∫ ω', M_n ω' ∂P) ^ 2 ≤
        (D₄ * τ) / (D₁ ^ 2 * (τ ^ (4 / α + 2) / (n : ℝ) ^ (4 / α))) :=
      div_le_div₀ (by positivity) hvar_bd hden_pos hE_sq_ge
    have hfinal : (D₄ * τ) / (D₁ ^ 2 * (τ ^ (4 / α + 2) / (n : ℝ) ^ (4 / α))) =
        D₅ * ((n : ℝ) ^ (4 / α) / τ ^ (4 / α + 1)) := by
      have hτ0 : 0 < τ := by linarith
      have hτ_split : τ ^ (4 / α + 2) = τ ^ (4 / α + 1) * τ := by
        rw [show (4 / α + 2 : ℝ) = (4 / α + 1) + 1 by ring, Real.rpow_add hτ0, Real.rpow_one]
      rw [hτ_split]
      dsimp only [D₅]
      field_simp [hD₁_pos.ne', hτ0.ne']
    exact hl2_eq.symm ▸ hdiv_le.trans_eq hfinal

/-- `L²` convergence of `M_n(τ_n)` for the power-law example when `τ_n ≥ n^θ` eventually with
`θ > 4 / (4 + α)`. -/
theorem tendsto_l2_powerLaw_minWeightPlanarMatching {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {α θ : ℝ} (hα : 0 < α) (hθ : 4 / (4 + α) < θ)
    {τ : ℕ → ℝ} (hτ_bounds : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ ≤ τ n ∧ τ n ≤ (n : ℝ))
    {w : ∀ n, Fin n × Fin n → Ω n → ℝ} (hw_meas : ∀ n e, Measurable (w n e))
    (hw_indep : ∀ n, iIndepFun (w n) (P n))
    (hbounds : ∀ n, HasWeightCdfBounds (powerLawCDF α) (powerLawCDF α) (w n) (P n)) :
    Tendsto
      (fun n ↦
        let M_n : Ω n → ℝ := fun ω ↦ minWeightPlanarMatching n (τ n) (fun e ↦ w n e ω)
        ∫ ω, (M_n ω / (∫ ω', M_n ω' ∂(P n)) - 1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := lt_trans (div_pos (by norm_num) (by linarith)) hθ
  have hlog_o : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (6 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ θ :=
    (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hθ_pos).comp_tendsto tendsto_natCast_atTop_atTop
  have hlog_ev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ θ := by
    filter_upwards [hlog_o.eventuallyLE, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnorm1 : ‖(Real.log (n : ℝ)) ^ (6 : ℝ)‖ = (Real.log (n : ℝ)) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hnorm2 : ‖(n : ℝ) ^ θ‖ = (n : ℝ) ^ θ :=
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)
    rw [hnorm1, hnorm2] at hn
    exact hn
  obtain ⟨_, hD₅_pos, _, hl2_ev⟩ := powerLaw_variance_and_l2.{0, _} hα
  have h_exp_neg : 0 < θ * (4 / α + 1) - 4 / α := by
    have hmul : 4 < θ * (4 + α) := (div_lt_iff₀ (by linarith)).mp hθ
    have halg : (θ * (4 / α + 1) - 4 / α) * α = θ * (4 + α) - 4 := by
      field_simp [hα.ne']
    have hpos : 0 < (θ * (4 / α + 1) - 4 / α) * α := by linarith
    exact pos_of_mul_pos_left hpos hα.le
  have htend_rhs :
      Tendsto (fun n : ℕ ↦
        (62 * (256 * 512 ^ (2 / α)) / ((1 / 32 : ℝ) * (1 / 64 : ℝ) ^ (2 / α)) ^ 2) *
          (n : ℝ) ^ (-(θ * (4 / α + 1) - 4 / α))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(θ * (4 / α + 1) - 4 / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h_exp_neg).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h1.const_mul _
  have hupper : ∀ᶠ n : ℕ in atTop,
      (let M_n : Ω n → ℝ := fun ω ↦ minWeightPlanarMatching n (τ n) (fun e ↦ w n e ω)
      ∫ ω, (M_n ω / (∫ ω', M_n ω' ∂(P n)) - 1) ^ 2 ∂(P n)) ≤
        (62 * (256 * 512 ^ (2 / α)) / ((1 / 32 : ℝ) * (1 / 64 : ℝ) ^ (2 / α)) ^ 2) *
          (n : ℝ) ^ (-(θ * (4 / α + 1) - 4 / α)) := by
    filter_upwards [hl2_ev, hτ_bounds, hlog_ev, eventually_ge_atTop (1 : ℕ)]
      with n hbd ⟨hnθ, hτn⟩ hlog hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1nθ : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hn1) hθ_pos.le
    have hτ1 : 1 ≤ τ n := h1nθ.trans hnθ
    have hlogτ : (Real.log (n : ℝ)) ^ 6 ≤ τ n := hlog.trans hnθ
    have hl2 := hbd hτ1 hτn hlogτ (hw_meas n) (hw_indep n) (hbounds n)
    have hpow_le : (n : ℝ) ^ (4 / α) / (τ n) ^ (4 / α + 1) ≤
        (n : ℝ) ^ (-(θ * (4 / α + 1) - 4 / α)) := by
      have hden_le : ((n : ℝ) ^ θ) ^ (4 / α + 1) ≤ (τ n) ^ (4 / α + 1) :=
        Real.rpow_le_rpow (by positivity) hnθ (by positivity)
      have hden_eq : ((n : ℝ) ^ θ) ^ (4 / α + 1) = (n : ℝ) ^ (θ * (4 / α + 1)) := by
        rw [← Real.rpow_mul hn_pos.le]
      calc (n : ℝ) ^ (4 / α) / (τ n) ^ (4 / α + 1)
          ≤ (n : ℝ) ^ (4 / α) / (n : ℝ) ^ (θ * (4 / α + 1)) := by
            rw [← hden_eq]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = (n : ℝ) ^ (4 / α - θ * (4 / α + 1)) := by rw [← Real.rpow_sub hn_pos]
        _ = (n : ℝ) ^ (-(θ * (4 / α + 1) - 4 / α)) := by ring_nf
    exact hl2.trans (mul_le_mul_of_nonneg_left hpow_le hD₅_pos.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hupper

end PowerLawExample

end Papers.arxiv_2504_06999
