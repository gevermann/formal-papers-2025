module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Supercritical Moving-Trap Regime for Sisyphus Random Walks

This module formalizes the supercritical logarithmic trap regime `a > 1 / log (1 / q)` for both
the discrete Sisyphus random walk and the unfloored continuous-delay recurrence in
`arXiv:2503.08171v1`, under standard Lean axioms. It also supplies a general existence theorem
`exists_unflooredDelaySol_of_pos` for positive antitone solutions of `IsUnflooredDelaySol q a b`
for any `a > 0`.

When the logarithmic trap amplitude exceeds the critical coefficient `hodCritCoeff q`, the
absorption weights `q ^ xT t` are summable, so the survival probability remains bounded away from
zero and converges to a strictly positive limit `S_inf > 0`. Consequently, `t ^ β * S t → ∞` for
every `β > 0`, demonstrating that the critical power-law exponent is not universal across `a`.

## Main declarations

* `rpow_hodTrapProfile_mul_one_sub`: algebraic evaluation of `q ^ (a * log t + b) * (1 - q)` as
  `hodBeta q b * t ^ (-(a * log (1 / q)))`.
* `tendsto_survivalProb_pos_of_summable`: strictly positive limiting survival whenever `q ^ xT t`
  is summable and `q < 1`.
* `tendsto_survivalProb_supercritical`: positive limiting survival for `logFloorTrap a b` when
  `hodCritCoeff q < a`.
* `tendsto_rpow_mul_survivalProb_supercritical`,
  `not_tendsto_rpow_mul_survivalProb_supercritical`: divergence of `t ^ β * survivalProb` for
  every `β > 0` in the supercritical regime.
* `exists_unflooredDelaySol_of_pos`, `exists_unflooredDelaySol_supercritical`: existence of
  positive antitone solutions to `IsUnflooredDelaySol q a b` for all `a > 0`, with convergence to
  a positive limit `S_inf > 0` when `hodCritCoeff q < a`.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` (supercritical `a > 1 / log (1 / q)` counterexample to
  `a`-universality): `tendsto_survivalProb_supercritical`,
  `not_tendsto_rpow_mul_survivalProb_supercritical`, `exists_unflooredDelaySol_supercritical`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter Topology

/-! ### Exact power evaluation and discrete supercritical survival -/

/-- Exact evaluation of `q ^ (a * log t + b) * (1 - q)` for `0 < q` and `0 < t`. -/
theorem rpow_hodTrapProfile_mul_one_sub {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (q : ℝ) ^ (a * Real.log t + b) * (1 - (q : ℝ)) =
      hodBeta (q : ℝ) b * t ^ (-(a * Real.log (1 / (q : ℝ)))) := by
  have hlog_inv : Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by rw [one_div, Real.log_inv]
  rw [Real.rpow_add hq0, Real.rpow_def_of_pos hq0, hlog_inv, Real.rpow_def_of_pos ht, hodBeta_def]
  have heq : Real.log (q : ℝ) * (a * Real.log t) = Real.log t * -(a * -Real.log (q : ℝ)) := by
    ring
  rw [heq]
  ring

/-- Any monotone positive trap trajectory `xT` whose absorption weights `q ^ xT t` are summable
yields a strictly positive limiting survival probability when `q < 1`. -/
theorem tendsto_survivalProb_pos_of_summable (q : unitInterval) (hq1 : (q : ℝ) < 1)
    (xT : ℕ → ℕ) (hm : Monotone xT) (hx0 : 0 < xT 0)
    (hsum : Summable (fun t : ℕ ↦ (q : ℝ) ^ xT t)) :
    ∃ S_inf : ℝ, 0 < S_inf ∧ Tendsto (survivalProb q xT) atTop (𝓝 S_inf) := by
  have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range n, (q : ℝ) ^ xT r) atTop
      (𝓝 (∑' r : ℕ, (q : ℝ) ^ xT r)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun r ↦ pow_nonneg q.2.1 (xT r))
      (∑' r : ℕ, (q : ℝ) ^ xT r)).mp hsum.hasSum
  have hdiff : Tendsto (fun n : ℕ ↦
      ∑' r : ℕ, (q : ℝ) ^ xT r - ∑ r ∈ Finset.range n, (q : ℝ) ^ xT r) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' r : ℕ, (q : ℝ) ^ xT r)).sub hlim_sum
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hdiff.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let u := N
  have htail : ∀ t : ℕ, ∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r ≤ 1 / 2 := by
    intro t
    by_cases hut : u + 2 ≤ t
    · have hsub : ∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r =
          ∑ r ∈ Finset.range (t + 1), (q : ℝ) ^ xT r -
            ∑ r ∈ Finset.range (u + 2), (q : ℝ) ^ xT r := by
        rw [← Finset.sum_Ico_eq_sub _ (by omega : u + 2 ≤ t + 1)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r
        simp [Finset.mem_Icc, Finset.mem_Ico]
      have hle_tsum : ∑ r ∈ Finset.range (t + 1), (q : ℝ) ^ xT r ≤
          ∑' r : ℕ, (q : ℝ) ^ xT r :=
        hsum.sum_le_tsum (Finset.range (t + 1)) fun r _ ↦ pow_nonneg q.2.1 (xT r)
      have hN_u2 := hN (u + 2) (by omega)
      linarith
    · have hemp : Finset.Icc (u + 2) t = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      norm_num
  have hSu_pos : 0 < survivalProb q xT u :=
    survivalProb_pos q xT u hq1 fun s _ ↦ hx0.trans_le (hm (Nat.zero_le s))
  let c : ℝ := (1 - (q : ℝ)) * survivalProb q xT u * (1 / 2)
  have hc_pos : 0 < c := mul_pos (mul_pos (sub_pos.mpr hq1) hSu_pos) (by norm_num)
  have hc_le : ∀ t : ℕ, c ≤ survivalProb q xT t := fun t ↦ by
    have hlb := markov_restart_survival_lower_bound q xT hm hx0 u t
    have hq_surv : 0 ≤ (1 - (q : ℝ)) * survivalProb q xT u :=
      mul_nonneg (sub_pos.mpr hq1).le (survivalProb_nonneg q xT u)
    have h12 : (1 / 2 : ℝ) ≤ 1 - ∑ r ∈ Finset.Icc (u + 2) t, (q : ℝ) ^ xT r := by
      linarith [htail t]
    exact (mul_le_mul_of_nonneg_left h12 hq_surv).trans hlb
  have hbdd : BddBelow (Set.range (survivalProb q xT)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact survivalProb_nonneg q xT t⟩
  refine ⟨⨅ t : ℕ, survivalProb q xT t, ?_, tendsto_atTop_ciInf (antitone_survivalProb q xT) hbdd⟩
  exact hc_pos.trans_le (le_ciInf hc_le)

/-- In the supercritical regime `hodCritCoeff q < a`, the survival probability for
`logFloorTrap a b` converges to a strictly positive limit `S_inf > 0`. -/
theorem tendsto_survivalProb_supercritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : hodCritCoeff (q : ℝ) < a) (b : ℝ) :
    ∃ S_inf : ℝ, 0 < S_inf ∧ Tendsto (survivalProb q (logFloorTrap a b)) atTop (𝓝 S_inf) := by
  have ha_pos : 0 < a := (hodCritCoeff_pos hq0 hq1).trans ha
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hp : 1 < a * Real.log (1 / (q : ℝ)) := by
    rw [hodCritCoeff_def, div_lt_iff₀ hlogq] at ha
    exact ha
  let T₀ := logFloorThreshold a b
  let p := a * Real.log (1 / (q : ℝ))
  have hmaj : Summable (fun t : ℕ ↦ (q : ℝ) ^ (b - 1) * ((t : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left ((q : ℝ) ^ (b - 1))
  have hshift_maj : Summable (fun n : ℕ ↦ (q : ℝ) ^ (b - 1) * (((n + T₀ : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff T₀).mpr hmaj
  have hshift : Summable (fun n : ℕ ↦ (q : ℝ) ^ logFloorTrap a b (n + T₀)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ pow_nonneg q.2.1 _) (fun n ↦ ?_) hshift_maj
    have hn_ge : T₀ ≤ n + T₀ := Nat.le_add_left T₀ n
    have hn_pos : (0 : ℝ) < ((n + T₀ : ℕ) : ℝ) := by
      have := two_le_logFloorThreshold a b
      exact_mod_cast (by omega : 0 < n + T₀)
    have hbd := (logFloorTrap_bounds ha_pos hn_ge).1
    have hle_rpow : (q : ℝ) ^ logFloorTrap a b (n + T₀) ≤
        (q : ℝ) ^ (a * Real.log ((n + T₀ : ℕ) : ℝ) + b - 1) := by
      rw [← Real.rpow_natCast (q : ℝ) (logFloorTrap a b (n + T₀))]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hbd.le
    have hid : (q : ℝ) ^ (a * Real.log ((n + T₀ : ℕ) : ℝ) + b - 1) =
        (q : ℝ) ^ (b - 1) * (((n + T₀ : ℕ) : ℝ) ^ p)⁻¹ := by
      have hlog_inv : Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by rw [one_div, Real.log_inv]
      rw [show a * Real.log ((n + T₀ : ℕ) : ℝ) + b - 1 =
          a * Real.log ((n + T₀ : ℕ) : ℝ) + (b - 1) by ring,
        Real.rpow_add hq0, Real.rpow_def_of_pos hq0, ← Real.rpow_neg hn_pos.le,
        Real.rpow_def_of_pos hn_pos]
      have hexp : Real.log (q : ℝ) * (a * Real.log ((n + T₀ : ℕ) : ℝ)) =
          Real.log ((n + T₀ : ℕ) : ℝ) * -p := by
        dsimp only [p]; rw [hlog_inv]; ring
      rw [hexp, mul_comm]
    exact hle_rpow.trans_eq hid
  have hsum : Summable (fun t : ℕ ↦ (q : ℝ) ^ logFloorTrap a b t) :=
    (summable_nat_add_iff T₀).mp hshift
  exact tendsto_survivalProb_pos_of_summable q hq1 (logFloorTrap a b)
    (monotone_logFloorTrap ha_pos) (logFloorTrap_pos ha_pos 0) hsum

/-- Divergence of `t ^ β * survivalProb q (logFloorTrap a b) t` to `+∞` for every `β > 0` in the
supercritical regime `hodCritCoeff q < a`. -/
theorem tendsto_rpow_mul_survivalProb_supercritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : hodCritCoeff (q : ℝ) < a) (b : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * survivalProb q (logFloorTrap a b) t) atTop atTop := by
  obtain ⟨S_inf, hS_pos, hS_lim⟩ := tendsto_survivalProb_supercritical q hq0 hq1 ha b
  exact ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).atTop_mul_pos hS_pos hS_lim

/-- Failure of power-law decay with any positive exponent `β > 0` in the supercritical regime
`hodCritCoeff q < a`. -/
theorem not_tendsto_rpow_mul_survivalProb_supercritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : hodCritCoeff (q : ℝ) < a) (b : ℝ) {β : ℝ} (hβ : 0 < β)
    (α : ℝ) :
    ¬ Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * survivalProb q (logFloorTrap a b) t) atTop (𝓝 α) :=
  not_tendsto_nhds_of_tendsto_atTop
    (tendsto_rpow_mul_survivalProb_supercritical q hq0 hq1 ha b hβ) α

/-! ### General positive-slope and supercritical unfloored continuous-delay solutions -/

private lemma choose_gen_delay_threshold (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
      1 ≤ a * Real.log ((t : ℝ) + 1) + b ∧
        (t : ℝ) / 2 + 1 ≤ (t : ℝ) - (a * Real.log ((t : ℝ) + 1) + b) ∧
        2 * hodBeta (q : ℝ) b * ((t : ℝ) + 1) ^ (-(a * Real.log (1 / (q : ℝ)))) ≤ 1 / 2 ∧
        (a * Real.log ((t : ℝ) + 1) + b + 1) *
          (2 * hodBeta (q : ℝ) b * ((t : ℝ) / 2) ^ (-(a * Real.log (1 / (q : ℝ))))) ≤ 1 / 4 := by
  let β := hodBeta (q : ℝ) b
  let p := a * Real.log (1 / (q : ℝ))
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hp : 0 < p := mul_pos ha hlogq
  have hlog_atTop : Tendsto (fun t : ℕ ↦ a * Real.log ((t : ℝ) + 1) + b) atTop atTop := by
    have hnat : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((Real.tendsto_log_atTop.comp hnat).const_mul_atTop ha).atTop_add tendsto_const_nhds
  have hlog_div : Tendsto (fun t : ℕ ↦ (a * Real.log ((t : ℝ) + 1) + b + 1) / (t : ℝ))
      atTop (𝓝 0) := by
    have hinv : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) := fun c ↦ by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
    have hbound : Tendsto (fun x : ℝ ↦ a * (Real.log x / x) + (a * Real.log 2 + b + 1) / x)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul tendsto_log_div_id).add (hinv _)
    have h1 : Tendsto (fun x : ℝ ↦ (a * Real.log (x + 1) + b + 1) / x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hinv (b + 1)) hbound ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.log_nonneg (by linarith : 1 ≤ x + 1)]) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hle := Real.log_le_log (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ 2 * x)
        rw [Real.log_mul two_ne_zero (by linarith)] at hle
        have hdiv := div_le_div_of_nonneg_right
          (show a * Real.log (x + 1) + b + 1 ≤ a * Real.log x + (a * Real.log 2 + b + 1) by
            nlinarith) (by linarith : 0 ≤ x)
        simpa only [add_div, mul_div_assoc] using hdiv
    exact h1.comp tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun t : ℕ ↦ 2 * β * ((t : ℝ) / 2) ^ (-p)) atTop (𝓝 0) := by
    have hdiv2 : Tendsto (fun t : ℕ ↦ (t : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-p)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (x ^ p)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.rpow_neg (by linarith)]
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := 2 * β)).mul (hpow.comp hdiv2)
  have hprod_zero : Tendsto (fun t : ℕ ↦
      (a * Real.log ((t : ℝ) + 1) + b + 1) * (2 * β * ((t : ℝ) / 2) ^ (-p))) atTop (𝓝 0) := by
    have hlog_p : Tendsto (fun x : ℝ ↦ Real.log x / x ^ p) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
    have hxp : Tendsto (fun x : ℝ ↦ (x ^ p)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp)
    let C₀ : ℝ := a * Real.log 2 + b + 1
    let C₁ : ℝ := 2 * β * (2 : ℝ) ^ p
    have hC₁ : 0 ≤ C₁ := by positivity
    have hmaj : Tendsto (fun x : ℝ ↦ C₁ * (a * (Real.log x / x ^ p) + C₀ / x ^ p))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ ↦ C₀ / x ^ p) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := C₀)).mul hxp
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := C₁)).mul ((tendsto_const_nhds.mul hlog_p).add h2)
    have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hreal : Tendsto (fun x : ℝ ↦
        (a * Real.log (x + 1) + b + 1) * (2 * β * (x / 2) ^ (-p))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hmaj ?_ ?_
      · filter_upwards [eventually_ge_atTop (Real.exp (|b| / a + 1) + 1)] with x hx
        have hx1 : 1 < x + 1 := by linarith [Real.exp_pos (|b| / a + 1)]
        have hlog_lo : |b| / a + 1 ≤ Real.log (x + 1) := by
          rw [← Real.log_exp (|b| / a + 1)]
          exact Real.log_le_log (Real.exp_pos _) (by linarith)
        have hpos1 : 0 ≤ a * Real.log (x + 1) + b + 1 := by
          have : |b| ≤ a * Real.log (x + 1) := by
            have := (div_le_iff₀' ha).mp (by linarith : |b| / a ≤ Real.log (x + 1))
            linarith
          linarith [neg_le_abs b]
        have hx0 : 0 < x := by linarith
        exact mul_nonneg hpos1 (by positivity)
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        have hle : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
          rw [← Real.log_mul two_ne_zero hx0.ne']
          exact Real.log_le_log (by positivity) (by linarith)
        have hpow_eq : 2 * β * (x / 2) ^ (-p) = C₁ * (x ^ p)⁻¹ := by
          dsimp only [C₁]
          rw [Real.rpow_neg (by positivity), Real.div_rpow hx0.le zero_le_two, inv_div]
          ring
        rw [hpow_eq]
        have heq_maj : C₁ * (a * (Real.log x / x ^ p) + C₀ / x ^ p) =
            (a * Real.log x + C₀) * (C₁ * (x ^ p)⁻¹) := by
          dsimp only [C₀]; ring
        rw [heq_maj]
        refine mul_le_mul_of_nonneg_right (by dsimp only [C₀]; nlinarith) (by positivity)
    exact hreal.comp tendsto_natCast_atTop_atTop
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hlog_atTop.eventually_ge_atTop 1).and
    ((hlog_div.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      ((hrpow_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        ((hprod_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
          (eventually_ge_atTop 4)))))
  refine ⟨T₀, by have := (hT₀ T₀ le_rfl).2.2.2.2; omega, fun t ht ↦ ?_⟩
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := hT₀ t ht
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hquarter : a * Real.log ((t : ℝ) + 1) + b + 1 ≤ (t : ℝ) / 4 := by
    linarith [(div_le_iff₀ ht0).mp ht2]
  have hrpow_le : ((t : ℝ) + 1) ^ (-p) ≤ ((t : ℝ) / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have ht3' : 2 * β * ((t : ℝ) + 1) ^ (-p) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans ht3
  exact ⟨ht1, by linarith, ht3', ht4⟩

private noncomputable def genDelayStep (q : unitInterval) (a b : ℝ) (T₀ t : ℕ)
    (S : ℕ → ℝ) : ℝ :=
  if t + 1 ≤ T₀ then (1 - 1 / (4 * (T₀ : ℝ))) * S t
  else S t - (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) *
    linInterp S ((t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1)

private noncomputable def genDelayPrefix (q : unitInterval) (a b : ℝ) (T₀ : ℕ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun k ↦
    if k ≤ n then genDelayPrefix q a b T₀ n k
    else genDelayStep q a b T₀ n (genDelayPrefix q a b T₀ n)

private noncomputable def genDelayWitnessRec (q : unitInterval) (a b : ℝ) (T₀ n : ℕ) : ℝ :=
  genDelayPrefix q a b T₀ n n

private lemma genDelayPrefix_eq_of_le {q : unitInterval} {a b : ℝ} {T₀ k m n : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    genDelayPrefix q a b T₀ m k = genDelayPrefix q a b T₀ n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc]
    have ih' := ih (Nat.le_add_right m d)
    have hk_le : k ≤ m + d := hkm.trans (Nat.le_add_right m d)
    dsimp only [genDelayPrefix]
    split_ifs with h
    · exact ih'
    · exact absurd hk_le h

private lemma genDelayWitnessRec_succ {q : unitInterval} {a b : ℝ} {T₀ n : ℕ}
    (hu : ¬ n + 1 ≤ T₀ →
      (n : ℝ) + 1 - (a * Real.log ((n : ℝ) + 1) + b) - 1 ≤ (n : ℝ)) :
    genDelayWitnessRec q a b T₀ (n + 1) =
      genDelayStep q a b T₀ n (genDelayWitnessRec q a b T₀) := by
  dsimp only [genDelayWitnessRec, genDelayPrefix]
  split_ifs with h
  · omega
  · dsimp only [genDelayStep]
    split_ifs with hn
    · rfl
    · rw [linInterp_congr_le (S := genDelayPrefix q a b T₀ n)
        (T := genDelayWitnessRec q a b T₀) (hu hn)
        fun k hk ↦ (genDelayPrefix_eq_of_le le_rfl hk).symm]
      rfl

/-- Existence of a positive, antitone solution to `IsUnflooredDelaySol q a b` for any `a > 0`,
together with an explicit one-step lower bound above a threshold `T₀ ≥ 2`. -/
theorem exists_unflooredDelaySol_of_pos (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ (S : ℕ → ℝ) (T₀ : ℕ), 2 ≤ T₀ ∧ IsUnflooredDelaySol q a b S ∧
      ∀ t : ℕ, T₀ ≤ t →
        (1 - 2 * hodBeta (q : ℝ) b * ((t : ℝ) + 1) ^ (-(a * Real.log (1 / (q : ℝ))))) * S t ≤
          S (t + 1) := by
  obtain ⟨T₀, hT₀2, hT₀⟩ := choose_gen_delay_threshold q hq0 hq1 ha b
  let S := genDelayWitnessRec q a b T₀
  let β := hodBeta (q : ℝ) b
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  let p := a * Real.log (1 / (q : ℝ))
  have hp0 : 0 ≤ p := mul_nonneg ha.le (Real.log_pos ((one_lt_div hq0).mpr hq1)).le
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
  let stepCoeff : ℕ → ℝ := fun s ↦
    if s < T₀ then 1 / (4 * (T₀ : ℝ)) else 2 * β * ((s : ℝ) + 1) ^ (-p)
  have hstep_bounds : ∀ n : ℕ,
      (∀ k ≤ n, 0 < S k) ∧ (∀ k < n, S (k + 1) ≤ S k) ∧
      (∀ k < n, (1 - stepCoeff k) * S k ≤ S (k + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ (Nat.not_lt_zero k hk).elim,
        fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      obtain rfl := Nat.le_zero.mp hk
      simp [S, genDelayWitnessRec, genDelayPrefix]
    | succ n ih =>
      obtain ⟨ih_pos, ih_anti, ih_step⟩ := ih
      have hS_anti_n : ∀ i j, i ≤ j → j ≤ n → S j ≤ S i := fun i j hij hjn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
        induction m with
        | zero => simp
        | succ m ihm =>
          exact (ih_anti (i + m) (by omega)).trans (ihm (Nat.le_add_right i m) (by omega))
      have hSn1 : 0 < S (n + 1) ∧ S (n + 1) ≤ S n ∧ (1 - stepCoeff n) * S n ≤ S (n + 1) := by
        by_cases hnT : n + 1 ≤ T₀
        · have hrec : S (n + 1) = (1 - 1 / (4 * (T₀ : ℝ))) * S n := by
            rw [show S (n + 1) = genDelayWitnessRec q a b T₀ (n + 1) from rfl,
              genDelayWitnessRec_succ (fun h ↦ (h hnT).elim)]
            dsimp only [genDelayStep]; split_ifs; rfl
          have hc_hi : 1 / (4 * (T₀ : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
            linarith
          have hSn : 0 < S n := ih_pos n le_rfl
          have hstep_eq : stepCoeff n = 1 / (4 * (T₀ : ℝ)) := by
            dsimp only [stepCoeff]; split_ifs with h
            · rfl
            · omega
          rw [hrec, hstep_eq]
          exact ⟨mul_pos (by linarith) hSn,
            by nlinarith [show 0 ≤ 1 / (4 * (T₀ : ℝ)) by positivity], le_rfl⟩
        · have hn_ge : T₀ ≤ n := by omega
          obtain ⟨hx1, hu_lo, hbeta_le, hprod_le⟩ := hT₀ n hn_ge
          let u := (n : ℝ) + 1 - (a * Real.log ((n : ℝ) + 1) + b) - 1
          have hu_hi : u ≤ (n : ℝ) - 1 := by dsimp only [u]; linarith
          have hu_half : (n : ℝ) / 2 + 1 ≤ u := by dsimp only [u]; linarith
          have hu0 : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hrpow : (q : ℝ) ^ (a * Real.log ((n : ℝ) + 1) + b) * (1 - (q : ℝ)) =
              β * ((n : ℝ) + 1) ^ (-p) :=
            rpow_hodTrapProfile_mul_one_sub hq0 a b (by positivity)
          have hrec : S (n + 1) = S n - β * ((n : ℝ) + 1) ^ (-p) * linInterp S u := by
            rw [show S (n + 1) = genDelayWitnessRec q a b T₀ (n + 1) from rfl,
              genDelayWitnessRec_succ (fun _ ↦ by linarith), ← hrpow]
            dsimp only [genDelayStep]; split_ifs; rfl
          let k := ⌊u⌋.toNat
          have hnonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
          have hk_le_n : k ≤ n := by
            have := Int.floor_le_iff.mpr (by push_cast; linarith : u < ((n : ℤ) : ℝ) + 1)
            omega
          have hfl_eq : (⌊u⌋ : ℝ) = (k : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm
          have hk_ge_half : (n : ℝ) / 2 ≤ (k : ℝ) := by linarith [Int.sub_one_lt_floor u]
          have hn_sub_k : (n : ℝ) - (k : ℝ) ≤ a * Real.log ((n : ℝ) + 1) + b + 1 := by
            linarith [Int.sub_one_lt_floor u]
          have hlin_le_Sk : linInterp S u ≤ S k := by
            rcases eq_or_lt_of_le (show u ≤ (n : ℝ) by linarith) with hun | hlt
            · rw [hun, linInterp_nat, show k = n from by
                dsimp only [k]; rw [hun, Int.floor_natCast, Int.toNat_natCast]]
            · rw [linInterp_def]; split_ifs with hu0_le
              · exact absurd hu0_le (not_le.mpr (by linarith))
              · have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
                have hf1 : Int.fract u < 1 := Int.fract_lt_one u
                have hfl : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
                nlinarith [hS_anti_n k (k + 1) (Nat.le_succ _) (by omega)]
          have hlin_pos : 0 < linInterp S u := linInterp_pos_of_pos_le hu0 (by linarith) ih_pos
          have hSn_prod : (1 / 2 : ℝ) * S k ≤ S n := by
            have hratio : (∏ i ∈ Finset.Ico k n, (1 - stepCoeff i)) * S k ≤ S n := by
              refine prod_step_le_of_step_le hk_le_n (fun i hi ↦ ?_) fun i hi ↦
                ih_step i (Finset.mem_Ico.mp hi).2
              rw [Finset.mem_Ico] at hi; dsimp only [stepCoeff]; split_ifs with hs
              · have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
                rw [sub_nonneg, div_le_one (by positivity)]; linarith
              · linarith [(hT₀ i (by omega)).2.2.1]
            have hcoeff_bd : ∀ i ∈ Finset.Ico k n, 0 ≤ stepCoeff i ∧ stepCoeff i ≤ 1 := by
              intro i hi; rw [Finset.mem_Ico] at hi; dsimp only [stepCoeff]; split_ifs with hs
              · have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
                exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
              · exact ⟨mul_nonneg (mul_nonneg two_pos.le hβ.le) (by positivity),
                  (hT₀ i (by omega)).2.2.1.trans (by norm_num)⟩
            have hsum_bd : ∑ i ∈ Finset.Ico k n, stepCoeff i ≤ 1 / 2 := by
              have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by
                have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
                linarith
              have hsplit : ∑ i ∈ Finset.Ico k n, stepCoeff i ≤
                  (∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ)))) +
                    ∑ _i ∈ (Finset.Ico k n).filter (¬ · < T₀), (2 * β * ((n : ℝ) / 2) ^ (-p)) := by
                rw [show ∑ i ∈ Finset.Ico k n, stepCoeff i =
                    (∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ)))) +
                      ∑ i ∈ (Finset.Ico k n).filter (¬ · < T₀),
                        (2 * β * ((i : ℝ) + 1) ^ (-p)) from by
                    simp only [stepCoeff, Finset.sum_ite]]
                refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
                have hik : (k : ℝ) ≤ (i : ℝ) := by
                  exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (neg_nonpos.mpr hp0))
                  (mul_nonneg two_pos.le hβ.le)
              have hpart1 :
                  ∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ))) ≤ 1 / 4 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : (((Finset.Ico k n).filter (· < T₀)).card : ℝ) ≤ (T₀ : ℝ) := by
                  exact_mod_cast ((Finset.card_le_card fun i hi ↦ Finset.mem_range.mpr
                    (Finset.mem_filter.mp hi).2).trans_eq (Finset.card_range T₀))
                exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
                  (by field_simp [hT₀_pos.ne'])
              have hpart2 : ∑ _i ∈ (Finset.Ico k n).filter (¬ · < T₀),
                  (2 * β * ((n : ℝ) / 2) ^ (-p)) ≤ 1 / 4 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard :
                    (((Finset.Ico k n).filter (¬ · < T₀)).card : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
                  have h1 :
                      (((Finset.Ico k n).filter (¬ · < T₀)).card : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
                    exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]))
                  rwa [Nat.cast_sub hk_le_n] at h1
                exact (mul_le_mul_of_nonneg_right (hcard.trans hn_sub_k)
                  (mul_nonneg (mul_nonneg two_pos.le hβ.le) (by positivity))).trans hprod_le
              linarith
            have hprod_ge := (prod_one_sub_ge_one_sub_sum hk_le_n hcoeff_bd).1
            nlinarith [mul_le_mul_of_nonneg_right hprod_ge (ih_pos k hk_le_n).le]
          have hstep_eq : stepCoeff n = 2 * β * ((n : ℝ) + 1) ^ (-p) := by
            dsimp only [stepCoeff]; split_ifs with h
            · exact absurd h (by omega)
            · rfl
          have hSn : 0 < S n := ih_pos n le_rfl
          have hSk_le : S k ≤ 2 * S n := by linarith
          have hbound_lin : (β * ((n : ℝ) + 1) ^ (-p)) * linInterp S u ≤
              (2 * β * ((n : ℝ) + 1) ^ (-p)) * S n :=
            (mul_le_mul_of_nonneg_left (hlin_le_Sk.trans hSk_le)
              (mul_nonneg hβ.le (by positivity))).trans_eq (by ring)
          have hge_step : (1 - stepCoeff n) * S n ≤ S (n + 1) := by rw [hstep_eq, hrec]; linarith
          refine ⟨by linarith [mul_pos (by linarith : 0 < 1 - 2 * β * ((n : ℝ) + 1) ^ (-p)) hSn],
            ?_, hge_step⟩
          have hterm : 0 ≤ β * ((n : ℝ) + 1) ^ (-p) * linInterp S u :=
            mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (by positivity) _)) hlin_pos.le
          rw [hrec]
          linarith
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)) with hlt | rfl
        · exact ih_pos k (Nat.lt_succ_iff.mp hlt)
        · exact hSn1.1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ih_anti k hlt
        · exact hSn1.2.1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ih_step k hlt
        · exact hSn1.2.2
  have hS0 : S 0 = 1 := rfl
  refine ⟨S, T₀, hT₀2, ⟨hS0, fun t ↦ (hstep_bounds t).1 t le_rfl,
    antitone_nat_of_succ_le fun n ↦ (hstep_bounds (n + 1)).2.1 n (Nat.lt_succ_self n), ?_⟩,
    fun t ht ↦ ?_⟩
  · rw [eventually_atTop]
    refine ⟨T₀, fun t ht ↦ ?_⟩
    change genDelayWitnessRec q a b T₀ (t + 1) = _
    rw [genDelayWitnessRec_succ (fun _ ↦ by linarith [(hT₀ t ht).1])]
    dsimp only [genDelayStep]
    split_ifs with hle
    · omega
    · rfl
  · have h := (hstep_bounds (t + 1)).2.2 t (Nat.lt_succ_self t)
    dsimp only [stepCoeff] at h
    split_ifs at h with hlt
    · omega
    · exact h

/-- In the supercritical regime `hodCritCoeff q < a`, there exists a solution `S` of the
unfloored continuous-delay recurrence `IsUnflooredDelaySol q a b S` converging to a strictly
positive limit `S_inf > 0`, so `t ^ β * S t → ∞` for every `β > 0`. -/
theorem exists_unflooredDelaySol_supercritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha : hodCritCoeff (q : ℝ) < a) (b : ℝ) :
    ∃ (S : ℕ → ℝ) (S_inf : ℝ), IsUnflooredDelaySol q a b S ∧ 0 < S_inf ∧
      Tendsto S atTop (𝓝 S_inf) ∧
      ∀ {β : ℝ}, 0 < β → Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * S t) atTop atTop := by
  have ha_pos : 0 < a := (hodCritCoeff_pos hq0 hq1).trans ha
  obtain ⟨S, T₀, _, hsol, hstep⟩ := exists_unflooredDelaySol_of_pos q hq0 hq1 ha_pos b
  let β0 := hodBeta (q : ℝ) b
  let p := a * Real.log (1 / (q : ℝ))
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hp : 1 < p := by
    rw [hodCritCoeff_def, div_lt_iff₀ hlogq] at ha
    exact ha
  let c : ℕ → ℝ := fun t ↦ 2 * β0 * ((t : ℝ) + 1) ^ (-p)
  have hsum : Summable c := by
    refine ((Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective).mul_left
      (2 * β0) |>.congr fun t ↦ ?_
    dsimp only [c, Function.comp_def]
    rw [Real.rpow_neg (by positivity)]
    push_cast
    rfl
  have hc_nonneg : ∀ t : ℕ, 0 ≤ c t := fun t ↦ by
    dsimp only [c]
    exact mul_nonneg (mul_nonneg two_pos.le (hodBeta_pos hq0 hq1).le) (by positivity)
  have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n, c s) atTop (𝓝 (∑' s : ℕ, c s)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hc_nonneg _).mp hsum.hasSum
  have hdiff : Tendsto (fun n : ℕ ↦ ∑' s : ℕ, c s - ∑ s ∈ Finset.range n, c s) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' s : ℕ, c s)).sub hlim_sum
  have hc_zero : Tendsto c atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hdiff.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2))).and ((hc_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_ge_atTop T₀)))
  have hST₁_pos : 0 < S T₁ := hsol.2.1 T₁
  have hbound : ∀ t : ℕ, (1 / 2 : ℝ) * S T₁ ≤ S t := by
    intro t
    by_cases ht : T₁ ≤ t
    · have hc_bd : ∀ i ∈ Finset.Ico T₁ t, 0 ≤ c i ∧ c i ≤ 1 := fun i hi ↦
        ⟨hc_nonneg i, ((hT₁ i (Finset.mem_Ico.mp hi).1).2.1).trans (by norm_num)⟩
      have hsum_le : ∑ i ∈ Finset.Ico T₁ t, c i ≤ 1 / 2 := by
        have h1 : ∑ i ∈ Finset.Ico T₁ t, c i =
            ∑ i ∈ Finset.range t, c i - ∑ i ∈ Finset.range T₁, c i := by
          rw [← Finset.sum_Ico_eq_sub _ ht]
        have h2 : ∑ i ∈ Finset.range t, c i ≤ ∑' i : ℕ, c i :=
          hsum.sum_le_tsum (Finset.range t) fun i _ ↦ hc_nonneg i
        linarith [(hT₁ T₁ le_rfl).1]
      have hprod_ge := (prod_one_sub_ge_one_sub_sum ht hc_bd).1
      have hstep_le : (∏ i ∈ Finset.Ico T₁ t, (1 - c i)) * S T₁ ≤ S t :=
        prod_step_le_of_step_le ht (fun i hi ↦ by linarith [(hc_bd i hi).2])
          fun i hi ↦ hstep i ((hT₁ T₁ le_rfl).2.2.trans (Finset.mem_Ico.mp hi).1)
      have h12 : (1 / 2 : ℝ) * S T₁ ≤ (1 - ∑ i ∈ Finset.Ico T₁ t, c i) * S T₁ :=
        mul_le_mul_of_nonneg_right (by linarith) hST₁_pos.le
      exact h12.trans ((mul_le_mul_of_nonneg_right hprod_ge hST₁_pos.le).trans hstep_le)
    · exact (by linarith : (1 / 2 : ℝ) * S T₁ ≤ S T₁).trans (hsol.2.2.1 (by omega))
  have hbdd : BddBelow (Set.range S) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hsol.2.1 t).le⟩
  have hlim : Tendsto S atTop (𝓝 (⨅ t : ℕ, S t)) := tendsto_atTop_ciInf hsol.2.2.1 hbdd
  have hinf_pos : 0 < ⨅ t : ℕ, S t :=
    (mul_pos (by norm_num) hST₁_pos).trans_le (le_ciInf hbound)
  exact ⟨S, ⨅ t : ℕ, S t, hsol, hinf_pos, hlim, fun {β} hβ ↦
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).atTop_mul_pos hinf_pos hlim⟩

end Papers.arxiv_2503_08171
