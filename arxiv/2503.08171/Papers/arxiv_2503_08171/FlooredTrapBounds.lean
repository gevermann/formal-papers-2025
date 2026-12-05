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
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds
public import Papers.arxiv_2503_08171.Recurrence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Floored Critical-Trap Harnack Bootstrap and Level-Set Decomposition

This module provides the quantitative infrastructure for analyzing the discrete Sisyphus walk with
the critical floored logarithmic trap `logFloorTrap (hodCritCoeff q) b` in `arXiv:2503.08171v1`,
under standard Lean axioms. It defines the shifted effective decay exponent `hodFlooredBeta`,
proves the Harnack bootstrap step bounds relating `survivalProb` to the stationary-step sum
`critStaySum`, and establishes the exact level-set decomposition `critLevel` / `critLevelTime`.

## Main declarations

* `hodFlooredBeta`, `hodFlooredBeta_pos`, `hodBeta_lt_hodFlooredBeta`: effective floored exponent
  and strict inequality `hodBeta q b < hodFlooredBeta q b`.
* `critDelta`, `critStaySum`, `critTrap_bootstrap_bounds`: discrete absorption step weights and
  sharp two-sided multiplicative step bounds with summable `O(log s / s^2)` remainder.
* `critLevel`, `critLevelTime`, `critTrap_eq_level_iff`, `critDelta_level_sum_abs_le`: exact
  level sets of `logFloorTrap (hodCritCoeff q) b` and constant-to-`O(q^k)` level sums.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` and Endnote `\bibitem{Noteflo}` (repaired discrete
  floored-trap bounds): `hodFlooredBeta`, `hodBeta_lt_hodFlooredBeta`,
  `critTrap_bootstrap_bounds`, `critDelta_level_sum_abs_le`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter Topology

/-! ### Effective floored exponent `hodFlooredBeta` -/

/-- Effective power-law decay exponent for the discrete Sisyphus walk with the floored critical
logarithmic trap `logFloorTrap (hodCritCoeff q) b`. -/
@[expose]
noncomputable def hodFlooredBeta (q b : ℝ) : ℝ :=
  hodBeta q b * ((1 - q) / (q * Real.log (1 / q)))

/-- Definitional expansion of `hodFlooredBeta`. -/
theorem hodFlooredBeta_def (q b : ℝ) :
    hodFlooredBeta q b = hodBeta q b * ((1 - q) / (q * Real.log (1 / q))) := rfl

/-- Strict positivity of `hodFlooredBeta q b` for `0 < q < 1`. -/
theorem hodFlooredBeta_pos {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < hodFlooredBeta q b := by
  rw [hodFlooredBeta_def]
  have hlog : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  exact mul_pos (hodBeta_pos hq0 hq1) (div_pos (sub_pos.mpr hq1) (mul_pos hq0 hlog))

/-- Strict exponent shift: `hodBeta q b < hodFlooredBeta q b` for every `0 < q < 1` and `b : ℝ`. -/
theorem hodBeta_lt_hodFlooredBeta {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    hodBeta q b < hodFlooredBeta q b := by
  rw [hodFlooredBeta_def]
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hlt : Real.log (1 / q) < 1 / q - 1 :=
    Real.log_lt_sub_one_of_pos (one_div_pos.mpr hq0) ((one_lt_div hq0).mpr hq1).ne'
  have hmul : q * Real.log (1 / q) < 1 - q := by
    have h1 := mul_lt_mul_of_pos_left hlt hq0
    rwa [mul_sub, mul_one_div_cancel hq0.ne', mul_one] at h1
  have hratio : 1 < (1 - q) / (q * Real.log (1 / q)) :=
    (one_lt_div (mul_pos hq0 hlog_pos)).mpr hmul
  simpa only [mul_one] using mul_lt_mul_of_pos_left hratio (hodBeta_pos hq0 hq1)

/-! ### Exponential step bounds via Markov-restart Harnack bootstrap -/

/-- One-step absorption weight `(1 - q) * q ^ (logFloorTrap (hodCritCoeff q) b s)`. -/
@[expose]
noncomputable def critDelta (q : unitInterval) (b : ℝ) (s : ℕ) : ℝ :=
  (1 - (q : ℝ)) * (q : ℝ) ^ (logFloorTrap (hodCritCoeff (q : ℝ)) b s)

/-- Definitional expansion of `critDelta`. -/
theorem critDelta_def (q : unitInterval) (b : ℝ) (s : ℕ) :
    critDelta q b s = (1 - (q : ℝ)) * (q : ℝ) ^ (logFloorTrap (hodCritCoeff (q : ℝ)) b s) := rfl

/-- Cumulative absorption weight over stationary trap steps in `Finset.Ioc u t`. -/
@[expose]
noncomputable def critStaySum (q : unitInterval) (b : ℝ) (u t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Ioc u t).filter
      (fun s ↦ logFloorTrap (hodCritCoeff (q : ℝ)) b s =
        logFloorTrap (hodCritCoeff (q : ℝ)) b (s - 1)),
    critDelta q b s

/-- Definitional expansion of `critStaySum`. -/
theorem critStaySum_def (q : unitInterval) (b : ℝ) (u t : ℕ) :
    critStaySum q b u t =
      ∑ s ∈ (Finset.Ioc u t).filter
          (fun s ↦ logFloorTrap (hodCritCoeff (q : ℝ)) b s =
            logFloorTrap (hodCritCoeff (q : ℝ)) b (s - 1)),
        critDelta q b s := rfl

private lemma exp_neg_add_sq_le_one_sub {u : ℝ} (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have hlog : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hquad : (1 - u)⁻¹ - 1 ≤ u + 2 * u ^ 2 := by
    have hid : (1 - u)⁻¹ - 1 - (u + 2 * u ^ 2) = -(u ^ 2 * (1 - 2 * u)) / (1 - u) := by
      field_simp [hpos.ne']; ring
    have hneg : -(u ^ 2 * (1 - 2 * u)) / (1 - u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg u) (by linarith)))
        hpos.le
    linarith
  have hle_log : -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by linarith
  exact (Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hpos)

/-- Two-sided `1 / s` bounds on the discrete absorption weight `critDelta q b s` above
`logFloorThreshold (hodCritCoeff q) b`. -/
lemma critDelta_bounds {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : ℝ) {s : ℕ} (hs : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ s) :
    hodBeta (q : ℝ) b / (s : ℝ) ≤ critDelta q b s ∧
      critDelta q b s ≤ hodBeta (q : ℝ) b / ((q : ℝ) * (s : ℝ)) := by
  have ha := hodCritCoeff_pos hq0 hq1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have := two_le_logFloorThreshold (hodCritCoeff (q : ℝ)) b
    exact_mod_cast (by omega : 0 < s)
  have hbd := logFloorTrap_bounds ha hs
  have hid : (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b) * (1 - (q : ℝ)) =
      hodBeta (q : ℝ) b / (s : ℝ) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 hs_pos
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hpow_lo : (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b) ≤
      (q : ℝ) ^ (logFloorTrap (hodCritCoeff (q : ℝ)) b s) := by
    rw [← Real.rpow_natCast (q : ℝ) (logFloorTrap (hodCritCoeff (q : ℝ)) b s)]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hbd.2
  have hpow_hi : (q : ℝ) ^ (logFloorTrap (hodCritCoeff (q : ℝ)) b s) ≤
      (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b - 1) := by
    rw [← Real.rpow_natCast (q : ℝ) (logFloorTrap (hodCritCoeff (q : ℝ)) b s)]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hbd.1.le
  have hid_hi : (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b - 1) * (1 - (q : ℝ)) =
      hodBeta (q : ℝ) b / ((q : ℝ) * (s : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_neg_one]
    calc (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b) * (q : ℝ)⁻¹ * (1 - (q : ℝ))
        = (q : ℝ)⁻¹ * ((q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log (s : ℝ) + b) *
            (1 - (q : ℝ))) := by ring
      _ = (q : ℝ)⁻¹ * (hodBeta (q : ℝ) b / (s : ℝ)) := by rw [hid]
      _ = hodBeta (q : ℝ) b / ((q : ℝ) * (s : ℝ)) := by field_simp [hq0.ne', hs_pos.ne']
  refine ⟨?_, ?_⟩
  · dsimp only [critDelta]
    linarith [mul_le_mul_of_nonneg_right hpow_lo h1q.le]
  · dsimp only [critDelta]
    linarith [mul_le_mul_of_nonneg_right hpow_hi h1q.le]

/-- Harnack-bootstrap two-sided exponential comparison between `survivalProb` at times `u ≤ t`
and `exp (-critStaySum q b u t)` up to summable `O(log s / s ^ 2)` error. -/
lemma critTrap_bootstrap_bounds {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    ∃ (T₂ : ℕ) (C₆ : ℝ),
      logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ T₂ ∧ 0 ≤ C₆ ∧
      ∀ ⦃u t : ℕ⦄, T₂ ≤ u → u ≤ t →
        Real.exp (-critStaySum q b u t -
            ∑ s ∈ Finset.Ioc u t, C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) *
          survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) u ≤
          survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t ∧
        survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t ≤
          Real.exp (-critStaySum q b u t) *
            survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) u := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let S := survivalProb q xT
  let β := hodBeta (q : ℝ) b
  have ha := hodCritCoeff_pos hq0 hq1
  have hβ := hodBeta_pos (b := b) hq0 hq1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hm : Monotone xT := monotone_logFloorTrap ha
  have hx0 : 0 < xT 0 := logFloorTrap_pos ha 0
  have hstep1 : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1 := logFloorTrap_step_le_one ha
  let K₀ : ℝ := 2 * β / ((q : ℝ) * (1 - (q : ℝ)))
  have hK₀ : 0 < K₀ := by positivity
  have hlog_div : Tendsto (fun t : ℕ ↦ (a * Real.log (t : ℝ) + b) / (t : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * (Real.log x / x) + b / x) atTop (𝓝 0) := by
      have hbx : Tendsto (fun x : ℝ ↦ b / x) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := b)).mul tendsto_inv_atTop_zero
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul tendsto_log_div_id).add hbx
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp [ht0]
  have hlog_atTop : Tendsto (fun t : ℕ ↦ a * Real.log (t : ℝ) + b) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha).atTop_add
      tendsto_const_nhds
  let L_coef : ℝ := max (2 * β / ((q : ℝ) * (1 - (q : ℝ)))) (2 * K₀)
  have hL_prod : Tendsto (fun t : ℕ ↦ (a * Real.log (t : ℝ) + b) * (L_coef / (t : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * L_coef * (Real.log x / x) + (b * L_coef) / x)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ ↦ (b * L_coef) / x) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := b * L_coef)).mul tendsto_inv_atTop_zero
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul tendsto_log_div_id).add h2
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp [ht0]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 * logFloorThreshold a b + 4)).and
      ((hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
        ((hlog_atTop.eventually_ge_atTop 4).and
          (hL_prod.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))))
  have hcoarse : ∀ r : ℕ, T₁ ≤ r → S (r - 1) - S r ≤ (K₀ / (r : ℝ)) * S (r - 1) := by
    intro r hr
    obtain ⟨hr_geo, hr_div, hr_ge4, hr_prod⟩ := hT₁ r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hT_r : logFloorThreshold a b ≤ r := by omega
    have hbd_r := logFloorTrap_bounds ha hT_r
    have hxTr_lt : (xT r : ℝ) < (r : ℝ) / 4 := by
      have hr_mul : a * Real.log (r : ℝ) + b < (r : ℝ) / 4 := by
        linarith [(div_lt_iff₀ hr_pos).mp hr_div]
      exact hbd_r.2.trans_lt hr_mul
    have hxTr_nat_lt : xT r < r := by
      have h1 : (xT r : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast h1
    have hxTr_ge3 : 3 ≤ xT r := by
      have h1 : (3 : ℝ) < (xT r : ℝ) := by linarith [hbd_r.1]
      exact_mod_cast h1.le
    let u := r - xT r - 1
    have hu_half : r / 2 ≤ u := by
      have h1 : (4 * (xT r : ℝ) : ℝ) ≤ (r : ℝ) := by linarith
      have h2 : 4 * xT r ≤ r := by exact_mod_cast h1
      omega
    have htail_sum : ∑ j ∈ Finset.Icc (u + 2) (r - 1), (q : ℝ) ^ (xT j) ≤ 1 / 2 := by
      have hterm : ∀ j ∈ Finset.Icc (u + 2) (r - 1),
          (q : ℝ) ^ (xT j) ≤ 2 * β / ((q : ℝ) * (1 - (q : ℝ)) * (r : ℝ)) := by
        intro j hj
        have hj_ge : u + 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_T : logFloorThreshold a b ≤ j := by omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := by
          have := two_le_logFloorThreshold a b
          exact_mod_cast (by omega : 0 < j)
        have hdel := (critDelta_bounds hq0 hq1 b hj_T).2
        have hqr : (r : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * j)
        have hq_eq : (q : ℝ) ^ (xT j) = critDelta q b j / (1 - (q : ℝ)) := by
          dsimp only [critDelta, xT, a]; field_simp [h1q.ne']
        rw [hq_eq]
        have hpos_c : 0 ≤ β * (q : ℝ) * (1 - (q : ℝ)) := by positivity
        calc critDelta q b j / (1 - (q : ℝ))
            ≤ (β / ((q : ℝ) * (j : ℝ))) / (1 - (q : ℝ)) :=
              div_le_div_of_nonneg_right hdel h1q.le
          _ ≤ 2 * β / ((q : ℝ) * (1 - (q : ℝ)) * (r : ℝ)) := by
              rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              calc β * ((q : ℝ) * (1 - (q : ℝ)) * (r : ℝ))
                  = (β * (q : ℝ) * (1 - (q : ℝ))) * (r : ℝ) := by ring
                _ ≤ (β * (q : ℝ) * (1 - (q : ℝ))) * (2 * (j : ℝ)) :=
                    mul_le_mul_of_nonneg_left hqr hpos_c
                _ = 2 * β * ((q : ℝ) * (j : ℝ) * (1 - (q : ℝ))) := by ring
      have hcard : ((Finset.Icc (u + 2) (r - 1)).card : ℝ) ≤ a * Real.log (r : ℝ) + b := by
        have hc : (Finset.Icc (u + 2) (r - 1)).card ≤ xT r := by
          rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr hc).trans hbd_r.2
      calc ∑ j ∈ Finset.Icc (u + 2) (r - 1), (q : ℝ) ^ (xT j)
          ≤ ∑ _j ∈ Finset.Icc (u + 2) (r - 1),
              (2 * β / ((q : ℝ) * (1 - (q : ℝ)) * (r : ℝ))) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (u + 2) (r - 1)).card : ℝ) *
              (2 * β / ((q : ℝ) * (1 - (q : ℝ)) * (r : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a * Real.log (r : ℝ) + b) * (L_coef / (r : ℝ)) := by
            refine mul_le_mul hcard ?_ (by positivity) (by linarith)
            rw [← div_div]
            exact div_le_div_of_nonneg_right (le_max_left _ _) hr_pos.le
        _ ≤ 1 / 2 := hr_prod
    have hlb := markov_restart_survival_lower_bound q xT hm hx0 u (r - 1)
    have hSu_bd : S u ≤ (2 / (1 - (q : ℝ))) * S (r - 1) := by
      have h1 : (1 - (q : ℝ)) * S u * (1 / 2) ≤ S (r - 1) := by
        have hpos_m : 0 ≤ (1 - (q : ℝ)) * S u := mul_nonneg h1q.le (survivalProb_nonneg q xT u)
        exact (mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ _) hpos_m).trans hlb
      rw [div_mul_eq_mul_div, le_div_iff₀' h1q]
      linarith
    have habs_eq := absorbedAt_piecewise q xT r hx0 hm hstep1 (by omega : 1 ≤ r)
    rw [absorbedAt_def, ite_eq_right (not_lt.mpr hxTr_nat_lt.le)] at habs_eq
    by_cases hjump : xT (r - 1) < xT r
    · rw [ite_eq_left hjump] at habs_eq
      rw [habs_eq]
      exact mul_nonneg (div_nonneg hK₀.le hr_pos.le) (survivalProb_nonneg q xT (r - 1))
    · rw [ite_eq_right hjump, ite_eq_right hxTr_nat_lt.ne'] at habs_eq
      rw [habs_eq]
      have hq_step : (q : ℝ) ^ (xT r) * (1 - (q : ℝ)) * S u ≤
          (2 * (q : ℝ) ^ (xT r)) * S (r - 1) := by
        have h1 := mul_le_mul_of_nonneg_left hSu_bd (mul_nonneg (pow_nonneg q.2.1 (xT r)) h1q.le)
        refine h1.trans_eq ?_
        field_simp [h1q.ne']
      have hdel_le := (critDelta_bounds hq0 hq1 b hT_r).2
      have h2q : 2 * (q : ℝ) ^ (xT r) ≤ K₀ / (r : ℝ) := by
        have hq_eq : (q : ℝ) ^ (xT r) = critDelta q b r / (1 - (q : ℝ)) := by
          dsimp only [critDelta, xT, a]; field_simp [h1q.ne']
        rw [hq_eq]
        calc 2 * (critDelta q b r / (1 - (q : ℝ)))
            ≤ 2 * ((β / ((q : ℝ) * (r : ℝ))) / (1 - (q : ℝ))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdel_le h1q.le) zero_le_two
          _ = K₀ / (r : ℝ) := by dsimp only [K₀]; field_simp [hq0.ne', h1q.ne', hr_pos.ne']
      exact hq_step.trans (mul_le_mul_of_nonneg_right h2q (survivalProb_nonneg q xT (r - 1)))
  have hlog_cast_atTop : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_t : Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_natCast_atTop_atTop
  let M_inv := max (2 * K₀) (2 * β / (q : ℝ))
  have hM_inv : 0 < M_inv := by positivity
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max (2 * T₁ + 4) (logFloorThreshold a b))).and
      ((hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
        ((hlog_cast_atTop.eventually_ge_atTop (max 1 (|b| / a))).and
          ((hL_prod.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
            (hinv_t.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hM_inv)))))))
  let C₆ : ℝ := (β / (q : ℝ)) * (8 * K₀ * a) + 8 * (β / (q : ℝ)) ^ 2
  have hC₆ : 0 ≤ C₆ := by positivity
  have hstep_all : ∀ s : ℕ, T₂ ≤ s →
      Real.exp (-critDelta q b s - C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S (s - 1) ≤ S s ∨
        xT s ≠ xT (s - 1) := by
    intro s hs
    by_cases hstay : xT s = xT (s - 1)
    · left
      obtain ⟨hs_geo, hs_div, hs_log, hs_prod, hs_inv⟩ := hT₂ s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hlog1 : 1 ≤ Real.log (s : ℝ) := (le_max_left 1 _).trans hs_log
      have hba : |b| ≤ a * Real.log (s : ℝ) := by
        have h1 : |b| / a ≤ Real.log (s : ℝ) := (le_max_right 1 _).trans hs_log
        exact (div_le_iff₀' ha).mp h1
      have haxb_pos : 0 ≤ a * Real.log (s : ℝ) + b := by linarith [neg_le_abs b]
      have haxb_le : a * Real.log (s : ℝ) + b ≤ 2 * a * Real.log (s : ℝ) := by
        linarith [le_abs_self b]
      have hT_s : logFloorThreshold a b ≤ s := (le_max_right _ _).trans hs_geo
      have hbd_s := logFloorTrap_bounds ha hT_s
      have hs_mul : a * Real.log (s : ℝ) + b < (s : ℝ) / 4 := by
        linarith [(div_lt_iff₀ hs_pos).mp hs_div]
      have h4x : 4 * xT s ≤ s := by
        exact_mod_cast (hbd_s.2.trans_lt hs_mul |> fun h ↦ by linarith : 4 * (xT s : ℝ) ≤ (s : ℝ))
      have hxTs_lt : xT s < s := by
        exact_mod_cast (by linarith [hbd_s.2.trans_lt hs_mul] : (xT s : ℝ) < (s : ℝ))
      have hs_sub : T₁ ≤ s - xT s - 1 := by
        have hT₁_s : 2 * T₁ + 4 ≤ s := (le_max_left _ _).trans hs_geo
        omega
      let c_arr : ℕ → ℝ := fun _ ↦ 2 * K₀ / (s : ℝ)
      have hK_half : 2 * K₀ / (s : ℝ) ≤ 1 / 2 := by
        have h1 : 1 / (s : ℝ) < (1 / 4) / M_inv := hs_inv
        have h2 : (1 / 4) / M_inv ≤ (1 / 4) / (2 * K₀) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_left _ _)
        have h3 : 1 / (s : ℝ) ≤ 1 / (8 * K₀) := h1.le.trans (h2.trans_eq (by ring))
        have h4 : 2 * K₀ / (s : ℝ) = (2 * K₀) * (1 / (s : ℝ)) := by ring
        rw [h4]
        calc (2 * K₀) * (1 / (s : ℝ)) ≤ (2 * K₀) * (1 / (8 * K₀)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 1 / 4 := by field_simp [hK₀.ne']; norm_num
          _ ≤ 1 / 2 := by norm_num
      have hprod_lo : (1 - (xT s : ℝ) * (2 * K₀ / (s : ℝ))) * S (s - xT s - 1) ≤ S (s - 1) := by
        have hkl : s - xT s - 1 ≤ s - 1 := by omega
        have hstep_c : ∀ i ∈ Finset.Ico (s - xT s - 1) (s - 1),
            (1 - c_arr i) * S i ≤ S (i + 1) := by
          intro i hi
          have hi1 : T₁ ≤ i + 1 := by
            have := (Finset.mem_Ico.mp hi).1
            omega
          have hi_ge_half : (s : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by
            have := (Finset.mem_Ico.mp hi).1
            exact_mod_cast (by omega : s ≤ 2 * (i + 1))
          have hci := hcoarse (i + 1) hi1
          rw [Nat.add_sub_cancel] at hci
          have hK_mono : K₀ / ((i + 1 : ℕ) : ℝ) ≤ 2 * K₀ / (s : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hs_pos]
            nlinarith
          have h1 : (1 - 2 * K₀ / (s : ℝ)) * S i ≤ (1 - K₀ / ((i + 1 : ℕ) : ℝ)) * S i :=
            mul_le_mul_of_nonneg_right (by linarith) (survivalProb_nonneg q xT i)
          exact h1.trans (by change (1 - K₀ / ((i + 1 : ℕ) : ℝ)) * S i ≤ _; linarith)
        have hprod1 := prod_step_le_of_step_le hkl
          (fun i _ ↦ show 0 ≤ 1 - 2 * K₀ / (s : ℝ) by linarith) hstep_c
        have hprod2 := (prod_one_sub_ge_one_sub_sum hkl
          (fun i _ ↦ ⟨show 0 ≤ 2 * K₀ / (s : ℝ) by positivity,
            show 2 * K₀ / (s : ℝ) ≤ 1 by linarith⟩)).1
        have hsum_eq : ∑ i ∈ Finset.Ico (s - xT s - 1) (s - 1), c_arr i =
            (xT s : ℝ) * (2 * K₀ / (s : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hcard_eq : (s - 1) - (s - xT s - 1) = xT s := by omega
          rw [hcard_eq]
        rw [hsum_eq] at hprod2
        exact (mul_le_mul_of_nonneg_right hprod2 (survivalProb_nonneg q xT _)).trans hprod1
      let ε := (a * Real.log (s : ℝ) + b) * (2 * K₀ / (s : ℝ))
      have hε0 : 0 ≤ ε := mul_nonneg haxb_pos (by positivity)
      have hε_half : ε ≤ 1 / 2 := by
        have hKL : 2 * K₀ ≤ L_coef := le_max_right _ _
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKL hs_pos.le)
          haxb_pos).trans hs_prod
      have hS_delay : S (s - xT s - 1) ≤ (1 + 2 * ε) * S (s - 1) := by
        have h1 : (1 - ε) * S (s - xT s - 1) ≤ (1 - (xT s : ℝ) * (2 * K₀ / (s : ℝ))) *
            S (s - xT s - 1) :=
          mul_le_mul_of_nonneg_right (by
            dsimp only [ε]
            linarith [mul_le_mul_of_nonneg_right hbd_s.2 (by positivity : 0 ≤ 2 * K₀ / (s : ℝ))])
            (survivalProb_nonneg q xT _)
        have h2 := h1.trans hprod_lo
        have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 2 * ε)
        have hquad : S (s - xT s - 1) ≤ (1 + 2 * ε) * ((1 - ε) * S (s - xT s - 1)) := by
          have hid : (1 + 2 * ε) * (1 - ε) = 1 + ε * (1 - 2 * ε) := by ring
          have hnonneg : 0 ≤ ε * (1 - 2 * ε) * S (s - xT s - 1) :=
            mul_nonneg (mul_nonneg hε0 (by linarith)) (survivalProb_nonneg q xT _)
          rw [← mul_assoc, hid]
          linarith
        exact hquad.trans h3
      have hrec := survivalProb_recurrence q xT s hx0 hm hstep1 (by omega : 1 ≤ s) hstay hxTs_lt
      let δ := critDelta q b s
      have hδ_pos : 0 ≤ δ := mul_nonneg h1q.le (pow_nonneg q.2.1 _)
      have hδ_hi : δ ≤ β / ((q : ℝ) * (s : ℝ)) := (critDelta_bounds hq0 hq1 b hT_s).2
      have hδ_quarter : 2 * δ ≤ 1 / 2 := by
        have h1 : 1 / (s : ℝ) < (1 / 4) / M_inv := hs_inv
        have h2 : (1 / 4) / M_inv ≤ (1 / 4) / (2 * β / (q : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_right _ _)
        have h3 : 1 / (s : ℝ) ≤ (q : ℝ) / (8 * β) := by
          refine h1.le.trans (h2.trans_eq ?_)
          field_simp [hq0.ne', hβ.ne']
          ring
        have h4 : 2 * (β / ((q : ℝ) * (s : ℝ))) ≤ 1 / 4 := by
          have hβ' : β ≠ 0 := hβ.ne'
          rw [show 2 * (β / ((q : ℝ) * (s : ℝ))) = (2 * β / (q : ℝ)) * (1 / (s : ℝ)) by ring]
          calc (2 * β / (q : ℝ)) * (1 / (s : ℝ))
              ≤ (2 * β / (q : ℝ)) * ((q : ℝ) / (8 * β)) := by gcongr
            _ = 1 / 4 := by field_simp [hq0.ne', hβ']; norm_num
        linarith
      let u := δ * (1 + 2 * ε)
      have hu0 : 0 ≤ u := mul_nonneg hδ_pos (by linarith)
      have hu1 : u ≤ 1 / 2 := by
        calc u = δ * (1 + 2 * ε) := rfl
          _ ≤ δ * 2 := mul_le_mul_of_nonneg_left (by linarith) hδ_pos
          _ = 2 * δ := mul_comm _ _
          _ ≤ 1 / 2 := hδ_quarter
      have hS_lo : (1 - u) * S (s - 1) ≤ S s := by
        have h1 := mul_le_mul_of_nonneg_left hS_delay hδ_pos
        dsimp only [S, δ, critDelta, u] at h1 ⊢
        rw [hrec]
        linarith
      have hexp_lo := mul_le_mul_of_nonneg_right (exp_neg_add_sq_le_one_sub hu1)
        (survivalProb_nonneg q xT (s - 1))
      have herr_bd : 2 * δ * ε + 2 * u ^ 2 ≤ C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
        have hpart1 : 2 * δ * ε ≤ (β / (q : ℝ)) * (8 * K₀ * a) *
            (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
          have hε_bd : ε ≤ 4 * K₀ * a * (Real.log (s : ℝ) / (s : ℝ)) := by
            calc ε = (a * Real.log (s : ℝ) + b) * (2 * K₀ / (s : ℝ)) := rfl
              _ ≤ (2 * a * Real.log (s : ℝ)) * (2 * K₀ / (s : ℝ)) :=
                  mul_le_mul_of_nonneg_right haxb_le (by positivity)
              _ = 4 * K₀ * a * (Real.log (s : ℝ) / (s : ℝ)) := by ring
          calc 2 * δ * ε
              ≤ 2 * (β / ((q : ℝ) * (s : ℝ))) * (4 * K₀ * a * (Real.log (s : ℝ) / (s : ℝ))) :=
                mul_le_mul (by linarith) hε_bd (by positivity) (by positivity)
            _ = (β / (q : ℝ)) * (8 * K₀ * a) * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
                field_simp [hq0.ne', hs_pos.ne']
                ring
        have hpart2 : 2 * u ^ 2 ≤ 8 * (β / (q : ℝ)) ^ 2 * (Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
          have hu_le_2δ : u ≤ 2 * (β / ((q : ℝ) * (s : ℝ))) :=
            (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * ε ≤ 2) hδ_pos).trans
              (by linarith)
          have hsq : u ^ 2 ≤ 4 * (β / (q : ℝ)) ^ 2 / (s : ℝ) ^ 2 := by
            calc u ^ 2 ≤ (2 * (β / ((q : ℝ) * (s : ℝ)))) ^ 2 :=
                  pow_le_pow_left₀ hu0 hu_le_2δ 2
              _ = 4 * (β / (q : ℝ)) ^ 2 / (s : ℝ) ^ 2 := by
                  field_simp [hq0.ne', hs_pos.ne']; ring
          have h1s : (1 : ℝ) / (s : ℝ) ^ 2 ≤ Real.log (s : ℝ) / (s : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog1 (sq_nonneg _)
          calc 2 * u ^ 2 ≤ 2 * (4 * (β / (q : ℝ)) ^ 2 / (s : ℝ) ^ 2) := by linarith
            _ = 8 * (β / (q : ℝ)) ^ 2 * ((1 : ℝ) / (s : ℝ) ^ 2) := by ring
            _ ≤ 8 * (β / (q : ℝ)) ^ 2 * (Real.log (s : ℝ) / (s : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left h1s (by positivity)
        dsimp only [C₆]
        linarith
      have hexp_mono : Real.exp (-δ - C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) ≤
          Real.exp (-u - 2 * u ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hid : u + 2 * u ^ 2 = δ + (2 * δ * ε + 2 * u ^ 2) := by dsimp only [u]; ring
        linarith
      exact (mul_le_mul_of_nonneg_right hexp_mono (survivalProb_nonneg q xT (s - 1))).trans
        (hexp_lo.trans hS_lo)
    · right; exact hstay
  have hstep_hi : ∀ s : ℕ, T₂ ≤ s →
      (xT s = xT (s - 1) → S s ≤ Real.exp (-critDelta q b s) * S (s - 1)) ∧
        (xT s ≠ xT (s - 1) → S s = S (s - 1)) := by
    intro s hs
    obtain ⟨hs_geo, hs_div, _, _, _⟩ := hT₂ s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hT_s : logFloorThreshold a b ≤ s := (le_max_right _ _).trans hs_geo
    have hbd_s := logFloorTrap_bounds ha hT_s
    have hxTs_lt : xT s < s := by
      have hs_mul : a * Real.log (s : ℝ) + b < (s : ℝ) / 4 := by
        linarith [(div_lt_iff₀ hs_pos).mp hs_div]
      exact_mod_cast (by linarith [hbd_s.2.trans_lt hs_mul] : (xT s : ℝ) < (s : ℝ))
    refine ⟨fun hstay ↦ ?_, fun hjump ↦ ?_⟩
    · have hrec := survivalProb_recurrence q xT s hx0 hm hstep1 (by omega : 1 ≤ s) hstay hxTs_lt
      have hanti : S (s - 1) ≤ S (s - xT s - 1) := antitone_survivalProb q xT (by omega)
      have h1 : S s ≤ (1 - critDelta q b s) * S (s - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hanti (mul_nonneg (pow_nonneg q.2.1 (xT s)) h1q.le)
        dsimp only [S, critDelta]
        rw [hrec]
        linarith
      have hexp : 1 - critDelta q b s ≤ Real.exp (-critDelta q b s) := by
        linarith [Real.add_one_le_exp (-critDelta q b s)]
      exact h1.trans (mul_le_mul_of_nonneg_right hexp (survivalProb_nonneg q xT (s - 1)))
    · have hlt_prev : xT (s - 1) < xT s := lt_of_le_of_ne (hm (Nat.sub_le s 1)) (Ne.symm hjump)
      have habs := absorbedAt_eq_zero_of_jump q xT s (by omega : 1 ≤ s) hlt_prev
        (hstep1 s (by omega))
      dsimp only [S]
      rw [survivalProb_sub_absorbedAt q xT s (by omega : 1 ≤ s), habs, sub_zero]
  refine ⟨T₂, C₆, (le_max_right _ _).trans (hT₂ T₂ le_rfl).1, hC₆, fun {u t} hu hut ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hut
  induction d with
  | zero => simp [critStaySum]
  | succ d ih =>
    rw [← add_assoc]
    obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_add_right u d)
    have hs_ge : T₂ ≤ u + d + 1 := by omega
    have hIoc : Finset.Ioc u (u + d + 1) = insert (u + d + 1) (Finset.Ioc u (u + d)) := by
      ext s; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : u + d + 1 ∉ Finset.Ioc u (u + d) := by simp [Finset.mem_Ioc]
    by_cases hstay : xT (u + d + 1) = xT (u + d)
    · have hstay' : xT (u + d + 1) = xT ((u + d + 1) - 1) := by
        simpa only [Nat.add_sub_cancel] using hstay
      have hlo_step : Real.exp (-critDelta q b (u + d + 1) -
          C₆ * (Real.log ((u + d + 1 : ℕ) : ℝ) / ((u + d + 1 : ℕ) : ℝ) ^ 2)) *
          S (u + d) ≤ S (u + d + 1) := by
        rcases hstep_all (u + d + 1) hs_ge with h | h
        · simpa only [Nat.add_sub_cancel] using h
        · exact absurd hstay' h
      have hhi_step : S (u + d + 1) ≤ Real.exp (-critDelta q b (u + d + 1)) * S (u + d) := by
        simpa only [Nat.add_sub_cancel] using (hstep_hi (u + d + 1) hs_ge).1 hstay'
      have hstay_add : critStaySum q b u (u + d + 1) =
          critStaySum q b u (u + d) + critDelta q b (u + d + 1) := by
        dsimp only [critStaySum]
        rw [hIoc, Finset.filter_insert, ite_eq_left hstay', Finset.sum_insert
          (fun h ↦ hnot (Finset.mem_filter.mp h).1), add_comm]
      have herr_add : ∑ s ∈ Finset.Ioc u (u + d + 1),
            C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) =
          ∑ s ∈ Finset.Ioc u (u + d), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) +
            C₆ * (Real.log ((u + d + 1 : ℕ) : ℝ) / ((u + d + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hIoc, Finset.sum_insert hnot, add_comm]
      constructor
      · calc Real.exp (-critStaySum q b u (u + d + 1) -
              ∑ s ∈ Finset.Ioc u (u + d + 1), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S u
            = Real.exp (-critDelta q b (u + d + 1) -
                C₆ * (Real.log ((u + d + 1 : ℕ) : ℝ) / ((u + d + 1 : ℕ) : ℝ) ^ 2)) *
                (Real.exp (-critStaySum q b u (u + d) -
                  ∑ s ∈ Finset.Ioc u (u + d), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S u) := by
                rw [hstay_add, herr_add, ← mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-critDelta q b (u + d + 1) -
                C₆ * (Real.log ((u + d + 1 : ℕ) : ℝ) / ((u + d + 1 : ℕ) : ℝ) ^ 2)) *
                S (u + d) := mul_le_mul_of_nonneg_left ih_lo (Real.exp_pos _).le
          _ ≤ S (u + d + 1) := hlo_step
      · calc S (u + d + 1)
            ≤ Real.exp (-critDelta q b (u + d + 1)) * S (u + d) := hhi_step
          _ ≤ Real.exp (-critDelta q b (u + d + 1)) *
                (Real.exp (-critStaySum q b u (u + d)) * S u) :=
              mul_le_mul_of_nonneg_left ih_hi (Real.exp_pos _).le
          _ = Real.exp (-critStaySum q b u (u + d + 1)) * S u := by
              rw [hstay_add, ← mul_assoc, ← Real.exp_add]; ring_nf
    · have hjump' : xT (u + d + 1) ≠ xT ((u + d + 1) - 1) := by
        simpa only [Nat.add_sub_cancel] using hstay
      have heq_step : S (u + d + 1) = S (u + d) := by
        simpa only [Nat.add_sub_cancel] using (hstep_hi (u + d + 1) hs_ge).2 hjump'
      have hstay_eq : critStaySum q b u (u + d + 1) = critStaySum q b u (u + d) := by
        dsimp only [critStaySum]
        rw [hIoc, Finset.filter_insert, ite_eq_right hjump']
      constructor
      · have hexp_le : Real.exp (-critStaySum q b u (u + d + 1) -
            ∑ s ∈ Finset.Ioc u (u + d + 1), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) ≤
            Real.exp (-critStaySum q b u (u + d) -
              ∑ s ∈ Finset.Ioc u (u + d), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hIoc, Finset.sum_insert hnot, hstay_eq]
          have hpos_term :
              0 ≤ C₆ * (Real.log ((u + d + 1 : ℕ) : ℝ) / ((u + d + 1 : ℕ) : ℝ) ^ 2) :=
            mul_nonneg hC₆ (div_nonneg (Real.log_nonneg (by norm_cast; omega)) (sq_nonneg _))
          linarith
        calc Real.exp (-critStaySum q b u (u + d + 1) -
                ∑ s ∈ Finset.Ioc u (u + d + 1), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S u
            ≤ Real.exp (-critStaySum q b u (u + d) -
                ∑ s ∈ Finset.Ioc u (u + d), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S u :=
              mul_le_mul_of_nonneg_right hexp_le (survivalProb_nonneg q xT u)
          _ ≤ S (u + d) := ih_lo
          _ = S (u + d + 1) := heq_step.symm
      · change S (u + d + 1) ≤ Real.exp (-critStaySum q b u (u + d + 1)) * S u
        rw [heq_step, hstay_eq]
        exact ih_hi

/-! ### Level-set thresholds and summable remainder -/

/-- Real threshold `q ^ b * q ^ (-k)` where `hodTrapProfile (hodCritCoeff q) b` crosses integer
height `k`. -/
@[expose]
noncomputable def critLevel (q : unitInterval) (b : ℝ) (k : ℕ) : ℝ :=
  (q : ℝ) ^ b * ((q : ℝ) ^ k)⁻¹

/-- Definitional expansion of `critLevel`. -/
theorem critLevel_def (q : unitInterval) (b : ℝ) (k : ℕ) :
    critLevel q b k = (q : ℝ) ^ b * ((q : ℝ) ^ k)⁻¹ := rfl

/-- First integer time `⌈q ^ b * q ^ (-k)⌉` at which the critical floored trap reaches height
`k`. -/
@[expose]
noncomputable def critLevelTime (q : unitInterval) (b : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (critLevel q b k)

/-- Definitional expansion of `critLevelTime`. -/
theorem critLevelTime_def (q : unitInterval) (b : ℝ) (k : ℕ) :
    critLevelTime q b k = Nat.ceil (critLevel q b k) := rfl

/-- Strict positivity `0 < critLevel q b k` when `0 < q`. -/
lemma critLevel_pos {q : unitInterval} (hq0 : 0 < (q : ℝ)) (b : ℝ) (k : ℕ) :
    0 < critLevel q b k :=
  mul_pos (Real.rpow_pos_of_pos hq0 b) (inv_pos.mpr (pow_pos hq0 k))

/-- Geometric scaling relation `critLevel q b (k + 1) = critLevel q b k / q`. -/
lemma critLevel_succ {q : unitInterval} (b : ℝ) (k : ℕ) :
    critLevel q b (k + 1) = critLevel q b k / (q : ℝ) := by
  dsimp only [critLevel]
  rw [pow_succ', mul_inv, div_eq_mul_inv]
  ring

/-- Characterization of the plateau `logFloorTrap (hodCritCoeff q) b t = k` by the integer
interval `critLevelTime q b k ≤ t < critLevelTime q b (k + 1)`. -/
lemma critTrap_eq_level_iff {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : ℝ) {t k : ℕ} (ht : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ t) :
    logFloorTrap (hodCritCoeff (q : ℝ)) b t = k ↔
      critLevelTime q b k ≤ t ∧ t < critLevelTime q b (k + 1) := by
  have ha := hodCritCoeff_pos hq0 hq1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have := two_le_logFloorThreshold (hodCritCoeff (q : ℝ)) b
    exact_mod_cast (by omega : 0 < t)
  have htrap_pos : 0 < logFloorTrap (hodCritCoeff (q : ℝ)) b t := logFloorTrap_pos ha t
  rw [logFloorTrap_eq_of_ge (hodCritCoeff (q : ℝ)) b ht] at htrap_pos ⊢
  have hfl_nonneg : 0 ≤ ⌊hodCritCoeff (q : ℝ) * Real.log (t : ℝ) + b⌋ := by omega
  have htoNat : Int.toNat ⌊hodCritCoeff (q : ℝ) * Real.log (t : ℝ) + b⌋ = k ↔
      ⌊hodCritCoeff (q : ℝ) * Real.log (t : ℝ) + b⌋ = (k : ℤ) := by omega
  rw [htoNat, Int.floor_eq_iff]
  have hbound : ∀ m : ℕ, ((m : ℝ) ≤ hodCritCoeff (q : ℝ) * Real.log (t : ℝ) + b ↔
      critLevelTime q b m ≤ t) := fun m ↦ by
    have hlogq_neg : Real.log (q : ℝ) < 0 := Real.log_neg hq0 hq1
    have hlog_inv : Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by rw [one_div, Real.log_inv]
    have ha_eq : hodCritCoeff (q : ℝ) = -1 / Real.log (q : ℝ) := by
      rw [hodCritCoeff_def, hlog_inv]; ring
    have hexp_eq : Real.exp (((m : ℝ) - b) / hodCritCoeff (q : ℝ)) = critLevel q b m := by
      rw [ha_eq]
      have harg : ((m : ℝ) - b) / (-1 / Real.log (q : ℝ)) =
          Real.log (q : ℝ) * b - Real.log (q : ℝ) * (m : ℝ) := by
        field_simp [hlogq_neg.ne]; ring
      rw [harg, Real.exp_sub, ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos hq0,
        Real.rpow_natCast]
      rfl
    have h1 : (m : ℝ) ≤ hodCritCoeff (q : ℝ) * Real.log (t : ℝ) + b ↔
        ((m : ℝ) - b) / hodCritCoeff (q : ℝ) ≤ Real.log (t : ℝ) := by
      rw [div_le_iff₀' ha]; constructor <;> intro h <;> linarith
    have h2 : ((m : ℝ) - b) / hodCritCoeff (q : ℝ) ≤ Real.log (t : ℝ) ↔
        critLevel q b m ≤ (t : ℝ) := by
      rw [← hexp_eq, ← Real.exp_le_exp, Real.exp_log ht_pos]
    rw [h1, h2]
    exact Nat.ceil_le.symm
  have h1 := hbound k
  have h2 := hbound (k + 1)
  push_cast at h2
  rw [Int.cast_natCast, h1]
  exact and_congr_right fun _ ↦ by
    rw [← not_le, h2, not_le]

/-- Approximation of the `k`-th plateau sum of `critDelta q b s` by
`hodFlooredBeta q b * Real.log (1 / q)` up to `(1 - q) * q ^ k`. -/
lemma critDelta_level_sum_abs_le {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {k : ℕ}
    (hk : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ critLevelTime q b k) :
    |∑ s ∈ Finset.Ico (critLevelTime q b k) (critLevelTime q b (k + 1)), critDelta q b s -
        hodFlooredBeta (q : ℝ) b * Real.log (1 / (q : ℝ))| ≤ (1 - (q : ℝ)) * (q : ℝ) ^ k := by
  have hconst : ∀ s ∈ Finset.Ico (critLevelTime q b k) (critLevelTime q b (k + 1)),
      critDelta q b s = (1 - (q : ℝ)) * (q : ℝ) ^ k := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hsT : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ s := hk.trans hs.1
    rw [critDelta, (critTrap_eq_level_iff hq0 hq1 b hsT).mpr hs]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hle_t : critLevelTime q b k ≤ critLevelTime q b (k + 1) := by
    refine Nat.ceil_mono ?_
    rw [critLevel_succ]
    exact le_div_self (critLevel_pos hq0 b k).le hq0 hq1.le
  rw [Nat.cast_sub hle_t]
  have hk_bd : critLevel q b k ≤ (critLevelTime q b k : ℝ) ∧
      (critLevelTime q b k : ℝ) < critLevel q b k + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (critLevel_pos hq0 b k).le⟩
  have hk1_bd : critLevel q b (k + 1) ≤ (critLevelTime q b (k + 1) : ℝ) ∧
      (critLevelTime q b (k + 1) : ℝ) < critLevel q b (k + 1) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (critLevel_pos hq0 b (k + 1)).le⟩
  have hlen_abs : |((critLevelTime q b (k + 1) : ℝ) - (critLevelTime q b k : ℝ)) -
      (critLevel q b (k + 1) - critLevel q b k)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmain_eq : (critLevel q b (k + 1) - critLevel q b k) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) =
      hodFlooredBeta (q : ℝ) b * Real.log (1 / (q : ℝ)) := by
    have hlog_ne : Real.log (1 / (q : ℝ)) ≠ 0 :=
      (Real.log_pos ((one_lt_div hq0).mpr hq1)).ne'
    rw [critLevel_succ, critLevel, hodFlooredBeta_def, hodBeta_def]
    field_simp [hq0.ne', hlog_ne]
  rw [← hmain_eq, ← sub_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (sub_pos.mpr hq1).le (pow_nonneg q.2.1 k))]
  exact (mul_le_mul_of_nonneg_right hlen_abs
    (mul_nonneg (sub_pos.mpr hq1).le (pow_nonneg q.2.1 k))).trans_eq (one_mul _)

end Papers.arxiv_2503_08171
