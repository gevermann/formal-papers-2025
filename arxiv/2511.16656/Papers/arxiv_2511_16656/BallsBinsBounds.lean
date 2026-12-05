module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16656.BallsBinsPoisson
public import Papers.arxiv_2511_16656.BallsBinsApprox
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Balls-and-Bins Lower Bound via Poissonization (`arXiv:2511.16656` v2)

This module proves the unified balls-and-bins lower bound `W(q, d) ≥ W_0(q, d)`
(`lem:ballsunified`, `main.tex:376-378` and `lem:ballsunifed-appendix`, `main.tex:647-696`) from
`v2` of `arXiv:2511.16656` via the Poissonization coupling in `BallsBinsPoisson`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2511_16656.fact_W_ez_max`: elementary pigeonhole lower bound
  `max (d / q) 1 ≤ ballsBinsMax q d` (`fact:W-ez`, `main.tex:638-640`).
* `Papers.arxiv_2511_16656.lemma_balls_unified_max`: unified lower bound on `𝔼 M_{q, d}`
  (`lem:ballsunifed-appendix`, `main.tex:647-696`).
* `Papers.arxiv_2511_16656.lemma_balls_unified`: unified lower bound
  `ballsBinsApprox q d ≤ ballsBinsNormalized q d` (`lem:ballsunified`, `main.tex:376-378`).
-/

namespace Papers.arxiv_2511_16656

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Basic pigeonhole bound and monotone `x * log x` helpers -/

-- Source correspondence: `fact:W-ez` (`main.tex:638-640`)
/-- Elementary lower bound on `𝔼 M_{q, d}` (`fact:W-ez`, `main.tex:638-640`):
for `1 ≤ q` and `1 ≤ d`, `max (d / q) 1 ≤ ballsBinsMax q d`. -/
theorem fact_W_ez_max {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    max ((d : ℝ) / q) 1 ≤ ballsBinsMax q d :=
  max_le (le_ballsBinsMax_div hq) (one_le_ballsBinsMax hq hd)

private lemma le_of_mul_log_le {a b : ℝ} (hb : 1 ≤ b)
    (h : a * Real.log a ≤ b * Real.log b) : a ≤ b := by
  by_contra hba
  have hlt : b < a := not_le.mp hba
  have hb_pos : 0 < b := by linarith
  have hlog_nn : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlog_lt : Real.log b < Real.log a := Real.log_lt_log hb_pos hlt
  have hlog_a_pos : 0 < Real.log a := hlog_nn.trans_lt hlog_lt
  have hmul1 : b * Real.log b ≤ b * Real.log a := mul_le_mul_of_nonneg_left hlog_lt.le hb_pos.le
  have hmul2 : b * Real.log a < a * Real.log a := mul_lt_mul_of_pos_right hlt hlog_a_pos
  linarith

private lemma lt_of_mul_log_lt {a b : ℝ} (hb : 1 ≤ b)
    (h : a * Real.log a < b * Real.log b) : a < b := by
  by_contra hba
  have hle : b ≤ a := not_lt.mp hba
  have hb_pos : 0 < b := by linarith
  have hlog_nn : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlog_le : Real.log b ≤ Real.log a := Real.log_le_log hb_pos hle
  have hmul : b * Real.log b ≤ a * Real.log a :=
    mul_le_mul hle hlog_le hlog_nn (hb_pos.le.trans hle)
  linarith

private lemma mul_prob_maxBinLoad_ge_le (q d t : ℕ) :
    (t : ℝ) *
        (((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) /
          (q : ℝ) ^ d) ≤
      ballsBinsMax q d := by
  rw [ballsBinsMax_def, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg q) d)
  let S := Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g
  calc
    (t : ℝ) * (S.card : ℝ)
      = ∑ _g ∈ S, (t : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ g ∈ S, (maxBinLoad g : ℝ) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        exact_mod_cast (Finset.mem_filter.mp hg).2
    _ ≤ ∑ g : Fin d → Fin q, (maxBinLoad g : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _

/-! ### Unified lower bound via Poissonization (`lem:ballsunified`) -/

private lemma exp_neg_half_rpow_ge {q d : ℕ} (hq : 2 ≤ q)
    (hd_lt : (d : ℝ) < (q : ℝ) * Real.log q) :
    (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-((d : ℝ) / (2 * q))) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hle : (d : ℝ) / (2 * q) ≤ Real.log q / 2 := by
    calc
      (d : ℝ) / (2 * q) ≤ ((q : ℝ) * Real.log q) / (2 * q) :=
        div_le_div_of_nonneg_right hd_lt.le (by positivity)
      _ = Real.log q / 2 := by field_simp [hq_pos.ne']
  rw [Real.rpow_def_of_pos hq_pos]
  refine Real.exp_le_exp.mpr ?_
  linarith

private lemma tail_ratio_pow_ge {q d t : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {x : ℝ}
    (hx1 : 1 < x) (hxeq : x * Real.log x = (q : ℝ) * Real.log q / d)
    (ht1 : 1 ≤ t) (ht_le : (t : ℝ) ≤ x * (d : ℝ) / (2 * q)) :
    (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (((d : ℝ) / (2 * q)) / t) ^ t := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have ht_pos : (0 : ℝ) < t := by positivity
  have hr_pos : (0 : ℝ) < (d : ℝ) / (2 * q) := by positivity
  have hx_pos : 0 < x := by linarith
  have hxr_le : (t : ℝ) ≤ x * ((d : ℝ) / (2 * q)) := by
    calc
      (t : ℝ) ≤ x * (d : ℝ) / (2 * q) := ht_le
      _ = x * ((d : ℝ) / (2 * q)) := by ring
  have hinv_le : x⁻¹ ≤ ((d : ℝ) / (2 * q)) / t := by
    calc
      x⁻¹ = ((d : ℝ) / (2 * q)) / (x * ((d : ℝ) / (2 * q))) := by
        field_simp [hx_pos.ne', hr_pos.ne']
      _ ≤ ((d : ℝ) / (2 * q)) / t :=
        div_le_div_of_nonneg_left hr_pos.le ht_pos hxr_le
  have hpow_le : (x⁻¹) ^ t ≤ (((d : ℝ) / (2 * q)) / t) ^ t :=
    pow_le_pow_left₀ (by positivity) hinv_le t
  have hxt_le_q : x ^ (t : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hexp_le : x ^ (t : ℝ) ≤ x ^ (x * (d : ℝ) / (2 * q)) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le ht_le
    have hxeq_rpow : x ^ (x * (d : ℝ) / (2 * q)) = (q : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hq_pos]
      congr 1
      calc
        Real.log x * (x * (d : ℝ) / (2 * q))
          = (x * Real.log x) * ((d : ℝ) / (2 * q)) := by ring
        _ = ((q : ℝ) * Real.log q / d) * ((d : ℝ) / (2 * q)) := by rw [hxeq]
        _ = Real.log q * (1 / 2 : ℝ) := by field_simp [hq_pos.ne', hd_pos.ne']
    exact hexp_le.trans_eq hxeq_rpow
  have hq_inv : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x⁻¹) ^ t := by
    rw [Real.rpow_neg hq_pos.le, inv_pow, ← Real.rpow_natCast]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos (t : ℝ)) hxt_le_q
  exact hq_inv.trans hpow_le

-- Source correspondence: `lem:ballsunifed-appendix` (`main.tex:647-696`)
/-- Unified lower bound on `𝔼 M_{q, d}` (`lem:ballsunifed-appendix`, `main.tex:647-696`):
for `2 ≤ q`, `1 ≤ d`, and `x > 1` solving `x * log x = q * log q / d`,
`x * d / (10 * q) ≤ ballsBinsMax q d`. -/
theorem lemma_balls_unified_max {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {x : ℝ}
    (hx1 : 1 < x) (hxeq : x * Real.log x = (q : ℝ) * Real.log q / d) :
    x * (d : ℝ) / (10 * q) ≤ ballsBinsMax q d := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hd_pos : (0 : ℝ) < d := by positivity
  by_cases hcase1 : (q : ℝ) * Real.log q ≤ d
  · have hle1 : x * Real.log x ≤ 1 := by
      rw [hxeq]
      exact (div_le_one hd_pos).mpr hcase1
    have hx_lt2 : x < 2 := by
      refine lt_of_mul_log_lt (by norm_num : (1 : ℝ) ≤ 2) ?_
      linarith [hle1, Real.log_two_gt_d9]
    have hdiv_le : x * (d : ℝ) / (10 * q) ≤ (d : ℝ) / q := by
      have h10 : x * (d : ℝ) ≤ 10 * (d : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
      calc
        x * (d : ℝ) / (10 * q) ≤ (10 * (d : ℝ)) / (10 * q) :=
          div_le_div_of_nonneg_right h10 (by positivity)
        _ = (d : ℝ) / q := by field_simp [hq_pos.ne']
    exact hdiv_le.trans ((le_max_left _ _).trans (fact_W_ez_max (by omega) hd))
  · by_cases hcase2 : d ≤ 10
    · have hle_q : x * Real.log x ≤ (q : ℝ) * Real.log q := by
        rw [hxeq]
        exact div_le_self (mul_nonneg hq_pos.le (Real.log_nonneg hq1.le))
          (Nat.one_le_cast.mpr hd)
      have hx_leq : x ≤ q := le_of_mul_log_le hq1.le hle_q
      have hdiv_le1 : x * (d : ℝ) / (10 * q) ≤ 1 := by
        have hd10 : (d : ℝ) ≤ 10 := Nat.cast_le.mpr hcase2
        have hmul : x * (d : ℝ) ≤ (q : ℝ) * 10 :=
          mul_le_mul hx_leq hd10 hd_pos.le hq_pos.le
        calc
          x * (d : ℝ) / (10 * q) ≤ ((q : ℝ) * 10) / (10 * q) :=
            div_le_div_of_nonneg_right hmul (by positivity)
          _ = 1 := by field_simp [hq_pos.ne']
      exact hdiv_le1.trans ((le_max_right _ _).trans (fact_W_ez_max (by omega) hd))
    · by_cases hcase3 : x * (d : ℝ) / q ≤ 2
      · have hdiv_le1 : x * (d : ℝ) / (10 * q) ≤ 1 := by
          rw [show x * (d : ℝ) / (10 * q) = (x * (d : ℝ) / q) / 10 by ring]
          linarith
        exact hdiv_le1.trans ((le_max_right _ _).trans (fact_W_ez_max (by omega) hd))
      · have hd_lt : (d : ℝ) < (q : ℝ) * Real.log q := not_le.mp hcase1
        have hd11 : 11 ≤ d := by omega
        have hxd_gt : 2 < x * (d : ℝ) / q := not_le.mp hcase3
        set u : ℝ := x * (d : ℝ) / (2 * q)
        have hu1 : 1 < u := by
          dsimp [u]
          rw [show x * (d : ℝ) / (2 * q) = (x * (d : ℝ) / q) / 2 by ring]
          linarith
        set t : ℕ := Nat.floor u
        have ht1 : 1 ≤ t := Nat.floor_pos.mpr hu1.le
        have ht_le : (t : ℝ) ≤ u := Nat.floor_le (by linarith)
        have ht_ge : x * (d : ℝ) / (4 * q) ≤ (t : ℝ) := by
          have hu_div : x * (d : ℝ) / (4 * q) = u / 2 := by dsimp [u]; ring
          rw [hu_div]
          by_cases hu2 : u < 2
          · have ht_one : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1
            linarith
          · have := Nat.sub_one_lt_floor u
            linarith
        set r : ℝ≥0 := (d : ℝ≥0) / (2 * q)
        have hr_coe : (r : ℝ) = (d : ℝ) / (2 * q) := by
          simp only [r, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
        set p : ℝ := (ProbabilityTheory.poissonMeasure r).real {n : ℕ | t ≤ n}
        have hp_ge : 1 / (q : ℝ) ≤ p := by
          have htail := poisson_tail_ge_div_pow r ht1
          have hexp_lb := exp_neg_half_rpow_ge hq hd_lt
          have hpow_lb := tail_ratio_pow_ge hq hd hx1 hxeq ht1 ht_le
          have hprod : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              Real.exp (-(r : ℝ)) * ((r : ℝ) / t) ^ t := by
            rw [hr_coe]
            exact mul_le_mul hexp_lb hpow_lb (by positivity) (by positivity)
          have hq_inv : 1 / (q : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
            norm_num
            rw [Real.rpow_neg_one]
          exact hq_inv.trans_le (hprod.trans htail)
        have hqp : 1 ≤ (q : ℝ) * p := by
          calc
            1 = (q : ℝ) * (1 / (q : ℝ)) := by field_simp [hq_pos.ne']
            _ ≤ (q : ℝ) * p := mul_le_mul_of_nonneg_left hp_ge hq_pos.le
        have hsup_ge :
            1 - Real.exp (-1) ≤
              (Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.poissonMeasure r)
                {ω : Fin q → ℕ | t ≤ Finset.univ.sup ω}).toReal := by
          have hexp : Real.exp (-(q : ℝ) * p) ≤ Real.exp (-1) :=
            Real.exp_le_exp.mpr (by linarith)
          exact (sub_le_sub_left hexp 1).trans (pi_poisson_sup_ge_prob q (by omega) r t)
        have hcheb :
            (ProbabilityTheory.poissonMeasure ((d : ℝ≥0) / 2) {n : ℕ | d < n}).toReal ≤
              2 / 11 := by
          have hbd := poisson_half_gt_le_two_div hd
          have hd_ge11 : (11 : ℝ) ≤ d := Nat.cast_le.mpr hd11
          have hdiv11 : 2 / (d : ℝ) ≤ 2 / 11 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_ge11
          rw [← measureReal_def]
          exact hbd.trans hdiv11
        have hcoup := poisson_coupling_le_prob_maxBinLoad_ge (t := t) (by omega : 1 ≤ q) hd
        have hexp_inv : Real.exp (-1) < 0.37 := by
          rw [Real.exp_neg]
          have h1 := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2.7182818283)).mpr
            Real.exp_one_gt_d9
          linarith
        have hprob :
            (4 / 10 : ℝ) ≤
              ((Finset.univ.filter fun g : Fin d → Fin q ↦ t ≤ maxBinLoad g).card : ℝ) /
                (q : ℝ) ^ d := by
          dsimp [r] at hsup_ge
          linarith
        calc
          x * (d : ℝ) / (10 * q)
            = (x * (d : ℝ) / (4 * q)) * (4 / 10) := by ring
          _ ≤ (t : ℝ) *
                (((Finset.univ.filter fun g : Fin d → Fin q ↦
                  t ≤ maxBinLoad g).card : ℝ) / (q : ℝ) ^ d) :=
              mul_le_mul ht_ge hprob (by norm_num) (Nat.cast_nonneg t)
          _ ≤ ballsBinsMax q d := mul_prob_maxBinLoad_ge_le q d t

-- Source correspondence: `lem:ballsunified` (`main.tex:376-378`)
/-- Unified lower bound on `W(q, d) = 𝔼 M_{q, d} / d` (`lem:ballsunified`, `main.tex:376-378`):
for `1 ≤ q` and `1 ≤ d`, `ballsBinsApprox q d ≤ ballsBinsNormalized q d`. -/
theorem lemma_balls_unified {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    ballsBinsApprox q d ≤ ballsBinsNormalized q d := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ballsBinsApprox_one_left hd, ballsBinsNormalized_one_left hd]
    norm_num
  · have hq2 : 2 ≤ q := hq1
    obtain ⟨hx1, hxeq⟩ := ballsBinsApprox_mul_log hq2 hd
    set x : ℝ := 10 * (q : ℝ) * ballsBinsApprox q d
    have hq0 : (0 : ℝ) < q := by positivity
    have hd0 : (0 : ℝ) < d := by positivity
    have hmax := lemma_balls_unified_max hq2 hd hx1 hxeq
    have hW0 : ballsBinsApprox q d = (x * (d : ℝ) / (10 * q)) / (d : ℝ) := by
      dsimp [x]
      field_simp [hq0.ne', hd0.ne']
    rw [hW0, ballsBinsNormalized_def]
    exact div_le_div_of_nonneg_right hmax hd0.le

end

end Papers.arxiv_2511_16656
