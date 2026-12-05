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

public import PaperLib.Analysis.SpecialFunctions.LambertW

/-!
# Continuous Balls-and-Bins Approximation `W_0(q, d)` (`arXiv:2511.16656` v2)

This module defines and studies the continuous balls-and-bins approximation `W_0(q, d)` from
Section 3 (`\eqref{eq:W_0def}`, `fact:W_0mono`, `fact:lambdaballsunified`) and Appendix A
(`sec:appWprop`) of `arXiv:2511.16656` (v2), defined for `2 ≤ q` and `1 ≤ d` as `x / (10 * q)`
where `x > 1` is the unique solution to `x * Real.log x = (q : ℝ) * Real.log q / d`, and
extended by `1 / 10` at `q = 1`, `1 ≤ d`.

## Main declarations

* `Papers.arxiv_2511_16656.existsUnique_mul_log_eq`: uniqueness and existence of `x > 1` solving
  `x * Real.log x = c` for `0 < c`, via `Real.invMulLog`.
* `Papers.arxiv_2511_16656.ballsBinsApprox`: the continuous approximation `W_0(q, d)`.
* `Papers.arxiv_2511_16656.ballsBinsApprox_eq_div_of_mul_log_eq`,
  `Papers.arxiv_2511_16656.ballsBinsApprox_mul_log`,
  `Papers.arxiv_2511_16656.inv_ten_mul_lt_ballsBinsApprox`,
  `Papers.arxiv_2511_16656.ballsBinsApprox_le_one_tenth`: characterizations and basic bounds.
* `Papers.arxiv_2511_16656.ballsBinsApprox_mono_right`,
  `Papers.arxiv_2511_16656.ballsBinsApprox_mono_left`,
  `Papers.arxiv_2511_16656.fact_W_0_mono`: monotonicity of `W_0(q, d)` in `q` and `d`
  (`fact:W_0mono`).
* `Papers.arxiv_2511_16656.fact_lambda_balls_unified_of_le`,
  `Papers.arxiv_2511_16656.fact_lambda_balls_unified`,
  `Papers.arxiv_2511_16656.fact_lambda_balls_unified_25`: quantitative lower bound
  `120 / (lam ^ (9 / 10) * r) ≤ W_0(q, d)` (`fact:lambdaballsunified`).
-/

namespace Papers.arxiv_2511_16656

public section

/-! ### Existence, uniqueness, and definition of `W_0(q, d)` -/

private lemma mul_log_div_pos {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    0 < (q : ℝ) * Real.log q / d := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog : 0 < Real.log q := Real.log_pos hq1
  have hq0 : (0 : ℝ) < q := by positivity
  have hd0 : (0 : ℝ) < d := by positivity
  positivity

private lemma le_of_mul_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a * Real.log a ≤ b * Real.log b) : a ≤ b := by
  by_contra hba
  have hlt : Real.mulLog b < Real.mulLog a := Real.strictMonoOn_mulLog hb ha (not_le.mp hba)
  rw [Real.mulLog_apply, Real.mulLog_apply] at hlt
  exact absurd hlt (not_lt.mpr h)

/-- For every `c > 0`, there exists a unique `x > 1` satisfying `x * Real.log x = c`. -/
theorem existsUnique_mul_log_eq {c : ℝ} (hc : 0 < c) :
    ∃! x : ℝ, 1 < x ∧ x * Real.log x = c := by
  refine ⟨Real.invMulLog c, ?_, ?_⟩
  · rw [Real.invMulLog_apply]
    exact ⟨Real.one_lt_div_lambertW hc, Real.div_lambertW_mul_log hc⟩
  · rintro y ⟨hy1, hyeq⟩
    rw [Real.invMulLog_apply]
    exact (Real.mulLog_eq_iff_eq_div_lambertW hc hy1).mp hyeq

/-- Continuous balls-and-bins approximation `W_0(q, d)` from `\eqref{eq:W_0def}`:
`x / (10 * q)` where `x > 1` satisfies `x * Real.log x = (q : ℝ) * Real.log q / d` for `2 ≤ q`
and `1 ≤ d`, `1 / 10` at `q = 1` and `1 ≤ d`, and `0` outside the domain `1 ≤ q, 1 ≤ d`. -/
noncomputable def ballsBinsApprox (q d : ℕ) : ℝ :=
  if 2 ≤ q ∧ 1 ≤ d then Real.invMulLog ((q : ℝ) * Real.log q / d) / (10 * q)
  else if q = 1 ∧ 1 ≤ d then 1 / 10 else 0

/-- Unapplied definitional unfolding of `ballsBinsApprox`. -/
theorem ballsBinsApprox_def :
    ballsBinsApprox = fun q d : ℕ ↦
      if 2 ≤ q ∧ 1 ≤ d then Real.invMulLog ((q : ℝ) * Real.log q / d) / (10 * q)
      else if q = 1 ∧ 1 ≤ d then 1 / 10 else 0 := by rfl

/-- Applied definitional formula for `ballsBinsApprox`. -/
theorem ballsBinsApprox_apply (q d : ℕ) :
    ballsBinsApprox q d =
      if 2 ≤ q ∧ 1 ≤ d then Real.invMulLog ((q : ℝ) * Real.log q / d) / (10 * q)
      else if q = 1 ∧ 1 ≤ d then 1 / 10 else 0 := by rfl

/-- Formula for `ballsBinsApprox q d` when `2 ≤ q` and `1 ≤ d`. -/
theorem ballsBinsApprox_of_two_le {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ballsBinsApprox q d = Real.invMulLog ((q : ℝ) * Real.log q / d) / (10 * q) := by
  rw [ballsBinsApprox_apply]
  split_ifs with h
  · rfl
  all_goals exact absurd ⟨hq, hd⟩ h

/-! ### Characterizations and basic bounds -/

/-- If `x > 1` solves `x * Real.log x = q * Real.log q / d` for `2 ≤ q` and `1 ≤ d`, then
`ballsBinsApprox q d = x / (10 * q)`. -/
theorem ballsBinsApprox_eq_div_of_mul_log_eq {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) {x : ℝ}
    (hx1 : 1 < x) (hxeq : x * Real.log x = (q : ℝ) * Real.log q / d) :
    ballsBinsApprox q d = x / (10 * q) := by
  have hc : 0 < (q : ℝ) * Real.log q / d := mul_log_div_pos hq hd
  rw [ballsBinsApprox_of_two_le hq hd, Real.invMulLog_apply,
    ← (Real.mulLog_eq_iff_eq_div_lambertW hc hx1).mp hxeq]

/-- For `2 ≤ q` and `1 ≤ d`, `x := 10 * q * ballsBinsApprox q d` satisfies `1 < x` and
`x * Real.log x = q * Real.log q / d`. -/
theorem ballsBinsApprox_mul_log {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    let x := 10 * (q : ℝ) * ballsBinsApprox q d
    1 < x ∧ x * Real.log x = (q : ℝ) * Real.log q / d := by
  have hc : 0 < (q : ℝ) * Real.log q / d := mul_log_div_pos hq hd
  have hq0 : (0 : ℝ) < q := by positivity
  have hx : 10 * (q : ℝ) * ballsBinsApprox q d =
      ((q : ℝ) * Real.log q / d) / Real.lambertW ((q : ℝ) * Real.log q / d) := by
    rw [ballsBinsApprox_of_two_le hq hd, Real.invMulLog_apply]
    field_simp [hq0.ne']
  dsimp only
  rw [hx]
  exact ⟨Real.one_lt_div_lambertW hc, Real.div_lambertW_mul_log hc⟩

/-- At `q = 1` and `1 ≤ d`, `ballsBinsApprox 1 d = 1 / 10`. -/
theorem ballsBinsApprox_one_left {d : ℕ} (hd : 1 ≤ d) : ballsBinsApprox 1 d = 1 / 10 := by
  rw [ballsBinsApprox_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd ⟨rfl, hd⟩ h2

/-- At `1 ≤ q` and `d = 1`, `ballsBinsApprox q 1 = 1 / 10`. -/
theorem ballsBinsApprox_one_right {q : ℕ} (hq : 1 ≤ q) : ballsBinsApprox q 1 = 1 / 10 := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · exact ballsBinsApprox_one_left le_rfl
  · have hq0 : (0 : ℝ) < q := by positivity
    rw [ballsBinsApprox_eq_div_of_mul_log_eq (x := (q : ℝ)) hq1 le_rfl (by exact_mod_cast hq1)
      (by simp only [Nat.cast_one, div_one])]
    field_simp [hq0.ne']

/-- Strict lower bound `1 / (10 * q) < ballsBinsApprox q d` for `2 ≤ q` and `1 ≤ d`. -/
theorem inv_ten_mul_lt_ballsBinsApprox {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    1 / (10 * (q : ℝ)) < ballsBinsApprox q d := by
  have hc : 0 < (q : ℝ) * Real.log q / d := mul_log_div_pos hq hd
  have hq0 : (0 : ℝ) < q := by positivity
  rw [ballsBinsApprox_of_two_le hq hd, Real.invMulLog_apply]
  exact div_lt_div_of_pos_right (Real.one_lt_div_lambertW hc) (by positivity)

/-- Lower bound `1 / (10 * q) ≤ ballsBinsApprox q d` for `1 ≤ q` and `1 ≤ d`. -/
theorem inv_ten_mul_le_ballsBinsApprox {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    1 / (10 * (q : ℝ)) ≤ ballsBinsApprox q d := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ballsBinsApprox_one_left hd]; norm_num
  · exact (inv_ten_mul_lt_ballsBinsApprox hq1 hd).le

/-- Upper bound `ballsBinsApprox q d ≤ 1 / 10` for `1 ≤ q` and `1 ≤ d`. -/
theorem ballsBinsApprox_le_one_tenth {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    ballsBinsApprox q d ≤ 1 / 10 := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ballsBinsApprox_one_left hd]
  · have hq0 : (0 : ℝ) < q := by positivity
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    obtain ⟨hx1, hxeq⟩ := ballsBinsApprox_mul_log hq1 hd
    set x : ℝ := 10 * (q : ℝ) * ballsBinsApprox q d
    have hmul_le : x * Real.log x ≤ (q : ℝ) * Real.log q := by
      rw [hxeq]
      exact div_le_self (mul_nonneg hq0.le (Real.log_nonneg (by exact_mod_cast hq))) hd1
    have hxq : x ≤ q := le_of_mul_log_le hx1.le (by exact_mod_cast hq) hmul_le
    calc
      ballsBinsApprox q d = x / (10 * (q : ℝ)) := by dsimp [x]; field_simp [hq0.ne']
      _ ≤ (q : ℝ) / (10 * (q : ℝ)) := div_le_div_of_nonneg_right hxq (by positivity)
      _ = 1 / 10 := by field_simp [hq0.ne']

/-- Nonnegativity of `ballsBinsApprox q d` for all `q, d : ℕ`. -/
theorem ballsBinsApprox_nonneg (q d : ℕ) : 0 ≤ ballsBinsApprox q d := by
  rw [ballsBinsApprox_apply]
  split_ifs with h1 h2
  · have hc : 0 < (q : ℝ) * Real.log q / d := mul_log_div_pos h1.1 h1.2
    have hlt : 1 < Real.invMulLog ((q : ℝ) * Real.log q / d) := by
      rw [Real.invMulLog_apply]; exact Real.one_lt_div_lambertW hc
    exact div_nonneg (by linarith) (by positivity)
  · norm_num
  · exact le_rfl

/-! ### Monotonicity of `W_0(q, d)` (`fact:W_0mono`) -/

/-- Monotonicity of `ballsBinsApprox q d` in `d`: decreasing in `d` for `1 ≤ q` and
`1 ≤ d₁ ≤ d₂`. -/
theorem ballsBinsApprox_mono_right {q d₁ d₂ : ℕ} (hq : 1 ≤ q) (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) :
    ballsBinsApprox q d₂ ≤ ballsBinsApprox q d₁ := by
  have hd₂ : 1 ≤ d₂ := hd₁.trans hd
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ballsBinsApprox_one_left hd₂, ballsBinsApprox_one_left hd₁]
  · have hc₂ : 0 < (q : ℝ) * Real.log q / d₂ := mul_log_div_pos hq1 hd₂
    have hc₁ : 0 < (q : ℝ) * Real.log q / d₁ := mul_log_div_pos hq1 hd₁
    have hle : (q : ℝ) * Real.log q / d₂ ≤ (q : ℝ) * Real.log q / d₁ := by
      gcongr
    rw [ballsBinsApprox_of_two_le hq1 hd₂, ballsBinsApprox_of_two_le hq1 hd₁]
    exact div_le_div_of_nonneg_right (Real.strictMonoOn_invMulLog.monotoneOn hc₂ hc₁ hle)
      (by positivity)

private lemma ratio_mul_one_add_log_div {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) :
    let f := 10 * ballsBinsApprox q d
    0 < f ∧ f < 1 ∧ f * (1 + Real.log f / Real.log q) = (d : ℝ)⁻¹ := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨hx1, hxeq⟩ := ballsBinsApprox_mul_log (d := d) hq (by omega)
  set x : ℝ := 10 * (q : ℝ) * ballsBinsApprox q d
  have hlt_mul : x * Real.log x < (q : ℝ) * Real.log q := by
    rw [hxeq]
    exact div_lt_self (mul_pos hq0 hlogq) hd1
  have hxq : x < q := by
    by_contra hqx
    have hle : Real.mulLog (q : ℝ) ≤ Real.mulLog x :=
      Real.strictMonoOn_mulLog.monotoneOn hq1.le hx1.le (not_lt.mp hqx)
    rw [Real.mulLog_apply, Real.mulLog_apply] at hle
    exact absurd hle (not_le.mpr hlt_mul)
  have hf_eq : 10 * ballsBinsApprox q d = x / q := by
    dsimp [x]; field_simp [hq0.ne']
  set f : ℝ := 10 * ballsBinsApprox q d
  have hf0 : 0 < f := by rw [hf_eq]; exact div_pos (by linarith) hq0
  have hf1 : f < 1 := by rw [hf_eq, div_lt_one hq0]; exact hxq
  have hxfq : x = f * q := by rw [hf_eq]; field_simp [hq0.ne']
  have hlogx : Real.log x = Real.log f + Real.log q := by
    rw [hxfq, Real.log_mul hf0.ne' hq0.ne']
  have hid : f * (1 + Real.log f / Real.log q) = (d : ℝ)⁻¹ := by
    have hmul : (q : ℝ) * Real.log q * (f * (1 + Real.log f / Real.log q)) =
        (q : ℝ) * Real.log q * (d : ℝ)⁻¹ := by
      calc
        (q : ℝ) * Real.log q * (f * (1 + Real.log f / Real.log q))
            = (f * q) * (Real.log f + Real.log q) := by field_simp [hlogq.ne']; ring
        _ = x * Real.log x := by rw [← hxfq, ← hlogx]
        _ = (q : ℝ) * Real.log q / d := hxeq
        _ = (q : ℝ) * Real.log q * (d : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    exact mul_left_cancel₀ (mul_pos hq0 hlogq).ne' hmul
  exact ⟨hf0, hf1, hid⟩

/-- Monotonicity of `ballsBinsApprox q d` in `q`: decreasing in `q` for `1 ≤ q₁ ≤ q₂` and
`1 ≤ d` (`fact:W_0mono`). -/
theorem ballsBinsApprox_mono_left {q₁ q₂ d : ℕ} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (hd : 1 ≤ d) :
    ballsBinsApprox q₂ d ≤ ballsBinsApprox q₁ d := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · exact le_rfl
  rcases eq_or_lt_of_le hq₁ with rfl | hq₁_gt
  · rw [ballsBinsApprox_one_left hd]
    exact ballsBinsApprox_le_one_tenth (hq₁.trans hq) hd
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · rw [ballsBinsApprox_one_right (hq₁.trans hq), ballsBinsApprox_one_right hq₁]
  · have hq₂_gt : 2 ≤ q₂ := by omega
    obtain ⟨hf1_pos, hf1_lt, hid1⟩ := ratio_mul_one_add_log_div hq₁_gt hd_gt
    obtain ⟨hf2_pos, hf2_lt, hid2⟩ := ratio_mul_one_add_log_div hq₂_gt hd_gt
    set f₁ : ℝ := 10 * ballsBinsApprox q₁ d
    set f₂ : ℝ := 10 * ballsBinsApprox q₂ d
    by_contra hnot
    have hf_lt : f₁ < f₂ := by dsimp [f₁, f₂]; linarith [not_le.mp hnot]
    have hlogq1 : 0 < Real.log q₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < q₁))
    have hlogq2 : 0 < Real.log q₂ := Real.log_pos (by exact_mod_cast (by omega : 1 < q₂))
    have hlogq_lt : Real.log q₁ < Real.log q₂ :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hq_lt)
    have hlogf_lt : Real.log f₁ < Real.log f₂ := Real.log_lt_log hf1_pos hf_lt
    have hlogf2_neg : Real.log f₂ < 0 := Real.log_neg hf2_pos hf2_lt
    have hstep1 : Real.log f₁ / Real.log q₁ < Real.log f₂ / Real.log q₁ :=
      div_lt_div_of_pos_right hlogf_lt hlogq1
    have hstep2 : Real.log f₂ / Real.log q₁ < Real.log f₂ / Real.log q₂ := by
      rw [← sub_pos]
      have hdiff : Real.log f₂ / Real.log q₂ - Real.log f₂ / Real.log q₁ =
          (-Real.log f₂) * (Real.log q₂ - Real.log q₁) / (Real.log q₁ * Real.log q₂) := by
        field_simp [hlogq1.ne', hlogq2.ne']; ring
      rw [hdiff]
      exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hlogq1 hlogq2)
    have hfac_lt : 1 + Real.log f₁ / Real.log q₁ < 1 + Real.log f₂ / Real.log q₂ := by linarith
    have hfac1_pos : 0 < 1 + Real.log f₁ / Real.log q₁ := by
      have hd_inv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
      rw [← hid1] at hd_inv
      exact (mul_pos_iff_of_pos_left hf1_pos).mp hd_inv
    have hprod_lt : f₁ * (1 + Real.log f₁ / Real.log q₁) < f₂ * (1 + Real.log f₂ / Real.log q₂) :=
      mul_lt_mul'' hf_lt hfac_lt hf1_pos.le hfac1_pos.le
    linarith [hid1, hid2]

/-- Joint monotonicity of `W_0(q, d)` (`fact:W_0mono`): decreasing in both `q` and `d`. -/
theorem fact_W_0_mono {q₁ q₂ d₁ d₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (hd₁ : 1 ≤ d₁)
    (hd : d₁ ≤ d₂) : ballsBinsApprox q₂ d₂ ≤ ballsBinsApprox q₁ d₁ :=
  (ballsBinsApprox_mono_left hq₁ hq (hd₁.trans hd)).trans
    (ballsBinsApprox_mono_right hq₁ hd₁ hd)

/-! ### Quantitative lower bound in terms of `λ` (`fact:lambdaballsunified`) -/

private lemma lambda_log_bound {c K lam : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hK0 : 0 < K)
    (hK25 : K ≤ 25) (hlam0 : 0 < lam) (hlam : lam < (2 : ℝ) ^ (-400 : ℝ)) :
    1200 * lam ^ ((1 : ℝ) / 10) * Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10)) ≤ 1 := by
  set s : ℝ := lam ^ (-(1 / 20 : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hlam0 _
  have hs20 : s ^ (20 : ℕ) = lam⁻¹ := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    norm_num
    exact Real.rpow_neg_one lam
  have hs2 : s ^ (2 : ℕ) = (lam ^ ((1 : ℝ) / 10))⁻¹ := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    norm_num
    exact Real.rpow_neg hlam0.le ((1 : ℝ) / 10)
  have hs38 : s ^ (38 : ℕ) = (lam ^ ((19 : ℝ) / 10))⁻¹ := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    norm_num
    exact Real.rpow_neg hlam0.le ((19 : ℝ) / 10)
  have hlam_inv : (2 : ℝ) ^ (400 : ℕ) < s ^ (20 : ℕ) := by
    have hpow : (2 : ℝ) ^ (-400 : ℝ) = ((2 : ℝ) ^ (400 : ℕ))⁻¹ := by
      rw [show (-400 : ℝ) = -((400 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hs20]
    rw [hpow] at hlam
    have h1 := (inv_lt_inv₀ (by positivity) hlam0).mpr hlam
    rwa [inv_inv] at h1
  have hs_gt : (1048576 : ℝ) < s := by
    have h400 : ((2 : ℝ) ^ (20 : ℕ)) ^ (20 : ℕ) = (2 : ℝ) ^ (400 : ℕ) := by
      rw [← pow_mul]
    have hlt := lt_of_pow_lt_pow_left₀ 20 hs_pos.le (h400.symm ▸ hlam_inv)
    linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
  have hnum_le : 1200 * c * K ≤ s := by
    have h1 : 1200 * c * K ≤ 30000 := by nlinarith
    linarith
  have harg_pos : 0 < 1200 * c * K / lam ^ ((19 : ℝ) / 10) := by positivity
  have harg_le : 1200 * c * K / lam ^ ((19 : ℝ) / 10) ≤ s ^ (39 : ℕ) := by
    rw [div_eq_mul_inv, ← hs38]
    calc
      1200 * c * K * s ^ (38 : ℕ) ≤ s * s ^ (38 : ℕ) :=
        mul_le_mul_of_nonneg_right hnum_le (pow_nonneg hs_pos.le 38)
      _ = s ^ (39 : ℕ) := by ring
  have hlog_le : Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10)) ≤ 39 * s := by
    calc
      Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10)) ≤ Real.log (s ^ (39 : ℕ)) :=
        Real.log_le_log harg_pos harg_le
      _ = 39 * Real.log s := by rw [Real.log_pow]; norm_num
      _ ≤ 39 * (s - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
      _ ≤ 39 * s := by linarith
  have hlam_pow : lam ^ ((1 : ℝ) / 10) = (s ^ (2 : ℕ))⁻¹ := by rw [hs2, inv_inv]
  calc
    1200 * lam ^ ((1 : ℝ) / 10) * Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10))
        ≤ 1200 * lam ^ ((1 : ℝ) / 10) * (39 * s) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 46800 / s := by rw [hlam_pow]; field_simp [hs_pos.ne']; ring
    _ ≤ 1 := by rw [div_le_one hs_pos]; linarith

/-- General quantitative lower bound on `ballsBinsApprox q d` (`fact:lambdaballsunified`)
for any parameter `1 ≤ K ≤ 25` in the upper bound `q ≤ K * r / lam`. -/
theorem fact_lambda_balls_unified_of_le {K : ℝ} (hK1 : 1 ≤ K) (hK25 : K ≤ 25) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {r q d : ℕ}, 2 ≤ r → ∀ {lam : ℝ}, 0 < lam → lam < lam₀ →
        1 ≤ d → (d : ℝ) = lam * r * Real.log r →
        1 ≤ q → (q : ℝ) ≤ K * r / lam →
        120 / (lam ^ ((9 : ℝ) / 10) * r) ≤ ballsBinsApprox q d := by
  refine ⟨(2 : ℝ) ^ (-400 : ℝ), by positivity, ?_, ?_⟩
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  · intro r q d hr lam hlam0 hlam hd1 hd_eq hq1 hq_le
    have hr0 : (0 : ℝ) < r := by positivity
    have hlogr : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
    have hlam_half : lam < 1 / 2 := by
      have hle : (2 : ℝ) ^ (-400 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact hlam.trans_le (hle.trans_eq (by norm_num))
    set y : ℝ := K * (r : ℝ) / lam
    have hy_ge2 : 2 ≤ y := by
      dsimp [y]
      rw [le_div_iff₀ hlam0]
      have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      nlinarith
    have hy0 : 0 < y := by linarith
    set q₀ : ℕ := Nat.floor y
    have hqq₀ : q ≤ q₀ := Nat.le_floor hq_le
    have hq₀2 : 2 ≤ q₀ := Nat.le_floor hy_ge2
    have hq₀_le : (q₀ : ℝ) ≤ y := Nat.floor_le hy0.le
    have hq₀_gt : y / 2 < (q₀ : ℝ) := by
      have hsub := Nat.sub_one_lt_floor y
      linarith
    set c : ℝ := (q₀ : ℝ) / y
    have hc_half : 1 / 2 < c := by
      dsimp [c]; rw [lt_div_iff₀ hy0]; linarith
    have hc0 : 0 < c := by linarith
    have hc1 : c ≤ 1 := by
      dsimp [c]; exact div_le_one_of_le₀ hq₀_le hy0.le
    have hq₀_eq : (q₀ : ℝ) = c * K * (r : ℝ) / lam := by
      dsimp [c, y]; field_simp [hy0.ne', hlam0.ne']
    have hmono : ballsBinsApprox q₀ d ≤ ballsBinsApprox q d :=
      ballsBinsApprox_mono_left hq1 hqq₀ hd1
    have hq₀0 : (0 : ℝ) < q₀ := by positivity
    obtain ⟨hx₀1, hx₀_eq⟩ := ballsBinsApprox_mul_log hq₀2 hd1
    set x₀ : ℝ := 10 * (q₀ : ℝ) * ballsBinsApprox q₀ d
    set x' : ℝ := 1200 * (q₀ : ℝ) / (lam ^ ((9 : ℝ) / 10) * (r : ℝ))
    have hx'_eq : x' = 1200 * c * K / lam ^ ((19 : ℝ) / 10) := by
      have hlam_mul : lam * lam ^ ((9 : ℝ) / 10) = lam ^ ((19 : ℝ) / 10) := by
        calc
          lam * lam ^ ((9 : ℝ) / 10) = lam ^ (1 : ℝ) * lam ^ ((9 : ℝ) / 10) := by
            rw [Real.rpow_one]
          _ = lam ^ (1 + (9 : ℝ) / 10) := (Real.rpow_add hlam0 _ _).symm
          _ = lam ^ ((19 : ℝ) / 10) := by norm_num
      dsimp [x']
      rw [hq₀_eq, ← hlam_mul]
      field_simp [hlam0.ne', hr0.ne', (Real.rpow_pos_of_pos hlam0 ((9 : ℝ) / 10)).ne']
    have hlam_pow_le1 : lam ^ ((19 : ℝ) / 10) ≤ 1 :=
      Real.rpow_le_one hlam0.le (by linarith) (by norm_num)
    have hx'1 : 1 < x' := by
      rw [hx'_eq]
      have hnum : 600 < 1200 * c * K := by nlinarith
      have hdiv : 600 < 1200 * c * K / lam ^ ((19 : ℝ) / 10) := by
        rw [lt_div_iff₀ (Real.rpow_pos_of_pos hlam0 _)]; nlinarith
      linarith
    have hscale_eq : x' = ((q₀ : ℝ) / (lam * (r : ℝ))) * (1200 * lam ^ ((1 : ℝ) / 10)) := by
      have hlam_split : lam ^ ((1 : ℝ) / 10) * lam ^ ((9 : ℝ) / 10) = lam := by
        rw [← Real.rpow_add hlam0]; norm_num
      dsimp [x']
      calc
        1200 * (q₀ : ℝ) / (lam ^ ((9 : ℝ) / 10) * (r : ℝ))
            = 1200 * (q₀ : ℝ) * lam ^ ((1 : ℝ) / 10) /
                (lam ^ ((1 : ℝ) / 10) * lam ^ ((9 : ℝ) / 10) * (r : ℝ)) := by
              field_simp [(Real.rpow_pos_of_pos hlam0 _).ne', hr0.ne']
        _ = ((q₀ : ℝ) / (lam * (r : ℝ))) * (1200 * lam ^ ((1 : ℝ) / 10)) := by
              rw [hlam_split]; ring
    have hcK_gt1 : 1 < c * K / lam := by
      rw [lt_div_iff₀ hlam0]
      nlinarith
    have hlog_cK : 0 < Real.log (c * K / lam) := Real.log_pos hcK_gt1
    have hrhs_ge : (q₀ : ℝ) / (lam * (r : ℝ)) ≤ x₀ * Real.log x₀ := by
      have hlog_q₀ : Real.log (q₀ : ℝ) = Real.log (c * K / lam) + Real.log r := by
        have hq₀_prod : (q₀ : ℝ) = (c * K / lam) * (r : ℝ) := by
          rw [hq₀_eq]; ring
        rw [hq₀_prod, Real.log_mul (by positivity) hr0.ne']
      rw [hx₀_eq, hd_eq, hlog_q₀]
      have hfac : 1 ≤ 1 + Real.log (c * K / lam) / Real.log r := by
        linarith [div_nonneg hlog_cK.le hlogr.le]
      calc
        (q₀ : ℝ) / (lam * (r : ℝ))
            ≤ ((q₀ : ℝ) / (lam * (r : ℝ))) * (1 + Real.log (c * K / lam) / Real.log r) :=
              le_mul_of_one_le_right (by positivity) hfac
        _ = (q₀ : ℝ) * (Real.log (c * K / lam) + Real.log r) / (lam * r * Real.log r) := by
              field_simp [hlam0.ne', hr0.ne', hlogr.ne']; ring
    have hlhs_le : x' * Real.log x' ≤ (q₀ : ℝ) / (lam * (r : ℝ)) := by
      have hbd := lambda_log_bound hc0 hc1 (by linarith) hK25 hlam0 hlam
      have hx'mul : x' * Real.log x' = ((q₀ : ℝ) / (lam * (r : ℝ))) *
          (1200 * lam ^ ((1 : ℝ) / 10) *
            Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10))) := by
        rw [← mul_assoc]
        exact congrArg₂ (· * ·) hscale_eq (congrArg Real.log hx'_eq)
      calc
        x' * Real.log x' = ((q₀ : ℝ) / (lam * (r : ℝ))) *
            (1200 * lam ^ ((1 : ℝ) / 10) *
              Real.log (1200 * c * K / lam ^ ((19 : ℝ) / 10))) := hx'mul
        _ ≤ ((q₀ : ℝ) / (lam * (r : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (q₀ : ℝ) / (lam * (r : ℝ)) := mul_one _
    have hx'_le_x₀ : x' ≤ x₀ := le_of_mul_log_le hx'1.le hx₀1.le (hlhs_le.trans hrhs_ge)
    have hfin : 120 / (lam ^ ((9 : ℝ) / 10) * (r : ℝ)) ≤ ballsBinsApprox q₀ d := by
      have hl : 120 / (lam ^ ((9 : ℝ) / 10) * (r : ℝ)) = x' / (10 * q₀) := by
        dsimp [x']; field_simp [hq₀0.ne', hr0.ne', (Real.rpow_pos_of_pos hlam0 _).ne']; ring
      have hr_eq : ballsBinsApprox q₀ d = x₀ / (10 * q₀) := by
        dsimp [x₀]; field_simp [hq₀0.ne']
      rw [hl, hr_eq]
      exact div_le_div_of_nonneg_right hx'_le_x₀ (by positivity)
    exact hfin.trans hmono

/-- Quantitative lower bound on `W_0(q, d)` (`fact:lambdaballsunified`, `main.tex:409-412`):
there exists `0 < λ₀ < 1` such that for `r ≥ 2`, `0 < lam < λ₀`, `1 ≤ d` with
`d = lam * r * log r`, and `1 ≤ q ≤ 20 * r / lam`, we have `120 / (lam^(9/10) * r) ≤ W_0(q, d)`. -/
theorem fact_lambda_balls_unified :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {r q d : ℕ}, 2 ≤ r → ∀ {lam : ℝ}, 0 < lam → lam < lam₀ →
        1 ≤ d → (d : ℝ) = lam * r * Real.log r →
        1 ≤ q → (q : ℝ) ≤ 20 * r / lam →
        120 / (lam ^ ((9 : ℝ) / 10) * r) ≤ ballsBinsApprox q d :=
  fact_lambda_balls_unified_of_le (K := 20) (by norm_num) (by norm_num)

/-- Quantitative lower bound on `W_0(q, d)` with `K = 25` for use in `lem:main` (`main.tex:502`,
where `q ≤ 22 * r / lam`). -/
theorem fact_lambda_balls_unified_25 :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 ∧
      ∀ {r q d : ℕ}, 2 ≤ r → ∀ {lam : ℝ}, 0 < lam → lam < lam₀ →
        1 ≤ d → (d : ℝ) = lam * r * Real.log r →
        1 ≤ q → (q : ℝ) ≤ 25 * r / lam →
        120 / (lam ^ ((9 : ℝ) / 10) * r) ≤ ballsBinsApprox q d :=
  fact_lambda_balls_unified_of_le (K := 25) (by norm_num) (by norm_num)

end

end Papers.arxiv_2511_16656
