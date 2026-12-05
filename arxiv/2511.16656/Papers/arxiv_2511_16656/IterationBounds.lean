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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iteration Bounds and Deleted-Vertex Control (`sec:main-pf`)

Formalization of the analytic iteration bounds and deleted-vertex count estimates from Section 5
(`sec:main-pf`, `main.tex:550-609`) of `arXiv:2511.16656` (v2), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2511_16656.claim_ci`: progression `β_n^(9/10) ≤ β₀^(9/10) - 8 n / r`
  (`claim:ci`, `main.tex:550-568`).
* `Papers.arxiv_2511_16656.corollary_iteration_stop`: stopping bound `t ≤ r / 8`
  (`main.tex:570-575`).
* `Papers.arxiv_2511_16656.claim_deleted_vertices_le`: total deleted-vertex bound
  `∑ i < t, |V_i| ≤ r k / 10` (`main.tex:579-609`).
-/

namespace Papers.arxiv_2511_16656

public section

private lemma one_sub_rpow_four_fifths_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ ((4 : ℝ) / 5) ≤ 1 - (4 / 5 : ℝ) * x := by
  have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  set u : ℝ := (1 - x) ^ ((1 : ℝ) / 5)
  have hu5 : u ^ (5 : ℕ) = 1 - x := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have hu4 : u ^ (4 : ℕ) = (1 - x) ^ ((4 : ℝ) / 5) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have : 0 ≤ u := Real.rpow_nonneg hy0 _
  have hpoly : 0 ≤ (u - 1) ^ 2 * (4 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1) := by positivity
  rw [← hu4]; linarith

private lemma one_sub_rpow_one_ninth_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ ((1 : ℝ) / 9) ≤ 1 - (1 / 9 : ℝ) * x := by
  have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  set u : ℝ := (1 - x) ^ ((1 : ℝ) / 9)
  have hu9 : u ^ (9 : ℕ) = 1 - x := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have : 0 ≤ u := Real.rpow_nonneg hy0 _
  have hpoly : 0 ≤ (u - 1) ^ 2 *
      (u ^ 7 + 2 * u ^ 6 + 3 * u ^ 5 + 4 * u ^ 4 + 5 * u ^ 3 + 6 * u ^ 2 + 7 * u + 8) := by
    positivity
  linarith

private lemma sub_div_rpow_eight_ninths_le {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a - b) / a ^ ((8 : ℝ) / 9) ≤ 9 * (a ^ ((1 : ℝ) / 9) - b ^ ((1 : ℝ) / 9)) := by
  have hbern := one_sub_rpow_one_ninth_le
    (sub_nonneg.mpr ((div_le_one ha).mpr hba)) (sub_le_self 1 (div_nonneg hb0 ha.le))
  rw [show 1 - (1 - b / a) = b / a by ring, Real.div_rpow hb0 ha.le] at hbern
  have ha19 : 0 < a ^ ((1 : ℝ) / 9) := Real.rpow_pos_of_pos ha _
  have ha89 : 0 < a ^ ((8 : ℝ) / 9) := Real.rpow_pos_of_pos ha _
  have hmul : b ^ ((1 : ℝ) / 9) ≤ a ^ ((1 : ℝ) / 9) * (1 - (1 / 9 : ℝ) * (1 - b / a)) :=
    ((div_le_iff₀ ha19).mp hbern).trans_eq (mul_comm _ _)
  have ha_split : a = a ^ ((1 : ℝ) / 9) * a ^ ((8 : ℝ) / 9) := by
    rw [← Real.rpow_add ha]; norm_num
  have halg : a ^ ((1 : ℝ) / 9) * (1 - b / a) = (a - b) / a ^ ((8 : ℝ) / 9) := by
    rw [show 1 - b / a = (a - b) / a by field_simp [ha.ne']]
    calc a ^ ((1 : ℝ) / 9) * ((a - b) / a)
        = a ^ ((1 : ℝ) / 9) * ((a - b) / (a ^ ((1 : ℝ) / 9) * a ^ ((8 : ℝ) / 9))) := by
          conv_lhs => rhs; rhs; rw [ha_split]
      _ = (a - b) / a ^ ((8 : ℝ) / 9) := by field_simp [ha19.ne', ha89.ne']
  linarith

/-- Lower bound `1 ≤ Real.log r` for `2 ^ 200 ≤ r`. -/
theorem one_le_log_of_two_pow_200 {r : ℕ} (hr : 2 ^ 200 ≤ r) : 1 ≤ Real.log r := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at hneg
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hneg hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith
  have hexp1 : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.le_log_iff_exp_le (by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr)).mpr <|
    hexp1.le.trans (by exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 200) hr)

private lemma ten_div_beta_rpow_mul_le {r : ℕ} {β : ℝ} (hr : 2 ^ 200 ≤ r)
    (hβ : 1 / ((r : ℝ) * Real.log r) ≤ β) : 10 / (β ^ ((9 : ℝ) / 10) * r) ≤ 1 / 4 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr
  have hlog1 : 1 ≤ Real.log r := one_le_log_of_two_pow_200 hr
  have hlog_pos : 0 < Real.log r := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  set t : ℝ := (r : ℝ) ^ ((1 : ℝ) / 20)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
  have ht20 : t ^ (20 : ℕ) = (r : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have ht2 : t ^ (2 : ℕ) = (r : ℝ) ^ ((1 : ℝ) / 10) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have ht_ge : (1024 : ℝ) ≤ t := le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) ht_pos.le <| by
    rw [ht20, show (1024 : ℝ) ^ (20 : ℕ) = ((2 ^ 200 : ℕ) : ℝ) by push_cast; norm_num]
    exact_mod_cast hr
  have h40 : 40 * (Real.log r) ^ ((9 : ℝ) / 10) ≤ (r : ℝ) ^ ((1 : ℝ) / 10) := by
    have hlog_le : Real.log r ≤ 20 * t := by
      have := Real.log_le_sub_one_of_pos ht_pos
      calc Real.log r = Real.log (t ^ (20 : ℕ)) := by rw [ht20]
        _ = 20 * Real.log t := by rw [Real.log_pow]; norm_num
        _ ≤ 20 * t := by linarith
    have := (Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : ((9 : ℝ) / 10) ≤ 1)).trans_eq
      (Real.rpow_one _)
    nlinarith
  have hprod1 : (1 : ℝ) ≤ β ^ ((9 : ℝ) / 10) *
      ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) := by
    have h2 := (Real.one_rpow ((9 : ℝ) / 10)).symm.trans_le (Real.rpow_le_rpow (by norm_num)
      ((div_le_iff₀ (by positivity)).mp hβ) (by norm_num))
    rwa [Real.mul_rpow hβ_pos.le (by positivity), Real.mul_rpow hr_pos.le hlog_pos.le] at h2
  have h40_mul : 40 * ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) ≤
      β ^ ((9 : ℝ) / 10) * r * ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10)) :=
    calc _ = (r : ℝ) ^ ((9 : ℝ) / 10) * (40 * (Real.log r) ^ ((9 : ℝ) / 10)) := by ring
      _ ≤ (r : ℝ) ^ ((9 : ℝ) / 10) * (r : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left h40 (by positivity)
      _ = r * 1 := by rw [← Real.rpow_add hr_pos]; norm_num
      _ ≤ r * (β ^ ((9 : ℝ) / 10) *
            ((r : ℝ) ^ ((9 : ℝ) / 10) * (Real.log r) ^ ((9 : ℝ) / 10))) :=
          mul_le_mul_of_nonneg_left hprod1 hr_pos.le
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]; linarith [le_of_mul_le_mul_right h40_mul (by positivity)]

-- Source correspondence: `\label{claim:ci}` (`main.tex:550-568`)
/-- Iteration bound on `β_n` (`claim:ci`, `main.tex:550-568`): under
`c_{j+1} ≤ c_j (1 - 10 / (β_j^(9/10) r))` and `1 / (r log r) ≤ β_j` for all `j < n`,
`β_n^(9/10) ≤ β₀^(9/10) - 8 n / r`. -/
theorem claim_ci {β₀ c₀ : ℝ} (hβ₀_pos : 0 < β₀) (_hβ₀_le : β₀ ≤ 1) (hc₀_pos : 0 < c₀)
    {r n : ℕ} (hr : 2 ^ 200 ≤ r) (c : ℕ → ℝ) (hc_nonneg : ∀ j, 0 ≤ c j) (hc0 : c 0 ≤ c₀)
    (hstep : ∀ j < n, let βj := β₀ * (c j / c₀) ^ ((8 : ℝ) / 9)
      1 / ((r : ℝ) * Real.log r) ≤ βj ∧
        c (j + 1) ≤ c j * (1 - 10 / (βj ^ ((9 : ℝ) / 10) * r))) :
    (β₀ * (c n / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) ≤
      β₀ ^ ((9 : ℝ) / 10) - 8 * (n : ℝ) / r := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 200) hr
  have hpow_rw : ∀ m : ℕ, (β₀ * (c m / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) =
      β₀ ^ ((9 : ℝ) / 10) * (c m / c₀) ^ ((4 : ℝ) / 5) := fun m ↦ by
    rw [Real.mul_rpow hβ₀_pos.le (Real.rpow_nonneg (div_nonneg (hc_nonneg m) hc₀_pos.le) _),
      ← Real.rpow_mul (div_nonneg (hc_nonneg m) hc₀_pos.le),
      show ((8 : ℝ) / 9) * ((9 : ℝ) / 10) = (4 : ℝ) / 5 by norm_num]
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_div, sub_zero]
    exact Real.rpow_le_rpow (mul_nonneg hβ₀_pos.le (Real.rpow_nonneg
      (div_nonneg (hc_nonneg 0) hc₀_pos.le) _)) (mul_le_of_le_one_right hβ₀_pos.le
        (Real.rpow_le_one (div_nonneg (hc_nonneg 0) hc₀_pos.le) ((div_le_one hc₀_pos).mpr hc0)
          (by norm_num))) (by norm_num)
  | succ n ih =>
    have ih' := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    obtain ⟨hβn_lo, hc_step⟩ := hstep n (Nat.lt_succ_self n)
    set βn : ℝ := β₀ * (c n / c₀) ^ ((8 : ℝ) / 9)
    have hlog_pos : 0 < Real.log r := by linarith [one_le_log_of_two_pow_200 hr]
    have hβn_pos : 0 < βn := lt_of_lt_of_le (by positivity) hβn_lo
    set x : ℝ := 10 / (βn ^ ((9 : ℝ) / 10) * r)
    have hx1 : x ≤ 1 := (ten_div_beta_rpow_mul_le hr hβn_lo).trans (by norm_num)
    have h45 : (c (n + 1) / c₀) ^ ((4 : ℝ) / 5) ≤
        (c n / c₀) ^ ((4 : ℝ) / 5) * (1 - (4 / 5 : ℝ) * x) :=
      (Real.rpow_le_rpow (div_nonneg (hc_nonneg (n + 1)) hc₀_pos.le)
        (by simpa [mul_div_right_comm] using div_le_div_of_nonneg_right hc_step hc₀_pos.le)
        (by norm_num)).trans ((Real.mul_rpow (div_nonneg (hc_nonneg n) hc₀_pos.le)
          (sub_nonneg.mpr hx1)).le.trans (mul_le_mul_of_nonneg_left
            (one_sub_rpow_four_fifths_le (by positivity) hx1)
            (Real.rpow_nonneg (div_nonneg (hc_nonneg n) hc₀_pos.le) _)))
    have hβn1 : (β₀ * (c (n + 1) / c₀) ^ ((8 : ℝ) / 9)) ^ ((9 : ℝ) / 10) ≤
        βn ^ ((9 : ℝ) / 10) - 8 / (r : ℝ) := by
      rw [hpow_rw (n + 1)]
      have h1 := mul_le_mul_of_nonneg_left h45 (Real.rpow_nonneg hβ₀_pos.le ((9 : ℝ) / 10))
      rw [← mul_assoc, ← hpow_rw n] at h1
      refine h1.trans_eq ?_; dsimp [x]
      have hβ910 : βn ^ ((9 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hβn_pos _).ne'
      field_simp [hβ910, hr_pos.ne']; ring
    have heq_n1 : 8 * ((n + 1 : ℕ) : ℝ) / r = 8 * (n : ℝ) / r + 8 / r := by push_cast; ring
    linarith

-- Source correspondence: Corollary (`main.tex:570-575`)
/-- Stopping bound for the iteration (`main.tex:570-575`): since `0 ≤ β_t` and `β₀ < 1`,
`β_t^(9/10) ≤ β₀^(9/10) - 8 t / r` forces `t ≤ r / 8`. -/
theorem corollary_iteration_stop {β₀ β_t : ℝ} (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1)
    (hβt_nonneg : 0 ≤ β_t) {r t : ℕ} (hr_pos : 0 < r)
    (hle : β_t ^ ((9 : ℝ) / 10) ≤ β₀ ^ ((9 : ℝ) / 10) - 8 * (t : ℝ) / r) :
    (t : ℝ) ≤ (r : ℝ) / 8 := by
  have h1 : 0 ≤ β_t ^ ((9 : ℝ) / 10) := Real.rpow_nonneg hβt_nonneg _
  have h2 : β₀ ^ ((9 : ℝ) / 10) ≤ 1 := Real.rpow_le_one hβ₀_pos.le hβ₀_lt.le (by norm_num)
  have h4 : 8 * (t : ℝ) ≤ r := (div_le_one (Nat.cast_pos.mpr hr_pos)).mp (by linarith)
  linarith

/-- Single-step potential bound for high-degree vertex deletion. -/
theorem deleted_step_bound {β₀ c₀ r k a b : ℝ} (hβ₀ : 0 < β₀) (hc₀ : 0 < c₀)
    (hr : 0 < r) (hk : 0 < k) (hlog : 0 < Real.log r) (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hineq : β₀ * (a / c₀) ^ ((8 : ℝ) / 9) * r * Real.log r ≤ (a - b) * r ^ 2 * Real.log r * k) :
    (1 : ℝ) ≤ (9 * r * k * c₀ ^ ((8 : ℝ) / 9) / β₀) *
      (a ^ ((1 : ℝ) / 9) - b ^ ((1 : ℝ) / 9)) := by
  have hineq' : β₀ * (a / c₀) ^ ((8 : ℝ) / 9) ≤ (a - b) * r * k :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hr hlog)
  rw [Real.div_rpow ha.le hc₀.le] at hineq'
  have hc89 : 0 < c₀ ^ ((8 : ℝ) / 9) := Real.rpow_pos_of_pos hc₀ _
  have ha89 : 0 < a ^ ((8 : ℝ) / 9) := Real.rpow_pos_of_pos ha _
  have h1 : (1 : ℝ) ≤ (r * k * c₀ ^ ((8 : ℝ) / 9) / β₀) * ((a - b) / a ^ ((8 : ℝ) / 9)) := by
    rw [show (r * k * c₀ ^ ((8 : ℝ) / 9) / β₀) * ((a - b) / a ^ ((8 : ℝ) / 9)) =
        ((a - b) * (r * k * c₀ ^ ((8 : ℝ) / 9))) / (β₀ * a ^ ((8 : ℝ) / 9)) by ring,
      one_le_div (mul_pos hβ₀ ha89)]
    have h2 := mul_le_mul_of_nonneg_right hineq' hc89.le
    rw [show β₀ * (a ^ ((8 : ℝ) / 9) / c₀ ^ ((8 : ℝ) / 9)) * c₀ ^ ((8 : ℝ) / 9) =
      β₀ * a ^ ((8 : ℝ) / 9) by field_simp [hc89.ne']] at h2
    linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left (sub_div_rpow_eight_ninths_le ha hb0 hba)
    (by positivity)).trans_eq (by ring))

-- Source correspondence: Claim (`main.tex:579-609`)
/-- Total deleted-vertex bound (`main.tex:579-609`): summing `d_{i,j} - d_{i,j+1}` across all
peeling steps inside rounds `0 ≤ i < t` yields `∑ i < t, v_i ≤ r k / 10`. -/
theorem claim_deleted_vertices_le {β₀ c₀ : ℝ} (hβ₀_pos : 0 < β₀) (hc₀_pos : 0 < c₀)
    (hc₀_le : c₀ ≤ (1 - (8 / 9 : ℝ)) / 10 * β₀) {r k t : ℕ} (hr_gt : 1 < r) (hk_pos : 0 < k)
    (c : ℕ → ℝ) (v : ℕ → ℕ) (d : ℕ → ℕ → ℝ)
    (hd_end : ∀ i < t, d i 0 ≤ c i ∧ d i (v i) = c (i + 1) ∧ 0 ≤ c (i + 1)) (hc0 : c 0 ≤ c₀)
    (hd_step : ∀ i < t, ∀ j < v i, 0 < d i j ∧ 0 ≤ d i (j + 1) ∧ d i (j + 1) ≤ d i j ∧
      β₀ * (d i j / c₀) ^ ((8 : ℝ) / 9) * (r : ℝ) * Real.log r ≤
        (d i j - d i (j + 1)) * (r : ℝ) ^ 2 * Real.log r * (k : ℝ)) :
    ∑ i ∈ Finset.range t, (v i : ℝ) ≤ (r : ℝ) * (k : ℝ) / 10 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hlog_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr_gt)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  set M9 : ℝ := 9 * (r : ℝ) * k * c₀ ^ ((8 : ℝ) / 9) / β₀
  have hM9_nn : 0 ≤ M9 := by positivity
  have hround : ∀ i ∈ Finset.range t,
      (v i : ℝ) ≤ M9 * ((c i) ^ ((1 : ℝ) / 9) - (c (i + 1)) ^ ((1 : ℝ) / 9)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi; obtain ⟨hd0_le, hdv_eq, hc1_nn⟩ := hd_end i hi
    rcases Nat.eq_zero_or_pos (v i) with hvi0 | hvi_pos
    · rw [hvi0, Nat.cast_zero]
      exact mul_nonneg hM9_nn
        (sub_nonneg.mpr (Real.rpow_le_rpow hc1_nn (hdv_eq ▸ hvi0 ▸ hd0_le) (by norm_num)))
    · have hsum_j := Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_range] at hj; obtain ⟨h1, h2, h3, h4⟩ := hd_step i hi j hj
        exact deleted_step_bound hβ₀_pos hc₀_pos hr_pos hk_r hlog_pos h1 h2 h3 h4
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        at hsum_j
      rw [Finset.sum_range_sub' (fun j ↦ (d i j) ^ ((1 : ℝ) / 9)) (v i), hdv_eq] at hsum_j
      exact hsum_j.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
        (Real.rpow_le_rpow (hd_step i hi 0 hvi_pos).1.le hd0_le (by norm_num)) _) hM9_nn)
  have hsum_i := Finset.sum_le_sum hround
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ (c i) ^ ((1 : ℝ) / 9)) t] at hsum_i
  have hc0_nn : 0 ≤ c 0 := by
    obtain ⟨hd00_le, hd0v_eq, hc1_nn⟩ := hd_end 0 ht_pos
    rcases Nat.eq_zero_or_pos (v 0) with hv0 | hv0
    · rw [hv0] at hd0v_eq; exact hc1_nn.trans (hd0v_eq.symm.le.trans hd00_le)
    · exact (hd_step 0 ht_pos 0 hv0).1.le.trans hd00_le
  have hct_nn : 0 ≤ c t := by
    have := (hd_end (t - 1) (Nat.sub_lt ht_pos zero_lt_one)).2.2
    have hteq : t - 1 + 1 = t := by omega
    rwa [hteq] at this
  have hMc₀ : M9 * c₀ ^ ((1 : ℝ) / 9) ≤ (r : ℝ) * k / 10 := by
    have hsplit : c₀ ^ ((8 : ℝ) / 9) * c₀ ^ ((1 : ℝ) / 9) = c₀ := by
      rw [← Real.rpow_add hc₀_pos]; norm_num
    calc M9 * c₀ ^ ((1 : ℝ) / 9)
        = 9 * (r : ℝ) * k * (c₀ ^ ((8 : ℝ) / 9) * c₀ ^ ((1 : ℝ) / 9)) / β₀ := by dsimp [M9]; ring
      _ ≤ 9 * (r : ℝ) * k * ((1 - (8 / 9 : ℝ)) / 10 * β₀) / β₀ := by rw [hsplit]; gcongr
      _ = (r : ℝ) * k / 10 := by field_simp [hβ₀_pos.ne']; ring
  exact hsum_i.trans ((mul_le_mul_of_nonneg_left ((sub_le_self _
    (Real.rpow_nonneg hct_nn _)).trans (Real.rpow_le_rpow hc0_nn hc0 (by norm_num)))
    hM9_nn).trans hMc₀)

end

end Papers.arxiv_2511_16656
