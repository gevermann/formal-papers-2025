module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aflatoun Amouzandeh, Klaus Jansen, Lis
   Pirotton, Rob van Stee, Corinna Wambsganz, "Minimizing the Weighted Makespan with Restarts on
   a Single Machine", arXiv:2510.09589, https://arxiv.org/abs/2510.09589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Constants for Weighted Makespan with Restarts

Defines and analyzes the three cubic algebraic constants appearing in Amouzandeh et al.
(`arXiv:2510.09589`):

* `Papers.arxiv_2510_09589.R1`: the unique real root of `x ^ 3 - x ^ 2 - 1 = 0` (`≈ 1.4656`),
  governing the general lower bound (Section 2).
* `Papers.arxiv_2510_09589.R`: the unique real root of `3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0`
  (`≈ 1.3098`), governing the competitive ratio of LLW for unit-sized jobs (Section 3).
* `Papers.arxiv_2510_09589.R2`: the unique real root of `4 * x ^ 3 - x ^ 2 - 6 = 0` (`≈ 1.2344`),
  governing the lower bound for unit-sized jobs (Section 3).

Also defines the LLW threshold `llwThreshold = (2 - R) / (R - 1)` and LW-phase endpoint map
`lwPhaseEnd t = (t + 2) / R - 1`, together with the closed-form iteration identity and all
algebraic inequalities required in the lower- and upper-bound analyses.
-/

public section

namespace Papers.arxiv_2510_09589

/-! ### Constant `R1`: Unique Real Root of `x ^ 3 - x ^ 2 - 1 = 0` -/

private theorem exists_R1 :
    ∃ x : ℝ, (14655 / 10000 : ℝ) < x ∧ x < 14656 / 10000 ∧ x ^ 3 - x ^ 2 - 1 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - 1
  have hcont : ContinuousOn f (Set.Icc (14655 / 10000 : ℝ) (14656 / 10000)) :=
    (by fun_prop : Continuous f).continuousOn
  have ha : f (14655 / 10000) < 0 := by norm_num [f]
  have hb : 0 < f (14656 / 10000) := by norm_num [f]
  have h0 : (0 : ℝ) ∈ Set.Icc (f (14655 / 10000)) (f (14656 / 10000)) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc (by norm_num) hcont h0
  have hne_a : x ≠ 14655 / 10000 := fun h ↦ by rw [h] at hfx; linarith
  have hne_b : x ≠ 14656 / 10000 := fun h ↦ by rw [h] at hfx; linarith
  exact ⟨x, lt_of_le_of_ne hxIcc.1 hne_a.symm, lt_of_le_of_ne hxIcc.2 hne_b, hfx⟩

/-- The unique real root `R₁ ≈ 1.4656` of `x ^ 3 - x ^ 2 - 1 = 0`. -/
noncomputable def R1 : ℝ :=
  Classical.choose exists_R1

/-- Lower rational bound `1.4655 < R₁`. -/
theorem R1_gt : (14655 / 10000 : ℝ) < R1 :=
  (Classical.choose_spec exists_R1).1

/-- Upper rational bound `R₁ < 1.4656`. -/
theorem R1_lt : R1 < 14656 / 10000 :=
  (Classical.choose_spec exists_R1).2.1

/-- Defining cubic equation `R₁ ^ 3 - R₁ ^ 2 - 1 = 0`. -/
theorem R1_eq : R1 ^ 3 - R1 ^ 2 - 1 = 0 :=
  (Classical.choose_spec exists_R1).2.2

/-- Uniqueness of `R₁` as the sole real root of `x ^ 3 - x ^ 2 - 1 = 0`. -/
theorem R1_unique {x : ℝ} (hx : x ^ 3 - x ^ 2 - 1 = 0) : x = R1 := by
  have hsub : (x - R1) * (x ^ 2 + (R1 - 1) * x + (R1 ^ 2 - R1)) = 0 := by
    have hR1 := R1_eq
    nlinarith
  rcases mul_eq_zero.mp hsub with h | h
  · linarith
  · have h1 := R1_gt
    have hdisc : (x + (R1 - 1) / 2) ^ 2 + (3 * R1 ^ 2 - 2 * R1 - 1) / 4 = 0 := by linarith
    have hpos : 0 < (3 * R1 ^ 2 - 2 * R1 - 1) / 4 := by nlinarith
    nlinarith [sq_nonneg (x + (R1 - 1) / 2)]

/-- `1 < R₁`. -/
theorem one_lt_R1 : 1 < R1 := by linarith [R1_gt]

/-- `0 < R₁`. -/
theorem R1_pos : 0 < R1 := by linarith [R1_gt]

/-- Identity `1 / (R₁ - 1) = R₁ ^ 2`. -/
theorem inv_R1_sub_one : 1 / (R1 - 1) = R1 ^ 2 := by
  have hne : R1 - 1 ≠ 0 := by linarith [R1_gt]
  rw [div_eq_iff hne]
  linarith [R1_eq]

/-- Identity `1 / (R₁ * (R₁ - 1)) = R₁`. -/
theorem inv_R1_mul_sub_one : 1 / (R1 * (R1 - 1)) = R1 := by
  have hne : R1 * (R1 - 1) ≠ 0 := mul_ne_zero R1_pos.ne' (by linarith [R1_gt])
  rw [div_eq_iff hne]
  linarith [R1_eq]

/-! ### Constant `R`: Unique Real Root of `3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0` -/

private theorem exists_R :
    ∃ x : ℝ, (130977 / 100000 : ℝ) < x ∧ x < 130978 / 100000 ∧
      3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0 := by
  let f : ℝ → ℝ := fun x ↦ 3 * x ^ 3 - 2 * x ^ 2 - x - 2
  have hcont : ContinuousOn f (Set.Icc (130977 / 100000 : ℝ) (130978 / 100000)) :=
    (by fun_prop : Continuous f).continuousOn
  have ha : f (130977 / 100000) < 0 := by norm_num [f]
  have hb : 0 < f (130978 / 100000) := by norm_num [f]
  have h0 : (0 : ℝ) ∈ Set.Icc (f (130977 / 100000)) (f (130978 / 100000)) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc (by norm_num) hcont h0
  have hne_a : x ≠ 130977 / 100000 := fun h ↦ by rw [h] at hfx; linarith
  have hne_b : x ≠ 130978 / 100000 := fun h ↦ by rw [h] at hfx; linarith
  exact ⟨x, lt_of_le_of_ne hxIcc.1 hne_a.symm, lt_of_le_of_ne hxIcc.2 hne_b, hfx⟩

/-- The unique real root `R ≈ 1.3098` of `3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0`. -/
noncomputable def R : ℝ :=
  Classical.choose exists_R

/-- Lower rational bound `1.30977 < R`. -/
theorem R_gt : (130977 / 100000 : ℝ) < R :=
  (Classical.choose_spec exists_R).1

/-- Upper rational bound `R < 1.30978` (in particular, better than `1.3098`). -/
theorem R_lt : R < 130978 / 100000 :=
  (Classical.choose_spec exists_R).2.1

/-- Defining cubic equation `3 * R ^ 3 - 2 * R ^ 2 - R - 2 = 0`. -/
theorem R_eq : 3 * R ^ 3 - 2 * R ^ 2 - R - 2 = 0 :=
  (Classical.choose_spec exists_R).2.2

/-- Uniqueness of `R` as the sole real root of `3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0`. -/
theorem R_unique {x : ℝ} (hx : 3 * x ^ 3 - 2 * x ^ 2 - x - 2 = 0) : x = R := by
  have hsub : (x - R) * (3 * x ^ 2 + (3 * R - 2) * x + (3 * R ^ 2 - 2 * R - 1)) = 0 := by
    have hR := R_eq
    nlinarith
  rcases mul_eq_zero.mp hsub with h | h
  · linarith
  · have h1 := R_gt
    have hquad : 3 * (x + (3 * R - 2) / 6) ^ 2 + (27 * R ^ 2 - 12 * R - 16) / 12 = 0 := by
      linarith
    have hpos : 0 < (27 * R ^ 2 - 12 * R - 16) / 12 := by nlinarith
    nlinarith [sq_nonneg (x + (3 * R - 2) / 6)]

/-- The other two complex roots of `3 * z ^ 3 - 2 * z ^ 2 - z - 2 = 0` are strictly non-real. -/
theorem R_other_roots_nonreal {z : ℂ} (hz : 3 * z ^ 3 - 2 * z ^ 2 - z - 2 = 0)
    (hne : z ≠ (R : ℂ)) : z.im ≠ 0 := by
  intro him
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hz_eq] at hz hne
  have hreal : 3 * z.re ^ 3 - 2 * z.re ^ 2 - z.re - 2 = 0 := by
    have := congrArg Complex.re hz
    simpa [pow_three, pow_two] using this
  exact hne (congrArg Complex.ofReal (R_unique hreal))

/-- `1 < R`. -/
theorem one_lt_R : 1 < R := by linarith [R_gt]

/-- `0 < R`. -/
theorem R_pos : 0 < R := by linarith [R_gt]

/-- `R < 2`. -/
theorem R_lt_two : R < 2 := by linarith [R_lt]

/-- The LLW threshold time `(2 - R) / (R - 1) ≈ 2.2282`, after which LLW runs without
interruptions. -/
noncomputable def llwThreshold : ℝ :=
  (2 - R) / (R - 1)

/-- The LW-phase endpoint `t' = (t + 2) / R - 1` (equation `(1)` of the paper). -/
noncomputable def lwPhaseEnd (t : ℝ) : ℝ :=
  (t + 2) / R - 1

/-- Lower bound on `llwThreshold`. -/
theorem llwThreshold_gt : (2228 / 1000 : ℝ) < llwThreshold := by
  rw [llwThreshold, lt_div_iff₀ (by linarith [R_gt] : 0 < R - 1)]
  linarith [R_lt]

/-- Upper bound on `llwThreshold`. -/
theorem llwThreshold_lt : llwThreshold < 2229 / 1000 := by
  rw [llwThreshold, div_lt_iff₀ (by linarith [R_gt] : 0 < R - 1)]
  linarith [R_gt]

/-- `llwThreshold` is strictly positive. -/
theorem llwThreshold_pos : 0 < llwThreshold := by linarith [llwThreshold_gt]

/-- Algebraic identity `R * (lwPhaseEnd t + 1) = t + 2`. -/
theorem R_mul_lwPhaseEnd_add_one (t : ℝ) : R * (lwPhaseEnd t + 1) = t + 2 := by
  have hR : R ≠ 0 := R_pos.ne'
  unfold lwPhaseEnd
  field_simp
  ring

/-- Algebraic identity `llwThreshold * (R - 1) = 2 - R`. -/
theorem llwThreshold_mul_R_sub_one : llwThreshold * (R - 1) = 2 - R := by
  have hR1 : R - 1 ≠ 0 := by linarith [one_lt_R]
  unfold llwThreshold
  exact div_mul_cancel₀ _ hR1

/-- Tight ratio identity `(llwThreshold + 2) / (llwThreshold + 1) = R`. -/
theorem llwThreshold_add_two_div : (llwThreshold + 2) / (llwThreshold + 1) = R := by
  have hden : llwThreshold + 1 ≠ 0 := by linarith [llwThreshold_pos]
  rw [div_eq_iff hden]
  linarith [llwThreshold_mul_R_sub_one]

/-- `llwThreshold` is the fixed point of `lwPhaseEnd`. -/
theorem lwPhaseEnd_llwThreshold : lwPhaseEnd llwThreshold = llwThreshold := by
  have hR : R ≠ 0 := R_pos.ne'
  have hR1 : R - 1 ≠ 0 := by linarith [R_gt]
  unfold lwPhaseEnd llwThreshold
  field_simp
  ring

/-- `t < lwPhaseEnd t` holds iff `t < llwThreshold` (Section 3, display after equation `(1)`). -/
theorem lt_lwPhaseEnd_iff (t : ℝ) : t < lwPhaseEnd t ↔ t < llwThreshold := by
  have hR : 0 < R := R_pos
  have hR1 : 0 < R - 1 := by linarith [R_gt]
  unfold lwPhaseEnd llwThreshold
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hR, lt_div_iff₀ hR1]
  constructor <;> intro h <;> nlinarith

/-- `lwPhaseEnd` is strictly monotone. -/
theorem lwPhaseEnd_strictMono : StrictMono lwPhaseEnd := by
  intro a b hab
  unfold lwPhaseEnd
  have hR : 0 < R := R_pos
  have : (a + 2) / R < (b + 2) / R := div_lt_div_of_pos_right (by linarith) hR
  linarith

/-- Whenever `t < llwThreshold`, `lwPhaseEnd t < llwThreshold`. -/
theorem lwPhaseEnd_lt_llwThreshold {t : ℝ} (ht : t < llwThreshold) :
    lwPhaseEnd t < llwThreshold := by
  rw [← lwPhaseEnd_llwThreshold]
  exact lwPhaseEnd_strictMono ht

/-- For every `t ≥ 0`, the LW-phase ends strictly before completion time `t + 1`. -/
theorem lwPhaseEnd_lt_add_one {t : ℝ} (ht : 0 ≤ t) : lwPhaseEnd t < t + 1 := by
  unfold lwPhaseEnd
  rw [sub_lt_iff_lt_add, div_lt_iff₀ R_pos]
  nlinarith [one_lt_R]

/-- Fixed-point deviation identity: `lwPhaseEnd t - llwThreshold = (t - llwThreshold) / R`. -/
theorem lwPhaseEnd_sub_llwThreshold (t : ℝ) :
    lwPhaseEnd t - llwThreshold = (t - llwThreshold) / R := by
  have hR : R ≠ 0 := R_pos.ne'
  have hR1 : R - 1 ≠ 0 := by linarith [R_gt]
  unfold lwPhaseEnd llwThreshold
  field_simp
  ring

/-- Closed form for the `n`-fold iterate of `lwPhaseEnd`. -/
theorem lwPhaseEnd_iterate (n : ℕ) (t : ℝ) :
    lwPhaseEnd^[n] t = t / R ^ n + llwThreshold * (1 - 1 / R ^ n) := by
  induction n generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    have hR : R ≠ 0 := R_pos.ne'
    have hRm : R ^ m ≠ 0 := pow_ne_zero m hR
    have hR1 : R - 1 ≠ 0 := by linarith [R_gt]
    unfold lwPhaseEnd llwThreshold
    field_simp
    ring

/-- Monotonicity of `lwPhaseEnd^[n]` in its argument. -/
theorem lwPhaseEnd_iterate_mono (n : ℕ) : Monotone (lwPhaseEnd^[n]) := by
  induction n with
  | zero => exact monotone_id
  | succ m ih =>
    intro a b hab
    simp only [Function.iterate_succ_apply']
    exact lwPhaseEnd_strictMono.monotone (ih hab)

/-- Strict monotonicity of `lwPhaseEnd^[n]` in its argument. -/
theorem lwPhaseEnd_iterate_strictMono (n : ℕ) : StrictMono (lwPhaseEnd^[n]) := by
  induction n with
  | zero => exact strictMono_id
  | succ m ih =>
    intro a b hab
    simp only [Function.iterate_succ_apply']
    exact lwPhaseEnd_strictMono (ih hab)

/-- Below `llwThreshold`, iterating `lwPhaseEnd` increases monotonically in the step count. -/
theorem lwPhaseEnd_iterate_le_of_le {t : ℝ} (ht : t < llwThreshold) {m n : ℕ} (hmn : m ≤ n) :
    lwPhaseEnd^[m] t ≤ lwPhaseEnd^[n] t := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hk_lt : lwPhaseEnd^[k] t < llwThreshold := by
      have hfix : lwPhaseEnd^[k] llwThreshold = llwThreshold :=
        Function.IsFixedPt.iterate lwPhaseEnd_llwThreshold k
      rw [← hfix]
      exact lwPhaseEnd_iterate_strictMono k ht
    rw [Function.iterate_succ_apply']
    exact le_trans ih ((lt_lwPhaseEnd_iff _).mpr hk_lt).le

/-! ### Algebraic Bounds Used in Section 3 (LLW Analysis) -/

/-- `llwThreshold < 8 * (R - 1)` (used in Property 2 to conclude `k ≤ 7`). -/
theorem llwThreshold_lt_eight_mul : llwThreshold < 8 * (R - 1) := by
  have := llwThreshold_lt
  have := R_gt
  linarith

/-- `(llwThreshold + 2) / R - 2 < 3 / R - 1` (used in Property 3). -/
theorem prop_not2_phase_gap : (llwThreshold + 2) / R - 2 < 3 / R - 1 := by
  have h1 : llwThreshold < 2229 / 1000 := llwThreshold_lt
  have hR : 0 < R := R_pos
  have hR_gt : (130977 / 100000 : ℝ) < R := R_gt
  have hdiv : (llwThreshold + 2) / R - 3 / R = (llwThreshold - 1) / R := by ring
  have hlt1 : (llwThreshold - 1) / R < 1 := by
    rw [div_lt_one hR]
    linarith
  linarith

/-- For `k ≥ 2`, `llwThreshold + k ≤ R * (k + 2)` (Property 3, first case). -/
theorem prop_not2_case1 {k : ℕ} (hk : 2 ≤ k) :
    llwThreshold + (k : ℝ) ≤ R * ((k : ℝ) + 2) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [llwThreshold_lt, R_gt]

/-- For `k ≥ 2`, `llwThreshold + k ≤ R * (2 / R + k)` (Property 3, second case). -/
theorem prop_not2_case2 {k : ℕ} (hk : 2 ≤ k) :
    llwThreshold + (k : ℝ) ≤ R * (2 / R + (k : ℝ)) := by
  have hR : R ≠ 0 := R_pos.ne'
  have hmul : R * (2 / R + (k : ℝ)) = 2 + R * (k : ℝ) := by field_simp
  rw [hmul]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [llwThreshold_lt, R_gt]

/-- For `k ≥ 3`, `(llwThreshold + k) / R - k - 1 < 0` (Property 4, forcing `k = 2`). -/
theorem prop_lighter_k_lt_three {k : ℕ} (hk : 3 ≤ k) :
    (llwThreshold + (k : ℝ)) / R - (k : ℝ) - 1 < 0 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : 0 < R := R_pos
  rw [sub_lt_iff_lt_add, sub_lt_iff_lt_add, div_lt_iff₀ hR]
  nlinarith [llwThreshold_lt, R_gt]

/-- Unified Case-1 / Property-5 master inequality: for EVERY `k ≥ 2` and `t ≥ 0`,
`lwPhaseEnd^[k - 1] t + k ≤ R * (t + k)`. Equality holds at `k = 3, t = 0` by
`3 * R ^ 3 - 2 * R ^ 2 - R - 2 = 0`. -/
theorem lwPhaseEnd_iterate_add_le {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    lwPhaseEnd^[k - 1] t + (k : ℝ) ≤ R * (t + (k : ℝ)) := by
  rw [lwPhaseEnd_iterate]
  have hR : 1 < R := one_lt_R
  have hRpos : 0 < R := R_pos
  have hRpow_ge : 1 ≤ R ^ (k - 1) := one_le_pow₀ hR.le
  have ht_coeff : t / R ^ (k - 1) ≤ R * t := by
    have h1 : t / R ^ (k - 1) ≤ t := div_le_self ht hRpow_ge
    nlinarith
  -- It suffices to prove the constant term at `t = 0`:
  -- `llwThreshold * (1 - 1 / R ^ (k - 1)) ≤ (R - 1) * k`.
  suffices h0 : llwThreshold * (1 - 1 / R ^ (k - 1)) ≤ (R - 1) * (k : ℝ) by linarith
  have hR1 : 0 < R - 1 := by linarith
  -- Multiply by `R - 1 > 0`: equivalent to `(2 - R) * (1 - 1 / R ^ (k - 1)) ≤ (R - 1) ^ 2 * k`.
  have hmul : (R - 1) * llwThreshold = 2 - R := by
    unfold llwThreshold
    exact mul_div_cancel₀ (2 - R) hR1.ne'
  rw [← mul_le_mul_iff_right₀ hR1, ← mul_assoc, hmul]
  have hmain : ∀ m : ℕ, 2 ≤ m → (2 - R) * (1 - 1 / R ^ (m - 1)) ≤ (R - 1) ^ 2 * (m : ℝ) := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm3
    · -- `m = 2`
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      have hne : R ≠ 0 := hRpos.ne'
      rw [show (2 - R) * (1 - 1 / R) = (2 - R) * (R - 1) / R by field_simp]
      rw [div_le_iff₀ hRpos]
      nlinarith [R_gt]
    · -- `m ≥ 3`: prove by induction starting from exact equality at `m = 3`.
      have h3 : (2 - R) * (1 - 1 / R ^ 2) = (R - 1) ^ 2 * 3 := by
        have hne : R ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
        rw [show (2 - R) * (1 - 1 / R ^ 2) = (2 - R) * (R ^ 2 - 1) / R ^ 2 by field_simp]
        rw [div_eq_iff hne]
        have hReq := R_eq
        nlinarith [hReq]
      induction m, hm3 using Nat.le_induction with
      | base =>
        simpa [Nat.reduceSub] using h3.le
      | succ d hd ih =>
        have hsub : d + 1 - 1 = d := by omega
        have hsub' : d - 1 + 1 = d := by omega
        rw [hsub]
        have hstep : (2 - R) * (1 / R ^ (d - 1) - 1 / R ^ d) ≤ (R - 1) ^ 2 := by
          have hpow : R ^ d = R ^ (d - 1) * R := by
            conv_lhs => rw [← hsub', pow_succ]
          have hdiff : 1 / R ^ (d - 1) - 1 / R ^ d = (R - 1) / R ^ d := by
            have hne1 : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hRpos.ne'
            have hne2 : R ^ d ≠ 0 := pow_ne_zero _ hRpos.ne'
            rw [hpow]
            field_simp
          rw [hdiff]
          have hRd_ge : R ^ 3 ≤ R ^ d := pow_le_pow_right₀ hR.le hd
          have hRd_pos : 0 < R ^ d := pow_pos hRpos d
          have h2R_pos : 0 < 2 - R := by linarith [R_lt_two]
          have hle_R3 : (2 - R) * ((R - 1) / R ^ d) ≤ (2 - R) * ((R - 1) / R ^ 3) := by
            gcongr
          refine le_trans hle_R3 ?_
          rw [← mul_div_assoc, div_le_iff₀ (pow_pos hRpos 3)]
          have hR2 : 17 / 10 < R ^ 2 := by nlinarith [R_gt]
          have hR3 : 22 / 10 < R ^ 3 := by nlinarith [R_gt, hR2]
          nlinarith [R_gt, R_eq, hR2, hR3]
        have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
        have ih' := ih (by omega)
        rw [hcast]
        linarith
  have hres := hmain k hk
  linarith

/-- Property 4 (`r = 1, r_h ≥ s_q`): for `s_q ≥ 0`, `(s_q + 3) / R + 1 ≤ R * (s_q + 3)`. -/
theorem prop_lighter_subcase_a {sq : ℝ} (hsq : 0 ≤ sq) :
    (sq + 3) / R + 1 ≤ R * (sq + 3) := by
  have hR := R_pos
  have hR_gt := R_gt
  have h1 : (sq + 3) / R + 1 = (sq + 3 + R) / R := by field_simp
  rw [h1, div_le_iff₀ hR]
  have hR2 : (17 / 10 : ℝ) < R ^ 2 := by nlinarith
  have hprod : 0 ≤ (R ^ 2 - 1) * sq := mul_nonneg (by linarith) hsq
  nlinarith

/-- Property 4 (`r = 1, r_h < s_q`): for `rh ≥ 0`,
`((rh + 2) / R + 2) / R + 1 ≤ R * (rh + 3)`. -/
theorem prop_lighter_subcase_b {rh : ℝ} (hrh : 0 ≤ rh) :
    ((rh + 2) / R + 2) / R + 1 ≤ R * (rh + 3) := by
  have hR := R_pos
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have h1 : ((rh + 2) / R + 2) / R + 1 = (rh + 2 + 2 * R + R ^ 2) / R ^ 2 := by
    field_simp
  rw [h1, div_le_iff₀ hR2]
  have hReq := R_eq
  have hR3 : 1 < R ^ 3 := one_lt_pow₀ one_lt_R (by decide)
  have hprod : 0 ≤ (R ^ 3 - 1) * rh := mul_nonneg (by linarith) hrh
  nlinarith [one_lt_R]

/-- Property 5 (`r = 1, k ≥ 2`): for `s_q ≥ 0`,
`lwPhaseEnd (s_q + 1) + k ≤ R * ((s_q + 2) / R + k - 1)`. -/
theorem prop_not1_r1 {k : ℕ} (hk : 2 ≤ k) {sq : ℝ} (hsq : 0 ≤ sq) :
    lwPhaseEnd (sq + 1) + (k : ℝ) ≤ R * ((sq + 2) / R + (k : ℝ) - 1) := by
  have hR : R ≠ 0 := R_pos.ne'
  have hRpos := R_pos
  have hmul : R * ((sq + 2) / R + (k : ℝ) - 1) = sq + 2 + R * ((k : ℝ) - 1) := by
    field_simp
    ring
  rw [hmul, lwPhaseEnd]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (sq + 1 + 2) / R - 1 + (k : ℝ) ≤ sq + 2 + R * ((k : ℝ) - 1) := by
    rw [show (sq + 1 + 2) / R - 1 + (k : ℝ) = (sq + 3 + R * ((k : ℝ) - 1)) / R by
      field_simp; ring]
    rw [div_le_iff₀ hRpos]
    have hprod1 : 0 ≤ (R - 1) * sq := mul_nonneg (by linarith [one_lt_R]) hsq
    have hprod2 : 0 ≤ (R ^ 2 - R) * ((k : ℝ) - 2) :=
      mul_nonneg (by nlinarith [one_lt_R]) (by linarith)
    nlinarith [R_gt]
  exact h1

/-- Property 5 (`r = 2, k ≥ 3`): for `s_q ≥ 0`,
`lwPhaseEnd^[2] (s_q + 1) + k ≤ R * ((s_q + 2) / R + k - 1)`. -/
theorem prop_not1_r2 {k : ℕ} (hk : 3 ≤ k) {sq : ℝ} (hsq : 0 ≤ sq) :
    lwPhaseEnd^[2] (sq + 1) + (k : ℝ) ≤ R * ((sq + 2) / R + (k : ℝ) - 1) := by
  have hR : R ≠ 0 := R_pos.ne'
  have hRpos := R_pos
  have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
  have hmul : R * ((sq + 2) / R + (k : ℝ) - 1) = sq + 2 + R * ((k : ℝ) - 1) := by
    field_simp; ring
  have hlhs : lwPhaseEnd^[2] (sq + 1) + (k : ℝ) =
      (sq + 3 + R + R ^ 2 * ((k : ℝ) - 1)) / R ^ 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, lwPhaseEnd]
    field_simp
    ring
  rw [hmul, hlhs, div_le_iff₀ hR2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hR2_gt : 1 < R ^ 2 := one_lt_pow₀ one_lt_R (by decide)
  have hprod1 : 0 ≤ (R ^ 2 - 1) * sq := mul_nonneg (by linarith) hsq
  have hprod2 : 0 ≤ (R ^ 3 - R ^ 2) * ((k : ℝ) - 3) :=
    mul_nonneg (by nlinarith [one_lt_R, hR2_gt]) (by linarith)
  nlinarith [R_gt, R_eq, hR2_gt]

/-- Property 5 (`r = 3, k ≥ 4`): for `s_q ≥ 0`,
`lwPhaseEnd^[3] (s_q + 1) + k ≤ R * ((s_q + 2) / R + k - 1)`. -/
theorem prop_not1_r3 {k : ℕ} (hk : 4 ≤ k) {sq : ℝ} (hsq : 0 ≤ sq) :
    lwPhaseEnd^[3] (sq + 1) + (k : ℝ) ≤ R * ((sq + 2) / R + (k : ℝ) - 1) := by
  have hR : R ≠ 0 := R_pos.ne'
  have hRpos := R_pos
  have hR3 : 0 < R ^ 3 := pow_pos hRpos 3
  have hmul : R * ((sq + 2) / R + (k : ℝ) - 1) = sq + 2 + R * ((k : ℝ) - 1) := by
    field_simp; ring
  have hlhs : lwPhaseEnd^[3] (sq + 1) + (k : ℝ) =
      (sq + 3 + R + R ^ 2 + R ^ 3 * ((k : ℝ) - 1)) / R ^ 3 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, lwPhaseEnd]
    field_simp
    ring
  rw [hmul, hlhs, div_le_iff₀ hR3]
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hR2_gt : 1 < R ^ 2 := one_lt_pow₀ one_lt_R (by decide)
  have hR3_gt : 1 < R ^ 3 := one_lt_pow₀ one_lt_R (by decide)
  have hR4_eq : 3 * R ^ 4 = 2 * R ^ 3 + R ^ 2 + 2 * R := by nlinarith [R_eq]
  have hprod1 : 0 ≤ (R ^ 3 - 1) * sq := mul_nonneg (by linarith) hsq
  have hprod2 : 0 ≤ (R ^ 4 - R ^ 3) * ((k : ℝ) - 4) :=
    mul_nonneg (by nlinarith [one_lt_R, hR3_gt]) (by linarith)
  nlinarith [R_gt, R_eq, hR2_gt, hR3_gt, hR4_eq]

/-- Property 5 (`k ≥ 5`): for `s_q ≥ 0`,
`llwThreshold + k ≤ R * ((s_q + 2) / R + k - 1)`. -/
theorem prop_not1_k5 {k : ℕ} (hk : 5 ≤ k) {sq : ℝ} (hsq : 0 ≤ sq) :
    llwThreshold + (k : ℝ) ≤ R * ((sq + 2) / R + (k : ℝ) - 1) := by
  have hR : R ≠ 0 := R_pos.ne'
  have hmul : R * ((sq + 2) / R + (k : ℝ) - 1) = sq + 2 + R * ((k : ℝ) - 1) := by
    field_simp; ring
  rw [hmul]
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [llwThreshold_lt, R_gt]

/-! ### Constant `R2`: Unique Real Root of `4 * x ^ 3 - x ^ 2 - 6 = 0` -/

private theorem exists_R2 :
    ∃ x : ℝ, (12344 / 10000 : ℝ) < x ∧ x < 12345 / 10000 ∧ 4 * x ^ 3 - x ^ 2 - 6 = 0 := by
  let f : ℝ → ℝ := fun x ↦ 4 * x ^ 3 - x ^ 2 - 6
  have hcont : ContinuousOn f (Set.Icc (12344 / 10000 : ℝ) (12345 / 10000)) :=
    (by fun_prop : Continuous f).continuousOn
  have ha : f (12344 / 10000) < 0 := by norm_num [f]
  have hb : 0 < f (12345 / 10000) := by norm_num [f]
  have h0 : (0 : ℝ) ∈ Set.Icc (f (12344 / 10000)) (f (12345 / 10000)) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc (by norm_num) hcont h0
  have hne_a : x ≠ 12344 / 10000 := fun h ↦ by rw [h] at hfx; linarith
  have hne_b : x ≠ 12345 / 10000 := fun h ↦ by rw [h] at hfx; linarith
  exact ⟨x, lt_of_le_of_ne hxIcc.1 hne_a.symm, lt_of_le_of_ne hxIcc.2 hne_b, hfx⟩

/-- The unique real root `R₂ ≈ 1.2344` of `4 * x ^ 3 - x ^ 2 - 6 = 0`. -/
noncomputable def R2 : ℝ :=
  Classical.choose exists_R2

/-- Lower rational bound `1.2344 < R₂`. -/
theorem R2_gt : (12344 / 10000 : ℝ) < R2 :=
  (Classical.choose_spec exists_R2).1

/-- Upper rational bound `R₂ < 1.2345`. -/
theorem R2_lt : R2 < 12345 / 10000 :=
  (Classical.choose_spec exists_R2).2.1

/-- Defining cubic equation `4 * R₂ ^ 3 - R₂ ^ 2 - 6 = 0`. -/
theorem R2_eq : 4 * R2 ^ 3 - R2 ^ 2 - 6 = 0 :=
  (Classical.choose_spec exists_R2).2.2

/-- Uniqueness of `R₂` as the sole real root of `4 * x ^ 3 - x ^ 2 - 6 = 0`. -/
theorem R2_unique {x : ℝ} (hx : 4 * x ^ 3 - x ^ 2 - 6 = 0) : x = R2 := by
  have hsub : (x - R2) * (4 * x ^ 2 + (4 * R2 - 1) * x + (4 * R2 ^ 2 - R2)) = 0 := by
    have hR2 := R2_eq
    nlinarith
  rcases mul_eq_zero.mp hsub with h | h
  · linarith
  · have h1 := R2_gt
    have hquad : 4 * (x + (4 * R2 - 1) / 8) ^ 2 + (48 * R2 ^ 2 - 8 * R2 - 1) / 16 = 0 := by
      linarith
    have hpos : 0 < (48 * R2 ^ 2 - 8 * R2 - 1) / 16 := by nlinarith
    nlinarith [sq_nonneg (x + (4 * R2 - 1) / 8)]

/-- `0 < R₂`. -/
theorem R2_pos : 0 < R2 := by linarith [R2_gt]

/-- `R₂ < 4 / 3`. -/
theorem R2_lt_four_thirds : R2 < 4 / 3 := by linarith [R2_lt]

end Papers.arxiv_2510_09589
