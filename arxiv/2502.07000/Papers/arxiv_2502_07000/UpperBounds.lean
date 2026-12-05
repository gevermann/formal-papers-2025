module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2502_07000.Discriminant
public import Papers.arxiv_2502_07000.MultimodalAlg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Upper Bounds for Odd and Even Numbers of Search Modes

Proofs of Theorem 1 (`thm:odd_upbound`, `odd_upbound`) and Theorem 2 (`thm:even_upbound`,
`even_upbound`) from Section 2 of Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce
(`arXiv:2502.07000`).

## Main results

- `odd_upbound` (Theorem 1, `thm:odd_upbound`): for odd `p`, `oddAlg` with `a = 1 + √(2 / (p + 1))`
  achieves exact competitive ratio `2p + 3 + √(8(p + 1))`.
- `even_upbound` (Theorem 2, `thm:even_upbound`): for even `p ≥ 2`, `evenAlg` with `a = evenOptA p`
  and `r = evenOptR p` achieves exact competitive ratio `evenOptCR p`.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-- Helper: positivity and absolute value of a Phase-1 probe point
`roundDir i * (roundStartDist a i * (1 + x))` for `i ≥ 2` and `x > 0`. -/
private lemma roundPoint_abs_spec {a : ℝ} (ha : 1 < a) {i : ℕ} (hi : 2 ≤ i) {x : ℝ} (hx0 : 0 < x) :
    0 < roundStartDist a i ∧ 1 ≤ roundStartDist a i ∧
      |roundDir i * (roundStartDist a i * (1 + x))| = roundStartDist a i * (1 + x) := by
  have hs_pos : 0 < roundStartDist a i := roundStartDist_pos ha i
  have hge1 : 1 ≤ roundStartDist a i := one_le_roundStartDist ha (by omega)
  refine ⟨hs_pos, hge1, ?_⟩
  rw [abs_mul, abs_roundDir, one_mul, abs_of_pos (mul_pos hs_pos (by linarith))]

/-- Exact exploration-time lower bound for `oddAlg`: for `i ≥ 2` and `0 < x ≤ a^2 - 1`,
coordinate `(-1)^i a^{i-1}(1 + x)` is not explored before time
`multimodalCumTime p a 1 i + a^{i-1}(1 + p x)`. -/
private lemma oddAlg_not_explored_before {p : ℕ} (hp : Odd p) {a : ℝ} (ha : 1 < a)
    {i : ℕ} (hi : 2 ≤ i) {x t : ℝ} (hx0 : 0 < x) (hx1 : x ≤ a ^ 2 - 1)
    (ht : t < multimodalCumTime p a 1 i + roundStartDist a i * (1 + (p : ℝ) * x)) :
    ¬ (oddAlg hp a ha).explored (roundDir i * (roundStartDist a i * (1 + x))) t := by
  set y : ℝ := roundDir i * (roundStartDist a i * (1 + x))
  obtain ⟨hs_pos, hge1, habs_y⟩ := roundPoint_abs_spec ha hi hx0
  have hcum_mono : Monotone (multimodalCumTime p a 1) :=
    multimodalCumTime_mono ha zero_le_one le_rfl
  intro hexp
  rw [oddAlg_explored_iff, multimodalExplored_iff] at hexp
  rcases hexp with hunit | ⟨j, hj⟩
  · rw [habs_y] at hunit; nlinarith
  · have hj_ge_i : i ≤ j := by
      have hdir_y_j : roundDir j * y ≤ roundEndDist a j := by
        rcases hj with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · rwa [roundMidDist_one] at h2
        · exact h2
      have hdir_y_pos : roundStartDist a j ≤ roundDir j * y := by
        rcases hj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact h1
        · exact le_trans (roundStartDist_lt_end ha j).le (roundMidDist_one a j ▸ h1)
      have hsame : roundDir j = roundDir i := by
        by_contra hne
        have hopp : roundDir j = -roundDir i := by
          rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with h1 | h1 <;>
            rcases abs_eq (by positivity) |>.mp (abs_roundDir i) with h2 | h2 <;>
            simp_all
        have hneg : roundDir j * y = -(roundStartDist a i * (1 + x)) := by
          dsimp only [y]
          rw [hopp]
          linear_combination -(roundStartDist a i * (1 + x)) * roundDir_mul_self i
        nlinarith [roundStartDist_pos ha j]
      have hval : roundDir j * y = roundStartDist a i * (1 + x) := by
        dsimp only [y]
        rw [hsame]
        linear_combination (roundStartDist a i * (1 + x)) * roundDir_mul_self i
      by_contra hlt
      have hji : j < i := not_le.mp hlt
      have hle2 : j + 2 ≤ i := by
        by_contra hnot
        have hjeq : i = j + 1 := by omega
        subst hjeq
        have hopp : roundDir (j + 1) = -roundDir j := roundDir_succ j
        have hnz : roundDir j ≠ 0 := roundDir_ne_zero j
        exact hnz (by linarith)
      have hend_le : roundEndDist a j ≤ roundStartDist a i := roundEndDist_le_roundStartDist ha hle2
      rw [hval] at hdir_y_j
      nlinarith
    rcases lt_or_eq_of_le hj_ge_i with hlt | rfl
    · have h1 : multimodalCumTime p a 1 (i + 1) ≤ multimodalCumTime p a 1 j :=
        hcum_mono (Nat.succ_le_of_lt hlt)
      have h2 : multimodalCumTime p a 1 i + roundStartDist a i * (1 + (p : ℝ) * x) ≤
          multimodalCumTime p a 1 (i + 1) := by
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_odd hp ha i]
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have ha2 : 0 < a ^ 2 - 1 := by nlinarith
        have hstep : 1 + (p : ℝ) * x ≤ ((p : ℝ) + 1) * (a ^ 2 - 1) + 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
        linarith
      rcases hj with ⟨hlo, _, ht_j⟩ | ⟨_, hhi, ht_j⟩
      · have : 0 ≤ (thoroughFactor p : ℝ) * (roundDir j * y - roundStartDist a j) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith [roundStartDist_pos ha j]
      · rw [multimodalCumTime_succ, multimodalRoundDur_eq_odd hp ha j] at ht_j
        have hsub : roundEndDist a j = a ^ 2 * roundStartDist a j := roundEndDist_eq ha j
        have hdur_ge :
            roundEndDist a j ≤ roundStartDist a j * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) := by
          rw [hsub]
          have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
          have ha2 : 1 < a ^ 2 := by nlinarith
          have hstep : a ^ 2 ≤ ((p : ℝ) + 1) * (a ^ 2 - 1) + 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hstep (roundStartDist_pos ha j).le
          linarith
        linarith
    · have hval : roundDir i * y = roundStartDist a i * (1 + x) := by
        dsimp only [y]
        linear_combination (roundStartDist a i * (1 + x)) * roundDir_mul_self i
      rcases hj with ⟨_, _, ht_i⟩ | ⟨hlo, hhi, ht_i⟩
      · rw [hval, thoroughFactor_of_odd hp] at ht_i
        linarith
      · have hdirx_eq : roundDir i * y = roundEndDist a i :=
          le_antisymm hhi (roundMidDist_one a i ▸ hlo)
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_odd hp ha i, hdirx_eq,
          roundEndDist_eq ha i] at ht_i
        have hx_eq : x = a ^ 2 - 1 := by
          rw [hval, roundEndDist_eq ha i] at hdirx_eq
          nlinarith
        subst hx_eq
        linarith

/-- **Theorem 1** (`thm:odd_upbound`, `main.tex:402-404`): for odd `p`, Algorithm 4 (`oddAlg`)
with growth factor `a = 1 + √(2 / (p + 1))` achieves exact competitive ratio
`CR_A = 2p + 3 + √(8(p + 1))`. -/
theorem odd_upbound {p : ℕ} (hp : Odd p) :
    competitiveRatio (oddAlg hp (oddOptA p) (one_lt_oddOptA p)) =
      ENNReal.ofReal (oddOptCR p) := by
  set a := oddOptA p
  have ha : 1 < a := one_lt_oddOptA p
  set C := oddOptCR p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hC_eq : C = 1 + (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1) := by
    have h := oddOptA_cr_formula p
    have ha1 : oddOptA p - 1 ≠ 0 := by linarith
    dsimp only [C, a]
    rw [← h]
    field_simp [ha1]
    ring
  have hC_gt_p : (p : ℝ) < C := by
    have := oddOptCR_ge_two_mul_add_three p
    linarith
  have hC_pos : 0 < C := by linarith
  have hC_nn : 0 ≤ C := hC_pos.le
  apply le_antisymm
  · -- Upper bound: `CR_A ≤ C`.
    rw [competitiveRatio_le_ofReal_iff]
    intro y hy
    rw [pointCR_le_ofReal_iff _ hy hC_nn]
    obtain ⟨i, hdiry, hy_lo, hy_hi⟩ := exists_round_for_coord ha hy
    have hrx_ge : roundStartDist a i ≤ roundDir i * y := by
      rw [hdiry]; rcases hy_lo with h | ⟨_, h⟩ <;> linarith
    have hmid : roundMidDist a 1 i = roundEndDist a i := roundMidDist_one a i
    set t_exp := multimodalCumTime p a 1 i + roundStartDist a i +
      (p : ℝ) * (|y| - roundStartDist a i)
    have ht_nn : 0 ≤ t_exp := by
      have hcum_nn : 0 ≤ multimodalCumTime p a 1 i :=
        multimodalCumTime_nonneg ha zero_le_one le_rfl i
      have h1 : 0 ≤ (p : ℝ) * (|y| - roundStartDist a i) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith [hdiry ▸ hrx_ge])
      linarith [roundStartDist_pos ha i]
    have hexp : (oddAlg hp a ha).explored y t_exp := by
      rw [oddAlg_explored_iff, multimodalExplored_iff]
      right
      refine ⟨i, Or.inl ⟨hrx_ge, hmid ▸ (hdiry ▸ hy_hi), ?_⟩⟩
      rw [thoroughFactor_of_odd hp, hdiry]
    refine le_trans (explorationTime_le _ ht_nn hexp) (ENNReal.ofReal_le_ofReal ?_)
    -- Show `t_exp ≤ C * |y|`.
    have hcum_i : multimodalCumTime p a 1 i ≤
        roundStartDist a i * ((((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1)) := by
      rw [multimodalCumTime_odd hp ha i, roundStartDist_eq_div]
      have ha_pos : 0 < a := by linarith
      have ha1 : 0 < a - 1 := by linarith
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      have hK_nn : 0 ≤ ((p : ℝ) + 1) * (a ^ 2 - 1) + 2 := by positivity
      have hfrac : (a ^ i - 1) / (a * (a - 1)) ≤ a ^ i / a / (a - 1) := by
        rw [div_div, div_le_div_iff_of_pos_right (mul_pos ha_pos ha1)]
        linarith
      calc
        (a ^ i - 1) / (a * (a - 1)) * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2)
            ≤ a ^ i / a / (a - 1) * (((p : ℝ) + 1) * (a ^ 2 - 1) + 2) :=
              mul_le_mul_of_nonneg_right hfrac hK_nn
        _ = a ^ i / a * ((((p : ℝ) + 1) * (a ^ 2 - 1) + 2) / (a - 1)) := by ring
    have hs_le_y : roundStartDist a i ≤ |y| := hdiry ▸ hrx_ge
    nlinarith [hC_eq, hC_gt_p]
  · -- Lower bound: `C ≤ CR_A` (taking `i → ∞` and `x → 0^+`).
    by_contra hlt
    push Not at hlt
    set c : ℝ := (competitiveRatio (oddAlg hp a ha)).toReal
    have hcr_ne_top : competitiveRatio (oddAlg hp a ha) ≠ ⊤ := ne_top_of_lt hlt
    have hc_eq : ENNReal.ofReal c = competitiveRatio (oddAlg hp a ha) :=
      ENNReal.ofReal_toReal hcr_ne_top
    have hc_lt_C : c < C := by
      rw [← hc_eq] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
    have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
    set K : ℝ := ((p : ℝ) + 1) * (a ^ 2 - 1) + 2
    have hK_pos : 0 < K := by
      dsimp only [K]
      have ha2 : 0 < a ^ 2 - 1 := by nlinarith
      positivity
    -- Choose `i ≥ 2` large enough so `(1 - a^{-i}) * K / (a - 1) + 1 > (c + C) / 2`.
    set δ : ℝ := (C - c) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have ha1 : 0 < a - 1 := by linarith
    obtain ⟨i₀, hi₀⟩ := exists_nat_gt ((K / (a - 1)) / δ / (a - 1))
    set i : ℕ := max 2 i₀
    have hi2 : 2 ≤ i := le_max_left 2 i₀
    have hpow_large : K / (a - 1) / δ < a ^ i := by
      have hbern := bernoulli_pow_ge ha.le i
      have hi_ge : (i₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_max_right 2 i₀
      have h1 : K / (a - 1) / δ < (i₀ : ℝ) * (a - 1) := (div_lt_iff₀ ha1).mp hi₀
      nlinarith
    have hinv_small : K / (a - 1) / a ^ i < δ := by
      rw [div_lt_iff₀ (pow_pos (by linarith) i)]
      have := (div_lt_iff₀ hδ).mp hpow_large
      linarith
    have hT_ratio :
        C - δ < 1 + multimodalCumTime p a 1 i / roundStartDist a i := by
      rw [multimodalCumTime_odd hp ha i, roundStartDist_eq_div]
      have hsimp :
          (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a) = K / (a - 1) - K / (a - 1) / a ^ i := by
        have ha0 : a ≠ 0 := by linarith
        have ha1' : a - 1 ≠ 0 := ha1.ne'
        have hai0 : a ^ i ≠ 0 := (pow_pos (by linarith) i).ne'
        field_simp [ha0, ha1', hai0]
      change C - δ < 1 + (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a)
      rw [hsimp, hC_eq]
      dsimp only [K]
      linarith
    -- Pick small `x ∈ (0, a^2 - 1]` so `(1 + T_{i-1}/a^{i-1} + p x) / (1 + x) > c`.
    set x : ℝ := min (a ^ 2 - 1) (δ / (2 * (c + 1)))
    have hx_pos : 0 < x := by
      dsimp only [x]
      exact lt_min (by nlinarith) (div_pos hδ (by linarith))
    have hx_le : x ≤ a ^ 2 - 1 := min_le_left _ _
    have hx_small : x ≤ δ / (2 * (c + 1)) := min_le_right _ _
    set y : ℝ := roundDir i * (roundStartDist a i * (1 + x))
    obtain ⟨hs_pos, hge1, habs_y⟩ := roundPoint_abs_spec ha hi2 hx_pos
    have hy1 : 1 ≤ |y| := by rw [habs_y]; nlinarith
    -- Check `c * |y| < multimodalCumTime p a 1 i + roundStartDist a i * (1 + p * x)`.
    have hstrict :
        c * |y| < multimodalCumTime p a 1 i + roundStartDist a i * (1 + (p : ℝ) * x) := by
      have h1 : (C - δ) * roundStartDist a i <
          roundStartDist a i + multimodalCumTime p a 1 i := by
        have := (lt_div_iff₀ hs_pos).mp (show C - δ - 1 <
          multimodalCumTime p a 1 i / roundStartDist a i by linarith)
        linarith
      have h2 : c * x ≤ δ / 2 := by
        have hcx : c * x ≤ c * (δ / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hx_small hc_nn
        have hfrac : c * (δ / (2 * (c + 1))) ≤ δ / 2 := by
          have : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hEq : c * (δ / (2 * (c + 1))) = (c / (c + 1)) * (δ / 2) := by
            field_simp [(show c + 1 ≠ 0 by linarith)]
          rw [hEq]
          nlinarith
        linarith
      rw [habs_y]
      have hpx : 0 ≤ roundStartDist a i * ((p : ℝ) * x) := by positivity
      have hgap : c * (1 + x) < C - δ := by dsimp only [δ] at h2 ⊢; linarith
      have hmul : c * (1 + x) * roundStartDist a i < (C - δ) * roundStartDist a i :=
        mul_lt_mul_of_pos_right hgap hs_pos
      have hL : c * (roundStartDist a i * (1 + x)) = c * (1 + x) * roundStartDist a i := by ring
      have hR : roundStartDist a i * (1 + (p : ℝ) * x) =
          roundStartDist a i + roundStartDist a i * ((p : ℝ) * x) := by ring
      linarith
    set t_mid : ℝ := (c * |y| + (multimodalCumTime p a 1 i +
      roundStartDist a i * (1 + (p : ℝ) * x))) / 2
    have ht_mid_lt :
        t_mid < multimodalCumTime p a 1 i + roundStartDist a i * (1 + (p : ℝ) * x) := by
      dsimp only [t_mid]; linarith
    have ht_mid_gt : c * |y| < t_mid := by dsimp only [t_mid]; linarith
    have hnot_mid : ¬ (oddAlg hp a ha).explored y t_mid :=
      oddAlg_not_explored_before hp ha hi2 hx_pos hx_le ht_mid_lt
    have hle_mid := le_mul_abs_of_not_explored (oddAlg hp a ha) hc_nn hc_eq.ge hy1 hnot_mid
    linarith

/-! ### Theorem 2: Upper Bound for Even `p` (`thm:even_upbound`) -/

/-- Exact exploration-time lower bound for Phase 1 points of `evenAlg`: for `i ≥ 2` and
`0 < x ≤ r * (a^2 - 1)`, `(-1)^i a^{i-1}(1 + x)` is not explored before
`multimodalCumTime p a r i + a^{i-1}(1 + (p + 1) x)`. -/
private lemma evenAlg_not_explored_before_phase1 {p : ℕ} (hp : Even p) (hpos : 0 < p)
    {a r : ℝ} (ha : 1 < a) (hr0 : 0 < r) (hr1 : r < 1)
    {i : ℕ} (hi : 2 ≤ i) {x t : ℝ} (hx0 : 0 < x) (hx1 : x < r * (a ^ 2 - 1))
    (ht : t < multimodalCumTime p a r i + roundStartDist a i * (1 + ((p : ℝ) + 1) * x)) :
    ¬ (evenAlg hp hpos a r ha hr0.le hr1.le).explored
        (roundDir i * (roundStartDist a i * (1 + x))) t := by
  set y : ℝ := roundDir i * (roundStartDist a i * (1 + x))
  obtain ⟨hs_pos, hge1, habs_y⟩ := roundPoint_abs_spec ha hi hx0
  have hcum_mono : Monotone (multimodalCumTime p a r) := multimodalCumTime_mono ha hr0.le hr1.le
  intro hexp
  rw [evenAlg_explored_iff, multimodalExplored_iff] at hexp
  rcases hexp with hunit | ⟨j, hj⟩
  · rw [habs_y] at hunit; nlinarith
  · have hj_ge_i : i ≤ j := by
      have hm_le_end : roundMidDist a r j ≤ roundEndDist a j :=
        roundMidDist_le_roundEndDist ha hr1.le j
      have hs_le_m : roundStartDist a j ≤ roundMidDist a r j :=
        roundStartDist_le_roundMidDist ha hr0.le j
      have hdir_y_j : roundDir j * y ≤ roundEndDist a j := by
        rcases hj with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact le_trans h2 hm_le_end
        · exact h2
      have hdir_y_pos : roundStartDist a j ≤ roundDir j * y := by
        rcases hj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact h1
        · exact le_trans hs_le_m h1
      have hsame : roundDir j = roundDir i := by
        by_contra hne
        have hopp : roundDir j = -roundDir i := by
          rcases abs_eq (by positivity) |>.mp (abs_roundDir j) with h1 | h1 <;>
            rcases abs_eq (by positivity) |>.mp (abs_roundDir i) with h2 | h2 <;>
            simp_all
        have hneg : roundDir j * y = -(roundStartDist a i * (1 + x)) := by
          dsimp only [y]
          rw [hopp]
          linear_combination -(roundStartDist a i * (1 + x)) * roundDir_mul_self i
        nlinarith [roundStartDist_pos ha j]
      have hval : roundDir j * y = roundStartDist a i * (1 + x) := by
        dsimp only [y]
        rw [hsame]
        linear_combination (roundStartDist a i * (1 + x)) * roundDir_mul_self i
      by_contra hlt
      have hji : j < i := not_le.mp hlt
      have hle2 : j + 2 ≤ i := by
        by_contra hnot
        have hjeq : i = j + 1 := by omega
        subst hjeq
        have hopp : roundDir (j + 1) = -roundDir j := roundDir_succ j
        have hnz : roundDir j ≠ 0 := roundDir_ne_zero j
        exact hnz (by linarith)
      have hend_le : roundEndDist a j ≤ roundStartDist a i := roundEndDist_le_roundStartDist ha hle2
      rw [hval] at hdir_y_j
      nlinarith
    rcases lt_or_eq_of_le hj_ge_i with hlt | rfl
    · have h1 : multimodalCumTime p a r (i + 1) ≤ multimodalCumTime p a r j :=
        hcum_mono (Nat.succ_le_of_lt hlt)
      have h2 : multimodalCumTime p a r i + roundStartDist a i * (1 + ((p : ℝ) + 1) * x) ≤
          multimodalCumTime p a r (i + 1) := by
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r i]
        have hx_le_r : x ≤ r * (a ^ 2 - 1) := hx1.le
        have ha2 : 0 < a ^ 2 - 1 := by nlinarith
        have hstep : 1 + ((p : ℝ) + 1) * x ≤ 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1) := by
          have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          have h1' : ((p : ℝ) + 1) * x ≤ ((p : ℝ) + 1) * (r * (a ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left hx_le_r (by linarith)
          have h2' : ((p : ℝ) + 1) * r ≤ (p : ℝ) + 2 * r := by nlinarith
          have h3' : ((p : ℝ) + 1) * (r * (a ^ 2 - 1)) ≤ ((p : ℝ) + 2 * r) * (a ^ 2 - 1) := by
            have := mul_le_mul_of_nonneg_right h2' ha2.le
            linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
        linarith
      rcases hj with ⟨hlo, _, ht_j⟩ | ⟨_, hhi, ht_j⟩
      · have : 0 ≤ (thoroughFactor p : ℝ) * (roundDir j * y - roundStartDist a j) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith [roundStartDist_pos ha j]
      · rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r j] at ht_j
        have hdur_ge : roundEndDist a j ≤
            roundStartDist a j * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) := by
          rw [roundEndDist_eq ha j]
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by
            obtain ⟨k, hk⟩ := hp; have : 2 ≤ p := by omega
            exact_mod_cast this
          have ha2 : 1 < a ^ 2 := by nlinarith
          have hstep : a ^ 2 ≤ 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hstep (roundStartDist_pos ha j).le
          linarith
        linarith
    · have hval : roundDir i * y = roundStartDist a i * (1 + x) := by
        dsimp only [y]
        linear_combination (roundStartDist a i * (1 + x)) * roundDir_mul_self i
      have hmid_val : roundMidDist a r i = roundStartDist a i * (1 + r * (a ^ 2 - 1)) :=
        roundMidDist_eq_mul ha r i
      rcases hj with ⟨_, _, ht_i⟩ | ⟨hlo, _, _⟩
      · rw [hval, thoroughFactor_of_even hp] at ht_i
        push_cast at ht_i
        linarith
      · rw [hval, hmid_val] at hlo
        nlinarith

/-- Lower bound on the competitive ratio of `evenAlg` from Phase 1 points as `i → ∞`, `x → 0^+`. -/
private lemma evenAlg_cr_ge {p : ℕ} (hp : Even p) (hpos : 0 < p) {a r C : ℝ}
    (ha : 1 < a) (hr0 : 0 < r) (hr1 : r < 1)
    (hC_K : 1 + (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (a - 1) = C) :
    ENNReal.ofReal C ≤ competitiveRatio (evenAlg hp hpos a r ha hr0.le hr1.le) := by
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  set K : ℝ := 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)
  have hK_pos : 0 < K := by dsimp only [K]; nlinarith
  have hC_pos : 0 < C := by
    have : 0 < K / (a - 1) := div_pos hK_pos ha1
    linarith
  by_contra hlt
  push Not at hlt
  set c : ℝ := (competitiveRatio (evenAlg hp hpos a r ha hr0.le hr1.le)).toReal
  have hcr_ne_top : competitiveRatio (evenAlg hp hpos a r ha hr0.le hr1.le) ≠ ⊤ := ne_top_of_lt hlt
  have hc_eq : ENNReal.ofReal c = competitiveRatio (evenAlg hp hpos a r ha hr0.le hr1.le) :=
    ENNReal.ofReal_toReal hcr_ne_top
  have hc_lt_C : c < C := by
    rw [← hc_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hlt
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
  set δ : ℝ := (C - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨i₀, hi₀⟩ := exists_nat_gt ((K / (a - 1)) / δ / (a - 1))
  set i : ℕ := max 2 i₀
  have hi2 : 2 ≤ i := le_max_left 2 i₀
  have hpow_large : K / (a - 1) / δ < a ^ i := by
    have hbern := bernoulli_pow_ge ha.le i
    have hi_ge : (i₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_max_right 2 i₀
    have h1 : K / (a - 1) / δ < (i₀ : ℝ) * (a - 1) := (div_lt_iff₀ ha1).mp hi₀
    nlinarith
  have hinv_small : K / (a - 1) / a ^ i < δ := by
    rw [div_lt_iff₀ (pow_pos (by linarith) i)]
    linarith [(div_lt_iff₀ hδ).mp hpow_large]
  have hT_ratio : C - δ < 1 + multimodalCumTime p a r i / roundStartDist a i := by
    rw [multimodalCumTime_even hp ha r i, roundStartDist_eq_div]
    have hsimp :
        (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a) = K / (a - 1) - K / (a - 1) / a ^ i := by
      have ha0 : a ≠ 0 := by linarith
      have ha1' : a - 1 ≠ 0 := ha1.ne'
      have hai0 : a ^ i ≠ 0 := (pow_pos (by linarith) i).ne'
      field_simp [ha0, ha1', hai0]
    change C - δ < 1 + (a ^ i - 1) / (a * (a - 1)) * K / (a ^ i / a)
    rw [hsimp]
    linarith
  set x : ℝ := min (r * (a ^ 2 - 1) / 2) (δ / (2 * (c + 1)))
  have hx_pos : 0 < x := by
    dsimp only [x]
    have : 0 < r * (a ^ 2 - 1) / 2 := div_pos (mul_pos hr0 ha2) (by positivity)
    exact lt_min this (div_pos hδ (by linarith))
  have hx_lt : x < r * (a ^ 2 - 1) := by
    have hle : x ≤ r * (a ^ 2 - 1) / 2 := min_le_left _ _
    have : 0 < r * (a ^ 2 - 1) := mul_pos hr0 ha2
    linarith
  have hx_small : x ≤ δ / (2 * (c + 1)) := min_le_right _ _
  set y : ℝ := roundDir i * (roundStartDist a i * (1 + x))
  obtain ⟨hs_pos, hge1, habs_y⟩ := roundPoint_abs_spec ha hi2 hx_pos
  have hy1 : 1 ≤ |y| := by rw [habs_y]; nlinarith
  have hstrict :
      c * |y| < multimodalCumTime p a r i + roundStartDist a i * (1 + ((p : ℝ) + 1) * x) := by
    have h1 : (C - δ) * roundStartDist a i < roundStartDist a i + multimodalCumTime p a r i := by
      have := (lt_div_iff₀ hs_pos).mp (show C - δ - 1 <
        multimodalCumTime p a r i / roundStartDist a i by linarith)
      linarith
    have h2 : c * x ≤ δ / 2 := by
      have hcx : c * x ≤ c * (δ / (2 * (c + 1))) := mul_le_mul_of_nonneg_left hx_small hc_nn
      have hfrac : c * (δ / (2 * (c + 1))) ≤ δ / 2 := by
        have hle1 : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hEq : c * (δ / (2 * (c + 1))) = (c / (c + 1)) * (δ / 2) := by
          have hc1 : c + 1 ≠ 0 := by linarith
          field_simp [hc1]
        rw [hEq]
        nlinarith
      linarith
    rw [habs_y]
    have hpx : 0 ≤ roundStartDist a i * (((p : ℝ) + 1) * x) := by
      exact mul_nonneg hs_pos.le (mul_nonneg (by linarith) hx_pos.le)
    have hgap : c * (1 + x) < C - δ := by dsimp only [δ] at h2 ⊢; linarith
    have hmul : c * (1 + x) * roundStartDist a i < (C - δ) * roundStartDist a i :=
      mul_lt_mul_of_pos_right hgap hs_pos
    have hL : c * (roundStartDist a i * (1 + x)) = c * (1 + x) * roundStartDist a i := by ring
    have hR : roundStartDist a i * (1 + ((p : ℝ) + 1) * x) =
        roundStartDist a i + roundStartDist a i * (((p : ℝ) + 1) * x) := by ring
    linarith
  set t_mid : ℝ := (c * |y| + (multimodalCumTime p a r i +
    roundStartDist a i * (1 + ((p : ℝ) + 1) * x))) / 2
  have ht_mid_lt :
      t_mid < multimodalCumTime p a r i + roundStartDist a i * (1 + ((p : ℝ) + 1) * x) := by
    dsimp only [t_mid]; linarith
  have ht_mid_gt : c * |y| < t_mid := by dsimp only [t_mid]; linarith
  have hnot_mid : ¬ (evenAlg hp hpos a r ha hr0.le hr1.le).explored y t_mid :=
    evenAlg_not_explored_before_phase1 hp hpos ha hr0 hr1 hi2 hx_pos hx_lt ht_mid_lt
  have hle_mid :=
    le_mul_abs_of_not_explored (evenAlg hp hpos a r ha hr0.le hr1.le) hc_nn hc_eq.ge hy1 hnot_mid
  linarith

/-- **Theorem 2** (`thm:even_upbound`, `main.tex:474-480`): for even `p ≥ 2`, Algorithm 5
(`evenAlg`) with parameters `a = evenOptA p` and `r = evenOptR p` achieves exact competitive ratio
`CR_A = evenOptCR p` (the unique root `c^*` of `D_p(c) = 0` in `[2p + 1 + √(8p), ∞)`). -/
theorem even_upbound {p : ℕ} (hp : Even p) (hpos : 0 < p) :
    competitiveRatio
        (evenAlg hp hpos (evenOptA p) (evenOptR p)
          (one_lt_evenOptA (by obtain ⟨k, hk⟩ := hp; omega))
          (evenOptR_mem_Ioo (by obtain ⟨k, hk⟩ := hp; omega)).1.le
          (evenOptR_mem_Ioo (by obtain ⟨k, hk⟩ := hp; omega)).2.le) =
      ENNReal.ofReal (evenOptCR p) := by
  have hp2 : 2 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
  set a := evenOptA p
  set r := evenOptR p
  set C := evenOptCR p
  have ha : 1 < a := one_lt_evenOptA hp2
  obtain ⟨hr0, hr1⟩ := evenOptR_mem_Ioo hp2
  have hph1 : 1 + 2 / (a - 1) + ((p : ℝ) + 2 * r) * (a + 1) = C := evenOpt_phase1_eq_cr hp2
  have hph2 :
      (a / (a - 1)) * (2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)) / (r * (a ^ 2 - 1) + 1) - 1 = C :=
    evenOpt_phase2_eq_cr hp2
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hC_gt : (p : ℝ) + 1 < C := by
    have hc_lo := (even_cr_bounds hp2).1
    linarith [Real.sqrt_nonneg (8 * ((p : ℝ) - 1))]
  have hC_pos : 0 < C := by linarith
  have hC_nn : 0 ≤ C := hC_pos.le
  set K : ℝ := 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1)
  have hK_pos : 0 < K := by
    dsimp only [K]
    have ha2 : 0 < a ^ 2 - 1 := by nlinarith
    have hpr : 0 < (p : ℝ) + 2 * r := by linarith
    positivity
  have hC_K : 1 + K / (a - 1) = C := by
    rw [← hph1]
    dsimp only [K]
    have ha1 : a - 1 ≠ 0 := by linarith
    field_simp [ha1]
    ring
  set A := evenAlg hp hpos a r ha hr0.le hr1.le
  apply le_antisymm
  · -- Upper bound: `CR_A ≤ C`.
    rw [competitiveRatio_le_ofReal_iff]
    intro y hy
    rw [pointCR_le_ofReal_iff _ hy hC_nn]
    obtain ⟨i, hdiry, hy_lo, hy_hi⟩ := exists_round_for_coord ha hy
    have hrx_ge : roundStartDist a i ≤ roundDir i * y := by
      rw [hdiry]; rcases hy_lo with h | ⟨_, h⟩ <;> linarith
    have hs_pos : 0 < roundStartDist a i := roundStartDist_pos ha i
    by_cases hmid : |y| ≤ roundMidDist a r i
    · -- Phase 1 coordinate (`rStart i ≤ |y| ≤ m_i`).
      set t_exp := multimodalCumTime p a r i + roundStartDist a i +
        ((p : ℝ) + 1) * (|y| - roundStartDist a i)
      have ht_nn : 0 ≤ t_exp := by
        have hcum_nn : 0 ≤ multimodalCumTime p a r i := multimodalCumTime_nonneg ha hr0.le hr1.le i
        have h1 : 0 ≤ ((p : ℝ) + 1) * (|y| - roundStartDist a i) :=
          mul_nonneg (by linarith) (by linarith [hdiry ▸ hrx_ge])
        linarith
      have hexp : A.explored y t_exp := by
        rw [evenAlg_explored_iff, multimodalExplored_iff]
        right
        refine ⟨i, Or.inl ⟨hrx_ge, hdiry.symm ▸ hmid, ?_⟩⟩
        rw [thoroughFactor_of_even hp, hdiry]
        push_cast
        exact le_rfl
      refine le_trans (explorationTime_le _ ht_nn hexp) (ENNReal.ofReal_le_ofReal ?_)
      have hcum_i : multimodalCumTime p a r i ≤ roundStartDist a i * (K / (a - 1)) := by
        rw [multimodalCumTime_even hp ha r i, roundStartDist_eq_div]
        have ha_pos : 0 < a := by linarith
        have ha1 : 0 < a - 1 := by linarith
        have hfrac : (a ^ i - 1) / (a * (a - 1)) ≤ a ^ i / a / (a - 1) := by
          rw [div_div, div_le_div_iff_of_pos_right (mul_pos ha_pos ha1)]
          linarith
        calc
          (a ^ i - 1) / (a * (a - 1)) * K ≤ a ^ i / a / (a - 1) * K :=
            mul_le_mul_of_nonneg_right hfrac hK_pos.le
          _ = a ^ i / a * (K / (a - 1)) := by ring
      have hs_le_y : roundStartDist a i ≤ |y| := hdiry ▸ hrx_ge
      nlinarith [hC_K, hC_gt]
    · -- Phase 2 coordinate (`m_i < |y| ≤ rEnd i`).
      have hm_lt : roundMidDist a r i < |y| := not_le.mp hmid
      set t_exp := multimodalCumTime p a r (i + 1) - |y|
      have ht_nn : 0 ≤ t_exp := by
        dsimp only [t_exp]
        rw [multimodalCumTime_succ, multimodalRoundDur_eq_even hp ha r i]
        have hcum_nn : 0 ≤ multimodalCumTime p a r i := multimodalCumTime_nonneg ha hr0.le hr1.le i
        have hdur_ge : roundEndDist a i ≤ roundStartDist a i * K := by
          rw [roundEndDist_eq ha i]
          dsimp only [K]
          have ha2 : 1 < a ^ 2 := by nlinarith
          have hstep : a ^ 2 ≤ 2 + ((p : ℝ) + 2 * r) * (a ^ 2 - 1) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
          linarith
        linarith
      have hexp : A.explored y t_exp := by
        rw [evenAlg_explored_iff, multimodalExplored_iff]
        right
        refine ⟨i, Or.inr ⟨hdiry.symm ▸ hm_lt.le, hdiry.symm ▸ hy_hi, ?_⟩⟩
        rw [hdiry]
      refine le_trans (explorationTime_le _ ht_nn hexp) (ENNReal.ofReal_le_ofReal ?_)
      have hmid_val : roundMidDist a r i = roundStartDist a i * (r * (a ^ 2 - 1) + 1) := by
        rw [roundMidDist_eq_mul ha r i]; ring
      have hcum_succ_le :
          multimodalCumTime p a r (i + 1) ≤ (C + 1) * roundMidDist a r i := by
        rw [multimodalCumTime_even hp ha r (i + 1), hmid_val, roundStartDist_eq_div]
        have hph2_eq : (a / (a - 1)) * K = (C + 1) * (r * (a ^ 2 - 1) + 1) := by
          have hden : 0 < r * (a ^ 2 - 1) + 1 := by
            have : 0 < r * (a ^ 2 - 1) := mul_pos hr0 (by nlinarith)
            linarith
          have h1 : (a / (a - 1)) * K / (r * (a ^ 2 - 1) + 1) = C + 1 := by
            dsimp only [K]; linarith
          exact (div_eq_iff hden.ne').mp h1
        have hfrac : (a ^ (i + 1) - 1) / (a * (a - 1)) ≤ a ^ i / a * (a / (a - 1)) := by
          have ha0 : 0 < a := by linarith
          have ha1 : 0 < a - 1 := by linarith
          have hEq : a ^ i / a * (a / (a - 1)) = a ^ (i + 1) / (a * (a - 1)) := by
            rw [pow_succ]; field_simp [ha0.ne', ha1.ne']
          rw [hEq, div_le_div_iff_of_pos_right (mul_pos ha0 ha1)]
          linarith
        calc
          (a ^ (i + 1) - 1) / (a * (a - 1)) * K
              ≤ a ^ i / a * (a / (a - 1)) * K := mul_le_mul_of_nonneg_right hfrac hK_pos.le
          _ = a ^ i / a * ((a / (a - 1)) * K) := by ring
          _ = a ^ i / a * ((C + 1) * (r * (a ^ 2 - 1) + 1)) := by rw [hph2_eq]
          _ = (C + 1) * (a ^ i / a * (r * (a ^ 2 - 1) + 1)) := by ring
      dsimp only [t_exp]
      nlinarith
  · exact evenAlg_cr_ge hp hpos ha hr0 hr1 hC_K

end Papers.arxiv_2502_07000

