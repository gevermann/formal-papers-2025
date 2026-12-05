module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.WidthReductionCore
public import Papers.arxiv_2506_01832.WidthReductionIter
public import Papers.arxiv_2506_01832.WidthReductionGroup
import Cslib.Probability.StatisticalDistance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width-reduction theorem (`thm:reduction`, Section 6.2)

This module proves Theorem 1.3 (`thm_reduction`, Section 6.2) and its spill-free specialization
`thm_reduction_no_spill` by combining `BlockProduct.exists_groupBlocksClean`, `fools_junta_rep`,
and `iter_grow_width_rep` (from `WidthReductionGroup.lean`) across `O_G(1)` Phase-2 length-shrinking
rounds followed by Phase-1 width growth.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator Cslib.Probability.PMF

/-! ### Phase 2 length-shrinking recurrence and termination -/

/-- Simple `Nat.clog 2 k ≤ k` bound. -/
private lemma clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Round-by-round length recurrence for Phase 2. -/
private def lRound (ℓ_start b Δ : ℕ) : ℕ → ℕ
  | 0 => ℓ_start
  | j + 1 => lRound ℓ_start b Δ j / b + 1 + (j + 1) * Δ

private lemma lRound_le_formula {ℓ_start b Δ : ℕ} (hb2 : 2 ≤ b) (j : ℕ) :
    lRound ℓ_start b Δ j ≤ ℓ_start / b ^ j + 4 + 2 * j * Δ := by
  induction j with
  | zero => simp [lRound]
  | succ j ih =>
    simp only [lRound]
    have hdiv1 : lRound ℓ_start b Δ j / b ≤ (ℓ_start / b ^ j + (4 + 2 * j * Δ)) / b :=
      Nat.div_le_div_right (by omega)
    have hadd_div : (ℓ_start / b ^ j + (4 + 2 * j * Δ)) / b ≤
        (ℓ_start / b ^ j) / b + (4 + 2 * j * Δ) / b + 1 := by
      rw [Nat.add_div (by omega : 0 < b)]
      split_ifs <;> omega
    have hdiv_pow : (ℓ_start / b ^ j) / b = ℓ_start / b ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hdiv_rem : (4 + 2 * j * Δ) / b ≤ 2 + j * Δ := by
      have h1 : (4 + 2 * j * Δ) / b ≤ (4 + 2 * j * Δ) / 2 :=
        Nat.div_le_div_left hb2 (by norm_num : 0 < 2)
      have h2 : (4 + 2 * j * Δ) / 2 = 2 + j * Δ := by
        have heq : 4 + 2 * j * Δ = 2 * (2 + j * Δ) := by ring
        rw [heq, Nat.mul_div_cancel_left _ (by norm_num)]
      omega
    have hmul : (j + 1) * Δ = j * Δ + Δ := Nat.succ_mul j Δ
    have hmul2 : 2 * (j + 1) * Δ = 2 * (j * Δ) + 2 * Δ := by ring
    calc lRound ℓ_start b Δ j / b + 1 + (j + 1) * Δ
        ≤ ((ℓ_start / b ^ j) / b + (4 + 2 * j * Δ) / b + 1) + 1 + (j + 1) * Δ := by omega
      _ ≤ ℓ_start / b ^ (j + 1) + (2 + j * Δ) + 1 + 1 + (j * Δ + Δ) := by
          rw [hdiv_pow, hmul]; omega
      _ ≤ ℓ_start / b ^ (j + 1) + 4 + 2 * (j + 1) * Δ := by
          rw [hmul2]; omega

private lemma four_mul_sq_le_two_pow_pred {a : ℕ} (ha : 16 ≤ a) :
    4 * a ^ 2 ≤ 2 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 4 * (k + 1) ^ 2 ≤ 2 * (4 * k ^ 2) := by nlinarith
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Key Phase-2 termination bound: after `r_m = 155 * clog 2 (m + 2) + 4200` rounds of batching by
`b = max 2 (L / w₀ + 1)`, we have `ℓ_start < b ^ r_m` for ALL `m` and `L ≥ 1`. -/
private lemma ell_start_lt_b_pow_rm {m L : ℕ} (hL1 : 1 ≤ L) :
    let w₀ : ℕ := max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))
    let ℓ_start : ℕ := m ^ 5 * 2 ^ (30 * w₀)
    let b : ℕ := max 2 (L / w₀ + 1)
    let r_m : ℕ := 155 * Nat.clog 2 (m + 2) + 4200
    ℓ_start < b ^ r_m := by
  intro w₀ ℓ_start b r_m
  have hm_pow : m ^ 5 ≤ 2 ^ (5 * Nat.clog 2 (m + 2)) := by
    have hm1 : m ≤ 2 ^ Nat.clog 2 (m + 2) := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2); omega
    calc m ^ 5 ≤ (2 ^ Nat.clog 2 (m + 2)) ^ 5 := Nat.pow_le_pow_left hm1 5
      _ = 2 ^ (5 * Nat.clog 2 (m + 2)) := by rw [← pow_mul, Nat.mul_comm]
  have hℓ_le : ℓ_start ≤ 2 ^ (5 * Nat.clog 2 (m + 2) + 30 * w₀) := by
    dsimp only [ℓ_start]
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hm_pow
  set k : ℕ := Nat.clog 2 (L + 1)
  have hb2 : 2 ≤ b := le_max_left _ _
  by_cases hk : k ≤ 5 * Nat.clog 2 (m + 2) + 120
  · have hw0_le : w₀ ≤ 5 * Nat.clog 2 (m + 2) + 132 := by
      have hm_le : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (m + 2) :=
        Nat.clog_mono_right 2 (by omega)
      dsimp only [w₀]; omega
    have hexp : 5 * Nat.clog 2 (m + 2) + 30 * w₀ < r_m := by
      dsimp only [r_m]; omega
    calc ℓ_start ≤ 2 ^ (5 * Nat.clog 2 (m + 2) + 30 * w₀) := hℓ_le
      _ < 2 ^ r_m := Nat.pow_lt_pow_right (by norm_num) hexp
      _ ≤ b ^ r_m := Nat.pow_le_pow_left hb2 r_m
  · push Not at hk
    have hw0_eq : w₀ = k + 12 := by
      have hm_le : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (m + 2) :=
        Nat.clog_mono_right 2 (by omega)
      dsimp only [w₀]; omega
    have h2k_le_L : 2 ^ (k - 1) ≤ L := by
      have hlt : 2 ^ (k - 1) < L + 1 := by
        have hnot : ¬ k ≤ k - 1 := by omega
        rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)] at hnot
        omega
      omega
    have h4k2 : 4 * k ^ 2 ≤ L := (four_mul_sq_le_two_pow_pred (by omega)).trans h2k_le_L
    have hL_lt_b2 : L < b ^ 2 := by
      have hbw_gt : L < b * w₀ := by
        have h1 : L / w₀ + 1 ≤ b := le_max_right _ _
        have h2 : L < w₀ * (L / w₀ + 1) := Nat.lt_mul_div_succ L (by omega)
        calc L < w₀ * (L / w₀ + 1) := h2
          _ ≤ w₀ * b := Nat.mul_le_mul_left w₀ h1
          _ = b * w₀ := Nat.mul_comm _ _
      have hw0_le_2k : w₀ ≤ 2 * k := by omega
      have hL_lt_2kb : L < 2 * k * b := hbw_gt.trans_le (by nlinarith)
      have hsq : L * L < (4 * k ^ 2) * b ^ 2 := by nlinarith
      have hsq2 : L * L < L * b ^ 2 := hsq.trans_le (Nat.mul_le_mul_right (b ^ 2) h4k2)
      exact Nat.lt_of_mul_lt_mul_left hsq2
    have hexp_lt : 5 * Nat.clog 2 (m + 2) + 30 * w₀ < 40 * (k - 1) := by omega
    calc ℓ_start ≤ 2 ^ (5 * Nat.clog 2 (m + 2) + 30 * w₀) := hℓ_le
      _ < 2 ^ (40 * (k - 1)) := Nat.pow_lt_pow_right (by norm_num) hexp_lt
      _ = (2 ^ (k - 1)) ^ 40 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ L ^ 40 := Nat.pow_le_pow_left h2k_le_L 40
      _ ≤ (b ^ 2) ^ 40 := Nat.pow_le_pow_left hL_lt_b2.le 40
      _ = b ^ 80 := by rw [← pow_mul]
      _ ≤ b ^ r_m := Nat.pow_le_pow_right (by omega) (by dsimp only [r_m]; omega)

/-- Every Phase-2 round length stays bounded by `ℓ_start`. -/
private lemma lRound_le_ell_start {m L : ℕ} (hm2 : 2 ≤ m) :
    let w₀ : ℕ := max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))
    let ℓ_start : ℕ := m ^ 5 * 2 ^ (30 * w₀)
    let b : ℕ := max 2 (L / w₀ + 1)
    let Δ : ℕ := 4 * (L / (2 * w₀))
    let r_m : ℕ := 155 * Nat.clog 2 (m + 2) + 4200
    ∀ j ≤ r_m, lRound ℓ_start b Δ j ≤ ℓ_start := by
  intro w₀ ℓ_start b Δ r_m
  have hw12 : 12 ≤ w₀ := le_max_left _ _
  have hL_le : L ≤ 2 ^ w₀ := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (L + 1)
    have h2 : 2 ^ Nat.clog 2 (L + 1) ≤ 2 ^ w₀ :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (by omega) (le_max_right _ _))
    omega
  have hm_le : m ≤ 2 ^ w₀ := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ w₀ :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
    omega
  have hrm_le : r_m ≤ 2 ^ 12 * 2 ^ w₀ := by
    have hclog_m : Nat.clog 2 (m + 2) ≤ m + 2 := clog_two_le_self (m + 2)
    have hrm1 : r_m ≤ 2 ^ 12 * m := by dsimp only [r_m]; omega
    exact hrm1.trans (Nat.mul_le_mul_left (2 ^ 12) hm_le)
  have hΔ_le : Δ ≤ 2 * 2 ^ w₀ := by
    have h2 : 4 * (L / (2 * w₀)) ≤ 2 * L := by
      have := Nat.div_mul_le_self L (2 * w₀)
      nlinarith
    dsimp only [Δ]; omega
  have hstep_small : 1 + r_m * Δ ≤ ℓ_start / 2 := by
    have h1 : 1 + r_m * Δ ≤ 2 ^ (14 + 2 * w₀) := by
      have hmul : r_m * Δ ≤ (2 ^ 12 * 2 ^ w₀) * (2 * 2 ^ w₀) := Nat.mul_le_mul hrm_le hΔ_le
      have hpow : (2 ^ 12 * 2 ^ w₀) * (2 * 2 ^ w₀) = 2 ^ (13 + 2 * w₀) := by
        rw [pow_add, show 2 * w₀ = w₀ + w₀ by omega, pow_add]; ring
      have hpow14 : 2 ^ (14 + 2 * w₀) = 2 * 2 ^ (13 + 2 * w₀) := by
        rw [show 14 + 2 * w₀ = (13 + 2 * w₀) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (13 + 2 * w₀) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have h2 : 2 ^ (14 + 2 * w₀) ≤ ℓ_start / 2 := by
      have hm5 : 2 ≤ m ^ 5 := by
        calc 2 ≤ 2 ^ 5 := by norm_num
          _ ≤ m ^ 5 := Nat.pow_le_pow_left hm2 5
      have hexp : 14 + 2 * w₀ ≤ 30 * w₀ := by omega
      have hpow : 2 ^ (14 + 2 * w₀) ≤ 2 ^ (30 * w₀) := Nat.pow_le_pow_right (by norm_num) hexp
      have hmul : 2 * 2 ^ (30 * w₀) ≤ ℓ_start := Nat.mul_le_mul_right _ hm5
      omega
    exact h1.trans h2
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [lRound]
    have hih := ih (by omega)
    have hdiv : lRound ℓ_start b Δ j / b ≤ ℓ_start / 2 := by
      calc lRound ℓ_start b Δ j / b ≤ ℓ_start / b := Nat.div_le_div_right hih
        _ ≤ ℓ_start / 2 := Nat.div_le_div_left (le_max_left _ _) (by norm_num)
    have hj_mul : (j + 1) * Δ ≤ r_m * Δ := Nat.mul_le_mul_right Δ hj
    omega

/-- Backward induction over Phase-2 rounds `j = r_m, r_m - 1, …, 0`: produces a PRG fooling
`(lRound ℓ_start b Δ j, 2 * w₀, 2 * L)`-block products with `spillDepCount ≤ (j + 1) * Δ` in
representation operator norm. -/
private theorem phase2_rounds_rep {G : Type*} [Group G] [Fintype G]
    (hm2 : 2 ≤ Fintype.card G) (hG : IsThetaMixing (1 / (Fintype.card G : ℝ)) G)
    {n s₁ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (L : ℕ) (hL_def : L = max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1))
    (ℓ_cap : ℕ)
    (hℓ_start_le_cap :
      Fintype.card G ^ 5 *
        2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L + 1) + 12))) ≤
      ℓ_cap)
    (P₁ : BitString s₁ → BitString n)
    (hP₁ : ∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
      ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) :
    let m := Fintype.card G
    let w₀ := max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))
    let ℓ_start := m ^ 5 * 2 ^ (30 * w₀)
    let b := max 2 (L / w₀ + 1)
    let Δ := 4 * (L / (2 * w₀))
    let r_m := 155 * Nat.clog 2 (m + 2) + 4200
    let t2 := 2 * Nat.clog 2 ((b * w₀) / w₀ + 2)
    let w2 := max w₀ (2 * (b * w₀))
    let stepCost := t2 * (s₁ + (2 ^ 38 * (Nat.clog 2 (m + 2) + 11) ^ 2) *
      ((L + w2) * Nat.clog 2 (w2 + 2) + Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1))
    let baseSeed := 3 * (lRound ℓ_start b Δ r_m * (2 * w₀) + 2 * L) +
      2 * Nat.clog 2 (Nat.ceil (2 / ε) + 1) + 2 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 14
    ∀ d ≤ r_m,
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ baseSeed + d * stepCost ∧
        FoolsBlockProductsRepBounded (lRound ℓ_start b Δ (r_m - d))
          (2 * w₀) (2 * L) ((r_m - d + 1) * Δ) G (genDist P)
          ((1 + 5 * (d : ℝ) * (t2 : ℝ)) * ε) := by
  intro m w₀ ℓ_start b Δ r_m t2 w2 stepCost baseSeed d
  have hw12 : 12 ≤ w₀ := le_max_left _ _
  have hwm : Nat.clog 2 (m + 1) ≤ w₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLw : Nat.clog 2 (L + 1) + 12 ≤ w₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb1 : 1 ≤ b := le_trans (by norm_num) (le_max_left _ _)
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_mul, add_zero, Nat.cast_zero, mul_zero, one_mul]
    obtain ⟨s, P, hs_le, hP⟩ := fools_junta_rep (G := G) n (lRound ℓ_start b Δ r_m)
      (2 * w₀) (2 * L) ((r_m + 1) * Δ) hε0
    exact ⟨s, P, hs_le, hP⟩
  | succ d ih =>
    intro hd
    obtain ⟨s_prev, P_prev, hs_prev, hP_prev⟩ := ih (by omega)
    let j : ℕ := r_m - (d + 1)
    have hj_succ : r_m - d = j + 1 := by omega
    rw [hj_succ] at hP_prev
    have hLnext_le_start : lRound ℓ_start b Δ (j + 1) ≤ ℓ_start :=
      lRound_le_ell_start hm2 (j + 1) (by dsimp only [j, r_m, m]; omega)
    have hLnext_le_cap : lRound ℓ_start b Δ (j + 1) ≤ ℓ_cap :=
      hLnext_le_start.trans hℓ_start_le_cap
    have hmin_eq : min (lRound ℓ_start b Δ (j + 1)) ℓ_start = lRound ℓ_start b Δ (j + 1) :=
      min_eq_left hLnext_le_start
    have hsd_eq : (j + 1 + 1) * Δ = (j + 1) * Δ + Δ := by ring
    have hP_in : FoolsBlockProductsRepBounded
        (min (lRound ℓ_start b Δ (j + 1)) (m ^ 5 * 2 ^ (30 * w₀)))
        (2 * w₀) (2 * L) ((j + 1) * Δ + Δ) G (genDist P_prev)
        ((1 + 5 * (d : ℝ) * (t2 : ℝ)) * ε) := by
      rw [hmin_eq, ← hsd_eq]; exact hP_prev
    have hε_prev : 0 ≤ (1 + 5 * (d : ℝ) * (t2 : ℝ)) * ε := by positivity
    obtain ⟨s_add, P_cur, hs_add, hP_cur⟩ :=
      iter_grow_width_rep (target := b * w₀) (ℓ_cap := lRound ℓ_start b Δ (j + 1))
        (s_max := (j + 1) * Δ) hm2 hG hε0 hεhalf hε_prev L hL_def hw12 hwm hLw
        P_prev hP_in P₁ (fun ℓ' B' hℓ' => hP₁ ℓ' B' (hℓ'.trans hLnext_le_cap))
    refine ⟨s_prev + s_add, P_cur, ?_, ?_⟩
    · calc s_prev + s_add
          ≤ (baseSeed + d * stepCost) + stepCost := Nat.add_le_add hs_prev hs_add
        _ = baseSeed + (d + 1) * stepCost := by ring
    · let _ : TopologicalSpace G := ⊥
      intro c ℓ' B hℓ' hsd
      obtain ⟨ℓ_g, B_g, hℓ_g_le, hsd_g_le, heval_g⟩ := B.exists_groupBlocksClean b hb1
      have hℓ_g_bound : ℓ_g ≤ lRound ℓ_start b Δ (j + 1) := by
        calc ℓ_g ≤ ℓ' / b + 1 + B.spillDepCount := hℓ_g_le
          _ ≤ lRound ℓ_start b Δ j / b + 1 + (j + 1) * Δ :=
              Nat.add_le_add (Nat.add_le_add_right (Nat.div_le_div_right hℓ') 1) hsd
          _ = lRound ℓ_start b Δ (j + 1) := rfl
      have hℓ_g_min : ℓ_g ≤ min (lRound ℓ_start b Δ (j + 1)) (m ^ 5 * 2 ^ (30 * (b * w₀))) := by
        refine le_min hℓ_g_bound (hℓ_g_bound.trans (hLnext_le_start.trans ?_))
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left 30 (Nat.le_mul_of_pos_left w₀ hb1)))
      have hBw : 2 * (b * w₀) = b * (2 * w₀) := by ring
      let B_g' : BlockProduct n ℓ_g (2 * (b * w₀)) (2 * L) G :=
        B_g.weaken (le_of_eq hBw.symm) le_rfl
      have hsd_g' : B_g'.spillDepCount ≤ (j + 1) * Δ := by
        rw [B_g.spillDepCount_weaken]; exact hsd_g_le.trans hsd
      have heval_g' : B_g'.eval = B.eval := funext fun x =>
        (B_g.eval_weaken (le_of_eq hBw.symm) le_rfl x).trans (heval_g x)
      have hbnd := hP_cur c ℓ_g B_g' hℓ_g_min hsd_g'
      rw [heval_g'] at hbnd
      have herr : (1 + 5 * (d : ℝ) * (t2 : ℝ)) * ε + 5 * (t2 : ℝ) * ε =
          (1 + 5 * ((d + 1 : ℕ) : ℝ) * (t2 : ℝ)) * ε := by push_cast; ring
      rwa [herr] at hbnd

/-- Parametric seed-bound arithmetic for `thm_reduction`, avoiding unary expansion of `2 ^ 38`. -/
private lemma reduction_seed_arith {P38 logM r_m s₁ LLn L w logL1 A_log : ℕ}
    (hP38 : 1 ≤ P38) (hA1 : 1 ≤ A_log) (hrm_pos : 1 ≤ r_m)
    {s_base s_p2 s_p1 : ℕ}
    (hs_base : s_base ≤ 3 * (8 * (logM + L + 12) + 8 * r_m * L + 2 * L) +
      2 * (L + 2) + 2 * LLn + 14)
    (hs_p2 : s_p2 ≤ r_m * (2 * A_log * (s₁ + P38 * (logM + 11) ^ 2 *
      ((3 * L + 4 * (logM + L + 12)) * (2 * A_log + logM + 12) + LLn + 1))))
    (hs_p1 : s_p1 ≤ 2 * A_log * (s₁ + P38 * (logM + 11) ^ 2 *
      ((L + (logM + L + 12) + 2 * w + 2 * logL1) * (2 * A_log + logM + 12) + LLn + 1))) :
    s_base + s_p2 + s_p1 ≤
      (200 * P38 * (r_m + 1) * (logM + 12) ^ 4) *
        ((s₁ + LLn) * A_log + (logL1 + L + w + 1) * A_log ^ 2) := by
  set M12 : ℕ := logM + 12
  set C0 : ℕ := P38 * M12 ^ 2
  set S : ℕ := logL1 + L + w + 1
  have hM12_ge : 12 ≤ M12 := by omega
  have hlogM_le : logM + 11 ≤ M12 := by omega
  have hA_le_A2 : A_log ≤ A_log ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right A_log hA1
  have h1_le_A2 : 1 ≤ A_log ^ 2 := hA1.trans hA_le_A2
  have h1_le_S : 1 ≤ S := by omega
  have hL_le_S : L ≤ S := by omega
  have h1_le_M12_sq : 1 ≤ M12 ^ 2 := Nat.one_le_pow 2 M12 (by omega)
  have h2AL : 2 * A_log + M12 ≤ 2 * M12 * A_log := by
    have h1 : 2 * A_log ≤ M12 * A_log := Nat.mul_le_mul_right A_log (by omega)
    have h2 : M12 ≤ M12 * A_log := Nat.le_mul_of_pos_right M12 hA1
    have heq : 2 * M12 * A_log = M12 * A_log + M12 * A_log := by ring
    omega
  have hM12_S : M12 + L ≤ M12 * S := by
    have h1 : M12 * 1 + M12 * L ≤ M12 * (1 + L) := by rw [mul_add]
    have h2 : M12 * (1 + L) ≤ M12 * S := Nat.mul_le_mul_left M12 (by omega)
    have h3 : L ≤ M12 * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  have hbase_le : s_base ≤ 60 * ((r_m + 1) * M12 * S) + 2 * LLn := by
    have hrL : r_m * L ≤ (r_m + 1) * M12 * S := by
      have h1 : r_m ≤ (r_m + 1) * M12 :=
        (Nat.le_succ r_m).trans (Nat.le_mul_of_pos_right (r_m + 1) (by omega))
      exact Nat.mul_le_mul h1 hL_le_S
    have hMS : M12 * S ≤ (r_m + 1) * M12 * S :=
      Nat.mul_le_mul_right S (Nat.le_mul_of_pos_left M12 (by omega))
    have hS_le : S ≤ (r_m + 1) * M12 * S :=
      (Nat.le_mul_of_pos_left S (by omega : 0 < M12)).trans hMS
    have hbase1 : 3 * (8 * (logM + L + 12) + 8 * r_m * L + 2 * L) + 2 * (L + 2) + 14 =
        24 * (M12 + L) + 24 * (r_m * L) + 8 * L + 18 := by dsimp only [M12]; ring
    linarith only [hs_base, hbase1, hM12_S, hrL, hMS, hS_le, h1_le_S, hL_le_S]
  have h1_le_MSA : 1 ≤ M12 ^ 2 * S * A_log :=
    Nat.mul_pos (Nat.mul_pos h1_le_M12_sq h1_le_S) hA1
  have hp2_inner : (3 * L + 4 * (logM + L + 12)) * (2 * A_log + logM + 12) + LLn + 1 ≤
      16 * M12 ^ 2 * S * A_log + LLn := by
    have hlin : 3 * L + 4 * (logM + L + 12) ≤ 7 * M12 * S := by
      have h1 : 3 * L + 4 * (M12 + L) ≤ 7 * (M12 + L) := by omega
      have h2 : 7 * (M12 + L) ≤ 7 * (M12 * S) := Nat.mul_le_mul_left 7 hM12_S
      have heq : 3 * L + 4 * (logM + L + 12) = 3 * L + 4 * (M12 + L) := by dsimp only [M12]; ring
      have heq7 : 7 * (M12 * S) = 7 * M12 * S := by ring
      rw [heq]; linarith only [h1, h2, heq7]
    have hmul : (3 * L + 4 * (logM + L + 12)) * (2 * A_log + M12) ≤
        (7 * M12 * S) * (2 * M12 * A_log) := Nat.mul_le_mul hlin h2AL
    have heq : (7 * M12 * S) * (2 * M12 * A_log) = 14 * M12 ^ 2 * S * A_log := by ring
    change (3 * L + 4 * (logM + L + 12)) * (2 * A_log + M12) + LLn + 1 ≤ _
    linarith only [hmul, heq, h1_le_MSA]
  have hp2_le : s_p2 ≤ 2 * r_m * A_log * s₁ +
      32 * r_m * C0 * M12 ^ 2 * S * A_log ^ 2 + 2 * r_m * C0 * LLn * A_log := by
    have hC : P38 * (logM + 11) ^ 2 ≤ C0 :=
      Nat.mul_le_mul_left P38 (Nat.pow_le_pow_left hlogM_le 2)
    have hstep1 : s₁ + P38 * (logM + 11) ^ 2 *
        ((3 * L + 4 * (logM + L + 12)) * (2 * A_log + logM + 12) + LLn + 1) ≤
        s₁ + C0 * (16 * M12 ^ 2 * S * A_log + LLn) :=
      Nat.add_le_add_left (Nat.mul_le_mul hC hp2_inner) s₁
    have hstep2 := hs_p2.trans (Nat.mul_le_mul_left r_m (Nat.mul_le_mul_left (2 * A_log) hstep1))
    calc s_p2 ≤ r_m * (2 * A_log * (s₁ + C0 * (16 * M12 ^ 2 * S * A_log + LLn))) := hstep2
      _ = 2 * r_m * A_log * s₁ + 32 * r_m * C0 * M12 ^ 2 * S * A_log ^ 2 +
            2 * r_m * C0 * LLn * A_log := by ring
  have hp1_inner : (L + (logM + L + 12) + 2 * w + 2 * logL1) * (2 * A_log + logM + 12) + LLn + 1 ≤
      8 * M12 ^ 2 * S * A_log + LLn := by
    have hlin : L + (logM + L + 12) + 2 * w + 2 * logL1 ≤ 3 * M12 * S := by
      have h1 : 2 * w + 2 * logL1 + L ≤ 2 * S := by omega
      have h2 : 2 * S ≤ 2 * (M12 * S) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left S (by omega))
      have heq : L + (logM + L + 12) + 2 * w + 2 * logL1 = (M12 + L) + (2 * w + 2 * logL1 + L) := by
        dsimp only [M12]; ring
      have heq3 : 3 * M12 * S = M12 * S + 2 * (M12 * S) := by ring
      rw [heq, heq3]; linarith only [hM12_S, h1, h2]
    have hmul : (L + (logM + L + 12) + 2 * w + 2 * logL1) * (2 * A_log + M12) ≤
        (3 * M12 * S) * (2 * M12 * A_log) := Nat.mul_le_mul hlin h2AL
    have heq : (3 * M12 * S) * (2 * M12 * A_log) = 6 * M12 ^ 2 * S * A_log := by ring
    change (L + (logM + L + 12) + 2 * w + 2 * logL1) * (2 * A_log + M12) + LLn + 1 ≤ _
    linarith only [hmul, heq, h1_le_MSA]
  have hp1_le : s_p1 ≤ 2 * A_log * s₁ +
      16 * C0 * M12 ^ 2 * S * A_log ^ 2 + 2 * C0 * LLn * A_log := by
    have hC : P38 * (logM + 11) ^ 2 ≤ C0 :=
      Nat.mul_le_mul_left P38 (Nat.pow_le_pow_left hlogM_le 2)
    have hstep1 : s₁ + P38 * (logM + 11) ^ 2 *
        ((L + (logM + L + 12) + 2 * w + 2 * logL1) * (2 * A_log + logM + 12) + LLn + 1) ≤
        s₁ + C0 * (8 * M12 ^ 2 * S * A_log + LLn) :=
      Nat.add_le_add_left (Nat.mul_le_mul hC hp1_inner) s₁
    have hstep2 := hs_p1.trans (Nat.mul_le_mul_left (2 * A_log) hstep1)
    calc s_p1 ≤ 2 * A_log * (s₁ + C0 * (8 * M12 ^ 2 * S * A_log + LLn)) := hstep2
      _ = 2 * A_log * s₁ + 16 * C0 * M12 ^ 2 * S * A_log ^ 2 + 2 * C0 * LLn * A_log := by ring
  set Ktot : ℕ := P38 * (r_m + 1) * M12 ^ 4
  have hC0_M2 : C0 * M12 ^ 2 = P38 * M12 ^ 4 := by dsimp only [C0]; ring
  have hK_ge_C0 : C0 ≤ Ktot := by
    have h1 : 1 ≤ (r_m + 1) * M12 ^ 2 := Nat.mul_pos (by omega) h1_le_M12_sq
    calc C0 = C0 * 1 := (Nat.mul_one _).symm
      _ ≤ C0 * ((r_m + 1) * M12 ^ 2) := Nat.mul_le_mul_left C0 h1
      _ = Ktot := by dsimp only [Ktot, C0]; ring
  have hK_ge_rC0 : (r_m + 1) * C0 ≤ Ktot := by
    calc (r_m + 1) * C0 = (r_m + 1) * C0 * 1 := (Nat.mul_one _).symm
      _ ≤ (r_m + 1) * C0 * M12 ^ 2 := Nat.mul_le_mul_left _ h1_le_M12_sq
      _ = Ktot := by dsimp only [Ktot, C0]; ring
  have hK_ge_rM : (r_m + 1) * M12 ≤ Ktot := by
    have h1 : 1 ≤ P38 * M12 ^ 3 := Nat.mul_pos hP38 (Nat.one_le_pow 3 M12 (by omega))
    calc (r_m + 1) * M12 = (r_m + 1) * M12 * 1 := (Nat.mul_one _).symm
      _ ≤ (r_m + 1) * M12 * (P38 * M12 ^ 3) := Nat.mul_le_mul_left _ h1
      _ = Ktot := by dsimp only [Ktot]; ring
  have hK_ge_r1 : r_m + 1 ≤ Ktot := by
    have h1 : 1 ≤ P38 * M12 ^ 4 := Nat.mul_pos hP38 (Nat.one_le_pow 4 M12 (by omega))
    calc r_m + 1 = (r_m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (r_m + 1) * (P38 * M12 ^ 4) := Nat.mul_le_mul_left _ h1
      _ = Ktot := by dsimp only [Ktot]; ring
  have hbase_K : s_base ≤ 60 * Ktot * (S * A_log ^ 2) + 2 * Ktot * (LLn * A_log) := by
    have h1 : 60 * ((r_m + 1) * M12 * S) ≤ 60 * Ktot * (S * A_log ^ 2) := by
      calc 60 * ((r_m + 1) * M12 * S) = 60 * ((r_m + 1) * M12) * S * 1 := by ring
        _ ≤ 60 * Ktot * S * A_log ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right S (Nat.mul_le_mul_left 60 hK_ge_rM)) h1_le_A2
        _ = 60 * Ktot * (S * A_log ^ 2) := by ring
    have h2 : 2 * LLn ≤ 2 * Ktot * (LLn * A_log) := by
      have hK1 : 1 ≤ Ktot := (by omega : 1 ≤ r_m + 1).trans hK_ge_r1
      calc 2 * LLn = 2 * 1 * (LLn * 1) := by ring
        _ ≤ 2 * Ktot * (LLn * A_log) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK1) (Nat.mul_le_mul_left LLn hA1)
    exact hbase_le.trans (Nat.add_le_add h1 h2)
  have hp2_K : s_p2 ≤ 2 * Ktot * (s₁ * A_log) + 32 * Ktot * (S * A_log ^ 2) +
      2 * Ktot * (LLn * A_log) := by
    have h1 : 2 * r_m * A_log * s₁ ≤ 2 * Ktot * (s₁ * A_log) := by
      have hrK : r_m ≤ Ktot := (Nat.le_succ r_m).trans hK_ge_r1
      calc 2 * r_m * A_log * s₁ = 2 * r_m * (s₁ * A_log) := by ring
        _ ≤ 2 * Ktot * (s₁ * A_log) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrK)
    have h2 : 32 * r_m * C0 * M12 ^ 2 * S * A_log ^ 2 ≤ 32 * Ktot * (S * A_log ^ 2) := by
      have hrK : r_m * (C0 * M12 ^ 2) ≤ Ktot := by
        rw [hC0_M2]
        calc r_m * (P38 * M12 ^ 4) ≤ (r_m + 1) * (P38 * M12 ^ 4) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ = Ktot := by dsimp only [Ktot]; ring
      calc 32 * r_m * C0 * M12 ^ 2 * S * A_log ^ 2 =
            32 * (r_m * (C0 * M12 ^ 2)) * (S * A_log ^ 2) := by ring
        _ ≤ 32 * Ktot * (S * A_log ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hrK)
    have h3 : 2 * r_m * C0 * LLn * A_log ≤ 2 * Ktot * (LLn * A_log) := by
      have hrK : r_m * C0 ≤ Ktot :=
        (Nat.mul_le_mul_right C0 (Nat.le_succ r_m)).trans hK_ge_rC0
      calc 2 * r_m * C0 * LLn * A_log = 2 * (r_m * C0) * (LLn * A_log) := by ring
        _ ≤ 2 * Ktot * (LLn * A_log) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrK)
    exact hp2_le.trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
  have hp1_K : s_p1 ≤ 2 * Ktot * (s₁ * A_log) + 16 * Ktot * (S * A_log ^ 2) +
      2 * Ktot * (LLn * A_log) := by
    have hK1 : 1 ≤ Ktot := (by omega : 1 ≤ r_m + 1).trans hK_ge_r1
    have h1 : 2 * A_log * s₁ ≤ 2 * Ktot * (s₁ * A_log) := by
      calc 2 * A_log * s₁ = 2 * 1 * (s₁ * A_log) := by ring
        _ ≤ 2 * Ktot * (s₁ * A_log) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hK1)
    have h2 : 16 * C0 * M12 ^ 2 * S * A_log ^ 2 ≤ 16 * Ktot * (S * A_log ^ 2) := by
      have hCM : C0 * M12 ^ 2 ≤ Ktot := by
        rw [hC0_M2]
        calc P38 * M12 ^ 4 = 1 * (P38 * M12 ^ 4) := (Nat.one_mul _).symm
          _ ≤ (r_m + 1) * (P38 * M12 ^ 4) := Nat.mul_le_mul_right _ (by omega)
          _ = Ktot := by dsimp only [Ktot]; ring
      calc 16 * C0 * M12 ^ 2 * S * A_log ^ 2 = 16 * (C0 * M12 ^ 2) * (S * A_log ^ 2) := by ring
        _ ≤ 16 * Ktot * (S * A_log ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hCM)
    have h3 : 2 * C0 * LLn * A_log ≤ 2 * Ktot * (LLn * A_log) := by
      calc 2 * C0 * LLn * A_log = 2 * C0 * (LLn * A_log) := by ring
        _ ≤ 2 * Ktot * (LLn * A_log) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hK_ge_C0)
    exact hp1_le.trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
  have hsum := Nat.add_le_add (Nat.add_le_add hbase_K hp2_K) hp1_K
  have hsum_eq : 60 * Ktot * (S * A_log ^ 2) + 2 * Ktot * (LLn * A_log) +
      (2 * Ktot * (s₁ * A_log) + 32 * Ktot * (S * A_log ^ 2) + 2 * Ktot * (LLn * A_log)) +
      (2 * Ktot * (s₁ * A_log) + 16 * Ktot * (S * A_log ^ 2) + 2 * Ktot * (LLn * A_log)) =
      4 * (Ktot * (s₁ * A_log)) + 6 * (Ktot * (LLn * A_log)) + 108 * (Ktot * (S * A_log ^ 2)) := by
    ring
  have hrhs : (200 * P38 * (r_m + 1) * M12 ^ 4) * ((s₁ + LLn) * A_log + S * A_log ^ 2) =
      200 * (Ktot * (s₁ * A_log)) + 200 * (Ktot * (LLn * A_log)) +
        200 * (Ktot * (S * A_log ^ 2)) := by
    dsimp only [Ktot]; ring
  rw [hsum_eq] at hsum
  rw [hrhs]
  omega

/-! ### Theorem 1.3 (`thm:reduction`, Section 6.2) -/

/-- **Theorem 1.3 (`thm:reduction`, Section 6.2)** — Width reduction for finite mixing groups:
For every finite mixing group `G`, there exists a constant `c_G ≥ 1` (depending only on `G`) such
that for all `n, ℓ, w, s₁ : ℕ` and `ε ∈ (0, 1 / 2]`, setting
`L := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)`,
`ℓ_cap := max ℓ (|G| ^ 5 * 2 ^ (30 * max 12 (max (Nat.clog 2 (|G| + 1))`
`  (Nat.clog 2 (L + 1) + 12))))`,
and `A := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L + 2)`:
given any PRG `P₁ : BitString s₁ → BitString n` that `ε`-fools all `(ℓ', 1, 3 * L)`-block products
over `G` with `ℓ' ≤ ℓ_cap`, there exists an explicit PRG `P : BitString s → BitString n` of seed
length
`s ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +`
`  (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2)`
that `(c_G * A * ε)`-fools every `(ℓ, w, L)`-block product `B` over `G` with leading spill
(`B.spillDepCount = 0`, which holds automatically for all spill-free `(ℓ, w, 0)`-block products). -/
theorem thm_reduction {G : Type*} [Group G] [Fintype G]
    (hG : IsMixing G) :
    ∃ c_G : ℕ, 1 ≤ c_G ∧ ∀ (n ℓ w s₁ : ℕ) {ε : ℝ}
      (_hε0 : 0 < ε) (_hεhalf : ε ≤ 1 / 2),
      let L : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)
      let ℓ_cap : ℕ := max ℓ (Fintype.card G ^ 5 *
        2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L + 1) + 12))))
      let A : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L + 2)
      ∀ (P₁ : BitString s₁ → BitString n),
        (∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
          ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) →
        ∃ (s : ℕ) (P : BitString s → BitString n),
          s ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +
            (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2) ∧
          ∀ (B : BlockProduct n ℓ w L G),
            B.spillDepCount = 0 →
            FoolsFn (genDist P) ((c_G : ℝ) * (A : ℝ) * ε) B.eval := by
  let m : ℕ := Fintype.card G
  by_cases hm2 : 2 ≤ m
  · have hG_theta : IsThetaMixing (1 / (m : ℝ)) G := hG.isThetaMixing_inv_card
    let logM : ℕ := Nat.clog 2 (m + 2)
    let r_m : ℕ := 155 * logM + 4200
    let c_G : ℕ := 200 * 2 ^ 38 * m * (r_m + 1) * (logM + 12) ^ 4
    have hcG_pos : 1 ≤ c_G := by
      have h1 : 1 ≤ 2 ^ 38 := Nat.one_le_pow 38 2 (by norm_num)
      have h2 : 1 ≤ m := by omega
      have h3 : 1 ≤ r_m + 1 := Nat.succ_pos _
      have h4 : 1 ≤ (logM + 12) ^ 4 := Nat.one_le_pow 4 (logM + 12) (by omega)
      have h12 : 1 ≤ 200 * 2 ^ 38 * m := Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2
      have h34 : 1 ≤ (r_m + 1) * (logM + 12) ^ 4 := Nat.mul_pos h3 h4
      dsimp only [c_G]
      calc 1 ≤ (200 * 2 ^ 38 * m) * ((r_m + 1) * (logM + 12) ^ 4) := Nat.mul_pos h12 h34
        _ = 200 * 2 ^ 38 * m * (r_m + 1) * (logM + 12) ^ 4 := by ring
    refine ⟨c_G, hcG_pos, ?_⟩
    intro n ℓ w s₁ ε hε0 hεhalf L ℓ_cap A P₁ hP₁
    have hL1 : 1 ≤ L := le_max_left _ _
    have hA1 : 1 ≤ A := Nat.clog_pos (by norm_num) (by omega)
    let w₀ : ℕ := max 12 (max (Nat.clog 2 (m + 1)) (Nat.clog 2 (L + 1) + 12))
    let ℓ_start : ℕ := m ^ 5 * 2 ^ (30 * w₀)
    let b : ℕ := max 2 (L / w₀ + 1)
    let Δ : ℕ := 4 * (L / (2 * w₀))
    have hw12 : 12 ≤ w₀ := le_max_left _ _
    have hwm : Nat.clog 2 (m + 1) ≤ w₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hLw : Nat.clog 2 (L + 1) + 12 ≤ w₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    -- Phase 2: `r_m` rounds from base junta up to `(ℓ_start, 2 * w₀, 2 * L)` with `sd ≤ Δ`.
    obtain ⟨s_p2, P_p2, hs_p2_raw, hP_p2_raw⟩ :=
      phase2_rounds_rep hm2 hG_theta hε0 hεhalf L rfl ℓ_cap (le_max_right _ _) P₁ hP₁ r_m le_rfl
    rw [Nat.sub_self, zero_add, one_mul] at hP_p2_raw
    dsimp only [lRound] at hP_p2_raw
    -- Phase 1: grow width from `w₀` to `target₁ := max w (Nat.clog 2 (ℓ + 2))`.
    let target₁ : ℕ := max w (Nat.clog 2 (ℓ + 2))
    let t2 : ℕ := 2 * Nat.clog 2 ((b * w₀) / w₀ + 2)
    have hε_p2 : 0 ≤ (1 + 5 * (r_m : ℝ) * (t2 : ℝ)) * ε := by positivity
    have hP_p2_in : FoolsBlockProductsRepBounded
        (min ℓ_cap (m ^ 5 * 2 ^ (30 * w₀))) (2 * w₀) (2 * L) (0 + Δ) G (genDist P_p2)
        ((1 + 5 * (r_m : ℝ) * (t2 : ℝ)) * ε) := by
      rw [min_eq_right (le_max_right ℓ ℓ_start), zero_add]
      exact hP_p2_raw
    obtain ⟨s_p1, P_final, hs_p1_raw, hP_final⟩ :=
      iter_grow_width_rep (target := target₁) (ℓ_cap := ℓ_cap) (s_max := 0)
        hm2 hG_theta hε0 hεhalf hε_p2 L rfl hw12 hwm hLw P_p2 hP_p2_in P₁ hP₁
    refine ⟨s_p2 + s_p1, P_final, ?_, ?_⟩
    · -- Seed length bound via `reduction_seed_arith`.
      have hw0_le : w₀ ≤ logM + L + 12 := by
        have h1 : Nat.clog 2 (m + 1) ≤ logM := Nat.clog_mono_right 2 (by omega)
        have h2 : Nat.clog 2 (L + 1) ≤ L := by
          refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
          induction L with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => norm_num
            | succ k' =>
              have h1 := ih
              have h2 : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ 2 (by norm_num)
              rw [pow_succ']; omega
        dsimp only [w₀]; omega
      have hLrm_w0_le : lRound ℓ_start b Δ r_m * (2 * w₀) ≤
          8 * (logM + L + 12) + 8 * r_m * L := by
        have hlt := ell_start_lt_b_pow_rm (m := m) hL1
        have hform := lRound_le_formula (ℓ_start := ℓ_start) (b := b) (Δ := Δ) (le_max_left _ _) r_m
        have hdiv0 : ℓ_start / b ^ r_m = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv0, zero_add] at hform
        have hΔw0 : Δ * (2 * w₀) ≤ 4 * L := by
          have h1 : (L / (2 * w₀)) * (2 * w₀) ≤ L := Nat.div_mul_le_self L (2 * w₀)
          calc Δ * (2 * w₀) = 4 * ((L / (2 * w₀)) * (2 * w₀)) := by dsimp only [Δ]; ring
            _ ≤ 4 * L := Nat.mul_le_mul_left 4 h1
        calc lRound ℓ_start b Δ r_m * (2 * w₀)
            ≤ (4 + 2 * r_m * Δ) * (2 * w₀) := Nat.mul_le_mul_right (2 * w₀) hform
          _ = 8 * w₀ + 2 * r_m * (Δ * (2 * w₀)) := by ring
          _ ≤ 8 * (logM + L + 12) + 2 * r_m * (4 * L) :=
              Nat.add_le_add (Nat.mul_le_mul_left 8 hw0_le) (Nat.mul_le_mul_left (2 * r_m) hΔw0)
          _ = 8 * (logM + L + 12) + 8 * r_m * L := by ring
      have hceil2_le : Nat.clog 2 (Nat.ceil (2 / ε) + 1) ≤ L + 2 := by
        have hceil_le : Nat.ceil (2 / ε) ≤ 2 * Nat.ceil (1 / ε) := by
          refine Nat.ceil_le.mpr ?_
          have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
          push_cast
          linarith [show 2 / ε = 2 * (1 / ε) by ring]
        have hpow : Nat.ceil (2 / ε) + 1 ≤ 2 ^ (L + 2) := by
          have hL_ge : Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1 ≤ L := le_max_right _ _
          have hc := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (1 / ε) + 1)
          have hp : 2 ^ (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1) ≤ 2 ^ L :=
            Nat.pow_le_pow_right (by norm_num) hL_ge
          rw [pow_succ'] at hp
          have hp2 : 2 ^ L ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow
      have ht2_le : t2 ≤ 2 * A := by
        have hbw : (b * w₀) / w₀ = b := Nat.mul_div_cancel b (by omega)
        have hdiv : L / w₀ ≤ L / 12 := Nat.div_le_div_left hw12 (by norm_num)
        have hlogℓ : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by norm_num) (by omega)
        have hb2_le : b + 2 ≤ w + Nat.clog 2 (ℓ + 2) + L + 2 := by dsimp only [b]; omega
        dsimp only [t2]; rw [hbw]; exact Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hb2_le)
      have hw2_le : max w₀ (2 * (b * w₀)) ≤ 2 * L + 4 * (logM + L + 12) := by
        have hbw : b * w₀ ≤ L + 2 * w₀ := by
          have h1 : (L / w₀ + 1) * w₀ ≤ L + w₀ := by
            rw [Nat.add_mul, one_mul]
            have := Nat.div_mul_le_self L w₀; omega
          dsimp only [b]
          rcases max_choice 2 (L / w₀ + 1) with hmax | hmax <;> rw [hmax] <;> omega
        omega
      have hSA_pow : w + Nat.clog 2 (ℓ + 2) + L + 2 ≤ 2 ^ A :=
        Nat.le_pow_clog (by norm_num : 1 < 2) _
      have h4_le_2A : 4 ≤ 2 ^ A := by
        have hlogℓ : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by norm_num) (by omega)
        omega
      have h12_le_2M : 12 ≤ 2 ^ (logM + 12) :=
        (by norm_num : 12 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hM_pow : logM + 12 ≤ 2 ^ (logM + 12) := Nat.le_of_lt Nat.lt_two_pow_self
      have hmul_2AM : 2 ^ (2 * A + logM + 12) = 2 ^ A * (2 ^ A * 2 ^ (logM + 12)) := by
        rw [show 2 * A + logM + 12 = (A + A) + (logM + 12) by omega, pow_add, pow_add, mul_assoc]
      have hclog_w2 : Nat.clog 2 (max w₀ (2 * (b * w₀)) + 2) ≤ 2 * A + logM + 12 := by
        have h1 : max w₀ (2 * (b * w₀)) + 2 ≤ 2 ^ (2 * A + logM + 12) := by
          have hlin : max w₀ (2 * (b * w₀)) + 2 ≤ 6 * 2 ^ A + 4 * 2 ^ (logM + 12) := by omega
          have h6 : 6 * 2 ^ A ≤ 2 ^ A * 2 ^ (logM + 12) := by
            rw [Nat.mul_comm 6]
            exact Nat.mul_le_mul_left _ (by omega)
          have h4 : 4 * 2 ^ (logM + 12) ≤ 2 ^ A * 2 ^ (logM + 12) :=
            Nat.mul_le_mul_right _ h4_le_2A
          have hsum2 : 6 * 2 ^ A + 4 * 2 ^ (logM + 12) ≤ 2 * (2 ^ A * 2 ^ (logM + 12)) := by omega
          have h2A : 2 * (2 ^ A * 2 ^ (logM + 12)) ≤ 2 ^ A * (2 ^ A * 2 ^ (logM + 12)) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hmul_2AM]; exact hlin.trans (hsum2.trans h2A)
        exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h1
      have ht1_le : 2 * Nat.clog 2 (target₁ / w₀ + 2) ≤ 2 * A := by
        refine Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 ?_)
        have hdiv : target₁ / w₀ ≤ target₁ := Nat.div_le_self target₁ w₀
        dsimp only [target₁] at hdiv ⊢
        omega
      have hw1_le : max w₀ (2 * target₁) ≤ (logM + L + 12) + 2 * w + 2 * Nat.clog 2 (ℓ + 2) := by
        dsimp only [target₁]; omega
      have hclog_w1 : Nat.clog 2 (max w₀ (2 * target₁) + 2) ≤ 2 * A + logM + 12 := by
        have h1 : max w₀ (2 * target₁) + 2 ≤ 2 ^ (2 * A + logM + 12) := by
          have hlin : max w₀ (2 * target₁) + 2 ≤ 2 * 2 ^ A + 2 ^ (logM + 12) := by omega
          have h2 : 2 * 2 ^ A ≤ 2 ^ A * 2 ^ (logM + 12) := by
            rw [Nat.mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          have h1M : 2 ^ (logM + 12) ≤ 2 ^ A * 2 ^ (logM + 12) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hsum2 : 2 * 2 ^ A + 2 ^ (logM + 12) ≤ 2 * (2 ^ A * 2 ^ (logM + 12)) := by omega
          have h2A : 2 * (2 ^ A * 2 ^ (logM + 12)) ≤ 2 ^ A * (2 ^ A * 2 ^ (logM + 12)) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [hmul_2AM]; exact hlin.trans (hsum2.trans h2A)
        exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h1
      set baseSeed := 3 * (lRound ℓ_start b Δ r_m * (2 * w₀) + 2 * L) +
        2 * Nat.clog 2 (Nat.ceil (2 / ε) + 1) + 2 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 14
      set stepCost := t2 * (s₁ + (2 ^ 38 * (logM + 11) ^ 2) *
        ((L + max w₀ (2 * (b * w₀))) * Nat.clog 2 (max w₀ (2 * (b * w₀)) + 2) +
          Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1))
      have hbase_le : baseSeed ≤
          3 * (8 * (logM + L + 12) + 8 * r_m * L + 2 * L) +
          2 * (L + 2) + 2 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 14 := by
        dsimp only [baseSeed]; omega
      have hp2_step_le : r_m * stepCost ≤ r_m * (2 * A * (s₁ + 2 ^ 38 * (logM + 11) ^ 2 *
          ((3 * L + 4 * (logM + L + 12)) * (2 * A + logM + 12) +
            Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1))) := by
        refine Nat.mul_le_mul_left r_m (Nat.mul_le_mul ht2_le (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul (by omega) hclog_w2) _) 1)) s₁))
      have hp1_le : s_p1 ≤ 2 * A * (s₁ + 2 ^ 38 * (logM + 11) ^ 2 *
          ((L + (logM + L + 12) + 2 * w + 2 * Nat.clog 2 (ℓ + 2)) * (2 * A + logM + 12) +
            Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 1)) := by
        refine hs_p1_raw.trans (Nat.mul_le_mul ht1_le (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul (by omega) hclog_w1) _) 1)) s₁))
      have harith := reduction_seed_arith (P38 := 2 ^ 38) (logM := logM) (r_m := r_m)
        (s₁ := s₁) (LLn := Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) (L := L) (w := w)
        (logL1 := Nat.clog 2 (ℓ + 2)) (A_log := A)
        (Nat.one_le_pow 38 2 (by norm_num)) hA1 (by dsimp only [r_m]; omega)
        hbase_le hp2_step_le hp1_le
      have hcG_ge : 200 * 2 ^ 38 * (r_m + 1) * (logM + 12) ^ 4 ≤ c_G := by
        have heq : c_G = m * (200 * 2 ^ 38 * (r_m + 1) * (logM + 12) ^ 4) := by
          dsimp only [c_G]; ring
        rw [heq]
        exact Nat.le_mul_of_pos_left _ (by omega)
      calc s_p2 + s_p1 ≤ (baseSeed + r_m * stepCost) + s_p1 :=
            Nat.add_le_add hs_p2_raw le_rfl
        _ ≤ (200 * 2 ^ 38 * (r_m + 1) * (logM + 12) ^ 4) *
              ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +
                (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2) := harith
        _ ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +
              (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2) := Nat.mul_le_mul_right _ hcG_ge
    · -- Fooling bound: apply `foolsFn_of_foolsBlockProductsRepBounded` ONCE at the end.
      intro B hB_sd
      have hℓ_le_min : ℓ ≤ min ℓ_cap (m ^ 5 * 2 ^ (30 * target₁)) := by
        refine le_min (le_max_left _ _) ?_
        have hℓ_pow : ℓ ≤ 2 ^ target₁ := by
          have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (ℓ + 2)
          have h2 : 2 ^ Nat.clog 2 (ℓ + 2) ≤ 2 ^ target₁ :=
            Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
          omega
        have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega)
        calc ℓ ≤ 1 * 2 ^ target₁ := by simpa using hℓ_pow
          _ ≤ m ^ 5 * 2 ^ (30 * target₁) :=
              Nat.mul_le_mul hm5 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hw_le : w ≤ 2 * target₁ := by
        have : w ≤ target₁ := le_max_left _ _
        omega
      let B' : BlockProduct n ℓ (2 * target₁) (2 * L) G := B.weaken hw_le (by omega)
      have hB'_sd : B'.spillDepCount ≤ 0 := by
        rw [B.spillDepCount_weaken, hB_sd]
      have hB'_eval : B'.eval = B.eval := funext fun x => B.eval_weaken hw_le (by omega) x
      let t1 : ℕ := 2 * Nat.clog 2 (target₁ / w₀ + 2)
      have hε_tot : 0 ≤ (1 + 5 * (r_m : ℝ) * (t2 : ℝ)) * ε + 5 * (t1 : ℝ) * ε := by positivity
      have hf := foolsFn_of_foolsBlockProductsRepBounded hε_tot hP_final B' hℓ_le_min hB'_sd
      rw [hB'_eval] at hf
      simp only [foolsFn_iff] at hf ⊢
      refine hf.trans ?_
      have ht2_le : t2 ≤ 2 * A := by
        have hbw : (b * w₀) / w₀ = b := Nat.mul_div_cancel b (by omega)
        have hdiv : L / w₀ ≤ L / 12 := Nat.div_le_div_left hw12 (by norm_num)
        have hlogℓ : 1 ≤ Nat.clog 2 (ℓ + 2) := Nat.clog_pos (by norm_num) (by omega)
        have hb2_le : b + 2 ≤ w + Nat.clog 2 (ℓ + 2) + L + 2 := by dsimp only [b]; omega
        dsimp only [t2]; rw [hbw]; exact Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hb2_le)
      have ht1_le : t1 ≤ 2 * A := by
        refine Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 ?_)
        have hdiv : target₁ / w₀ ≤ target₁ := Nat.div_le_self target₁ w₀
        dsimp only [target₁] at hdiv ⊢; omega
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) hm1
      have hcoeff_nat : m * (1 + 10 * (r_m + 1)) ≤ c_G := by
        have h1 : 1 + 10 * (r_m + 1) ≤ 11 * (r_m + 1) := by omega
        have h2 : 11 ≤ 200 * 2 ^ 38 * (logM + 12) ^ 4 := by
          have hp : 1 ≤ 2 ^ 38 := Nat.one_le_pow 38 2 (by norm_num)
          have hq : 1 ≤ (logM + 12) ^ 4 := Nat.one_le_pow 4 (logM + 12) (by omega)
          have h12 : 1 ≤ 2 ^ 38 * (logM + 12) ^ 4 := Nat.mul_pos hp hq
          calc 11 ≤ 200 * 1 := by norm_num
            _ ≤ 200 * (2 ^ 38 * (logM + 12) ^ 4) := Nat.mul_le_mul_left 200 h12
            _ = 200 * 2 ^ 38 * (logM + 12) ^ 4 := by ring
        calc m * (1 + 10 * (r_m + 1)) ≤ m * (11 * (r_m + 1)) := Nat.mul_le_mul_left m h1
          _ = 11 * (m * (r_m + 1)) := by ring
          _ ≤ (200 * 2 ^ 38 * (logM + 12) ^ 4) * (m * (r_m + 1)) := Nat.mul_le_mul_right _ h2
          _ = c_G := by dsimp only [c_G]; ring
      have hinner : (1 + 5 * (r_m : ℝ) * (t2 : ℝ)) + 5 * (t1 : ℝ) ≤
          ((1 + 10 * (r_m + 1) : ℕ) : ℝ) * (A : ℝ) := by
        have ht2_r : (t2 : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast ht2_le
        have ht1_r : (t1 : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast ht1_le
        have hA_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
        have hrm_t2 : 5 * (r_m : ℝ) * (t2 : ℝ) ≤ 10 * (r_m : ℝ) * (A : ℝ) := by
          calc 5 * (r_m : ℝ) * (t2 : ℝ) ≤ 5 * (r_m : ℝ) * (2 * (A : ℝ)) :=
                mul_le_mul_of_nonneg_left ht2_r (by positivity)
            _ = 10 * (r_m : ℝ) * (A : ℝ) := by ring
        push_cast
        linarith only [hrm_t2, ht1_r, hA_r]
      have hcoeff_r : (m : ℝ) * ((1 + 10 * (r_m + 1) : ℕ) : ℝ) ≤ (c_G : ℝ) := by
        exact_mod_cast hcoeff_nat
      have hfac : Real.sqrt (m : ℝ) * ((1 + 5 * (r_m : ℝ) * (t2 : ℝ)) + 5 * (t1 : ℝ)) / 2 ≤
          (c_G : ℝ) * (A : ℝ) := by
        have hpos_in : 0 ≤ (1 + 5 * (r_m : ℝ) * (t2 : ℝ)) + 5 * (t1 : ℝ) := by positivity
        have hstep1 : Real.sqrt (m : ℝ) * ((1 + 5 * (r_m : ℝ) * (t2 : ℝ)) + 5 * (t1 : ℝ)) ≤
            (m : ℝ) * (((1 + 10 * (r_m + 1) : ℕ) : ℝ) * (A : ℝ)) :=
          mul_le_mul hsqrt_le hinner hpos_in (by positivity)
        have hstep2 : (m : ℝ) * (((1 + 10 * (r_m + 1) : ℕ) : ℝ) * (A : ℝ)) ≤
            (c_G : ℝ) * (A : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff_r (by positivity)
        have hnonneg : (0 : ℝ) ≤ (c_G : ℝ) * (A : ℝ) := by positivity
        linarith only [hstep1, hstep2, hnonneg]
      have hfactor_eq : Real.sqrt (m : ℝ) *
          ((1 + 5 * (r_m : ℝ) * (t2 : ℝ)) * ε + 5 * (t1 : ℝ) * ε) / 2 =
          (Real.sqrt (m : ℝ) * ((1 + 5 * (r_m : ℝ) * (t2 : ℝ)) + 5 * (t1 : ℝ)) / 2) * ε := by
        ring
      rw [hfactor_eq]
      exact mul_le_mul_of_nonneg_right hfac hε0.le
  · -- Trivial group (`m = 1`): `0`-bit PRG has statistical distance `0`.
    have hm1 : m = 1 := by have := Fintype.card_pos (α := G); omega
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hm1.le
    refine ⟨1, le_rfl, ?_⟩
    intro n ℓ w s₁ ε hε0 _ L _ A _ _
    refine ⟨0, fun _ _ => false, Nat.zero_le _, fun B _ => ?_⟩
    simp only [foolsFn_iff]
    have hconst : B.eval = fun _ => 1 := funext fun _ => Subsingleton.elim _ _
    have hmap : ∀ μ : PMF (BitString n), μ.map B.eval = PMF.pure 1 := fun μ => by
      rw [hconst]; ext g
      simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype]
      by_cases hg : g = 1
      · subst hg
        have hsum := μ.tsum_coe
        rw [tsum_fintype] at hsum
        simpa only [↓reduceIte] using hsum
      · simp [hg]
    rw [hmap, hmap, dist_self]
    positivity

/-- Spill-free specialization of Theorem 1.3 (`thm:reduction`): since every `(ℓ, w, 0)`-block
product automatically satisfies `B.spillDepCount = 0`, the constructed PRG fools all
`(ℓ, w, 0)`-block products over `G`. -/
theorem thm_reduction_no_spill {G : Type*} [Group G] [Fintype G]
    (hG : IsMixing G) :
    ∃ c_G : ℕ, 1 ≤ c_G ∧ ∀ (n ℓ w s₁ : ℕ) {ε : ℝ}
      (_hε0 : 0 < ε) (_hεhalf : ε ≤ 1 / 2),
      let L : ℕ := max 1 (Nat.clog 2 (Nat.ceil (1 / ε) + 1) + 1)
      let ℓ_cap : ℕ := max ℓ (Fintype.card G ^ 5 *
        2 ^ (30 * max 12 (max (Nat.clog 2 (Fintype.card G + 1)) (Nat.clog 2 (L + 1) + 12))))
      let A : ℕ := Nat.clog 2 (w + Nat.clog 2 (ℓ + 2) + L + 2)
      ∀ (P₁ : BitString s₁ → BitString n),
        (∀ (ℓ' : ℕ) (B' : BlockProduct n ℓ' 1 (3 * L) G),
          ℓ' ≤ ℓ_cap → FoolsFn (genDist P₁) ε B'.eval) →
        ∃ (s : ℕ) (P : BitString s → BitString n),
          s ≤ c_G * ((s₁ + Nat.clog 2 (Nat.clog 2 (n + 2) + 2)) * A +
            (Nat.clog 2 (ℓ + 2) + L + w + 1) * A ^ 2) ∧
          FoolsBlockProducts ℓ w 0 G (genDist P) ((c_G : ℝ) * (A : ℝ) * ε) := by
  obtain ⟨c_G, hcG, hred⟩ := thm_reduction hG
  refine ⟨c_G, hcG, ?_⟩
  intro n ℓ w s₁ ε hε0 hεhalf L ℓ_cap A P₁ hP₁
  obtain ⟨s, P, hs_le, hP⟩ := hred n ℓ w s₁ hε0 hεhalf P₁ hP₁
  refine ⟨s, P, hs_le, fun B => ?_⟩
  have hB' := hP (B.weaken le_rfl (Nat.zero_le L)) (by
    rw [B.spillDepCount_weaken]; exact B.spillDepCount_eq_zero_of_zero)
  have heq : (B.weaken le_rfl (Nat.zero_le L)).eval = B.eval :=
    funext fun x => B.eval_weaken le_rfl (Nat.zero_le L) x
  rwa [heq] at hB'

end Papers.arxiv_2506_01832
