module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.OrderExtremesAux
public import Papers.arxiv_2511_23343.OrderExtremesEngine
public import Papers.arxiv_2511_23343.Parameters

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Double-Exponential Scale Estimates for Extreme-Order Wandering Domains

Quantitative scale, collar-gap, and stage-growth inequalities for `doubleExpScaleSeq` used in
`OrderExtremes` to prove the extreme-order cases (`ρ = 0`, `1 ≤ ρ < ∞`, `ρ = ∞`) of the Corollary
(`Boundaries_of_WD_v16.tex`, lines 98–99), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter Metric Set

private lemma pow_div_factorial_le_exp_scale {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
    (Real.sum_le_exp_of_nonneg hx (n + 1))

theorem doubleExp_log (M k : ℕ) :
    Real.log (doubleExpScaleSeq M k) = Real.exp ((2 : ℝ) ^ (k + M)) := by
  rw [doubleExpScaleSeq_apply, Real.log_exp]

theorem doubleExp_log_log (M k : ℕ) :
    Real.log (Real.log (doubleExpScaleSeq M k)) = (2 : ℝ) ^ (k + M) := by
  rw [doubleExp_log, Real.log_exp]

theorem doubleExp_log_succ (M k : ℕ) :
    Real.log (doubleExpScaleSeq M (k + 1)) = Real.log (doubleExpScaleSeq M k) ^ 2 := by
  rw [doubleExp_log, doubleExp_log, show k + 1 + M = (k + M) + 1 by omega, pow_succ',
    show (2 : ℝ) * (2 : ℝ) ^ (k + M) = ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + M) by norm_num,
    Real.exp_nat_mul]

theorem doubleExp_log_log_succ (M k : ℕ) :
    Real.log (Real.log (doubleExpScaleSeq M (k + 1))) =
      2 * Real.log (Real.log (doubleExpScaleSeq M k)) := by
  rw [doubleExp_log_log, doubleExp_log_log, show k + 1 + M = (k + M) + 1 by omega, pow_succ']

theorem doubleExp_mono {M j k : ℕ} (hjk : j ≤ k) :
    doubleExpScaleSeq M j ≤ doubleExpScaleSeq M k := by
  rw [doubleExpScaleSeq_apply, doubleExpScaleSeq_apply]
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem doubleExp_isCollarScaleSeq {M : ℕ} (hM : 4 ≤ M) :
    IsCollarScaleSeq (doubleExpScaleSeq M) := by
  rw [isCollarScaleSeq_iff]
  refine ⟨?_, fun k _ ↦ doubleExp_mono (Nat.le_succ k), fun k _ ↦ ?_⟩
  · rw [doubleExpScaleSeq_apply]; refine Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr ?_)
    have : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (1 + M) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (8 : ℝ) < (2 : ℝ) ^ (5 : ℕ) by norm_num]
  · rw [doubleExp_log_log_succ, div_le_iff₀ (by rw [doubleExp_log_log]; positivity)]; linarith

theorem doubleExp_basic {M : ℕ} (hM : 4 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    32 ≤ Real.log (Real.log (doubleExpScaleSeq M k)) ∧
    (k : ℝ) ≤ Real.log (Real.log (doubleExpScaleSeq M k)) ∧
    Real.log (Real.log (doubleExpScaleSeq M k)) ≤ Real.log (doubleExpScaleSeq M k) ∧
    Real.log (doubleExpScaleSeq M k) ≤ doubleExpScaleSeq M k ∧
    1 / collarRadius (doubleExpScaleSeq M) (k + 1) ≤ Real.log (doubleExpScaleSeq M (k + 1)) ∧
    1 / scaleGap (doubleExpScaleSeq M) k ≤ 10 * Real.log (Real.log (doubleExpScaleSeq M k)) := by
  have hX32 : (32 : ℝ) ≤ Real.log (Real.log (doubleExpScaleSeq M k)) := by
    rw [doubleExp_log_log]
    exact (by norm_num : (32 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hkX : (k : ℝ) ≤ Real.log (Real.log (doubleExpScaleSeq M k)) := by
    rw [doubleExp_log_log]; exact_mod_cast (Nat.le_add_right k M).trans Nat.lt_two_pow_self.le
  have hXL : Real.log (Real.log (doubleExpScaleSeq M k)) ≤ Real.log (doubleExpScaleSeq M k) := by
    rw [doubleExp_log_log, doubleExp_log]; linarith [Real.add_one_le_exp ((2 : ℝ) ^ (k + M))]
  have hLτ : Real.log (doubleExpScaleSeq M k) ≤ doubleExpScaleSeq M k := by
    rw [doubleExp_log, doubleExpScaleSeq_apply]
    linarith [Real.add_one_le_exp (Real.exp ((2 : ℝ) ^ (k + M)))]
  have hρ_next : 1 / collarRadius (doubleExpScaleSeq M) (k + 1) ≤
      Real.log (doubleExpScaleSeq M (k + 1)) := by
    rw [collarRadius_apply, one_div_one_div, doubleExp_log_log_succ, doubleExp_log_log,
      doubleExp_log]
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (2 : ℝ) ^ (k + 1 + M) by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.factorial, Nat.cast_one, div_one] at h
    nlinarith [sq_nonneg ((2 : ℝ) ^ (k + 1 + M) - 1)]
  have hgap : 1 / scaleGap (doubleExpScaleSeq M) k ≤
      10 * Real.log (Real.log (doubleExpScaleSeq M k)) := by
    have hτ := doubleExp_isCollarScaleSeq hM; have hmb := collar_seq_midRadius_bounds hτ k
    have hgap_pos : 0 < scaleGap (doubleExpScaleSeq M) k := by
      linarith [hmb.2.2.2.1, (collar_seq_collarRadius_bounds hτ k).1]
    have h1 : collarRadius (doubleExpScaleSeq M) k / 5 =
        1 / (10 * Real.log (Real.log (doubleExpScaleSeq M k))) := by
      rw [collarRadius_apply, doubleExp_log_log_succ]; ring
    rw [div_le_iff₀ hgap_pos]
    have h3 := mul_le_mul_of_nonneg_left (h1 ▸ hmb.2.2.2.1)
      (show (0 : ℝ) ≤ 10 * Real.log (Real.log (doubleExpScaleSeq M k)) by linarith)
    rwa [mul_one_div_cancel (by linarith)] at h3
  exact ⟨hX32, hkX, hXL, hLτ, hρ_next, hgap⟩

theorem exists_doubleExp_ge6 (a b c d e f : ℝ) :
    ∃ M : ℕ, 4 ≤ M ∧
      (∀ k ≥ 1, a < Real.log (doubleExpScaleSeq M k)) ∧
      (∀ k ≥ 1, b < Real.log (doubleExpScaleSeq M k)) ∧
      (∀ k ≥ 1, c < Real.log (doubleExpScaleSeq M k)) ∧
      (∀ k ≥ 1, d < Real.log (doubleExpScaleSeq M k)) ∧
      (∀ k ≥ 1, e < Real.log (doubleExpScaleSeq M k)) ∧
      (∀ k ≥ 1, f < Real.log (doubleExpScaleSeq M k)) := by
  let L := max (max (max a b) (max c d)) (max e f)
  let M : ℕ := max 4 (Nat.ceil (max L 0) + 1); have hM : 4 ≤ M := le_max_left _ _
  have hL_lt : L < (2 : ℝ) ^ (1 + M) := by
    have h1 : L ≤ (Nat.ceil (max L 0) : ℝ) := (le_max_left L 0).trans (Nat.le_ceil _)
    have h2 : (Nat.ceil (max L 0) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast le_max_right 4 _
    have h3 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (1 + M) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left M 1)
    linarith
  have hge : ∀ x ≤ L, ∀ k ≥ 1, x < Real.log (doubleExpScaleSeq M k) := fun x hx k hk ↦ by
    have hX : x < Real.log (Real.log (doubleExpScaleSeq M k)) := by
      rw [doubleExp_log_log]
      exact (hx.trans_lt hL_lt).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact hX.trans_le (doubleExp_basic hM hk).2.2.1
  exact ⟨M, hM,
    hge a ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    hge b ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    hge c ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    hge d ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
    hge e ((le_max_left _ _).trans (le_max_right _ _)),
    hge f ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem doubleExp_div_ge_prev {M k : ℕ} (hM : 4 ≤ M) (hk : 2 ≤ k) {C : ℝ}
    (hC0 : 0 < C) (hC : C ≤ 100) :
    2 * doubleExpScaleSeq M (k - 1) + 1 ≤ doubleExpScaleSeq M k / C := by
  have hτ := doubleExp_isCollarScaleSeq hM
  have hsq := collar_seq_sq_le hτ (show 1 ≤ k - 1 by omega)
  rw [show k - 1 + 1 = k by omega] at hsq
  have := collar_seq_tau_gt_thousand hτ (show 1 ≤ k - 1 by omega); rw [le_div_iff₀ hC0]; nlinarith

theorem doubleExp_err_combine {M k : ℕ} (hM : 4 ≤ M) (hk : 1 ≤ k) {A B D U : ℝ}
    (hLU : Real.log (doubleExpScaleSeq M k) ≤ U) (hB : 0 ≤ B)
    (hI : B ≤ Real.exp (A * U ^ 2)) (hD : (A + 3) * U ^ 2 ≤ D / 2) :
    (2 + 2 * doubleExpScaleSeq M k ^ 2) * 4 * B * Real.exp (-D / 2) ≤
      collarRadius (doubleExpScaleSeq M) (k + 1) ^ 2 /
        ((2 : ℝ) ^ (k + 28) * (doubleExpScaleSeq M (k + 1) + doubleExpScaleSeq M k +
          doubleExpScaleSeq M 1 + 10)) := by
  have hτ := doubleExp_isCollarScaleSeq hM
  obtain ⟨hX32, _, hXL, _, _, _⟩ := doubleExp_basic hM hk
  set X := Real.log (Real.log (doubleExpScaleSeq M k)); set L := Real.log (doubleExpScaleSeq M k)
  have hX0 : 0 < X := by linarith
  have hL32 : (32 : ℝ) ≤ L := hX32.trans hXL
  have hL0 : 0 ≤ L := by linarith
  have hτ1_gt := collar_seq_tau_gt_thousand hτ le_rfl
  have hτk_gt := collar_seq_tau_gt_thousand hτ hk
  have hτ1_le := doubleExp_mono (M := M) hk
  have hτk_le := doubleExp_mono (M := M) (Nat.le_succ k)
  have hτk1_pos : 0 < doubleExpScaleSeq M (k + 1) := by linarith
  have hτk1_eq : doubleExpScaleSeq M (k + 1) = Real.exp (L ^ 2) := by
    rw [← Real.exp_log hτk1_pos, doubleExp_log_succ]
  have h2k : (2 : ℝ) ^ k ≤ X := by
    dsimp [X]; rw [doubleExp_log_log]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k M)
  have h2_34 : (2 : ℝ) ^ (34 : ℕ) ≤ Real.exp 34 := by
    have h := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 34
    simpa [← Real.exp_nat_mul] using h
  have hX_cub : X ^ 3 ≤ Real.exp (3 * L) := by
    have h := pow_le_pow_left₀ hL0 (by linarith [Real.add_one_le_exp L] : L ≤ Real.exp L) 3
    rw [← Real.exp_nat_mul] at h
    exact (pow_le_pow_left₀ hX0.le hXL 3).trans (by simpa only [Nat.cast_ofNat] using h)
  have hprod : (2 : ℝ) ^ (34 : ℕ) * X ^ 3 ≤ doubleExpScaleSeq M (k + 1) := by
    rw [hτk1_eq]; exact (mul_le_mul h2_34 hX_cub (by positivity) (by positivity)).trans
      ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith)))
  have hden : (2 : ℝ) ^ (k + 28) * (doubleExpScaleSeq M (k + 1) + doubleExpScaleSeq M k +
      doubleExpScaleSeq M 1 + 10) * (16 * X ^ 2) ≤ doubleExpScaleSeq M (k + 1) ^ 2 := by
    calc _ ≤ (2 : ℝ) ^ (k + 28) * (4 * doubleExpScaleSeq M (k + 1)) * (16 * X ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (34 : ℕ) * (2 : ℝ) ^ k * X ^ 2 * doubleExpScaleSeq M (k + 1) := by
          rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ (34 : ℕ) * X ^ 3 * doubleExpScaleSeq M (k + 1) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2k (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (34 : ℕ)))
            (sq_nonneg X)) hτk1_pos.le
          linarith [show (2 : ℝ) ^ (34 : ℕ) * X * X ^ 2 * doubleExpScaleSeq M (k + 1) =
            (2 : ℝ) ^ (34 : ℕ) * X ^ 3 * doubleExpScaleSeq M (k + 1) by ring]
      _ ≤ _ := by nlinarith
  have hrhs : Real.exp (-2 * L ^ 2) ≤ collarRadius (doubleExpScaleSeq M) (k + 1) ^ 2 /
      ((2 : ℝ) ^ (k + 28) * (doubleExpScaleSeq M (k + 1) + doubleExpScaleSeq M k +
        doubleExpScaleSeq M 1 + 10)) := by
    have hρk1 : collarRadius (doubleExpScaleSeq M) (k + 1) = 1 / (4 * X) := by
      rw [collarRadius_apply, doubleExp_log_log_succ, doubleExp_log_log_succ]; ring
    have hτk1_sq : Real.exp (2 * L ^ 2) = doubleExpScaleSeq M (k + 1) ^ 2 := by
      rw [hτk1_eq, ← Real.exp_nat_mul]; norm_num
    rw [hρk1, one_div_pow, show (4 * X) ^ 2 = 16 * X ^ 2 by ring, div_div,
      show -2 * L ^ 2 = -(2 * L ^ 2) by ring, Real.exp_neg, hτk1_sq, ← one_div]
    have hsum : 0 < doubleExpScaleSeq M (k + 1) + doubleExpScaleSeq M k +
        doubleExpScaleSeq M 1 + 10 := by linarith
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLU_sq : L ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hL0 hLU 2
  have hpre : (2 + 2 * doubleExpScaleSeq M k ^ 2) * 4 ≤ Real.exp (U ^ 2) := by
    have h2 : 16 * doubleExpScaleSeq M k ^ 2 ≤ Real.exp (3 * L) := by
      rw [show 3 * L = L + ((2 : ℕ) : ℝ) * L by norm_num; ring, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact ((by nlinarith : (2 + 2 * doubleExpScaleSeq M k ^ 2) * 4 ≤
      16 * doubleExpScaleSeq M k ^ 2).trans h2).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hlin : (A + 1) * U ^ 2 - D / 2 ≤ -2 * L ^ 2 := by
    have : (A + 3) * U ^ 2 = (A + 1) * U ^ 2 + 2 * U ^ 2 := by ring
    linarith only [hD, hLU_sq, this]
  refine le_trans ?_ hrhs
  calc _ ≤ Real.exp (U ^ 2) * Real.exp (A * U ^ 2) * Real.exp (-D / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpre hI hB (by positivity)) (Real.exp_pos _).le
    _ = Real.exp ((A + 1) * U ^ 2 - D / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr hlin

theorem doubleExp_gk_lhs_le {M : ℕ} (hM : 4 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    (doubleExpScaleSeq M (k + 1) +
      2 * (doubleExpScaleSeq M k / 3 + 1) ^
        (localConstD / scaleGap (doubleExpScaleSeq M) k *
          Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) +
      2 * doubleExpScaleSeq M k) ^ 2 ≤
      Real.exp (21 * localConstD * Real.log (doubleExpScaleSeq M k) ^ 12) := by
  have hτ := doubleExp_isCollarScaleSeq hM
  obtain ⟨hX32, _, hXL, _, _, hgap⟩ := doubleExp_basic hM hk
  set X := Real.log (Real.log (doubleExpScaleSeq M k)); set L := Real.log (doubleExpScaleSeq M k)
  have hL32 : (32 : ℝ) ≤ L := hX32.trans hXL; have hD1 := one_lt_localConstD
  have hτk_gt := collar_seq_tau_gt_thousand hτ hk
  have hτk_eq : doubleExpScaleSeq M k = Real.exp L := (Real.exp_log (by linarith)).symm
  have hτk1_eq : doubleExpScaleSeq M (k + 1) = Real.exp (L ^ 2) := by
    rw [← Real.exp_log ((Real.exp_pos _).trans (collar_seq_tau_gt hτ (by omega))),
      doubleExp_log_succ]
  have hexp_gap : Real.exp (1 / scaleGap (doubleExpScaleSeq M) k) ≤ L ^ 10 :=
    (Real.exp_le_exp.mpr hgap).trans_eq (by
      dsimp [L, X]; rw [doubleExp_log_log, doubleExp_log,
        show (10 : ℝ) * (2 : ℝ) ^ (k + M) = ((10 : ℕ) : ℝ) * (2 : ℝ) ^ (k + M) by norm_num,
        Real.exp_nat_mul])
  have hgap_pos : 0 < scaleGap (doubleExpScaleSeq M) k := by
    linarith [(collar_seq_midRadius_bounds hτ k).2.2.2.1, (collar_seq_collarRadius_bounds hτ k).1]
  have hexp_bd : localConstD / scaleGap (doubleExpScaleSeq M) k *
      Real.exp (1 / scaleGap (doubleExpScaleSeq M) k) ≤ 10 * localConstD * L ^ 11 := by
    have h1 : localConstD / scaleGap (doubleExpScaleSeq M) k ≤ 10 * localConstD * X := by
      rw [div_eq_mul_inv, ← one_div]
      linarith [mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ localConstD)]
    have h2 : X * L ^ 10 ≤ L ^ 11 := by
      rw [show L ^ 11 = L * L ^ 10 by ring]; exact mul_le_mul_of_nonneg_right hXL (by positivity)
    exact (mul_le_mul h1 hexp_gap (Real.exp_pos _).le (by positivity)).trans (by nlinarith)
  have hpow_le : (doubleExpScaleSeq M k / 3 + 1) ^
      (localConstD / scaleGap (doubleExpScaleSeq M) k *
        Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) ≤
      Real.exp (10 * localConstD * L ^ 12) := by
    calc _ ≤ (Real.exp L) ^ (localConstD / scaleGap (doubleExpScaleSeq M) k *
              Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) :=
            Real.rpow_le_rpow (by linarith) (by rw [← hτk_eq]; linarith) (by positivity)
      _ = Real.exp (L * (localConstD / scaleGap (doubleExpScaleSeq M) k *
              Real.exp (1 / scaleGap (doubleExpScaleSeq M) k))) := (Real.exp_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left hexp_bd (by linarith : 0 ≤ L)
            linarith [show L * (10 * localConstD * L ^ 11) = 10 * localConstD * L ^ 12 by ring])
  have hL12_ge : L ^ 2 ≤ L ^ 12 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega)
  have hL_le12 : L ≤ L ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 1 ≤ 12)
  have hsum : doubleExpScaleSeq M (k + 1) +
      2 * (doubleExpScaleSeq M k / 3 + 1) ^ (localConstD / scaleGap (doubleExpScaleSeq M) k *
        Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) +
      2 * doubleExpScaleSeq M k ≤ 5 * Real.exp (10 * localConstD * L ^ 12) := by
    have h1 : doubleExpScaleSeq M (k + 1) ≤ Real.exp (10 * localConstD * L ^ 12) := by
      rw [hτk1_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : doubleExpScaleSeq M k ≤ Real.exp (10 * localConstD * L ^ 12) := by
      rw [hτk_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have h25 : (25 : ℝ) ≤ Real.exp (localConstD * L ^ 12) := by
    have h4 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at h4; norm_num at h4
    exact (by linarith : (25 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hbase_nn : 0 ≤ doubleExpScaleSeq M (k + 1) +
      2 * (doubleExpScaleSeq M k / 3 + 1) ^ (localConstD / scaleGap (doubleExpScaleSeq M) k *
        Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) + 2 * doubleExpScaleSeq M k := by
    have : 0 < doubleExpScaleSeq M (k + 1) := by linarith [doubleExp_mono (M := M) (Nat.le_succ k)]
    have := Real.rpow_nonneg (by linarith : 0 ≤ doubleExpScaleSeq M k / 3 + 1)
      (localConstD / scaleGap (doubleExpScaleSeq M) k *
        Real.exp (1 / scaleGap (doubleExpScaleSeq M) k))
    linarith
  calc _ ≤ (5 * Real.exp (10 * localConstD * L ^ 12)) ^ 2 := pow_le_pow_left₀ hbase_nn hsum 2
    _ = 25 * Real.exp (20 * localConstD * L ^ 12) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    _ ≤ Real.exp (localConstD * L ^ 12) * Real.exp (20 * localConstD * L ^ 12) :=
        mul_le_mul_of_nonneg_right h25 (Real.exp_pos _).le
    _ = Real.exp (21 * localConstD * L ^ 12) := by rw [← Real.exp_add]; congr 1; ring

theorem doubleExp_gk_of_linear {M : ℕ} (hM : 4 ≤ M) {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hL_D : 21 * localConstD * (Nat.factorial 13 : ℝ) / c < Real.log (doubleExpScaleSeq M k))
    (hφ : c * doubleExpScaleSeq M k ≤ φ (25 / 36 * doubleExpScaleSeq M k)) :
    (doubleExpScaleSeq M (k + 1) +
      2 * (doubleExpScaleSeq M k / 3 + 1) ^
        (localConstD / scaleGap (doubleExpScaleSeq M) k *
          Real.exp (1 / scaleGap (doubleExpScaleSeq M) k)) +
      2 * doubleExpScaleSeq M k) ^ 2 ≤ Real.exp (φ (25 / 36 * doubleExpScaleSeq M k)) := by
  refine (doubleExp_gk_lhs_le hM hk).trans (Real.exp_le_exp.mpr ?_)
  set fac13 : ℝ := (Nat.factorial 13 : ℝ) with hfac13_def
  have hfac13_pos : 0 < fac13 := by rw [hfac13_def]; positivity
  have hτk_gt := collar_seq_tau_gt_thousand (doubleExp_isCollarScaleSeq hM) hk
  set L := Real.log (doubleExpScaleSeq M k)
  have hL0 : 0 ≤ L := by linarith [(doubleExp_basic hM hk).1, (doubleExp_basic hM hk).2.2.1]
  have h13 := pow_div_factorial_le_exp_scale hL0 13
  rw [Real.exp_log (by linarith), ← hfac13_def] at h13
  have hmul : 21 * localConstD * fac13 ≤ c * L := by rw [div_lt_iff₀ hc] at hL_D; linarith
  have h2 : 21 * localConstD * L ^ 12 ≤ c * (L ^ 13 / fac13) := by
    rw [mul_div_assoc', le_div_iff₀ hfac13_pos, show L ^ 13 = L * L ^ 12 by ring]
    have := mul_le_mul_of_nonneg_right hmul (pow_nonneg hL0 12)
    linarith [show 21 * localConstD * L ^ 12 * fac13 = 21 * localConstD * fac13 * L ^ 12 by ring,
      show c * (L * L ^ 12) = c * L * L ^ 12 by ring]
  exact h2.trans ((mul_le_mul_of_nonneg_left h13 hc.le).trans hφ)

theorem doubleExp_tendsto_atTop (M : ℕ) : Tendsto (doubleExpScaleSeq M) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
  rw [doubleExpScaleSeq_apply]
  have : (k : ℝ) ≤ (2 : ℝ) ^ (k + M) := by
    exact_mod_cast (Nat.le_add_right k M).trans Nat.lt_two_pow_self.le
  linarith [Real.add_one_le_exp ((2 : ℝ) ^ (k + M)),
    Real.add_one_le_exp (Real.exp ((2 : ℝ) ^ (k + M)))]

theorem stageIseq_le_exp {K : ℝ} (hK : 1 ≤ K) {M : ℕ} (hM : 4 ≤ M) {Q : ℝ → ℝ}
    (hQ1 : ∀ R ≥ doubleExpScaleSeq M 1 / 4, 1 ≤ Q R)
    (hQm : MonotoneOn Q (Ici (doubleExpScaleSeq M 1 / 4)))
    {k : ℕ} (hk : 1 ≤ k) {A U : ℝ} (hA : 0 ≤ A) (hkU : (k : ℝ) ≤ U)
    (hbase : 2 * K * doubleExpScaleSeq M k ^ 2 * Q (doubleExpScaleSeq M k) ≤ Real.exp (A * U)) :
    stageIseq K (doubleExpScaleSeq M) Q k ≤ Real.exp (A * U ^ 2) := by
  have hτ := doubleExp_isCollarScaleSeq hM
  have hτ1_gt := collar_seq_tau_gt_thousand hτ le_rfl
  have hτk_gt := collar_seq_tau_gt_thousand hτ hk
  have hQ_all : ∀ m ≥ 1, 1 ≤ Q (doubleExpScaleSeq M m) := fun m hm ↦
    hQ1 (doubleExpScaleSeq M m) (by linarith [doubleExp_mono (M := M) hm])
  have hstep : ∀ j ≤ k, stageIseq K (doubleExpScaleSeq M) Q j ≤
      (K * (1 + doubleExpScaleSeq M k ^ 2) * Q (doubleExpScaleSeq M k)) ^ j := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      rw [stageIseq_succ,
        pow_succ' (K * (1 + doubleExpScaleSeq M k ^ 2) * Q (doubleExpScaleSeq M k)) j]
      have hτj_le := doubleExp_mono (M := M) hj
      have hτj_pos : 0 < doubleExpScaleSeq M (j + 1) :=
        (Real.exp_pos _).trans (collar_seq_tau_gt hτ (by omega))
      have hτ1_j : doubleExpScaleSeq M 1 / 4 ≤ doubleExpScaleSeq M (j + 1) := by
        linarith [doubleExp_mono (M := M) (by omega : 1 ≤ j + 1)]
      have hsq : 1 + doubleExpScaleSeq M (j + 1) ^ 2 ≤ 1 + doubleExpScaleSeq M k ^ 2 := by
        nlinarith [pow_le_pow_left₀ hτj_pos.le hτj_le 2]
      have hfac := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ K))
        (hQm hτ1_j (hτ1_j.trans hτj_le) hτj_le) (by linarith [hQ_all (j + 1) (by omega)])
        (by positivity)
      have hI_nn : 0 ≤ stageIseq K (doubleExpScaleSeq M) Q j := by
        linarith [one_le_stageIseq hK hQ_all j]
      have hQk_pos : 0 < Q (doubleExpScaleSeq M k) := by linarith [hQ_all k hk]
      exact mul_le_mul hfac (ih (by omega)) hI_nn (by positivity)
  have hQk_pos : 0 < Q (doubleExpScaleSeq M k) := by linarith [hQ_all k hk]
  have h1_le_sq : (1 : ℝ) ≤ doubleExpScaleSeq M k ^ 2 := by nlinarith
  have hbase' := (mul_le_mul_of_nonneg_right
    (by nlinarith [h1_le_sq, hK] :
      K * (1 + doubleExpScaleSeq M k ^ 2) ≤ 2 * K * doubleExpScaleSeq M k ^ 2)
    hQk_pos.le).trans hbase
  have hU_nn : 0 ≤ U := (Nat.cast_nonneg k).trans hkU
  calc stageIseq K (doubleExpScaleSeq M) Q k
      ≤ (K * (1 + doubleExpScaleSeq M k ^ 2) * Q (doubleExpScaleSeq M k)) ^ k := hstep k le_rfl
    _ ≤ Real.exp (A * U) ^ k := pow_le_pow_left₀ (by positivity) hbase' k
    _ = Real.exp ((k : ℝ) * (A * U)) := (Real.exp_nat_mul _ k).symm
    _ ≤ Real.exp (A * U ^ 2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hA hU_nn])

theorem exists_bracket_doubleExp {M : ℕ} {r : ℝ} (hr : 2 * doubleExpScaleSeq M 1 < r) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 * doubleExpScaleSeq M (k - 1) ≤ r ∧ r ≤ 2 * doubleExpScaleSeq M k := by
  classical
  have hex : ∃ m : ℕ, r ≤ 2 * doubleExpScaleSeq M (m + 2) := by
    obtain ⟨N, hN⟩ :=
      ((doubleExp_tendsto_atTop M).const_mul_atTop two_pos).eventually_ge_atTop r
        |>.exists_forall_of_atTop
    exact ⟨N, hN (N + 2) (by omega)⟩
  have hspec := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero => rw [hm, zero_add] at hspec; exact ⟨2, le_rfl, hr.le, hspec⟩
  | succ n =>
    rw [hm] at hspec
    have hlt : ¬ (r ≤ 2 * doubleExpScaleSeq M (n + 2)) := Nat.find_min hex (by omega)
    exact ⟨n + 3, by omega, (lt_of_not_ge hlt).le, by simpa only [Nat.add_assoc] using hspec⟩


end Papers.arxiv_2511_23343

end
