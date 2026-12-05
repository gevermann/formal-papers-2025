module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.FactorialBounds

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bender–Wu Asymptotic Template and Convolution Majorants for Section 3 (`arXiv:2509.14763`)

Explicit factorial/power template `aoTemplate n k` for the sign-normalized quartic anharmonic
oscillator perturbation coefficients `p(n, k) = (-1)^n a_{n, k}` (`aoDenom_def`, `aoPrefactor_def`,
`aoWeight₁_def`, `aoWeight₂_def`), together with exact step weights `aoWeight₁`, `aoWeight₂`,
`rwRho` log-convexity convolution majorants, and the Stirling bridge to the Bender–Wu eigenvalue
asymptotic `(√6 / π^{3/2}) 3^n Γ(n + 1/2)`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

private lemma fac_pred_mul {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [Nat.factorial_succ]

/-- Inner denominator `D(k) = (2k)! / (2^k (k - 1)!)` for `k ≥ 1`. -/
@[expose]
def aoDenom (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * ((k - 1).factorial : ℝ))

theorem aoDenom_def (k : ℕ) :
    aoDenom k = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * ((k - 1).factorial : ℝ)) := by
  rw [aoDenom]

theorem aoDenom_one : aoDenom 1 = 1 := by
  unfold aoDenom; norm_num [Nat.factorial]

theorem aoDenom_two : aoDenom 2 = 6 := by
  unfold aoDenom; norm_num [Nat.factorial]

theorem aoDenom_pos (k : ℕ) : 0 < aoDenom k := by
  unfold aoDenom; positivity

theorem aoDenom_succ {k : ℕ} (hk : 1 ≤ k) :
    aoDenom (k + 1) =
      (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) / (2 * (k : ℝ))) * aoDenom k := by
  unfold aoDenom
  have hf2 : ((2 * (k + 1)).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf1 : ((k + 1 - 1).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    rw [Nat.add_sub_cancel, fac_pred_mul hk]
  have hp : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' _ _
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hf2, hf1, hp]
  field_simp [hk_ne, hpow_ne, hfac_ne]

theorem aoDenom_div_prev2 {k : ℕ} (hk : 3 ≤ k) :
    aoDenom k / (8 * (k : ℝ) * aoDenom (k - 2)) =
      ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) / (8 * ((k : ℝ) - 2)) := by
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hs1 := aoDenom_succ (k := k - 1) (by omega)
  have hs2 := aoDenom_succ (k := k - 2) (by omega)
  rw [show k - 1 + 1 = k by omega] at hs1
  rw [show k - 2 + 1 = k - 1 by omega] at hs2
  have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hs1, hs2, hc1, hc2]
  have hd_ne : aoDenom (k - 2) ≠ 0 := (aoDenom_pos _).ne'
  generalize hu1 : (k : ℝ) - 1 = u1
  generalize hu2 : (k : ℝ) - 2 = u2
  have hu1_ne : u1 ≠ 0 := by rw [← hu1]; linarith
  have hu2_ne : u2 ≠ 0 := by rw [← hu2]; linarith
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  field_simp [hd_ne, hu1_ne, hu2_ne, hk_ne]
  rw [← hu1, ← hu2]; ring

/-- Top-edge normalization prefactor `C(n) = (4n)! / (64^n (2n - 1)! n!)` for `n ≥ 1`. -/
@[expose]
def aoPrefactor (n : ℕ) : ℝ :=
  ((4 * n).factorial : ℝ) / ((64 : ℝ) ^ n * ((2 * n - 1).factorial : ℝ) * (n.factorial : ℝ))

theorem aoPrefactor_def (n : ℕ) :
    aoPrefactor n =
      ((4 * n).factorial : ℝ) /
        ((64 : ℝ) ^ n * ((2 * n - 1).factorial : ℝ) * (n.factorial : ℝ)) := by
  rw [aoPrefactor]

theorem aoPrefactor_one : aoPrefactor 1 = 3 / 8 := by
  unfold aoPrefactor; norm_num [Nat.factorial]

theorem aoPrefactor_pos (n : ℕ) : 0 < aoPrefactor n := by
  unfold aoPrefactor; positivity

theorem aoPrefactor_prev_div {n : ℕ} (hn : 2 ≤ n) :
    aoPrefactor (n - 1) / aoPrefactor n =
      (16 * ((n : ℝ) - 1)) / ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  unfold aoPrefactor
  have hf4 : ((4 * n).factorial : ℝ) =
      (4 * (n : ℝ)) * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 2) * (4 * (n : ℝ) - 3) *
        ((4 * (n - 1)).factorial : ℝ) := by
    have h4 : 4 * n = 4 * (n - 1) + 4 := by omega
    rw [h4, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast; rw [hc]; ring
  have hf2 : ((2 * n - 1).factorial : ℝ) =
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * ((2 * (n - 1) - 1).factorial : ℝ) := by
    have h2 : 2 * n - 1 = (2 * (n - 1) - 1) + 2 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    have hc : ((2 * (n - 1) - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
      rw [show 2 * (n - 1) - 1 = 2 * n - 3 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    push_cast; rw [hc]; ring
  have hf1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := fac_pred_mul (by omega)
  have hp64 : (64 : ℝ) ^ n = 64 * (64 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hf4, hf2, hf1, hp64]
  have hp_ne : (64 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha_ne : ((4 * (n - 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_ne : ((2 * (n - 1) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  generalize hd1 : 4 * (n : ℝ) - 1 = d1
  generalize hd3 : 4 * (n : ℝ) - 3 = d3
  generalize he1 : 2 * (n : ℝ) - 1 = e1
  generalize hn1 : (n : ℝ) - 1 = m1
  have h42 : 4 * (n : ℝ) - 2 = 2 * e1 := by rw [← he1]; ring
  have h22 : 2 * (n : ℝ) - 2 = 2 * m1 := by rw [← hn1]; ring
  rw [h42, h22]
  have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
  have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
  have he1_ne : e1 ≠ 0 := by rw [← he1]; linarith
  have hm1_ne : m1 ≠ 0 := by rw [← hn1]; linarith
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  field_simp [hp_ne, ha_ne, hb_ne, hc_ne, hd1_ne, hd3_ne, he1_ne, hm1_ne, hn_ne]
  ring

/-- Bender–Wu coefficient template `W_0(n, k)` supported on `1 ≤ n` and `1 ≤ k ≤ 2n`. -/
@[expose]
def aoTemplate (n k : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ k ∧ k ≤ 2 * n then
    aoPrefactor n * ((2 / 3 : ℝ) ^ (2 * n - k)) *
      (((3 * n - k).factorial : ℝ) / ((n.factorial : ℝ) * ((2 * n - k).factorial : ℝ))) /
      aoDenom k
  else 0

theorem aoTemplate_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    aoTemplate n k =
      aoPrefactor n * ((2 / 3 : ℝ) ^ (2 * n - k)) *
        (((3 * n - k).factorial : ℝ) / ((n.factorial : ℝ) * ((2 * n - k).factorial : ℝ))) /
        aoDenom k := by
  unfold aoTemplate
  simp only [hn, hk1, hk2, and_self, ↓reduceIte]

theorem aoTemplate_pos {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    0 < aoTemplate n k := by
  rw [aoTemplate_eq hn hk1 hk2]
  have hp := aoPrefactor_pos n
  have hd := aoDenom_pos k
  positivity

theorem aoTemplate_nonneg (n k : ℕ) : 0 ≤ aoTemplate n k := by
  unfold aoTemplate
  split_ifs with h
  · have hp := aoPrefactor_pos n
    have hd := aoDenom_pos k
    positivity
  · exact le_rfl

theorem aoTemplate_of_gt {n k : ℕ} (hk : 2 * n < k) : aoTemplate n k = 0 := by
  unfold aoTemplate
  simp only [show ¬(1 ≤ n ∧ 1 ≤ k ∧ k ≤ 2 * n) by omega, ↓reduceIte]

theorem aoTemplate_one_one : aoTemplate 1 1 = 1 / 2 := by
  rw [aoTemplate_eq le_rfl le_rfl (by omega), aoPrefactor_one, aoDenom_one]
  norm_num [Nat.factorial]

theorem aoTemplate_one_two : aoTemplate 1 2 = 1 / 16 := by
  rw [aoTemplate_eq le_rfl (by omega) le_rfl, aoPrefactor_one, aoDenom_two]
  norm_num [Nat.factorial]

theorem aoTemplate_top {n : ℕ} (hn : 1 ≤ n) :
    aoTemplate n (2 * n) = 1 / ((16 : ℝ) ^ n * (n.factorial : ℝ)) := by
  rw [aoTemplate_eq hn (by omega) le_rfl]
  unfold aoPrefactor aoDenom
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
  have hsub : 3 * n - 2 * n = n := by omega
  rw [hsub]
  have h4n : 2 * (2 * n) = 4 * n := by omega
  rw [h4n]
  have hpow2 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  have hpow64 : (64 : ℝ) ^ n = (16 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [hpow2, hpow64]
  have hf4_ne : ((4 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2_ne : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp4_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp16_ne : (16 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf4_ne, hf2_ne, hfn_ne, hp4_ne, hp16_ne]

/-- First recurrence step weight `w₁(n, k) = (2k + 2)(2k + 1) W_0(n, k + 1) / (2k W_0(n, k))`. -/
@[expose]
def aoWeight₁ (n k : ℕ) : ℝ :=
  (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoTemplate n (k + 1)) /
    (2 * (k : ℝ) * aoTemplate n k)

/-- Second recurrence step weight `w₂(n, k) = (1 / 4) W_0(n - 1, k - 2) / (2k W_0(n, k))` for
`k ≥ 3` (`0` for `k ≤ 2`). -/
@[expose]
def aoWeight₂ (n k : ℕ) : ℝ :=
  if 3 ≤ k then ((1 / 4 : ℝ) * aoTemplate (n - 1) (k - 2)) / (2 * (k : ℝ) * aoTemplate n k)
  else 0

theorem aoWeight₁_def (n k : ℕ) :
    aoWeight₁ n k =
      (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) * aoTemplate n (k + 1)) /
        (2 * (k : ℝ) * aoTemplate n k) := by
  rw [aoWeight₁]

theorem aoWeight₂_def (n k : ℕ) :
    aoWeight₂ n k =
      if 3 ≤ k then ((1 / 4 : ℝ) * aoTemplate (n - 1) (k - 2)) / (2 * (k : ℝ) * aoTemplate n k)
      else 0 := by
  rw [aoWeight₂]

theorem aoWeight₁_top (n : ℕ) : aoWeight₁ n (2 * n) = 0 := by
  unfold aoWeight₁
  rw [aoTemplate_of_gt (by omega : 2 * n < 2 * n + 1), mul_zero, zero_div]

theorem aoWeight₁_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k = (3 * ((2 * n - k : ℕ) : ℝ)) / (2 * ((3 * n - k : ℕ) : ℝ)) := by
  unfold aoWeight₁
  rw [aoTemplate_eq hn (by omega) (by omega), aoTemplate_eq hn hk1 (by omega), aoDenom_succ hk1]
  have hp : (2 / 3 : ℝ) ^ (2 * n - k) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 * n - (k + 1)) := by
    rw [show 2 * n - k = (2 * n - (k + 1)) + 1 by omega, pow_succ']
  have hf3 : ((3 * n - k).factorial : ℝ) =
      ((3 * n - k : ℕ) : ℝ) * ((3 * n - (k + 1)).factorial : ℝ) := by
    rw [fac_pred_mul (by omega), show 3 * n - k - 1 = 3 * n - (k + 1) by omega]
  have hf2 : ((2 * n - k).factorial : ℝ) =
      ((2 * n - k : ℕ) : ℝ) * ((2 * n - (k + 1)).factorial : ℝ) := by
    rw [fac_pred_mul (by omega), show 2 * n - k - 1 = 2 * n - (k + 1) by omega]
  rw [hp, hf3, hf2]
  have hpre_ne : aoPrefactor n ≠ 0 := (aoPrefactor_pos n).ne'
  have hd_ne : aoDenom k ≠ 0 := (aoDenom_pos k).ne'
  have hpow_ne : (2 / 3 : ℝ) ^ (2 * n - (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf3_ne : ((3 * n - (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2_ne : ((2 * n - (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((2 * n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : ((3 * n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  generalize ha1 : 2 * (k : ℝ) + 2 = a1
  generalize ha2 : 2 * (k : ℝ) + 1 = a2
  have ha1_ne : a1 ≠ 0 := by rw [← ha1]; positivity
  have ha2_ne : a2 ≠ 0 := by rw [← ha2]; positivity
  field_simp [hpre_ne, hd_ne, hpow_ne, hf3_ne, hfn_ne, hf2_ne, hk_ne, hm_ne, hS_ne, ha1_ne, ha2_ne]

theorem aoWeight₁_nonneg (n k : ℕ) : 0 ≤ aoWeight₁ n k := by
  unfold aoWeight₁
  exact div_nonneg (mul_nonneg (by positivity) (aoTemplate_nonneg _ _))
    (mul_nonneg (by positivity) (aoTemplate_nonneg _ _))

theorem aoWeight₂_of_lt {n k : ℕ} (hk : k < 3) : aoWeight₂ n k = 0 := by
  unfold aoWeight₂; simp only [show ¬(3 ≤ k) by omega, ↓reduceIte]

theorem aoWeight₂_eq {n k : ℕ} (hn : 2 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ 2 * n) :
    aoWeight₂ n k =
      (2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) /
        ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  unfold aoWeight₂
  simp only [hk3, ↓reduceIte]
  rw [aoTemplate_eq (by omega) (by omega) (by omega),
    aoTemplate_eq (by omega) (by omega) hk2]
  have hm_eq : 2 * (n - 1) - (k - 2) = 2 * n - k := by omega
  have hS_eq : 3 * (n - 1) - (k - 2) = 3 * n - k - 1 := by omega
  rw [hm_eq, hS_eq]
  have hf3 : ((3 * n - k).factorial : ℝ) =
      ((3 * n - k : ℕ) : ℝ) * ((3 * n - k - 1).factorial : ℝ) := fac_pred_mul (by omega)
  have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := fac_pred_mul (by omega)
  have hpre := aoPrefactor_prev_div hn
  have hden := aoDenom_div_prev2 hk3
  have hpre_eq : aoPrefactor (n - 1) =
      ((16 * ((n : ℝ) - 1)) / ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3))) * aoPrefactor n :=
    (div_eq_iff (aoPrefactor_pos n).ne').mp hpre
  have hden_eq : aoDenom k =
      (((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) / (8 * ((k : ℝ) - 2))) *
        (8 * (k : ℝ) * aoDenom (k - 2)) :=
    (div_eq_iff (mul_ne_zero (by positivity) (aoDenom_pos _).ne')).mp hden
  rw [hf3, hfn, hpre_eq, hden_eq]
  have hpn_ne : aoPrefactor n ≠ 0 := (aoPrefactor_pos n).ne'
  have hdk_ne : aoDenom (k - 2) ≠ 0 := (aoDenom_pos _).ne'
  have hpow_ne : (2 / 3 : ℝ) ^ (2 * n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf3_ne : ((3 * n - k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2_ne : ((2 * n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hS_ne : ((3 * n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  generalize hd1 : 4 * (n : ℝ) - 1 = d1
  generalize hd3 : 4 * (n : ℝ) - 3 = d3
  generalize hk2r : (k : ℝ) - 2 = u2
  generalize he1 : 2 * (k : ℝ) - 1 = e1
  generalize he3 : 2 * (k : ℝ) - 3 = e3
  have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
  have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
  have hu2_ne : u2 ≠ 0 := by rw [← hk2r]; linarith
  have he1_ne : e1 ≠ 0 := by rw [← he1]; linarith
  have he3_ne : e3 ≠ 0 := by rw [← he3]; linarith
  field_simp [hpn_ne, hdk_ne, hpow_ne, hf3_ne, hfn1_ne, hf2_ne, hk_ne, hn_ne, hS_ne,
    hd1_ne, hd3_ne, hu2_ne, he1_ne, he3_ne]
  ring

theorem aoWeight₂_nonneg (n k : ℕ) : 0 ≤ aoWeight₂ n k := by
  unfold aoWeight₂
  split_ifs
  · exact div_nonneg (mul_nonneg (by norm_num) (aoTemplate_nonneg _ _))
      (mul_nonneg (by positivity) (aoTemplate_nonneg _ _))
  · exact le_rfl

theorem aoWeight_sum_sub_one_eq {n k : ℕ} (hn : 2 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k + aoWeight₂ n k - 1 =
      (3 * ((2 * n - k : ℕ) : ℝ) * (2 * (n : ℝ) + (k : ℝ) - 2)) /
        (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  rw [aoWeight₁_eq (by omega) (by omega) hk2, aoWeight₂_eq hn hk3 (by omega)]
  have hcm : ((2 * n - k : ℕ) : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcS : ((3 * n - k : ℕ) : ℝ) = 3 * (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  generalize hS : ((3 * n - k : ℕ) : ℝ) = S
  generalize hd1 : 4 * (n : ℝ) - 1 = d1
  generalize hd3 : 4 * (n : ℝ) - 3 = d3
  generalize hu2 : (k : ℝ) - 2 = u2
  have hS_ne : S ≠ 0 := by rw [← hS, hcS]; linarith
  have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
  have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
  have hu2_ne : u2 ≠ 0 := by rw [← hu2]; linarith
  field_simp [hS_ne, hd1_ne, hd3_ne, hu2_ne]
  rw [← hS, ← hd1, ← hd3, ← hu2, hcm, hcS]
  ring

private lemma aoWeight_sum_sub_one_le_of_poly {c : ℝ} {n k : ℕ} (hn : 2 ≤ n) (hk3 : 3 ≤ k)
    (hk2 : k ≤ 2 * n - 1)
    (hcomb : 3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) * (k : ℝ) ≤
      c * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((k : ℝ) - 2))) :
    aoWeight₁ n k + aoWeight₂ n k - 1 ≤
      c / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  have hS_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [aoWeight_sum_sub_one_eq hn hk3 hk2]
  have hcm : ((2 * n - k : ℕ) : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcm]
  have hd_pos : 0 < 2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) *
      ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hS_pos) (by linarith)
  rw [div_le_div_iff₀ hd_pos (mul_pos hS_pos hk_pos)]
  have hmS := mul_le_mul_of_nonneg_right hcomb hS_pos.le
  linarith [show 3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) *
      (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) =
    (3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) * (k : ℝ)) *
      ((3 * n - k : ℕ) : ℝ) by ring,
    show c * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) *
      ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) =
    (c * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((k : ℝ) - 2))) *
      ((3 * n - k : ℕ) : ℝ) by ring]

theorem aoWeight_sum_sub_one_le_pos {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k + aoWeight₂ n k - 1 ≤
      (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) := by
  by_cases hk3 : 3 ≤ k
  · refine aoWeight_sum_sub_one_le_of_poly hn hk3 hk2 ?_
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
    have hpoly :
        (9 / 8 : ℝ) * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((k : ℝ) - 2)) -
          3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) * (k : ℝ) =
        (24 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 27 / 4) * ((k : ℝ) - 3) +
          3 * (k : ℝ) ^ 2 * ((k : ℝ) - 2) + 27 / 4 := by ring
    have hp_nn : 0 ≤ (24 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 27 / 4) * ((k : ℝ) - 3) +
        3 * (k : ℝ) ^ 2 * ((k : ℝ) - 2) + 27 / 4 :=
      add_nonneg (add_nonneg
        (mul_nonneg (by nlinarith) (by linarith))
        (mul_nonneg (by positivity) (by linarith)))
        (by norm_num)
    linarith only [hpoly, hp_nn]
  · rw [aoWeight₂_of_lt (by omega), add_zero, aoWeight₁_eq (by omega) hk1 hk2]
    have hle1 : (3 * ((2 * n - k : ℕ) : ℝ)) / (2 * ((3 * n - k : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))]
      have h1 : 3 * (2 * n - k) ≤ 2 * (3 * n - k) := by omega
      exact_mod_cast h1
    have hpos_rhs : 0 ≤ (9 / 8 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) :=
      div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith

theorem aoWeight_sum_sub_one_le_ge_n {n k : ℕ} (hn : 10 ≤ n) (hkn : n ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k + aoWeight₂ n k - 1 ≤
      (15 / 28 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) := by
  refine aoWeight_sum_sub_one_le_of_poly (by omega) (by omega) hk2 ?_
  have hn_ge : (10 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge_n : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn
  have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have hc : (k : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
    push_cast at hc
    exact hc
  have hb1 : 2 * (n : ℝ) - (k : ℝ) ≤ (n : ℝ) := by linarith
  have hb2 : 2 * (n : ℝ) + (k : ℝ) - 2 ≤ 4 * (n : ℝ) - 3 := by linarith
  have hb_prod : (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) ≤
      (n : ℝ) * (4 * (n : ℝ) - 3) :=
    mul_le_mul hb1 hb2 (by linarith) (by linarith)
  have hb3 : 3 * (n : ℝ) * (k : ℝ) ≤ (15 / 28 : ℝ) * (2 * (4 * (n : ℝ) - 1) * ((k : ℝ) - 2)) := by
    have h1 : 7 * (n : ℝ) ≤ 2 * (4 * (n : ℝ) - 1) := by linarith
    have h2 : 4 * (k : ℝ) ≤ 5 * ((k : ℝ) - 2) := by linarith
    have hm := mul_le_mul h1 h2 (by linarith) (by linarith)
    linarith
  have hm1 := mul_le_mul_of_nonneg_right hb_prod (show 0 ≤ 3 * (k : ℝ) by linarith)
  have hm2 := mul_le_mul_of_nonneg_right hb3 (show 0 ≤ 4 * (n : ℝ) - 3 by linarith)
  linarith [show ((2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2)) * (3 * (k : ℝ)) =
      3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) * (k : ℝ) by ring,
    show ((n : ℝ) * (4 * (n : ℝ) - 3)) * (3 * (k : ℝ)) =
      (3 * (n : ℝ) * (k : ℝ)) * (4 * (n : ℝ) - 3) by ring,
    show ((15 / 28 : ℝ) * (2 * (4 * (n : ℝ) - 1) * ((k : ℝ) - 2))) * (4 * (n : ℝ) - 3) =
      (15 / 28 : ℝ) * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((k : ℝ) - 2)) by ring]

theorem aoWeight_sum_sub_one_le_near_top {n k : ℕ} (hn : 36 ≤ n) (hkt : 2 * n - 4 ≤ k)
    (hk2 : k ≤ 2 * n - 1) :
    aoWeight₁ n k + aoWeight₂ n k - 1 ≤
      (1 / 20 : ℝ) / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) := by
  refine aoWeight_sum_sub_one_le_of_poly (by omega) (by omega) hk2 ?_
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : 2 * (n : ℝ) - 4 ≤ (k : ℝ) := by
    have hc : ((2 * n - 4 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkt
    rw [Nat.cast_sub (by omega)] at hc
    push_cast at hc
    exact hc
  have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have hc : (k : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
    push_cast at hc
    exact hc
  have hb1 : 2 * (n : ℝ) - (k : ℝ) ≤ 4 := by linarith
  have hb2 : 2 * (n : ℝ) + (k : ℝ) - 2 ≤ 4 * (n : ℝ) - 3 := by linarith
  have hb_prod : (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) ≤
      4 * (4 * (n : ℝ) - 3) :=
    mul_le_mul hb1 hb2 (by linarith) (by norm_num)
  have hb3 : 12 * (k : ℝ) ≤ (1 / 20 : ℝ) * (2 * (4 * (n : ℝ) - 1) * ((k : ℝ) - 2)) := by
    have h3 : (280 : ℝ) ≤ 2 * (4 * (n : ℝ) - 1) := by linarith
    have hm := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (k : ℝ) - 2 by linarith)
    linarith
  have hm1 := mul_le_mul_of_nonneg_right hb_prod (show 0 ≤ 3 * (k : ℝ) by linarith)
  have hm2 := mul_le_mul_of_nonneg_right hb3 (show 0 ≤ 4 * (n : ℝ) - 3 by linarith)
  linarith [show ((2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2)) * (3 * (k : ℝ)) =
      3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (n : ℝ) + (k : ℝ) - 2) * (k : ℝ) by ring,
    show (4 * (4 * (n : ℝ) - 3)) * (3 * (k : ℝ)) =
      (12 * (k : ℝ)) * (4 * (n : ℝ) - 3) by ring,
    show ((1 / 20 : ℝ) * (2 * (4 * (n : ℝ) - 1) * ((k : ℝ) - 2))) * (4 * (n : ℝ) - 3) =
      (1 / 20 : ℝ) * (2 * (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((k : ℝ) - 2)) by ring]

theorem one_sub_aoWeight_sum_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    1 - aoWeight₁ n k - aoWeight₂ n k ≤
      if k ≤ 2 then 2 / (((3 * n - k : ℕ) : ℝ) * (k : ℝ)) else 0 := by
  split_ifs with hle2
  · have hS_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [aoWeight₂_of_lt (by omega), sub_zero, aoWeight₁_eq (by omega) hk1 hk2]
    have hcm : ((2 * n - k : ℕ) : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcS : ((3 * n - k : ℕ) : ℝ) = 3 * (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub :
        1 - (3 * ((2 * n - k : ℕ) : ℝ)) / (2 * ((3 * n - k : ℕ) : ℝ)) =
          (k : ℝ) / (2 * ((3 * n - k : ℕ) : ℝ)) := by
      rw [one_sub_div (by positivity)]
      congr 1; rw [hcm, hcS]; ring
    rw [hsub, div_le_div_iff₀ (by positivity) (mul_pos hS_pos hk_pos)]
    have hk_le : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hle2
    have hsq : (k : ℝ) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    rw [show 1 - aoWeight₁ n k - aoWeight₂ n k = -(aoWeight₁ n k + aoWeight₂ n k - 1) by ring,
      aoWeight_sum_sub_one_eq hn hk3 hk2, neg_nonpos]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
    exact div_nonneg
      (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
        (by linarith))

/-! ### Exact `n - 1` ratio and `rwRho` convolution majorants -/

theorem aoTemplate_prev_div_eq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 2) :
    aoTemplate (n - 1) k / aoTemplate n k =
      (36 * (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - k : ℕ) : ℝ) * ((2 * n - k - 1 : ℕ) : ℝ)) /
        ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) *
          ((3 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k - 2 : ℕ) : ℝ)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [aoTemplate_eq (by omega) hk1 (by omega), aoTemplate_eq (by omega) hk1 (by omega)]
  have hpre_eq : aoPrefactor (n - 1) =
      ((16 * ((n : ℝ) - 1)) / ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3))) * aoPrefactor n :=
    (div_eq_iff (aoPrefactor_pos n).ne').mp (aoPrefactor_prev_div hn)
  have hp : (2 / 3 : ℝ) ^ (2 * n - k) =
      (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ (2 * (n - 1) - k) := by
    rw [show 2 * n - k = (2 * (n - 1) - k) + 2 by omega, pow_add]; norm_num; ring
  have hf3 : ((3 * n - k).factorial : ℝ) =
      ((3 * n - k : ℕ) : ℝ) * ((3 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k - 2 : ℕ) : ℝ) *
        ((3 * (n - 1) - k).factorial : ℝ) := by
    have h1 := fac_pred_mul (m := 3 * n - k) (by omega)
    have h2 := fac_pred_mul (m := 3 * n - k - 1) (by omega)
    have h3 := fac_pred_mul (m := 3 * n - k - 2) (by omega)
    rw [show 3 * n - k - 1 - 1 = 3 * n - k - 2 by omega] at h2
    rw [show 3 * n - k - 2 - 1 = 3 * (n - 1) - k by omega] at h3
    rw [h1, h2, h3]; ring
  have hf2 : ((2 * n - k).factorial : ℝ) =
      ((2 * n - k : ℕ) : ℝ) * ((2 * n - k - 1 : ℕ) : ℝ) *
        ((2 * (n - 1) - k).factorial : ℝ) := by
    have h1 := fac_pred_mul (m := 2 * n - k) (by omega)
    have h2 := fac_pred_mul (m := 2 * n - k - 1) (by omega)
    rw [show 2 * n - k - 1 - 1 = 2 * (n - 1) - k by omega] at h2
    rw [h1, h2]; ring
  have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := fac_pred_mul (by omega)
  rw [hpre_eq, hp, hf3, hf2, hfn]
  have hpn_ne : aoPrefactor n ≠ 0 := (aoPrefactor_pos n).ne'
  have hdk_ne : aoDenom k ≠ 0 := (aoDenom_pos k).ne'
  have hpow_ne : (2 / 3 : ℝ) ^ (2 * (n - 1) - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf3_ne : ((3 * (n - 1) - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2_ne : ((2 * (n - 1) - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hs0_ne : ((3 * n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1_ne : ((3 * n - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs2_ne : ((3 * n - k - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0_ne : ((2 * n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((2 * n - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  generalize hd1 : 4 * (n : ℝ) - 1 = d1
  generalize hd3 : 4 * (n : ℝ) - 3 = d3
  have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
  have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
  field_simp [hpn_ne, hdk_ne, hpow_ne, hf3_ne, hfn1_ne, hf2_ne, hn_ne,
    hs0_ne, hs1_ne, hs2_ne, hm0_ne, hm1_ne, hd1_ne, hd3_ne]
  ring

private lemma aoTemplate_prev_div_le_of_mul {c a : ℝ} {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (ha_nn : 0 ≤ a) (hc_nn : 0 ≤ c) (hca : c * (16 * a ^ 2) = 36)
    (hb2 : k ≤ 2 * n - 2 → a * ((2 * n - k : ℕ) : ℝ) ≤ ((3 * n - k - 1 : ℕ) : ℝ))
    (hb3 : k ≤ 2 * n - 2 → a * ((2 * n - k - 1 : ℕ) : ℝ) ≤ ((3 * n - k - 2 : ℕ) : ℝ)) :
    aoTemplate (n - 1) k / aoTemplate n k ≤ c / ((3 * n - k : ℕ) : ℝ) := by
  by_cases hk2 : k ≤ 2 * n - 2
  · rw [aoTemplate_prev_div_eq hn hk1 hk2]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hs0_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1_pos : (0 : ℝ) < ((3 * n - k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs2_pos : (0 : ℝ) < ((3 * n - k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : 0 < (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) *
        ((3 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k - 2 : ℕ) : ℝ) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hs0_pos) hs1_pos) hs2_pos
    rw [div_le_div_iff₀ hd_pos hs0_pos]
    have hb1 : 16 * (n : ℝ) * ((n : ℝ) - 1) ≤ (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) := by
      nlinarith
    have hm23 := mul_le_mul (hb2 hk2) (hb3 hk2) (mul_nonneg ha_nn (Nat.cast_nonneg _)) hs1_pos.le
    have hm123 := mul_le_mul hb1 hm23
      (mul_nonneg (mul_nonneg ha_nn (Nat.cast_nonneg _)) (mul_nonneg ha_nn (Nat.cast_nonneg _)))
      (mul_nonneg (by linarith) (by linarith))
    have hm_all := mul_le_mul_of_nonneg_left hm123 (mul_nonneg hc_nn hs0_pos.le)
    have hlhs : c * ((3 * n - k : ℕ) : ℝ) *
        ((16 * (n : ℝ) * ((n : ℝ) - 1)) *
          ((a * ((2 * n - k : ℕ) : ℝ)) * (a * ((2 * n - k - 1 : ℕ) : ℝ)))) =
        36 * (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - k : ℕ) : ℝ) * ((2 * n - k - 1 : ℕ) : ℝ) *
          ((3 * n - k : ℕ) : ℝ) := by
      calc
        c * ((3 * n - k : ℕ) : ℝ) *
            ((16 * (n : ℝ) * ((n : ℝ) - 1)) *
              ((a * ((2 * n - k : ℕ) : ℝ)) * (a * ((2 * n - k - 1 : ℕ) : ℝ))))
          = (c * (16 * a ^ 2)) * (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - k : ℕ) : ℝ) *
              ((2 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k : ℕ) : ℝ) := by ring
        _ = 36 * (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - k : ℕ) : ℝ) * ((2 * n - k - 1 : ℕ) : ℝ) *
              ((3 * n - k : ℕ) : ℝ) := by rw [hca]
    linarith [hlhs,
      show c * ((3 * n - k : ℕ) : ℝ) *
          (((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3)) *
            (((3 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k - 2 : ℕ) : ℝ))) =
        c * ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) *
          ((3 * n - k - 1 : ℕ) : ℝ) * ((3 * n - k - 2 : ℕ) : ℝ)) by ring]
  · rw [aoTemplate_of_gt (by omega : 2 * (n - 1) < k), zero_div]
    exact div_nonneg hc_nn (Nat.cast_nonneg _)

theorem aoTemplate_prev_div_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    aoTemplate (n - 1) k / aoTemplate n k ≤ (9 / 4 : ℝ) / ((3 * n - k : ℕ) : ℝ) := by
  refine aoTemplate_prev_div_le_of_mul (a := 1) hn hk1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ ?_) (fun _ ↦ ?_)
  · simpa only [one_mul] using (Nat.cast_le.mpr (by omega) :
      ((2 * n - k : ℕ) : ℝ) ≤ ((3 * n - k - 1 : ℕ) : ℝ))
  · simpa only [one_mul] using (Nat.cast_le.mpr (by omega) :
      ((2 * n - k - 1 : ℕ) : ℝ) ≤ ((3 * n - k - 2 : ℕ) : ℝ))

theorem aoTemplate_prev_div_le_ge_n {n k : ℕ} (hn : 4 ≤ n) (hkn : n + 1 ≤ k) :
    aoTemplate (n - 1) k / aoTemplate n k ≤ (9 / 16 : ℝ) / ((3 * n - k : ℕ) : ℝ) := by
  refine aoTemplate_prev_div_le_of_mul (a := 2) (by omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · exact_mod_cast (show 2 * (2 * n - k) ≤ 3 * n - k - 1 by omega)
  · exact_mod_cast (show 2 * (2 * n - k - 1) ≤ 3 * n - k - 2 by omega)

theorem aoTemplate_prev_div_le_near_top {n k : ℕ} (hn : 25 ≤ n) (hkt : 2 * n - 4 ≤ k) :
    aoTemplate (n - 1) k / aoTemplate n k ≤ (1 / 16 : ℝ) / ((3 * n - k : ℕ) : ℝ) := by
  refine aoTemplate_prev_div_le_of_mul (a := 6) (by omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · exact_mod_cast (show 6 * (2 * n - k) ≤ 3 * n - k - 1 by omega)
  · exact_mod_cast (show 6 * (2 * n - k - 1) ≤ 3 * n - k - 2 by omega)

theorem aoTemplate_sub_div_le_one {n i k : ℕ} (_hi1 : 1 ≤ i) (hin : i < n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * n) :
    aoTemplate (n - i) k / aoTemplate n k ≤ aoTemplate (n - i) 1 / aoTemplate n 1 := by
  by_cases hki : k ≤ 2 * (n - i)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_le : 1 + d ≤ 2 * (n - i) := by omega
      refine le_trans ?_ (ih (by omega) (by omega) hd_le)
      set j := 1 + d
      have hj1 : 1 ≤ j := by omega
      have h1 := aoWeight₁_eq (n := n - i) (k := j) (by omega) hj1 (by omega)
      have h2 := aoWeight₁_eq (n := n) (k := j) (by omega) hj1 (by omega)
      unfold aoWeight₁ at h1 h2
      have htn1 : aoTemplate (n - i) j ≠ 0 := (aoTemplate_pos (by omega) hj1 (by omega)).ne'
      have htn2 : aoTemplate n j ≠ 0 := (aoTemplate_pos (by omega) hj1 (by omega)).ne'
      have hj_ne : (2 : ℝ) * (j : ℝ) ≠ 0 := by positivity
      have hc_pos : (0 : ℝ) < (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) := by positivity
      have hr1 : aoTemplate (n - i) (j + 1) / aoTemplate (n - i) j =
          ((2 * (j : ℝ)) / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))) *
            ((3 * ((2 * (n - i) - j : ℕ) : ℝ)) / (2 * ((3 * (n - i) - j : ℕ) : ℝ))) := by
        have h := (div_eq_iff (mul_ne_zero hj_ne htn1)).mp h1
        generalize ha : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) = a at h ⊢
        have ha_ne : a ≠ 0 := by rw [← ha]; exact hc_pos.ne'
        field_simp [htn1, ha_ne] at h ⊢
        linarith
      have hr2 : aoTemplate n (j + 1) / aoTemplate n j =
          ((2 * (j : ℝ)) / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1))) *
            ((3 * ((2 * n - j : ℕ) : ℝ)) / (2 * ((3 * n - j : ℕ) : ℝ))) := by
        have h := (div_eq_iff (mul_ne_zero hj_ne htn2)).mp h2
        generalize ha : (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) = a at h ⊢
        have ha_ne : a ≠ 0 := by rw [← ha]; exact hc_pos.ne'
        field_simp [htn2, ha_ne] at h ⊢
        linarith
      have hrat_le : aoTemplate (n - i) (j + 1) / aoTemplate (n - i) j ≤
          aoTemplate n (j + 1) / aoTemplate n j := by
        rw [hr1, hr2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀
          (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega : 0 < 3 * (n - i) - j)))
          (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega : 0 < 3 * n - j)))]
        have hnat : 3 * (2 * (n - i) - j) * (2 * (3 * n - j)) ≤
            3 * (2 * n - j) * (2 * (3 * (n - i) - j)) := by
          zify [show j ≤ 2 * (n - i) by omega, show j ≤ 3 * (n - i) by omega,
            show j ≤ 2 * n by omega, show j ≤ 3 * n by omega, show i ≤ n by omega]
          nlinarith
        exact_mod_cast hnat
      have htn2_next_pos : 0 < aoTemplate n (j + 1) :=
        aoTemplate_pos (by omega) (by omega) (by omega)
      have heq_prod :
          aoTemplate (n - i) (j + 1) / aoTemplate n (j + 1) =
            (aoTemplate (n - i) j / aoTemplate n j) *
              ((aoTemplate (n - i) (j + 1) / aoTemplate (n - i) j) /
                (aoTemplate n (j + 1) / aoTemplate n j)) := by
        field_simp [htn1, htn2, htn2_next_pos.ne']
      rw [show 1 + (d + 1) = j + 1 by omega, heq_prod]
      have hdiv_le : (aoTemplate (n - i) (j + 1) / aoTemplate (n - i) j) /
          (aoTemplate n (j + 1) / aoTemplate n j) ≤ 1 :=
        (div_le_one (div_pos htn2_next_pos (aoTemplate_pos (by omega) hj1 (by omega)))).mpr hrat_le
      exact mul_le_of_le_one_right
        (div_nonneg (aoTemplate_nonneg _ _) (aoTemplate_nonneg _ _)) hdiv_le
  · rw [aoTemplate_of_gt (by omega : 2 * (n - i) < k), zero_div]
    exact div_nonneg (aoTemplate_nonneg _ _) (aoTemplate_nonneg _ _)

private lemma aoTemplate_one_step {m : ℕ} (hm : 1 ≤ m) :
    aoTemplate (m + 1) 1 / aoTemplate m 1 =
      ((4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1)) /
        (24 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) * (m : ℝ)) := by
  have h := aoTemplate_prev_div_eq (n := m + 1) (k := 1) (by omega) le_rfl (by omega)
  rw [Nat.add_sub_cancel] at h
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hc1 : ((2 * (m + 1) - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
  have hc2 : ((2 * (m + 1) - 1 - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    rw [show 2 * (m + 1) - 1 - 1 = 2 * m by omega]; push_cast; ring
  have hs0 : ((3 * (m + 1) - 1 : ℕ) : ℝ) = 3 * (m : ℝ) + 2 := by
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; push_cast; ring
  have hs1 : ((3 * (m + 1) - 1 - 1 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by
    rw [show 3 * (m + 1) - 1 - 1 = 3 * m + 1 by omega]; push_cast; ring
  have hs2 : ((3 * (m + 1) - 1 - 2 : ℕ) : ℝ) = 3 * (m : ℝ) := by
    rw [show 3 * (m + 1) - 1 - 2 = 3 * m by omega]; push_cast; ring
  rw [hc1, hc2, hs0, hs1, hs2, Nat.cast_add, Nat.cast_one] at h
  have h1 : 4 * ((m : ℝ) + 1) - 1 = 4 * (m : ℝ) + 3 := by ring
  have h2 : 4 * ((m : ℝ) + 1) - 3 = 4 * (m : ℝ) + 1 := by ring
  have h3 : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
  rw [h1, h2, h3] at h
  have htm_ne : aoTemplate m 1 ≠ 0 := (aoTemplate_pos hm le_rfl (by omega)).ne'
  have htm1_ne : aoTemplate (m + 1) 1 ≠ 0 := (aoTemplate_pos (by omega) le_rfl (by omega)).ne'
  have heq := (div_eq_iff htm1_ne).mp h
  generalize ha1 : 4 * (m : ℝ) + 3 = a1 at heq ⊢
  generalize ha2 : 4 * (m : ℝ) + 1 = a2 at heq ⊢
  generalize hb1 : 3 * (m : ℝ) + 2 = b1 at heq ⊢
  generalize hb2 : 3 * (m : ℝ) + 1 = b2 at heq ⊢
  generalize hc_m1 : (m : ℝ) + 1 = m1 at heq ⊢
  generalize hc_2m1 : 2 * (m : ℝ) + 1 = m21 at heq ⊢
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm1_ne : m1 ≠ 0 := by rw [← hc_m1]; linarith
  have hm21_ne : m21 ≠ 0 := by rw [← hc_2m1]; linarith
  have ha1_ne : a1 ≠ 0 := by rw [← ha1]; linarith
  have ha2_ne : a2 ≠ 0 := by rw [← ha2]; linarith
  have hb1_ne : b1 ≠ 0 := by rw [← hb1]; linarith
  have hb2_ne : b2 ≠ 0 := by rw [← hb2]; linarith
  field_simp [htm_ne, htm1_ne, hm_ne, hm1_ne, hm21_ne, ha1_ne, ha2_ne, hb1_ne, hb2_ne] at heq ⊢
  linarith

theorem aoTemplate_one_bounds_rwRho {m : ℕ} (hm : 1 ≤ m) :
    (1 / 6 : ℝ) * (3 : ℝ) ^ m * rwRho m ≤ aoTemplate m 1 ∧
      aoTemplate m 1 ≤ (2 / 9 : ℝ) * (3 : ℝ) ^ m * rwRho m := by
  suffices hstrong :
      (1 / 6 : ℝ) * (3 : ℝ) ^ m * rwRho m ≤ aoTemplate m 1 ∧
        aoTemplate m 1 * ((3 * (m : ℝ) + 1) / (3 * (m : ℝ))) ≤
          (2 / 9 : ℝ) * (3 : ℝ) ^ m * rwRho m by
    refine ⟨hstrong.1, ?_⟩
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hgt1 : 1 ≤ (3 * (m : ℝ) + 1) / (3 * (m : ℝ)) :=
      (one_le_div (by positivity)).mpr (by linarith)
    exact (le_mul_of_one_le_right (aoTemplate_nonneg _ _) hgt1).trans hstrong.2
  induction m, hm using Nat.le_induction with
  | base =>
    rw [aoTemplate_one_one, rwRho_one]
    norm_num
  | succ k hk ih =>
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hstep := (div_eq_iff (aoTemplate_pos hk le_rfl (by omega)).ne').mp (aoTemplate_one_step hk)
    rw [hstep, pow_succ', rwRho_succ]
    refine ⟨?_, ?_⟩
    · have hrat_ge :
          3 * ((k : ℝ) + 1 / 2) ≤
            ((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
              (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hid :
            (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) -
              3 * ((k : ℝ) + 1 / 2) * (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ)) =
            23 * (k : ℝ) * ((k : ℝ) + 1) + 6 := by ring
        linarith only [hid, show (0 : ℝ) ≤ 23 * (k : ℝ) * ((k : ℝ) + 1) + 6 by positivity]
      have hm := mul_le_mul hrat_ge ih.1
        (mul_nonneg (by positivity) (rwRho_pos k).le) (by positivity)
      linarith [show 3 * ((k : ℝ) + 1 / 2) * ((1 / 6 : ℝ) * (3 : ℝ) ^ k * rwRho k) =
        (1 / 6 : ℝ) * (3 * (3 : ℝ) ^ k) * (((k : ℝ) + 1 / 2) * rwRho k) by ring]
    · push_cast
      have hrat_le :
          (((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
              (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ))) *
            ((3 * ((k : ℝ) + 1) + 1) / (3 * ((k : ℝ) + 1))) ≤
          3 * ((k : ℝ) + 1 / 2) * ((3 * (k : ℝ) + 1) / (3 * (k : ℝ))) := by
        rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hid :
            3 * ((k : ℝ) + 1 / 2) * (3 * (k : ℝ) + 1) *
                (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ) * (3 * ((k : ℝ) + 1))) -
              (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) *
                (3 * ((k : ℝ) + 1) + 1) * (3 * (k : ℝ)) =
            225 * (k : ℝ) ^ 4 + 381 * (k : ℝ) ^ 3 + 210 * (k : ℝ) ^ 2 + 36 * (k : ℝ) := by ring
        linarith only [hid, show (0 : ℝ) ≤ 225 * (k : ℝ) ^ 4 + 381 * (k : ℝ) ^ 3 +
          210 * (k : ℝ) ^ 2 + 36 * (k : ℝ) by positivity]
      have hm := mul_le_mul_of_nonneg_right hrat_le (aoTemplate_nonneg k 1)
      have hm2 := mul_le_mul_of_nonneg_left ih.2
        (show (0 : ℝ) ≤ 3 * ((k : ℝ) + 1 / 2) by positivity)
      linarith [show (((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) *
            (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
          (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ)) * aoTemplate k 1) *
          ((3 * ((k : ℝ) + 1) + 1) / (3 * ((k : ℝ) + 1))) =
        ((((4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1)) /
            (24 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (k : ℝ))) *
          ((3 * ((k : ℝ) + 1) + 1) / (3 * ((k : ℝ) + 1)))) * aoTemplate k 1 by ring,
        show (3 * ((k : ℝ) + 1 / 2) * ((3 * (k : ℝ) + 1) / (3 * (k : ℝ)))) * aoTemplate k 1 =
          (3 * ((k : ℝ) + 1 / 2)) * (aoTemplate k 1 * ((3 * (k : ℝ) + 1) / (3 * (k : ℝ)))) by ring,
        show (3 * ((k : ℝ) + 1 / 2)) * ((2 / 9 : ℝ) * (3 : ℝ) ^ k * rwRho k) =
          (2 / 9 : ℝ) * (3 * (3 : ℝ) ^ k) * (((k : ℝ) + 1 / 2) * rwRho k) by ring]

private lemma rwRho_mul_le_step {a b : ℕ} (hab : a ≤ b) :
    rwRho (a + 1) * rwRho b ≤ rwRho a * rwRho (b + 1) := by
  rw [rwRho_succ a, rwRho_succ b]
  have hle : (a : ℝ) + 1 / 2 ≤ (b : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
  have hm := mul_le_mul_of_nonneg_right hle (mul_nonneg (rwRho_pos a).le (rwRho_pos b).le)
  linarith [show ((a : ℝ) + 1 / 2) * (rwRho a * rwRho b) =
      (((a : ℝ) + 1 / 2) * rwRho a) * rwRho b by ring,
    show ((b : ℝ) + 1 / 2) * (rwRho a * rwRho b) =
      rwRho a * (((b : ℝ) + 1 / 2) * rwRho b) by ring]

private lemma rwRho_conv_le_three {n i : ℕ} (hi3 : 3 ≤ i) (hin3 : i ≤ n - 3) :
    rwRho i * rwRho (n - i) ≤ rwRho 3 * rwRho (n - 3) := by
  wlog hle : 2 * i ≤ n generalizing i
  · have hj3 : 3 ≤ n - i := by omega
    have hjn3 : n - i ≤ n - 3 := by omega
    have hle' : 2 * (n - i) ≤ n := by omega
    simpa [mul_comm, show n - (n - i) = i by omega] using this hj3 hjn3 hle'
  obtain ⟨d, hd⟩ : ∃ d, i = 3 + d := ⟨i - 3, by omega⟩
  rw [hd] at hin3 hle ⊢
  clear hi3 hd i
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := rwRho_mul_le_step (a := 3 + d) (b := n - (3 + (d + 1))) (by omega)
    rw [show 3 + d + 1 = 3 + (d + 1) by omega,
      show n - (3 + (d + 1)) + 1 = n - (3 + d) by omega] at h1
    exact h1.trans (ih (by omega) (by omega))

private lemma sum_rwRho_interior_le {n : ℕ} (hn : 4 ≤ n) :
    (∑ i ∈ Finset.Icc 2 (n - 2), rwRho i * rwRho (n - i)) / rwRho n ≤
      (27 / 4 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hr2 : rwRho 2 = 3 / 2 := by
    have h := rwRho_succ 1
    rw [rwRho_one] at h
    linarith
  have hr3 : rwRho 3 = 15 / 4 := by
    have h := rwRho_succ 2
    rw [hr2] at h
    linarith
  rcases eq_or_lt_of_le hn with rfl | hn5
  · have hr4 : rwRho 4 = 105 / 8 := by
      have h := rwRho_succ 3
      rw [hr3] at h
      linarith
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, hr2, hr4]
    norm_num
  · have hn_ge : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5
    have hIcc : Finset.Icc 2 (n - 2) =
        insert 2 (insert (n - 2) (Finset.Icc 3 (n - 3))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      show n - (n - 2) = 2 by omega, hr2]
    have hmid :
        ∑ i ∈ Finset.Icc 3 (n - 3), rwRho i * rwRho (n - i) ≤
          ((n : ℝ) - 5) * ((15 / 4 : ℝ) * rwRho (n - 3)) := by
      calc
        ∑ i ∈ Finset.Icc 3 (n - 3), rwRho i * rwRho (n - i)
          ≤ ∑ _i ∈ Finset.Icc 3 (n - 3), (15 / 4 : ℝ) * rwRho (n - 3) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_Icc] at hi
              have h := rwRho_conv_le_three hi.1 hi.2
              rwa [hr3] at h
        _ = ((Finset.Icc 3 (n - 3)).card : ℝ) * ((15 / 4 : ℝ) * rwRho (n - 3)) := by simp
        _ = ((n : ℝ) - 5) * ((15 / 4 : ℝ) * rwRho (n - 3)) := by
              rw [Nat.card_Icc, show n - 3 + 1 - 3 = n - 5 by omega, Nat.cast_sub hn5]
              norm_num
    have hr_n : rwRho n = ((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * rwRho (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, rwRho_succ, rwRho_succ]
      have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast; rw [hc]; ring
    have hr_n2 : rwRho (n - 2) = ((n : ℝ) - 5 / 2) * rwRho (n - 3) := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, rwRho_succ]
      have hc : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc]; ring
    have hsum_le :
        ((3 / 2 : ℝ) * rwRho (n - 2) +
          (rwRho (n - 2) * (3 / 2 : ℝ) + ∑ i ∈ Finset.Icc 3 (n - 3), rwRho i * rwRho (n - i))) /
            rwRho n ≤
        (3 / (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2))) +
          ((15 / 4 : ℝ) * ((n : ℝ) - 5)) /
            (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * ((n : ℝ) - 5 / 2)) := by
      have hnum_le :
          (3 / 2 : ℝ) * rwRho (n - 2) +
              (rwRho (n - 2) * (3 / 2 : ℝ) + ∑ i ∈ Finset.Icc 3 (n - 3), rwRho i * rwRho (n - i)) ≤
            (3 / 2 : ℝ) * rwRho (n - 2) +
              (rwRho (n - 2) * (3 / 2 : ℝ) + ((n : ℝ) - 5) * ((15 / 4 : ℝ) * rwRho (n - 3))) :=
        add_le_add_right (add_le_add_right hmid _) _
      refine (div_le_div_of_nonneg_right hnum_le (rwRho_pos n).le).trans_eq ?_
      rw [hr_n, hr_n2]
      have hr3_ne : rwRho (n - 3) ≠ 0 := (rwRho_pos _).ne'
      generalize hd1 : (n : ℝ) - 1 / 2 = d1
      generalize hd2 : (n : ℝ) - 3 / 2 = d2
      generalize hd3 : (n : ℝ) - 5 / 2 = d3
      have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
      have hd2_ne : d2 ≠ 0 := by rw [← hd2]; linarith
      have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
      field_simp [hr3_ne, hd1_ne, hd2_ne, hd3_ne]
      ring
    refine hsum_le.trans ?_
    have hd_lhs : 0 < ((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * ((n : ℝ) - 5 / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hcomb :
        (3 / (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2))) +
            ((15 / 4 : ℝ) * ((n : ℝ) - 5)) /
              (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * ((n : ℝ) - 5 / 2)) =
          ((27 / 4 : ℝ) * (n : ℝ) - 105 / 4) /
            (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * ((n : ℝ) - 5 / 2)) := by
      generalize hd1 : (n : ℝ) - 1 / 2 = d1
      generalize hd2 : (n : ℝ) - 3 / 2 = d2
      generalize hd3 : (n : ℝ) - 5 / 2 = d3
      have hd1_ne : d1 ≠ 0 := by rw [← hd1]; linarith
      have hd2_ne : d2 ≠ 0 := by rw [← hd2]; linarith
      have hd3_ne : d3 ≠ 0 := by rw [← hd3]; linarith
      field_simp [hd1_ne, hd2_ne, hd3_ne]
      rw [← hd3]; ring
    rw [hcomb, div_le_div_iff₀ hd_lhs (mul_pos (by linarith) (by linarith))]
    have hu : 0 ≤ (n : ℝ) - 5 := by linarith
    have hid :
        (27 / 4 : ℝ) * (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2) * ((n : ℝ) - 5 / 2)) -
          ((27 / 4 : ℝ) * (n : ℝ) - 105 / 4) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        (129 / 8 : ℝ) * ((n : ℝ) - 5) ^ 2 + (1725 / 16 : ℝ) * ((n : ℝ) - 5) +
          (5625 / 32 : ℝ) := by ring
    linarith only [hid, show (0 : ℝ) ≤ (129 / 8 : ℝ) * ((n : ℝ) - 5) ^ 2 +
      (1725 / 16 : ℝ) * ((n : ℝ) - 5) + (5625 / 32 : ℝ) by positivity]

theorem aoConv_interior_le {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (∑ i ∈ Finset.Icc 2 (n - 2), aoTemplate i 1 * aoTemplate (n - i) k) /
        ((k : ℝ) * aoTemplate n k) ≤
      2 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have htn_pos : 0 < aoTemplate n k := aoTemplate_pos (by omega) hk1 (by omega)
  have htn1_pos : 0 < aoTemplate n 1 := aoTemplate_pos (by omega) le_rfl (by omega)
  have hterm :
      ∑ i ∈ Finset.Icc 2 (n - 2), (aoTemplate i 1 * aoTemplate (n - i) k) / aoTemplate n k ≤
        (8 / 27 : ℝ) * ((∑ i ∈ Finset.Icc 2 (n - 2), rwRho i * rwRho (n - i)) / rwRho n) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hmon := aoTemplate_sub_div_le_one (n := n) (i := i) (k := k) (by omega) (by omega) hk1
      (by omega)
    have hb_i := (aoTemplate_one_bounds_rwRho (m := i) (by omega)).2
    have hb_ni := (aoTemplate_one_bounds_rwRho (m := n - i) (by omega)).2
    have hb_n := (aoTemplate_one_bounds_rwRho (m := n) (by omega)).1
    have hstep1 :
        (aoTemplate i 1 * aoTemplate (n - i) k) / aoTemplate n k ≤
          (aoTemplate i 1 * aoTemplate (n - i) 1) / aoTemplate n 1 := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmon (aoTemplate_nonneg _ _)
    refine hstep1.trans ?_
    have hri_nn : 0 ≤ (2 / 9 : ℝ) * (3 : ℝ) ^ i * rwRho i :=
      mul_nonneg (by positivity) (rwRho_pos i).le
    have hrni_nn : 0 ≤ (2 / 9 : ℝ) * (3 : ℝ) ^ (n - i) * rwRho (n - i) :=
      mul_nonneg (by positivity) (rwRho_pos _).le
    have hrn_pos : 0 < (1 / 6 : ℝ) * (3 : ℝ) ^ n * rwRho n :=
      mul_pos (by positivity) (rwRho_pos n)
    have hnum_le := mul_le_mul hb_i hb_ni (aoTemplate_nonneg _ _) hri_nn
    have hdiv1 := div_le_div_of_nonneg_right hnum_le htn1_pos.le
    have hdiv2 := div_le_div_of_nonneg_left (mul_nonneg hri_nn hrni_nn) hrn_pos hb_n
    refine (hdiv1.trans hdiv2).trans_eq ?_
    have hp : (3 : ℝ) ^ i * (3 : ℝ) ^ (n - i) = (3 : ℝ) ^ n := by
      rw [← pow_add, show i + (n - i) = n by omega]
    have hp_ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrho_ne : rwRho n ≠ 0 := (rwRho_pos n).ne'
    calc
      (((2 / 9 : ℝ) * (3 : ℝ) ^ i * rwRho i) *
          ((2 / 9 : ℝ) * (3 : ℝ) ^ (n - i) * rwRho (n - i))) /
          ((1 / 6 : ℝ) * (3 : ℝ) ^ n * rwRho n)
        = ((4 / 81 : ℝ) * ((3 : ℝ) ^ i * (3 : ℝ) ^ (n - i)) * (rwRho i * rwRho (n - i))) /
            ((1 / 6 : ℝ) * (3 : ℝ) ^ n * rwRho n) := by ring
      _ = (8 / 27 : ℝ) * ((rwRho i * rwRho (n - i)) / rwRho n) := by
          rw [hp]; field_simp [hp_ne, hrho_ne]; ring
  have hrewrite :
      (∑ i ∈ Finset.Icc 2 (n - 2), aoTemplate i 1 * aoTemplate (n - i) k) /
          ((k : ℝ) * aoTemplate n k) =
        (1 / (k : ℝ)) *
          ∑ i ∈ Finset.Icc 2 (n - 2), (aoTemplate i 1 * aoTemplate (n - i) k) / aoTemplate n k := by
    rw [← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm (aoTemplate n k) (k : ℝ)]
  rw [hrewrite]
  have hm := mul_le_mul_of_nonneg_left
    (hterm.trans (mul_le_mul_of_nonneg_left (sum_rwRho_interior_le hn) (by norm_num)))
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  refine hm.trans_eq ?_
  field_simp [hk_pos.ne',
    (show (n : ℝ) - 1 ≠ 0 by have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith),
    (show (n : ℝ) - 2 ≠ 0 by have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith)]
  ring

/-! ### Stirling bridge to the Bender–Wu Gamma asymptotic -/

private lemma aoTemplate_one_div_benderWu_eq_stirling {n : ℕ} (hn : 1 ≤ n) :
    (2 * aoTemplate n 1) /
        ((Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ)) * (3 : ℝ) ^ n * Real.Gamma ((n : ℝ) + 1 / 2)) =
      (Real.pi * Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (3 * n)) /
        (Stirling.stirlingSeq (2 * n) ^ 3 * Stirling.stirlingSeq n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgam : Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ))) := by
    have h1 : Real.Gamma ((n : ℝ) + 1 / 2) = (Real.sqrt Real.pi / 2) * rwRho n := by
      have h := rwRho_eq_gamma n
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi_ne] at h ⊢
      linarith
    have hrho_fac : ∀ m : ℕ, rwRho m = (2 * ((2 * m).factorial : ℝ)) /
        ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
      intro m
      induction m with
      | zero => simp [rwRho_zero]
      | succ k ih =>
        rw [rwRho_succ, ih]
        have hf2 : ((2 * (k + 1)).factorial : ℝ) =
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hf2, hfk, pow_succ']
        have hp_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
        have hfk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp_ne, hfk_ne, hk1_ne]
        ring
    rw [h1, hrho_fac]; ring
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [aoTemplate_eq hn le_rfl (by omega), aoDenom_one, div_one, hgam, hpi32]
  unfold aoPrefactor
  have hf2n : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    have h := fac_pred_mul (m := 2 * n) (by omega)
    push_cast at h; exact h
  have hf3n : ((3 * n).factorial : ℝ) = (3 * (n : ℝ)) * ((3 * n - 1).factorial : ℝ) := by
    have h := fac_pred_mul (m := 3 * n) (by omega)
    push_cast at h; exact h
  have hst : ∀ m : ℕ, 1 ≤ m →
      (m.factorial : ℝ) =
        Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    unfold Stirling.stirlingSeq
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (m : ℝ))).ne',
      pow_ne_zero m (div_pos hm_pos (Real.exp_pos 1)).ne']
  have hf21_eq : ((2 * n - 1).factorial : ℝ) = ((2 * n).factorial : ℝ) / (2 * (n : ℝ)) :=
    (eq_div_iff (by positivity)).mpr (by linarith [hf2n])
  have hf31_eq : ((3 * n - 1).factorial : ℝ) = ((3 * n).factorial : ℝ) / (3 * (n : ℝ)) :=
    (eq_div_iff (by positivity)).mpr (by linarith [hf3n])
  rw [hf21_eq, hf31_eq, hst (4 * n) (by omega), hst (3 * n) (by omega),
    hst (2 * n) (by omega), hst n hn]
  push_cast
  have hsq8 : Real.sqrt (2 * (4 * (n : ℝ))) = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [show 2 * (4 * (n : ℝ)) = (2 : ℝ) ^ 2 * (2 * (n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two, Real.sqrt_mul (by norm_num)]
    ring
  have hsq6 : Real.sqrt (2 * (3 * (n : ℝ))) = Real.sqrt 6 * Real.sqrt (n : ℝ) := by
    rw [show 2 * (3 * (n : ℝ)) = 6 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  have hsq4 : Real.sqrt (2 * (2 * (n : ℝ))) = 2 * Real.sqrt (n : ℝ) := by
    rw [show 2 * (2 * (n : ℝ)) = (2 : ℝ) ^ 2 * (n : ℝ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have hsq2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsq8, hsq6, hsq4, hsq2]
  set e := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  set q := (n : ℝ) / e
  have hq_pos : 0 < q := div_pos hn_pos he_pos
  have hp4 : (4 * (n : ℝ) / e) ^ (4 * n) =
      (64 : ℝ) ^ n * (4 : ℝ) ^ n * (q ^ (2 * n) * q ^ (2 * n)) := by
    rw [show 4 * (n : ℝ) / e = 4 * q by dsimp [q]; ring, mul_pow,
      show 4 * n = 2 * n + 2 * n by omega, pow_add q,
      show (4 : ℝ) ^ (2 * n + 2 * n) = (256 : ℝ) ^ n by
        rw [show 2 * n + 2 * n = 4 * n by omega, pow_mul]; norm_num,
      show (256 : ℝ) ^ n = (64 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  have hp3 : (3 * (n : ℝ) / e) ^ (3 * n) = (9 : ℝ) ^ n * (3 : ℝ) ^ n * (q ^ (2 * n) * q ^ n) := by
    rw [show 3 * (n : ℝ) / e = 3 * q by dsimp [q]; ring, mul_pow,
      show 3 * n = 2 * n + n by omega, pow_add q,
      show (3 : ℝ) ^ (2 * n + n) = (27 : ℝ) ^ n by
        rw [show 2 * n + n = 3 * n by omega, pow_mul]; norm_num,
      show (27 : ℝ) ^ n = (9 : ℝ) ^ n * (3 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  have hp2 : (2 * (n : ℝ) / e) ^ (2 * n) = (4 : ℝ) ^ n * q ^ (2 * n) := by
    rw [show 2 * (n : ℝ) / e = 2 * q by dsimp [q]; ring, mul_pow, pow_mul]; norm_num
  have hp23 : (2 / 3 : ℝ) ^ (2 * n - 1) = (3 / 2 : ℝ) * ((4 : ℝ) ^ n / (9 : ℝ) ^ n) := by
    have h1 : (2 / 3 : ℝ) ^ (2 * n) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
    have h2 : (2 / 3 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n / (9 : ℝ) ^ n := by
      rw [pow_mul, ← div_pow]; norm_num
    linarith
  rw [hp4, hp3, hp2, hp23]
  have hs2_ne : Stirling.stirlingSeq (2 * n) ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
    rw [hk]; exact (Stirling.stirlingSeq'_pos k).ne'
  have hsn_ne : Stirling.stirlingSeq n ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk]; exact (Stirling.stirlingSeq'_pos k).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq2_ne : q ^ (2 * n) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have hqn_ne : q ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
  have hp64_ne : (64 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp9_ne : (9 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp4_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp3_ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq_prod : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hs2_ne, hsn_ne, hpi_ne, hspi_ne, hsqn_ne, hsq2_ne, hsq6_ne,
    hq2_ne, hqn_ne, hp64_ne, hp9_ne, hp4_ne, hp3_ne, hn_pos.ne']
  rw [hsq_prod]

/-- Stirling asymptotic bridge: `2 W_0(n, 1) / ((√6 / π^{3/2}) 3^n Γ(n + 1/2)) → 1` as `n → ∞`. -/
theorem tendsto_two_mul_aoTemplate_one_div_benderWu :
    Tendsto
      (fun n : ℕ ↦
        (2 * aoTemplate n 1) /
          ((Real.sqrt 6 / Real.pi ^ (3 / 2 : ℝ)) * (3 : ℝ) ^ n * Real.Gamma ((n : ℝ) + 1 / 2)))
      atTop (𝓝 1) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hm_top : ∀ c : ℕ, 0 < c → Tendsto (fun n : ℕ ↦ c * n) atTop atTop := fun c hc ↦
    tendsto_atTop_mono' atTop (Eventually.of_forall fun n ↦ Nat.le_mul_of_pos_left n hc) tendsto_id
  have hs4 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (4 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (hm_top 4 (by omega))
  have hs3 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (3 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (hm_top 3 (by omega))
  have hs2 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (hm_top 2 (by omega))
  have hnum := (hs4.const_mul Real.pi).mul hs3
  have hden := (hs2.pow 3).mul hs
  have hden_ne : Real.sqrt Real.pi ^ 3 * Real.sqrt Real.pi ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  have hlim :
      (Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi) /
        (Real.sqrt Real.pi ^ 3 * Real.sqrt Real.pi) = 1 := by
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    rw [show Real.sqrt Real.pi ^ 3 * Real.sqrt Real.pi =
      (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi) by ring,
      mul_assoc Real.pi, hsq]
    exact div_self (mul_ne_zero Real.pi_ne_zero Real.pi_ne_zero)
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (aoTemplate_one_div_benderWu_eq_stirling hn).symm

end Papers.arxiv_2509_14763

end
