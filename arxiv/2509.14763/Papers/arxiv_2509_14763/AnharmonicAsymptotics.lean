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

public import Papers.arxiv_2509_14763.AnharmonicTemplate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lyapunov Barrier and Two-Sided Contraction for Section 3 (`arXiv:2509.14763`)

Decaying Lyapunov error barrier `aoError n k` and rationalized two-sided contraction inequalities
for the Bender–Wu perturbation recurrence (`AnharmonicOscillator.lean`).

## Main declarations

- `aoPow34`: natural three-quarter power `m^{3/4} = √m · √(√m)`.
- `aoError`: decaying barrier
  `E(n, k) = 4 (2n - k)^{3/4} / (3n - k) + 2 (H_{2n - 1} - H_{k - 1}) / √(3n - k)` for
  `1 ≤ k < 2n` (`0` at `k = 2n`), satisfying `aoError n k ≤ 5 / 2` for `n ≥ 36` and
  `aoError n 1 → 0` as `n → ∞`.
- `aoG1_Sk_ge_ge3`, `aoG2_Sk_ge_ge3`, `aoG2_Sk_ge_ge_n`: elementary lower bounds on the
  three-quarter-power and harmonic gain components for `36 ≤ n` and `1 ≤ k ≤ 2n - 1`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Three-quarter power `m^{3/4}` and harmonic helpers -/

/-- Three-quarter power `m^{3/4} = √m · √(√m)` defined purely via `Real.sqrt`. -/
@[expose]
def aoPow34 (m : ℕ) : ℝ :=
  Real.sqrt (m : ℝ) * Real.sqrt (Real.sqrt (m : ℝ))

@[simp]
theorem aoPow34_zero : aoPow34 0 = 0 := by
  simp [aoPow34]

@[simp]
theorem aoPow34_one : aoPow34 1 = 1 := by
  simp [aoPow34]

theorem aoPow34_nonneg (m : ℕ) : 0 ≤ aoPow34 m :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem aoPow34_pow_four (m : ℕ) : aoPow34 m ^ 4 = (m : ℝ) ^ 3 := by
  unfold aoPow34
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hs1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
  have hs2 : Real.sqrt (Real.sqrt (m : ℝ)) ^ 2 = Real.sqrt (m : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  calc
    (Real.sqrt (m : ℝ) * Real.sqrt (Real.sqrt (m : ℝ))) ^ 4
      = (Real.sqrt (m : ℝ) ^ 2) ^ 2 * ((Real.sqrt (Real.sqrt (m : ℝ)) ^ 2) ^ 2) := by ring
    _ = (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) ^ 2) := by rw [hs2, hs1]
    _ = (m : ℝ) ^ 3 := by rw [hs1]; ring

theorem le_aoPow34_iff {a : ℝ} {m : ℕ} (ha : 0 ≤ a) :
    a ≤ aoPow34 m ↔ a ^ 4 ≤ (m : ℝ) ^ 3 := by
  constructor
  · intro h
    calc
      a ^ 4 ≤ aoPow34 m ^ 4 := pow_le_pow_left₀ ha h 4
      _ = (m : ℝ) ^ 3 := aoPow34_pow_four m
  · intro h
    exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (aoPow34_nonneg m)
      (by rwa [aoPow34_pow_four m])

theorem aoPow34_le_iff {m : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    aoPow34 m ≤ a ↔ (m : ℝ) ^ 3 ≤ a ^ 4 := by
  constructor
  · intro h
    calc
      (m : ℝ) ^ 3 = aoPow34 m ^ 4 := (aoPow34_pow_four m).symm
      _ ≤ a ^ 4 := pow_le_pow_left₀ (aoPow34_nonneg m) h 4
  · intro h
    exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) ha (by rwa [aoPow34_pow_four m])

private lemma aoPow34_pred_le {m : ℕ} (hm : 1 ≤ m) :
    aoPow34 (m - 1) ≤ aoPow34 m * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ))) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hrhs_nn : 0 ≤ aoPow34 m * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ))) :=
    mul_nonneg (aoPow34_nonneg m) (div_nonneg (by linarith) (by linarith))
  rw [aoPow34_le_iff hrhs_nn, mul_pow, aoPow34_pow_four, div_pow, mul_div_assoc',
    le_div_iff₀ (by positivity)]
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hc]
  have hid :
      (m : ℝ) ^ 3 * (4 * (m : ℝ) - 3) ^ 4 - ((m : ℝ) - 1) ^ 3 * (4 * (m : ℝ)) ^ 4 =
        (m : ℝ) ^ 3 * (96 * ((m : ℝ) - 1) ^ 2 + 16 * ((m : ℝ) - 1) + 1) := by ring
  have hnn : 0 ≤ (m : ℝ) ^ 3 * (96 * ((m : ℝ) - 1) ^ 2 + 16 * ((m : ℝ) - 1) + 1) :=
    mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (by linarith))) zero_le_one)
  linarith only [hid, hnn]

private lemma inv_sqrt_pred_le {S : ℕ} (hS : 2 ≤ S) :
    1 / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤
      (2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ)) := by
  have hS_ge : (2 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS
  have hc : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs0 : (0 : ℝ) < (S : ℝ) := by linarith
  have hs1 : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hs1) (mul_pos (by positivity) (Real.sqrt_pos.mpr hs0)),
    one_mul]
  have hsq :
      (2 * ((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤
        ((2 * (S : ℝ) - 1) * Real.sqrt ((S - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow (2 * (S : ℝ) - 1), Real.sq_sqrt hs0.le, Real.sq_sqrt hs1.le, hc]
    have hid :
        (2 * (S : ℝ) - 1) ^ 2 * ((S : ℝ) - 1) - (2 * ((S : ℝ) - 1)) ^ 2 * (S : ℝ) =
          (S : ℝ) - 1 := by ring
    linarith only [hid, show (0 : ℝ) ≤ (S : ℝ) - 1 by linarith]
  exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hsq

private lemma aoHarmonic_sub_le_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    harmonicReal b - harmonicReal (a - 1) ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  induction hab with
  | refl =>
    have ha_eq : harmonicReal a = harmonicReal (a - 1) + 1 / (a : ℝ) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega]
      rw [harmonicReal_succ, Nat.cast_sub ha, Nat.cast_one, sub_add_cancel]
    rw [ha_eq, show a + 1 - a = 1 by omega, Nat.cast_one]
    linarith
  | @step m hm ih =>
    have ham : a ≤ m := hm
    rw [Nat.succ_eq_add_one, harmonicReal_succ]
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / (a : ℝ) :=
      one_div_le_one_div_of_le ha_pos
        (by have : (a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ham; linarith)
    have hsub_eq : ((m + 1 + 1 - a : ℕ) : ℝ) = ((m + 1 - a : ℕ) : ℝ) + 1 := by
      rw [show m + 1 + 1 - a = (m + 1 - a) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hsub_eq, add_div]
    linarith

private lemma harmonicReal_six : harmonicReal 6 = 49 / 20 := by
  have h1 : (6 : ℕ) = 5 + 1 := rfl
  rw [h1, harmonicReal_succ, show (5 : ℕ) = 4 + 1 from rfl, harmonicReal_succ,
    show (4 : ℕ) = 3 + 1 from rfl, harmonicReal_succ,
    show (3 : ℕ) = 2 + 1 from rfl, harmonicReal_succ,
    show (2 : ℕ) = 1 + 1 from rfl, harmonicReal_succ,
    show (1 : ℕ) = 0 + 1 from rfl, harmonicReal_succ, harmonicReal_zero]
  norm_num

private lemma harmonicReal_div_sqrt_succ_anti {m N : ℕ} (hm : 6 ≤ m) (hmN : m ≤ N) :
    harmonicReal N / Real.sqrt ((N : ℝ) + 1) ≤ harmonicReal m / Real.sqrt ((m : ℝ) + 1) := by
  induction N, hmN using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    refine le_trans ?_ ih
    have hk6 : 6 ≤ k := le_trans hm hmk
    have hk_ge : (6 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk6
    have hh_ge : (49 / 20 : ℝ) ≤ harmonicReal k := by
      rw [← harmonicReal_six]; exact harmonicReal_mono hk6
    have hs1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hs2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by linarith
    rw [harmonicReal_succ, Nat.cast_add, Nat.cast_one,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hs2) (Real.sqrt_pos.mpr hs1)]
    have hsq :
        ((harmonicReal k + 1 / ((k : ℝ) + 1)) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
          (harmonicReal k * Real.sqrt ((k : ℝ) + 1 + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
      have hexp :
          (harmonicReal k) ^ 2 * ((k : ℝ) + 1 + 1) -
            (harmonicReal k + 1 / ((k : ℝ) + 1)) ^ 2 * ((k : ℝ) + 1) =
          (harmonicReal k - 1) ^ 2 - 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hs1.ne']; ring
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / 7 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : (29 / 20 : ℝ) ^ 2 ≤ (harmonicReal k - 1) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0)
      (mul_nonneg (harmonicReal_nonneg k) (Real.sqrt_nonneg _)) hsq

/-! ### Lyapunov barrier `aoError` -/

/-- Decaying Lyapunov barrier `E(n, k)` for `1 ≤ n` and `1 ≤ k < 2n` (`0` outside). -/
def aoError (n k : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ k ∧ k < 2 * n then
    (4 * aoPow34 (2 * n - k)) / ((3 * n - k : ℕ) : ℝ) +
      (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
        Real.sqrt ((3 * n - k : ℕ) : ℝ)
  else 0

@[simp]
theorem aoError_top (n : ℕ) : aoError n (2 * n) = 0 := by
  unfold aoError
  simp

theorem aoError_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    aoError n k =
      (4 * aoPow34 (2 * n - k)) / ((3 * n - k : ℕ) : ℝ) +
        (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
          Real.sqrt ((3 * n - k : ℕ) : ℝ) := by
  unfold aoError
  simp only [hn, hk1, hk2, and_self, ↓reduceIte]

theorem aoError_nonneg (n k : ℕ) : 0 ≤ aoError n k := by
  unfold aoError
  split_ifs with h
  · have hd : 0 ≤ harmonicReal (2 * n - 1) - harmonicReal (k - 1) :=
      sub_nonneg.mpr (harmonicReal_mono (by omega))
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (aoPow34_nonneg _)) (Nat.cast_nonneg _))
      (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  · exact le_rfl

theorem aoError_ge_first_term {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    (4 * aoPow34 (2 * n - k)) / ((3 * n - k : ℕ) : ℝ) ≤ aoError n k := by
  rw [aoError_eq hn hk1 hk2]
  have hd : 0 ≤ harmonicReal (2 * n - 1) - harmonicReal (k - 1) :=
    sub_nonneg.mpr (harmonicReal_mono (by omega))
  have h2 : 0 ≤ (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
      Real.sqrt ((3 * n - k : ℕ) : ℝ) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem aoError_le_of_ge36 {n k : ℕ} (hn : 36 ≤ n) : aoError n k ≤ 5 / 2 := by
  unfold aoError
  split_ifs with h
  · rcases h with ⟨_, hk1, hklt⟩
    set m := 2 * n - k
    set S := 3 * n - k
    by_cases hkn : n ≤ k
    · have hS37 : 37 ≤ S := by omega
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmS : (m : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr (by omega)
      have ht1 : (4 * aoPow34 m) / (S : ℝ) ≤ 5 / 3 := by
        rw [div_le_iff₀ hS_pos]
        have hp : aoPow34 m ≤ (5 / 12 : ℝ) * (S : ℝ) := by
          rw [aoPow34_le_iff (by positivity), mul_pow]
          have hc1 : (m : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmS 3
          have hc2 : (1 : ℝ) ≤ (5 / 12 : ℝ) ^ 4 * (S : ℝ) := by
            have : (37 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS37; linarith
          have hm1 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
          linarith [show (S : ℝ) ^ 3 * ((5 / 12 : ℝ) ^ 4 * (S : ℝ)) =
            (5 / 12 : ℝ) ^ 4 * (S : ℝ) ^ 4 by ring, mul_one ((m : ℝ) ^ 3)]
        linarith
      have hdiv_h : harmonicReal (2 * n - 1) - harmonicReal (k - 1) ≤ 1 := by
        have hb := aoHarmonic_sub_le_div (a := k) (b := 2 * n - 1) (by omega) (by omega)
        rw [show 2 * n - 1 + 1 - k = m by omega] at hb
        refine hb.trans ((div_le_one (Nat.cast_pos.mpr hk1)).mpr ?_)
        exact Nat.cast_le.mpr (by omega : m ≤ k)
      have hsq6 : (6 : ℝ) ≤ Real.sqrt (S : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 36 ≤ S by omega))
      have ht2 : (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
          Real.sqrt (S : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hS_pos)]
        linarith
      linarith
    · have hS73 : 73 ≤ S := by omega
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm23 : 3 * (m : ℝ) ≤ 2 * (S : ℝ) := by
        have : 3 * m ≤ 2 * S := by omega
        exact_mod_cast this
      have ht1 : (4 * aoPow34 m) / (S : ℝ) ≤ 21 / 20 := by
        rw [div_le_iff₀ hS_pos]
        have hp : aoPow34 m ≤ (21 / 80 : ℝ) * (S : ℝ) := by
          rw [aoPow34_le_iff (by positivity), mul_pow]
          have hc1 : (m : ℝ) ^ 3 ≤ (8 / 27 : ℝ) * (S : ℝ) ^ 3 := by
            have h3 := pow_le_pow_left₀ (by positivity) hm23 3
            linarith [show (3 * (m : ℝ)) ^ 3 = 27 * (m : ℝ) ^ 3 by ring,
              show (2 * (S : ℝ)) ^ 3 = 8 * (S : ℝ) ^ 3 by ring]
          have hc2 : (8 / 27 : ℝ) * (S : ℝ) ^ 3 ≤ (21 / 80 : ℝ) ^ 4 * (S : ℝ) ^ 4 := by
            have h73 : (73 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS73
            have h4 : (8 / 27 : ℝ) ≤ (21 / 80 : ℝ) ^ 4 * (S : ℝ) := by linarith
            have hm := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (S : ℝ) ^ 3 by positivity)
            linarith [show ((21 / 80 : ℝ) ^ 4 * (S : ℝ)) * (S : ℝ) ^ 3 =
              (21 / 80 : ℝ) ^ 4 * (S : ℝ) ^ 4 by ring]
          exact hc1.trans hc2
        linarith
      have hh63 : harmonicReal 63 ≤ 49 / 20 + 6 / 7 + 12 / 13 + 39 / 25 := by
        have d1 := aoHarmonic_sub_le_div (a := 7) (b := 12) (by omega) (by omega)
        have d2 := aoHarmonic_sub_le_div (a := 13) (b := 24) (by omega) (by omega)
        have d3 := aoHarmonic_sub_le_div (a := 25) (b := 63) (by omega) (by omega)
        norm_num at d1 d2 d3
        linarith [harmonicReal_six, d1, d2, d3]
      have hanti := harmonicReal_div_sqrt_succ_anti (m := 63) (N := 2 * n - 1)
        (by omega) (by omega)
      have hsq_le : Real.sqrt (((2 * n - 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt (S : ℝ) :=
        Real.sqrt_le_sqrt (by
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
          exact_mod_cast (show 2 * n ≤ S by omega))
      have ht2 : (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
          Real.sqrt (S : ℝ) ≤ 29 / 20 := by
        have hle_hn : harmonicReal (2 * n - 1) - harmonicReal (k - 1) ≤
            harmonicReal (2 * n - 1) :=
          sub_le_self _ (harmonicReal_nonneg _)
        have hstep1 : (2 * (harmonicReal (2 * n - 1) - harmonicReal (k - 1))) /
            Real.sqrt (S : ℝ) ≤
            2 * (harmonicReal (2 * n - 1) / Real.sqrt (((2 * n - 1 : ℕ) : ℝ) + 1)) := by
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact (div_le_div_of_nonneg_right hle_hn (Real.sqrt_nonneg _)).trans
            (div_le_div_of_nonneg_left (harmonicReal_nonneg _)
              (Real.sqrt_pos.mpr (by positivity)) hsq_le)
        have hsq64 : Real.sqrt (((63 : ℕ) : ℝ) + 1) = 8 := by
          rw [show ((63 : ℕ) : ℝ) + 1 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq64] at hanti
        linarith
      linarith
  · norm_num

theorem tendsto_aoError_one_zero :
    Tendsto (fun n : ℕ ↦ aoError n 1) atTop (𝓝 0) := by
  have hinv_q : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hsq1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨max 0 (b ^ 2), fun x hx ↦ by
          rcases le_or_gt b 0 with hb | hb
          · exact hb.trans (Real.sqrt_nonneg x)
          · rw [← Real.sqrt_sq hb.le]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)⟩
    have hcomp := (hsq1.comp hsq1).comp tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp hcomp).congr fun n ↦ by simp [one_div]
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hinv_q.const_mul (12 : ℝ))
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (aoError_nonneg n 1), aoError_eq (by omega) le_rfl (by omega),
    Nat.sub_self, harmonicReal_zero, sub_zero]
  set S := 3 * n - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_ge_2n : (2 * (n : ℝ)) ≤ (S : ℝ) := by
    exact_mod_cast (show 2 * n ≤ S by omega)
  have hS_ge_n : (n : ℝ) ≤ (S : ℝ) := by linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hm_le_S : ((2 * n - 1 : ℕ) : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr (by omega)
  have ht1 : (4 * aoPow34 (2 * n - 1)) / (S : ℝ) ≤
      4 * (1 / Real.sqrt (Real.sqrt (n : ℝ))) := by
    rw [div_le_iff₀ hS_pos]
    have hp : aoPow34 (2 * n - 1) ≤
        (S : ℝ) / Real.sqrt (Real.sqrt (S : ℝ)) := by
      unfold aoPow34
      have h1 : Real.sqrt ((2 * n - 1 : ℕ) : ℝ) ≤ Real.sqrt (S : ℝ) := Real.sqrt_le_sqrt hm_le_S
      have h2 : Real.sqrt (Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) ≤
          Real.sqrt (Real.sqrt (S : ℝ)) := Real.sqrt_le_sqrt h1
      have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hqr_pos : 0 < Real.sqrt (Real.sqrt (S : ℝ)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos)
      have hid : Real.sqrt (S : ℝ) * Real.sqrt (Real.sqrt (S : ℝ)) =
          (S : ℝ) / Real.sqrt (Real.sqrt (S : ℝ)) := by
        rw [eq_div_iff hqr_pos.ne', mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _),
          Real.mul_self_sqrt hS_pos.le]
      exact hmul.trans_eq hid
    have hmono : 1 / Real.sqrt (Real.sqrt (S : ℝ)) ≤ 1 / Real.sqrt (Real.sqrt (n : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hS_ge_n))
    have hm2 := mul_le_mul_of_nonneg_right hmono hS_pos.le
    linarith [show (4 : ℝ) * ((S : ℝ) / Real.sqrt (Real.sqrt (S : ℝ))) =
        4 * ((1 / Real.sqrt (Real.sqrt (S : ℝ))) * (S : ℝ)) by ring,
      show 4 * (1 / Real.sqrt (Real.sqrt (n : ℝ))) * (S : ℝ) =
        4 * ((1 / Real.sqrt (Real.sqrt (n : ℝ))) * (S : ℝ)) by ring]
  have ht2 : (2 * harmonicReal (2 * n - 1)) / Real.sqrt (S : ℝ) ≤
      8 * (1 / Real.sqrt (Real.sqrt (n : ℝ))) := by
    have hh_le : harmonicReal (2 * n - 1) ≤
        4 * Real.sqrt (Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) := by
      have hstep : ∀ r : ℕ, harmonicReal r ≤ 4 * Real.sqrt (Real.sqrt (r : ℝ)) := by
        intro r
        induction r with
        | zero => simp
        | succ j ih =>
          rw [harmonicReal_succ, Nat.cast_add, Nat.cast_one]
          set a := Real.sqrt (Real.sqrt ((j : ℝ) + 1))
          set b := Real.sqrt (Real.sqrt (j : ℝ))
          have ha0 : 0 ≤ a := Real.sqrt_nonneg _
          have hb0 : 0 ≤ b := Real.sqrt_nonneg _
          have hab : b ≤ a :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
          have ha4 : a ^ 4 = (j : ℝ) + 1 := by
            dsimp [a]
            have h1 := Real.sq_sqrt (Real.sqrt_nonneg ((j : ℝ) + 1))
            have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
            calc
              Real.sqrt (Real.sqrt ((j : ℝ) + 1)) ^ 4
                = (Real.sqrt (Real.sqrt ((j : ℝ) + 1)) ^ 2) ^ 2 := by ring
              _ = Real.sqrt ((j : ℝ) + 1) ^ 2 := by rw [h1]
              _ = (j : ℝ) + 1 := h2
          have hb4 : b ^ 4 = (j : ℝ) := by
            dsimp [b]
            have h1 := Real.sq_sqrt (Real.sqrt_nonneg (j : ℝ))
            have h2 := Real.sq_sqrt (Nat.cast_nonneg j)
            calc
              Real.sqrt (Real.sqrt (j : ℝ)) ^ 4
                = (Real.sqrt (Real.sqrt (j : ℝ)) ^ 2) ^ 2 := by ring
              _ = Real.sqrt (j : ℝ) ^ 2 := by rw [h1]
              _ = (j : ℝ) := h2
          have ha1 : 1 ≤ a := by
            have h1 : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
              calc
                (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt ((j : ℝ) + 1) :=
                  Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) j])
            calc
              (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ a := Real.sqrt_le_sqrt h1
          have ha3 : a ^ 3 ≤ (j : ℝ) + 1 := by nlinarith
          have hprod : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 * a ^ 3 := by
            have := mul_le_mul (show a + b ≤ 2 * a by linarith)
              (show a ^ 2 + b ^ 2 ≤ 2 * a ^ 2 by nlinarith) (by positivity) (by positivity)
            linarith
          have hinv : 1 / ((j : ℝ) + 1) ≤ 4 * (a - b) := by
            rw [div_le_iff₀ (by positivity)]
            have hm := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hab)
            have hd4 : (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) = 1 := by
              have : (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) = a ^ 4 - b ^ 4 := by ring
              linarith
            nlinarith
          linarith
      exact hstep (2 * n - 1)
    have hq_le : Real.sqrt (Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) ≤
        Real.sqrt (Real.sqrt (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hm_le_S)
    have hdiv_S :
        (2 * (4 * Real.sqrt (Real.sqrt (S : ℝ)))) / Real.sqrt (S : ℝ) =
          8 * (1 / Real.sqrt (Real.sqrt (S : ℝ))) := by
      set q := Real.sqrt (Real.sqrt (S : ℝ))
      have hqr_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos)
      have hsq_eq : Real.sqrt (S : ℝ) = q ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      change (2 * (4 * q)) / Real.sqrt (S : ℝ) = 8 * (1 / q)
      rw [hsq_eq]
      field_simp [hqr_pos.ne']
      ring
    have hmono : 1 / Real.sqrt (Real.sqrt (S : ℝ)) ≤ 1 / Real.sqrt (Real.sqrt (n : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hS_ge_n))
    calc
      (2 * harmonicReal (2 * n - 1)) / Real.sqrt (S : ℝ)
        ≤ (2 * (4 * Real.sqrt (Real.sqrt (S : ℝ)))) / Real.sqrt (S : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = 8 * (1 / Real.sqrt (Real.sqrt (S : ℝ))) := hdiv_S
      _ ≤ 8 * (1 / Real.sqrt (Real.sqrt (n : ℝ))) := by linarith
  linarith

/-! ### Elementary decompositions of `g₁` and `g₂` -/

private lemma aoWeight₂_le_split {n k : ℕ} (hn : 2 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ 2 * n) :
    aoWeight₂ n k ≤
      (k : ℝ) / (2 * ((3 * n - k : ℕ) : ℝ)) +
        3 / (8 * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  have hS_pos : (0 : ℝ) < ((3 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [aoWeight₂_eq hn hk3 hk2]
  have h16 : 16 * (n : ℝ) * ((n : ℝ) - 1) ≤ (4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) := by
    nlinarith
  have hstep :
      (2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) /
          ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) ≤
        ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) /
          (8 * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
    rw [div_le_div_iff₀
      (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hS_pos) (by linarith))
      (mul_pos (by positivity) (by linarith))]
    have hm := mul_le_mul_of_nonneg_right h16
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 * (k : ℝ) - 1 by linarith)
        (show (0 : ℝ) ≤ 2 * (k : ℝ) - 3 by linarith))
        (mul_nonneg hS_pos.le (show (0 : ℝ) ≤ (k : ℝ) - 2 by linarith)))
    linarith [show (16 * (n : ℝ) * ((n : ℝ) - 1)) *
        (((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) * (((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2))) =
      (2 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) *
        (8 * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) by ring,
      show ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3)) *
        (((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) * (((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2))) =
      ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) *
        ((4 * (n : ℝ) - 1) * (4 * (n : ℝ) - 3) * ((3 * n - k : ℕ) : ℝ) * ((k : ℝ) - 2)) by ring]
  refine hstep.trans_eq ?_
  generalize hS : ((3 * n - k : ℕ) : ℝ) = S
  generalize hu : (k : ℝ) - 2 = u
  have hS_ne : S ≠ 0 := by rw [← hS]; exact hS_pos.ne'
  have hu_ne : u ≠ 0 := by rw [← hu]; linarith
  field_simp [hS_ne, hu_ne]
  rw [← hu]; ring

/-- First auxiliary error profile `(3/4)^{2n-k} / (3n-k)` for `1 ≤ k < 2n`. -/
def aoE1 (n k : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ k ∧ k < 2 * n then aoPow34 (2 * n - k) / ((3 * n - k : ℕ) : ℝ) else 0

/-- Second auxiliary harmonic-sqrt error profile `(H_{2n-1} - H_{k-1}) / √(3n-k)`. -/
def aoE2 (n k : ℕ) : ℝ :=
  if 1 ≤ n ∧ 1 ≤ k ∧ k < 2 * n then
    (harmonicReal (2 * n - 1) - harmonicReal (k - 1)) / Real.sqrt ((3 * n - k : ℕ) : ℝ)
  else 0

private lemma aoE1_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    aoE1 n k = aoPow34 (2 * n - k) / ((3 * n - k : ℕ) : ℝ) := by
  unfold aoE1; simp only [hn, hk1, hk2, and_self, ↓reduceIte]

private lemma aoE2_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k < 2 * n) :
    aoE2 n k =
      (harmonicReal (2 * n - 1) - harmonicReal (k - 1)) / Real.sqrt ((3 * n - k : ℕ) : ℝ) := by
  unfold aoE2; simp only [hn, hk1, hk2, and_self, ↓reduceIte]

private lemma aoError_eq_four_E1_add_two_E2 (n k : ℕ) :
    aoError n k = 4 * aoE1 n k + 2 * aoE2 n k := by
  unfold aoError aoE1 aoE2
  split_ifs <;> ring

private lemma aoE1_step1_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (_hk2 : k ≤ 2 * n - 1) :
    aoE1 n (k + 1) = aoPow34 (2 * n - k - 1) / ((3 * n - k - 1 : ℕ) : ℝ) := by
  by_cases hlt : k + 1 < 2 * n
  · rw [aoE1_eq hn (by omega) hlt,
      show 2 * n - (k + 1) = 2 * n - k - 1 by omega,
      show 3 * n - (k + 1) = 3 * n - k - 1 by omega]
  · unfold aoE1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hlt,
      show 2 * n - k - 1 = 0 by omega, aoPow34_zero, zero_div]

private lemma aoE2_step1_eq {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    aoE2 n (k + 1) =
      (harmonicReal (2 * n - 1) - harmonicReal k) / Real.sqrt ((3 * n - k - 1 : ℕ) : ℝ) := by
  by_cases hlt : k + 1 < 2 * n
  · rw [aoE2_eq hn (by omega) hlt, Nat.add_sub_cancel,
      show 3 * n - (k + 1) = 3 * n - k - 1 by omega]
  · have htop : k = 2 * n - 1 := by omega
    unfold aoE2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hlt, htop, sub_self, zero_div]

theorem aoG1_Sk_ge_le2 {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hle2 : k ≤ 2) :
    0 ≤ 4 * (aoE1 n k - aoWeight₁ n k * aoE1 n (k + 1) - aoWeight₂ n k * aoE1 (n - 1) (k - 2)) *
      ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  have hk2 : k ≤ 2 * n - 1 := by omega
  rw [aoWeight₂_of_lt (by omega), zero_mul, sub_zero,
    aoE1_step1_eq (by omega) hk1 hk2, aoWeight₁_eq (by omega) hk1 hk2,
    aoE1_eq (by omega) hk1 (by omega)]
  set m := 2 * n - k
  set S := 3 * n - k
  have hm1 : 1 ≤ m := by omega
  have hS2 : 2 ≤ S := by omega
  have hpred := aoPow34_pred_le hm1
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hle_step :
      (3 * (m : ℝ)) / (2 * (S : ℝ)) * (aoPow34 (m - 1) / ((S - 1 : ℕ) : ℝ)) ≤
        aoPow34 m / (S : ℝ) := by
    have h1 : aoPow34 (m - 1) / ((S - 1 : ℕ) : ℝ) ≤
        (aoPow34 m * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ)))) / ((S - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hpred hS1_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (3 * (m : ℝ)) / (2 * (S : ℝ)) by
      positivity)
    refine h2.trans ?_
    have hrat :
        (3 * (m : ℝ)) / (2 * (S : ℝ)) *
            ((aoPow34 m * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ)))) / ((S - 1 : ℕ) : ℝ)) =
          (aoPow34 m / (S : ℝ)) * ((3 * (4 * (m : ℝ) - 3)) / (8 * ((S - 1 : ℕ) : ℝ))) := by
      field_simp [hS_pos.ne', hS1_pos.ne', hm_pos.ne']
      ring
    rw [hrat]
    refine mul_le_of_le_one_right (div_nonneg (aoPow34_nonneg m) hS_pos.le) ?_
    rw [div_le_one (by positivity)]
    have hnat : 3 * (4 * m - 3) ≤ 8 * (S - 1) := by omega
    have hcast := Nat.cast_le (α := ℝ).mpr hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 4 * m), Nat.cast_mul] at hcast
    push_cast at hcast
    linarith only [hcast]
  exact mul_nonneg (mul_nonneg (by linarith only [hle_step]) hS_pos.le) (Nat.cast_nonneg k)

theorem aoG1_Sk_ge_ge3 {n k : ℕ} (hn : 2 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    (aoPow34 (2 * n - k) * (k : ℝ) * ((k : ℝ) - 5)) /
        (2 * ((3 * n - k - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) ≤
      4 * (aoE1 n k - aoWeight₁ n k * aoE1 n (k + 1) - aoWeight₂ n k * aoE1 (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoE1_step1_eq (by omega) (by omega) hk2, aoWeight₁_eq (by omega) (by omega) hk2]
  have he10 : aoE1 n k = aoPow34 (2 * n - k) / ((3 * n - k : ℕ) : ℝ) :=
    aoE1_eq (by omega) (by omega) (by omega)
  have he12 : aoE1 (n - 1) (k - 2) = aoPow34 (2 * n - k) / ((3 * n - k - 1 : ℕ) : ℝ) := by
    rw [aoE1_eq (by omega) (by omega) (by omega),
      show 2 * (n - 1) - (k - 2) = 2 * n - k by omega,
      show 3 * (n - 1) - (k - 2) = 3 * n - k - 1 by omega]
  rw [he10, he12]
  set m := 2 * n - k
  set S := 3 * n - k
  have hm1 : 1 ≤ m := by omega
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  have hpred := aoPow34_pred_le hm1
  have hw2 := aoWeight₂_le_split hn hk3 (by omega)
  have hb1 :
      ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (aoPow34 (m - 1) / ((S - 1 : ℕ) : ℝ)) ≤
        ((3 * (4 * (m : ℝ) - 3)) / (8 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))) * aoPow34 m := by
    have hdiv := div_le_div_of_nonneg_right hpred hS1_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (show (0 : ℝ) ≤ (3 * (m : ℝ)) / (2 * (S : ℝ)) by positivity)
    refine hmul.trans_eq ?_
    field_simp [hS_pos.ne', hS1_pos.ne', hm_pos.ne']
    ring
  have hb2 :
      aoWeight₂ n k * (aoPow34 m / ((S - 1 : ℕ) : ℝ)) ≤
        (((k : ℝ) / (2 * (S : ℝ)) + 3 / (8 * (S : ℝ) * ((k : ℝ) - 2))) /
          ((S - 1 : ℕ) : ℝ)) * aoPow34 m := by
    have hm := mul_le_mul_of_nonneg_right hw2
      (div_nonneg (aoPow34_nonneg m) hS1_pos.le)
    refine hm.trans_eq ?_
    ring
  have hmiracle :
      8 * ((S - 1 : ℕ) : ℝ) - 3 * (4 * (m : ℝ) - 3) - 4 * (k : ℝ) = 1 := by
    have hcS : ((S - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - (k : ℝ) - 1 := by
      dsimp [S]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; ring
    have hcm : (m : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcS, hcm]; ring
  have hcomb :
      (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) / (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) =
        4 * (aoPow34 m / (S : ℝ) -
          ((3 * (4 * (m : ℝ) - 3)) / (8 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))) * aoPow34 m -
          (((k : ℝ) / (2 * (S : ℝ)) + 3 / (8 * (S : ℝ) * ((k : ℝ) - 2))) /
            ((S - 1 : ℕ) : ℝ)) * aoPow34 m) * (S : ℝ) * (k : ℝ) := by
    generalize hu : (k : ℝ) - 2 = u
    have hu_ne : u ≠ 0 := by rw [← hu]; linarith
    have hku : (k : ℝ) = u + 2 := by rw [← hu]; ring
    have hku5 : (k : ℝ) - 5 = u - 3 := by rw [← hu]; ring
    rw [hku5, hku]
    field_simp [hS_pos.ne', hS1_pos.ne', hu_ne]
    have hm_id : 8 * ((S - 1 : ℕ) : ℝ) - 3 * (4 * (m : ℝ) - 3) - 4 * (u + 2) = 1 := by
      rwa [← hku]
    have hmir8 : 3 * (4 * (m : ℝ) - 3) = 8 * ((S - 1 : ℕ) : ℝ) - 4 * (u + 2) - 1 := by
      linarith only [hm_id]
    rw [hmir8]; ring
  rw [hcomb]
  have hdiff :
      aoPow34 m / (S : ℝ) -
          ((3 * (4 * (m : ℝ) - 3)) / (8 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))) * aoPow34 m -
          (((k : ℝ) / (2 * (S : ℝ)) + 3 / (8 * (S : ℝ) * ((k : ℝ) - 2))) /
            ((S - 1 : ℕ) : ℝ)) * aoPow34 m ≤
        aoPow34 m / (S : ℝ) -
          ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (aoPow34 (m - 1) / ((S - 1 : ℕ) : ℝ)) -
          aoWeight₂ n k * (aoPow34 m / ((S - 1 : ℕ) : ℝ)) := by
    linarith only [hb1, hb2]
  have hmS := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 4))
    (mul_nonneg hS_pos.le (Nat.cast_nonneg k))
  linarith [mul_assoc (4 * (aoPow34 m / (S : ℝ) -
      ((3 * (4 * (m : ℝ) - 3)) / (8 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))) * aoPow34 m -
      (((k : ℝ) / (2 * (S : ℝ)) + 3 / (8 * (S : ℝ) * ((k : ℝ) - 2))) /
        ((S - 1 : ℕ) : ℝ)) * aoPow34 m)) (S : ℝ) (k : ℝ),
    mul_assoc (4 * (aoPow34 m / (S : ℝ) -
      ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (aoPow34 (m - 1) / ((S - 1 : ℕ) : ℝ)) -
      aoWeight₂ n k * (aoPow34 m / ((S - 1 : ℕ) : ℝ)))) (S : ℝ) (k : ℝ)]

theorem aoG1_Sk_ge_top1 {n : ℕ} (hn : 36 ≤ n) :
    3 ≤ 4 * (aoE1 n (2 * n - 1) - aoWeight₁ n (2 * n - 1) * aoE1 n (2 * n) -
      aoWeight₂ n (2 * n - 1) * aoE1 (n - 1) (2 * n - 3)) *
        ((n + 1 : ℕ) : ℝ) * ((2 * n - 1 : ℕ) : ℝ) := by
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have he1_top : aoE1 n (2 * n) = 0 := by unfold aoE1; simp
  have he10 : aoE1 n (2 * n - 1) = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [aoE1_eq (by omega) (by omega) (by omega),
      show 2 * n - (2 * n - 1) = 1 by omega, aoPow34_one,
      show 3 * n - (2 * n - 1) = n + 1 by omega]
  have he12 : aoE1 (n - 1) (2 * n - 3) = 1 / (n : ℝ) := by
    rw [aoE1_eq (by omega) (by omega) (by omega),
      show 2 * (n - 1) - (2 * n - 3) = 1 by omega, aoPow34_one,
      show 3 * (n - 1) - (2 * n - 3) = n by omega]
  rw [he1_top, mul_zero, sub_zero, he10, he12]
  have hw2 := aoWeight₂_le_split (n := n) (k := 2 * n - 1) (by omega) (by omega) (by omega)
  rw [show 3 * n - (2 * n - 1) = n + 1 by omega] at hw2
  set k := 2 * n - 1
  have hk_ge : (71 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 71 ≤ k by omega)
  have hc_k : (k : ℝ) = 2 * (n : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 := mul_le_mul_of_nonneg_right hw2 (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
  have hm2 := mul_le_mul_of_nonneg_right
    (show 4 * (1 / ((n + 1 : ℕ) : ℝ) -
        ((k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) + 3 / (8 * ((n + 1 : ℕ) : ℝ) * ((k : ℝ) - 2))) *
          (1 / (n : ℝ))) ≤
      4 * (1 / ((n + 1 : ℕ) : ℝ) - aoWeight₂ n k * (1 / (n : ℝ))) by linarith only [hm1])
    (mul_nonneg hn1_pos.le (Nat.cast_nonneg k))
  refine le_trans ?_ (hm2.trans_eq (by ring))
  have hsimp :
      4 * (1 / ((n + 1 : ℕ) : ℝ) -
        ((k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) + 3 / (8 * ((n + 1 : ℕ) : ℝ) * ((k : ℝ) - 2))) *
          (1 / (n : ℝ))) * (((n + 1 : ℕ) : ℝ) * (k : ℝ)) =
        (2 * (k : ℝ) * (2 * (n : ℝ) - (k : ℝ))) / (n : ℝ) -
          (3 * (k : ℝ)) / (2 * (n : ℝ) * ((k : ℝ) - 2)) := by
    generalize hu : (k : ℝ) - 2 = u
    have hu_ne : u ≠ 0 := by rw [← hu]; linarith
    field_simp [hn_pos.ne', hn1_pos.ne', hu_ne]
    ring
  rw [hsimp, show 2 * (n : ℝ) - (k : ℝ) = 1 by linarith [hc_k], mul_one]
  have hb_a : (71 / 18 : ℝ) ≤ (2 * (k : ℝ)) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith [hc_k]
  have hb_b : (3 * (k : ℝ)) / (2 * (n : ℝ) * ((k : ℝ) - 2)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
    nlinarith [hc_k]
  linarith

theorem aoG2_Sk_ge_le2 {n k : ℕ} (hn : 36 ≤ n) (hk1 : 1 ≤ k) (hle2 : k ≤ 2) :
    16 ≤ 2 * (aoE2 n k - aoWeight₁ n k * aoE2 n (k + 1) - aoWeight₂ n k * aoE2 (n - 1) (k - 2)) *
      ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  have hk2 : k ≤ 2 * n - 1 := by omega
  rw [aoWeight₂_of_lt (by omega), zero_mul, sub_zero,
    aoE2_step1_eq (by omega) hk1 hk2, aoWeight₁_eq (by omega) hk1 hk2,
    aoE2_eq (by omega) hk1 (by omega)]
  set D := harmonicReal (2 * n - 1) - harmonicReal (k - 1)
  set m := 2 * n - k
  set S := 3 * n - k
  have hhk : harmonicReal (2 * n - 1) - harmonicReal k = D - 1 / (k : ℝ) := by
    dsimp [D]
    have hks : harmonicReal k = harmonicReal (k - 1) + 1 / (k : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [harmonicReal_succ, Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    linarith
  rw [hhk]
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (harmonicReal_mono (by omega))
  have hD_le : D ≤ (m : ℝ) / (k : ℝ) := by
    have hb := aoHarmonic_sub_le_div (a := k) (b := 2 * n - 1) hk1 (by omega)
    rwa [show 2 * n - 1 + 1 - k = m by omega] at hb
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hinv_le := inv_sqrt_pred_le (S := S) (by omega)
  have hinv_ge : 1 / Real.sqrt (S : ℝ) ≤ 1 / Real.sqrt ((S - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hS1_pos)
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
  have hsplit :
      (D - 1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤
        D * ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ))) -
          (1 / (k : ℝ)) * (1 / Real.sqrt (S : ℝ)) := by
    rw [sub_div, div_eq_mul_one_div D, div_eq_mul_one_div (1 / (k : ℝ))]
    have hm1 := mul_le_mul_of_nonneg_left hinv_le hD_nn
    have hm2 := mul_le_mul_of_nonneg_left hinv_ge (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    linarith only [hm1, hm2]
  have hmul_w1 := mul_le_mul_of_nonneg_left hsplit
    (show (0 : ℝ) ≤ (3 * (m : ℝ)) / (2 * (S : ℝ)) by positivity)
  have hw1_coeff :
      -(1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))) ≤
        1 - ((3 * (m : ℝ)) / (2 * (S : ℝ))) * ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ))) := by
    have hcS : ((S - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - (k : ℝ) - 1 := by
      dsimp [S]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; ring
    have hcS0 : (S : ℝ) = 3 * (n : ℝ) - (k : ℝ) := by
      dsimp [S]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcm : (m : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden_pos : 0 < 4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ) := by positivity
    rw [← neg_div, le_sub_iff_add_le,
      show ((3 * (m : ℝ)) / (2 * (S : ℝ))) * ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ))) =
        (3 * (m : ℝ) * (2 * (S : ℝ) - 1)) / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ)) by ring,
      ← add_div, div_le_one hden_pos]
    rw [hcS, hcS0, hcm]
    have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hpoly :
        4 * (3 * (n : ℝ) - (k : ℝ)) * (3 * (n : ℝ) - (k : ℝ) - 1) -
          3 * (2 * (n : ℝ) - (k : ℝ)) * (2 * (3 * (n : ℝ) - (k : ℝ)) - 1) =
        6 * (n : ℝ) * ((k : ℝ) - 1) - 2 * (k : ℝ) ^ 2 + (k : ℝ) := by ring
    rcases eq_or_lt_of_le hk1 with rfl | hk_eq2
    · simp only [Nat.cast_one] at hpoly ⊢; linarith
    · have hk2_eq : k = 2 := by omega
      subst hk2_eq; simp only [Nat.cast_ofNat] at hpoly ⊢; linarith
  have hbase :
      ((m : ℝ) / Real.sqrt (S : ℝ)) * (3 - 1 / (2 * ((S - 1 : ℕ) : ℝ))) ≤
        2 * (D / Real.sqrt (S : ℝ) -
          ((3 * (m : ℝ)) / (2 * (S : ℝ))) *
            ((D - 1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ))) * (S : ℝ) * (k : ℝ) := by
    have hstep1 :
        (D * (-(1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ)))) +
          ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) / Real.sqrt (S : ℝ) ≤
          D / Real.sqrt (S : ℝ) -
            ((3 * (m : ℝ)) / (2 * (S : ℝ))) *
              ((D - 1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ)) := by
      have hm_c := mul_le_mul_of_nonneg_left hw1_coeff hD_nn
      have hdiv_c := div_le_div_of_nonneg_right hm_c (Real.sqrt_nonneg (S : ℝ))
      have hrew :
          D / Real.sqrt (S : ℝ) -
            ((3 * (m : ℝ)) / (2 * (S : ℝ))) *
              (D * ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ))) -
                (1 / (k : ℝ)) * (1 / Real.sqrt (S : ℝ))) =
          (D * (1 - ((3 * (m : ℝ)) / (2 * (S : ℝ))) *
            ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ)))) +
            ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) / Real.sqrt (S : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hS_pos).ne']
        ring
      linarith [hmul_w1, hrew, add_div (D * (-(1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ)))))
        (((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) (Real.sqrt (S : ℝ)),
        add_div (D * (1 - ((3 * (m : ℝ)) / (2 * (S : ℝ))) *
          ((2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ)))))
        (((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) (Real.sqrt (S : ℝ))]
    have hstep2 :
        (((m : ℝ) / (k : ℝ)) * (-(1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ)))) +
          ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) / Real.sqrt (S : ℝ) ≤
        (D * (-(1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ)))) +
          ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ))) / Real.sqrt (S : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hm := mul_le_mul_of_nonpos_right hD_le
        (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (4 * (S : ℝ) * ((S - 1 : ℕ) : ℝ))))
      linarith only [hm]
    have hm_all := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hstep2.trans hstep1) zero_le_two)
      (mul_nonneg hS_pos.le hk_pos.le)
    refine le_trans ?_ (hm_all.trans_eq (by ring))
    apply le_of_eq
    field_simp [hS_pos.ne', hS1_pos.ne', hk_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
    ring
  refine le_trans ?_ hbase
  have h1 : (29 / 10 : ℝ) ≤ 3 - 1 / (2 * ((S - 1 : ℕ) : ℝ)) := by
    have : (105 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have hinv : 1 / (2 * ((S - 1 : ℕ) : ℝ)) ≤ 1 / 210 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h2 : (6 : ℝ) ≤ (m : ℝ) / Real.sqrt (S : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hS_pos)]
    have hsq : (6 * Real.sqrt (S : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_pos.le]
      have hm_ge : 2 * (n : ℝ) - 2 ≤ (m : ℝ) := by
        have hc : ((2 * n - 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; linarith
      have hS_le : (S : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show S ≤ 3 * n by omega)
      have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      nlinarith
    exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.cast_nonneg m) hsq
  have hm := mul_le_mul h2 h1 (by norm_num) (by positivity)
  linarith

theorem aoG2_Sk_ge_ge3 {n k : ℕ} (hn : 36 ≤ n) (hk3 : 3 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    ((2 * n - k : ℕ) : ℝ) / Real.sqrt ((3 * n - k : ℕ) : ℝ) *
      (3 - (((3 * n - k : ℕ) : ℝ) / ((3 * n - k - 1 : ℕ) : ℝ)) *
        (1 + 9 / (4 * (k : ℝ)) +
          ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)))) ≤
      2 * (aoE2 n k - aoWeight₁ n k * aoE2 n (k + 1) - aoWeight₂ n k * aoE2 (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  rw [aoE2_step1_eq (by omega) (by omega) hk2]
  have he20 : aoE2 n k =
      (harmonicReal (2 * n - 1) - harmonicReal (k - 1)) /
        Real.sqrt ((3 * n - k : ℕ) : ℝ) :=
    aoE2_eq (by omega) (by omega) (by omega)
  have he22 : aoE2 (n - 1) (k - 2) =
      (harmonicReal (2 * n - 3) - harmonicReal (k - 3)) /
        Real.sqrt ((3 * n - k - 1 : ℕ) : ℝ) := by
    rw [aoE2_eq (by omega) (by omega) (by omega),
      show 2 * (n - 1) - 1 = 2 * n - 3 by omega,
      show k - 2 - 1 = k - 3 by omega,
      show 3 * (n - 1) - (k - 2) = 3 * n - k - 1 by omega]
  rw [he20, he22]
  set D := harmonicReal (2 * n - 1) - harmonicReal (k - 1)
  set m := 2 * n - k
  set S := 3 * n - k
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hD_nn : 0 ≤ D := sub_nonneg.mpr (harmonicReal_mono (by omega))
  have hD_le : D ≤ (m : ℝ) / (k : ℝ) := by
    have hb := aoHarmonic_sub_le_div (a := k) (b := 2 * n - 1) (by omega) (by omega)
    rwa [show 2 * n - 1 + 1 - k = m by omega] at hb
  have hhk : harmonicReal (2 * n - 1) - harmonicReal k = D - 1 / (k : ℝ) := by
    dsimp [D]
    have hks : harmonicReal k = harmonicReal (k - 1) + 1 / (k : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [harmonicReal_succ, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    linarith
  have hh_prev :
      harmonicReal (2 * n - 3) - harmonicReal (k - 3) ≤
        D + (m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) := by
    have hn_step : harmonicReal (2 * n - 1) =
        harmonicReal (2 * n - 3) + 1 / (2 * (n : ℝ) - 2) + 1 / (2 * (n : ℝ) - 1) := by
      have h1 : harmonicReal (2 * n - 1) =
          harmonicReal (2 * n - 2) + 1 / (2 * (n : ℝ) - 1) := by
        conv_lhs => rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega]
        rw [harmonicReal_succ]
        have hc : ((2 * n - 2 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
      have h2 : harmonicReal (2 * n - 2) =
          harmonicReal (2 * n - 3) + 1 / (2 * (n : ℝ) - 2) := by
        conv_lhs => rw [show 2 * n - 2 = (2 * n - 3) + 1 by omega]
        rw [harmonicReal_succ]
        have hc : ((2 * n - 3 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
      linarith
    have hk_step : harmonicReal (k - 1) =
        harmonicReal (k - 3) + 1 / ((k : ℝ) - 2) + 1 / ((k : ℝ) - 1) := by
      have h1 : harmonicReal (k - 1) = harmonicReal (k - 2) + 1 / ((k : ℝ) - 1) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
        rw [harmonicReal_succ]
        have hc : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
      have h2 : harmonicReal (k - 2) = harmonicReal (k - 3) + 1 / ((k : ℝ) - 2) := by
        conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega]
        rw [harmonicReal_succ]
        have hc : ((k - 3 : ℕ) : ℝ) + 1 = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hc]
      linarith
    have hcm : (m : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hd1 : 1 / ((k : ℝ) - 2) - 1 / (2 * (n : ℝ) - 2) =
        (m : ℝ) / (((k : ℝ) - 2) * (2 * ((n : ℝ) - 1))) := by
      generalize hu : (k : ℝ) - 2 = u
      generalize hv : (n : ℝ) - 1 = v
      have hu_ne : u ≠ 0 := by rw [← hu]; linarith
      have hv_ne : v ≠ 0 := by rw [← hv]; linarith
      have h2v : 2 * (n : ℝ) - 2 = 2 * v := by rw [← hv]; ring
      rw [h2v]
      field_simp [hu_ne, hv_ne]
      rw [← hu, ← hv, hcm]; ring
    have hd2 : 1 / ((k : ℝ) - 1) - 1 / (2 * (n : ℝ) - 1) ≤
        (m : ℝ) / (((k : ℝ) - 2) * (2 * ((n : ℝ) - 1))) := by
      have heq : 1 / ((k : ℝ) - 1) - 1 / (2 * (n : ℝ) - 1) =
          (m : ℝ) / (((k : ℝ) - 1) * (2 * (n : ℝ) - 1)) := by
        generalize hu : (k : ℝ) - 1 = u
        generalize hv : 2 * (n : ℝ) - 1 = v
        have hu_ne : u ≠ 0 := by rw [← hu]; linarith
        have hv_ne : v ≠ 0 := by rw [← hv]; linarith
        field_simp [hu_ne, hv_ne]
        rw [← hu, ← hv, hcm]; ring
      rw [heq]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg m)
        (mul_pos (by linarith) (by linarith)) ?_
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hhalf_sum :
        (m : ℝ) / (((k : ℝ) - 2) * (2 * ((n : ℝ) - 1))) +
          (m : ℝ) / (((k : ℝ) - 2) * (2 * ((n : ℝ) - 1))) =
        (m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) := by
      generalize hu : (k : ℝ) - 2 = u
      generalize hv : (n : ℝ) - 1 = v
      have hu_ne : u ≠ 0 := by rw [← hu]; linarith
      have hv_ne : v ≠ 0 := by rw [← hv]; linarith
      field_simp [hu_ne, hv_ne]; ring
    dsimp [D]
    linarith
  rw [hhk]
  have hinv_le := inv_sqrt_pred_le (S := S) (by omega)
  have hinv_s : 1 / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤
      (S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ)) := by
    refine hinv_le.trans ?_
    rw [div_le_div_iff₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hS_pos))
      (mul_pos hS1_pos (Real.sqrt_pos.mpr hS_pos))]
    nlinarith [Real.sqrt_nonneg (S : ℝ)]
  have hinv_ge : 1 / Real.sqrt (S : ℝ) ≤ 1 / Real.sqrt ((S - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hS1_pos)
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
  have hw_sum := aoWeight_sum_sub_one_le_pos (n := n) (k := k) (by omega) (by omega) hk2
  have hw2_kp1 : aoWeight₂ n k ≤ ((k : ℝ) + 1) / (2 * (S : ℝ)) := by
    refine (aoWeight₂_le_split (by omega) hk3 (by omega)).trans ?_
    have h3 : 3 / (8 * (S : ℝ) * ((k : ℝ) - 2)) ≤ 1 / (2 * (S : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
      nlinarith
    linarith [add_div (k : ℝ) (1 : ℝ) (2 * (S : ℝ))]
  have hw1_eq := aoWeight₁_eq (n := n) (k := k) (by omega) (by omega) hk2
  set pS := (2 * (S : ℝ) - 1) / (2 * ((S - 1 : ℕ) : ℝ))
  have hpS_nn : 0 ≤ pS :=
    div_nonneg (by have : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr (by omega); linarith)
      (by positivity)
  have hterm1 :
      aoWeight₁ n k * ((D - 1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ)) ≤
        aoWeight₁ n k * ((D * pS) / Real.sqrt (S : ℝ)) -
          ((3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ))) / Real.sqrt (S : ℝ) := by
    rw [sub_div, mul_sub]
    have hd_le : D / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤ (D * pS) / Real.sqrt (S : ℝ) := by
      rw [div_eq_mul_one_div D]
      refine (mul_le_mul_of_nonneg_left hinv_le hD_nn).trans_eq ?_
      dsimp [pS]; field_simp [hS1_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
    have hm1 := mul_le_mul_of_nonneg_left hd_le (aoWeight₁_nonneg n k)
    have hm2 :
        ((3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ))) / Real.sqrt (S : ℝ) ≤
          aoWeight₁ n k * ((1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ)) := by
      rw [hw1_eq, div_eq_mul_one_div (1 / (k : ℝ))]
      have hm := mul_le_mul_of_nonneg_left hinv_ge
        (show (0 : ℝ) ≤ ((3 * (m : ℝ)) / (2 * (S : ℝ))) * (1 / (k : ℝ)) by positivity)
      refine (le_of_eq ?_).trans (hm.trans_eq (by ring))
      field_simp [hS_pos.ne', hk_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
    linarith only [hm1, hm2]
  have hterm2 :
      aoWeight₂ n k * ((harmonicReal (2 * n - 3) - harmonicReal (k - 3)) /
          Real.sqrt ((S - 1 : ℕ) : ℝ)) ≤
        aoWeight₂ n k * ((D * pS) / Real.sqrt (S : ℝ)) +
          (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
            ((S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ))) := by
    have h1 := div_le_div_of_nonneg_right hh_prev (Real.sqrt_nonneg ((S - 1 : ℕ) : ℝ))
    rw [add_div] at h1
    have hd_le : D / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤ (D * pS) / Real.sqrt (S : ℝ) := by
      rw [div_eq_mul_one_div D]
      refine (mul_le_mul_of_nonneg_left hinv_le hD_nn).trans_eq ?_
      dsimp [pS]; field_simp [hS1_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
    have h2 :
        (harmonicReal (2 * n - 3) - harmonicReal (k - 3)) / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤
          (D * pS) / Real.sqrt (S : ℝ) +
            ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
              ((S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ))) :=
      h1.trans (add_le_add hd_le
        (by rw [div_eq_mul_one_div ((m : ℝ) / _)]
            exact mul_le_mul_of_nonneg_left hinv_s (div_nonneg (Nat.cast_nonneg m)
              (mul_nonneg (by linarith) (by linarith)))))
    have hm := mul_le_mul_of_nonneg_left h2 (aoWeight₂_nonneg n k)
    rw [mul_add] at hm
    have hm_w2 := mul_le_mul_of_nonneg_right hw2_kp1
      (show (0 : ℝ) ≤ ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
          ((S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ))) from
        mul_nonneg (div_nonneg (Nat.cast_nonneg m) (mul_nonneg (by linarith) (by linarith)))
          (div_nonneg hS_pos.le (mul_nonneg hS1_pos.le (Real.sqrt_nonneg (S : ℝ)))))
    linarith [mul_assoc (((k : ℝ) + 1) / (2 * (S : ℝ)))
      ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1)))
      ((S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ)))]
  have hcS_sub : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hw_coeff :
      -((1 + 9 / (4 * (k : ℝ))) / (2 * ((S - 1 : ℕ) : ℝ))) ≤
        1 - (aoWeight₁ n k + aoWeight₂ n k) * pS := by
    have hm := mul_le_mul_of_nonneg_right
      (show aoWeight₁ n k + aoWeight₂ n k ≤ 1 + (9 / 8 : ℝ) / ((S : ℝ) * (k : ℝ)) by
        linarith only [hw_sum]) hpS_nn
    have hid :
        (1 - (1 + (9 / 8 : ℝ) / ((S : ℝ) * (k : ℝ))) * pS) -
          (-((1 + 9 / (4 * (k : ℝ))) / (2 * ((S - 1 : ℕ) : ℝ)))) =
        9 / (16 * (S : ℝ) * (k : ℝ) * ((S - 1 : ℕ) : ℝ)) := by
      dsimp [pS]
      field_simp [hS_pos.ne', hS1_pos.ne', hk_pos.ne']
      rw [hcS_sub]; ring
    have hnn : 0 ≤ 9 / (16 * (S : ℝ) * (k : ℝ) * ((S - 1 : ℕ) : ℝ)) := by positivity
    linarith only [hm, hid, hnn]
  have hD_step :
      ((m : ℝ) / (k : ℝ)) * (-((1 + 9 / (4 * (k : ℝ))) / (2 * ((S - 1 : ℕ) : ℝ)))) ≤
        D * (1 - (aoWeight₁ n k + aoWeight₂ n k) * pS) :=
    (mul_le_mul_of_nonpos_right hD_le (neg_nonpos.mpr (by positivity))).trans
      (mul_le_mul_of_nonneg_left hw_coeff hD_nn)
  have hinner :
      (((m : ℝ) / (k : ℝ)) * (-((1 + 9 / (4 * (k : ℝ))) / (2 * ((S - 1 : ℕ) : ℝ)))) +
          (3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ)) -
          (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
            ((S : ℝ) / ((S - 1 : ℕ) : ℝ))) / Real.sqrt (S : ℝ) ≤
        D / Real.sqrt (S : ℝ) -
          aoWeight₁ n k * ((D - 1 / (k : ℝ)) / Real.sqrt ((S - 1 : ℕ) : ℝ)) -
          aoWeight₂ n k * ((harmonicReal (2 * n - 3) - harmonicReal (k - 3)) /
            Real.sqrt ((S - 1 : ℕ) : ℝ)) := by
    have hdiv_d :
        (((m : ℝ) / (k : ℝ)) * (-((1 + 9 / (4 * (k : ℝ))) / (2 * ((S - 1 : ℕ) : ℝ)))) +
            (3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ)) -
            (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
              ((S : ℝ) / ((S - 1 : ℕ) : ℝ))) / Real.sqrt (S : ℝ) ≤
          (D * (1 - (aoWeight₁ n k + aoWeight₂ n k) * pS) +
            (3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ)) -
            (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
              ((S : ℝ) / ((S - 1 : ℕ) : ℝ))) / Real.sqrt (S : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hD_step])
        (Real.sqrt_nonneg (S : ℝ))
    have hrew :
        (D * (1 - (aoWeight₁ n k + aoWeight₂ n k) * pS) +
            (3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ)) -
            (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
              ((S : ℝ) / ((S - 1 : ℕ) : ℝ))) / Real.sqrt (S : ℝ) =
          D / Real.sqrt (S : ℝ) -
            (aoWeight₁ n k * ((D * pS) / Real.sqrt (S : ℝ)) -
              ((3 * (m : ℝ)) / (2 * (S : ℝ) * (k : ℝ))) / Real.sqrt (S : ℝ)) -
            (aoWeight₂ n k * ((D * pS) / Real.sqrt (S : ℝ)) +
              (((k : ℝ) + 1) / (2 * (S : ℝ))) * ((m : ℝ) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) *
                ((S : ℝ) / (((S - 1 : ℕ) : ℝ) * Real.sqrt (S : ℝ)))) := by
      field_simp [hS1_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne']
      ring
    linarith only [hdiv_d, hrew, hterm1, hterm2]
  have hm_all := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinner zero_le_two)
    (mul_nonneg hS_pos.le hk_pos.le)
  refine (le_of_eq ?_).trans (hm_all.trans_eq (by ring))
  generalize hu : (k : ℝ) - 2 = u
  generalize hv : (n : ℝ) - 1 = v
  have hu_ne : u ≠ 0 := by rw [← hu]; linarith
  have hv_ne : v ≠ 0 := by rw [← hv]; linarith
  field_simp [hS_pos.ne', hS1_pos.ne', hk_pos.ne', (Real.sqrt_pos.mpr hS_pos).ne', hu_ne, hv_ne]
  ring

/-! ### 5-regime constant lower bounds on `Gain(n, k) * S * k` -/

theorem aoGain_decomp (n k : ℕ) :
    (aoError n k - aoWeight₁ n k * aoError n (k + 1) -
        aoWeight₂ n k * aoError (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) =
      4 * (aoE1 n k - aoWeight₁ n k * aoE1 n (k + 1) - aoWeight₂ n k * aoE1 (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) +
      2 * (aoE2 n k - aoWeight₁ n k * aoE2 n (k + 1) - aoWeight₂ n k * aoE2 (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  rw [aoError_eq_four_E1_add_two_E2 n k, aoError_eq_four_E1_add_two_E2 n (k + 1),
    aoError_eq_four_E1_add_two_E2 (n - 1) (k - 2)]
  ring

theorem aoG1_rat_helper {m S k : ℕ} {a p1 q1 p2 q2 : ℝ}
    (hk3 : 3 ≤ k) (hS2 : 2 ≤ S) (_ha0 : 0 ≤ a) (hp1 : 0 ≤ p1) (hq1 : 0 < q1)
    (hp2 : 0 ≤ p2) (hq2 : 0 < q2)
    (hm : a ≤ aoPow34 m)
    (hr1 : p1 * (2 * ((S - 1 : ℕ) : ℝ)) ≤ q1 * (k : ℝ))
    (hr2 : p2 * ((k : ℝ) - 2) ≤ q2 * ((k : ℝ) - 5)) :
    (a * p1 * p2) / (q1 * q2) ≤
      (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) /
        (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) := by
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk3
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ (mul_pos hq1 hq2) (mul_pos (by positivity) (by linarith))]
  have hb12 := mul_le_mul hr1 hr2 (mul_nonneg hp2 (by linarith))
    (mul_nonneg hq1.le (Nat.cast_nonneg k))
  have hall := mul_le_mul hm hb12
    (mul_nonneg (mul_nonneg hp1 (by positivity)) (mul_nonneg hp2 (by linarith)))
    (aoPow34_nonneg m)
  linarith [show a * ((p1 * (2 * ((S - 1 : ℕ) : ℝ))) * (p2 * ((k : ℝ) - 2))) =
      (a * p1 * p2) * (2 * ((S - 1 : ℕ) : ℝ) * ((k : ℝ) - 2)) by ring,
    show aoPow34 m * ((q1 * (k : ℝ)) * (q2 * ((k : ℝ) - 5))) =
      (aoPow34 m * (k : ℝ) * ((k : ℝ) - 5)) * (q1 * q2) by ring]

theorem aoG2_Sk_ge_ge_n {n k : ℕ} (hn : 36 ≤ n) (hkn : n + 1 ≤ k)
    (hk2 : k ≤ 2 * n - 1) :
    (if 13 ≤ 2 * n - k then (0 : ℝ) else -(1 / 3 : ℝ)) ≤
      2 * (aoE2 n k - aoWeight₁ n k * aoE2 n (k + 1) - aoWeight₂ n k * aoE2 (n - 1) (k - 2)) *
        ((3 * n - k : ℕ) : ℝ) * (k : ℝ) := by
  refine le_trans ?_ (aoG2_Sk_ge_ge3 (n := n) (k := k) hn (by omega) hk2)
  set m := 2 * n - k
  set S := 3 * n - k
  have hn_ge : (36 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hk_ge : (37 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hcm : (m : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcS : (S : ℝ) = (n : ℝ) + (m : ℝ) := by
    have : S = n + m := by omega
    exact_mod_cast this
  have hcS1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkk1_le : ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
      2 - ((m : ℝ) - 7) / ((n : ℝ) - 1) := by
    have hden_pos : 0 < ((k : ℝ) - 2) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    have hrhs_eq :
        2 - ((m : ℝ) - 7) / ((n : ℝ) - 1) =
          ((2 * ((n : ℝ) - 1) - ((m : ℝ) - 7)) * ((k : ℝ) - 2)) /
            (((k : ℝ) - 2) * ((n : ℝ) - 1)) := by
      generalize hu : (k : ℝ) - 2 = u
      generalize hv : (n : ℝ) - 1 = v
      have hu_ne : u ≠ 0 := by rw [← hu]; linarith
      have hv_ne : v ≠ 0 := by rw [← hv]; linarith
      field_simp [hu_ne, hv_ne]
    rw [hrhs_eq, div_le_div_iff_of_pos_right hden_pos]
    have hid :
        (2 * ((n : ℝ) - 1) - ((2 * (n : ℝ) - (k : ℝ)) - 7)) * ((k : ℝ) - 2) -
          (k : ℝ) * ((k : ℝ) + 1) = 2 * (k : ℝ) - 10 := by ring
    rw [hcm]
    linarith only [hid, hk_ge]
  split_ifs with hm13
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)) ?_
    have hm_ge13 : (13 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm13
    have hk_gt : (n : ℝ) - 1 ≤ (k : ℝ) := by
      have : n + 1 ≤ k := hkn
      have hc : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have h94 : 9 / (4 * (k : ℝ)) ≤ (9 / 4 : ℝ) / ((n : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hm7 : (6 : ℝ) / ((n : ℝ) - 1) ≤ ((m : ℝ) - 7) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hsum_le :
        1 + 9 / (4 * (k : ℝ)) + ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
          3 - (15 / 4 : ℝ) / ((n : ℝ) - 1) := by
      have hsub : (9 / 4 : ℝ) / ((n : ℝ) - 1) - (6 : ℝ) / ((n : ℝ) - 1) =
          -((15 / 4 : ℝ) / ((n : ℝ) - 1)) := by ring
      linarith only [hkk1_le, h94, hm7, hsub]
    have hmS := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hS_pos.le hS1_pos.le)
    have hprod_le :
        ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) * (3 - (15 / 4 : ℝ) / ((n : ℝ) - 1)) ≤ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS1_pos, hcS1]
      have hSn : (n : ℝ) - 1 ≤ (S : ℝ) := by linarith [hcS, Nat.cast_nonneg (α := ℝ) m]
      have hdiv_ge : (15 / 4 : ℝ) ≤ (S : ℝ) * ((15 / 4 : ℝ) / ((n : ℝ) - 1)) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      linarith
    linarith only [hmS, hprod_le]
  · have hm_le12 : (m : ℝ) ≤ 12 := by exact_mod_cast (show m ≤ 12 by omega)
    have hk60 : (60 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have hS1_36 : (36 : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have hsq6 : (6 : ℝ) ≤ Real.sqrt (S : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 36 ≤ S by omega))
    have hS_rat : (S : ℝ) / ((S - 1 : ℕ) : ℝ) ≤ 37 / 36 := by
      rw [div_le_div_iff₀ hS1_pos (by norm_num), hcS1]
      linarith
    have hsum_le :
        1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤
          3 + 9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1) := by
      have h94 : 9 / (4 * (k : ℝ)) ≤ 9 / 240 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h7 : -(((m : ℝ) - 7) / ((n : ℝ) - 1)) = (7 - (m : ℝ)) / ((n : ℝ) - 1) := by ring
      linarith only [hkk1_le, h94, h7]
    by_cases hnonneg_t : 0 ≤ 9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1)
    · have hbr_ge :
          3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
              (1 + 9 / (4 * (k : ℝ)) +
                ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) ≥
            -(3 / ((S - 1 : ℕ) : ℝ) +
              (37 / 36 : ℝ) * (9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1))) := by
        have hm1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hS_pos.le hS1_pos.le)
        have hsplit3 :
            ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
                (3 + 9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1)) =
              3 + 3 / ((S - 1 : ℕ) : ℝ) +
                ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
                  (9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1)) := by
          generalize hv : (n : ℝ) - 1 = v
          have hv_ne : v ≠ 0 := by rw [← hv]; linarith
          field_simp [hS1_pos.ne', hv_ne]
          rw [hcS1]; ring
        have hm2 := mul_le_mul_of_nonneg_right hS_rat hnonneg_t
        linarith only [hm1, hsplit3, hm2]
      have hm_mul := mul_le_mul_of_nonneg_left hbr_ge
        (div_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg (S : ℝ)))
      refine le_trans ?_ hm_mul
      rw [mul_neg, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hS_pos)]
      have hquad : (m : ℝ) * (7 - (m : ℝ)) ≤ 49 / 4 := by
        have : 0 ≤ ((m : ℝ) - 7 / 2) ^ 2 := sq_nonneg _
        linarith
      have h1 : (m : ℝ) * (3 / ((S - 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hS1_pos]; linarith
      have h2 : (m : ℝ) * ((7 - (m : ℝ)) / ((n : ℝ) - 1)) ≤ (49 / 4 : ℝ) / 35 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have h3 : (m : ℝ) * (3 / ((S - 1 : ℕ) : ℝ) +
          (37 / 36 : ℝ) * (9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1))) ≤ 2 := by
        linarith [show (m : ℝ) * (3 / ((S - 1 : ℕ) : ℝ) +
            (37 / 36 : ℝ) * (9 / 240 + (7 - (m : ℝ)) / ((n : ℝ) - 1))) =
          (m : ℝ) * (3 / ((S - 1 : ℕ) : ℝ)) + (37 / 36 : ℝ) * (9 / 240) * (m : ℝ) +
            (37 / 36 : ℝ) * ((m : ℝ) * ((7 - (m : ℝ)) / ((n : ℝ) - 1))) by ring]
      linarith
    · have hle3 :
          1 + 9 / (4 * (k : ℝ)) +
            ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1)) ≤ 3 := by
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hle3 (div_nonneg hS_pos.le hS1_pos.le)
      have h3eq : ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) * 3 = 3 + 3 / ((S - 1 : ℕ) : ℝ) := by
        field_simp [hS1_pos.ne']; rw [hcS1]; ring
      have hbr_ge :
          -(3 / ((S - 1 : ℕ) : ℝ)) ≤
            3 - ((S : ℝ) / ((S - 1 : ℕ) : ℝ)) *
              (1 + 9 / (4 * (k : ℝ)) +
                ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 2) * ((n : ℝ) - 1))) := by
        linarith only [hm1, h3eq]
      have hm_mul := mul_le_mul_of_nonneg_left hbr_ge
        (div_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg (S : ℝ)))
      refine le_trans ?_ hm_mul
      rw [mul_neg, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hS_pos)]
      have h1 : (m : ℝ) * (3 / ((S - 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hS1_pos]; linarith
      linarith

end Papers.arxiv_2509_14763

end
