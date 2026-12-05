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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorant Template and Convolution Bounds for Section 2 (`arXiv:2509.14763`)

Unified factorial/half-integer-Gamma majorant template `bhTemplate` (`bhTemplate_def`), exact
normalized linear weights `bhWeight₁`, `bhWeight₂` (`bhWeight₁_def`, `bhWeight₂_def`),
factorial-comparison bounds, and quadratic convolution majorant estimates for the simplified
black-hole eigenvalue recurrence (`BlackHoleExample.lean`).
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2509_14763

private theorem factorial_pred_mul_self {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Nat.factorial_succ]

/-! ### Unified template `bhTemplate` and exact linear defect identity -/

/-- Unified positive template `W(n, j) = (2n - j) ρ_{2n - j - 1} / (4^{n - j + 1} (n - j)! j j!)`
governing `|a_{n, j}|` for `1 ≤ j ≤ n` in Section 2. -/
@[expose]
def bhTemplate (n j : ℕ) : ℝ :=
  (((2 * n - j : ℕ) : ℝ) * rwRho (2 * n - j - 1)) /
    ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ))

theorem bhTemplate_def (n j : ℕ) :
    bhTemplate n j =
      (((2 * n - j : ℕ) : ℝ) * rwRho (2 * n - j - 1)) /
        ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ)) :=
  rfl

theorem bhTemplate_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < bhTemplate n j := by
  unfold bhTemplate
  have hS : 1 ≤ 2 * n - j := by omega
  have hS_pos : (0 : ℝ) < ((2 * n - j : ℕ) : ℝ) := Nat.cast_pos.mpr hS
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hr_pos : 0 < rwRho (2 * n - j - 1) := rwRho_pos _
  positivity

@[simp]
theorem bhTemplate_one_one : bhTemplate 1 1 = 1 / 2 := by
  unfold bhTemplate
  norm_num

theorem bhTemplate_diag {n : ℕ} (hn1 : 1 ≤ n) :
    bhTemplate n n = rwRho (n - 1) / (4 * (n.factorial : ℝ)) := by
  unfold bhTemplate
  have h2n : 2 * n - n = n := by omega
  rw [h2n, Nat.sub_self, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn_ne, hf_ne]

/-- Weight `w₁(n, j)` of `(n, j + 1)` in the normalized linear operator of `bhCoeff`. -/
@[expose]
def bhWeight₁ (n j : ℕ) : ℝ :=
  (((j + 1 : ℕ) : ℝ) ^ 2 * bhTemplate n (j + 1)) / (2 * (j : ℝ) * bhTemplate n j)

/-- Weight `w₂(n, j)` of `(n - 1, j - 1)` in the normalized linear operator of `bhCoeff`. -/
@[expose]
def bhWeight₂ (n j : ℕ) : ℝ :=
  ((2 * (j : ℝ) - 3) * bhTemplate (n - 1) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j)

theorem bhWeight₁_def (n j : ℕ) :
    bhWeight₁ n j =
      (((j + 1 : ℕ) : ℝ) ^ 2 * bhTemplate n (j + 1)) / (2 * (j : ℝ) * bhTemplate n j) := by
  rw [bhWeight₁]

theorem bhWeight₂_def (n j : ℕ) :
    bhWeight₂ n j =
      ((2 * (j : ℝ) - 3) * bhTemplate (n - 1) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) := by
  rw [bhWeight₂]

theorem bhWeight₁_pos {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) : 0 < bhWeight₁ n j := by
  unfold bhWeight₁
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 0 < bhTemplate n (j + 1) := bhTemplate_pos (by omega) (by omega)
  have ht0 : 0 < bhTemplate n j := bhTemplate_pos (by omega) (by omega)
  positivity

theorem bhWeight₂_pos {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) : 0 < bhWeight₂ n j := by
  unfold bhWeight₂
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have h2j3 : (0 : ℝ) < 2 * (j : ℝ) - 3 := by linarith
  have ht1 : 0 < bhTemplate (n - 1) (j - 1) := bhTemplate_pos (by omega) (by omega)
  have ht0 : 0 < bhTemplate n j := bhTemplate_pos (by omega) (by omega)
  positivity

theorem bhWeight₂_eq {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    bhWeight₂ n j =
      ((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
        (((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) * ((j : ℝ) - 1)) := by
  set S := 2 * n - j
  have hS3 : 3 ≤ S := by omega
  have hS_prev : 2 * (n - 1) - (j - 1) = S - 1 := by omega
  have hS_prev2 : S - 1 - 1 = S - 2 := by omega
  have hm_eq : n - 1 - (j - 1) = n - j := by omega
  have hrho : rwRho (S - 1) = (((S - 2 : ℕ) : ℝ) + 1 / 2) * rwRho (S - 2) := by
    conv_lhs => rw [show S - 1 = (S - 2) + 1 by omega, rwRho_succ]
  have hj_fac := factorial_pred_mul_self (by omega : 1 ≤ j)
  unfold bhWeight₂ bhTemplate
  change ((2 * (j : ℝ) - 3) *
      ((((2 * (n - 1) - (j - 1) : ℕ) : ℝ) * rwRho (2 * (n - 1) - (j - 1) - 1)) /
        ((4 : ℝ) ^ (n - 1 - (j - 1) + 1) * ((n - 1 - (j - 1)).factorial : ℝ) *
          ((j - 1 : ℕ) : ℝ) * ((j - 1).factorial : ℝ)))) /
      (2 * (j : ℝ) *
        ((((S : ℕ) : ℝ) * rwRho (S - 1)) /
          ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ)))) =
    ((2 * (j : ℝ) - 3) * (((S - 1 : ℕ) : ℝ) * (j : ℝ))) /
      ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))
  rw [hS_prev, hS_prev2, hm_eq, hrho, hj_fac]
  have hS2_cast : ((S - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hS2_cast, hj1_cast, show (S : ℝ) - 2 + 1 / 2 = (2 * (S : ℝ) - 3) / 2 by ring]
  have hrho_ne : rwRho (S - 2) ≠ 0 := (rwRho_pos _).ne'
  have hpow_ne : (4 : ℝ) ^ (n - j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm_ne : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hjf_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2; linarith
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2S3_ne : 2 * (S : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS3; linarith
  field_simp [hrho_ne, hpow_ne, hm_ne, hjf_ne, hj_ne, hj1_ne, hS_ne, h2S3_ne]

theorem bhWeight₁_eq {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    bhWeight₁ n j =
      (4 * ((n - j : ℕ) : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
        (((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3)) := by
  set S := 2 * n - j
  have hS3 : 3 ≤ S := by omega
  have hS_next : 2 * n - (j + 1) = S - 1 := by omega
  have hS_next2 : S - 1 - 1 = S - 2 := by omega
  have hm_pow : (4 : ℝ) ^ (n - j + 1) = 4 * (4 : ℝ) ^ (n - (j + 1) + 1) := by
    rw [show n - j + 1 = (n - (j + 1) + 1) + 1 by omega, pow_succ']
  have hm_fac : ((n - j).factorial : ℝ) =
      ((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ) := by
    rw [factorial_pred_mul_self (by omega : 1 ≤ n - j),
      show n - j - 1 = n - (j + 1) by omega]
  have hj_fac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hrho : rwRho (S - 1) = (((S - 2 : ℕ) : ℝ) + 1 / 2) * rwRho (S - 2) := by
    conv_lhs => rw [show S - 1 = (S - 2) + 1 by omega, rwRho_succ]
  unfold bhWeight₁ bhTemplate
  change (((j + 1 : ℕ) : ℝ) ^ 2 *
      ((((2 * n - (j + 1) : ℕ) : ℝ) * rwRho (2 * n - (j + 1) - 1)) /
        ((4 : ℝ) ^ (n - (j + 1) + 1) * ((n - (j + 1)).factorial : ℝ) *
          ((j + 1 : ℕ) : ℝ) * ((j + 1).factorial : ℝ)))) /
      (2 * (j : ℝ) *
        ((((S : ℕ) : ℝ) * rwRho (S - 1)) /
          ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ)))) =
    (4 * ((n - j : ℕ) : ℝ) * ((S - 1 : ℕ) : ℝ)) /
      ((S : ℝ) * (2 * (S : ℝ) - 3))
  rw [hS_next, hS_next2, hm_pow, hm_fac, hj_fac, hrho]
  have hS2_cast : ((S - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hS2_cast, show (S : ℝ) - 2 + 1 / 2 = (2 * (S : ℝ) - 3) / 2 by ring]
  have hrho_ne : rwRho (S - 2) ≠ 0 := (rwRho_pos _).ne'
  have hpow_ne : (4 : ℝ) ^ (n - (j + 1) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm1_ne : ((n - (j + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2S3_ne : 2 * (S : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS3; linarith
  push_cast
  field_simp [hrho_ne, hpow_ne, hm1_ne, hm_ne, hjf_ne, hj_ne, hj1_ne, hS_ne, h2S3_ne]

/-- Exact rational defect identity for `bhTemplate` (`2 ≤ j ≤ n - 1`):
`w₁(n, j) + w₂(n, j) = 1 - 2(n - j) / ((2n - j)(2(2n - j) - 3)(j - 1))`. -/
theorem bhWeight_sum_eq {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    bhWeight₁ n j + bhWeight₂ n j =
      1 - (2 * ((n - j : ℕ) : ℝ)) /
        (((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) * ((j : ℝ) - 1)) := by
  rw [bhWeight₁_eq hj2 hjn, bhWeight₂_eq hj2 hjn]
  have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2; linarith
  have hS_ne : ((2 * n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2S3_ne : 2 * ((2 * n - j : ℕ) : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) ≤ ((2 * n - j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
  have hd_ne :
      ((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) * ((j : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hS_ne h2S3_ne) hj1_ne
  rw [← mul_div_mul_right (4 * ((n - j : ℕ) : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) _ hj1_ne,
    ← add_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd_ne]
  have hS_eq : ((2 * n - j : ℕ) : ℝ) = 2 * ((n - j : ℕ) : ℝ) + (j : ℝ) := by
    rw [show 2 * n - j = 2 * (n - j) + j by omega]; push_cast; ring
  have hS1_eq : ((2 * n - j - 1 : ℕ) : ℝ) = 2 * ((n - j : ℕ) : ℝ) + (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - j), hS_eq, Nat.cast_one]
  rw [hS1_eq, hS_eq]
  ring

/-! ### Factorial comparison & beta-sum lemmas for `bhTemplate` -/

private theorem bhTemplate_one_step (r : ℕ) (hr : 1 ≤ r) :
    bhTemplate (r + 1) 1 =
      (((2 * (r : ℝ) + 1) * (4 * (r : ℝ) - 1) * (4 * (r : ℝ) - 3)) /
        (16 * (r : ℝ) * (2 * (r : ℝ) - 1))) * bhTemplate r 1 := by
  unfold bhTemplate
  have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  have h2 : 2 * r + 1 - 1 = 2 * r := by omega
  have h3 : r + 1 - 1 = r := by omega
  have h4 : 2 * r - 1 - 1 = 2 * r - 2 := by omega
  have h5 : r - 1 + 1 = r := by omega
  rw [h1, h2, h3, h4, h5]
  have hrho : rwRho (2 * r) =
      (((4 * (r : ℝ) - 1) * (4 * (r : ℝ) - 3)) / 4) * rwRho (2 * r - 2) := by
    conv_lhs => rw [show 2 * r = (2 * r - 2) + 2 by omega, rwRho_succ, rwRho_succ]
    have hc : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hc]; ring
  have hpow : (4 : ℝ) ^ (r + 1) = 4 * (4 : ℝ) ^ r := pow_succ' _ _
  have hfac := factorial_pred_mul_self hr
  have hc2r1 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hrho, hpow, hfac, hc2r1]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2r1_ne : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have hpow_ne : (4 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrho_ne : rwRho (2 * r - 2) ≠ 0 := (rwRho_pos _).ne'
  push_cast
  field_simp [hr_ne, h2r1_ne, hpow_ne, hfac_ne, hrho_ne]
  ring

theorem bhTemplate_one_le_nine_thirty_seconds_factorial {r : ℕ} (hr : 2 ≤ r) :
    bhTemplate r 1 ≤ (9 / 32 : ℝ) * ((r - 1).factorial : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, bhTemplate_one_step 1 le_rfl, bhTemplate_one_one]
    norm_num
  | succ k hk ih =>
    rw [bhTemplate_one_step k (by omega)]
    have hfac : ((k + 1 - 1).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      rw [Nat.add_sub_cancel]; exact factorial_pred_mul_self (by omega)
    rw [hfac]
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    have hstep_le :
        ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
          (16 * (k : ℝ) * (2 * (k : ℝ) - 1)) ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    calc
      (((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
          (16 * (k : ℝ) * (2 * (k : ℝ) - 1))) * bhTemplate k 1
        ≤ (k : ℝ) * ((9 / 32 : ℝ) * ((k - 1).factorial : ℝ)) :=
          mul_le_mul hstep_le ih (bhTemplate_pos le_rfl (by omega)).le (by linarith)
      _ = (9 / 32 : ℝ) * ((k : ℝ) * ((k - 1).factorial : ℝ)) := by ring

theorem bhTemplate_one_le_half_factorial {r : ℕ} (hr : 1 ≤ r) :
    bhTemplate r 1 ≤ (1 / 2 : ℝ) * ((r - 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp
  · exact (bhTemplate_one_le_nine_thirty_seconds_factorial hr2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem three_sixteenths_factorial_le_bhTemplate_one {r : ℕ} (hr : 1 ≤ r) :
    (3 / 16 : ℝ) * ((r - 1).factorial : ℝ) ≤ bhTemplate r 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp; norm_num
  · suffices haux :
        (3 / 16 : ℝ) * (((r : ℝ) + 1) / (r : ℝ)) * ((r - 1).factorial : ℝ) ≤ bhTemplate r 1 by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) / (r : ℝ) := by rw [le_div_iff₀ hr_pos]; linarith
      exact (mul_le_mul_of_nonneg_right
        (by nlinarith : (3 / 16 : ℝ) ≤ (3 / 16 : ℝ) * (((r : ℝ) + 1) / (r : ℝ)))
        (by positivity)).trans haux
    clear hr
    induction r, hr2 using Nat.le_induction with
    | base =>
      have hb : bhTemplate 2 1 = 9 / 32 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, bhTemplate_one_step 1 le_rfl, bhTemplate_one_one]
        norm_num
      rw [hb]; norm_num
    | succ k hk ih =>
      rw [bhTemplate_one_step k (by omega)]
      have hfac : ((k + 1 - 1).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        rw [Nat.add_sub_cancel]; exact factorial_pred_mul_self (by omega)
      rw [hfac]
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      have hrat :
          (k : ℝ) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤
            (((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
              (16 * (k : ℝ) * (2 * (k : ℝ) - 1))) * (((k : ℝ) + 1) / (k : ℝ)) := by
        have hd1 : 0 < (k : ℝ) + 1 := by linarith
        have hd2 : 0 < 16 * (k : ℝ) * (2 * (k : ℝ) - 1) * (k : ℝ) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        rw [mul_div_assoc', div_mul_div_comm, div_le_div_iff₀ hd1 hd2]
        have hu : 0 ≤ (k : ℝ) - 2 := by linarith
        have hid_k :
            (2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3) *
              ((k : ℝ) + 1) * ((k : ℝ) + 1) -
              (k : ℝ) * ((k : ℝ) + 2) * (16 * (k : ℝ) * (2 * (k : ℝ) - 1) * (k : ℝ)) =
            22 * ((k : ℝ) - 2) ^ 3 + 99 * ((k : ℝ) - 2) ^ 2 +
              128 * ((k : ℝ) - 2) + 39 := by ring
        linarith [show (0 : ℝ) ≤ 22 * ((k : ℝ) - 2) ^ 3 + 99 * ((k : ℝ) - 2) ^ 2 +
          128 * ((k : ℝ) - 2) + 39 by positivity]
      have hmul := mul_le_mul_of_nonneg_right hrat
        (by positivity : (0 : ℝ) ≤ (3 / 16 : ℝ) * ((k - 1).factorial : ℝ))
      have hcoef_nn : (0 : ℝ) ≤
          ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
            (16 * (k : ℝ) * (2 * (k : ℝ) - 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          (by nlinarith)
      have hmul2 := mul_le_mul_of_nonneg_left ih hcoef_nn
      push_cast
      linarith [show (k : ℝ) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) *
          ((3 / 16 : ℝ) * ((k - 1).factorial : ℝ)) =
          (3 / 16 : ℝ) * (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) *
            ((k : ℝ) * ((k - 1).factorial : ℝ)) by ring,
        show (((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
            (16 * (k : ℝ) * (2 * (k : ℝ) - 1))) * (((k : ℝ) + 1) / (k : ℝ)) *
            ((3 / 16 : ℝ) * ((k - 1).factorial : ℝ)) =
          (((2 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) - 3)) /
            (16 * (k : ℝ) * (2 * (k : ℝ) - 1))) *
            ((3 / 16 : ℝ) * (((k : ℝ) + 1) / (k : ℝ)) * ((k - 1).factorial : ℝ)) by ring]

private theorem bhTemplate_eq_mul_pred_n {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j < n) :
    bhTemplate n j =
      ((((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) *
          (2 * ((2 * n - j : ℕ) : ℝ) - 5)) /
        (16 * ((n - j : ℕ) : ℝ) * (((2 * n - j : ℕ) : ℝ) - 2))) * bhTemplate (n - 1) j := by
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hS4 : 4 ≤ S := by omega
  unfold bhTemplate
  have hS_prev : 2 * (n - 1) - j = S - 2 := by omega
  have hS_prev2 : S - 2 - 1 = S - 3 := by omega
  have hm_prev : n - 1 - j = m - 1 := by omega
  have hrho : rwRho (S - 1) =
      (((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5)) / 4) * rwRho (S - 3) := by
    conv_lhs => rw [show S - 1 = (S - 3) + 2 by omega, rwRho_succ, rwRho_succ]
    have hc : ((S - 3 : ℕ) : ℝ) = (S : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; rw [hc]; ring
  have hpow : (4 : ℝ) ^ (n - j + 1) = 4 * (4 : ℝ) ^ (m - 1 + 1) := by
    rw [show n - j + 1 = (m - 1 + 1) + 1 by omega, pow_succ']
  have hm_fac : ((n - j).factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) :=
    factorial_pred_mul_self hm1
  have hcS2 : ((S - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  change (((S : ℕ) : ℝ) * rwRho (S - 1)) /
      ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ)) = _
  rw [hS_prev, hS_prev2, hm_prev, hrho, hpow, hm_fac, hcS2]
  have hrho_ne : rwRho (S - 3) ≠ 0 := (rwRho_pos _).ne'
  have hpow_ne : (4 : ℝ) ^ (m - 1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmf_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hS2_ne : (S : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS4
    linarith
  field_simp [hrho_ne, hpow_ne, hmf_ne, hm_ne, hj_ne, hjf_ne, hS2_ne]
  ring_nf

private theorem bhTemplate_step_n_ge2 {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j < n) :
    bhTemplate (n - 1) j / (((n - 2).factorial : ℝ) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2))) ≤
      bhTemplate n j / (((n - 1).factorial : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have hS4 : 4 ≤ S := by omega
  have hrel := bhTemplate_eq_mul_pred_n hj2 hjn
  have hn_fac : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    rw [factorial_pred_mul_self (by omega : 1 ≤ n - 1),
      show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hrel, hn_fac]
  have ht_pos : 0 < bhTemplate (n - 1) j := bhTemplate_pos (by omega) (by omega)
  have hf_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
  have hd1 : 0 < ((n - 2).factorial : ℝ) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) :=
    mul_pos hf_pos (div_pos (by linarith) (by linarith))
  have hd2 : 0 < ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) *
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) :=
    mul_pos (mul_pos (by linarith) hf_pos) (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ hd1 hd2]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hS_ge : (4 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS4
  have hmS_pos : (0 : ℝ) < 16 * (m : ℝ) * ((S : ℝ) - 2) := mul_pos (by positivity) (by linarith)
  suffices hpoly :
      ((n : ℝ) - 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) *
        (16 * (m : ℝ) * ((S : ℝ) - 2)) ≤
        (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) *
          ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) by
    have hrew_r :
        (((S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5)) /
            (16 * (m : ℝ) * ((S : ℝ) - 2))) * bhTemplate (n - 1) j *
          (((n - 2).factorial : ℝ) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2))) =
        ((S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) *
          ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) *
          (bhTemplate (n - 1) j * ((n - 2).factorial : ℝ))) /
          (16 * (m : ℝ) * ((S : ℝ) - 2)) := by ring
    rw [hrew_r, le_div_iff₀ hmS_pos]
    have hmul := mul_le_mul_of_nonneg_right hpoly (mul_nonneg ht_pos.le hf_pos.le)
    linarith [show bhTemplate (n - 1) j *
        (((n : ℝ) - 1) * ((n - 2).factorial : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) *
        (16 * (m : ℝ) * ((S : ℝ) - 2)) =
        ((n : ℝ) - 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) *
          (16 * (m : ℝ) * ((S : ℝ) - 2)) * (bhTemplate (n - 1) j * ((n - 2).factorial : ℝ)) by ring]
  have hrew_l :
      ((n : ℝ) - 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) * (16 * (m : ℝ) * ((S : ℝ) - 2)) =
        (((n : ℝ) - 1) * (2 * (n : ℝ) + 1) * (16 * (m : ℝ) * ((S : ℝ) - 2))) / (2 * (n : ℝ)) := by
    ring
  have hrew_r2 :
      (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) *
          ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 2)) =
        ((S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (n : ℝ) - 1)) /
          (2 * (n : ℝ) - 2) := by ring
  rw [hrew_l, hrew_r2, div_le_div_iff₀ (by linarith) (by linarith)]
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  set v : ℝ := ((j - 2 : ℕ) : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hm_u : (m : ℝ) = u + 1 := by
    dsimp only [u]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
  have hj_v : (j : ℝ) = v + 2 := by
    dsimp only [v]; rw [Nat.cast_sub hj2]; norm_num
  have hn_uv : (n : ℝ) = u + v + 3 := by
    have : n = m + j := by omega
    rw [this, Nat.cast_add, hm_u, hj_v]; ring
  have hS_uv : (S : ℝ) = 2 * u + v + 4 := by
    have : S = 2 * m + j := by omega
    rw [this, Nat.cast_add, Nat.cast_mul, hm_u, hj_v]; push_cast; ring
  rw [hm_u, hn_uv, hS_uv]
  rw [← sub_nonneg]
  have hdiff :
      (2 * u + v + 4) * (2 * (2 * u + v + 4) - 3) * (2 * (2 * u + v + 4) - 5) *
        (2 * (u + v + 3) - 1) * (2 * (u + v + 3)) -
        ((u + v + 3 - 1) * (2 * (u + v + 3) + 1) *
          (16 * (u + 1) * (2 * u + v + 4 - 2))) * (2 * (u + v + 3) - 2) =
      8 + 490 * v + 826 * v ^ 2 + 532 * v ^ 3 + 152 * v ^ 4 + 16 * v ^ 5 +
        172 * u + 958 * u * v + 1088 * u * v ^ 2 + 456 * u * v ^ 3 + 64 * u * v ^ 4 +
        196 * u ^ 2 + 492 * u ^ 2 * v + 368 * u ^ 2 * v ^ 2 + 80 * u ^ 2 * v ^ 3 +
        56 * u ^ 3 + 64 * u ^ 3 * v + 32 * u ^ 3 * v ^ 2 := by ring
  rw [hdiff]
  positivity

theorem bhTemplate_le_five_fourths_div_factorial {j k n : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ n) :
    bhTemplate k j ≤
      (5 / 4 : ℝ) * (((k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * bhTemplate n j := by
  have hmono :
      bhTemplate k j / (((k - 1).factorial : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) ≤
        bhTemplate n j / (((n - 1).factorial : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) := by
    induction hkn with
    | refl => exact le_rfl
    | @step r hkr ih =>
      have hj_le_r : j ≤ r := le_trans hjk hkr
      refine ih.trans ?_
      have hstep := bhTemplate_step_n_ge2 (n := r + 1) hj2 (Nat.lt_succ_of_le hj_le_r)
      rw [Nat.add_sub_cancel] at hstep
      have hsub2 : r + 1 - 2 = r - 1 := by omega
      rw [hsub2] at hstep
      have hc1 : 2 * ((r + 1 : ℕ) : ℝ) - 1 = 2 * (r : ℝ) + 1 := by push_cast; ring
      have hc2 : 2 * ((r + 1 : ℕ) : ℝ) - 2 = 2 * (r : ℝ) := by push_cast; ring
      rw [hc1, hc2] at hstep
      exact hstep
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (le_trans hj2 hjk)
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (le_trans hj2 (le_trans hjk hkn))
  have hd1 : 0 < ((k - 1).factorial : ℝ) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) :=
    mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  have hd2 : 0 < ((n - 1).factorial : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) :=
    mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ hd1 hd2] at hmono
  have hrat :
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) / ((2 * (n : ℝ) + 1) / (2 * (n : ℝ))) ≤ 5 / 4 := by
    have hk54 : (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 5 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hn1 : 1 ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact (div_le_self (div_nonneg (by linarith) (by linarith)) hn1).trans hk54
  have hnf_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  rw [show (5 / 4 : ℝ) * (((k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * bhTemplate n j =
    ((5 / 4 : ℝ) * ((k - 1).factorial : ℝ) * bhTemplate n j) / ((n - 1).factorial : ℝ) by ring,
    le_div_iff₀ hnf_pos]
  have h1 : bhTemplate k j * ((n - 1).factorial : ℝ) ≤
      (bhTemplate n j * ((k - 1).factorial : ℝ)) *
        (((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) / ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) := by
    rw [mul_div_assoc', le_div_iff₀ (div_pos (by linarith) (by linarith))]
    linarith
  have h2 := mul_le_mul_of_nonneg_left hrat
    (mul_nonneg (bhTemplate_pos (by omega) (le_trans hjk hkn)).le
      (by positivity : (0 : ℝ) ≤ (k - 1).factorial))
  linarith [show (bhTemplate n j * ((k - 1).factorial : ℝ)) * (5 / 4 : ℝ) =
    (5 / 4 : ℝ) * ((k - 1).factorial : ℝ) * bhTemplate n j by ring]

theorem one_tenth_factorial_le_bhTemplate_two {n : ℕ} (hn2 : 2 ≤ n) :
    (1 / 10 : ℝ) * ((n - 1).factorial : ℝ) ≤ bhTemplate n 2 := by
  have h := bhTemplate_le_five_fourths_div_factorial (j := 2) (k := 2) (n := n) le_rfl le_rfl hn2
  have hb22 : bhTemplate 2 2 = 1 / 8 := by
    rw [bhTemplate_diag (by omega : 1 ≤ 2)]; simp; norm_num
  have hf1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  rw [hb22, hf1] at h
  have hnf_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hrew :
      (5 / 4 : ℝ) * ((1 : ℝ) / ((n - 1).factorial : ℝ)) * bhTemplate n 2 =
        ((5 / 4 : ℝ) * bhTemplate n 2) / ((n - 1).factorial : ℝ) := by ring
  rw [hrew, le_div_iff₀ hnf_pos] at h
  linarith

private theorem choose_two_le {M k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ M - 2) :
    M * (M - 1) ≤ 2 * M.choose k := by
  induction M generalizing k with
  | zero => omega
  | succ m ih =>
    have hm3 : 3 ≤ m := by omega
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    rw [hsub1]
    rw [hsub2] at hkM
    have hc2_eq : 2 * (m + 1).choose 2 = (m + 1) * m := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ m + 1)
      have hf2 : (2 : ℕ).factorial = 2 := rfl
      have hfm : (m + 1).factorial = (m + 1) * m * (m - 1).factorial := by
        conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
        have h1 : m - 1 + 1 + 1 = m + 1 := by omega
        have h2 : m - 1 + 1 = m := by omega
        rw [h1, h2, Nat.mul_assoc]
      have hsub : m + 1 - 2 = m - 1 := by omega
      rw [hf2, hsub, hfm] at hc
      have hpos : 0 < (m - 1).factorial := Nat.factorial_pos _
      have hmul :
          (2 * (m + 1).choose 2) * (m - 1).factorial = ((m + 1) * m) * (m - 1).factorial := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · omega
    · rcases eq_or_lt_of_le hkM with rfl | hkm2
      · rw [← Nat.choose_symm (by omega : m - 1 ≤ m + 1), show m + 1 - (m - 1) = 2 by omega]
        omega
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.choose_succ_succ]
        change (m + 1) * m ≤ 2 * (m.choose k' + m.choose (k' + 1))
        have hA := ih (k := k') (by omega) (by omega)
        have hB := self_le_choose (k := m) (j := k' + 1) (by omega) (by omega)
        have hprod : m * (m - 1) + 2 * m = (m + 1) * m := by
          zify [show 1 ≤ m by omega]; ring
        linarith

theorem sum_beta_interior_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ r ∈ Finset.Icc 2 (N - 1),
      (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ)) / (N.factorial : ℝ) ≤
      4 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hfacN := factorial_pred_mul_self (by omega : 1 ≤ N)
  have hfacN1 : ((N - 1).factorial : ℝ) = ((N : ℝ) - 1) * ((N - 2).factorial : ℝ) := by
    rw [factorial_pred_mul_self (by omega : 1 ≤ N - 1),
      show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  by_cases hN4 : N = 4
  · subst hN4
    rw [show Finset.Icc 2 (4 - 1) = {2, 3} by decide]
    norm_num [Nat.factorial]
  · have hN5 : 5 ≤ N := by omega
    have hsplit1 : Finset.Icc 2 (N - 1) = insert 2 (Finset.Icc 3 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 3 (N - 1) = insert (N - 1) (Finset.Icc 3 (N - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmem1 : (2 : ℕ) ∉ Finset.Icc 3 (N - 1) := by rw [Finset.mem_Icc]; omega
    have hnmem2 : N - 1 ∉ Finset.Icc 3 (N - 2) := by rw [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnmem1, hsplit2, Finset.sum_insert hnmem2]
    have ht2 : (((2 - 1).factorial : ℝ) * ((N - 2).factorial : ℝ)) / (N.factorial : ℝ) =
        1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [hfacN, hfacN1]
      have hf_ne : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul]
      field_simp [hN_pos.ne', hN1_pos.ne', hf_ne]
    have ht_top :
        ((((N - 1) - 1).factorial : ℝ) * ((N - (N - 1)).factorial : ℝ)) / (N.factorial : ℝ) =
          1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [show N - 1 - 1 = N - 2 by omega, show N - (N - 1) = 1 by omega, hfacN, hfacN1]
      have hf_ne : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Nat.factorial_one, Nat.cast_one, mul_one]
      field_simp [hN_pos.ne', hN1_pos.ne', hf_ne]
    have hmid :
        ∑ r ∈ Finset.Icc 3 (N - 2),
          (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ)) / (N.factorial : ℝ) ≤
          2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
        have : (5 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN5; linarith
      have hterm : ∀ r ∈ Finset.Icc 3 (N - 2),
          (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ)) / (N.factorial : ℝ) ≤
            2 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hch_eq := Nat.choose_mul_factorial_mul_factorial (by omega : r - 1 ≤ N - 1)
        have hsub : N - 1 - (r - 1) = N - r := by omega
        rw [hsub] at hch_eq
        have hch_r : (((N - 1).choose (r - 1) : ℕ) : ℝ) *
            ((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ) = ((N - 1).factorial : ℝ) := by
          have hc : (((N - 1).choose (r - 1) * (r - 1).factorial * (N - r).factorial : ℕ) : ℝ) =
              (((N - 1).factorial : ℕ) : ℝ) := by exact_mod_cast hch_eq
          push_cast at hc
          exact hc
        have hch_ge := choose_two_le (M := N - 1) (k := r - 1) (by omega) (by omega)
        have hch_ge_r :
            ((N : ℝ) - 1) * ((N : ℝ) - 2) ≤ 2 * (((N - 1).choose (r - 1) : ℕ) : ℝ) := by
          have hc1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hc2 : ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
            rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega)]; norm_num
          have hr_cast : (((N - 1) * (N - 1 - 1) : ℕ) : ℝ) ≤
              ((2 * (N - 1).choose (r - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hch_ge
          push_cast at hr_cast
          rw [hc1, hc2] at hr_cast
          exact hr_cast
        rw [hfacN, div_le_div_iff₀ (mul_pos hN_pos (by positivity))
          (mul_pos (mul_pos hN_pos hN1_pos) hN2_pos)]
        have hprod_nn : (0 : ℝ) ≤ ((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ) := by positivity
        have hm1 := mul_le_mul_of_nonneg_right hch_ge_r (mul_nonneg hN_pos.le hprod_nn)
        have hN_ch := congr_arg ((N : ℝ) * ·) hch_r
        linarith [show ((N : ℝ) - 1) * ((N : ℝ) - 2) *
            ((N : ℝ) * (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ))) =
          (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ)) *
            ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) by ring,
          show 2 * (((N - 1).choose (r - 1) : ℕ) : ℝ) *
            ((N : ℝ) * (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ))) =
          2 * ((N : ℝ) * ((((N - 1).choose (r - 1) : ℕ) : ℝ) *
            ((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ))) by ring]
      calc
        ∑ r ∈ Finset.Icc 3 (N - 2),
            (((r - 1).factorial : ℝ) * ((N - r).factorial : ℝ)) / (N.factorial : ℝ)
          ≤ ∑ _r ∈ Finset.Icc 3 (N - 2), 2 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc 3 (N - 2)).card : ℝ) *
              (2 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by simp
        _ ≤ ((N : ℝ) - 2) * (2 / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) := by
            have hcard : (Finset.Icc 3 (N - 2)).card ≤ N - 2 := by
              rw [Nat.card_Icc]; omega
            have hcard_r : ((Finset.Icc 3 (N - 2)).card : ℝ) ≤ (N : ℝ) - 2 :=
              (Nat.cast_le.mpr hcard).trans_eq (by rw [Nat.cast_sub (by omega)]; norm_num)
            exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
            field_simp [hN_pos.ne', hN1_pos.ne', hN2_pos.ne']
    rw [ht2, ht_top]
    have hsum4 : 1 / ((N : ℝ) * ((N : ℝ) - 1)) +
        (1 / ((N : ℝ) * ((N : ℝ) - 1)) + 2 / ((N : ℝ) * ((N : ℝ) - 1))) =
        4 / ((N : ℝ) * ((N : ℝ) - 1)) := by ring
    linarith

/-! ### Convolution majorant bounds for `2 ≤ j ≤ n - 1` and `j = 1` -/

private theorem bhSm1_eq {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) =
      (8 * ((n - j : ℕ) : ℝ) * (j : ℝ) * (((2 * n - j : ℕ) : ℝ) - 3)) /
        (((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) *
          (2 * ((2 * n - j : ℕ) : ℝ) - 5) * (2 * ((2 * n - j : ℕ) : ℝ) - 7) * ((j : ℝ) - 1)) := by
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hS5 : 5 ≤ S := by omega
  have hS_ge : (5 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS5
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  rw [bhTemplate_one_one]
  unfold bhTemplate
  have hS_prev : 2 * (n - 2) - (j - 1) = S - 3 := by omega
  have hS_prev2 : S - 3 - 1 = S - 4 := by omega
  have hm_prev : n - 2 - (j - 1) = m - 1 := by omega
  have hrho : rwRho (S - 1) =
      (((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) / 8) * rwRho (S - 4) := by
    conv_lhs => rw [show S - 1 = (S - 4) + 3 by omega, rwRho_succ, rwRho_succ, rwRho_succ]
    have hc : ((S - 4 : ℕ) : ℝ) = (S : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    push_cast; rw [hc]; ring
  have hpow : (4 : ℝ) ^ (n - j + 1) = 4 * (4 : ℝ) ^ (m - 1 + 1) := by
    rw [show n - j + 1 = (m - 1 + 1) + 1 by omega, pow_succ']
  have hm_fac : ((n - j).factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) :=
    factorial_pred_mul_self hm1
  have hj_fac := factorial_pred_mul_self (by omega : 1 ≤ j)
  have hcS3 : ((S - 3 : ℕ) : ℝ) = (S : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  change ((1 / 2 : ℝ) *
      ((((2 * (n - 2) - (j - 1) : ℕ) : ℝ) * rwRho (2 * (n - 2) - (j - 1) - 1)) /
        ((4 : ℝ) ^ (n - 2 - (j - 1) + 1) * ((n - 2 - (j - 1)).factorial : ℝ) *
          ((j - 1 : ℕ) : ℝ) * ((j - 1).factorial : ℝ)))) /
    (2 * (j : ℝ) *
      ((((S : ℕ) : ℝ) * rwRho (S - 1)) /
        ((4 : ℝ) ^ (n - j + 1) * ((n - j).factorial : ℝ) * (j : ℝ) * (j.factorial : ℝ)))) = _
  rw [hS_prev, hS_prev2, hm_prev, hrho, hpow, hm_fac, hj_fac, hcS3, hcj1]
  have hrho_ne : rwRho (S - 4) ≠ 0 := (rwRho_pos _).ne'
  have hpow_ne : (4 : ℝ) ^ (m - 1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmf_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ne : (j : ℝ) - 1 ≠ 0 := by linarith
  have hjf_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hS_ne : (S : ℝ) ≠ 0 := by linarith
  field_simp [hrho_ne, hpow_ne, hmf_ne, hm_ne, hj_ne, hj1_ne, hjf_ne, hS_ne,
    (show 2 * (S : ℝ) - 3 ≠ 0 by linarith), (show 2 * (S : ℝ) - 5 ≠ 0 by linarith),
    (show 2 * (S : ℝ) - 7 ≠ 0 by linarith)]
  ring

private lemma bhSm1_le_of_num {c : ℝ} {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (hnum : 8 * ((n - j : ℕ) : ℝ) * (j : ℝ) * (((2 * n - j : ℕ) : ℝ) - 3) ≤
      c * ((2 * ((2 * n - j : ℕ) : ℝ) - 3) * (2 * ((2 * n - j : ℕ) : ℝ) - 5) *
        (2 * ((2 * n - j : ℕ) : ℝ) - 7))) :
    (bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) ≤
      c / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  rw [bhSm1_eq hn4 hj2 hjn]
  set S := 2 * n - j
  have hS_ge : (5 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hd_l : 0 < (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7) *
      ((j : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
      (by linarith)
  have hd_r : 0 < (S : ℝ) * ((j : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hd_l hd_r]
  have hcomb := mul_le_mul_of_nonneg_right hnum hd_r.le
  linarith [show c * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) *
      ((S : ℝ) * ((j : ℝ) - 1)) =
    c * ((S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7) * ((j : ℝ) - 1))
    by ring]

theorem bhSm1_le {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) ≤
      (1 / 2 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  refine bhSm1_le_of_num hn4 hj2 hjn ?_
  set m := n - j
  set S := 2 * n - j
  have hS_ge : (5 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hS_sum : (S : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by
    have : S = 2 * m + j := by omega
    rw [this]; push_cast; ring
  have hamgm : 8 * (m : ℝ) * (j : ℝ) ≤ (S : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (2 * (m : ℝ) - (j : ℝ)), hS_sum]
  have hmul1 : 8 * (m : ℝ) * (j : ℝ) * ((S : ℝ) - 3) ≤ (S : ℝ) ^ 2 * ((S : ℝ) - 3) :=
    mul_le_mul_of_nonneg_right hamgm (by linarith)
  have hid :
      (1 / 2 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) -
        (S : ℝ) ^ 2 * ((S : ℝ) - 3) =
      3 * ((S : ℝ) - 5) ^ 3 + (18 : ℝ) * ((S : ℝ) - 5) ^ 2 +
        26 * ((S : ℝ) - 5) + 5 / 2 := by ring
  have : (0 : ℝ) ≤ (S : ℝ) - 5 := by linarith
  have hcube :
      (S : ℝ) ^ 2 * ((S : ℝ) - 3) ≤
        (1 / 2 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) := by
    linarith [show (0 : ℝ) ≤ 3 * ((S : ℝ) - 5) ^ 3 + (18 : ℝ) * ((S : ℝ) - 5) ^ 2 +
      26 * ((S : ℝ) - 5) + 5 / 2 by positivity]
  exact hmul1.trans hcube

theorem bhSm1_le_ge30 {n j : ℕ} (hn30 : 30 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) ≤
      (1 / 6 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  refine bhSm1_le_of_num (by omega) hj2 hjn ?_
  set m := n - j
  set S := 2 * n - j
  have hS_ge : (31 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hS_sum : (S : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by
    have : S = 2 * m + j := by omega
    rw [this]; push_cast; ring
  have hamgm : 8 * (m : ℝ) * (j : ℝ) ≤ (S : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (2 * (m : ℝ) - (j : ℝ)), hS_sum]
  have hmul1 : 8 * (m : ℝ) * (j : ℝ) * ((S : ℝ) - 3) ≤ (S : ℝ) ^ 2 * ((S : ℝ) - 3) :=
    mul_le_mul_of_nonneg_right hamgm (by linarith)
  have hid :
      (1 / 6 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) -
        (S : ℝ) ^ 2 * ((S : ℝ) - 3) =
      (1 / 3 : ℝ) * ((S : ℝ) - 31) ^ 3 + 24 * ((S : ℝ) - 31) ^ 2 +
        (1652 / 3 : ℝ) * ((S : ℝ) - 31) + 7839 / 2 := by ring
  have : (0 : ℝ) ≤ (S : ℝ) - 31 := by linarith
  have hcube :
      (S : ℝ) ^ 2 * ((S : ℝ) - 3) ≤
        (1 / 6 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) := by
    linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) * ((S : ℝ) - 31) ^ 3 +
      24 * ((S : ℝ) - 31) ^ 2 + (1652 / 3 : ℝ) * ((S : ℝ) - 31) + 7839 / 2 by positivity]
  exact hmul1.trans hcube

theorem bhSm1_le_m_le3 {n j : ℕ} (hn45 : 45 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (hm3 : n - j ≤ 3) :
    (bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) ≤
      (1 / 10 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  refine bhSm1_le_of_num (by omega) hj2 hjn ?_
  set m := n - j
  set S := 2 * n - j
  have hS_ge : (46 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hm_le : (m : ℝ) ≤ 3 := Nat.cast_le.mpr hm3
  have hj_le_S : (j : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr (by omega)
  have hprod_le : 8 * (m : ℝ) * (j : ℝ) * ((S : ℝ) - 3) ≤ 24 * (S : ℝ) * ((S : ℝ) - 3) := by
    have hmj : (m : ℝ) * (j : ℝ) ≤ 3 * (S : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hid :
      (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7) -
        240 * (S : ℝ) * ((S : ℝ) - 3) =
      8 * ((S : ℝ) - 46) ^ 3 + 804 * ((S : ℝ) - 46) ^ 2 +
        24046 * ((S : ℝ) - 46) + 183435 := by ring
  have : (0 : ℝ) ≤ (S : ℝ) - 46 := by linarith
  have hcube :
      24 * (S : ℝ) * ((S : ℝ) - 3) ≤
        (1 / 10 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (2 * (S : ℝ) - 7)) := by
    linarith [show (0 : ℝ) ≤ 8 * ((S : ℝ) - 46) ^ 3 + 804 * ((S : ℝ) - 46) ^ 2 +
      24046 * ((S : ℝ) - 46) + 183435 by positivity]
  exact hprod_le.trans hcube

private theorem bhSp1_eq {n j : ℕ} (hn3 : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (bhTemplate 1 1 * bhTemplate (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j) =
      (4 * ((n - j : ℕ) : ℝ) * (((2 * n - j : ℕ) : ℝ) - 2)) /
        (((2 * n - j : ℕ) : ℝ) * (2 * ((2 * n - j : ℕ) : ℝ) - 3) *
          (2 * ((2 * n - j : ℕ) : ℝ) - 5) * (j : ℝ)) := by
  have hS_ge : (4 : ℝ) ≤ ((2 * n - j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hm_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : bhTemplate (n - 1) j ≠ 0 := (bhTemplate_pos (by omega) (by omega)).ne'
  rw [bhTemplate_one_one, bhTemplate_eq_mul_pred_n (n := n) hj2 (by omega)]
  field_simp [ht_ne, hm_ne, (show (j : ℝ) ≠ 0 by linarith),
    (show ((2 * n - j : ℕ) : ℝ) ≠ 0 by linarith),
    (show ((2 * n - j : ℕ) : ℝ) - 2 ≠ 0 by linarith),
    (show 2 * ((2 * n - j : ℕ) : ℝ) - 3 ≠ 0 by linarith),
    (show 2 * ((2 * n - j : ℕ) : ℝ) - 5 ≠ 0 by linarith)]
  ring

theorem bhSp1_le {n j : ℕ} (hn3 : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (bhTemplate 1 1 * bhTemplate (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j) ≤
      (1 / 2 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  rw [bhSp1_eq hn3 hj2 hjn]
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hS_ge : (4 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hd_l : 0 < (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (j : ℝ) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hd_r : 0 < (S : ℝ) * ((j : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hd_l hd_r]
  suffices hsub :
      8 * (m : ℝ) * ((S : ℝ) - 2) * ((j : ℝ) - 1) ≤
        (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (j : ℝ) by
    have hmul := mul_le_mul_of_nonneg_left hsub (by linarith : (0 : ℝ) ≤ S)
    linarith
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  set v : ℝ := ((j - 2 : ℕ) : ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hm_u : (m : ℝ) = u + 1 := by
    dsimp only [u]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
  have hj_v : (j : ℝ) = v + 2 := by
    dsimp only [v]; rw [Nat.cast_sub hj2]; norm_num
  have hS_uv : (S : ℝ) = 2 * u + v + 4 := by
    have : S = 2 * m + j := by omega
    rw [this, Nat.cast_add, Nat.cast_mul, hm_u, hj_v]; push_cast; ring
  rw [hm_u, hj_v, hS_uv]
  have hid2 :
      (2 * (2 * u + v + 4) - 3) * (2 * (2 * u + v + 4) - 5) * (v + 2) -
        8 * (u + 1) * (2 * u + v + 4 - 2) * (v + 2 - 1) =
      14 + 23 * v + 16 * v ^ 2 + 4 * v ^ 3 +
        (32 * u + 16 * u ^ 2) + (24 * u * v + 8 * u * v ^ 2) := by ring
  linarith [show (0 : ℝ) ≤ 14 + 23 * v + 16 * v ^ 2 + 4 * v ^ 3 +
      (32 * u + 16 * u ^ 2) + (24 * u * v + 8 * u * v ^ 2) by positivity]

theorem bhSp1_le_m_le3 {n j : ℕ} (hn45 : 45 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (hm3 : n - j ≤ 3) :
    (bhTemplate 1 1 * bhTemplate (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j) ≤
      (1 / 10 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) := by
  rw [bhSp1_eq (by omega) hj2 hjn]
  set m := n - j
  set S := 2 * n - j
  have hS_ge : (46 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hm_le : (m : ℝ) ≤ 3 := Nat.cast_le.mpr hm3
  have hd_l : 0 < (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * (j : ℝ) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hd_r : 0 < (S : ℝ) * ((j : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hd_l hd_r]
  have hprod_le : 4 * (m : ℝ) * ((S : ℝ) - 2) * ((j : ℝ) - 1) ≤
      12 * ((S : ℝ) - 2) * (j : ℝ) := by
    have : (m : ℝ) * ((j : ℝ) - 1) ≤ 3 * (j : ℝ) := by nlinarith
    nlinarith
  have hquad :
      12 * ((S : ℝ) - 2) ≤ (1 / 10 : ℝ) * ((2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5)) := by
    have hid :
        (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) - 120 * ((S : ℝ) - 2) =
        4 * ((S : ℝ) - 46) ^ 2 + 232 * ((S : ℝ) - 46) + 2463 := by ring
    have : (0 : ℝ) ≤ (S : ℝ) - 46 := by linarith
    linarith [show (0 : ℝ) ≤ 4 * ((S : ℝ) - 46) ^ 2 + 232 * ((S : ℝ) - 46) + 2463 by positivity]
  have hmul_j := mul_le_mul_of_nonneg_right hquad (by linarith : (0 : ℝ) ≤ j)
  have hcomb := mul_le_mul_of_nonneg_left (hprod_le.trans hmul_j) (by linarith : (0 : ℝ) ≤ S)
  linarith

theorem bhSp1_two_le {n : ℕ} (hn3 : 3 ≤ n) :
    (bhTemplate 1 1 * bhTemplate (n - 1) 2) / (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
      (4 / 15 : ℝ) / ((2 * n - 2 : ℕ) : ℝ) := by
  rw [bhSp1_eq hn3 le_rfl (by omega)]
  set S := 2 * n - 2
  have hS_ge : (4 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hm_eq : 2 * ((n - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := by
    have : 2 * (n - 2) + 2 = S := by omega
    have hr : ((2 * (n - 2) + 2 : ℕ) : ℝ) = (S : ℝ) := by exact_mod_cast this
    push_cast at hr; linarith
  have hd_l : 0 < (S : ℝ) * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) * ((2 : ℕ) : ℝ) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by norm_num)
  rw [div_le_div_iff₀ hd_l (by linarith)]
  have hquad : 15 * ((S : ℝ) - 2) ^ 2 ≤ 4 * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) := by
    have hid : 4 * (2 * (S : ℝ) - 3) * (2 * (S : ℝ) - 5) - 15 * ((S : ℝ) - 2) ^ 2 =
        (S : ℝ) * ((S : ℝ) - 4) := by ring
    nlinarith
  have hmul_S := mul_le_mul_of_nonneg_left hquad (by linarith : (0 : ℝ) ≤ S)
  push_cast at hd_l ⊢
  nlinarith

theorem bhSp_rest_le {n j : ℕ} (hn5 : 5 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
        (2 * (j : ℝ) * bhTemplate n j) ≤
      (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1))) := by
  set S := 2 * n - j
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hn_ge : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5
  have ht_pos : 0 < bhTemplate n j := bhTemplate_pos (by omega) (by omega)
  rw [Finset.sum_div]
  have hterm : ∀ r ∈ Finset.Icc 2 (n - j),
      (bhTemplate r 1 * bhTemplate (n - r) j) / (2 * (j : ℝ) * bhTemplate n j) ≤
        ((45 / 256 : ℝ) / (j : ℝ)) *
          ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
            ((n - 1).factorial : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr1 := bhTemplate_one_le_nine_thirty_seconds_factorial hr.1
    have hr2 := bhTemplate_le_five_fourths_div_factorial hj2 (by omega : j ≤ n - r)
      (by omega : n - r ≤ n)
    have hmul := mul_le_mul hr1 hr2 (bhTemplate_pos (by omega) (by omega)).le (by positivity)
    have hsub : n - r - 1 = (n - 1) - r := by omega
    rw [hsub] at hmul
    rw [div_le_iff₀ (mul_pos (by linarith) ht_pos)]
    linarith [show ((45 / 256 : ℝ) / (j : ℝ)) *
        ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) / ((n - 1).factorial : ℝ)) *
        (2 * (j : ℝ) * bhTemplate n j) =
      ((9 / 32 : ℝ) * ((r - 1).factorial : ℝ)) *
        ((5 / 4 : ℝ) * ((((n - 1) - r).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
          bhTemplate n j) by field_simp [(show (j : ℝ) ≠ 0 by linarith)]; ring]
  have hsub_set : Finset.Icc 2 (n - j) ⊆ Finset.Icc 2 ((n - 1) - 1) := by
    intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
  calc
    ∑ r ∈ Finset.Icc 2 (n - j),
        (bhTemplate r 1 * bhTemplate (n - r) j) / (2 * (j : ℝ) * bhTemplate n j)
      ≤ ∑ r ∈ Finset.Icc 2 (n - j),
          ((45 / 256 : ℝ) / (j : ℝ)) *
            ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
              ((n - 1).factorial : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ r ∈ Finset.Icc 2 ((n - 1) - 1),
          ((45 / 256 : ℝ) / (j : ℝ)) *
            ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
              ((n - 1).factorial : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦ by positivity
    _ = ((45 / 256 : ℝ) / (j : ℝ)) *
          ∑ r ∈ Finset.Icc 2 ((n - 1) - 1),
            ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
              ((n - 1).factorial : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((45 / 256 : ℝ) / (j : ℝ)) *
          (4 / (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_beta_interior_le (by omega)) (by positivity)
    _ ≤ (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) := by
        have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hc1]
        have hS_le : (S : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
          have : S ≤ 2 * (n - 1) := by omega
          exact (Nat.cast_le.mpr this).trans_eq (by push_cast; rw [hc1])
        have hd_l : 0 < (j : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 1 - 1)) :=
          mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
        have hd_r : 0 < ((n : ℝ) - 2) * ((S : ℝ) * ((j : ℝ) - 1)) :=
          mul_pos (by linarith) (mul_pos hS_pos (by linarith))
        rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hd_l hd_r]
        have hmul_S := mul_le_mul_of_nonneg_right hS_le
          (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith)
            (show (0 : ℝ) ≤ (j : ℝ) - 1 by linarith))
        nlinarith

theorem bhSm_rest_le {n j : ℕ} (hn6 : 6 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
        (2 * (j : ℝ) * bhTemplate n j) ≤
      (3 : ℝ) / ((n : ℝ) - 3) * (1 / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1))) := by
  set S := 2 * n - j
  have hn_ge : (6 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn6
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hj3 : 3 ≤ j
  · have hj3_r : (3 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj3
    rw [Finset.sum_div]
    have hw2_le : bhTemplate (n - 1) (j - 1) / (2 * (j : ℝ) * bhTemplate n j) ≤
        1 / (2 * (j : ℝ) - 3) := by
      have hw1_pos := bhWeight₁_pos hj2 hjn
      have hsum := bhWeight_sum_eq hj2 hjn
      have hdef_nonneg : (0 : ℝ) ≤
          (2 * ((n - j : ℕ) : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)) := by
        have : (3 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        exact div_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (by linarith))
      have hw2_one : bhWeight₂ n j ≤ 1 := by linarith
      unfold bhWeight₂ at hw2_one
      rw [mul_div_assoc] at hw2_one
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact hw2_one
    have hterm : ∀ r ∈ Finset.Icc 2 (n - j),
        (bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) ≤
          ((45 / 128 : ℝ) / (2 * (j : ℝ) - 3)) *
            ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
              ((n - 2).factorial : ℝ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr1 := bhTemplate_one_le_nine_thirty_seconds_factorial hr.1
      have hr2 := bhTemplate_le_five_fourths_div_factorial (j := j - 1) (k := n - 1 - r)
        (n := n - 1) (by omega) (by omega) (by omega)
      have hsub1 : n - 1 - r - 1 = (n - 2) - r := by omega
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      rw [hsub1, hsub2] at hr2
      have hmul := mul_le_mul hr1 hr2 (bhTemplate_pos (by omega) (by omega)).le (by positivity)
      calc
        (bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j)
          ≤ (((9 / 32 : ℝ) * ((r - 1).factorial : ℝ)) *
              ((5 / 4 : ℝ) * ((((n - 2) - r).factorial : ℝ) / ((n - 2).factorial : ℝ)) *
                bhTemplate (n - 1) (j - 1))) / (2 * (j : ℝ) * bhTemplate n j) :=
              div_le_div_of_nonneg_right hmul (mul_pos (by positivity)
                (bhTemplate_pos (by omega) (by omega))).le
        _ = (45 / 128 : ℝ) *
              ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                ((n - 2).factorial : ℝ)) *
              (bhTemplate (n - 1) (j - 1) / (2 * (j : ℝ) * bhTemplate n j)) := by ring
        _ ≤ (45 / 128 : ℝ) *
              ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                ((n - 2).factorial : ℝ)) *
              (1 / (2 * (j : ℝ) - 3)) :=
              mul_le_mul_of_nonneg_left hw2_le (by positivity)
        _ = ((45 / 128 : ℝ) / (2 * (j : ℝ) - 3)) *
              ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                ((n - 2).factorial : ℝ)) := by ring
    have hsub_set : Finset.Icc 2 (n - j) ⊆ Finset.Icc 2 ((n - 2) - 1) := by
      intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    have hcoef_nn : (0 : ℝ) ≤ (45 / 128 : ℝ) / (2 * (j : ℝ) - 3) :=
      div_nonneg (by norm_num) (by linarith)
    calc
      ∑ r ∈ Finset.Icc 2 (n - j),
          (bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j)
        ≤ ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
            ((45 / 128 : ℝ) / (2 * (j : ℝ) - 3)) *
              ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                ((n - 2).factorial : ℝ)) :=
            (Finset.sum_le_sum hterm).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ ↦
                mul_nonneg hcoef_nn (by positivity))
      _ = ((45 / 128 : ℝ) / (2 * (j : ℝ) - 3)) *
            ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
              ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                ((n - 2).factorial : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((45 / 128 : ℝ) / (2 * (j : ℝ) - 3)) *
            (4 / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (sum_beta_interior_le (by omega)) hcoef_nn
      _ ≤ (3 : ℝ) / ((n : ℝ) - 3) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) := by
          have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [hc2]
          have hS_le : (S : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
            have : S ≤ 2 * (n - 1) := by omega
            have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            exact (Nat.cast_le.mpr this).trans_eq (by push_cast; rw [hc1])
          have hd_l : 0 < (2 * (j : ℝ) - 3) * (((n : ℝ) - 2) * ((n : ℝ) - 2 - 1)) :=
            mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
          have hd_r : 0 < ((n : ℝ) - 3) * ((S : ℝ) * ((j : ℝ) - 1)) :=
            mul_pos (by linarith) (mul_pos hS_pos (by linarith))
          rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ hd_l hd_r]
          have hprod : (S : ℝ) * ((j : ℝ) - 1) ≤ 2 * ((n : ℝ) - 1) * (2 * (j : ℝ) - 3) := by
            nlinarith
          nlinarith
  · have hj_eq : j = 2 := by omega
    subst hj_eq
    rw [Finset.sum_div]
    have hb2_ge := one_tenth_factorial_le_bhTemplate_two (by omega : 2 ≤ n)
    have hsplit : Finset.Icc 2 (n - 2) = insert (n - 2) (Finset.Icc 2 ((n - 2) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have htop :
        (bhTemplate (n - 2) 1 * bhTemplate (n - 1 - (n - 2)) (2 - 1)) /
          (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
        (5 / 8 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      rw [show n - 1 - (n - 2) = 1 by omega, show 2 - 1 = 1 from rfl, bhTemplate_one_one]
      have h1 := bhTemplate_one_le_half_factorial (r := n - 2) (by omega)
      have hfac : ((n - 1).factorial : ℝ) =
          ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
        rw [factorial_pred_mul_self (by omega : 1 ≤ n - 1), show n - 1 - 1 = n - 2 by omega,
          factorial_pred_mul_self (by omega : 1 ≤ n - 2), show n - 2 - 1 = n - 3 by omega,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num; ring
      have hsub3 : n - 2 - 1 = n - 3 := by omega
      rw [hsub3] at h1
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (bhTemplate_pos (by omega) (by omega)))
        (mul_pos (by linarith) (by linarith))]
      rw [hfac] at hb2_ge
      have h1_mul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
          (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith))
      push_cast
      linarith
    have hterm : ∀ r ∈ Finset.Icc 2 ((n - 2) - 1),
        (bhTemplate r 1 * bhTemplate (n - 1 - r) (2 - 1)) /
          (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
          (5 / 8 : ℝ) / ((n : ℝ) - 1) *
            ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
              ((n - 2).factorial : ℝ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [show 2 - 1 = 1 from rfl]
      have hr1 := bhTemplate_one_le_half_factorial (r := r) (by omega)
      have hr2 := bhTemplate_one_le_half_factorial (r := n - 1 - r) (by omega)
      have hsub : n - 1 - r - 1 = (n - 2) - r := by omega
      rw [hsub] at hr2
      have hmul := mul_le_mul hr1 hr2 (bhTemplate_pos le_rfl (by omega)).le (by positivity)
      have hfac : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
        rw [factorial_pred_mul_self (by omega : 1 ≤ n - 1), show n - 1 - 1 = n - 2 by omega,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [hfac] at hb2_ge
      rw [div_le_iff₀ (mul_pos (by norm_num) (bhTemplate_pos (by omega) (by omega)))]
      have hnf_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hrhs_rew :
          (5 / 8 : ℝ) / ((n : ℝ) - 1) *
            ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
              ((n - 2).factorial : ℝ)) * (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) =
          ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) *
            ((5 / 2 : ℝ) * bhTemplate n 2)) /
            (((n : ℝ) - 1) * ((n - 2).factorial : ℝ)) := by
        push_cast; field_simp [hnf_pos.ne', hn1_pos.ne']; ring_nf
      rw [hrhs_rew, le_div_iff₀ (mul_pos hn1_pos hnf_pos)]
      nlinarith [show (0 : ℝ) ≤ ((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ) by
        positivity]
    have hcoef_nn : (0 : ℝ) ≤ (5 / 8 : ℝ) / ((n : ℝ) - 1) :=
      div_nonneg (by norm_num) (by linarith)
    have hrest :
        ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
          (bhTemplate r 1 * bhTemplate (n - 1 - r) (2 - 1)) /
            (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) ≤
          (5 / 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
      calc
        ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
            (bhTemplate r 1 * bhTemplate (n - 1 - r) (2 - 1)) /
              (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)
          ≤ ((5 / 8 : ℝ) / ((n : ℝ) - 1)) *
              ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
                ((((r - 1).factorial : ℝ) * (((n - 2) - r).factorial : ℝ)) /
                  ((n - 2).factorial : ℝ)) :=
              (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ ((5 / 8 : ℝ) / ((n : ℝ) - 1)) *
              (4 / (((n - 2 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (sum_beta_interior_le (by omega)) hcoef_nn
        _ = (5 / 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
            have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            rw [hc2, div_mul_div_comm, div_eq_div_iff
              (mul_ne_zero (by linarith) (mul_ne_zero (by linarith) (by linarith)))
              (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))]
            ring
    have hS_eq : (S : ℝ) = 2 * ((n : ℝ) - 1) := by
      have : S = 2 * n - 2 := rfl
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    have hj_cast : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hS_eq, hj_cast, mul_one]
    calc
      (bhTemplate (n - 2) 1 * bhTemplate (n - 1 - (n - 2)) (2 - 1)) /
          (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
          ∑ r ∈ Finset.Icc 2 ((n - 2) - 1),
            (bhTemplate r 1 * bhTemplate (n - 1 - r) (2 - 1)) /
              (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)
        ≤ (5 / 8 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) +
            (5 / 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
          add_le_add htop hrest
      _ ≤ (3 : ℝ) / ((n : ℝ) - 3) * (1 / (2 * ((n : ℝ) - 1))) := by
          have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
          have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
          have hd_common : 0 < 8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
            mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
          rw [← sub_nonneg]
          suffices hnum :
              0 ≤ ((3 : ℝ) / ((n : ℝ) - 3) * (1 / (2 * ((n : ℝ) - 1))) -
                ((5 / 8 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) +
                  (5 / 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))) *
                (8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) by
            exact nonneg_of_mul_nonneg_left hnum hd_common
          have hid_n :
              ((3 : ℝ) / ((n : ℝ) - 3) * (1 / (2 * ((n : ℝ) - 1))) -
                ((5 / 8 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) +
                  (5 / 2 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))) *
                (8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) =
              7 * (n : ℝ) - 29 := by
            field_simp [hn1, hn2, hn3]
            ring
          rw [hid_n]
          linarith

theorem bhJ1_ratios_eq {n : ℕ} (hn3 : 3 ≤ n) :
    (2 * bhTemplate n 2) / bhTemplate n 1 =
      (8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 8) / (8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5) ∧
    bhTemplate (n - 1) 1 / (2 * bhTemplate n 1) =
      (8 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3)) /
        ((2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) * (4 * (n : ℝ) - 7)) := by
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
  refine ⟨?_, ?_⟩
  · unfold bhTemplate
    have h1 : 2 * n - 2 - 1 = 2 * n - 3 := by omega
    have h2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    have hrho : rwRho (2 * n - 2) = (((2 * n - 3 : ℕ) : ℝ) + 1 / 2) * rwRho (2 * n - 3) := by
      conv_lhs => rw [show 2 * n - 2 = (2 * n - 3) + 1 by omega, rwRho_succ]
    have hpow : (4 : ℝ) ^ (n - 1 + 1) = 4 * (4 : ℝ) ^ (n - 2 + 1) := by
      rw [show n - 1 + 1 = (n - 2 + 1) + 1 by omega, pow_succ']
    have hfac : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      rw [factorial_pred_mul_self (by omega : 1 ≤ n - 1), show n - 1 - 1 = n - 2 by omega]
    change (2 * ((((2 * n - 2 : ℕ) : ℝ) * rwRho (2 * n - 2 - 1)) /
        ((4 : ℝ) ^ (n - 2 + 1) * ((n - 2).factorial : ℝ) *
          ((2 : ℕ) : ℝ) * ((2 : ℕ).factorial : ℝ)))) /
      ((((2 * n - 1 : ℕ) : ℝ) * rwRho (2 * n - 1 - 1)) /
        ((4 : ℝ) ^ (n - 1 + 1) * ((n - 1).factorial : ℝ) *
          ((1 : ℕ) : ℝ) * ((1 : ℕ).factorial : ℝ))) = _
    rw [h1, h2, hrho, hpow, hfac]
    have hc1 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc2 : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc3 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc4 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc1, hc2, hc3, hc4]
    have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have hf1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [hf2, hf1, Nat.cast_ofNat, Nat.cast_one]
    have hrho_ne : rwRho (2 * n - 3) ≠ 0 := (rwRho_pos _).ne'
    have hpow_ne : (4 : ℝ) ^ (n - 2 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show (2 * (n : ℝ) - 3 + 1 / 2) = (4 * (n : ℝ) - 5) / 2 by ring,
      show (8 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 5) = (2 * (n : ℝ) - 1) * (4 * (n : ℝ) - 5) by ring]
    field_simp [hrho_ne, hpow_ne, hfac_ne, (show 2 * (n : ℝ) - 1 ≠ 0 by linarith),
      (show 4 * (n : ℝ) - 5 ≠ 0 by linarith)]
    ring
  · have hstep := bhTemplate_one_step (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hstep
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at hstep
    have ht_ne : bhTemplate (n - 1) 1 ≠ 0 := (bhTemplate_pos le_rfl (by omega)).ne'
    rw [hstep, show 2 * ((n : ℝ) - 1) + 1 = 2 * (n : ℝ) - 1 by ring,
      show 4 * ((n : ℝ) - 1) - 1 = 4 * (n : ℝ) - 5 by ring,
      show 4 * ((n : ℝ) - 1) - 3 = 4 * (n : ℝ) - 7 by ring,
      show 2 * ((n : ℝ) - 1) - 1 = 2 * (n : ℝ) - 3 by ring]
    field_simp [ht_ne, (show (n : ℝ) - 1 ≠ 0 by linarith),
      (show 2 * (n : ℝ) - 3 ≠ 0 by linarith), (show 2 * (n : ℝ) - 1 ≠ 0 by linarith),
      (show 4 * (n : ℝ) - 5 ≠ 0 by linarith), (show 4 * (n : ℝ) - 7 ≠ 0 by linarith)]
    ring

theorem bhS1_int_le {n : ℕ} (hn5 : 5 ≤ n) :
    (∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 1) /
        (2 * bhTemplate n 1) ≤
      1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hn_ge : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn5
  have hb_ge := three_sixteenths_factorial_le_bhTemplate_one (r := n) (by omega)
  rw [Finset.sum_div]
  have hterm : ∀ r ∈ Finset.Icc 2 (n - 2),
      (bhTemplate r 1 * bhTemplate (n - r) 1) / (2 * bhTemplate n 1) ≤
        (27 / 128 : ℝ) *
          ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
            ((n - 1).factorial : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr1 := bhTemplate_one_le_nine_thirty_seconds_factorial hr.1
    have hr2 := bhTemplate_one_le_nine_thirty_seconds_factorial (r := n - r) (by omega)
    have hsub : n - r - 1 = (n - 1) - r := by omega
    rw [hsub] at hr2
    have hmul := mul_le_mul hr1 hr2 (bhTemplate_pos le_rfl (by omega)).le (by positivity)
    have hnf_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ (mul_pos (by norm_num) (bhTemplate_pos le_rfl (by omega))),
      show (27 / 128 : ℝ) *
          ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) / ((n - 1).factorial : ℝ)) *
          (2 * bhTemplate n 1) =
        (((27 / 64 : ℝ) * (((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ))) *
          bhTemplate n 1) / ((n - 1).factorial : ℝ) by ring,
      le_div_iff₀ hnf_pos]
    nlinarith [show (0 : ℝ) ≤ ((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ) by positivity]
  have hsub_eq : n - 2 = (n - 1) - 1 := by omega
  rw [hsub_eq]
  calc
    ∑ r ∈ Finset.Icc 2 ((n - 1) - 1),
        (bhTemplate r 1 * bhTemplate (n - r) 1) / (2 * bhTemplate n 1)
      ≤ (27 / 128 : ℝ) *
          ∑ r ∈ Finset.Icc 2 ((n - 1) - 1),
            ((((r - 1).factorial : ℝ) * (((n - 1) - r).factorial : ℝ)) /
              ((n - 1).factorial : ℝ)) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (27 / 128 : ℝ) * (4 / (((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_beta_interior_le (by omega)) (by positivity)
    _ ≤ 1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hc, show (27 / 128 : ℝ) * (4 / (((n : ℝ) - 1) * ((n : ℝ) - 1 - 1))) =
          (27 / 32 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) by ring,
          div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
            (mul_pos (by linarith) (by linarith))]
        nlinarith

end Papers.arxiv_2509_14763

end
