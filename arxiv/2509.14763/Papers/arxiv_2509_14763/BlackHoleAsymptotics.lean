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

public import Papers.arxiv_2509_14763.BlackHoleTemplate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Lyapunov Barrier and Padé Contraction for Section 2 (`arXiv:2509.14763`)

Decaying Lyapunov error barrier `bhError n j` and rationalized Padé contraction estimates for the
simplified black-hole eigenvalue recurrence (`BlackHoleExample.lean`).

## Main declarations

- `qroot`: fourth root `x^{1/4} = √(√x)`.
- `bhError`: decaying barrier `E(n, j) = 4 √(n - j) / (√S qroot S) + 2 (H_{n - 1} - H_{j - 1}) / √S`
  (`S = 2n - j`, `bhError_def`), satisfying `bhError n n = 0` and `bhError n 2 → 0` as `n → ∞`.
- `bhError_le_of_ge45`: uniform cap `1 + (9 / 10) * bhError n j ≤ 3` for `n ≥ 45, 2 ≤ j ≤ n`.
- `bhError_step_gain_general`: superharmonic gain `4 / (5 S (j - 1))` across `4 ≤ n, 2 ≤ j ≤ n - 1`.
- `bhCap_step_ge45_j_ge3`, `bhCap_step_ge45_j2`: inductive closure inequalities for `n ≥ 45`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-- Fourth root `x^{1/4} = √(√x)` defined purely via `Real.sqrt`. -/
@[expose]
def qroot (x : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt x)

theorem qroot_nonneg (x : ℝ) : 0 ≤ qroot x :=
  Real.sqrt_nonneg _

theorem qroot_pow_four {x : ℝ} (hx : 0 ≤ x) : qroot x ^ 4 = x := by
  unfold qroot
  calc
    Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
    _ = Real.sqrt x ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    _ = x := Real.sq_sqrt hx

theorem qroot_le_iff {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a ≤ qroot x ↔ a ^ 4 ≤ x := by
  constructor
  · intro h
    calc
      a ^ 4 ≤ qroot x ^ 4 := pow_le_pow_left₀ ha h 4
      _ = x := qroot_pow_four hx
  · intro h
    exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (qroot_nonneg x)
      (by rwa [qroot_pow_four hx])

private theorem qroot_le_right {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ≤ a ^ 4) :
    qroot x ≤ a :=
  le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) ha (by rwa [qroot_pow_four hx])

private theorem inv_le_four_qroot_sub (k : ℕ) :
    1 / ((k : ℝ) + 1) ≤ 4 * (qroot ((k : ℝ) + 1) - qroot (k : ℝ)) := by
  set a := qroot ((k : ℝ) + 1)
  set b := qroot (k : ℝ)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha0 : 0 ≤ a := qroot_nonneg _
  have hb0 : 0 ≤ b := qroot_nonneg _
  have ha4 : a ^ 4 = (k : ℝ) + 1 := qroot_pow_four hk1.le
  have hb4 : b ^ 4 = (k : ℝ) := qroot_pow_four hk0
  have hab : b ≤ a := qroot_le_right hk0 ha0 (by linarith)
  have ha1 : 1 ≤ a := (qroot_le_iff zero_le_one hk1.le).mpr (by norm_num)
  have ha3_le : a ^ 3 ≤ (k : ℝ) + 1 := by nlinarith
  have hdiff4 : a ^ 4 - b ^ 4 = (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) := by ring
  rw [ha4, hb4] at hdiff4
  have hprod_le : (a + b) * (a ^ 2 + b ^ 2) ≤ 4 * a ^ 3 :=
    calc
      (a + b) * (a ^ 2 + b ^ 2) ≤ (2 * a) * (2 * a ^ 2) :=
        mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      _ = 4 * a ^ 3 := by ring
  rw [div_le_iff₀ hk1]
  have hm := mul_le_mul_of_nonneg_left hprod_le (sub_nonneg.mpr hab)
  nlinarith [hdiff4]

theorem harmonicReal_sub_le_four_qroot {a b : ℕ} (hab : a ≤ b) :
    harmonicReal b - harmonicReal a ≤ 4 * qroot (b : ℝ) - 4 * qroot (a : ℝ) := by
  induction hab with
  | refl => linarith
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one, harmonicReal_succ, Nat.cast_add, Nat.cast_one]
    linarith [inv_le_four_qroot_sub m]

theorem harmonicReal_sub_le_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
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
      one_div_le_one_div_of_le ha_pos (by have : (a : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ham; linarith)
    have hsub_eq : ((m + 1 + 1 - a : ℕ) : ℝ) = ((m + 1 - a : ℕ) : ℝ) + 1 := by
      rw [show m + 1 + 1 - a = (m + 1 - a) + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [hsub_eq, add_div]
    linarith

/-- Decaying Lyapunov barrier `E(n, j)` for `1 ≤ j ≤ n`. -/
@[expose]
def bhError (n j : ℕ) : ℝ :=
  (4 * Real.sqrt ((n - j : ℕ) : ℝ)) /
      (Real.sqrt ((2 * n - j : ℕ) : ℝ) * qroot ((2 * n - j : ℕ) : ℝ)) +
    (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt ((2 * n - j : ℕ) : ℝ)

theorem bhError_def (n j : ℕ) :
    bhError n j =
      (4 * Real.sqrt ((n - j : ℕ) : ℝ)) /
          (Real.sqrt ((2 * n - j : ℕ) : ℝ) * qroot ((2 * n - j : ℕ) : ℝ)) +
        (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt ((2 * n - j : ℕ) : ℝ) := by
  rw [bhError]

@[simp]
theorem bhError_diag (n : ℕ) : bhError n n = 0 := by
  unfold bhError
  simp

theorem bhError_nonneg {n j : ℕ} (hjn : j ≤ n) : 0 ≤ bhError n j := by
  unfold bhError
  have hd : 0 ≤ harmonicReal (n - 1) - harmonicReal (j - 1) :=
    sub_nonneg.mpr (harmonicReal_mono (by omega))
  have h1 : 0 ≤ Real.sqrt ((2 * n - j : ℕ) : ℝ) * qroot ((2 * n - j : ℕ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (qroot_nonneg _)
  exact add_nonneg (div_nonneg (by positivity) h1) (div_nonneg (by linarith) (Real.sqrt_nonneg _))

private theorem qroot_sixteen : qroot (16 : ℝ) = 2 := by
  unfold qroot
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem bhError_le_of_ge45 {n j : ℕ} (hn45 : 45 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    1 + (9 / 10 : ℝ) * bhError n j ≤ 3 := by
  rcases eq_or_lt_of_le hjn with rfl | hjlt
  · simp
  set S := 2 * n - j
  have hS46 : 46 ≤ S := by omega
  have hS_ge : (46 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS46
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hden_pos : 0 < Real.sqrt (S : ℝ) * qroot (S : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos))
  by_cases hj16 : j ≤ 16
  · have hS74 : (74 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
    have ht1 :
        (4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ hden_pos, one_mul]
      have hm_le : 2 * ((n - j : ℕ) : ℝ) ≤ (S : ℝ) := by
        have : 2 * (n - j) ≤ S := by omega
        exact (Nat.cast_le.mpr this).trans_eq' (by push_cast; rfl)
      refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) hden_pos.le ?_
      have hlhs : (4 * Real.sqrt ((n - j : ℕ) : ℝ)) ^ 4 = 256 * ((n - j : ℕ) : ℝ) ^ 2 := by
        calc
          (4 * Real.sqrt ((n - j : ℕ) : ℝ)) ^ 4
            = 256 * (Real.sqrt ((n - j : ℕ) : ℝ) ^ 2) ^ 2 := by ring
          _ = 256 * ((n - j : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      have hrhs : (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4 = (S : ℝ) ^ 3 := by
        calc
          (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4
            = (Real.sqrt (S : ℝ) ^ 2) ^ 2 * qroot (S : ℝ) ^ 4 := by ring
          _ = (S : ℝ) ^ 3 := by rw [Real.sq_sqrt hS_pos.le, qroot_pow_four hS_pos.le]; ring
      rw [hlhs, hrhs]
      have hsq : (2 * ((n - j : ℕ) : ℝ)) ^ 2 ≤ (S : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_le 2
      have hcube : 64 * (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 3 := by nlinarith
      nlinarith
    have ht2 :
        (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ) ≤ 6 / 5 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hS_pos)]
      have hh16 : harmonicReal 16 ≤ 17 / 5 := by
        iterate 16 rw [harmonicReal_succ]
        rw [harmonicReal_zero]
        norm_num
      have hh1 : 1 ≤ harmonicReal (j - 1) := one_le_harmonicReal (by omega)
      have hstep := harmonicReal_sub_le_four_qroot (a := 16) (b := n - 1) (by omega)
      rw [Nat.cast_ofNat, qroot_sixteen] at hstep
      have hd_le : harmonicReal (n - 1) - harmonicReal (j - 1) ≤
          4 * qroot ((n - 1 : ℕ) : ℝ) - 28 / 5 := by linarith
      have hn1_le : 2 * ((n - 1 : ℕ) : ℝ) ≤ (S : ℝ) + 14 := by
        have : 2 * (n - 1) ≤ S + 14 := by omega
        exact (Nat.cast_le.mpr this).trans_eq (by push_cast; ring) |>.trans_eq' (by push_cast; rfl)
      set r := Real.sqrt (S : ℝ)
      have hr_pos : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
      have hr_ge : (17 / 2 : ℝ) ≤ r := by
        rw [Real.le_sqrt (by norm_num) hS_pos.le]; linarith
      have hq_le : 8 * qroot ((n - 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * r + 56 / 5 := by
        refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) ?_
        have hq4 : (8 * qroot ((n - 1 : ℕ) : ℝ)) ^ 4 ≤ 2048 * (r ^ 2 + 14) := by
          calc
            (8 * qroot ((n - 1 : ℕ) : ℝ)) ^ 4
              = 4096 * qroot ((n - 1 : ℕ) : ℝ) ^ 4 := by ring
            _ = 4096 * ((n - 1 : ℕ) : ℝ) := by rw [qroot_pow_four (Nat.cast_nonneg _)]
            _ ≤ 2048 * ((S : ℝ) + 14) := by linarith
            _ = 2048 * (r ^ 2 + 14) := by rw [hr2]
        refine hq4.trans ?_
        obtain ⟨u, hu, hr_u⟩ : ∃ u : ℝ, 0 ≤ u ∧ r = u + 17 / 2 :=
          ⟨r - 17 / 2, by linarith, by ring⟩
        rw [hr_u]
        have hid :
            ((6 / 5 : ℝ) * (u + 17 / 2) + 56 / 5) ^ 4 - 2048 * ((u + 17 / 2) ^ 2 + 14) =
              (1 / 625 : ℝ) * (20679601 + 7641032 * u + 1192984 * u ^ 2 +
                92448 * u ^ 3 + 1296 * u ^ 4) := by ring
        linarith [show (0 : ℝ) ≤ (1 / 625 : ℝ) * (20679601 + 7641032 * u +
          1192984 * u ^ 2 + 92448 * u ^ 3 + 1296 * u ^ 4) by positivity]
      linarith
    unfold bhError
    change 1 + (9 / 10 : ℝ) *
        ((4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
          (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ)) ≤ 3
    linarith
  · have ht1 :
        (4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ≤ 11 / 9 := by
      rw [div_le_iff₀ hden_pos]
      have hm_le : 2 * ((n - j : ℕ) : ℝ) ≤ (S : ℝ) := by
        have : 2 * (n - j) ≤ S := by omega
        exact (Nat.cast_le.mpr this).trans_eq' (by push_cast; rfl)
      refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) ?_
      have hlhs : (4 * Real.sqrt ((n - j : ℕ) : ℝ)) ^ 4 = 256 * ((n - j : ℕ) : ℝ) ^ 2 := by
        calc
          (4 * Real.sqrt ((n - j : ℕ) : ℝ)) ^ 4
            = 256 * (Real.sqrt ((n - j : ℕ) : ℝ) ^ 2) ^ 2 := by ring
          _ = 256 * ((n - j : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      have hrhs : ((11 / 9 : ℝ) * (Real.sqrt (S : ℝ) * qroot (S : ℝ))) ^ 4 =
          (14641 / 6561 : ℝ) * (S : ℝ) ^ 3 := by
        calc
          ((11 / 9 : ℝ) * (Real.sqrt (S : ℝ) * qroot (S : ℝ))) ^ 4
            = (14641 / 6561 : ℝ) * (Real.sqrt (S : ℝ) ^ 2) ^ 2 * qroot (S : ℝ) ^ 4 := by ring
          _ = (14641 / 6561 : ℝ) * (S : ℝ) ^ 3 := by
              rw [Real.sq_sqrt hS_pos.le, qroot_pow_four hS_pos.le]; ring
      rw [hlhs, hrhs]
      have hsq : (2 * ((n - j : ℕ) : ℝ)) ^ 2 ≤ (S : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_le 2
      have hcube : 64 * (S : ℝ) ^ 2 ≤ (14641 / 6561 : ℝ) * (S : ℝ) ^ 3 := by
        have hlin : (64 : ℝ) ≤ (14641 / 6561 : ℝ) * (S : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hlin (sq_nonneg (S : ℝ))]
      nlinarith
    have ht2 :
        (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hS_pos), one_mul]
      have hstep := harmonicReal_sub_le_four_qroot (a := j - 1) (b := n - 1) (by omega)
      have hj16_ge : (16 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hq_j : (2 : ℝ) ≤ qroot ((j - 1 : ℕ) : ℝ) := by
        rw [← qroot_sixteen]
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hj16_ge)
      have hq_n : qroot ((n - 1 : ℕ) : ℝ) ≤ qroot (S : ℝ) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
      set q := qroot (S : ℝ)
      have hq_sq : q ^ 2 = Real.sqrt (S : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h8q : 8 * q - 16 ≤ q ^ 2 := by nlinarith [sq_nonneg (q - 4)]
      linarith
    unfold bhError
    change 1 + (9 / 10 : ℝ) *
        ((4 * Real.sqrt ((n - j : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
          (2 * (harmonicReal (n - 1) - harmonicReal (j - 1))) / Real.sqrt (S : ℝ)) ≤ 3
    linarith

theorem tendsto_bhError_two_zero :
    Tendsto (fun n : ℕ ↦ bhError n 2) atTop (𝓝 0) := by
  have hq_inv : Tendsto (fun n : ℕ ↦ 12 / qroot ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 12 * (Real.sqrt (Real.sqrt x))⁻¹) atTop (𝓝 (12 * 0)) :=
      tendsto_const_nhds.mul
        ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).inv_tendsto_atTop)
    rw [mul_zero] at h1
    exact (h1.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n ↦ by simp [qroot, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hq_inv.comp (tendsto_sub_atTop_nat 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact bhError_nonneg hn
  · filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Function.comp_apply]
    set S := 2 * n - 2
    have hS_ge : ((n - 2 : ℕ) : ℝ) + 1 ≤ (S : ℝ) := by
      have : (n - 2) + 1 ≤ S := by omega
      exact_mod_cast this
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqS_pos : 0 < qroot (S : ℝ) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos)
    have hq_mono : qroot (((n - 2 : ℕ) : ℝ) + 1) ≤ qroot (S : ℝ) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hS_ge)
    have ht1 :
        (4 * Real.sqrt ((n - 2 : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ≤
          4 / qroot (S : ℝ) := by
      have hm_le : Real.sqrt ((n - 2 : ℕ) : ℝ) ≤ Real.sqrt (S : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      calc
        (4 * Real.sqrt ((n - 2 : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))
          ≤ (4 * Real.sqrt (S : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 4 / qroot (S : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hS_pos).ne', hqS_pos.ne']
    have ht2 :
        (2 * (harmonicReal (n - 1) - harmonicReal 1)) / Real.sqrt (S : ℝ) ≤
          8 / qroot (S : ℝ) := by
      have hh := harmonicReal_sub_le_four_qroot (a := 0) (b := n - 1) (by omega)
      have hh0 : harmonicReal 0 = 0 := harmonicReal_zero
      have hh1 : 0 ≤ harmonicReal 1 := harmonicReal_nonneg 1
      have hq0 : qroot (0 : ℝ) = 0 := by simp [qroot]
      rw [Nat.cast_zero, hh0, hq0] at hh
      have hd_le : harmonicReal (n - 1) - harmonicReal 1 ≤ 4 * qroot (S : ℝ) := by
        have hqn : qroot ((n - 1 : ℕ) : ℝ) ≤ qroot (S : ℝ) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
        linarith
      have hq_sq : qroot (S : ℝ) * qroot (S : ℝ) = Real.sqrt (S : ℝ) :=
        Real.mul_self_sqrt (Real.sqrt_nonneg _)
      calc
        (2 * (harmonicReal (n - 1) - harmonicReal 1)) / Real.sqrt (S : ℝ)
          ≤ (8 * qroot (S : ℝ)) / (qroot (S : ℝ) * qroot (S : ℝ)) := by
            rw [hq_sq]
            exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = 8 / qroot (S : ℝ) := by field_simp [hqS_pos.ne']
    unfold bhError
    change (4 * Real.sqrt ((n - 2 : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
        (2 * (harmonicReal (n - 1) - harmonicReal 1)) / Real.sqrt (S : ℝ) ≤ _
    calc
      (4 * Real.sqrt ((n - 2 : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
          (2 * (harmonicReal (n - 1) - harmonicReal 1)) / Real.sqrt (S : ℝ)
        ≤ 12 / qroot (S : ℝ) := by
          linarith [show 4 / qroot (S : ℝ) + 8 / qroot (S : ℝ) = 12 / qroot (S : ℝ) by ring]
      _ ≤ 12 / qroot (((n - 2 : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num)
            (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hq_mono

/-! ### Padé square/fourth-power lemmas and superharmonic contraction of `bhError` -/

private theorem pade_sqrt_sub_one {m : ℕ} (hm1 : 1 ≤ m) :
    Real.sqrt ((m - 1 : ℕ) : ℝ) ≤
      ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) * Real.sqrt (m : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [← Real.sqrt_sq (div_nonneg (by linarith) (by linarith)),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [hm1_cast, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by linarith) 2)]
  have hid : (4 * (m : ℝ) - 3) ^ 2 * (m : ℝ) - ((m : ℝ) - 1) * (4 * (m : ℝ) - 1) ^ 2 = 1 := by
    ring
  linarith

private theorem pade_inv_sqrt_sub_one {S : ℕ} (hS2 : 2 ≤ S) :
    1 / Real.sqrt ((S - 1 : ℕ) : ℝ) ≤
      ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (1 / Real.sqrt (S : ℝ)) := by
  have hS_ge : (2 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS2
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hS1_pos) (Real.sqrt_pos.mpr hS_pos),
    one_mul]
  refine le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0)
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt hS_pos.le, Real.sq_sqrt hS1_pos.le,
    show ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by linarith) 2)]
  nlinarith

private theorem pade_inv_sq_qroot_sub_one {S : ℕ} (hS2 : 2 ≤ S) :
    1 / (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ)) ≤
      ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
        (1 / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by
  have hS_ge : (2 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS2
  have hS1_pos : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hd1 : 0 < Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hS1_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS1_pos))
  have hd2 : 0 < Real.sqrt (S : ℝ) * qroot (S : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos))
  rw [mul_one_div, div_le_div_iff₀ hd1 hd2, one_mul]
  refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0)
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) hd1.le) ?_
  have hl : (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4 = (S : ℝ) ^ 3 := by
    calc
      (Real.sqrt (S : ℝ) * qroot (S : ℝ)) ^ 4
        = (Real.sqrt (S : ℝ) ^ 2) ^ 2 * qroot (S : ℝ) ^ 4 := by ring
      _ = (S : ℝ) ^ 3 := by rw [Real.sq_sqrt hS_pos.le, qroot_pow_four hS_pos.le]; ring
  have hr :
      (((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
        (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))) ^ 4 =
      ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) ^ 4 * (((S - 1 : ℕ) : ℝ) ^ 3) := by
    calc
      (((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
        (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))) ^ 4
        = ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) ^ 4 *
            ((Real.sqrt ((S - 1 : ℕ) : ℝ) ^ 2) ^ 2 * qroot ((S - 1 : ℕ) : ℝ) ^ 4) := by ring
      _ = ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) ^ 4 * (((S - 1 : ℕ) : ℝ) ^ 3) := by
          rw [Real.sq_sqrt hS1_pos.le, qroot_pow_four hS1_pos.le]; ring
  rw [hl, hr, show ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
    div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by linarith) 4)]
  have hid2 :
      (4 * (S : ℝ) - 1) ^ 4 - 256 * (S : ℝ) ^ 3 * ((S : ℝ) - 1) =
        (8 * (S : ℝ) - 1) ^ 2 + 32 * (S : ℝ) ^ 2 := by ring
  have hpos_sub : 0 ≤ ((S : ℝ) - 1) ^ 3 := pow_nonneg (by linarith) 3
  nlinarith [mul_nonneg hpos_sub
    (add_nonneg (sq_nonneg (8 * (S : ℝ) - 1)) (by positivity)),
    show (4 * (S : ℝ) - 4) ^ 4 = 256 * ((S : ℝ) - 1) ^ 4 by ring]

/-- Rationalized lower-bound components `(bhRat₁ n j, bhRat₂ n j)` of the one-step Lyapunov gain
`bhError n j - (w₁ bhError n (j + 1) + w₂ bhError (n - 1) (j - 1))`. -/
@[expose]
def bhRat₁ (n j : ℕ) : ℝ :=
  let S : ℝ := ((2 * n - j : ℕ) : ℝ)
  let m : ℝ := ((n - j : ℕ) : ℝ)
  1 - ((4 * S - 1) / (4 * S - 4)) *
    (bhWeight₁ n j * ((4 * m - 3) / (4 * m - 1)) + bhWeight₂ n j)

/-- Second rational defect profile in the black-hole recurrence contraction step. -/
@[expose]
def bhRat₂ (n j : ℕ) : ℝ :=
  let S : ℝ := ((2 * n - j : ℕ) : ℝ)
  let m : ℝ := ((n - j : ℕ) : ℝ)
  let fac : ℝ := (2 * S - 1) / (2 * S - 2)
  (1 - fac * (bhWeight₁ n j + bhWeight₂ n j)) * (m / (j : ℝ)) +
    fac * (bhWeight₁ n j / (j : ℝ) + bhWeight₂ n j / ((n : ℝ) - 1) -
      bhWeight₂ n j / ((j : ℝ) - 1))

private lemma bh_uv_coords {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (5 : ℝ) ≤ ((2 * n - j : ℕ) : ℝ) ∧
      (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) ∧
      (2 : ℝ) ≤ (j : ℝ) ∧
      0 < (4 * ((2 * n - j : ℕ) : ℝ) - 4) * ((2 * n - j : ℕ) : ℝ) *
        (2 * ((2 * n - j : ℕ) : ℝ) - 3) * ((j : ℝ) - 1) * (4 * ((n - j : ℕ) : ℝ) - 1) ∧
      ((n - j : ℕ) : ℝ) = ((n - j - 1 : ℕ) : ℝ) + 1 ∧
      (j : ℝ) = ((j - 2 : ℕ) : ℝ) + 2 ∧
      (n : ℝ) = ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 3 ∧
      ((2 * n - j : ℕ) : ℝ) = 2 * ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 4 ∧
      ((2 * n - j - 1 : ℕ) : ℝ) = 2 * ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 3 := by
  have hm1 : 1 ≤ n - j := by omega
  have hS5 : 5 ≤ 2 * n - j := by omega
  have hS_ge : (5 : ℝ) ≤ ((2 * n - j : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hS5
  have hm_ge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.one_le_cast.mpr hm1
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hd_pos : 0 < (4 * ((2 * n - j : ℕ) : ℝ) - 4) * ((2 * n - j : ℕ) : ℝ) *
      (2 * ((2 * n - j : ℕ) : ℝ) - 3) * ((j : ℝ) - 1) * (4 * ((n - j : ℕ) : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
      (by linarith)
  have hm_u : ((n - j : ℕ) : ℝ) = ((n - j - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hj_v : (j : ℝ) = ((j - 2 : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_sub hj2]
    norm_num
  have hn_uv : (n : ℝ) = ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 3 := by
    have hneq : n = (n - j) + j := by omega
    conv_lhs => rw [hneq, Nat.cast_add, hm_u, hj_v]
    ring
  have hS_uv : ((2 * n - j : ℕ) : ℝ) = 2 * ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 4 := by
    have hSeq : 2 * n - j = 2 * (n - j) + j := by omega
    conv_lhs => rw [hSeq, Nat.cast_add, Nat.cast_mul, hm_u, hj_v]
    push_cast
    ring
  have hS1_uv :
      ((2 * n - j - 1 : ℕ) : ℝ) = 2 * ((n - j - 1 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) + 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - j), Nat.cast_one, hS_uv]
    ring
  exact ⟨hS_ge, hm_ge, hj_ge, hd_pos, hm_u, hj_v, hn_uv, hS_uv, hS1_uv⟩

theorem bhRat₁_nonneg {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    0 ≤ bhRat₁ n j := by
  unfold bhRat₁
  dsimp only
  rw [bhWeight₁_eq hj2 hjn, bhWeight₂_eq hj2 hjn]
  obtain ⟨hS_ge, hm_ge, hj_ge, hden_pos, hm_u, hj_v, _, hS_uv, hS1_uv⟩ := bh_uv_coords hn4 hj2 hjn
  set m := n - j
  set S := 2 * n - j
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  set v : ℝ := ((j - 2 : ℕ) : ℝ)
  have hid :
      1 - ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
        ((4 * (m : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
          ((S : ℝ) * (2 * (S : ℝ) - 3)) * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) +
          ((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
            ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) =
      (270 + 303 * v + 113 * v ^ 2 + 14 * v ^ 3 + 576 * u + 490 * u * v +
        124 * u * v ^ 2 + 8 * u * v ^ 3 + 408 * u ^ 2 + 240 * u ^ 2 * v +
        32 * u ^ 2 * v ^ 2 + 96 * u ^ 3 + 32 * u ^ 3 * v) /
      ((4 * (S : ℝ) - 4) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) *
        (4 * (m : ℝ) - 1)) := by
    generalize hd1 : 4 * (S : ℝ) - 4 = d1
    generalize hd3 : 2 * (S : ℝ) - 3 = d3
    generalize hd4 : (j : ℝ) - 1 = d4
    generalize hd5 : 4 * (m : ℝ) - 1 = d5
    have h1 : d1 ≠ 0 := by rw [← hd1]; linarith
    have h2 : (S : ℝ) ≠ 0 := by linarith
    have h3 : d3 ≠ 0 := by rw [← hd3]; linarith
    have h4 : d4 ≠ 0 := by rw [← hd4]; linarith
    have h5 : d5 ≠ 0 := by rw [← hd5]; linarith
    field_simp [h1, h2, h3, h4, h5]
    rw [← hd1, ← hd3, ← hd4, ← hd5, hS1_uv, hm_u, hj_v, hS_uv]
    ring
  rw [hid]
  exact div_nonneg (by positivity) hden_pos.le

theorem bhRat₂_nonneg {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    0 ≤ bhRat₂ n j := by
  unfold bhRat₂
  dsimp only
  rw [bhWeight_sum_eq hj2 hjn, bhWeight₁_eq hj2 hjn, bhWeight₂_eq hj2 hjn]
  obtain ⟨hS_ge, hm_ge, hj_ge, _, hm_u, hj_v, hn_uv, hS_uv, hS1_uv⟩ := bh_uv_coords hn4 hj2 hjn
  have hn_ge : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
  set m := n - j
  set S := 2 * n - j
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  set v : ℝ := ((j - 2 : ℕ) : ℝ)
  have hden_pos :
      0 < (2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) ^ 2 *
        (j : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (pow_pos (by linarith) 2)) (by linarith)) (by linarith)
  suffices hnum :
      0 ≤ ((1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (1 - (2 * (m : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)))) *
          ((m : ℝ) / (j : ℝ)) +
        ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (((4 * (m : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
              ((S : ℝ) * (2 * (S : ℝ) - 3))) / (j : ℝ) +
            (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
              ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((n : ℝ) - 1) -
            (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
              ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((j : ℝ) - 1))) *
        ((2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) ^ 2 *
          (j : ℝ) * ((n : ℝ) - 1)) by
    exact nonneg_of_mul_nonneg_left hnum hden_pos
  have hid :
      ((1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (1 - (2 * (m : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)))) *
          ((m : ℝ) / (j : ℝ)) +
        ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (((4 * (m : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
              ((S : ℝ) * (2 * (S : ℝ) - 3))) / (j : ℝ) +
            (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
              ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((n : ℝ) - 1) -
            (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
              ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((j : ℝ) - 1))) *
        ((2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) ^ 2 *
          (j : ℝ) * ((n : ℝ) - 1)) =
      72 + 144 * v + 136 * v ^ 2 + 71 * v ^ 3 + 19 * v ^ 4 + 2 * v ^ 5 +
        246 * u + 497 * u * v + 424 * u * v ^ 2 + 176 * u * v ^ 3 +
        33 * u * v ^ 4 + 2 * u * v ^ 5 + 306 * u ^ 2 + 607 * u ^ 2 * v +
        450 * u ^ 2 * v ^ 2 + 137 * u ^ 2 * v ^ 3 + 14 * u ^ 2 * v ^ 4 +
        164 * u ^ 3 + 310 * u ^ 3 * v + 186 * u ^ 3 * v ^ 2 + 32 * u ^ 3 * v ^ 3 +
        32 * u ^ 4 + 56 * u ^ 4 * v + 24 * u ^ 4 * v ^ 2 := by
    field_simp [(show (S : ℝ) - 1 ≠ 0 by linarith), (show 2 * (S : ℝ) - 2 ≠ 0 by linarith),
      (show (S : ℝ) ≠ 0 by linarith), (show 2 * (S : ℝ) - 3 ≠ 0 by linarith),
      (show (j : ℝ) - 1 ≠ 0 by linarith), (show (j : ℝ) ≠ 0 by linarith),
      (show (n : ℝ) - 1 ≠ 0 by linarith)]
    rw [hS1_uv, hm_u, hj_v, hn_uv, hS_uv]
    ring
  rw [hid]
  positivity

/-- Core Padé reduction bounding the exact Lyapunov difference from below by
`(4 √m / (√S qroot S)) * bhRat₁ n j + (2 / √S) * bhRat₂ n j`. -/
theorem bhError_step_ge_rat {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    ((4 * Real.sqrt ((n - j : ℕ) : ℝ)) /
        (Real.sqrt ((2 * n - j : ℕ) : ℝ) * qroot ((2 * n - j : ℕ) : ℝ))) * bhRat₁ n j +
      (2 / Real.sqrt ((2 * n - j : ℕ) : ℝ)) * bhRat₂ n j ≤
      bhError n j -
        (bhWeight₁ n j * bhError n (j + 1) + bhWeight₂ n j * bhError (n - 1) (j - 1)) := by
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hS5 : 5 ≤ S := by omega
  have hw1_pos := bhWeight₁_pos hj2 hjn
  have hw2_pos := bhWeight₂_pos hj2 hjn
  have hS_next : 2 * n - (j + 1) = S - 1 := by omega
  have hS_prev : 2 * (n - 1) - (j - 1) = S - 1 := by omega
  have hm_next : n - (j + 1) = m - 1 := by omega
  have hm_prev : n - 1 - (j - 1) = m := by omega
  have hp1 := pade_sqrt_sub_one hm1
  have hpS75 := pade_inv_sq_qroot_sub_one (S := S) (by omega)
  have hg1 :
      ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) * bhRat₁ n j ≤
        (4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) -
          (bhWeight₁ n j *
              ((4 * Real.sqrt ((n - (j + 1) : ℕ) : ℝ)) /
                (Real.sqrt ((2 * n - (j + 1) : ℕ) : ℝ) *
                  qroot ((2 * n - (j + 1) : ℕ) : ℝ))) +
            bhWeight₂ n j *
              ((4 * Real.sqrt ((n - 1 - (j - 1) : ℕ) : ℝ)) /
                (Real.sqrt ((2 * (n - 1) - (j - 1) : ℕ) : ℝ) *
                  qroot ((2 * (n - 1) - (j - 1) : ℕ) : ℝ)))) := by
    rw [hm_next, hS_next, hm_prev, hS_prev]
    have hnext_le :
        (4 * Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ)) ≤
          ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
            ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) *
            ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hS_ge : (5 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS5
      calc
        (4 * Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))
          = (4 * Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (1 / (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))) :=
            div_eq_mul_one_div _ _
        _ ≤ (4 * (((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) * Real.sqrt (m : ℝ))) *
              (((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
                (1 / (Real.sqrt (S : ℝ) * qroot (S : ℝ)))) :=
            mul_le_mul (by linarith) hpS75
              (div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (qroot_nonneg _)))
              (mul_nonneg zero_le_four (mul_nonneg
                (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)))
        _ = ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
              ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) *
              ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by ring
    have hprev_le :
        (4 * Real.sqrt (m : ℝ)) /
            (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ)) ≤
          ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
            ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by
      calc
        (4 * Real.sqrt (m : ℝ)) /
            (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))
          = (4 * Real.sqrt (m : ℝ)) *
              (1 / (Real.sqrt ((S - 1 : ℕ) : ℝ) * qroot ((S - 1 : ℕ) : ℝ))) :=
            div_eq_mul_one_div _ _
        _ ≤ (4 * Real.sqrt (m : ℝ)) *
              (((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
                (1 / (Real.sqrt (S : ℝ) * qroot (S : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpS75 (by positivity)
        _ = ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
              ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) := by ring
    unfold bhRat₁
    dsimp only
    change ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) *
        (1 - ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
          (bhWeight₁ n j * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) + bhWeight₂ n j)) ≤ _
    linarith [mul_le_mul_of_nonneg_left hnext_le hw1_pos.le,
      mul_le_mul_of_nonneg_left hprev_le hw2_pos.le]
  have hpS50 := pade_inv_sqrt_sub_one (S := S) (by omega)
  set D := harmonicReal (n - 1) - harmonicReal (j - 1)
  have hD_le : D ≤ (m : ℝ) / (j : ℝ) := by
    dsimp only [D]
    have h := harmonicReal_sub_le_div (a := j) (b := n - 1) (by omega) (by omega)
    rwa [show n - 1 + 1 - j = m by omega] at h
  have hh_j : harmonicReal j = harmonicReal (j - 1) + 1 / (j : ℝ) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, harmonicReal_succ]
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  have hh_n : harmonicReal (n - 1) = harmonicReal (n - 2) + 1 / ((n : ℝ) - 1) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, harmonicReal_succ]
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    ring
  have hh_j1 : harmonicReal (j - 1) = harmonicReal (j - 2) + 1 / ((j : ℝ) - 1) := by
    conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, harmonicReal_succ]
    rw [Nat.cast_sub hj2, Nat.cast_ofNat]
    ring
  have hd_next_eq : harmonicReal (n - 1) - harmonicReal (j + 1 - 1) = D - 1 / (j : ℝ) := by
    rw [Nat.add_sub_cancel, hh_j]; dsimp only [D]; ring
  have hd_prev_eq :
      harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1) =
        D - 1 / ((n : ℝ) - 1) + 1 / ((j : ℝ) - 1) := by
    rw [show n - 1 - 1 = n - 2 by omega, show j - 1 - 1 = j - 2 by omega]
    dsimp only [D]; linarith
  have hcomb_nonneg :
      0 ≤ bhWeight₁ n j * (harmonicReal (n - 1) - harmonicReal (j + 1 - 1)) +
        bhWeight₂ n j * (harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1)) := by
    have hd1 : 0 ≤ harmonicReal (n - 1) - harmonicReal (j + 1 - 1) :=
      sub_nonneg.mpr (harmonicReal_mono (by omega))
    have hd2 : 0 ≤ harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1) :=
      sub_nonneg.mpr (harmonicReal_mono (by omega))
    positivity
  have hcD_nonpos :
      1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (bhWeight₁ n j + bhWeight₂ n j) ≤ 0 := by
    rw [bhWeight_sum_eq hj2 hjn]
    set u : ℝ := ((m - 1 : ℕ) : ℝ)
    set v : ℝ := ((j - 2 : ℕ) : ℝ)
    have hu : 0 ≤ u := Nat.cast_nonneg _
    have hv : 0 ≤ v := Nat.cast_nonneg _
    have hS_ge : (5 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr hS5
    have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
    have hden_pos :
        0 < (2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    rw [← neg_nonneg]
    suffices hnum :
        0 ≤ (-(1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (1 - (2 * (m : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))))) *
          ((2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)) by
      exact nonneg_of_mul_nonneg_left hnum hden_pos
    have hid :
        (-(1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (1 - (2 * (m : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))))) *
          ((2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)) =
        6 + 29 * v + 15 * v ^ 2 + 2 * v ^ 3 + 4 * u + 30 * u * v +
          8 * u * v ^ 2 + 8 * u ^ 2 * v := by
      field_simp [(show (S : ℝ) - 1 ≠ 0 by linarith), (show 2 * (S : ℝ) - 2 ≠ 0 by linarith),
        (show (S : ℝ) ≠ 0 by linarith), (show 2 * (S : ℝ) - 3 ≠ 0 by linarith),
        (show (j : ℝ) - 1 ≠ 0 by linarith)]
      have hm_u : (m : ℝ) = u + 1 := by
        dsimp only [u]; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      have hj_v : (j : ℝ) = v + 2 := by
        dsimp only [v]; rw [Nat.cast_sub hj2]; norm_num
      have hS_uv : (S : ℝ) = 2 * u + v + 4 := by
        have : S = 2 * m + j := by omega
        rw [this, Nat.cast_add, Nat.cast_mul, hm_u, hj_v]; push_cast; ring
      rw [hm_u, hj_v, hS_uv]
      ring
    rw [hid]
    positivity
  have hg2 :
      (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j ≤
        (2 * D) / Real.sqrt (S : ℝ) -
          (bhWeight₁ n j *
              ((2 * (harmonicReal (n - 1) - harmonicReal (j + 1 - 1))) /
                Real.sqrt ((2 * n - (j + 1) : ℕ) : ℝ)) +
            bhWeight₂ n j *
              ((2 * (harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1))) /
                Real.sqrt ((2 * (n - 1) - (j - 1) : ℕ) : ℝ))) := by
    rw [hS_next, hS_prev]
    have hcomb_step :
        bhWeight₁ n j * ((2 * (harmonicReal (n - 1) - harmonicReal (j + 1 - 1))) /
            Real.sqrt ((S - 1 : ℕ) : ℝ)) +
          bhWeight₂ n j * ((2 * (harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1))) /
            Real.sqrt ((S - 1 : ℕ) : ℝ)) ≤
        (2 / Real.sqrt (S : ℝ)) * (((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (bhWeight₁ n j * (D - 1 / (j : ℝ)) +
            bhWeight₂ n j * (D - 1 / ((n : ℝ) - 1) + 1 / ((j : ℝ) - 1)))) := by
      have hlhs_eq :
          bhWeight₁ n j * ((2 * (harmonicReal (n - 1) - harmonicReal (j + 1 - 1))) /
              Real.sqrt ((S - 1 : ℕ) : ℝ)) +
            bhWeight₂ n j * ((2 * (harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1))) /
              Real.sqrt ((S - 1 : ℕ) : ℝ)) =
          2 * (bhWeight₁ n j * (harmonicReal (n - 1) - harmonicReal (j + 1 - 1)) +
              bhWeight₂ n j * (harmonicReal (n - 1 - 1) - harmonicReal (j - 1 - 1))) *
            (1 / Real.sqrt ((S - 1 : ℕ) : ℝ)) := by ring
      rw [hlhs_eq, hd_next_eq, hd_prev_eq]
      have hm_step := mul_le_mul_of_nonneg_left hpS50
        (mul_nonneg zero_le_two hcomb_nonneg)
      rw [hd_next_eq, hd_prev_eq] at hm_step
      linarith [show 2 * (bhWeight₁ n j * (D - 1 / (j : ℝ)) +
            bhWeight₂ n j * (D - 1 / ((n : ℝ) - 1) + 1 / ((j : ℝ) - 1))) *
          (((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (1 / Real.sqrt (S : ℝ))) =
        (2 / Real.sqrt (S : ℝ)) * (((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (bhWeight₁ n j * (D - 1 / (j : ℝ)) +
            bhWeight₂ n j * (D - 1 / ((n : ℝ) - 1) + 1 / ((j : ℝ) - 1)))) by ring]
    have hcD_step :
        (1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (bhWeight₁ n j + bhWeight₂ n j)) *
            ((m : ℝ) / (j : ℝ)) ≤
          (1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (bhWeight₁ n j + bhWeight₂ n j)) * D :=
      mul_le_mul_of_nonpos_left hD_le hcD_nonpos
    unfold bhRat₂
    dsimp only
    change (2 / Real.sqrt (S : ℝ)) *
        ((1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (bhWeight₁ n j + bhWeight₂ n j)) *
            ((m : ℝ) / (j : ℝ)) +
          ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
            (bhWeight₁ n j / (j : ℝ) + bhWeight₂ n j / ((n : ℝ) - 1) -
              bhWeight₂ n j / ((j : ℝ) - 1))) ≤ _
    have hmul_cD := mul_le_mul_of_nonneg_left hcD_step
      (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (S : ℝ))
    linarith [show (2 * D) / Real.sqrt (S : ℝ) -
        (2 / Real.sqrt (S : ℝ)) * (((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
          (bhWeight₁ n j * (D - 1 / (j : ℝ)) +
            bhWeight₂ n j * (D - 1 / ((n : ℝ) - 1) + 1 / ((j : ℝ) - 1)))) =
      (2 / Real.sqrt (S : ℝ)) *
        ((1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) * (bhWeight₁ n j + bhWeight₂ n j)) * D +
          ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
            (bhWeight₁ n j / (j : ℝ) + bhWeight₂ n j / ((n : ℝ) - 1) -
              bhWeight₂ n j / ((j : ℝ) - 1))) by ring]
  unfold bhError
  change ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) * bhRat₁ n j +
      (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j ≤
    ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ)) +
      (2 * D) / Real.sqrt (S : ℝ)) - (bhWeight₁ n j * _ + bhWeight₂ n j * _)
  linarith [hg1, hg2]

/-- Exact universal polynomial lower bound `4 / 5 ≤ (4 bhRat₁ n j + 2 bhRat₂ n j) * (j - 1)`
for all `n ≥ 4, 2 ≤ j ≤ n - 1`. -/
theorem bhRat_comb_ge {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    4 / 5 ≤ (4 * bhRat₁ n j + 2 * bhRat₂ n j) * ((j : ℝ) - 1) := by
  unfold bhRat₁ bhRat₂
  dsimp only
  rw [bhWeight_sum_eq hj2 hjn, bhWeight₁_eq hj2 hjn, bhWeight₂_eq hj2 hjn]
  obtain ⟨hS_ge, hm_ge, hj_ge, _, hm_u, hj_v, hn_uv, hS_uv, hS1_uv⟩ := bh_uv_coords hn4 hj2 hjn
  have hn_ge : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn4
  set m := n - j
  set S := 2 * n - j
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  set v : ℝ := ((j - 2 : ℕ) : ℝ)
  have hden_pos :
      0 < 5 * (4 * (S : ℝ) - 4) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) *
        (4 * (m : ℝ) - 1) * (j : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith))
      (by linarith)) (by linarith)) (by linarith)) (by linarith)) (by linarith)) (by linarith)
  rw [← sub_nonneg]
  have hid :
      (4 * (1 - ((4 * (S : ℝ) - 1) / (4 * (S : ℝ) - 4)) *
            (((4 * (m : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
                ((S : ℝ) * (2 * (S : ℝ) - 3))) * ((4 * (m : ℝ) - 3) / (4 * (m : ℝ) - 1)) +
              ((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
                ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)))) +
          2 * ((1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
              (1 - (2 * (m : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)))) *
              ((m : ℝ) / (j : ℝ)) +
            ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
              (((4 * (m : ℝ) * ((2 * n - j - 1 : ℕ) : ℝ)) /
                  ((S : ℝ) * (2 * (S : ℝ) - 3))) / (j : ℝ) +
                (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
                  ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((n : ℝ) - 1) -
                (((2 * (j : ℝ) - 3) * (((2 * n - j - 1 : ℕ) : ℝ) * (j : ℝ))) /
                  ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1))) / ((j : ℝ) - 1)))) *
          ((j : ℝ) - 1) - 4 / 5 =
      (14400 + 41712 * v + 51976 * v ^ 2 + 34440 * v ^ 3 + 12580 * v ^ 4 +
        2388 * v ^ 5 + 184 * v ^ 6 + 33624 * u + 80988 * u * v +
        83060 * u * v ^ 2 + 43408 * u * v ^ 3 + 11472 * u * v ^ 4 +
        1312 * u * v ^ 5 + 32 * u * v ^ 6 + 29912 * u ^ 2 + 57796 * u ^ 2 * v +
        46000 * u ^ 2 * v ^ 2 + 16660 * u ^ 2 * v ^ 3 + 2408 * u ^ 2 * v ^ 4 +
        64 * u ^ 2 * v ^ 5 + 13392 * u ^ 3 + 22328 * u ^ 3 * v +
        14488 * u ^ 3 * v ^ 2 + 3088 * u ^ 3 * v ^ 3 + 96 * u ^ 3 * v ^ 4 +
        3520 * u ^ 4 + 7040 * u ^ 4 * v + 4800 * u ^ 4 * v ^ 2 +
        640 * u ^ 4 * v ^ 3 + 512 * u ^ 5 + 1408 * u ^ 5 * v +
        896 * u ^ 5 * v ^ 2) /
      (5 * (4 * (S : ℝ) - 4) * (S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1) *
        (4 * (m : ℝ) - 1) * (j : ℝ) * ((n : ℝ) - 1)) := by
    generalize hd1 : 4 * (S : ℝ) - 4 = d1
    generalize hd2 : 2 * (S : ℝ) - 2 = d2
    generalize hd3 : 2 * (S : ℝ) - 3 = d3
    generalize hd4 : (j : ℝ) - 1 = d4
    generalize hd5 : 4 * (m : ℝ) - 1 = d5
    generalize hd6 : (n : ℝ) - 1 = d6
    have h1 : d1 ≠ 0 := by rw [← hd1]; linarith
    have h2 : d2 ≠ 0 := by rw [← hd2]; linarith
    have hS0 : (S : ℝ) ≠ 0 := by linarith
    have h3 : d3 ≠ 0 := by rw [← hd3]; linarith
    have h4 : d4 ≠ 0 := by rw [← hd4]; linarith
    have h5 : d5 ≠ 0 := by rw [← hd5]; linarith
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    have h6 : d6 ≠ 0 := by rw [← hd6]; linarith
    field_simp [h1, h2, hS0, h3, h4, h5, hj0, h6]
    rw [← hd1, ← hd2, ← hd3, ← hd4, ← hd5, ← hd6, hS1_uv, hm_u, hj_v, hn_uv, hS_uv]
    ring
  rw [hid]
  exact div_nonneg (by positivity) hden_pos.le

/-- General positive gain `4 / (5 S (j - 1)) ≤ bhError n j - (w₁ E(n, j+1) + w₂ E(n-1, j-1))`
for all `n ≥ 4, 2 ≤ j ≤ n - 1` (used in the sharp asymptotic error squeeze). -/
theorem bhError_step_gain_general {n j : ℕ} (hn4 : 4 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    (4 / 5 : ℝ) / (((2 * n - j : ℕ) : ℝ) * ((j : ℝ) - 1)) ≤
      bhError n j -
        (bhWeight₁ n j * bhError n (j + 1) + bhWeight₂ n j * bhError (n - 1) (j - 1)) := by
  refine le_trans ?_ (bhError_step_ge_rat hn4 hj2 hjn)
  set m := n - j
  set S := 2 * n - j
  have hm1 : 1 ≤ m := by omega
  have hS5 : 5 ≤ S := by omega
  have hr1_nn := bhRat₁_nonneg hn4 hj2 hjn
  have hr2_nn := bhRat₂_nonneg hn4 hj2 hjn
  have hsqm : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num; exact hm1
  have hqS : (1 : ℝ) ≤ qroot (S : ℝ) :=
    (qroot_le_iff zero_le_one (Nat.cast_nonneg _)).mpr (by norm_num; omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj2
  have hc1 :
      (4 / (S : ℝ)) * bhRat₁ n j ≤
        ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) * bhRat₁ n j := by
    refine mul_le_mul_of_nonneg_right ?_ hr1_nn
    have hqs : Real.sqrt (S : ℝ) * qroot (S : ℝ) = (S : ℝ) / qroot (S : ℝ) := by
      have h1 : qroot (S : ℝ) ^ 2 = Real.sqrt (S : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
      have hq_ne : qroot (S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos)).ne'
      field_simp [hq_ne]; nlinarith
    rw [hqs, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hS_pos.le
  have hc2 :
      (2 / (S : ℝ)) * bhRat₂ n j ≤ (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j := by
    refine mul_le_mul_of_nonneg_right ?_ hr2_nn
    have hsqS : (1 : ℝ) ≤ Real.sqrt (S : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num; omega
    have hle : Real.sqrt (S : ℝ) ≤ (S : ℝ) := by
      conv_rhs => rw [← Real.sq_sqrt hS_pos.le]
      nlinarith
    exact div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr hS_pos) hle
  have hcomb := bhRat_comb_ge hn4 hj2 hjn
  rw [div_le_iff₀ (mul_pos hS_pos (by linarith))]
  have hm := mul_le_mul_of_nonneg_left (add_le_add hc1 hc2)
    (mul_nonneg hS_pos.le (by linarith : (0 : ℝ) ≤ (j : ℝ) - 1))
  have hlhs :
      (S : ℝ) * ((j : ℝ) - 1) * ((4 / (S : ℝ)) * bhRat₁ n j + (2 / (S : ℝ)) * bhRat₂ n j) =
        (4 * bhRat₁ n j + 2 * bhRat₂ n j) * ((j : ℝ) - 1) := by
    field_simp [hS_pos.ne']
  linarith

/-- Sharpened gain bound for `n ≥ 45, 3 ≤ j ≤ n - 1` closing `(1 + 0.9 E(n, j))` inductively
with `M₁ = 18 / 5`, `M₂ = 3` directly from `bhRat_comb_ge`. -/
theorem bhCap_step_ge45_j_ge3 {n j : ℕ} (hn45 : 45 ≤ n) (hj3 : 3 ≤ j) (hjn : j ≤ n - 1) :
    bhWeight₁ n j * (1 + (9 / 10 : ℝ) * bhError n (j + 1)) +
      bhWeight₂ n j * (1 + (9 / 10 : ℝ) * bhError (n - 1) (j - 1)) +
      (3 : ℝ) * ((bhTemplate 1 1 * bhTemplate (n - 2) (j - 1)) / (2 * (j : ℝ) * bhTemplate n j) +
        (bhTemplate 1 1 * bhTemplate (n - 1) j) / (2 * (j : ℝ) * bhTemplate n j)) +
      (18 / 5 : ℝ) * (3 : ℝ) *
        ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
            (2 * (j : ℝ) * bhTemplate n j) +
          (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
            (2 * (j : ℝ) * bhTemplate n j)) ≤
      1 + (9 / 10 : ℝ) * bhError n j := by
  set m := n - j
  set S := 2 * n - j
  have hj2 : 2 ≤ j := by omega
  have hS_ge : (46 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hn_ge : (45 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn45
  have hj_ge : (3 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj3
  have hw_le : bhWeight₁ n j + bhWeight₂ n j ≤ 1 := by
    rw [bhWeight_sum_eq hj2 hjn]
    have hd : (0 : ℝ) ≤
        (2 * ((n - j : ℕ) : ℝ)) / ((S : ℝ) * (2 * (S : ℝ) - 3) * ((j : ℝ) - 1)) :=
      div_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  have hrest_le :
      (18 / 5 : ℝ) * (3 : ℝ) *
        ((∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - 1 - r) (j - 1)) /
            (2 * (j : ℝ) * bhTemplate n j) +
          (∑ r ∈ Finset.Icc 2 (n - j), bhTemplate r 1 * bhTemplate (n - r) j) /
            (2 * (j : ℝ) * bhTemplate n j)) ≤
        (81 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) := by
    have hsm := bhSm_rest_le (by omega) hj2 hjn
    have hsp := bhSp_rest_le (by omega) hj2 hjn
    have hc1 : (3 : ℝ) / ((n : ℝ) - 3) ≤ 1 / 14 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hc2 : (45 / 32 : ℝ) / ((n : ℝ) - 2) ≤ 1 / 28 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hd_nn : (0 : ℝ) ≤ 1 / ((S : ℝ) * ((j : ℝ) - 1)) :=
      div_nonneg zero_le_one (mul_nonneg hS_pos.le (by linarith))
    have hsum :
        (3 : ℝ) / ((n : ℝ) - 3) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) +
          (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) ≤
          (3 / 28 : ℝ) * (1 / ((S : ℝ) * ((j : ℝ) - 1))) := by
      nlinarith [mul_le_mul_of_nonneg_right hc1 hd_nn, mul_le_mul_of_nonneg_right hc2 hd_nn]
    linarith [add_le_add hsm hsp, show (18 / 5 : ℝ) * 3 * ((3 / 28 : ℝ) *
      (1 / ((S : ℝ) * ((j : ℝ) - 1)))) = (81 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
  have hrat_step := bhError_step_ge_rat (by omega) hj2 hjn
  have hr1_nn := bhRat₁_nonneg (by omega) hj2 hjn
  have hr2_nn := bhRat₂_nonneg (by omega) hj2 hjn
  have hcomb := bhRat_comb_ge (by omega) hj2 hjn
  have hqS : (13 / 5 : ℝ) ≤ qroot (S : ℝ) :=
    (qroot_le_iff (by norm_num) hS_pos.le).mpr (by linarith)
  have hsqS : (27 / 4 : ℝ) ≤ Real.sqrt (S : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hS_pos.le]; linarith
  have hqs_eq : Real.sqrt (S : ℝ) * qroot (S : ℝ) = (S : ℝ) / qroot (S : ℝ) := by
    have h1 : qroot (S : ℝ) ^ 2 = Real.sqrt (S : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
    have hq_ne : qroot (S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hS_pos)).ne'
    field_simp [hq_ne]; nlinarith
  have hc2_full :
      ((27 / 2 : ℝ) / (S : ℝ)) * bhRat₂ n j ≤ (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j := by
    refine mul_le_mul_of_nonneg_right ?_ hr2_nn
    rw [div_le_div_iff₀ hS_pos (Real.sqrt_pos.mpr hS_pos)]
    have hr2 : Real.sqrt (S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
    nlinarith
  by_cases hm4 : 4 ≤ m
  · have hsm1 := bhSm1_le_ge30 (by omega) hj2 hjn
    have hsp1 := bhSp1_le (by omega) hj2 hjn
    have hsqm : (2 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num; exact hm4
    have hc1 :
        ((104 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j ≤
          ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) * bhRat₁ n j := by
      refine mul_le_mul_of_nonneg_right ?_ hr1_nn
      rw [hqs_eq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hS_pos.le
    have hc2 :
        ((52 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j ≤ (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hS_pos.le) hr2_nn).trans hc2_full
    have hgain :
        (104 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) ≤
          ((104 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j + ((52 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j := by
      rw [div_le_iff₀ (mul_pos hS_pos (by linarith))]
      have hrew :
          (((104 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j + ((52 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j) *
            ((S : ℝ) * ((j : ℝ) - 1)) =
          (26 / 5 : ℝ) * ((4 * bhRat₁ n j + 2 * bhRat₂ n j) * ((j : ℝ) - 1)) := by
        field_simp [hS_pos.ne']; ring
      rw [hrew]; linarith
    have hcomp :
        (221 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) ≤
          (9 / 10 : ℝ) * ((104 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) := by
      rw [show (9 / 10 : ℝ) * ((104 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
        (468 / 125 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg hS_pos.le (by linarith))
    linarith [hsm1, hsp1, hrest_le, hrat_step, add_le_add hc1 hc2, hgain, hcomp, hw_le,
      show (3 : ℝ) * ((1 / 6 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) +
          (1 / 2 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) +
        (81 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) =
        (221 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
  · have hm3 : m ≤ 3 := by omega
    have hm1 : 1 ≤ m := by omega
    have hsm1 := bhSm1_le_m_le3 hn45 hj2 hjn hm3
    have hsp1 := bhSp1_le_m_le3 hn45 hj2 hjn hm3
    have hsqm : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_num; exact hm1
    have hc1 :
        ((52 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j ≤
          ((4 * Real.sqrt (m : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) * bhRat₁ n j := by
      refine mul_le_mul_of_nonneg_right ?_ hr1_nn
      rw [hqs_eq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hS_pos.le
    have hc2 :
        ((26 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j ≤ (2 / Real.sqrt (S : ℝ)) * bhRat₂ n j :=
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hS_pos.le) hr2_nn).trans hc2_full
    have hgain :
        (52 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) ≤
          ((52 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j + ((26 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j := by
      rw [div_le_iff₀ (mul_pos hS_pos (by linarith))]
      have hrew :
          (((52 / 5 : ℝ) / (S : ℝ)) * bhRat₁ n j + ((26 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n j) *
            ((S : ℝ) * ((j : ℝ) - 1)) =
          (13 / 5 : ℝ) * ((4 * bhRat₁ n j + 2 * bhRat₂ n j) * ((j : ℝ) - 1)) := by
        field_simp [hS_pos.ne']; ring
      rw [hrew]; linarith
    have hcomp :
        (123 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) ≤
          (9 / 10 : ℝ) * ((52 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) := by
      rw [show (9 / 10 : ℝ) * ((52 / 25 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) =
        (234 / 125 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg hS_pos.le (by linarith))
    linarith [hsm1, hsp1, hrest_le, hrat_step, add_le_add hc1 hc2, hgain, hcomp, hw_le,
      show (3 : ℝ) * ((1 / 10 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) +
          (1 / 10 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1))) +
        (81 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) =
        (123 / 70 : ℝ) / ((S : ℝ) * ((j : ℝ) - 1)) by ring]

/-- Step bound at `j = 2` for `n ≥ 45` with `u_prev = 18 / 5` on `(n - 1, 1)`. -/
theorem bhCap_step_ge45_j2 {n : ℕ} (hn45 : 45 ≤ n) :
    bhWeight₁ n 2 * (1 + (9 / 10 : ℝ) * bhError n 3) +
      bhWeight₂ n 2 * (18 / 5 : ℝ) +
      (18 / 5 : ℝ) *
        ((bhTemplate 1 1 * bhTemplate (n - 2) 1) / (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
          (bhTemplate 1 1 * bhTemplate (n - 1) 2) / (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) +
      (18 / 5 : ℝ) ^ 2 *
        ((∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1) /
            (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
          (∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2) /
            (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) ≤
      1 + (9 / 10 : ℝ) * bhError n 2 := by
  set S := 2 * n - 2
  have hS_ge : (88 : ℝ) ≤ (S : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hn_ge : (45 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn45
  have hw_le : bhWeight₁ n 2 + bhWeight₂ n 2 ≤ 1 := by
    rw [bhWeight_sum_eq le_rfl (by omega)]
    have : (0 : ℝ) ≤ (2 * ((n - 2 : ℕ) : ℝ)) /
        ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1)) :=
      div_nonneg (by positivity) (mul_nonneg (mul_nonneg hS_pos.le (by linarith)) (by norm_num))
    linarith
  have hw2_le : bhWeight₂ n 2 ≤ (51 / 50 : ℝ) / (S : ℝ) := by
    rw [bhWeight₂_eq le_rfl (by omega)]
    have hc : ((2 * n - 2 - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - 2), Nat.cast_one]
    change ((2 * ((2 : ℕ) : ℝ) - 3) * (((2 * n - 2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) /
        ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1)) ≤ _
    rw [hc]; norm_num
    rw [div_le_div_iff₀ (mul_pos hS_pos (by linarith)) hS_pos]
    nlinarith
  have hsm1 := bhSm1_le_ge30 (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hsp1 := bhSp1_two_le (n := n) (by omega)
  have hsmr := bhSm_rest_le (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hspr := bhSp_rest_le (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hj2_sub : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hj2_sub, mul_one] at hsm1 hsmr hspr
  change _ ≤ (1 / 6 : ℝ) / (S : ℝ) at hsm1
  change _ ≤ (4 / 15 : ℝ) / (S : ℝ) at hsp1
  change _ ≤ (3 : ℝ) / ((n : ℝ) - 3) * (1 / (S : ℝ)) at hsmr
  change _ ≤ (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / (S : ℝ)) at hspr
  have hc_smr : (3 : ℝ) / ((n : ℝ) - 3) ≤ 1 / 14 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc_spr : (45 / 32 : ℝ) / ((n : ℝ) - 2) ≤ 1 / 28 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrest_tot :
      (18 / 5 : ℝ) ^ 2 *
        ((∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - 1 - r) 1) /
            (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2) +
          (∑ r ∈ Finset.Icc 2 (n - 2), bhTemplate r 1 * bhTemplate (n - r) 2) /
            (2 * ((2 : ℕ) : ℝ) * bhTemplate n 2)) ≤
        (243 / 175 : ℝ) / (S : ℝ) := by
    have hd_nn : (0 : ℝ) ≤ 1 / (S : ℝ) := by positivity
    have hsum :
        (3 : ℝ) / ((n : ℝ) - 3) * (1 / (S : ℝ)) +
          (45 / 32 : ℝ) / ((n : ℝ) - 2) * (1 / (S : ℝ)) ≤ (3 / 28 : ℝ) / (S : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hc_smr hd_nn, mul_le_mul_of_nonneg_right hc_spr hd_nn,
        show (3 / 28 : ℝ) * (1 / (S : ℝ)) = (3 / 28 : ℝ) / (S : ℝ) by ring]
    linarith [add_le_add hsmr hspr,
      show (18 / 5 : ℝ) ^ 2 * ((3 / 28 : ℝ) / (S : ℝ)) = (243 / 175 : ℝ) / (S : ℝ) by ring]
  have herr_prev_nn : 0 ≤ bhError (n - 1) 1 := bhError_nonneg (by omega)
  have hrat_step := bhError_step_ge_rat (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hr1_nn := bhRat₁_nonneg (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hr2_nn := bhRat₂_nonneg (n := n) (j := 2) (by omega) le_rfl (by omega)
  have hsqS : (46 / 5 : ℝ) ≤ Real.sqrt (S : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hS_pos.le]; linarith
  have hc2 :
      ((92 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n 2 ≤ (2 / Real.sqrt (S : ℝ)) * bhRat₂ n 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hr2_nn
    rw [div_le_div_iff₀ hS_pos (Real.sqrt_pos.mpr hS_pos)]
    have hr2 : Real.sqrt (S : ℝ) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
    nlinarith
  have ht1_nn :
      0 ≤ ((4 * Real.sqrt ((n - 2 : ℕ) : ℝ)) / (Real.sqrt (S : ℝ) * qroot (S : ℝ))) *
        bhRat₁ n 2 :=
    mul_nonneg (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (qroot_nonneg _)))
      hr1_nn
  suffices hb2 : (9 / 25 : ℝ) ≤ bhRat₂ n 2 by
    have hpen : bhWeight₂ n 2 * (18 / 5 : ℝ) ≤
        bhWeight₂ n 2 * (1 + (9 / 10 : ℝ) * bhError (n - 1) 1) +
          (663 / 250 : ℝ) / (S : ℝ) := by
      have hw2_pos := bhWeight₂_pos (n := n) (j := 2) le_rfl (by omega)
      nlinarith [hw2_le, herr_prev_nn,
        show (51 / 50 : ℝ) / (S : ℝ) * (13 / 5 : ℝ) = (663 / 250 : ℝ) / (S : ℝ) by ring]
    have hg_tot :
        (9801 / 1750 : ℝ) / (S : ℝ) ≤
          (9 / 10 : ℝ) * (((92 / 5 : ℝ) / (S : ℝ)) * bhRat₂ n 2) := by
      have hm_b2 := mul_le_mul_of_nonneg_left hb2
        (by positivity : (0 : ℝ) ≤ (9 / 10 : ℝ) * ((92 / 5 : ℝ) / (S : ℝ)))
      have hnum_cmp : (9801 / 1750 : ℝ) / (S : ℝ) ≤
          (9 / 10 : ℝ) * ((92 / 5 : ℝ) / (S : ℝ)) * (9 / 25 : ℝ) := by
        rw [show (9 / 10 : ℝ) * ((92 / 5 : ℝ) / (S : ℝ)) * (9 / 25 : ℝ) =
          (3726 / 625 : ℝ) / (S : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hS_pos.le
      linarith
    linarith [hw_le, hpen, hsm1, hsp1, hrest_tot, hrat_step, ht1_nn, hc2, hg_tot,
      show (663 / 250 : ℝ) / (S : ℝ) +
        (18 / 5 : ℝ) * ((1 / 6 : ℝ) / (S : ℝ) + (4 / 15 : ℝ) / (S : ℝ)) +
        (243 / 175 : ℝ) / (S : ℝ) = (9801 / 1750 : ℝ) / (S : ℝ) by ring]
  unfold bhRat₂; dsimp only
  rw [bhWeight_sum_eq le_rfl (by omega), bhWeight₁_eq le_rfl (by omega),
    bhWeight₂_eq le_rfl (by omega)]
  set w : ℝ := ((n - 45 : ℕ) : ℝ)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  change 9 / 25 ≤
    (1 - ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
        (1 - (2 * ((n - 2 : ℕ) : ℝ)) /
          ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1)))) *
        (((n - 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) +
      ((2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2)) *
        (((4 * ((n - 2 : ℕ) : ℝ) * ((2 * n - 2 - 1 : ℕ) : ℝ)) /
            ((S : ℝ) * (2 * (S : ℝ) - 3))) / ((2 : ℕ) : ℝ) +
          (((2 * ((2 : ℕ) : ℝ) - 3) * (((2 * n - 2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) /
            ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1))) / ((n : ℝ) - 1) -
          (((2 * ((2 : ℕ) : ℝ) - 3) * (((2 * n - 2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) /
            ((S : ℝ) * (2 * (S : ℝ) - 3) * (((2 : ℕ) : ℝ) - 1))) / (((2 : ℕ) : ℝ) - 1))
  norm_num
  have hden_pos :
      0 < 25 * (2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * 2 * ((n : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hS_pos)
      (by linarith)) (by norm_num)) (by linarith)
  rw [← sub_nonneg]
  suffices hnum :
      0 ≤ ((1 - (2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2) *
            (1 - 2 * ((n - 2 : ℕ) : ℝ) / ((S : ℝ) * (2 * (S : ℝ) - 3)))) *
            (((n - 2 : ℕ) : ℝ) / 2) +
          (2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2) *
            (4 * ((n - 2 : ℕ) : ℝ) * ((2 * n - 2 - 1 : ℕ) : ℝ) /
                ((S : ℝ) * (2 * (S : ℝ) - 3)) / 2 +
              ((2 * n - 2 - 1 : ℕ) : ℝ) * 2 / ((S : ℝ) * (2 * (S : ℝ) - 3)) / ((n : ℝ) - 1) -
              ((2 * n - 2 - 1 : ℕ) : ℝ) * 2 / ((S : ℝ) * (2 * (S : ℝ) - 3))) - 9 / 25) *
        (25 * (2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * 2 * ((n : ℝ) - 1)) by
    exact nonneg_of_mul_nonneg_left hnum hden_pos
  have hid :
      ((1 - (2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2) *
            (1 - 2 * ((n - 2 : ℕ) : ℝ) / ((S : ℝ) * (2 * (S : ℝ) - 3)))) *
            (((n - 2 : ℕ) : ℝ) / 2) +
          (2 * (S : ℝ) - 1) / (2 * (S : ℝ) - 2) *
            (4 * ((n - 2 : ℕ) : ℝ) * ((2 * n - 2 - 1 : ℕ) : ℝ) /
                ((S : ℝ) * (2 * (S : ℝ) - 3)) / 2 +
              ((2 * n - 2 - 1 : ℕ) : ℝ) * 2 / ((S : ℝ) * (2 * (S : ℝ) - 3)) / ((n : ℝ) - 1) -
              ((2 * n - 2 - 1 : ℕ) : ℝ) * 2 / ((S : ℝ) * (2 * (S : ℝ) - 3))) - 9 / 25) *
        (25 * (2 * (S : ℝ) - 2) * (S : ℝ) * (2 * (S : ℝ) - 3) * 2 * ((n : ℝ) - 1)) =
      708883308 + 67326366 * w + 2395458 * w ^ 2 + 37844 * w ^ 3 + 224 * w ^ 4 := by
    field_simp [(show (S : ℝ) - 1 ≠ 0 by linarith), (show 2 * (S : ℝ) - 2 ≠ 0 by linarith),
      (show (S : ℝ) ≠ 0 by linarith), (show 2 * (S : ℝ) - 3 ≠ 0 by linarith),
      (show (n : ℝ) - 1 ≠ 0 by linarith)]
    have hn_w : (n : ℝ) = w + 45 := by
      dsimp only [w]; rw [Nat.cast_sub hn45]; push_cast; ring
    have hm_w : ((n - 2 : ℕ) : ℝ) = w + 43 := by
      rw [Nat.cast_sub (by omega), hn_w]; push_cast; ring
    have hS_w : (S : ℝ) = 2 * w + 88 := by
      change ((2 * n - 2 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by omega), Nat.cast_mul, hn_w]; push_cast; ring
    have hS1_w : ((2 * n - 2 - 1 : ℕ) : ℝ) = 2 * w + 87 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n - 2), Nat.cast_one]
      change (S : ℝ) - 1 = _
      rw [hS_w]; ring
    rw [hS1_w, hn_w, hm_w, hS_w]
    ring
  rw [hid]
  positivity

end Papers.arxiv_2509_14763

end
