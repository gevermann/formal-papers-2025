module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.KernelBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Self-Kernel Remainder Estimates, Literal Lower-Bound Disproof, and Explicit Gershgorin Bounds

Formalizes the quantitative diagonal covariance estimate, the explicit
Gershgorin remainder `\hat{C}_{x_i}`, and the two-sided Rayleigh/eigenvalue
bounds from the proof of Theorem 4.8 (`L1270–1310`) of Kaiyuan Cui and
Fuzhou Gong (`arXiv:2510.01950v1`), together with the Case-1 disproof of the literal formula
written in `\label{lem:lowerbound}` (`L402–408`).

## Main declarations

* `cSelfConst`, `abs_sqrt_mul_kKernel_self_sub_one_le`, `abs_kKernel_self_sub_le`,
  `kKernel_self_sub_le`, `kKernel_self_le_add` (`\label{eq:cx}`, `L1283–1286`)
* `lowerboundLiteralRHS`, `lowerboundLiteralRHS_eq`, `not_lem_lowerbound_literal`,
  `not_lem_lowerbound_literal_forall` (Case-1 disproof of literal `\label{lem:lowerbound}`)
* `cHatBound`, `cHatBoundMax`, `gershgorin_cHat_ge_min_diag_sub`,
  `gershgorin_cHat_ge_sub_cHatBound`, `cHat_pos_of_mul_lt_one`, `tendsto_sqrt_mul_cHat`
  (`\label{eq:hatc}`, `L1292–1302`)
* `isHermitian_dotProduct_mulVec_le_of_rowSum_le`, `kHatMatrix_rayleigh_le`,
  `kHatMatrix_rayleigh_uplower`, `kHatMatrix_rayleigh_div_cHat_le`
-/

open Filter Set Real
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Self-kernel remainder constant `cSelfConst` and `\label{eq:cx}` (`L1273–1287`) -/

/-- Diagonal remainder constant
`C_x := 2 * (1 / x^2 + 1 / (x - 1)^2) + 2 * π^2 / 3` (`L1283`). -/
noncomputable def cSelfConst (x : ℝ) : ℝ :=
  2 * (1 / x ^ 2 + 1 / (x - 1) ^ 2) + 2 * π ^ 2 / 3

theorem cSelfConst_def :
    cSelfConst = fun x ↦ 2 * (1 / x ^ 2 + 1 / (x - 1) ^ 2) + 2 * π ^ 2 / 3 := by
  rfl

@[simp]
theorem cSelfConst_apply (x : ℝ) :
    cSelfConst x = 2 * (1 / x ^ 2 + 1 / (x - 1) ^ 2) + 2 * π ^ 2 / 3 := by
  rfl

theorem cSelfConst_pos (x : ℝ) : 0 < cSelfConst x := by
  rw [cSelfConst_apply]
  have h1 : 0 ≤ 2 * (1 / x ^ 2 + 1 / (x - 1) ^ 2) := by positivity
  have h2 : 0 < 2 * π ^ 2 / 3 := by positivity
  linarith

private lemma summable_exp_neg_succ_sq_div {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) := by
  have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ exp_neg_div_le_self (by positivity) hρ)
    ((hzeta.mul_left ρ).congr fun k ↦ by ring)

private noncomputable def diagThetaTerm (ρ x : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-(2 * (n : ℝ)) ^ 2 / (8 * ρ)) -
    Real.exp (-(2 * (n : ℝ) + 2 * x) ^ 2 / (8 * ρ))

private lemma summable_diagThetaTerm {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    Summable (diagThetaTerm ρ x) := by
  have hs1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ)) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 0 (by positivity : 0 < 2 * ρ)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_zero]; congr 1; field_simp; ring
  have hs2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + 2 * x) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-x) (by positivity : 0 < 2 * ρ)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  exact hs1.sub hs2

private lemma diagThetaTerm_pos_tail_le {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    |∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1)| ≤ π ^ 2 * ρ / 3 := by
  have hs := summable_diagThetaTerm hρ x
  have hs_pos : Summable fun k : ℕ ↦ diagThetaTerm ρ x ((k : ℤ) + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hs_exp := summable_exp_neg_succ_sq_div (by positivity : 0 < 2 * ρ)
  have hbd : ∀ k : ℕ, ‖diagThetaTerm ρ x ((k : ℤ) + 1)‖ ≤
      Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := fun k ↦ by
    rw [Real.norm_eq_abs]; dsimp [diagThetaTerm]; push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.exp (-(2 * ((k : ℝ) + 1) + 2 * x) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(2 * ((k : ℝ) + 1)) ^ 2 / (8 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have h2 : Real.exp (-(2 * ((k : ℝ) + 1)) ^ 2 / (8 * ρ)) =
        Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := by
      congr 1; field_simp; ring
    linarith [Real.exp_pos (-(2 * ((k : ℝ) + 1) + 2 * x) ^ 2 / (8 * ρ))]
  rw [← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1)‖
      ≤ ∑' k : ℕ, ‖diagThetaTerm ρ x ((k : ℤ) + 1)‖ := norm_tsum_le_tsum_norm hs_pos.norm
    _ ≤ ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) :=
        hs_pos.norm.tsum_le_tsum hbd hs_exp
    _ ≤ π ^ 2 * (2 * ρ) / 6 := tsum_exp_neg_succ_sq_div_le_bound (by positivity)
    _ = π ^ 2 * ρ / 3 := by ring

private lemma diagThetaTerm_neg_tail_le {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))| ≤ π ^ 2 * ρ / 3 := by
  have hs := summable_diagThetaTerm hρ x
  have hs_neg : Summable fun k : ℕ ↦ diagThetaTerm ρ x (-((k : ℤ) + 2)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hs_exp := summable_exp_neg_succ_sq_div (by positivity : 0 < 2 * ρ)
  have hbd : ∀ k : ℕ, ‖diagThetaTerm ρ x (-((k : ℤ) + 2))‖ ≤
      Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := fun k ↦ by
    rw [Real.norm_eq_abs]; dsimp [diagThetaTerm]; push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.exp (-(2 * -((k : ℝ) + 2)) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(2 * -((k : ℝ) + 2) + 2 * x) ^ 2 / (8 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have h2 : Real.exp (-(2 * -((k : ℝ) + 2) + 2 * x) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hsq : 4 * ((k : ℝ) + 1) ^ 2 ≤ (2 * -((k : ℝ) + 2) + 2 * x) ^ 2 := by
        nlinarith [hx.1, hx.2]
      have hd := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * ρ)
      rwa [show 4 * ((k : ℝ) + 1) ^ 2 / (8 * ρ) = ((k : ℝ) + 1) ^ 2 / (2 * ρ) by
        field_simp; ring] at hd
    linarith [Real.exp_pos (-(2 * -((k : ℝ) + 2)) ^ 2 / (8 * ρ))]
  rw [← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))‖
      ≤ ∑' k : ℕ, ‖diagThetaTerm ρ x (-((k : ℤ) + 2))‖ := norm_tsum_le_tsum_norm hs_neg.norm
    _ ≤ ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) :=
        hs_neg.norm.tsum_le_tsum hbd hs_exp
    _ ≤ π ^ 2 * (2 * ρ) / 6 := tsum_exp_neg_succ_sq_div_le_bound (by positivity)
    _ = π ^ 2 * ρ / 3 := by ring

/-- Short-time diagonal estimate `|√(8πρ) K(ρ, x, x) - 1| ≤ C_x ρ` (`L1281`). -/
theorem abs_sqrt_mul_kKernel_self_sub_one_le {ρ x : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |Real.sqrt (8 * π * ρ) * kKernel ρ x x - 1| ≤ cSelfConst x * ρ := by
  have h8πρ : 0 < 8 * π * ρ := by positivity
  have hsqrt : Real.sqrt (8 * π * ρ) * (8 * π * ρ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h8πρ]; norm_num
  rw [kKernel_eq_theta_sum hρ x x, ← mul_assoc, hsqrt, one_mul]
  have hsum_eq : (∑' n : ℤ,
      (Real.exp (-(2 * (n : ℝ) + x - x) ^ 2 / (8 * ρ)) -
        Real.exp (-(2 * (n : ℝ) + x + x) ^ 2 / (8 * ρ)))) =
      ∑' n : ℤ, diagThetaTerm ρ x n := by
    refine tsum_congr fun n ↦ ?_
    dsimp [diagThetaTerm]; congr 3 <;> ring
  rw [hsum_eq, tsum_int_split_zero_neg_one (diagThetaTerm ρ x) (summable_diagThetaTerm hρ x)]
  have hf0 : diagThetaTerm ρ x 0 = 1 - Real.exp (-x ^ 2 / (2 * ρ)) := by
    dsimp [diagThetaTerm]
    simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, zero_add]
    congr 2; field_simp; ring
  have hf0_bd : |diagThetaTerm ρ x 0 - 1| ≤ 2 * (1 / x ^ 2) * ρ := by
    rw [hf0, show 1 - Real.exp (-x ^ 2 / (2 * ρ)) - 1 = -Real.exp (-x ^ 2 / (2 * ρ)) by ring,
      abs_neg, abs_of_pos (Real.exp_pos _)]
    have hle := exp_neg_div_le_self (sq_pos_of_pos hx.1) (by positivity : 0 < 2 * ρ)
    refine hle.trans_eq ?_
    field_simp
  have hfn1_bd : |diagThetaTerm ρ x (-1)| ≤ 2 * (1 / (x - 1) ^ 2) * ρ := by
    dsimp [diagThetaTerm]
    simp only [Int.cast_neg, Int.cast_one]
    have h1 : Real.exp (-(2 * (-1 : ℝ)) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(2 * (-1 : ℝ) + 2 * x) ^ 2 / (8 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have h2 : Real.exp (-(2 * (-1 : ℝ) + 2 * x) ^ 2 / (8 * ρ)) -
        Real.exp (-(2 * (-1 : ℝ)) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(x - 1) ^ 2 / (2 * ρ)) := by
      have heq : -(2 * (-1 : ℝ) + 2 * x) ^ 2 / (8 * ρ) = -(x - 1) ^ 2 / (2 * ρ) := by
        field_simp; ring
      rw [heq]
      linarith [Real.exp_pos (-(2 * (-1 : ℝ)) ^ 2 / (8 * ρ))]
    have hle := exp_neg_div_le_self (sq_pos_of_pos (sub_pos.mpr hx.2))
      (by positivity : 0 < 2 * ρ)
    rw [show (1 - x) ^ 2 = (x - 1) ^ 2 by ring] at hle
    exact h2.trans (hle.trans_eq (by field_simp))
  have hpos := diagThetaTerm_pos_tail_le hρ hx.1
  have hneg := diagThetaTerm_neg_tail_le hρ hx
  have hsplit : diagThetaTerm ρ x 0 + diagThetaTerm ρ x (-1) +
      (∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) +
        ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))) - 1 =
      (diagThetaTerm ρ x 0 - 1) + diagThetaTerm ρ x (-1) +
        (∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) +
          ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))) := by ring
  rw [hsplit]
  have htri : |(diagThetaTerm ρ x 0 - 1) + diagThetaTerm ρ x (-1) +
      (∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) +
        ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2)))| ≤
      |diagThetaTerm ρ x 0 - 1| + |diagThetaTerm ρ x (-1)| +
        (|∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1)| +
          |∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))|) := by
    calc |(diagThetaTerm ρ x 0 - 1) + diagThetaTerm ρ x (-1) +
          (∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) +
            ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2)))|
        ≤ |(diagThetaTerm ρ x 0 - 1) + diagThetaTerm ρ x (-1)| +
            |∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) +
              ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))| := abs_add_le _ _
      _ ≤ (|diagThetaTerm ρ x 0 - 1| + |diagThetaTerm ρ x (-1)|) +
            (|∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1)| +
              |∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2))|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
  rw [cSelfConst_apply]
  linarith [hf0_bd, hfn1_bd, hpos, hneg]

/-- Diagonal upper bound `K(ρ, x, x) ≤ (8πρ)^(-1/2) (x² / (2ρ) + π² ρ / 3)` for `x ∈ (0, 1)`. -/
theorem kKernel_self_le_theta_upper {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    kKernel ρ x x ≤ (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * (x ^ 2 / (2 * ρ) + π ^ 2 * ρ / 3) := by
  rw [kKernel_eq_theta_sum hρ x x]
  have hsum_eq : (∑' n : ℤ,
      (Real.exp (-(2 * (n : ℝ) + x - x) ^ 2 / (8 * ρ)) -
        Real.exp (-(2 * (n : ℝ) + x + x) ^ 2 / (8 * ρ)))) =
      ∑' n : ℤ, diagThetaTerm ρ x n := by
    refine tsum_congr fun n ↦ ?_
    dsimp [diagThetaTerm]; congr 3 <;> ring
  rw [hsum_eq, tsum_int_split_zero_neg_one (diagThetaTerm ρ x) (summable_diagThetaTerm hρ x)]
  have hf0 : diagThetaTerm ρ x 0 ≤ x ^ 2 / (2 * ρ) := by
    dsimp [diagThetaTerm]
    simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, zero_add]
    have h1 := Real.add_one_le_exp (-(x ^ 2 / (2 * ρ)))
    rw [show -(2 * x) ^ 2 / (8 * ρ) = -(x ^ 2 / (2 * ρ)) by field_simp; ring]
    linarith
  have hfn1 : diagThetaTerm ρ x (-1) ≤ 0 := by
    dsimp [diagThetaTerm]
    simp only [Int.cast_neg, Int.cast_one, sub_nonpos, Real.exp_le_exp, neg_div, neg_div,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) (by positivity)
  have hpos : ∑' k : ℕ, diagThetaTerm ρ x ((k : ℤ) + 1) ≤ π ^ 2 * ρ / 3 :=
    (le_abs_self _).trans (diagThetaTerm_pos_tail_le hρ hx.1)
  have hneg : ∑' k : ℕ, diagThetaTerm ρ x (-((k : ℤ) + 2)) ≤ 0 := by
    refine tsum_nonpos fun k ↦ ?_
    dsimp [diagThetaTerm]; push_cast
    rw [sub_nonpos, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) (by positivity)
  refine mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)

/-- Two-sided diagonal bound `\label{eq:cx}` (`L1286`):
`|K(ρ, x, x) - (8πρ)^(-1/2)| ≤ (C_x / √(8π)) √ρ`. -/
theorem abs_kKernel_self_sub_le {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |kKernel ρ x x - (8 * π * ρ) ^ (-(1 / 2 : ℝ))| ≤
      cSelfConst x / Real.sqrt (8 * π) * Real.sqrt ρ := by
  have h8π : 0 < 8 * π := by positivity
  have h8πρ : 0 < 8 * π * ρ := by positivity
  have hs8πρ : 0 < Real.sqrt (8 * π * ρ) := Real.sqrt_pos.mpr h8πρ
  have hinv_eq : (Real.sqrt (8 * π * ρ))⁻¹ = (8 * π * ρ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h8πρ.le]
  have hmul := mul_le_mul_of_nonneg_left (abs_sqrt_mul_kKernel_self_sub_one_le hρ hx)
    (inv_nonneg.mpr hs8πρ.le)
  have hlhs : (Real.sqrt (8 * π * ρ))⁻¹ * |Real.sqrt (8 * π * ρ) * kKernel ρ x x - 1| =
      |kKernel ρ x x - (8 * π * ρ) ^ (-(1 / 2 : ℝ))| := by
    rw [← abs_of_pos (inv_pos.mpr hs8πρ), ← abs_mul, mul_sub, mul_one, ← mul_assoc,
      inv_mul_cancel₀ hs8πρ.ne', one_mul, hinv_eq]
  have hrhs : (Real.sqrt (8 * π * ρ))⁻¹ * (cSelfConst x * ρ) =
      cSelfConst x / Real.sqrt (8 * π) * Real.sqrt ρ := by
    have hr : (Real.sqrt ρ)⁻¹ * ρ = Real.sqrt ρ := by
      calc (Real.sqrt ρ)⁻¹ * ρ
          = (Real.sqrt ρ)⁻¹ * (Real.sqrt ρ * Real.sqrt ρ) := by
            congr 1; exact (Real.mul_self_sqrt hρ.le).symm
        _ = Real.sqrt ρ := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hρ).ne', one_mul]
    rw [Real.sqrt_mul h8π.le ρ, mul_inv]
    calc (Real.sqrt (8 * π))⁻¹ * (Real.sqrt ρ)⁻¹ * (cSelfConst x * ρ)
        = cSelfConst x * (Real.sqrt (8 * π))⁻¹ * ((Real.sqrt ρ)⁻¹ * ρ) := by ring
      _ = cSelfConst x / Real.sqrt (8 * π) * Real.sqrt ρ := by rw [hr]; ring
  rwa [hlhs, hrhs] at hmul

/-- Lower half of `\label{eq:cx}` (`L1286`):
`(8πρ)^(-1/2) - (C_x / √(8π)) √ρ ≤ K(ρ, x, x)`. -/
theorem kKernel_self_sub_le {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cSelfConst x / Real.sqrt (8 * π) * Real.sqrt ρ ≤
      kKernel ρ x x := by
  have h := (abs_sub_le_iff.mp (abs_kKernel_self_sub_le hρ hx)).2
  linarith

/-- Upper half of `\label{eq:cx}` (`L1286`):
`K(ρ, x, x) ≤ (8πρ)^(-1/2) + (C_x / √(8π)) √ρ`. -/
theorem kKernel_self_le_add {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    kKernel ρ x x ≤
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cSelfConst x / Real.sqrt (8 * π) * Real.sqrt ρ := by
  have h := (abs_sub_le_iff.mp (abs_kKernel_self_sub_le hρ hx)).1
  linarith

/-- Diagonal positivity for sufficiently small `ρ` (`C_x ρ < 1`). -/
theorem kKernel_self_pos_of_mul_lt_one {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hsmall : cSelfConst x * ρ < 1) :
    0 < kKernel ρ x x := by
  have h := (abs_sub_le_iff.mp (abs_sqrt_mul_kKernel_self_sub_one_le hρ hx)).2
  have hprod : 0 < Real.sqrt (8 * π * ρ) * kKernel ρ x x := by linarith
  exact pos_of_mul_pos_right hprod (Real.sqrt_nonneg _)

/-! ### 2. Literal `\label{lem:lowerbound}` (`L402–408`) Case-1 Disproof -/

/-- Literal right-hand side of `\label{eq:lowerbound}` (`L405–406`, `L414–415`), using `8ρ` in
the diagonal theta sum instead of `2ρ`, omitting `|·|` around off-diagonal `K(x_i, x_j)`, and
asserting the bound for every row `i`. -/
noncomputable def lowerboundLiteralRHS {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' k : {k : ℤ // k ≠ 0},
        (Real.exp (-((k : ℤ) : ℝ) ^ 2 / (8 * ρ)) -
          Real.exp (-(((k : ℤ) : ℝ) + x i) ^ 2 / (8 * ρ))) -
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑ j ∈ Finset.univ.erase i, ∑' k : ℤ,
        (Real.exp (-(2 * (k : ℝ) + x j - x i) ^ 2 / (8 * ρ)) -
          Real.exp (-(2 * (k : ℝ) + x j + x i) ^ 2 / (8 * ρ)))

theorem lowerboundLiteralRHS_def {n : ℕ} :
    @lowerboundLiteralRHS n = fun ρ x i ↦
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          ∑' k : {k : ℤ // k ≠ 0},
            (Real.exp (-((k : ℤ) : ℝ) ^ 2 / (8 * ρ)) -
              Real.exp (-(((k : ℤ) : ℝ) + x i) ^ 2 / (8 * ρ))) -
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          ∑ j ∈ Finset.univ.erase i, ∑' k : ℤ,
            (Real.exp (-(2 * (k : ℝ) + x j - x i) ^ 2 / (8 * ρ)) -
              Real.exp (-(2 * (k : ℝ) + x j + x i) ^ 2 / (8 * ρ))) := by
  rfl

@[simp]
theorem lowerboundLiteralRHS_apply {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    lowerboundLiteralRHS ρ x i =
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          ∑' k : {k : ℤ // k ≠ 0},
            (Real.exp (-((k : ℤ) : ℝ) ^ 2 / (8 * ρ)) -
              Real.exp (-(((k : ℤ) : ℝ) + x i) ^ 2 / (8 * ρ))) -
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          ∑ j ∈ Finset.univ.erase i, ∑' k : ℤ,
            (Real.exp (-(2 * (k : ℝ) + x j - x i) ^ 2 / (8 * ρ)) -
              Real.exp (-(2 * (k : ℝ) + x j + x i) ^ 2 / (8 * ρ))) := by
  rfl

/-- Exact evaluation of `lowerboundLiteralRHS` for `0 < ρ`, exposing both the `8ρ` vs `2ρ`
rescaling in the diagonal sum and the missing `|·|` in the off-diagonal sum. -/
theorem lowerboundLiteralRHS_eq {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x : Fin n → ℝ) (i : Fin n) :
    lowerboundLiteralRHS ρ x i =
      2 * kKernel (4 * ρ) (x i) (x i) - ∑ j ∈ Finset.univ.erase i, kKernel ρ (x i) (x j) := by
  rw [lowerboundLiteralRHS_apply]
  let g : ℤ → ℝ := fun k ↦
    Real.exp (-(k : ℝ) ^ 2 / (8 * ρ)) - Real.exp (-((k : ℝ) + x i) ^ 2 / (8 * ρ))
  have hs1 : Summable fun k : ℤ ↦ Real.exp (-(k : ℝ) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 0 (by positivity : 0 < 8 * ρ)
    refine h.congr fun k ↦ ?_
    simp only [pow_zero, one_mul, sub_zero]
  have hs2 : Summable fun k : ℤ ↦ Real.exp (-((k : ℝ) + x i) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-x i) (by positivity : 0 < 8 * ρ)
    refine h.congr fun k ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]
  have hsg : Summable g := hs1.sub hs2
  have hsub : ∑' k : {k : ℤ // k ≠ 0}, g k = ∑' k : ℤ, (if k = 0 then 0 else g k) := by
    change ∑' k : ({k : ℤ | k ≠ 0} : Set ℤ), g k = _
    rw [tsum_subtype {k : ℤ | k ≠ 0} g]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [Set.indicator, hk]
  have hsplit := hsg.tsum_eq_add_tsum_ite 0
  have hg0 : g 0 = 1 - Real.exp (-(x i) ^ 2 / (8 * ρ)) := by
    dsimp [g]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero, zero_add]
  have hdiag_sum : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
        ∑' k : {k : ℤ // k ≠ 0},
          (Real.exp (-((k : ℤ) : ℝ) ^ 2 / (8 * ρ)) -
            Real.exp (-(((k : ℤ) : ℝ) + x i) ^ 2 / (8 * ρ))) =
      2 * kKernel (4 * ρ) (x i) (x i) := by
    change (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * ∑' k : {k : ℤ // k ≠ 0}, g k = _
    rw [hsub]
    have hcombine : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) -
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i) ^ 2 / (8 * ρ)) +
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * ∑' k : ℤ, (if k = 0 then 0 else g k) =
        (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * (g 0 + ∑' k : ℤ, (if k = 0 then 0 else g k)) := by
      rw [hg0]; ring
    rw [hcombine, ← hsplit, kKernel_eq_theta_sum (by positivity : 0 < 4 * ρ) (x i) (x i)]
    have h8πρ_nn : 0 ≤ 8 * π * ρ := by positivity
    have hpref : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) = 2 * (8 * π * (4 * ρ)) ^ (-(1 / 2 : ℝ)) := by
      rw [show 8 * π * (4 * ρ) = 4 * (8 * π * ρ) by ring,
        Real.mul_rpow (by norm_num) h8πρ_nn,
        show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num]
      ring
    rw [hpref, mul_assoc]
    congr 2
    refine tsum_congr fun k ↦ ?_
    dsimp [g]; congr 2 <;> ring
  have hoff_sum : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑ j ∈ Finset.univ.erase i, ∑' k : ℤ,
        (Real.exp (-(2 * (k : ℝ) + x j - x i) ^ 2 / (8 * ρ)) -
          Real.exp (-(2 * (k : ℝ) + x j + x i) ^ 2 / (8 * ρ))) =
      ∑ j ∈ Finset.univ.erase i, kKernel ρ (x i) (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kKernel_eq_theta_sum hρ (x i) (x j)]
  rw [hdiag_sum, hoff_sum]

/-- For `n = 1`, `lowerboundLiteralRHS ρ ![x] 0 = 2 * K(4ρ, x, x)` (`L413–415` `8ρ` vs `2ρ`). -/
theorem lowerboundLiteralRHS_singleton_eq {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    lowerboundLiteralRHS ρ ![x] 0 = 2 * kKernel (4 * ρ) x x := by
  rw [lowerboundLiteralRHS_eq hρ ![x] 0]
  have he : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [he, Finset.sum_empty, sub_zero]
  rfl

/-- Concrete discrepancy in the `L413–415` identity even for `n = 1`:
`lowerboundLiteralRHS 1 ![1/2] 0 < K(1, 1/2, 1/2)`. -/
theorem lowerboundLiteralRHS_singleton_lt :
    lowerboundLiteralRHS 1 ![1 / 2] 0 < kKernel 1 (1 / 2) (1 / 2) := by
  rw [lowerboundLiteralRHS_singleton_eq one_pos (1 / 2)]
  have h1 : (2 : ℝ) * Real.exp (-2 * π ^ 2) ≤ kKernel 1 (1 / 2) (1 / 2) := by
    rw [kKernel_eq_tsum_sine one_pos]
    have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
        Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 1) := by
      refine Summable.of_norm_bounded
        ((summable_exp_neg_dirichletEig (by norm_num : (0 : ℝ) < 2)).mul_left 2) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _)]
      calc 2 * |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| *
            |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| * Real.exp (-2 * dirichletEig k * 1)
          ≤ 2 * 1 * 1 * Real.exp (-2 * dirichletEig k * 1) := by
            gcongr <;> exact Real.abs_sin_le_one _
        _ = 2 * Real.exp (-dirichletEig k * 2) := by ring_nf
    rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : 2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) * Real.exp (-2 * dirichletEig 0 * 1) =
        2 * Real.exp (-2 * π ^ 2) := by
      rw [Nat.cast_zero, zero_add, one_mul, show π * (1 / 2 : ℝ) = π / 2 by ring,
        Real.sin_pi_div_two, dirichletEig_apply]
      norm_num
    have htail_nn : 0 ≤ ∑' k : ℕ, 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
          Real.exp (-2 * dirichletEig (k + 1) * 1) := by
      refine tsum_nonneg fun k ↦ ?_
      rw [show 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
          Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
            Real.exp (-2 * dirichletEig (k + 1) * 1) =
          2 * (Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2))) ^ 2 *
            Real.exp (-2 * dirichletEig (k + 1) * 1) by ring]
      positivity
    linarith
  have hpi3 : (3 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hpi4 : π < (32 / 10 : ℝ) := by linarith [Real.pi_lt_d2]
  have h4_sine : 2 * kKernel 4 (1 / 2) (1 / 2) ≤ 5 * Real.exp (-8 * π ^ 2) := by
    rw [kKernel_eq_tsum_sine (by norm_num)]
    let r : ℝ := Real.exp (-24 * π ^ 2)
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hexp24 : r < 1 / 10 := by
      have h24 : 10 < 24 * π ^ 2 := by nlinarith
      have he : 10 < Real.exp (24 * π ^ 2) := by
        linarith [Real.add_one_lt_exp (by linarith : (24 * π ^ 2 : ℝ) ≠ 0)]
      dsimp [r]
      rw [show (-24 * π ^ 2 : ℝ) = -(24 * π ^ 2) by ring, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he
    have hr_lt1 : r < 1 := hexp24.trans (by norm_num)
    have hbd : ∀ k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
        Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 4) ≤
        2 * Real.exp (-8 * π ^ 2) * r ^ k := fun k ↦ by
      have hsin : 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
          Real.sin (((k : ℝ) + 1) * π * (1 / 2)) ≤ 2 := by
        have hs1 := Real.sin_le_one (((k : ℝ) + 1) * π * (1 / 2))
        have hs2 := Real.neg_one_le_sin (((k : ℝ) + 1) * π * (1 / 2))
        nlinarith [sq_nonneg (Real.sin (((k : ℝ) + 1) * π * (1 / 2)))]
      have hexp : Real.exp (-2 * dirichletEig k * 4) ≤ Real.exp (-8 * π ^ 2) * r ^ k := by
        rw [show r ^ k = Real.exp (-24 * π ^ 2 * (k : ℝ)) by
          dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring, ← Real.exp_add, Real.exp_le_exp,
          dirichletEig_apply]
        have hpoly : 3 * (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
          rcases k with _ | k <;> [norm_num; (push_cast; nlinarith)]
        nlinarith [sq_nonneg π]
      calc 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
            Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 4)
          ≤ 2 * Real.exp (-2 * dirichletEig k * 4) :=
            mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le
        _ ≤ 2 * (Real.exp (-8 * π ^ 2) * r ^ k) := by gcongr
        _ = 2 * Real.exp (-8 * π ^ 2) * r ^ k := by ring
    have hgeo : Summable fun k : ℕ ↦ 2 * Real.exp (-8 * π ^ 2) * r ^ k :=
      (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
    have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
        Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 4) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) hbd hgeo
      rw [show 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
          Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 4) =
          2 * (Real.sin (((k : ℝ) + 1) * π * (1 / 2))) ^ 2 *
            Real.exp (-2 * dirichletEig k * 4) by ring]
      positivity
    have hinv : (1 - r)⁻¹ ≤ (9 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    calc 2 * ∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
          Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 4)
        ≤ 2 * ∑' k : ℕ, 2 * Real.exp (-8 * π ^ 2) * r ^ k :=
          mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hbd hgeo) (by norm_num)
      _ = 2 * (2 * Real.exp (-8 * π ^ 2) * (1 - r)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
      _ ≤ 2 * (2 * Real.exp (-8 * π ^ 2) * (9 / 10 : ℝ)⁻¹) := by gcongr
      _ ≤ 5 * Real.exp (-8 * π ^ 2) := by
          have : 0 ≤ Real.exp (-8 * π ^ 2) := (Real.exp_pos _).le
          linarith
  have h6 : Real.exp (-6 * π ^ 2) < 1 / 10 := by
    have h6pi : 10 < 6 * π ^ 2 := by nlinarith
    have he : 10 < Real.exp (6 * π ^ 2) := by
      linarith [Real.add_one_lt_exp (by linarith : (6 * π ^ 2 : ℝ) ≠ 0)]
    rw [show (-6 * π ^ 2 : ℝ) = -(6 * π ^ 2) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  have h8eq : Real.exp (-8 * π ^ 2) = Real.exp (-2 * π ^ 2) * Real.exp (-6 * π ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2pos : 0 < Real.exp (-2 * π ^ 2) := Real.exp_pos _
  nlinarith

/-- Case-1 disproof of the literal inequality `\label{lem:lowerbound}` (`L402–408`) on genuine
`(ρ, x)` (`ρ = 1 / 1600`, `x = ![1 / 2, 1 / 1000]`). -/
theorem not_lem_lowerbound_literal :
    let ρ : ℝ := 1 / 1600
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 1000]
    0 < ρ ∧ (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧ ¬ (lowerboundLiteralRHS ρ x 0 ≤ cHat ρ x) := by
  intro ρ x
  have hρ : 0 < ρ := by dsimp [ρ]; norm_num
  have hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [x] <;> norm_num
  refine ⟨hρ, hx, fun hle ↦ ?_⟩
  have hpi3 : 3 < π := by linarith [Real.pi_gt_d2]
  have hpi4 : π < 32 / 10 := by linarith [Real.pi_lt_d2]
  have hs8pi_lo : 48 / 10 < Real.sqrt (8 * π) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hs8pi_hi : Real.sqrt (8 * π) < 51 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hlit_eq : lowerboundLiteralRHS ρ x 0 =
      2 * kKernel (4 * ρ) (1 / 2) (1 / 2) - kKernel ρ (1 / 2) (1 / 1000) := by
    rw [lowerboundLiteralRHS_eq hρ x 0]
    have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [he, Finset.sum_singleton]
    rfl
  have hk4 : (36 / 10 : ℝ) ≤ kKernel (4 * ρ) (1 / 2) (1 / 2) := by
    have h4ρ : 0 < 4 * ρ := by positivity
    have hlow := kKernel_self_sub_le h4ρ (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    have hrpow : (8 * π * (4 * ρ)) ^ (-(1 / 2 : ℝ)) = 20 / Real.sqrt (8 * π) := by
      have hs400 : Real.sqrt 400 = 20 := by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 8 * π * (4 * ρ) = 8 * π / 400 by dsimp [ρ]; ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        hs400, inv_div]
    have h20 : (39 / 10 : ℝ) ≤ 20 / Real.sqrt (8 * π) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hc_le : cSelfConst (1 / 2) ≤ 23 := by
      rw [cSelfConst_apply]; nlinarith
    have hs4ρ : Real.sqrt (4 * ρ) = 1 / 20 := by
      rw [show 4 * ρ = (1 / 20) ^ 2 by dsimp [ρ]; norm_num, Real.sqrt_sq (by norm_num)]
    have hrem : cSelfConst (1 / 2) / Real.sqrt (8 * π) * Real.sqrt (4 * ρ) ≤ 3 / 10 := by
      rw [hs4ρ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hoff : |kKernel ρ (1 / 2) (1 / 1000)| ≤ 1 / 2 := by
    have hx0 : x 0 = 1 / 2 := rfl
    have hx1 : x 1 = 1 / 1000 := rfl
    have hbd := abs_kKernel_le_sharp hρ (hx 0) (hx 1)
    rw [hx0, hx1] at hbd
    have hexp : Real.exp (-((1 / 1000 : ℝ) - 1 / 2) ^ 2 / (8 * ρ)) ≤ 40 * ρ := by
      have ha : (0 : ℝ) < (1 / 1000 - 1 / 2) ^ 2 := by norm_num
      have h1 := exp_neg_div_le_self ha (by positivity : 0 < 8 * ρ)
      have h2 : 8 * ρ / ((1 / 1000 : ℝ) - 1 / 2) ^ 2 ≤ 8 * ρ / (1 / 5) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      linarith
    have hrpow : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) = 40 / Real.sqrt (8 * π) := by
      rw [show 8 * π * ρ = 8 * π / 1600 by dsimp [ρ]; ring]
      have hs1600 : Real.sqrt 1600 = 40 := by
        rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        hs1600, inv_div]
    have h40 : 40 / Real.sqrt (8 * π) ≤ 9 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hr_half : ρ ^ (1 / 2 : ℝ) = 1 / 40 := by
      rw [← Real.sqrt_eq_rpow, show ρ = (1 / 40) ^ 2 by dsimp [ρ]; norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hpi32 : π ^ (3 / 2 : ℝ) < 7 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hspi : Real.sqrt π < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
      nlinarith
    have hpi_nn : 0 ≤ π ^ (3 / 2 : ℝ) := by positivity
    have hterm1 : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((1 / 1000 : ℝ) - 1 / 2) ^ 2 / (8 * ρ)) ≤ 9 / 40 := by
      have hprod : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((1 / 1000 : ℝ) - 1 / 2) ^ 2 / (8 * ρ)) ≤ 9 * (40 * ρ) := by
        rw [hrpow]
        exact mul_le_mul h40 hexp (Real.exp_pos _).le (by norm_num)
      have hval : 9 * (40 * ρ) = 9 / 40 := by dsimp [ρ]; norm_num
      linarith
    have hterm2 : Real.sqrt 2 * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 ≤ 1 / 10 := by
      rw [hr_half]
      nlinarith
    linarith
  have hc_diag : cHat ρ x ≤ kKernel ρ (1 / 1000) (1 / 1000) := cHat_le_diag ρ x 1
  have hk_diag : kKernel ρ (1 / 1000) (1 / 1000) ≤ 1 / 10 := by
    have hx1 : x 1 = 1 / 1000 := rfl
    have hup := kKernel_self_le_theta_upper hρ (hx 1)
    rw [hx1] at hup
    have hrpow : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) ≤ 9 := by
      rw [show 8 * π * ρ = 8 * π / 1600 by dsimp [ρ]; ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        show Real.sqrt 1600 = 40 by
          rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        inv_div, div_le_iff₀ (by linarith)]
      linarith
    have hbr : (1 / 1000 : ℝ) ^ 2 / (2 * ρ) + π ^ 2 * ρ / 3 ≤ 1 / 100 := by
      dsimp [ρ]; nlinarith
    have hprod := mul_le_mul hrpow hbr (by dsimp [ρ]; positivity) (by norm_num)
    linarith
  have h1 := (abs_le.mp hoff).2
  linarith

/-- Negation of the universal statement of `\label{lem:lowerbound}` (`L402–408`). -/
theorem not_lem_lowerbound_literal_forall :
    ¬ (∀ (n : ℕ) [NeZero n] (ρ : ℝ), 0 < ρ → ∀ x : Fin n → ℝ,
      (∀ j, x j ∈ Ioo (0 : ℝ) 1) → ∀ i : Fin n, lowerboundLiteralRHS ρ x i ≤ cHat ρ x) := by
  intro h
  obtain ⟨hρ, hx, hnot⟩ := not_lem_lowerbound_literal
  exact hnot (h 2 (1 / 1600) hρ ![1 / 2, 1 / 1000] hx 0)

/-! ### 3. Explicit Gershgorin bound `\label{eq:hatc}` and Rayleigh bounds `\label{eq:uplower}` -/

/-- Explicit Gershgorin remainder `\hat{C}_{x_i}` (`\label{eq:hatc}`, `L1301`). -/
noncomputable def cHatBound {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  cSelfConst (x i) / Real.sqrt (8 * π) +
    (∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
    Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ)

theorem cHatBound_def {n : ℕ} :
    @cHatBound n = fun x i ↦
      cSelfConst (x i) / Real.sqrt (8 * π) +
        (∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
        Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ) := by
  rfl

@[simp]
theorem cHatBound_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    cHatBound x i =
      cSelfConst (x i) / Real.sqrt (8 * π) +
        (∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
        Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ) := by
  rfl

theorem cHatBound_pos {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : 0 < cHatBound x i := by
  rw [cHatBound_apply]
  have h1 : 0 < cSelfConst (x i) / Real.sqrt (8 * π) :=
    div_pos (cSelfConst_pos (x i)) (Real.sqrt_pos.mpr (by positivity))
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h3 : 0 ≤ Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Uniform Gershgorin remainder `\max_i \hat{C}_{x_i}` (`L1263`). -/
noncomputable def cHatBoundMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cHatBound x)

theorem cHatBoundMax_def {n : ℕ} [NeZero n] :
    @cHatBoundMax n _ = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (cHatBound x) := by
  rfl

@[simp]
theorem cHatBoundMax_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    cHatBoundMax x = Finset.univ.sup' Finset.univ_nonempty (cHatBound x) := by
  rfl

theorem cHatBound_le_cHatBoundMax {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    cHatBound x i ≤ cHatBoundMax x :=
  Finset.le_sup' (cHatBound x) (Finset.mem_univ i)

theorem cHatBoundMax_pos {n : ℕ} [NeZero n] (x : Fin n → ℝ) : 0 < cHatBoundMax x :=
  lt_of_lt_of_le (cHatBound_pos x 0) (cHatBound_le_cHatBoundMax x 0)

/-- Sharp off-diagonal row-sum bound (`L1294–1298`) using `abs_kKernel_le_sharp`. -/
theorem sum_abs_kKernel_erase_le {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)| ≤
      ((∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
        Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt ρ := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      |kKernel ρ (x i) (x j)| ≤
        (Real.sqrt (8 / π) / (x j - x i) ^ 2 + Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6) *
          Real.sqrt ρ := fun j hj ↦ by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hdiff : 0 < (x j - x i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx_inj.ne hji))
    have hsharp := abs_kKernel_le_sharp hρ (hx i) (hx j)
    have hexp := exp_neg_div_le_self hdiff (by positivity : 0 < 8 * ρ)
    have h8πρ : 0 < 8 * π * ρ := by positivity
    have hmul : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x j - x i) ^ 2 / (8 * ρ)) ≤
        Real.sqrt (8 / π) / (x j - x i) ^ 2 * Real.sqrt ρ := by
      have h1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg h8πρ.le (-(1 / 2 : ℝ)))
      refine h1.trans_eq ?_
      have hr : (Real.sqrt ρ)⁻¹ * ρ = Real.sqrt ρ := by
        calc (Real.sqrt ρ)⁻¹ * ρ
            = (Real.sqrt ρ)⁻¹ * (Real.sqrt ρ * Real.sqrt ρ) := by
              congr 1; exact (Real.mul_self_sqrt hρ.le).symm
          _ = Real.sqrt ρ := by
              rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hρ).ne', one_mul]
      rw [Real.rpow_neg h8πρ.le, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity : 0 ≤ 8 * π) ρ, Real.sqrt_div (by norm_num)]
      calc (Real.sqrt (8 * π) * Real.sqrt ρ)⁻¹ * (8 * ρ / (x j - x i) ^ 2)
          = (Real.sqrt (8 * π))⁻¹ * 8 * ((Real.sqrt ρ)⁻¹ * ρ) / (x j - x i) ^ 2 := by
            rw [mul_inv]; ring
        _ = (8 / Real.sqrt (8 * π)) / (x j - x i) ^ 2 * Real.sqrt ρ := by
            rw [hr]; ring
        _ = Real.sqrt 8 / Real.sqrt π / (x j - x i) ^ 2 * Real.sqrt ρ := by
            congr 2
            rw [Real.sqrt_mul (by norm_num) π, div_eq_div_iff (by positivity) (by positivity)]
            calc 8 * Real.sqrt π
                = Real.sqrt 8 * Real.sqrt 8 * Real.sqrt π := by
                  rw [Real.mul_self_sqrt (by norm_num)]
              _ = Real.sqrt 8 * (Real.sqrt 8 * Real.sqrt π) := by ring
    rw [← Real.sqrt_eq_rpow] at hsharp
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  calc ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)|
      ≤ ∑ j ∈ Finset.univ.erase i,
          (Real.sqrt (8 / π) / (x j - x i) ^ 2 + Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6) *
            Real.sqrt ρ := hsum
    _ = (∑ j ∈ Finset.univ.erase i,
          (Real.sqrt (8 / π) / (x j - x i) ^ 2 + Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6)) *
          Real.sqrt ρ := (Finset.sum_mul _ _ _).symm
    _ = ((∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
          Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt ρ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm
          ((n - 1 : ℕ) : ℝ)]

/-- Upper bound for `S⁺_i = K(x_i, x_i) + ∑_{j≠i} |K(x_i, x_j)|` (`L1294–1295`). -/
theorem kKernel_diag_add_sum_off_le {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) (i : Fin n) :
    kKernel ρ (x i) (x i) + ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)| ≤
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBound x i * Real.sqrt ρ := by
  have hdiag := kKernel_self_le_add hρ (hx i)
  have hoff := sum_abs_kKernel_erase_le hρ hx hx_inj i
  rw [cHatBound_apply]
  linarith

/-- Lower bound for `S⁻_i = K(x_i, x_i) - ∑_{j≠i} |K(x_i, x_j)|` (`L1296–1297`). -/
theorem le_kKernel_diag_sub_sum_off {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) (i : Fin n) :
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBound x i * Real.sqrt ρ ≤
      kKernel ρ (x i) (x i) - ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)| := by
  have hdiag := kKernel_self_sub_le hρ (hx i)
  have hoff := sum_abs_kKernel_erase_le hρ hx hx_inj i
  rw [cHatBound_apply]
  linarith

/-- Gershgorin lower bound for `cHat ρ x` in terms of `min_i K(ρ, x_i, x_i)` and `cHatBound`. -/
theorem gershgorin_cHat_ge_min_diag_sub {n : ℕ} [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ kKernel ρ (x i) (x i)) -
        cHatBoundMax x * Real.sqrt ρ ≤
      cHat ρ x := by
  refine gershgorin_le_cHat fun i ↦ ?_
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ kKernel ρ (x k) (x k)) ≤
      kKernel ρ (x i) (x i) :=
    Finset.inf'_le (fun k ↦ kKernel ρ (x k) (x k)) (Finset.mem_univ i)
  have hoff := sum_abs_kKernel_erase_le hρ hx hx_inj i
  have hcb_le : (∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
      Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ) ≤ cHatBoundMax x := by
    have h1 : 0 ≤ cSelfConst (x i) / Real.sqrt (8 * π) :=
      div_nonneg (cSelfConst_pos (x i)).le (Real.sqrt_nonneg _)
    have h2 : cHatBound x i ≤ cHatBoundMax x := cHatBound_le_cHatBoundMax x i
    rw [cHatBound_apply] at h2
    linarith
  have hmul : ((∑ j ∈ Finset.univ.erase i, Real.sqrt (8 / π) / (x j - x i) ^ 2) +
      Real.sqrt 2 * π ^ (3 / 2 : ℝ) / 6 * ((n - 1 : ℕ) : ℝ)) * Real.sqrt ρ ≤
      cHatBoundMax x * Real.sqrt ρ :=
    mul_le_mul_of_nonneg_right hcb_le (Real.sqrt_nonneg _)
  linarith

/-- Explicit Gershgorin lower bound (`\label{eq:uplower}`, `L1305`):
`(8πρ)^(-1/2) - max_i \hat{C}_{x_i} √ρ ≤ \hat{c}(ρ)`. -/
theorem gershgorin_cHat_ge_sub_cHatBound {n : ℕ} [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    (8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ ≤ cHat ρ x := by
  refine gershgorin_le_cHat fun i ↦ ?_
  have hrow := le_kKernel_diag_sub_sum_off hρ hx hx_inj i
  have hmax : cHatBound x i ≤ cHatBoundMax x := cHatBound_le_cHatBoundMax x i
  have hmul := mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg ρ)
  linarith

/-- Positivity of `\hat{c}(ρ)` for small `ρ`: if `√(8π) max_i \hat{C}_{x_i} ρ < 1`, then
`0 < \hat{c}(ρ)`. -/
theorem cHat_pos_of_mul_lt_one {n : ℕ} [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x)
    (hsmall : Real.sqrt (8 * π) * cHatBoundMax x * ρ < 1) :
    0 < cHat ρ x := by
  have hge := gershgorin_cHat_ge_sub_cHatBound hρ hx hx_inj
  have h8πρ : 0 < 8 * π * ρ := by positivity
  have hs8πρ : 0 < Real.sqrt (8 * π * ρ) := Real.sqrt_pos.mpr h8πρ
  have hmul : Real.sqrt (8 * π * ρ) *
      ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) =
      1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
    have hterm : Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ) =
        Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
      calc Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ)
          = Real.sqrt (8 * π) * cHatBoundMax x * (Real.sqrt ρ * Real.sqrt ρ) := by ring
        _ = Real.sqrt (8 * π) * cHatBoundMax x * ρ := by rw [Real.mul_self_sqrt hρ.le]
    rw [mul_sub, Real.sqrt_eq_rpow, ← Real.rpow_add h8πρ, add_neg_cancel, Real.rpow_zero]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 8 * π) ρ, hterm]
  have hpos_diff : 0 < (8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ := by
    apply pos_of_mul_pos_right _ hs8πρ.le
    rw [hmul]
    linarith
  linarith

/-- Small-`ρ` asymptotic `\sqrt{8\pi\rho}\,\hat{c}(ρ) \to 1` as `\rho \to 0⁺`. -/
theorem tendsto_sqrt_mul_cHat {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    Tendsto (fun ρ ↦ Real.sqrt (8 * π * ρ) * cHat ρ x) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun ρ : ℝ ↦ 1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ)
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun ρ : ℝ ↦ 1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hhi : Tendsto (fun ρ : ℝ ↦ 1 + cSelfConst (x 0) * ρ) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun ρ : ℝ ↦ 1 + cSelfConst (x 0) * ρ := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hge := gershgorin_cHat_ge_sub_cHatBound hρ hx hx_inj
    have h8πρ : 0 < 8 * π * ρ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge (Real.sqrt_nonneg (8 * π * ρ))
    have heq : Real.sqrt (8 * π * ρ) *
        ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) =
        1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
      have hterm : Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ) =
          Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
        calc Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ)
            = Real.sqrt (8 * π) * cHatBoundMax x * (Real.sqrt ρ * Real.sqrt ρ) := by ring
          _ = Real.sqrt (8 * π) * cHatBoundMax x * ρ := by rw [Real.mul_self_sqrt hρ.le]
      rw [mul_sub, Real.sqrt_eq_rpow, ← Real.rpow_add h8πρ, add_neg_cancel, Real.rpow_zero]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 8 * π) ρ, hterm]
    rwa [heq] at hmul
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hc := cHat_le_diag ρ x 0
    have hdiag := (abs_sub_le_iff.mp (abs_sqrt_mul_kKernel_self_sub_one_le hρ (hx 0))).1
    have hmul := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (8 * π * ρ))
    linarith

/-- Gershgorin upper bound for real symmetric matrices (`v ⬝ᵥ A *ᵥ v ≤ M * (v ⬝ᵥ v)`). -/
theorem isHermitian_dotProduct_mulVec_le_of_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {M : ℝ}
    (hM : ∀ i : ι, A i i + ∑ j ∈ Finset.univ.erase i, |A i j| ≤ M) (v : ι → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ M * (v ⬝ᵥ v) := by
  have hneg : ∀ i : ι, -M + ∑ j ∈ Finset.univ.erase i, |(-A) i j| ≤ (-A) i i := fun i ↦ by
    simp only [Matrix.neg_apply, abs_neg]
    linarith [hM i]
  have hquad := hA.neg.le_dotProduct_mulVec_of_rowSum_le hneg v
  rw [Matrix.neg_mulVec, dotProduct_neg] at hquad
  linarith

/-- Eigenvalue/Gershgorin Rayleigh bounds on `kHatMatrix ρ x`:
`cHat ρ x * (v ⬝ᵥ v) ≤ v ⬝ᵥ kHatMatrix ρ x *ᵥ v ≤ (max_i rowSum_i) * (v ⬝ᵥ v)`. -/
theorem kHatMatrix_rayleigh_le {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) (v : Fin n → ℝ) :
    cHat ρ x * (v ⬝ᵥ v) ≤ v ⬝ᵥ kHatMatrix ρ x *ᵥ v ∧
      v ⬝ᵥ kHatMatrix ρ x *ᵥ v ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          kKernel ρ (x i) (x i) + ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)|) *
          (v ⬝ᵥ v) := by
  refine ⟨cHat_mul_dotProduct_le ρ x v, ?_⟩
  refine isHermitian_dotProduct_mulVec_le_of_rowSum_le (isHermitian_kHatMatrix ρ x) (fun i ↦ ?_) v
  simpa only [kHatMatrix_apply] using Finset.le_sup'
    (fun k ↦ kKernel ρ (x k) (x k) + ∑ j ∈ Finset.univ.erase k, |kKernel ρ (x k) (x j)|)
    (Finset.mem_univ i)

/-- Explicit two-sided Rayleigh inequality (`\label{eq:uplower}`, `L1305`):
`((8πρ)^(-1/2) - max_i \hat{C}_{x_i} √ρ) (v ⬝ᵥ v) ≤ cHat ρ x (v ⬝ᵥ v) ≤ v ⬝ᵥ K *ᵥ v ≤
((8πρ)^(-1/2) + max_i \hat{C}_{x_i} √ρ) (v ⬝ᵥ v)`. -/
theorem kHatMatrix_rayleigh_uplower {n : ℕ} [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x)
    (v : Fin n → ℝ) :
    ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) * (v ⬝ᵥ v) ≤
        cHat ρ x * (v ⬝ᵥ v) ∧
      cHat ρ x * (v ⬝ᵥ v) ≤ v ⬝ᵥ kHatMatrix ρ x *ᵥ v ∧
      v ⬝ᵥ kHatMatrix ρ x *ᵥ v ≤
        ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) * (v ⬝ᵥ v) := by
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hlo : ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) * (v ⬝ᵥ v) ≤
      cHat ρ x * (v ⬝ᵥ v) :=
    mul_le_mul_of_nonneg_right (gershgorin_cHat_ge_sub_cHatBound hρ hx hx_inj) hvv
  obtain ⟨hmid, hrow⟩ := kHatMatrix_rayleigh_le ρ x v
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦
      kKernel ρ (x i) (x i) + ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)|) ≤
      (8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hdiag := kKernel_diag_add_sum_off_le hρ hx hx_inj i
    have hmax := mul_le_mul_of_nonneg_right (cHatBound_le_cHatBoundMax x i) (Real.sqrt_nonneg ρ)
    linarith
  exact ⟨hlo, hmid, hrow.trans (mul_le_mul_of_nonneg_right hsup hvv)⟩

/-- Normalized matrix ratio bound (`L1309`): when `√(8π) max_i \hat{C}_{x_i} ρ < 1`,
`v ⬝ᵥ v ≤ (v ⬝ᵥ K *ᵥ v) / \hat{c}(ρ) ≤ ((1 + √(8π) max_i \hat{C}_{x_i} ρ) /
(1 - √(8π) max_i \hat{C}_{x_i} ρ)) (v ⬝ᵥ v)`. -/
theorem kHatMatrix_rayleigh_div_cHat_le {n : ℕ} [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hx_inj : Function.Injective x)
    (hsmall : Real.sqrt (8 * π) * cHatBoundMax x * ρ < 1) (v : Fin n → ℝ) :
    v ⬝ᵥ v ≤ (v ⬝ᵥ kHatMatrix ρ x *ᵥ v) / cHat ρ x ∧
      (v ⬝ᵥ kHatMatrix ρ x *ᵥ v) / cHat ρ x ≤
        ((1 + Real.sqrt (8 * π) * cHatBoundMax x * ρ) /
          (1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ)) * (v ⬝ᵥ v) := by
  have hc_pos : 0 < cHat ρ x := cHat_pos_of_mul_lt_one hρ hx hx_inj hsmall
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  obtain ⟨_, hmid, hup⟩ := kHatMatrix_rayleigh_uplower hρ hx hx_inj v
  refine ⟨(le_div_iff₀ hc_pos).mpr (by linarith), ?_⟩
  have h8πρ : 0 < 8 * π * ρ := by positivity
  have hs8πρ : 0 < Real.sqrt (8 * π * ρ) := Real.sqrt_pos.mpr h8πρ
  have hge := gershgorin_cHat_ge_sub_cHatBound hρ hx hx_inj
  have hterm_eq : Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ) =
      Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
    calc Real.sqrt (8 * π) * Real.sqrt ρ * (cHatBoundMax x * Real.sqrt ρ)
        = Real.sqrt (8 * π) * cHatBoundMax x * (Real.sqrt ρ * Real.sqrt ρ) := by ring
      _ = Real.sqrt (8 * π) * cHatBoundMax x * ρ := by rw [Real.mul_self_sqrt hρ.le]
  have hnum_eq : Real.sqrt (8 * π * ρ) *
      ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) =
      1 + Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
    rw [mul_add, Real.sqrt_eq_rpow, ← Real.rpow_add h8πρ, add_neg_cancel, Real.rpow_zero]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 8 * π) ρ, hterm_eq]
  have hden_eq : Real.sqrt (8 * π * ρ) *
      ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) =
      1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ := by
    rw [mul_sub, Real.sqrt_eq_rpow, ← Real.rpow_add h8πρ, add_neg_cancel, Real.rpow_zero]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 8 * π) ρ, hterm_eq]
  have hden_pos : 0 < (8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ := by
    apply pos_of_mul_pos_right _ hs8πρ.le
    rw [hden_eq]
    linarith
  have hnum_nn : 0 ≤ (8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ :=
    add_nonneg (Real.rpow_nonneg h8πρ.le _)
      (mul_nonneg (cHatBoundMax_pos x).le (Real.sqrt_nonneg ρ))
  have hquot : ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) / cHat ρ x ≤
      (1 + Real.sqrt (8 * π) * cHatBoundMax x * ρ) /
        (1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ) := by
    calc ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) / cHat ρ x
        ≤ ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) /
            ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hge
      _ = (Real.sqrt (8 * π * ρ) *
            ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ)) /
          (Real.sqrt (8 * π * ρ) *
            ((8 * π * ρ) ^ (-(1 / 2 : ℝ)) - cHatBoundMax x * Real.sqrt ρ)) :=
          (mul_div_mul_left _ _ hs8πρ.ne').symm
      _ = (1 + Real.sqrt (8 * π) * cHatBoundMax x * ρ) /
            (1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ) := by rw [hnum_eq, hden_eq]
  calc (v ⬝ᵥ kHatMatrix ρ x *ᵥ v) / cHat ρ x
      ≤ (((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) * (v ⬝ᵥ v)) /
          cHat ρ x := div_le_div_of_nonneg_right hup hc_pos.le
    _ = (((8 * π * ρ) ^ (-(1 / 2 : ℝ)) + cHatBoundMax x * Real.sqrt ρ) / cHat ρ x) *
          (v ⬝ᵥ v) := by ring
    _ ≤ ((1 + Real.sqrt (8 * π) * cHatBoundMax x * ρ) /
          (1 - Real.sqrt (8 * π) * cHatBoundMax x * ρ)) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hquot hvv

end

end Papers.arxiv_2510_01950
