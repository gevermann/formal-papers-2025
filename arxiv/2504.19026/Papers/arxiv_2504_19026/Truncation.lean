module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Approximations
   of the Rounding Function", arXiv:2504.19026 (v1), https://arxiv.org/abs/2504.19026v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2504_19026.Defs
public import Papers.arxiv_2504_19026.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Smooth Approximations of the Rounding Function: Window Truncations

This module formalizes Section 3.3 and the symmetric `5`-neighbor truncations in Appendix A of
Stanislav Semenov, *Smooth Approximations of the Rounding Function* (`arXiv:2504.19026v1`), under
standard Lean axioms. It defines the symmetric nearest-neighbor window `[⌊x⌋ - R, ⌊x⌋ + R]`
(cardinality `5` when `R = 2`), the truncated functions `roundSigmaWindow`, `roundNormWindow`, and
the `1e-8` denominator regularizations `roundNormWindowReg` and `roundNormWindowAddReg`, proves
both `R → ∞` convergence and sharp fixed-`R` (`R ≥ 1`) exponential truncation bounds as `k → ∞`,
and analyzes the `k = 10`, `eps = 1e-8` plotted regime.

## Main declarations

- `Papers.arxiv_2504_19026.neighborWindow`: symmetric window `Finset.Icc (⌊x⌋ - R) (⌊x⌋ + R)`.
- `Papers.arxiv_2504_19026.roundSigmaWindow`, `Papers.arxiv_2504_19026.roundNormWindow`,
  `Papers.arxiv_2504_19026.roundNormWindowReg`, and
  `Papers.arxiv_2504_19026.roundNormWindowAddReg`: finite-window truncations and denominator
  regularizations from Section 3.3 and Appendix A.
- `Papers.arxiv_2504_19026.abs_roundSigma_sub_roundSigmaWindow_le` and
  `Papers.arxiv_2504_19026.abs_roundNorm_sub_roundNormWindow_le`: quantitative `R → ∞`
  truncation error bounds for every `k > 0` and `R ≥ 0`.
- `Papers.arxiv_2504_19026.abs_roundSigma_sub_roundSigmaWindow_le_of_one_le` and
  `Papers.arxiv_2504_19026.abs_roundNorm_sub_roundNormWindow_le_of_one_le`: sharp fixed-`R`
  exponential error bounds `O(exp (-k * (R - 1 / 2)))` and `O(exp (-k * R))` as `k → ∞`.
- `Papers.arxiv_2504_19026.tendsto_roundSigmaWindow_classicalRound`,
  `Papers.arxiv_2504_19026.tendsto_roundNormWindow_classicalRound`,
  `Papers.arxiv_2504_19026.tendsto_roundSigmaWindow_midpointRound`, and
  `Papers.arxiv_2504_19026.tendsto_roundNormWindow_midpointRound`: fixed-`R` (`R ≥ 1`)
  pointwise convergence as `k → ∞`.

## Source correspondence

- Section 2.2–2.4 & Section 3.3 (`rounding_function.tex`,
  lines 127, 152, 175, 234–242): `neighborWindow`, `neighborWindow_card_two`, `R → ∞` and
  `k → ∞` truncation bounds and limits.
- Appendix A (`rounding_function.tex`, lines 311–342, 374):
  `roundSigmaWindow · · 2` (`round_sigma_original`), `roundNormWindowReg`
  (`round_sigma_derivative_normalized`), `roundNormWindowAddReg`, and
  `roundNormWindowReg_ten_eq_roundNormWindow`.
-/

public section

namespace Papers.arxiv_2504_19026

open Filter Real Set
open scoped Topology

/-! ### Section 3.3.1: Symmetric Nearest-Neighbor Windows -/

/-- Symmetric integer window `[⌊x⌋ - R, ⌊x⌋ + R]` around `⌊x⌋`. -/
@[expose] noncomputable def neighborWindow (x : ℝ) (R : ℤ) : Finset ℤ :=
  Finset.Icc (⌊x⌋ - R) (⌊x⌋ + R)

lemma neighborWindow_def (x : ℝ) (R : ℤ) :
    neighborWindow x R = Finset.Icc (⌊x⌋ - R) (⌊x⌋ + R) :=
  rfl

@[simp]
lemma mem_neighborWindow_iff {x : ℝ} {R n : ℤ} :
    n ∈ neighborWindow x R ↔ ⌊x⌋ - R ≤ n ∧ n ≤ ⌊x⌋ + R :=
  Finset.mem_Icc

/-- Cardinality of `neighborWindow x R` is `(2 * R + 1).toNat`. -/
theorem neighborWindow_card (x : ℝ) (R : ℤ) :
    (neighborWindow x R).card = (2 * R + 1).toNat := by
  rw [neighborWindow_def, Int.card_Icc]
  have h : ⌊x⌋ + R + 1 - (⌊x⌋ - R) = 2 * R + 1 := by ring
  rw [h]

/-- For `R = 2` (Appendix A's `np.arange(floor(x) - 2, floor(x) + 3)`), the window has `5`
integers. -/
theorem neighborWindow_card_two (x : ℝ) : (neighborWindow x 2).card = 5 := by
  rw [neighborWindow_card]
  norm_num

/-- For `R ≥ 0`, `neighborWindow x R` is nonempty (it contains `⌊x⌋`). -/
theorem neighborWindow_nonempty (x : ℝ) {R : ℤ} (hR : 0 ≤ R) :
    (neighborWindow x R).Nonempty :=
  ⟨⌊x⌋, mem_neighborWindow_iff.mpr ⟨by omega, by omega⟩⟩

theorem floor_mem_neighborWindow (x : ℝ) {R : ℤ} (hR : 0 ≤ R) :
    ⌊x⌋ ∈ neighborWindow x R :=
  mem_neighborWindow_iff.mpr ⟨by omega, by omega⟩

/-- For `R ≥ 1`, `round x` belongs to `neighborWindow x R`. -/
theorem round_mem_neighborWindow (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    round x ∈ neighborWindow x R := by
  rw [mem_neighborWindow_iff, round_eq]
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hlow : (⌊x⌋ : ℝ) ≤ x + 1 / 2 := by linarith
  have hhigh : x + 1 / 2 < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hfl1 : ⌊x⌋ ≤ ⌊x + 1 / 2⌋ := Int.le_floor.mpr hlow
  have hfl2 : ⌊x + 1 / 2⌋ < ⌊x⌋ + 2 := Int.floor_lt.mpr hhigh
  omega

/-- On `[m, m + 1)`, `neighborWindow x R` is constantly `Finset.Icc (m - R) (m + R)`. -/
theorem neighborWindow_eq_on_Ico (m R : ℤ) {x : ℝ} (hx : x ∈ Ico (m : ℝ) ((m : ℝ) + 1)) :
    neighborWindow x R = Finset.Icc (m - R) (m + R) := by
  rw [neighborWindow_def, Int.floor_eq_iff.mpr hx]

/-- Any integer `n ∉ neighborWindow x R` (`0 ≤ R`) satisfies `R + |x - round x| ≤ |x - n|`. -/
theorem add_abs_sub_round_le_of_not_mem_neighborWindow {x : ℝ} {R n : ℤ} (hR : 0 ≤ R)
    (hn : n ∉ neighborWindow x R) :
    (R : ℝ) + |x - (round x : ℝ)| ≤ |x - (n : ℝ)| := by
  rw [mem_neighborWindow_iff] at hn
  have hcases : n ≤ ⌊x⌋ - R - 1 ∨ ⌊x⌋ + R + 1 ≤ n := by omega
  have hfloor : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hceil : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hR_real : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  by_cases hhalf : x < (⌊x⌋ : ℝ) + 1 / 2
  · have hr : round x = ⌊x⌋ := round_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hr, abs_of_nonneg (sub_nonneg.mpr hfloor)]
    rcases hcases with hleft | hright
    · have hn_le : (n : ℝ) ≤ (⌊x⌋ : ℝ) - (R : ℝ) - 1 := by exact_mod_cast hleft
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle_n : (⌊x⌋ : ℝ) + (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hright
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  · have hr : round x = ⌊x⌋ + 1 := by
      rw [round_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hr, Int.cast_add, Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases hcases with hleft | hright
    · have hn_le : (n : ℝ) ≤ (⌊x⌋ : ℝ) - (R : ℝ) - 1 := by exact_mod_cast hleft
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle_n : (⌊x⌋ : ℝ) + (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hright
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

/-- Any integer `n ∉ neighborWindow x R` (`0 ≤ R`) satisfies `R ≤ |x - n|`. -/
theorem le_abs_sub_of_not_mem_neighborWindow {x : ℝ} {R n : ℤ} (hR : 0 ≤ R)
    (hn : n ∉ neighborWindow x R) :
    (R : ℝ) ≤ |x - (n : ℝ)| :=
  le_trans (le_add_of_nonneg_right (abs_nonneg _))
    (add_abs_sub_round_le_of_not_mem_neighborWindow hR hn)

/-! ### Section 3.3.2: Finite-Window Approximations and Regularizations -/

/-- Finite-window truncation of `roundSigma` over `[⌊x⌋ - R, ⌊x⌋ + R]`. -/
@[expose] noncomputable def roundSigmaWindow (x k : ℝ) (R : ℤ) : ℝ :=
  ∑ n ∈ neighborWindow x R, roundSigmaTerm n x k

lemma roundSigmaWindow_def (x k : ℝ) (R : ℤ) :
    roundSigmaWindow x k R = ∑ n ∈ neighborWindow x R, roundSigmaTerm n x k :=
  rfl

/-- Numerator of the finite-window truncation of `roundNorm` over `[⌊x⌋ - R, ⌊x⌋ + R]`. -/
@[expose] noncomputable def roundNormWindowNum (x k : ℝ) (R : ℤ) : ℝ :=
  ∑ n ∈ neighborWindow x R, (n : ℝ) * rho n x k

lemma roundNormWindowNum_def (x k : ℝ) (R : ℤ) :
    roundNormWindowNum x k R = ∑ n ∈ neighborWindow x R, (n : ℝ) * rho n x k :=
  rfl

/-- Denominator of the finite-window truncation of `roundNorm` over `[⌊x⌋ - R, ⌊x⌋ + R]`. -/
@[expose] noncomputable def roundNormWindowDen (x k : ℝ) (R : ℤ) : ℝ :=
  ∑ n ∈ neighborWindow x R, rho n x k

lemma roundNormWindowDen_def (x k : ℝ) (R : ℤ) :
    roundNormWindowDen x k R = ∑ n ∈ neighborWindow x R, rho n x k :=
  rfl

/-- Finite-window truncation of `roundNorm` over `[⌊x⌋ - R, ⌊x⌋ + R]`. -/
@[expose] noncomputable def roundNormWindow (x k : ℝ) (R : ℤ) : ℝ :=
  roundNormWindowNum x k R / roundNormWindowDen x k R

lemma roundNormWindow_def (x k : ℝ) (R : ℤ) :
    roundNormWindow x k R = roundNormWindowNum x k R / roundNormWindowDen x k R :=
  rfl

/-- Clamped-denominator regularization `num / max den eps` matching Appendix A's
`round_sigma_derivative_normalized` (`np.maximum(denominator, 1e-8)`). -/
@[expose] noncomputable def roundNormWindowReg (x k eps : ℝ) (R : ℤ) : ℝ :=
  roundNormWindowNum x k R / max (roundNormWindowDen x k R) eps

lemma roundNormWindowReg_def (x k eps : ℝ) (R : ℤ) :
    roundNormWindowReg x k eps R = roundNormWindowNum x k R / max (roundNormWindowDen x k R) eps :=
  rfl

/-- Additive-denominator regularization `num / (den + eps)` matching Appendix A's stability
remark (`10^{-8}` added to the denominator). -/
@[expose] noncomputable def roundNormWindowAddReg (x k eps : ℝ) (R : ℤ) : ℝ :=
  roundNormWindowNum x k R / (roundNormWindowDen x k R + eps)

lemma roundNormWindowAddReg_def (x k eps : ℝ) (R : ℤ) :
    roundNormWindowAddReg x k eps R = roundNormWindowNum x k R / (roundNormWindowDen x k R + eps) :=
  rfl

/-- For `R ≥ 0` and `k > 0`, the finite-window denominator `roundNormWindowDen x k R` is strictly
positive. -/
theorem roundNormWindowDen_pos (x : ℝ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    0 < roundNormWindowDen x k R := by
  rw [roundNormWindowDen_def]
  exact Finset.sum_pos (fun n _ ↦ rho_pos n x hk) (neighborWindow_nonempty x hR)

/-- For `R ≥ 1` and `k ≥ 0`, `roundNormWindowDen x k R` is uniformly bounded below by
`(k / 4) * exp (-k / 2)`. -/
theorem roundNormWindowDen_ge_quarter_exp (x : ℝ) {k : ℝ} (hk : 0 ≤ k) {R : ℤ} (hR : 1 ≤ R) :
    (k / 4) * Real.exp (-k / 2) ≤ roundNormWindowDen x k R := by
  rw [roundNormWindowDen_def]
  have hmem : round x ∈ neighborWindow x R := round_mem_neighborWindow x hR
  have hterm : rho (round x) x k ≤ ∑ n ∈ neighborWindow x R, rho n x k :=
    Finset.single_le_sum (fun n _ ↦ rho_nonneg n x hk) hmem
  have hdist : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_classicalRound_le_half x
  have hlow : (k / 4) * Real.exp (-k / 2) ≤ rho (round x) x k := by
    have hq := quarter_mul_exp_le_rho (round x) x hk
    have hexp : Real.exp (-k / 2) ≤ Real.exp (-k * |x - (round x : ℝ)|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp (by linarith)).trans hq
  exact hlow.trans hterm

/-- When `eps ≤ (k / 4) * exp (-k / 2)` and `1 ≤ R`, `roundNormWindowReg` agrees identically
with `roundNormWindow` everywhere on `ℝ`. -/
theorem roundNormWindowReg_eq_roundNormWindow_of_le_exp (x : ℝ) {k eps : ℝ} (hk : 0 < k)
    {R : ℤ} (hR : 1 ≤ R) (heps : eps ≤ (k / 4) * Real.exp (-k / 2)) :
    roundNormWindowReg x k eps R = roundNormWindow x k R := by
  have hden : eps ≤ roundNormWindowDen x k R :=
    heps.trans (roundNormWindowDen_ge_quarter_exp x hk.le hR)
  rw [roundNormWindowReg_def, roundNormWindow_def, max_eq_left hden]

/-- At Appendix A's plotted parameters (`k = 10`, `eps = 10^(-8)`, `R ≥ 1` such as `R = 2`),
clamping the denominator at `1e-8` is inactive everywhere on `ℝ`. -/
theorem roundNormWindowReg_ten_eq_roundNormWindow (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    roundNormWindowReg x 10 ((10 : ℝ) ^ (-8 : ℤ)) R = roundNormWindow x 10 R := by
  refine roundNormWindowReg_eq_roundNormWindow_of_le_exp x (by norm_num) hR ?_
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp5 : Real.exp 5 < 243 := by
    have h : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h]
    nlinarith [Real.exp_pos 1, pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)]
  have hden_pos : (0 : ℝ) < Real.exp 5 := Real.exp_pos 5
  have hneg : Real.exp (-(10 : ℝ) / 2) = (Real.exp 5)⁻¹ := by
    rw [show -(10 : ℝ) / 2 = -5 by norm_num, Real.exp_neg]
  rw [hneg]
  have hlow : (10 : ℝ) ^ (-8 : ℤ) ≤ (10 / 4 : ℝ) * (243 : ℝ)⁻¹ := by norm_num
  exact hlow.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hexp5.le) (by norm_num))

/-- At `x = 0`, `roundSigmaWindow 0 k R = 0` for every `R : ℤ` and `k : ℝ`. -/
theorem roundSigmaWindow_zero (k : ℝ) (R : ℤ) :
    roundSigmaWindow 0 k R = 0 := by
  rw [roundSigmaWindow_def, neighborWindow_def, Int.floor_zero, zero_sub, zero_add]
  have hneg :
      ∑ n ∈ Finset.Icc (-R) R, roundSigmaTerm n 0 k =
        -∑ n ∈ Finset.Icc (-R) R, roundSigmaTerm n 0 k := by
    have hsum :
        ∑ n ∈ Finset.Icc (-R) R, roundSigmaTerm n 0 k =
          ∑ n ∈ Finset.Icc (-R) R, roundSigmaTerm (-n) 0 k := by
      refine (Finset.sum_equiv (Equiv.neg ℤ) (fun n ↦ ?_) (fun _ _ ↦ rfl)).symm
      rw [Finset.mem_Icc, Finset.mem_Icc]
      change -R ≤ n ∧ n ≤ R ↔ -R ≤ -n ∧ -n ≤ R
      omega
    conv_lhs => rw [hsum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [roundSigmaTerm_def, roundSigmaTerm_def, Int.cast_neg]
    have hs : sigmoidWindow (-n) 0 k = sigmoidWindow n 0 k := by
      simpa using sigmoidWindow_neg n 0 k
    rw [hs, neg_mul]
  linarith

/-- Integer periodicity of `roundNormWindowDen`:
`roundNormWindowDen (x + m) k R = roundNormWindowDen x k R`. -/
theorem roundNormWindowDen_add_intCast (x : ℝ) (m : ℤ) (k : ℝ) (R : ℤ) :
    roundNormWindowDen (x + (m : ℝ)) k R = roundNormWindowDen x k R := by
  rw [roundNormWindowDen_def, roundNormWindowDen_def]
  refine (Finset.sum_equiv (Equiv.addRight m) (fun n ↦ ?_) (fun n _ ↦ ?_)).symm
  · rw [mem_neighborWindow_iff, mem_neighborWindow_iff, Int.floor_add_intCast]
    change ⌊x⌋ - R ≤ n ∧ n ≤ ⌊x⌋ + R ↔
      ⌊x⌋ + m - R ≤ n + m ∧ n + m ≤ ⌊x⌋ + m + R
    omega
  · exact (rho_add_intCast n m x k).symm

/-- Integer shift equivariance of `roundNormWindow`:
`roundNormWindow (x + m) k R = roundNormWindow x k R + m` for every `m : ℤ`, `R ≥ 0`, `k > 0`. -/
theorem roundNormWindow_add_intCast (x : ℝ) (m : ℤ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    roundNormWindow (x + (m : ℝ)) k R = roundNormWindow x k R + (m : ℝ) := by
  have hden_pos : 0 < roundNormWindowDen x k R := roundNormWindowDen_pos x hk hR
  have hnum :
      roundNormWindowNum (x + (m : ℝ)) k R =
        roundNormWindowNum x k R + (m : ℝ) * roundNormWindowDen x k R := by
    rw [roundNormWindowNum_def]
    calc ∑ n ∈ neighborWindow (x + (m : ℝ)) R, (n : ℝ) * rho n (x + (m : ℝ)) k
        = ∑ n ∈ neighborWindow x R, ((n + m : ℤ) : ℝ) * rho (n + m) (x + (m : ℝ)) k := by
          refine (Finset.sum_equiv (Equiv.addRight m) (fun n ↦ ?_) (fun _ _ ↦ rfl)).symm
          rw [mem_neighborWindow_iff, mem_neighborWindow_iff, Int.floor_add_intCast]
          change ⌊x⌋ - R ≤ n ∧ n ≤ ⌊x⌋ + R ↔
            ⌊x⌋ + m - R ≤ n + m ∧ n + m ≤ ⌊x⌋ + m + R
          omega
      _ = ∑ n ∈ neighborWindow x R, ((n : ℝ) * rho n x k + (m : ℝ) * rho n x k) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [rho_add_intCast, Int.cast_add]
          ring
      _ = roundNormWindowNum x k R + (m : ℝ) * roundNormWindowDen x k R := by
          rw [Finset.sum_add_distrib, ← roundNormWindowNum_def, ← Finset.mul_sum,
            ← roundNormWindowDen_def]
  rw [roundNormWindow_def, roundNormWindow_def, roundNormWindowDen_add_intCast, hnum,
    add_div, mul_div_cancel_right₀ _ hden_pos.ne']

/-- At `x = 0`, `roundNormWindowNum 0 k R = 0` for every `R : ℤ` and `k : ℝ`. -/
theorem roundNormWindowNum_zero (k : ℝ) (R : ℤ) :
    roundNormWindowNum 0 k R = 0 := by
  rw [roundNormWindowNum_def, neighborWindow_def, Int.floor_zero, zero_sub, zero_add]
  have hneg :
      ∑ n ∈ Finset.Icc (-R) R, (n : ℝ) * rho n 0 k =
        -∑ n ∈ Finset.Icc (-R) R, (n : ℝ) * rho n 0 k := by
    have hsum :
        ∑ n ∈ Finset.Icc (-R) R, (n : ℝ) * rho n 0 k =
          ∑ n ∈ Finset.Icc (-R) R, ((-n : ℤ) : ℝ) * rho (-n) 0 k := by
      refine (Finset.sum_equiv (Equiv.neg ℤ) (fun n ↦ ?_) (fun _ _ ↦ rfl)).symm
      rw [Finset.mem_Icc, Finset.mem_Icc]
      change -R ≤ n ∧ n ≤ R ↔ -R ≤ -n ∧ -n ≤ R
      omega
    conv_lhs => rw [hsum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Int.cast_neg]
    have hr : rho (-n) 0 k = rho n 0 k := by simpa using rho_neg n 0 k
    rw [hr, neg_mul]
  linarith

/-- At `x = 0`, `roundNormWindow 0 k R = 0` for every `R : ℤ` and `k : ℝ`. -/
theorem roundNormWindow_zero (k : ℝ) (R : ℤ) :
    roundNormWindow 0 k R = 0 := by
  rw [roundNormWindow_def, roundNormWindowNum_zero, zero_div]

/-- Every integer `m : ℤ` is an exact fixed point of `roundNormWindow · k R` for `R ≥ 0`,
`k > 0`. -/
theorem roundNormWindow_intCast (m : ℤ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    roundNormWindow (m : ℝ) k R = (m : ℝ) := by
  simpa [roundNormWindow_zero k R] using roundNormWindow_add_intCast 0 m hk hR

/-! ### Section 3.3.3: Quantitative Truncation Error Bounds and Limits -/

private lemma summable_ite_not_mem {f : ℤ → ℝ} (hf : Summable f) (s : Finset ℤ) :
    Summable (fun n : ℤ ↦ if n ∈ s then (0 : ℝ) else f n) := by
  have hfin : Summable (fun n : ℤ ↦ if n ∈ s then f n else 0) :=
    summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [hn]
  refine (hf.sub hfin).congr fun n ↦ ?_
  split_ifs <;> ring

private lemma tsum_sub_finset_sum_eq_tsum_ite {f : ℤ → ℝ} (hf : Summable f) (s : Finset ℤ) :
    (∑' n : ℤ, f n) - ∑ n ∈ s, f n = ∑' n : ℤ, (if n ∈ s then 0 else f n) := by
  have hfin : Summable (fun n : ℤ ↦ if n ∈ s then f n else 0) :=
    summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [hn]
  have hsum : (∑' n : ℤ, if n ∈ s then f n else 0) = ∑ n ∈ s, f n := by
    rw [tsum_eq_sum (s := s) (fun n hn ↦ by simp [hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  rw [← hsum, ← hf.tsum_sub hfin]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> ring

/-- General finite-window truncation bound for `roundNorm`: any nonempty `s : Finset ℤ` whose
complement is separated from `x` by `d + |x - round x| ≤ |x - n|` incurs truncation error
`O(exp (-k * d))` for all `k ≥ 1`. -/
theorem abs_roundNorm_sub_finset_le (x : ℝ) {k d M : ℝ} (hk : 1 ≤ k) (hM : 0 ≤ M)
    (s : Finset ℤ) (hs : s.Nonempty) (hbound : ∀ n ∈ s, |(n : ℝ)| ≤ M)
    (hdist : ∀ n ∉ s, d + |x - (round x : ℝ)| ≤ |x - (n : ℝ)|) :
    |roundNorm x k - (∑ n ∈ s, (n : ℝ) * rho n x k) / (∑ n ∈ s, rho n x k)| ≤
      (4 * Real.exp (d + 1 / 2) * ∑' n : ℤ, (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) *
        Real.exp (-k * d) := by
  have hk_pos : 0 < k := by linarith
  set D : ℝ := roundNormDen x k
  set DW : ℝ := ∑ n ∈ s, rho n x k
  set NW : ℝ := ∑ n ∈ s, (n : ℝ) * rho n x k
  set W : ℝ := NW / DW
  have hDW_pos : 0 < DW := Finset.sum_pos (fun n _ ↦ rho_pos n x hk_pos) hs
  have hD_low : (k / 4) * Real.exp (-k * |x - (round x : ℝ)|) ≤ D :=
    (quarter_mul_exp_le_rho (round x) x hk_pos.le).trans
      (rho_le_roundNormDen (round x) x hk_pos)
  have hlow_pos : 0 < (k / 4) * Real.exp (-k * |x - (round x : ℝ)|) := by positivity
  have hD_pos : 0 < D := hlow_pos.trans_le hD_low
  have hW_abs : |W| ≤ M := by
    rw [show W = NW / DW from rfl, abs_div, abs_of_pos hDW_pos, div_le_iff₀ hDW_pos,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [abs_mul, abs_of_nonneg (rho_nonneg n x hk_pos.le)]
    exact mul_le_mul_of_nonneg_right (hbound n hn) (rho_nonneg n x hk_pos.le)
  have hnum_tail :
      roundNormNum x k - NW = ∑' n : ℤ, (if n ∈ s then 0 else (n : ℝ) * rho n x k) := by
    rw [roundNormNum_def]
    exact tsum_sub_finset_sum_eq_tsum_ite (summable_int_mul_rho x hk_pos) s
  have hden_tail :
      roundNormDen x k - DW = ∑' n : ℤ, (if n ∈ s then 0 else rho n x k) := by
    rw [roundNormDen_def]
    exact tsum_sub_finset_sum_eq_tsum_ite (summable_rho x hk_pos) s
  have hs1 : Summable (fun n : ℤ ↦ if n ∈ s then (0 : ℝ) else (n : ℝ) * rho n x k) :=
    summable_ite_not_mem (summable_int_mul_rho x hk_pos) s
  have hs2 : Summable (fun n : ℤ ↦ if n ∈ s then (0 : ℝ) else rho n x k) :=
    summable_ite_not_mem (summable_rho x hk_pos) s
  have h_id :
      roundNorm x k - W =
        (∑' n : ℤ, (if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k)) / D := by
    have hsplit :
        (fun n : ℤ ↦ if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k) =
          fun n ↦ (if n ∈ s then 0 else (n : ℝ) * rho n x k) -
            W * (if n ∈ s then 0 else rho n x k) := by
      ext n
      split_ifs <;> ring
    rw [hsplit, hs1.tsum_sub (hs2.mul_left W), tsum_mul_left, ← hnum_tail, ← hden_tail]
    have hW_mul : W * DW = NW := div_mul_cancel₀ _ hDW_pos.ne'
    rw [mul_sub, hW_mul]
    change roundNormNum x k / D - W = ((roundNormNum x k - NW) - (W * D - NW)) / D
    field_simp [hD_pos.ne']
    ring
  have hs_base : Summable (fun n : ℤ ↦ (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) := by
    have hsA : Summable (fun n : ℤ ↦ |(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) :=
      (summable_int_mul_exp_neg_abs 1 x zero_lt_one).congr fun n ↦ by
        rw [one_mul, neg_one_mul]
    have hsB : Summable (fun n : ℤ ↦ M * Real.exp (-|x - (n : ℝ)|)) :=
      (summable_int_exp_neg_abs M x zero_lt_one).congr fun n ↦ by
        rw [neg_one_mul]
    exact (hsA.add hsB).congr fun n ↦ by ring
  set factor : ℝ := k * Real.exp (-k * |x - (round x : ℝ)|) *
    Real.exp (-k * d) * Real.exp (d + 1 / 2)
  have hrhs_sum :
      Summable (fun n : ℤ ↦ factor * ((|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|))) :=
    hs_base.mul_left factor
  have hterm : ∀ n : ℤ,
      ‖if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖ ≤
        factor * ((|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) := by
    intro n
    by_cases hn : n ∈ s
    · simp only [hn, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn, ↓reduceIte, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (rho_nonneg n x hk_pos.le)]
      have hdn : d + |x - (round x : ℝ)| ≤ |x - (n : ℝ)| := hdist n hn
      have hround_half : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_classicalRound_le_half x
      have hcoeff : |(n : ℝ) - W| ≤ |(n : ℝ)| + M := (abs_sub _ _).trans (by gcongr)
      have hrho_exp : rho n x k ≤ factor * Real.exp (-|x - (n : ℝ)|) := by
        have h1 := rho_le_exp n x hk_pos.le
        have hexp :
            Real.exp (-k * |x - (n : ℝ)|) ≤
              Real.exp (-k * |x - (round x : ℝ)|) * Real.exp (-k * d) *
                Real.exp (d + 1 / 2) * Real.exp (-|x - (n : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc rho n x k
            ≤ k * Real.exp (-k * |x - (n : ℝ)|) := h1
          _ ≤ k * (Real.exp (-k * |x - (round x : ℝ)|) * Real.exp (-k * d) *
                Real.exp (d + 1 / 2) * Real.exp (-|x - (n : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hexp hk_pos.le
          _ = factor * Real.exp (-|x - (n : ℝ)|) := by dsimp [factor]; ring
      calc |(n : ℝ) - W| * rho n x k
          ≤ (|(n : ℝ)| + M) * (factor * Real.exp (-|x - (n : ℝ)|)) :=
            mul_le_mul hcoeff hrho_exp (rho_nonneg n x hk_pos.le) (by positivity)
        _ = factor * ((|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) := by ring
  have hnorm_sum : Summable (fun n : ℤ ↦
      ‖if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs_sum
  have htsum_bound :
      |∑' n : ℤ, if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k| ≤
        factor * (∑' n : ℤ, (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' n : ℤ, if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖
        ≤ ∑' n : ℤ, ‖if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℤ, factor * ((|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) :=
          hnorm_sum.tsum_le_tsum hterm hrhs_sum
      _ = factor * (∑' n : ℤ, (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) := by
          rw [tsum_mul_left]
  rw [h_id, abs_div, abs_of_pos hD_pos]
  calc |∑' n : ℤ, if n ∈ s then (0 : ℝ) else ((n : ℝ) - W) * rho n x k| / D
      ≤ (factor * ∑' n : ℤ, (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) /
          ((k / 4) * Real.exp (-k * |x - (round x : ℝ)|)) :=
        div_le_div₀ (by positivity) htsum_bound hlow_pos hD_low
    _ = (4 * Real.exp (d + 1 / 2) *
          ∑' n : ℤ, (|(n : ℝ)| + M) * Real.exp (-|x - (n : ℝ)|)) * Real.exp (-k * d) := by
        dsimp [factor]
        have hk_ne : k ≠ 0 := hk_pos.ne'
        have hexp_ne : Real.exp (-k * |x - (round x : ℝ)|) ≠ 0 := Real.exp_ne_zero _
        field_simp [hk_ne, hexp_ne]

/-- Quantitative `R → ∞` truncation error bound for `roundSigma` valid for all `k > 0` and
`R ≥ 0`. -/
theorem abs_roundSigma_sub_roundSigmaWindow_le (x : ℝ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    |roundSigma x k - roundSigmaWindow x k R| ≤
      (∑' n : ℤ, |(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) *
        Real.exp (-(k / 2) * ((R : ℝ) - 1)) := by
  rw [roundSigma_def, roundSigmaWindow_def, tsum_sub_finset_sum_eq_tsum_ite
    (summable_roundSigmaTerm x hk)]
  have hrhs_sum : Summable (fun n : ℤ ↦
      Real.exp (-(k / 2) * ((R : ℝ) - 1)) * (|(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|))) :=
    (summable_int_mul_exp_neg_abs 1 x (half_pos hk)).congr (fun n ↦ by ring) |>.mul_left _
  have hterm : ∀ n : ℤ, ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖ ≤
      Real.exp (-(k / 2) * ((R : ℝ) - 1)) *
        (|(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by
    intro n
    by_cases hn : n ∈ neighborWindow x R
    · simp only [hn, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn, ↓reduceIte, roundSigmaTerm_def, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (sigmoidWindow_nonneg n x hk.le)]
      have hdist : (R : ℝ) ≤ |x - (n : ℝ)| := le_abs_sub_of_not_mem_neighborWindow hR hn
      have hexp :
          Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|) ≤
            Real.exp (-(k / 2) * ((R : ℝ) - 1)) * Real.exp (-(k / 2) * |x - (n : ℝ)|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc |(n : ℝ)| * sigmoidWindow n x k
          ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (sigmoidWindow_le_exp_abs n x k) (abs_nonneg _)
        _ ≤ |(n : ℝ)| *
              (Real.exp (-(k / 2) * ((R : ℝ) - 1)) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        _ = Real.exp (-(k / 2) * ((R : ℝ) - 1)) *
              (|(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by ring
  have hnorm_sum : Summable (fun n : ℤ ↦
      ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs_sum
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℤ, if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖
      ≤ ∑' n : ℤ, ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℤ, Real.exp (-(k / 2) * ((R : ℝ) - 1)) *
          (|(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
        hnorm_sum.tsum_le_tsum hterm hrhs_sum
    _ = (∑' n : ℤ, |(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) *
          Real.exp (-(k / 2) * ((R : ℝ) - 1)) := by
        rw [tsum_mul_left, mul_comm]

/-- For fixed `x : ℝ` and `k > 0`, `roundSigmaWindow x k R → roundSigma x k` as `R → ∞`. -/
theorem tendsto_roundSigmaWindow_atTop (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun R : ℕ ↦ roundSigmaWindow x k (R : ℤ)) atTop (𝓝 (roundSigma x k)) := by
  set C : ℝ := ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)
  have h_lin : Tendsto (fun R : ℕ ↦ -(k / 2) * ((R : ℝ) - 1)) atTop atBot := by
    have hnat : Tendsto (fun R : ℕ ↦ (R : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hmul := tendsto_neg_atTop_atBot.comp (hnat.const_mul_atTop (half_pos hk))
    refine hmul.congr fun R ↦ ?_
    dsimp
    ring
  have h_exp : Tendsto (fun R : ℕ ↦ Real.exp (-(k / 2) * ((R : ℝ) - 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_lin
  have h_bound : Tendsto (fun R : ℕ ↦ C * Real.exp (-(k / 2) * ((R : ℝ) - 1))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  have h_diff :
      Tendsto (fun R : ℕ ↦ roundSigma x k - roundSigmaWindow x k (R : ℤ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_bound
    filter_upwards with R
    rw [Real.norm_eq_abs]
    have hle := abs_roundSigma_sub_roundSigmaWindow_le x hk (Int.natCast_nonneg R)
    rwa [Int.cast_natCast] at hle
  have hsub := (tendsto_const_nhds (x := roundSigma x k)).sub h_diff
  rw [sub_zero] at hsub
  exact hsub.congr fun R ↦ by ring

/-- Quantitative `R → ∞` truncation error bound for `roundNorm` valid for all `k > 0` and
`R ≥ 0`. -/
theorem abs_roundNorm_sub_roundNormWindow_le (x : ℝ) {k : ℝ} (hk : 0 < k) {R : ℤ} (hR : 0 ≤ R) :
    |roundNorm x k - roundNormWindow x k R| ≤
      (((∑' n : ℤ, k * (|(n : ℝ)| +
          (∑' m : ℤ, |(m : ℝ)| * rho m x k) / roundNormWindowDen x k 0) *
          Real.exp (-(k / 2) * |x - (n : ℝ)|))) / roundNormDen x k) *
        Real.exp (-(k / 2) * (R : ℝ)) := by
  set M : ℝ := (∑' m : ℤ, |(m : ℝ)| * rho m x k) / roundNormWindowDen x k 0
  set D : ℝ := roundNormDen x k
  set W : ℝ := roundNormWindow x k R
  have hD_pos : 0 < D := roundNormDen_pos x hk
  have hD0_pos : 0 < roundNormWindowDen x k 0 := roundNormWindowDen_pos x hk le_rfl
  have hDW_pos : 0 < roundNormWindowDen x k R := roundNormWindowDen_pos x hk hR
  have hsub_win : neighborWindow x 0 ⊆ neighborWindow x R := by
    intro n hn
    rw [mem_neighborWindow_iff] at hn ⊢
    omega
  have hD0_le_DW : roundNormWindowDen x k 0 ≤ roundNormWindowDen x k R :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_win fun n _ _ ↦ rho_nonneg n x hk.le
  have h_abs_rho_sum : Summable (fun m : ℤ ↦ |(m : ℝ)| * rho m x k) := by
    refine .of_norm_bounded (summable_int_mul_exp_neg_abs k x hk) fun m ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (rho_nonneg m x hk.le))]
    calc |(m : ℝ)| * rho m x k
        ≤ |(m : ℝ)| * (k * Real.exp (-k * |x - (m : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (rho_le_exp m x hk.le) (abs_nonneg _)
      _ = k * |(m : ℝ)| * Real.exp (-k * |x - (m : ℝ)|) := by ring
  have hW_abs : |W| ≤ M := by
    rw [show W = roundNormWindow x k R from rfl, roundNormWindow_def, abs_div,
      abs_of_pos hDW_pos]
    have hnum_le : |roundNormWindowNum x k R| ≤ ∑' m : ℤ, |(m : ℝ)| * rho m x k := by
      rw [roundNormWindowNum_def]
      calc |∑ m ∈ neighborWindow x R, (m : ℝ) * rho m x k|
          ≤ ∑ m ∈ neighborWindow x R, |(m : ℝ) * rho m x k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ neighborWindow x R, |(m : ℝ)| * rho m x k := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (rho_nonneg m x hk.le)]
        _ ≤ ∑' m : ℤ, |(m : ℝ)| * rho m x k :=
            h_abs_rho_sum.sum_le_tsum _ fun m _ ↦ mul_nonneg (abs_nonneg _) (rho_nonneg m x hk.le)
    exact div_le_div₀ (tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _) (rho_nonneg m x hk.le))
      hnum_le hD0_pos hD0_le_DW
  have hnum_tail :
      roundNormNum x k - roundNormWindowNum x k R =
        ∑' n : ℤ, (if n ∈ neighborWindow x R then 0 else (n : ℝ) * rho n x k) := by
    rw [roundNormNum_def, roundNormWindowNum_def]
    exact tsum_sub_finset_sum_eq_tsum_ite (summable_int_mul_rho x hk) (neighborWindow x R)
  have hden_tail :
      roundNormDen x k - roundNormWindowDen x k R =
        ∑' n : ℤ, (if n ∈ neighborWindow x R then 0 else rho n x k) := by
    rw [roundNormDen_def, roundNormWindowDen_def]
    exact tsum_sub_finset_sum_eq_tsum_ite (summable_rho x hk) (neighborWindow x R)
  have hs1 :
      Summable (fun n : ℤ ↦ if n ∈ neighborWindow x R then (0 : ℝ) else (n : ℝ) * rho n x k) :=
    summable_ite_not_mem (summable_int_mul_rho x hk) (neighborWindow x R)
  have hs2 : Summable (fun n : ℤ ↦ if n ∈ neighborWindow x R then (0 : ℝ) else rho n x k) :=
    summable_ite_not_mem (summable_rho x hk) (neighborWindow x R)
  have h_id :
      roundNorm x k - W =
        (∑' n : ℤ,
          (if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k)) / D := by
    have hsplit :
        (fun n : ℤ ↦ if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k) =
          fun n ↦ (if n ∈ neighborWindow x R then 0 else (n : ℝ) * rho n x k) -
            W * (if n ∈ neighborWindow x R then 0 else rho n x k) := by
      ext n
      split_ifs <;> ring
    rw [hsplit, hs1.tsum_sub (hs2.mul_left W), tsum_mul_left, ← hnum_tail, ← hden_tail]
    have hW_mul : W * roundNormWindowDen x k R = roundNormWindowNum x k R := by
      change roundNormWindow x k R * roundNormWindowDen x k R = roundNormWindowNum x k R
      rw [roundNormWindow_def, div_mul_cancel₀ _ hDW_pos.ne']
    rw [mul_sub, hW_mul]
    change roundNormNum x k / D - W =
      ((roundNormNum x k - roundNormWindowNum x k R) - (W * D - roundNormWindowNum x k R)) / D
    field_simp [hD_pos.ne']
    ring
  have hM_nonneg : 0 ≤ M :=
    div_nonneg (tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _) (rho_nonneg m x hk.le)) hD0_pos.le
  have hrhs_sum : Summable (fun n : ℤ ↦
      Real.exp (-(k / 2) * (R : ℝ)) *
        (k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|))) := by
    have hsA : Summable (fun n : ℤ ↦ k * |(n : ℝ)| * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
      (summable_int_mul_exp_neg_abs k x (half_pos hk)).congr fun n ↦ by ring
    have hsB : Summable (fun n : ℤ ↦ (k * M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
      (summable_int_exp_neg_abs (k * M) x (half_pos hk)).congr fun n ↦ by ring
    refine (hsA.add hsB).congr (fun n ↦ ?_) |>.mul_left _
    ring
  have hterm : ∀ n : ℤ,
      ‖if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖ ≤
        Real.exp (-(k / 2) * (R : ℝ)) *
          (k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by
    intro n
    by_cases hn : n ∈ neighborWindow x R
    · simp only [hn, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn, ↓reduceIte, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (rho_nonneg n x hk.le)]
      have hdist : (R : ℝ) ≤ |x - (n : ℝ)| := le_abs_sub_of_not_mem_neighborWindow hR hn
      have hcoeff : |(n : ℝ) - W| ≤ |(n : ℝ)| + M := (abs_sub _ _).trans (by gcongr)
      have hrho_exp :
          rho n x k ≤
            Real.exp (-(k / 2) * (R : ℝ)) * (k * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by
        have h1 := rho_le_exp n x hk.le
        have hexp :
            Real.exp (-k * |x - (n : ℝ)|) ≤
              Real.exp (-(k / 2) * (R : ℝ)) * Real.exp (-(k / 2) * |x - (n : ℝ)|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc rho n x k
            ≤ k * Real.exp (-k * |x - (n : ℝ)|) := h1
          _ ≤ k * (Real.exp (-(k / 2) * (R : ℝ)) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hexp hk.le
          _ = Real.exp (-(k / 2) * (R : ℝ)) * (k * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by ring
      calc |(n : ℝ) - W| * rho n x k
          ≤ (|(n : ℝ)| + M) *
              (Real.exp (-(k / 2) * (R : ℝ)) * (k * Real.exp (-(k / 2) * |x - (n : ℝ)|))) :=
            mul_le_mul hcoeff hrho_exp (rho_nonneg n x hk.le) (by positivity)
        _ = Real.exp (-(k / 2) * (R : ℝ)) *
              (k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) := by ring
  have hnorm_sum : Summable (fun n : ℤ ↦
      ‖if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs_sum
  have htsum_bound :
      |∑' n : ℤ, if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k| ≤
        (∑' n : ℤ, k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) *
          Real.exp (-(k / 2) * (R : ℝ)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' n : ℤ, if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖
        ≤ ∑' n : ℤ, ‖if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℤ, Real.exp (-(k / 2) * (R : ℝ)) *
            (k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) :=
          hnorm_sum.tsum_le_tsum hterm hrhs_sum
      _ = (∑' n : ℤ, k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) *
            Real.exp (-(k / 2) * (R : ℝ)) := by
          rw [tsum_mul_left, mul_comm]
  rw [h_id, abs_div, abs_of_pos hD_pos]
  calc |∑' n : ℤ, if n ∈ neighborWindow x R then (0 : ℝ) else ((n : ℝ) - W) * rho n x k| / D
      ≤ ((∑' n : ℤ, k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) *
          Real.exp (-(k / 2) * (R : ℝ))) / D :=
        div_le_div_of_nonneg_right htsum_bound hD_pos.le
    _ = ((∑' n : ℤ, k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) / D) *
          Real.exp (-(k / 2) * (R : ℝ)) := by ring

/-- For fixed `x : ℝ` and `k > 0`, `roundNormWindow x k R → roundNorm x k` as `R → ∞`. -/
theorem tendsto_roundNormWindow_atTop (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun R : ℕ ↦ roundNormWindow x k (R : ℤ)) atTop (𝓝 (roundNorm x k)) := by
  set M : ℝ := (∑' m : ℤ, |(m : ℝ)| * rho m x k) / roundNormWindowDen x k 0
  set C : ℝ := (∑' n : ℤ, k * (|(n : ℝ)| + M) * Real.exp (-(k / 2) * |x - (n : ℝ)|)) /
    roundNormDen x k
  have h_lin : Tendsto (fun R : ℕ ↦ -(k / 2) * (R : ℝ)) atTop atBot := by
    have hmul := tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hk))
    refine hmul.congr fun R ↦ ?_
    dsimp
    ring
  have h_exp : Tendsto (fun R : ℕ ↦ Real.exp (-(k / 2) * (R : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_lin
  have h_bound : Tendsto (fun R : ℕ ↦ C * Real.exp (-(k / 2) * (R : ℝ))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  have h_diff :
      Tendsto (fun R : ℕ ↦ roundNorm x k - roundNormWindow x k (R : ℤ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_bound
    filter_upwards with R
    rw [Real.norm_eq_abs]
    have hle := abs_roundNorm_sub_roundNormWindow_le x hk (Int.natCast_nonneg R)
    rwa [Int.cast_natCast] at hle
  have hsub := (tendsto_const_nhds (x := roundNorm x k)).sub h_diff
  rw [sub_zero] at hsub
  exact hsub.congr fun R ↦ by ring

/-- Sharp fixed-`R` truncation bound for `roundSigma` (`k ≥ 1`, `R ≥ 0`): error decays as
`O(exp (-k * (R - 1 / 2)))`. -/
theorem abs_roundSigma_sub_roundSigmaWindow_le_of_one_le (x : ℝ) {k : ℝ} (hk : 1 ≤ k)
    {R : ℤ} (hR : 0 ≤ R) :
    |roundSigma x k - roundSigmaWindow x k R| ≤
      (Real.exp (R : ℝ) * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) *
        Real.exp (-k * ((R : ℝ) - 1 / 2)) := by
  have hk_pos : 0 < k := by linarith
  rw [roundSigma_def, roundSigmaWindow_def, tsum_sub_finset_sum_eq_tsum_ite
    (summable_roundSigmaTerm x hk_pos)]
  have hs_base : Summable (fun n : ℤ ↦ |(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) :=
    (summable_int_mul_exp_neg_abs 1 x zero_lt_one).congr fun n ↦ by
      rw [one_mul, neg_one_mul]
  have hrhs_sum : Summable (fun n : ℤ ↦
      (Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
        (|(n : ℝ)| * Real.exp (-|x - (n : ℝ)|))) :=
    hs_base.mul_left _
  have hterm : ∀ n : ℤ, ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖ ≤
      (Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
        (|(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) := by
    intro n
    by_cases hn : n ∈ neighborWindow x R
    · simp only [hn, ↓reduceIte, norm_zero]
      positivity
    · simp only [hn, ↓reduceIte, roundSigmaTerm_def, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (sigmoidWindow_nonneg n x hk_pos.le)]
      have hdist : (R : ℝ) ≤ |x - (n : ℝ)| := le_abs_sub_of_not_mem_neighborWindow hR hn
      have hexp :
          Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|) ≤
            (Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
              Real.exp (-|x - (n : ℝ)|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc |(n : ℝ)| * sigmoidWindow n x k
          ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |x - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (sigmoidWindow_le_exp_abs n x k) (abs_nonneg _)
        _ ≤ |(n : ℝ)| * ((Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
              Real.exp (-|x - (n : ℝ)|)) := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        _ = (Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
              (|(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) := by ring
  have hnorm_sum : Summable (fun n : ℤ ↦
      ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs_sum
  rw [← Real.norm_eq_abs]
  calc ‖∑' n : ℤ, if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖
      ≤ ∑' n : ℤ, ‖if n ∈ neighborWindow x R then (0 : ℝ) else roundSigmaTerm n x k‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℤ, (Real.exp (-k * ((R : ℝ) - 1 / 2)) * Real.exp (R : ℝ)) *
          (|(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) :=
        hnorm_sum.tsum_le_tsum hterm hrhs_sum
    _ = (Real.exp (R : ℝ) * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)) *
          Real.exp (-k * ((R : ℝ) - 1 / 2)) := by
        rw [tsum_mul_left]
        ring

/-- Sharp fixed-`R` truncation bound for `roundNorm` (`k ≥ 1`, `R ≥ 1`): error decays as
`O(exp (-k * R))`. -/
theorem abs_roundNorm_sub_roundNormWindow_le_of_one_le (x : ℝ) {k : ℝ} (hk : 1 ≤ k)
    {R : ℤ} (hR : 1 ≤ R) :
    |roundNorm x k - roundNormWindow x k R| ≤
      (4 * Real.exp ((R : ℝ) + 1 / 2) *
        ∑' n : ℤ, (|(n : ℝ)| + (|(⌊x⌋ : ℝ)| + (R : ℝ))) * Real.exp (-|x - (n : ℝ)|)) *
        Real.exp (-k * (R : ℝ)) := by
  have hR0 : 0 ≤ R := by omega
  refine abs_roundNorm_sub_finset_le x hk (by positivity) (neighborWindow x R)
    (neighborWindow_nonempty x hR0) (fun n hn ↦ ?_)
    (fun n hn ↦ add_abs_sub_round_le_of_not_mem_neighborWindow hR0 hn)
  rw [mem_neighborWindow_iff] at hn
  rw [abs_le]
  have hlow : (⌊x⌋ : ℝ) - (R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hhigh : (n : ℝ) ≤ (⌊x⌋ : ℝ) + (R : ℝ) := by exact_mod_cast hn.2
  exact ⟨by linarith [neg_abs_le (⌊x⌋ : ℝ)], by linarith [le_abs_self (⌊x⌋ : ℝ)]⟩

/-- For every fixed `R ≥ 1`, `roundSigma x k - roundSigmaWindow x k R → 0` as `k → ∞`. -/
theorem tendsto_roundSigma_sub_roundSigmaWindow_zero (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundSigma x k - roundSigmaWindow x k R) atTop (𝓝 0) := by
  have hdelta : 0 < (R : ℝ) - 1 / 2 := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  set C : ℝ := Real.exp (R : ℝ) * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|x - (n : ℝ)|)
  have h_exp : Tendsto (fun k : ℝ ↦ Real.exp (-k * ((R : ℝ) - 1 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hdelta)
  have h_bound : Tendsto (fun k : ℝ ↦ C * Real.exp (-k * ((R : ℝ) - 1 / 2))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_roundSigma_sub_roundSigmaWindow_le_of_one_le x hk (by omega)

/-- For every fixed `R ≥ 1`, `roundNorm x k - roundNormWindow x k R → 0` as `k → ∞`. -/
theorem tendsto_roundNorm_sub_roundNormWindow_zero (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundNorm x k - roundNormWindow x k R) atTop (𝓝 0) := by
  have hdelta : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set C : ℝ := 4 * Real.exp ((R : ℝ) + 1 / 2) *
    ∑' n : ℤ, (|(n : ℝ)| + (|(⌊x⌋ : ℝ)| + (R : ℝ))) * Real.exp (-|x - (n : ℝ)|)
  have h_exp : Tendsto (fun k : ℝ ↦ Real.exp (-k * (R : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hdelta)
  have h_bound : Tendsto (fun k : ℝ ↦ C * Real.exp (-k * (R : ℝ))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_roundNorm_sub_roundNormWindow_le_of_one_le x hk hR

/-- Away from half-integers, the fixed-window truncation `roundSigmaWindow x k R` (`R ≥ 1`, e.g.
`R = 2`) converges to `classicalRound x` as `k → ∞`. -/
theorem tendsto_roundSigmaWindow_classicalRound {x : ℝ} (hx : ¬IsHalfInt x)
    {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundSigmaWindow x k R) atTop (𝓝 (classicalRound x)) := by
  have h := (tendsto_roundSigma_classicalRound hx).sub
    (tendsto_roundSigma_sub_roundSigmaWindow_zero x hR)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Away from half-integers, the fixed-window truncation `roundNormWindow x k R` (`R ≥ 1`, e.g.
`R = 2`) converges to `classicalRound x` as `k → ∞`. -/
theorem tendsto_roundNormWindow_classicalRound {x : ℝ} (hx : ¬IsHalfInt x)
    {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundNormWindow x k R) atTop (𝓝 (classicalRound x)) := by
  have h := (tendsto_roundNorm_classicalRound hx).sub
    (tendsto_roundNorm_sub_roundNormWindow_zero x hR)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Across all of `ℝ`, `roundSigmaWindow x k R` (`R ≥ 1`) converges to `midpointRound x` as
`k → ∞`. -/
theorem tendsto_roundSigmaWindow_midpointRound (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundSigmaWindow x k R) atTop (𝓝 (midpointRound x)) := by
  have h := (tendsto_roundSigma_midpointRound x).sub
    (tendsto_roundSigma_sub_roundSigmaWindow_zero x hR)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

/-- Across all of `ℝ`, `roundNormWindow x k R` (`R ≥ 1`) converges to `midpointRound x` as
`k → ∞`. -/
theorem tendsto_roundNormWindow_midpointRound (x : ℝ) {R : ℤ} (hR : 1 ≤ R) :
    Tendsto (fun k : ℝ ↦ roundNormWindow x k R) atTop (𝓝 (midpointRound x)) := by
  have h := (tendsto_roundNorm_midpointRound x).sub
    (tendsto_roundNorm_sub_roundNormWindow_zero x hR)
  rw [sub_zero] at h
  exact h.congr fun k ↦ by ring

end Papers.arxiv_2504_19026
