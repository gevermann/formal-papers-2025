module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_11249.KKTCaseNuZero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Secular Equation, Proposition 2, Case `ν ≠ 0`, and Tikhonov Identity

This module formalizes Subsection 3.2 (the scalar secular function `g(ν)`, Proposition 2,
KKT verification and primal recovery for `ν ≠ 0`, and the full-column-rank Tikhonov matrix
identity) of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong Qu, *"Fast and Efficient
Implementation of the Maximum Likelihood Estimation for the Linear Regression with Gaussian Model
Uncertainty"*, `arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.dualResidualG_zero`, `thresholdS_eq_dualResidualG_zero_div`,
  `thresholdS_sign_iff_dualResidualG_zero`, `dualResidualG_zero_neg_of_tailNormSq_eq_zero`,
  `dualResidualG_half_M`, `dualResidualG_half_M_nonneg`, `dualResidualG_half_M_eq_zero_iff`:
  closed-form boundary values of `g(ν)` at `0` and `M / 2` and sign equivalence with `S`.
* `Papers.arxiv_2507_11249.hasDerivAt_dualResidualG`, `dualResidualGDeriv_pos`,
  `strictMonoOn_dualResidualG`, `strictMonoOn_dualResidualG_Ioi`,
  `existsUnique_root_dualResidualG_Icc_zero_half_M`,
  `existsUnique_root_dualResidualG_Ioc_zero_half_M`,
  `dualResidualG_zero_neg_of_root_pos`,
  `tendsto_dualResidualG_nhdsWithin_Ioi_atBot`,
  `existsUnique_root_dualResidualG_Ioc_of_exists_le_zero`,
  `existsUnique_root_dualResidualG_Ioc`: differentiability, strict monotonicity, pole asymptotics,
  and root existence/uniqueness (Proposition 2).
* `Papers.arxiv_2507_11249.dualEta`, `dualZ_pos`, `isGeneralKKT_of_dualResidualG_eq_zero`,
  `isInteriorKKT_of_dualResidualG_eq_zero`, `recoverRotXFromLifted_dualW_dualZ`,
  `reconstructRotXNuNonzero_castLE_eq_div_add`, `reconstructRotXNuNonzero_zero_castLE`: KKT
  verification, primal recovery, and equivalent algebraic forms for roots of `g(ν) = 0`.
* `Papers.arxiv_2507_11249.posDef_gram_add_smul_one`,
  `unrotVec_reconstructRotXNuNonzero_eq_tikhonov`: positive definiteness of
  `Hᵀ H + 2 ν* σ_e^2 I_N` and the full-column-rank Tikhonov matrix identity.

## Source correspondence

* `main_SP.tex`, Subsection 3.2 (`\label{subcasenunot0}`,
  lines 571–652): all main declarations above.

## Formalization Notes

See `README.md#formalization-notes` for:
1. the sharp condition for `lim_{ν → (-λ_R^2 / (2 σ_e^2))⁺} g(ν) = -∞` in
   Proposition `\label{prop2}` when `ỹ_j = 0` on all minimal singular modes;
2. the nonzero dual multiplier `η_j = (1/2) λ_j^2 + ν* σ_e^2` on boundary modes `ỹ_j = 0`;
3. the sign discrepancy `g(0) > 0` vs `g(0) < 0` at `main_SP.tex` line 591 when `ν* > 0`.
-/

public section

namespace Papers.arxiv_2507_11249

open Matrix
open scoped BigOperators Topology

/-! ### 1. Secular Function `g(ν)`, Derivative, Monotonicity, and Proposition 2 (`§3.2`) -/

/-- Closed-form evaluation of `g(0)` (`main_SP.tex`, Eq. `\label{g0}`). -/
theorem dualResidualG_zero {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (hlam : ∀ j : Fin R, lam j ≠ 0) :
    dualResidualG hRM lam yTilde σeSq σepsSq 0 =
      (1 / 2 : ℝ) * tailNormSq R yTilde -
        ((M : ℝ) / 2) *
          ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq) := by
  rw [dualResidualG_def]
  simp only [mul_zero, zero_mul, zero_div, Finset.sum_const_zero, zero_add, add_zero]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlj : lam j ≠ 0 := hlam j
  field_simp [hlj]

/-- Exact proportionality `S = g(0) / ((1/2) ‖ỹ_{R+1:M}‖_2^2 σ_e^2)` relating the rank-deficient
threshold `S` and `g(0)` (`main_SP.tex`, Eq. `\label{Sg0}`). -/
theorem thresholdS_eq_dualResidualG_zero_div {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hlam : ∀ j : Fin R, lam j ≠ 0) (htail : tailNormSq R yTilde ≠ 0) (hσe : σeSq ≠ 0) :
    thresholdS hRM lam yTilde σeSq σepsSq =
      dualResidualG hRM lam yTilde σeSq σepsSq 0 /
        ((1 / 2 : ℝ) * tailNormSq R yTilde * σeSq) := by
  rw [thresholdS_def, dualResidualG_zero hRM yTilde σeSq σepsSq hlam]
  have hsum :
      ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2 =
        σeSq * ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  field_simp [htail, hσe]

/-- Sign equivalence between `S` and `g(0)` whenever `0 < ‖ỹ_{R+1:M}‖_2^2` and `0 < σ_e^2`
(`main_SP.tex`, line 651). -/
theorem thresholdS_sign_iff_dualResidualG_zero {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hlam : ∀ j : Fin R, lam j ≠ 0) (htail : 0 < tailNormSq R yTilde) (hσe : 0 < σeSq) :
    (0 < thresholdS hRM lam yTilde σeSq σepsSq ↔ 0 < dualResidualG hRM lam yTilde σeSq σepsSq 0) ∧
      (thresholdS hRM lam yTilde σeSq σepsSq = 0 ↔
        dualResidualG hRM lam yTilde σeSq σepsSq 0 = 0) ∧
      (thresholdS hRM lam yTilde σeSq σepsSq < 0 ↔
        dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0) := by
  rw [thresholdS_eq_dualResidualG_zero_div hRM hlam htail.ne' hσe.ne']
  have hden : 0 < (1 / 2 : ℝ) * tailNormSq R yTilde * σeSq := by positivity
  exact ⟨div_pos_iff_of_pos_right hden, div_eq_zero_iff.trans (or_iff_left hden.ne'),
    div_neg_iff.trans ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.2 (not_lt.mpr hden.le)) (·.1),
      fun h ↦ Or.inr ⟨h, hden⟩⟩⟩

/-- When the tail residual vanishes (`‖ỹ_{R+1:M}‖_2^2 = 0`, in particular when `R = M`),
`g(0) < 0` for `1 ≤ M`, `0 ≤ σ_e^2`, and `0 < σ_ε^2`. -/
theorem dualResidualG_zero_neg_of_tailNormSq_eq_zero {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, lam j ≠ 0)
    (htail : tailNormSq R yTilde = 0) :
    dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 := by
  rw [dualResidualG_zero hRM yTilde σeSq σepsSq hlam, htail, mul_zero, zero_sub]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hsum_nonneg : 0 ≤ ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg hσe (sq_nonneg _)) (sq_nonneg _)
  have hpos : 0 < ((M : ℝ) / 2) *
      ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq) := by
    positivity
  linarith

/-- Closed-form evaluation of `g(M / 2)` (`main_SP.tex`, line 586). -/
theorem dualResidualG_half_M {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ)
    (hdenom : ∀ j : Fin R, lam j ^ 2 + (M : ℝ) * σeSq ≠ 0) :
    dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2) =
      (∑ j : Fin R,
          (M : ℝ) ^ 2 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 /
            (2 * (lam j ^ 2 + (M : ℝ) * σeSq) ^ 2)) +
        (1 / 2 : ℝ) * tailNormSq R yTilde := by
  rw [dualResidualG_def]
  have hmul_sum :
      ((M : ℝ) / 2) *
          ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ((M : ℝ) / 2) * σeSq) ^ 2) + σepsSq) =
        (∑ j : Fin R, ((M : ℝ) / 2) * (σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ((M : ℝ) / 2) * σeSq) ^ 2)) + ((M : ℝ) / 2) * σepsSq := by
    rw [mul_add, Finset.mul_sum]
  rw [hmul_sum]
  have hcombine :
      (∑ j : Fin R,
            yTilde (Fin.castLE hRM j) ^ 2 * ((M : ℝ) / 2) * σeSq /
              (lam j ^ 2 + 2 * ((M : ℝ) / 2) * σeSq)) -
          (∑ j : Fin R,
            ((M : ℝ) / 2) * (σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ((M : ℝ) / 2) * σeSq) ^ 2)) =
        ∑ j : Fin R,
          (M : ℝ) ^ 2 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 /
            (2 * (lam j ^ 2 + (M : ℝ) * σeSq) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : lam j ^ 2 + (M : ℝ) * σeSq ≠ 0 := hdenom j
    have h2 : lam j ^ 2 + 2 * ((M : ℝ) / 2) * σeSq = lam j ^ 2 + (M : ℝ) * σeSq := by ring
    rw [h2]
    field_simp [hd]
    ring
  linarith

/-- Nonnegativity `0 ≤ g(M / 2)` (`main_SP.tex`, line 586). -/
theorem dualResidualG_half_M_nonneg {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) {σeSq : ℝ} (σepsSq : ℝ)
    (hdenom : ∀ j : Fin R, lam j ^ 2 + (M : ℝ) * σeSq ≠ 0) :
    0 ≤ dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2) := by
  rw [dualResidualG_half_M hRM yTilde σeSq σepsSq hdenom]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) ?_
  rw [tailNormSq_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact characterization of equality `g(M / 2) = 0`: for `1 ≤ M`, `0 < σ_e^2`, and
`∀ j, 0 < lam j`, `g(M / 2) = 0` holds if and only if `ỹ = 0` (correcting the remark at
`main_SP.tex` line 588 that omitted the `ỹ = 0` case when `σ_e^2 > 0`). -/
theorem dualResidualG_half_M_eq_zero_iff {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq : ℝ} (σepsSq : ℝ)
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j) :
    dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2) = 0 ↔ yTilde = 0 := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hdenom : ∀ j : Fin R, lam j ^ 2 + (M : ℝ) * σeSq ≠ 0 := by
    intro j
    have hlj : 0 < lam j := hlam j
    positivity
  rw [dualResidualG_half_M hRM yTilde σeSq σepsSq hdenom]
  constructor
  · intro hzero
    have h1_nonneg :
        0 ≤ ∑ j : Fin R,
          (M : ℝ) ^ 2 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 /
            (2 * (lam j ^ 2 + (M : ℝ) * σeSq) ^ 2) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have h2_nonneg : 0 ≤ (1 / 2 : ℝ) * tailNormSq R yTilde := by
      rw [tailNormSq_def]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1_zero :
        ∑ j : Fin R,
          (M : ℝ) ^ 2 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 /
            (2 * (lam j ^ 2 + (M : ℝ) * σeSq) ^ 2) = 0 := by linarith
    have h2_zero : tailNormSq R yTilde = 0 := by linarith
    have hpref_zero : ∀ j : Fin R, yTilde (Fin.castLE hRM j) = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by positivity)).mp h1_zero
        j (Finset.mem_univ j)
      have hden_pos : 0 < 2 * (lam j ^ 2 + (M : ℝ) * σeSq) ^ 2 := by
        have hlj : 0 < lam j := hlam j
        positivity
      have hnum_zero : (M : ℝ) ^ 2 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hj).resolve_right hden_pos.ne'
      have hcoeff_pos : 0 < (M : ℝ) ^ 2 * σeSq ^ 2 := by positivity
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum_zero).resolve_left hcoeff_pos.ne')
    have htail_zero : ∀ i : Fin M, R ≤ (i : ℕ) → yTilde i = 0 := by
      intro i hi
      rw [tailNormSq_def] at h2_zero
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (yTilde k))).mp h2_zero
        i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact sq_eq_zero_iff.mp hsq
    funext i
    by_cases hi : (i : ℕ) < R
    · exact hpref_zero ⟨i.1, hi⟩
    · exact htail_zero i (not_lt.mp hi)
  · intro hy0
    subst hy0
    simp [tailNormSq_def]

/-- Exact derivative of `g(ν)` away from its poles `λ_j^2 + 2 ν σ_e^2 = 0`
(`main_SP.tex`, line 582). -/
theorem hasDerivAt_dualResidualG {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) {ν : ℝ}
    (hdenom : ∀ j : Fin R, lam j ^ 2 + 2 * ν * σeSq ≠ 0) :
    HasDerivAt (dualResidualG hRM lam yTilde σeSq σepsSq)
      (dualResidualGDeriv hRM lam yTilde σeSq σepsSq ν) ν := by
  have hfun_eq :
      dualResidualG hRM lam yTilde σeSq σepsSq = fun x ↦
        (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * x * σeSq / (lam j ^ 2 + 2 * x * σeSq)) +
          (1 / 2 : ℝ) * tailNormSq R yTilde -
          ((M : ℝ) / 2) *
            ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
                (lam j ^ 2 + 2 * x * σeSq) ^ 2) + σepsSq) +
          x * σepsSq := by
    funext x
    exact dualResidualG_def hRM lam yTilde σeSq σepsSq x
  rw [hfun_eq, dualResidualGDeriv_def]
  have hd_lin : ∀ j : Fin R,
      HasDerivAt (fun x ↦ lam j ^ 2 + 2 * x * σeSq) (2 * σeSq) ν := by
    intro j
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 * σeSq) * x) (2 * σeSq) ν := by
      simpa using (hasDerivAt_id ν).const_mul (2 * σeSq)
    have h2 : HasDerivAt (fun x : ℝ ↦ lam j ^ 2 + (2 * σeSq) * x) (2 * σeSq) ν :=
      h1.const_add (lam j ^ 2)
    convert h2 using 1
    funext x
    ring
  have hsum1 :
      HasDerivAt
        (fun x ↦ ∑ j : Fin R,
          yTilde (Fin.castLE hRM j) ^ 2 * x * σeSq / (lam j ^ 2 + 2 * x * σeSq))
        (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * σeSq /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) ν := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hnum : HasDerivAt (fun x : ℝ ↦ yTilde (Fin.castLE hRM j) ^ 2 * x * σeSq)
        (yTilde (Fin.castLE hRM j) ^ 2 * σeSq) ν := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (yTilde (Fin.castLE hRM j) ^ 2 * σeSq) * x)
          (yTilde (Fin.castLE hRM j) ^ 2 * σeSq) ν := by
        simpa using (hasDerivAt_id ν).const_mul (yTilde (Fin.castLE hRM j) ^ 2 * σeSq)
      convert h1 using 1
      funext x
      ring
    convert hnum.fun_div (hd_lin j) (hdenom j) using 1
    ring
  have hsum2 :
      HasDerivAt
        (fun x ↦ ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * x * σeSq) ^ 2)
        (∑ j : Fin R,
          -(4 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 3)) ν := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun x ↦ (lam j ^ 2 + 2 * x * σeSq) ^ 2)
        (2 * (lam j ^ 2 + 2 * ν * σeSq) ^ (2 - 1) * (2 * σeSq)) ν :=
      (hd_lin j).pow 2
    have hdiv := (hasDerivAt_const ν (σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2)).fun_div
      hpow (pow_ne_zero 2 (hdenom j))
    convert hdiv using 1
    set d := lam j ^ 2 + 2 * ν * σeSq
    have hd : d ≠ 0 := hdenom j
    have hpow4 : (d ^ 2) ^ 2 = d ^ 4 := by ring
    rw [hpow4]
    field_simp [hd]
    ring
  have hpart1 :
      HasDerivAt
        (fun x ↦
          (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * x * σeSq / (lam j ^ 2 + 2 * x * σeSq)) +
            (1 / 2 : ℝ) * tailNormSq R yTilde)
        (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * σeSq /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) ν :=
    hsum1.add_const _
  have hpart2 :
      HasDerivAt
        (fun x ↦ ((M : ℝ) / 2) *
          ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * x * σeSq) ^ 2) + σepsSq))
        (((M : ℝ) / 2) * ∑ j : Fin R,
          -(4 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 3)) ν :=
    (hsum2.add_const σepsSq).const_mul ((M : ℝ) / 2)
  have hpart3 : HasDerivAt (fun x : ℝ ↦ x * σepsSq) σepsSq ν := by
    simpa using (hasDerivAt_id ν).mul_const σepsSq
  convert (hpart1.sub hpart2).add hpart3 using 1
  simp only [Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
  have hfactor :
      ((M : ℝ) / 2) *
          (∑ j : Fin R, 4 * σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 3) =
        2 * (M : ℝ) *
          (∑ j : Fin R, σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 3) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Positivity of `g'(ν)` on the pole-free positive-denominator domain
(`main_SP.tex`, line 584). -/
theorem dualResidualGDeriv_pos {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) {σeSq σepsSq ν : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq) :
    0 < dualResidualGDeriv hRM lam yTilde σeSq σepsSq ν := by
  rw [dualResidualGDeriv_def]
  have h1 : 0 ≤ ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * σeSq /
      (lam j ^ 2 + 2 * ν * σeSq) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by
      have hd := hdenom j
      positivity
  have h2 : 0 ≤ 2 * (M : ℝ) *
      ∑ j : Fin R, σeSq ^ 2 * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
        (lam j ^ 2 + 2 * ν * σeSq) ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
      have hd := hdenom j
      positivity)
  linarith

/-- Strict monotonicity of `g(ν)` on the convex pole-free domain
`{ν | ∀ j : Fin R, 0 < λ_j^2 + 2 ν σ_e^2}` (`main_SP.tex`, Proposition `\label{prop2}` part 1). -/
theorem strictMonoOn_dualResidualG {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) :
    StrictMonoOn (dualResidualG hRM lam yTilde σeSq σepsSq)
      {ν : ℝ | ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq} := by
  let D : Set ℝ := {ν : ℝ | ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq}
  have hD_conv : Convex ℝ D := by
    intro a ha b hb u v hu hv huv j
    have ha_j : 0 < lam j ^ 2 + 2 * a * σeSq := ha j
    have hb_j : 0 < lam j ^ 2 + 2 * b * σeSq := hb j
    have hcomb :
        lam j ^ 2 + 2 * (u * a + v * b) * σeSq =
          u * (lam j ^ 2 + 2 * a * σeSq) + v * (lam j ^ 2 + 2 * b * σeSq) := by
      calc
        lam j ^ 2 + 2 * (u * a + v * b) * σeSq
            = (u + v) * lam j ^ 2 + 2 * (u * a + v * b) * σeSq := by rw [huv, one_mul]
        _ = u * (lam j ^ 2 + 2 * a * σeSq) + v * (lam j ^ 2 + 2 * b * σeSq) := by ring
    change 0 < lam j ^ 2 + 2 * (u * a + v * b) * σeSq
    rw [hcomb]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv_eq : v = 1 := by linarith
      rw [hv_eq, zero_mul, one_mul, zero_add]
      exact hb_j
    · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos ha_j) (mul_nonneg hv hb_j.le)
  have hcont : ContinuousOn (dualResidualG hRM lam yTilde σeSq σepsSq) D := fun ν hν ↦
    (hasDerivAt_dualResidualG hRM lam yTilde σeSq σepsSq
      (fun j ↦ (hν j).ne')).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hD_conv hcont fun ν hν ↦ ?_
  have hνD : ν ∈ D := interior_subset hν
  rw [(hasDerivAt_dualResidualG hRM lam yTilde σeSq σepsSq (fun j ↦ (hνD j).ne')).deriv]
  exact dualResidualGDeriv_pos hRM yTilde hσe hσeps hνD

/-- Strict monotonicity of `g(ν)` on `(-λ_R^2 / (2 σ_e^2), ∞)` when `0 < R` and `λ` is
nonincreasing and positive (`main_SP.tex`, Proposition `\label{prop2}` part 1). -/
theorem strictMonoOn_dualResidualG_Ioi {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hanti : Antitone lam)
    (hlam : ∀ j : Fin R, 0 < lam j) :
    StrictMonoOn (dualResidualG hRM lam yTilde σeSq σepsSq)
      (Set.Ioi (-lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq))) := by
  refine (strictMonoOn_dualResidualG hRM lam yTilde hσe.le hσeps).mono fun ν hν j ↦ ?_
  have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
    change (j : ℕ) ≤ R - 1
    omega
  have hlam_le : lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ≤ lam j := hanti hj_le
  have hsq_le : lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 ≤ lam j ^ 2 :=
    sq_le_sq' (by linarith [hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩, hlam j]) hlam_le
  have hgt : -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 < 2 * ν * σeSq := by
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hν
    linarith
  linarith

/-- Unconditional existence and uniqueness of a root `ν* ∈ [0, M / 2]` whenever `g(0) ≤ 0`
(covering all `S ≤ 0` and `R = M` / zero-tail cases, including `ỹ = 0`, for any `R ≥ 0`;
`main_SP.tex`, Proposition `\label{prop2}` and lines 591, 651). -/
theorem existsUnique_root_dualResidualG_Icc_zero_half_M {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hg0 : dualResidualG hRM lam yTilde σeSq σepsSq 0 ≤ 0) :
    ∃! ν : ℝ, ν ∈ Set.Icc 0 ((M : ℝ) / 2) ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
  have hsub : Set.Icc (0 : ℝ) ((M : ℝ) / 2) ⊆
      {ν : ℝ | ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq} := by
    intro ν hν j
    have hlj : 0 < lam j := hlam j
    have hν0 : 0 ≤ ν := hν.1
    positivity
  have hmono : StrictMonoOn (dualResidualG hRM lam yTilde σeSq σepsSq)
      (Set.Icc (0 : ℝ) ((M : ℝ) / 2)) :=
    (strictMonoOn_dualResidualG hRM lam yTilde hσe hσeps).mono hsub
  have hcont : ContinuousOn (dualResidualG hRM lam yTilde σeSq σepsSq)
      (Set.Icc (0 : ℝ) ((M : ℝ) / 2)) := fun ν hν ↦
    (hasDerivAt_dualResidualG hRM lam yTilde σeSq σepsSq
      (fun j ↦ (hsub hν j).ne')).continuousAt.continuousWithinAt
  have hhalf_nonneg : 0 ≤ dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2) :=
    dualResidualG_half_M_nonneg hRM yTilde σepsSq fun j ↦ by
      have hlj : 0 < lam j := hlam j
      positivity
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (dualResidualG hRM lam yTilde σeSq σepsSq 0)
      (dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2)) := ⟨hg0, hhalf_nonneg⟩
  obtain ⟨νStar, hνStar_mem, hνStar_eq⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ (M : ℝ) / 2 by positivity) hcont hzero_mem
  refine ⟨νStar, ⟨hνStar_mem, hνStar_eq⟩, fun ν' ⟨hν'_mem, hν'_eq⟩ ↦ ?_⟩
  exact hmono.injOn hν'_mem hνStar_mem (hν'_eq.trans hνStar_eq.symm)

/-- When `g(0) < 0`, the unique root in `[0, M / 2]` lies strictly in `(0, M / 2]`
(`main_SP.tex`, lines 591, 651). -/
theorem existsUnique_root_dualResidualG_Ioc_zero_half_M {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hg0 : dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0) :
    ∃! ν : ℝ, ν ∈ Set.Ioc 0 ((M : ℝ) / 2) ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
  obtain ⟨νStar, ⟨hmem, hzero⟩, huniq⟩ :=
    existsUnique_root_dualResidualG_Icc_zero_half_M hRM hσe hσeps hlam hg0.le
  have hν_pos : 0 < νStar := lt_of_le_of_ne hmem.1 fun h0 ↦ by
    subst h0
    linarith [hzero, hg0]
  refine ⟨νStar, ⟨⟨hν_pos, hmem.2⟩, hzero⟩, fun ν' ⟨hmem', hzero'⟩ ↦ ?_⟩
  exact huniq ν' ⟨⟨hmem'.1.le, hmem'.2⟩, hzero'⟩

/-- Converse sign implication: whenever `ν* > 0` is a root `g(ν*) = 0` with `0 ≤ σ_e^2`,
`0 < σ_ε^2`, and `0 < λ_j`, strict monotonicity of `g` forces `g(0) < 0` (refuting the sign typo
`g(0) > 0` at `main_SP.tex`, line 591, and matching `main_SP.tex`, line 651). -/
theorem dualResidualG_zero_neg_of_root_pos {M R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq νStar : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hν : 0 < νStar) (hroot : dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0) :
    dualResidualG hRM lam yTilde σeSq σepsSq 0 < 0 := by
  have h0 : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * 0 * σeSq := fun j ↦ by
    have hlj : 0 < lam j := hlam j
    positivity
  have hνD : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq := fun j ↦ by
    have hlj : 0 < lam j := hlam j
    positivity
  have hlt := strictMonoOn_dualResidualG hRM lam yTilde hσe hσeps h0 hνD hν
  rwa [hroot] at hlt

/-- Right-hand pole divergence `lim_{ν → (-λ_R^2 / (2 σ_e^2))⁺} g(ν) = -∞` under the sharp
condition that at least one minimal singular mode carries a nonzero rotated observation
(`main_SP.tex`, Proposition `\label{prop2}` proof, line 584). -/
theorem tendsto_dualResidualG_nhdsWithin_Ioi_atBot {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq : ℝ} (σepsSq : ℝ)
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hanti : Antitone lam) (hlam : ∀ j : Fin R, 0 < lam j)
    {j₀ : Fin R}
    (hj₀_min : lam j₀ = lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩)
    (hy₀ : yTilde (Fin.castLE hRM j₀) ≠ 0) :
    Filter.Tendsto (dualResidualG hRM lam yTilde σeSq σepsSq)
      (𝓝[>] (-lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq))) Filter.atBot := by
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  have hlamMin_pos : 0 < lamMin := hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  have hνCrit_neg : νCrit < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hlamMin_pos))
    (by positivity)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let c₀ : ℝ := ((M : ℝ) / 2) * (σeSq * yTilde (Fin.castLE hRM j₀) ^ 2 * lam j₀ ^ 2)
  have hc₀_pos : 0 < c₀ := by
    have hlj₀ : 0 < lam j₀ := hlam j₀
    have hy0sq : 0 < yTilde (Fin.castLE hRM j₀) ^ 2 := sq_pos_of_ne_zero hy₀
    positivity
  let B : ℝ := (1 / 2 : ℝ) * tailNormSq R yTilde + ((M : ℝ) / 2 + |νCrit|) * |σepsSq|
  rw [Filter.tendsto_atBot]
  intro L
  let K : ℝ := max 1 (B - L)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (-νCrit) (Real.sqrt (c₀ / K) / (2 * σeSq))
  have hδ_pos : 0 < δ := lt_min (neg_pos.mpr hνCrit_neg) (by positivity)
  have hIoo_mem : Set.Ioo νCrit (νCrit + δ) ∈ 𝓝[>] νCrit :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right νCrit hδ_pos)
  filter_upwards [hIoo_mem] with ν hν
  have hν_gt : νCrit < ν := hν.1
  have hν_neg : ν < 0 := by
    have hle : δ ≤ -νCrit := min_le_left _ _
    linarith [hν.2]
  have hden_pos : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq := by
    intro j
    have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
      change (j : ℕ) ≤ R - 1
      omega
    have hlam_le : lamMin ≤ lam j := hanti hj_le
    have hsq_le : lamMin ^ 2 ≤ lam j ^ 2 :=
      sq_le_sq' (by linarith [hlamMin_pos, hlam j]) hlam_le
    have hgt : -lamMin ^ 2 < 2 * ν * σeSq := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hν_gt
      linarith
    linarith
  have hterm1_le :
      ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hν_neg.le) hσe.le)
        (hden_pos j).le
  have hterm_single :
      σeSq * yTilde (Fin.castLE hRM j₀) ^ 2 * lam j₀ ^ 2 / (lam j₀ ^ 2 + 2 * ν * σeSq) ^ 2 ≤
        ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2 :=
    Finset.single_le_sum
      (f := fun j : Fin R ↦
        σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2)
      (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
  have hden0_eq : lam j₀ ^ 2 + 2 * ν * σeSq = 2 * σeSq * (ν - νCrit) := by
    rw [hj₀_min]
    dsimp only [νCrit]
    field_simp [hσe.ne']
    ring
  have hden0_lt : lam j₀ ^ 2 + 2 * ν * σeSq < Real.sqrt (c₀ / K) := by
    rw [hden0_eq]
    have hdiff : ν - νCrit < Real.sqrt (c₀ / K) / (2 * σeSq) := by
      have hle : δ ≤ Real.sqrt (c₀ / K) / (2 * σeSq) := min_le_right _ _
      linarith [hν.2]
    have hmul := mul_lt_mul_of_pos_left hdiff (show (0 : ℝ) < 2 * σeSq by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * σeSq : ℝ) ≠ 0)] at hmul
  have hden0_sq_lt : (lam j₀ ^ 2 + 2 * ν * σeSq) ^ 2 < c₀ / K := by
    have hsq := sq_lt_sq' (by linarith [hden_pos j₀, Real.sqrt_nonneg (c₀ / K)]) hden0_lt
    rwa [Real.sq_sqrt (div_nonneg hc₀_pos.le hK_pos.le)] at hsq
  have hK_le : K ≤ c₀ / (lam j₀ ^ 2 + 2 * ν * σeSq) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (hden_pos j₀))]
    have hmul := (lt_div_iff₀ hK_pos).mp hden0_sq_lt
    linarith
  have hmul_term :
      c₀ / (lam j₀ ^ 2 + 2 * ν * σeSq) ^ 2 ≤
        ((M : ℝ) / 2) *
          (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hterm_single (show (0 : ℝ) ≤ (M : ℝ) / 2 by positivity)
    simpa [c₀, mul_div_assoc] using h1
  have hν_abs : |ν| ≤ |νCrit| := by
    rw [abs_of_neg hν_neg, abs_of_neg hνCrit_neg]
    linarith
  have hσeps_bound : ν * σepsSq - ((M : ℝ) / 2) * σepsSq ≤ ((M : ℝ) / 2 + |νCrit|) * |σepsSq| := by
    have h1 : ν * σepsSq ≤ |νCrit| * |σepsSq| :=
      (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hν_abs (abs_nonneg _))
    have h2 : -(((M : ℝ) / 2) * σepsSq) ≤ ((M : ℝ) / 2) * |σepsSq| := by
      have hneg := neg_le_abs σepsSq
      have hM2 : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
      nlinarith
    linarith
  rw [dualResidualG_def, mul_add]
  have hBL : B - L ≤ K := le_max_right _ _
  dsimp only [B] at hBL
  linarith

/-- General Proposition 2 root existence and uniqueness on `(-λ_R^2 / (2 σ_e^2), M / 2]` whenever
`g` takes a nonpositive value somewhere above the pole (`main_SP.tex`, Proposition `\label{prop2}`
and narrowed interval `(-λ_R^2 / (2 σ_e^2), 0)` when `g(0) > 0`, line 651). -/
theorem existsUnique_root_dualResidualG_Ioc_of_exists_le_zero {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hanti : Antitone lam)
    (hlam : ∀ j : Fin R, 0 < lam j)
    (hneg : ∃ ν₁ > -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq),
      dualResidualG hRM lam yTilde σeSq σepsSq ν₁ ≤ 0) :
    let νCrit := -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq)
    ∃! ν : ℝ, ν ∈ Set.Ioc νCrit ((M : ℝ) / 2) ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
  intro νCrit
  obtain ⟨ν₁, hν₁_gt, hν₁_le⟩ := hneg
  have hmono : StrictMonoOn (dualResidualG hRM lam yTilde σeSq σepsSq) (Set.Ioi νCrit) :=
    strictMonoOn_dualResidualG_Ioi hRM hR yTilde hσe hσeps hanti hlam
  have hden_gt : ∀ ν > νCrit, ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq := by
    intro ν hν j
    have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
      change (j : ℕ) ≤ R - 1
      omega
    have hlam_le : lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ≤ lam j := hanti hj_le
    have hsq_le : lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 ≤ lam j ^ 2 :=
      sq_le_sq' (by linarith [hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩, hlam j]) hlam_le
    have hgt : -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 < 2 * ν * σeSq := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hν
      linarith
    linarith
  have hhalf_nonneg : 0 ≤ dualResidualG hRM lam yTilde σeSq σepsSq ((M : ℝ) / 2) :=
    dualResidualG_half_M_nonneg hRM yTilde σepsSq fun j ↦ by
      have hlj : 0 < lam j := hlam j
      positivity
  have hν₁_le_half : ν₁ ≤ (M : ℝ) / 2 := by
    by_contra hnot
    have hgt_half : (M : ℝ) / 2 < ν₁ := not_le.mp hnot
    have hhalf_gt_crit : νCrit < (M : ℝ) / 2 := by
      have hlamMin_pos : 0 < lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ :=
        hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      have hcrit_neg : νCrit < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hlamMin_pos)) (by positivity)
      linarith [show (0 : ℝ) ≤ (M : ℝ) / 2 by positivity]
    have hlt := hmono hhalf_gt_crit hν₁_gt hgt_half
    linarith
  have hcont : ContinuousOn (dualResidualG hRM lam yTilde σeSq σepsSq)
      (Set.Icc ν₁ ((M : ℝ) / 2)) := fun ν hν ↦
    (hasDerivAt_dualResidualG hRM lam yTilde σeSq σepsSq
      (fun j ↦ (hden_gt ν (lt_of_lt_of_le hν₁_gt hν.1) j).ne')).continuousAt.continuousWithinAt
  obtain ⟨νStar, hνStar_mem, hνStar_eq⟩ :=
    intermediate_value_Icc hν₁_le_half hcont ⟨hν₁_le, hhalf_nonneg⟩
  refine ⟨νStar, ⟨⟨lt_of_lt_of_le hν₁_gt hνStar_mem.1, hνStar_mem.2⟩, hνStar_eq⟩,
    fun ν' ⟨hmem', hzero'⟩ ↦ ?_⟩
  exact hmono.injOn hmem'.1 (lt_of_lt_of_le hν₁_gt hνStar_mem.1) (hzero'.trans hνStar_eq.symm)

/-- Repaired Proposition 2 (`main_SP.tex`, Proposition `\label{prop2}`): under the sharp pole
condition that some minimal singular mode carries a nonzero rotated observation, `g(ν)` has a
unique root in `(-λ_R^2 / (2 σ_e^2), M / 2]`; moreover, if `g(0) > 0`, that root lies in
`(-λ_R^2 / (2 σ_e^2), 0)`. -/
theorem existsUnique_root_dualResidualG_Ioc {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hanti : Antitone lam)
    (hlam : ∀ j : Fin R, 0 < lam j) {j₀ : Fin R}
    (hj₀_min : lam j₀ = lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩)
    (hy₀ : yTilde (Fin.castLE hRM j₀) ≠ 0) :
    let νCrit := -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq)
    (∃! ν : ℝ, ν ∈ Set.Ioc νCrit ((M : ℝ) / 2) ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0) ∧
      (0 < dualResidualG hRM lam yTilde σeSq σepsSq 0 →
        ∃! ν : ℝ, ν ∈ Set.Ioo νCrit 0 ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0) := by
  intro νCrit
  have htend :=
    tendsto_dualResidualG_nhdsWithin_Ioi_atBot hRM hR σepsSq hM hσe hanti hlam hj₀_min hy₀
  have hev : ∀ᶠ ν in 𝓝[>] νCrit, dualResidualG hRM lam yTilde σeSq σepsSq ν ≤ 0 :=
    (Filter.tendsto_atBot.mp htend) 0
  have hev_gt : ∀ᶠ ν in 𝓝[>] νCrit, νCrit < ν := self_mem_nhdsWithin
  obtain ⟨ν₁, hν₁_gt, hν₁_le⟩ := (hev_gt.and hev).exists
  have hmain := existsUnique_root_dualResidualG_Ioc_of_exists_le_zero hRM hR hσe hσeps hanti hlam
    ⟨ν₁, hν₁_gt, hν₁_le⟩
  refine ⟨hmain, fun hg0_pos ↦ ?_⟩
  obtain ⟨νStar, ⟨hmem, hzero⟩, huniq⟩ := hmain
  have hmono := strictMonoOn_dualResidualG_Ioi hRM hR yTilde hσe hσeps hanti hlam
  have h0_gt : νCrit < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (hlam _))) (by positivity)
  have hνStar_neg : νStar < 0 := by
    by_contra hnot
    have hle : 0 ≤ νStar := not_lt.mp hnot
    rcases eq_or_lt_of_le hle with rfl | hpos
    · linarith
    · have hlt := hmono h0_gt hmem.1 hpos
      linarith
  refine ⟨νStar, ⟨⟨hmem.1, hνStar_neg⟩, hzero⟩, fun ν' ⟨hmem', hzero'⟩ ↦ ?_⟩
  exact huniq ν' ⟨⟨hmem'.1, hmem'.2.le.trans (by positivity)⟩, hzero'⟩

/-! ### 2. Case `ν ≠ 0`: KKT Verification, Primal Recovery, and Tikhonov Identity (`§3.2`) -/

/-- Dual multiplier vector `η*(ν)` associated with a secular root `ν*`: on `j < R`, `0` when
`ỹ_j ≠ 0` and `(1/2) λ_j^2 + ν* σ_e^2` on boundary modes `ỹ_j = 0`; on
`R ≤ i`, `ν* σ_e^2`. -/
noncomputable def dualEta {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq νStar : ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    let j : Fin R := ⟨i.1, hi⟩
    if yTilde (Fin.castLE hRM j) = 0 then (1 / 2 : ℝ) * lam j ^ 2 + νStar * σeSq else 0
  else
    νStar * σeSq

theorem dualEta_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq νStar : ℝ) (i : Fin N) :
    dualEta hRM lam yTilde σeSq νStar i =
      if hi : (i : ℕ) < R then
        if yTilde (Fin.castLE hRM ⟨i.1, hi⟩) = 0 then
          (1 / 2 : ℝ) * lam ⟨i.1, hi⟩ ^ 2 + νStar * σeSq
        else 0
      else
        νStar * σeSq := by rfl

@[simp, grind =]
theorem dualEta_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq νStar : ℝ) (j : Fin R) :
    dualEta hRM lam yTilde σeSq νStar (Fin.castLE hRN j) =
      if yTilde (Fin.castLE hRM j) = 0 then (1 / 2 : ℝ) * lam j ^ 2 + νStar * σeSq else 0 := by
  simp [dualEta_def, j.2]

@[simp, grind =]
theorem dualEta_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq νStar : ℝ) {i : Fin N} (hi : R ≤ (i : ℕ)) :
    dualEta hRM lam yTilde σeSq νStar i = νStar * σeSq := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [dualEta_def, hnot]

/-- Strict positivity of `dualZ` whenever `0 ≤ σ_e^2` and `0 < σ_ε^2`. -/
theorem dualZ_pos {M R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ} (ν : ℝ)
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) :
    0 < dualZ hRM lam yTilde σeSq σepsSq ν := by
  rw [dualZ_def]
  have hsum :
      0 ≤ ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
        (lam j ^ 2 + 2 * ν * σeSq) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  exact one_div_pos.mpr (by linarith)

/-- KKT verification for `(dualW, dualZ, ν*, dualEta)` at any secular root `g(ν*) = 0` in the
positive-denominator domain (`main_SP.tex`, Eqs. `\label{zwnu}`, Subsections
`\label{subsubcase3}`–`\label{subsubcase4}`). -/
theorem isGeneralKKT_of_dualResidualG_eq_zero {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq νStar : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq)
    (hroot : dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0)
    (hreg : R = N ∨ 0 ≤ νStar) :
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq
      (dualW hRM lam yTilde σeSq σepsSq νStar)
      (dualZ hRM lam yTilde σeSq σepsSq νStar)
      νStar
      (dualEta hRM lam yTilde σeSq νStar) := by
  set zStar := dualZ hRM lam yTilde σeSq σepsSq νStar
  have hz_pos : 0 < zStar := dualZ_pos hRM lam yTilde νStar hσe.le hσeps
  have hsqrtz_pos : 0 < Real.sqrt zStar := Real.sqrt_pos.mpr hz_pos
  have hdenom_z :
      (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) + σepsSq = 1 / zStar := by
    have hden_pos :
        0 < (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) + σepsSq := by
      have hsum : 0 ≤ ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * νStar * σeSq) ^ 2 := Finset.sum_nonneg fun j _ ↦ by positivity
      linarith
    have hzdef : zStar = 1 / ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
        (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) + σepsSq) := dualZ_def hRM lam yTilde σeSq σepsSq νStar
    rw [hzdef, one_div_one_div]
  have hsqrtw : ∀ j : Fin R,
      Real.sqrt (dualW hRM lam yTilde σeSq σepsSq νStar (Fin.castLE hRN j)) =
        Real.sqrt zStar *
          (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νStar * σeSq)) := by
    intro j
    have hlj : 0 < lam j := hlam j
    have hd : 0 < lam j ^ 2 + 2 * νStar * σeSq := hdenom j
    rw [dualW_castLE]
    have hsq :
        zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) =
          (Real.sqrt zStar *
            (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νStar * σeSq))) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hz_pos.le, sq_abs]
    rw [hsq, Real.sqrt_sq]
    exact mul_nonneg hsqrtz_pos.le (div_nonneg (mul_nonneg (abs_nonneg _) hlj.le) hd.le)
  rw [isGeneralKKT_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLiftedFeasible_iff]
    refine ⟨hz_pos, fun i ↦ ?_, ?_⟩
    · by_cases hi : (i : ℕ) < R
      · rw [dualW_def]
        simp only [hi, ↓reduceDIte]
        exact mul_nonneg hz_pos.le (by positivity)
      · rw [dualW_of_ge hRM lam yTilde σeSq σepsSq νStar (not_lt.mp hi)]
    · rw [sum_fin_eq_sum_prefix_add_tail hRN]
      have htail_zero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)),
              σeSq * dualW hRM lam yTilde σeSq σepsSq νStar i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [dualW_of_ge hRM lam yTilde σeSq σepsSq νStar (Finset.mem_filter.mp hi).2, mul_zero]
      have hpref :
          ∑ j : Fin R, σeSq * dualW hRM lam yTilde σeSq σepsSq νStar (Fin.castLE hRN j) =
            (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) * zStar := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dualW_castLE]
        ring
      rw [hpref, htail_zero, add_zero, ← add_mul, hdenom_z]
      exact one_div_mul_cancel hz_pos.ne'
  · intro i
    by_cases hi : (i : ℕ) < R
    · rw [dualEta_def]
      simp only [hi, ↓reduceDIte]
      split_ifs
      · linarith [hdenom ⟨i.1, hi⟩]
      · exact le_refl 0
    · rw [dualEta_of_ge hRM lam yTilde σeSq νStar (not_lt.mp hi)]
      rcases hreg with rfl | hν_nonneg
      · exact absurd i.2 hi
      · exact mul_nonneg hν_nonneg hσe.le
  · intro i
    by_cases hi : (i : ℕ) < R
    · rw [dualEta_def, dualW_def]
      simp only [hi, ↓reduceDIte]
      split_ifs with hy
      · rw [hy]; ring
      · ring
    · rw [dualW_of_ge hRM lam yTilde σeSq σepsSq νStar (not_lt.mp hi), mul_zero]
  · intro j
    have hlj : 0 < lam j := hlam j
    have hd : 0 < lam j ^ 2 + 2 * νStar * σeSq := hdenom j
    by_cases hy : yTilde (Fin.castLE hRM j) = 0
    · right
      simp [dualW_castLE, dualEta_castLE, hy]
    · left
      have hw_pos : 0 < dualW hRM lam yTilde σeSq σepsSq νStar (Fin.castLE hRN j) := by
        rw [dualW_castLE]
        have hy2 : 0 < yTilde (Fin.castLE hRM j) ^ 2 := sq_pos_of_ne_zero hy
        positivity
      refine ⟨hw_pos, ?_⟩
      have hηj : dualEta hRM lam yTilde σeSq νStar (Fin.castLE hRN j) = 0 := by
        rw [dualEta_castLE, ite_eq_right_iff]
        exact fun h ↦ absurd h hy
      rw [hsqrtw j, hηj]
      have habs_ne : |yTilde (Fin.castLE hRM j)| ≠ 0 := abs_ne_zero.mpr hy
      field_simp [hsqrtz_pos.ne', hlj.ne', hd.ne', habs_ne]
      ring
  · intro i hi
    rw [dualEta_of_ge hRM lam yTilde σeSq νStar hi, sub_self]
  · have hsum_diff :
        (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
            (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (dualW hRM lam yTilde σeSq σepsSq νStar (Fin.castLE hRN j)) /
              Real.sqrt zStar) =
          ∑ j : Fin R,
            yTilde (Fin.castLE hRM j) ^ 2 * νStar * σeSq / (lam j ^ 2 + 2 * νStar * σeSq) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : 0 < lam j ^ 2 + 2 * νStar * σeSq := hdenom j
      rw [hsqrtw j]
      have hterm :
          (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              (Real.sqrt zStar *
                (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νStar * σeSq))) /
              Real.sqrt zStar =
            (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * νStar * σeSq) := by
        field_simp [hsqrtz_pos.ne', hd.ne']
        rw [sq_abs]
        ring
      rw [hterm]
      field_simp [hd.ne']
      ring
    have hz_term :
        (1 / 2 : ℝ) * (M : ℝ) / zStar =
          ((M : ℝ) / 2) *
            ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
                (lam j ^ 2 + 2 * νStar * σeSq) ^ 2) + σepsSq) := by
      rw [hdenom_z]
      ring
    rw [hsum_diff, hz_term]
    rw [dualResidualG_def] at hroot
    linarith

/-- When every prefix coordinate `ỹ_j` (`j < R`) is nonzero, a secular root `g(ν*) = 0` gives an
interior KKT solution (`main_SP.tex`, Eq. `\label{etaj0wi0}`). -/
theorem isInteriorKKT_of_dualResidualG_eq_zero {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq νStar : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq)
    (hy_ne : ∀ j : Fin R, yTilde (Fin.castLE hRM j) ≠ 0)
    (hroot : dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0)
    (hreg : R = N ∨ 0 ≤ νStar) :
    IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq
      (dualW hRM lam yTilde σeSq σepsSq νStar)
      (dualZ hRM lam yTilde σeSq σepsSq νStar)
      νStar
      (dualEta hRM lam yTilde σeSq νStar) := by
  have hgen := isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam hdenom hroot hreg
  rw [isGeneralKKT_def] at hgen
  rcases hgen with ⟨hfeas, hη, hcomp, hmode, htail_g, hgradz⟩
  rw [isInteriorKKT_def]
  refine ⟨hfeas, fun j ↦ ?_, hη, hcomp, fun j ↦ ?_, htail_g, hgradz⟩
  · rcases hmode j with ⟨hw, _⟩ | ⟨_, hy0, _⟩
    · exact hw
    · exact absurd hy0 (hy_ne j)
  · rcases hmode j with ⟨_, hg⟩ | ⟨_, hy0, _⟩
    · exact hg
    · exact absurd hy0 (hy_ne j)

/-- Primal recovery identity for Case `ν ≠ 0` (`main_SP.tex`, Eqs. `\label{xstarwi0}`): for any
tail signs `sgn`, recovering `x̃*` from `(dualW, dualZ)` yields
`reconstructRotXNuNonzero`. -/
theorem recoverRotXFromLifted_dualW_dualZ {M N R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (sgn : Fin N → ℝ) {σeSq σepsSq νStar : ℝ}
    (hσe : 0 ≤ σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq) :
    recoverRotXFromLifted hRM yTilde sgn
        (dualW hRM lam yTilde σeSq σepsSq νStar)
        (dualZ hRM lam yTilde σeSq σepsSq νStar) =
      reconstructRotXNuNonzero hRM lam yTilde σeSq νStar := by
  have hz_pos : 0 < dualZ hRM lam yTilde σeSq σepsSq νStar :=
    dualZ_pos hRM lam yTilde νStar hσe hσeps
  funext i
  rw [recoverRotXFromLifted_def, reconstructRotXNuNonzero_def]
  split_ifs with hi
  · let j : Fin R := ⟨i.1, hi⟩
    have hlj : 0 < lam j := hlam j
    have hd : 0 < lam j ^ 2 + 2 * νStar * σeSq := hdenom j
    have hdiv :
        dualW hRM lam yTilde σeSq σepsSq νStar i / dualZ hRM lam yTilde σeSq σepsSq νStar =
          (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νStar * σeSq)) ^ 2 := by
      rw [dualW_def]
      simp only [hi, ↓reduceDIte]
      rw [mul_div_cancel_left₀ _ hz_pos.ne', div_pow, mul_pow, sq_abs]
    rw [hdiv, Real.sqrt_sq (div_nonneg (mul_nonneg (abs_nonneg _) hlj.le) hd.le)]
    calc
      realSign (yTilde (Fin.castLE hRM j)) *
          (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νStar * σeSq))
          = (realSign (yTilde (Fin.castLE hRM j)) * |yTilde (Fin.castLE hRM j)|) * lam j /
              (lam j ^ 2 + 2 * νStar * σeSq) := by ring
      _ = yTilde (Fin.castLE hRM j) * lam j / (lam j ^ 2 + 2 * νStar * σeSq) := by
            rw [realSign_mul_abs]
  · rw [dualW_of_ge hRM lam yTilde σeSq σepsSq νStar (not_lt.mp hi), zero_div, Real.sqrt_zero,
      mul_zero]

/-- Equivalent algebraic form `x̃*_j = ỹ_j / (λ_j + 2 ν* σ_e^2 / λ_j)` of the Case `ν ≠ 0`
primal reconstruction on prefix modes `j < R` (`main_SP.tex`, Eqs. `\label{xstarwi0}`, and
Algorithm 1 Steps 20, 28, 31, lines 595, 622, 680, 688, 691). -/
theorem reconstructRotXNuNonzero_castLE_eq_div_add {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (σeSq νStar : ℝ) {j : Fin R}
    (hlamj : lam j ≠ 0) :
    reconstructRotXNuNonzero hRM lam yTilde σeSq νStar (Fin.castLE hRN j) =
      yTilde (Fin.castLE hRM j) / (lam j + 2 * νStar * σeSq / lam j) := by
  rw [reconstructRotXNuNonzero_def]
  simp only [Fin.val_castLE, j.2, ↓reduceDIte]
  have hden : lam j + 2 * νStar * σeSq / lam j = (lam j ^ 2 + 2 * νStar * σeSq) / lam j := by
    field_simp [hlamj]
  rw [hden, div_div_eq_mul_div]

/-- Consistency of the Case `ν ≠ 0` primal reconstruction at `ν = 0` with the Case `ν = 0`
formula `x̃*_j = ỹ_j / λ_j` on prefix modes `j < R` (`main_SP.tex`, Eqs. `\label{widetildexML}`
and `\label{subcase2xstar}`, lines 639–640). -/
theorem reconstructRotXNuNonzero_zero_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (σeSq : ℝ) {j : Fin R}
    (hlamj : lam j ≠ 0) :
    reconstructRotXNuNonzero hRM lam yTilde σeSq 0 (Fin.castLE hRN j) =
      yTilde (Fin.castLE hRM j) / lam j := by
  rw [reconstructRotXNuNonzero_castLE_eq_div_add hRM hRN yTilde σeSq 0 hlamj]
  simp

/-! ### 3. Full-Column-Rank Tikhonov Matrix Formula (`§3.2`, Eq. `\label{xML}`) -/

private lemma fullSVD_transpose_mul_self_eq_of_rank_eq {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    (hD : D.IsFullSVD H) (hNM : N ≤ M) :
    Hᵀ * H =
      D.V * Matrix.diagonal (fun k : Fin N ↦ D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2) *
        D.Vᵀ := by
  rcases hD with ⟨hU, _, _, _, rfl⟩
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp hU
  rw [Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hmid :
      D.sigmaMatrixᵀ * D.sigmaMatrix =
        Matrix.diagonal (fun k : Fin N ↦ D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hterm : ∀ k : Fin M,
        D.sigmaMatrixᵀ i k * D.sigmaMatrix k j =
          if k.1 = i.1 ∧ k.1 = j.1 then
            D.s (Fin.cast (min_eq_right hNM).symm i) ^ 2
          else 0 := by
      intro k
      rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
        Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hki : k.1 = i.1
      · by_cases hkj : k.1 = j.1
        · have hji : j.1 = i.1 := hkj.symm.trans hki
          simp only [hki, hji, ↓reduceDIte, and_self, ↓reduceIte]
          have h1 : (⟨i.1, Nat.lt_min.2 ⟨hki ▸ k.2, i.2⟩⟩ : Fin (min M N)) =
              Fin.cast (min_eq_right hNM).symm i := Fin.ext rfl
          rw [h1, sq]
        · have hij : i.1 ≠ j.1 := fun h ↦ hkj (hki.trans h)
          simp [hki, hij]
      · simp [hki]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.castLE hNM i)]
      · simp
      · intro k _ hk_ne
        have hval_ne : k.1 ≠ i.1 := fun h ↦ hk_ne (Fin.ext h)
        simp [hval_ne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬ (k.1 = i.1 ∧ k.1 = j.1) := fun ⟨h1, h2⟩ ↦ hij (Fin.ext (h1.symm.trans h2))
      simp [hne]
  calc
    D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
        = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hUgram, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun k : Fin N ↦ D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2) *
          D.Vᵀ := by
          rw [hmid]

/-- Positive definiteness of the regularized normal matrix `Hᵀ H + (2 ν* σ_e^2) I_N` in the
full-column-rank regime `R = N` whenever `λ_j^2 + 2 ν* σ_e^2 > 0` for all `j`
(`main_SP.tex`, Eq. `\label{xML}`, line 626). -/
theorem posDef_gram_add_smul_one {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    {lam : Fin R → ℝ} {σeSq νStar : ℝ}
    (hRN_eq : R = N) (hD : D.IsFullSVD H)
    (hlam_eq : ∀ j : Fin R, lam j = D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM,
      lt_of_lt_of_le j.2 hRN⟩⟩)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq) :
    (Hᵀ * H + (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have hNM : N ≤ M := hRN_eq ▸ hRM
  have hV_orth : D.V ∈ Matrix.orthogonalGroup (Fin N) ℝ := hD.2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hV_orth
  let d : Fin N → ℝ :=
    fun k ↦ D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2 + 2 * νStar * σeSq
  have hd_pos : ∀ k : Fin N, 0 < d k := by
    intro k
    let j : Fin R := Fin.cast hRN_eq.symm k
    have hj_eq : lam j = D.s (Fin.cast (min_eq_right hNM).symm k) := by
      rw [hlam_eq j]
      congr 1
    simpa [d, hj_eq] using hdenom j
  have hdiag_pos : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd_pos
  have hfactor :
      Hᵀ * H + (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ) =
        D.Vᵀᴴ * Matrix.diagonal d * D.Vᵀ := by
    have hdiag_const :
        Matrix.diagonal (fun _ : Fin N ↦ 2 * νStar * σeSq) =
          (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hsmul :
        (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ) =
          D.V * Matrix.diagonal (fun _ : Fin N ↦ 2 * νStar * σeSq) * D.Vᵀ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
    rw [fullSVD_transpose_mul_self_eq_of_rank_eq hD hNM, hsmul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hdiag_add :
        Matrix.diagonal (fun k : Fin N ↦ D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2) +
            Matrix.diagonal (fun _ : Fin N ↦ 2 * νStar * σeSq) =
          Matrix.diagonal d := by
      ext i j
      simp [Matrix.diagonal_apply, d]
      split_ifs <;> ring
    rw [← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]
  have hVt_inj : Function.Injective D.Vᵀ.mulVec := by
    intro x y hxy
    have h := congrArg (D.V *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hVVt] using h
  rw [hfactor]
  exact hdiag_pos.conjTranspose_mul_mul_same hVt_inj

/-- Full-column-rank Tikhonov / ridge normal-equation identity (`main_SP.tex`, Eq. `\label{xML}`,
line 626): for `R = N` and any `ν*` with `λ_j^2 + 2 ν* σ_e^2 > 0`, the matrix
`M_reg = Hᵀ H + (2 ν* σ_e^2) I_N` is invertible (`IsUnit M_reg.det`) and
`V x̃* = (Hᵀ H + 2 ν* σ_e^2 I_N)⁻¹ Hᵀ y`. -/
theorem unrotVec_reconstructRotXNuNonzero_eq_tikhonov {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {H : Matrix (Fin M) (Fin N) ℝ} {D : Matrix.FullSVD M N}
    {lam : Fin R → ℝ} (y : EuclideanSpace ℝ (Fin M)) {σeSq νStar : ℝ}
    (hRN_eq : R = N) (hD : D.IsFullSVD H)
    (hlam_eq : ∀ j : Fin R, lam j = D.s ⟨j.1, Nat.lt_min.2 ⟨lt_of_lt_of_le j.2 hRM,
      lt_of_lt_of_le j.2 hRN⟩⟩)
    (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * νStar * σeSq) :
    let Mreg : Matrix (Fin N) (Fin N) ℝ :=
      Hᵀ * H + (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ)
    IsUnit Mreg.det ∧
      (unrotVec D.V (reconstructRotXNuNonzero hRM lam (rotVec D.U y) σeSq νStar)).ofLp =
        Mreg⁻¹ *ᵥ (Hᵀ *ᵥ y.ofLp) := by
  intro Mreg
  have hNM : N ≤ M := hRN_eq ▸ hRM
  have hpos : Mreg.PosDef := posDef_gram_add_smul_one hRM hRN hRN_eq hD hlam_eq hdenom
  have hunit_det : IsUnit Mreg.det := (Matrix.isUnit_iff_isUnit_det Mreg).mp hpos.isUnit
  refine ⟨hunit_det, ?_⟩
  have hV_orth : D.V ∈ Matrix.orthogonalGroup (Fin N) ℝ := hD.2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hV_orth
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hV_orth
  set xTilde := reconstructRotXNuNonzero hRM lam (rotVec D.U y) σeSq νStar
  have hMreg_eq :
      Mreg =
        D.V *
          Matrix.diagonal (fun k : Fin N ↦
            D.s (Fin.cast (min_eq_right hNM).symm k) ^ 2 + 2 * νStar * σeSq) *
          D.Vᵀ := by
    dsimp only [Mreg]
    have hdiag_const :
        Matrix.diagonal (fun _ : Fin N ↦ 2 * νStar * σeSq) =
          (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hsmul :
        (2 * νStar * σeSq) • (1 : Matrix (Fin N) (Fin N) ℝ) =
          D.V * Matrix.diagonal (fun _ : Fin N ↦ 2 * νStar * σeSq) * D.Vᵀ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
    rw [fullSVD_transpose_mul_self_eq_of_rank_eq hD hNM, hsmul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> ring
  have hlin : Mreg *ᵥ (D.V *ᵥ xTilde) = Hᵀ *ᵥ y.ofLp := by
    have hHT : Hᵀ = D.V * D.sigmaMatrixᵀ * D.Uᵀ := by
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hMreg_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hVtV, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hHT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext k
    rw [Matrix.mulVec_diagonal]
    have hsigma_mul :
        (D.sigmaMatrixᵀ *ᵥ (D.Uᵀ *ᵥ y.ofLp)) k =
          D.s (Fin.cast (min_eq_right hNM).symm k) * rotVec D.U y (Fin.castLE hNM k) := by
      rw [rotVec_def, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (Fin.castLE hNM k)]
      · rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
        simp only [Fin.val_castLE, ↓reduceDIte]
        congr 2
      · intro i _ hi_ne
        have hval_ne : i.1 ≠ k.1 := fun h ↦ hi_ne (Fin.ext h)
        rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
        simp [hval_ne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsigma_mul]
    have hkR : (k : ℕ) < R := hRN_eq ▸ k.2
    let j : Fin R := ⟨k.1, hkR⟩
    have hj_lam : lam j = D.s (Fin.cast (min_eq_right hNM).symm k) := by
      rw [hlam_eq j]
      congr 1
    have hd_pos : 0 < lam j ^ 2 + 2 * νStar * σeSq := hdenom j
    have hx_k :
        xTilde k =
          rotVec D.U y (Fin.castLE hRM j) * lam j / (lam j ^ 2 + 2 * νStar * σeSq) := by
      dsimp only [xTilde]
      rw [reconstructRotXNuNonzero_def]
      simp only [hkR, ↓reduceDIte]
      rfl
    have hy_cast : Fin.castLE hRM j = Fin.castLE hNM k := Fin.ext rfl
    rw [hx_k, hy_cast, ← hj_lam]
    field_simp [hd_pos.ne']
  have hinv := congrArg (Mreg⁻¹ *ᵥ ·) hlin
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mreg hunit_det, Matrix.one_mulVec] at hinv
  rw [unrotVec_def, WithLp.ofLp_toLp]
  exact hinv

end Papers.arxiv_2507_11249
