module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AlternatingHarmonic
public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.HermiteWenoWeights
public import Papers.arxiv_2505_05792.Preliminaries
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservative Hermite WENO Discretization and Stability Barrier

Formalization of Section 4 (`sec:hermite`, `section_hermite.tex`)
and Appendix D (`app:harm`, `app_harm.tex`) of Xianyi Zeng,
*"On the Stability Barrier of Hermite Type Discretizations of Advection Equations"*
(`arXiv:2505.05792`, `arXiv:2505.05792v1`).

Source notes: `section_hermite.tex` L116 prints `(w_{j+k} - w_j)` and `a_k b_0` instead of
`(u_{j+k} - u_j)` and `c_k b_0` (`hweno_semi_v_eq`); L122, 168–169, 178 print
`\binom{2l+2r}{l+r}^{-2}` instead of `^{-1}` and factor `4` instead of `2` in
`Re ∑ c_k ζ_k e^{ikπ}`.
-/

@[expose] public section

open Combinatorics NumericalAnalysis Polynomial intervalIntegral
open scoped Polynomial Interval

namespace Papers.arxiv_2505_05792

/-! ### 1. Balanced Hermite Interpolation and DDO Weight Identities -/

/-- Fundamental Hermite polynomial of the first kind `h_k(x)` on `{ν * h : -l ≤ ν ≤ r}`. -/
noncomputable def balancedHermiteFirst (l r : ℕ) (h : ℝ) (k : ℤ) : Polynomial ℝ :=
  unbalancedHermiteFirst (fun ν : ℤ ↦ (ν : ℝ) * h)
    (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l : ℤ)) r) k

/-- Fundamental Hermite polynomial of the second kind `g_k(x)` on `{ν * h : -l ≤ ν ≤ r}`. -/
noncomputable def balancedHermiteSecond (l r : ℕ) (h : ℝ) (k : ℤ) : Polynomial ℝ :=
  unbalancedHermiteSecond (fun ν : ℤ ↦ (ν : ℝ) * h)
    (Finset.Icc (-(l : ℤ)) r) (Finset.Icc (-(l : ℤ)) r) k

private theorem gridNode_inj {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (fun ν : ℤ ↦ (ν : ℝ) * h) :=
  fun _ _ hEq ↦ Int.cast_injective (mul_right_cancel₀ hh hEq)

private theorem zero_mem_Icc (l r : ℕ) : (0 : ℤ) ∈ Finset.Icc (-(l : ℤ)) r :=
  Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem card_Icc_neg_left_right (l r : ℕ) :
    (Finset.Icc (-(l : ℤ)) r).card = l + r + 1 := by
  rw [Int.card_Icc]; zify; rw [Int.toNat_of_nonneg (by omega)]; omega

/-- Degree bound `natDegree ≤ 2 * l + 2 * r + 1` for `balancedHermiteFirst`. -/
theorem natDegree_balancedHermiteFirst_le (l r : ℕ) (h : ℝ) (k : ℤ) :
    (balancedHermiteFirst l r h k).natDegree ≤ 2 * l + 2 * r + 1 := by
  have hlt := natDegree_unbalancedHermiteFirst_lt (x := fun ν : ℤ ↦ (ν : ℝ) * h)
    Finset.Subset.rfl ⟨0, zero_mem_Icc l r⟩ k
  rw [card_Icc_neg_left_right] at hlt
  change (balancedHermiteFirst l r h k).natDegree < (l + r + 1) + (l + r + 1) at hlt; omega

/-- Degree bound `natDegree ≤ 2 * l + 2 * r + 1` for `balancedHermiteSecond`. -/
theorem natDegree_balancedHermiteSecond_le (l r : ℕ) (h : ℝ) (k : ℤ) :
    (balancedHermiteSecond l r h k).natDegree ≤ 2 * l + 2 * r + 1 := by
  have hlt := natDegree_unbalancedHermiteSecond_lt (x := fun ν : ℤ ↦ (ν : ℝ) * h)
    Finset.Subset.rfl ⟨0, zero_mem_Icc l r⟩ k
  rw [card_Icc_neg_left_right] at hlt
  change (balancedHermiteSecond l r h k).natDegree < (l + r + 1) + (l + r + 1) at hlt; omega

/-- Kronecker-delta nodal evaluation for `balancedHermiteFirst` on `[-l, r]`. -/
theorem eval_balancedHermiteFirst {l r : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℤ)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteFirst l r h k).eval ((j : ℝ) * h) = if k = j then 1 else 0 :=
  eval_unbalancedHermiteFirst (gridNode_inj hh) Finset.Subset.rfl k hj

/-- Vanishing of `(balancedHermiteFirst l r h k).derivative` at all nodes in `[-l, r]`. -/
theorem eval_derivative_balancedHermiteFirst {l r : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℤ)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteFirst l r h k).derivative.eval ((j : ℝ) * h) = 0 :=
  eval_derivative_unbalancedHermiteFirst (gridNode_inj hh) Finset.Subset.rfl k hj

/-- Vanishing of `balancedHermiteSecond` at all nodes in `[-l, r]`. -/
theorem eval_balancedHermiteSecond (l r : ℕ) (h : ℝ) (k : ℤ)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteSecond l r h k).eval ((j : ℝ) * h) = 0 :=
  eval_unbalancedHermiteSecond (fun ν : ℤ ↦ (ν : ℝ) * h) k hj

/-- Kronecker-delta derivative evaluation for `balancedHermiteSecond` on `[-l, r]`. -/
theorem eval_derivative_balancedHermiteSecond {l r : ℕ} {h : ℝ} (hh : h ≠ 0) (k : ℤ)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteSecond l r h k).derivative.eval ((j : ℝ) * h) = if k = j then 1 else 0 :=
  eval_derivative_unbalancedHermiteSecond (gridNode_inj hh) Finset.Subset.rfl k hj

/-- Balanced Hermite polynomial reproduction (`eq:hermite_interp`) on `{k * h : -l ≤ k ≤ r}`. -/
theorem balancedHermite_interp_eq {l r : ℕ} {h : ℝ} (hh : h ≠ 0) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * l + 2 * r + 1 ∨ p = 0) :
    p = ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          C (p.eval ((k : ℝ) * h)) * balancedHermiteFirst l r h k +
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          C (p.derivative.eval ((k : ℝ) * h)) * balancedHermiteSecond l r h k := by
  have hcard : (Finset.Icc (-(l : ℤ)) r).card + (Finset.Icc (-(l : ℤ)) r).card =
      2 * l + 2 * r + 2 := by rw [card_Icc_neg_left_right]; omega
  refine unbalancedHermite_interp_eq (gridNode_inj hh) Finset.Subset.rfl ?_
  rcases hp with hdeg | rfl <;> [exact Or.inl (by omega); exact Or.inr rfl]

private theorem lin_grid_comp {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    X - C ((k : ℝ) * h) = C h * ((X - C ((k : ℝ) * 1)).comp (C h⁻¹ * X)) := by
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hh, C_1, one_mul, ← C_mul, mul_one, mul_comm h]

private theorem lagrangeGridProd_comp (S : Finset ℤ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    (∏ i ∈ S.erase k, (X - C ((i : ℝ) * h)) / C ((k : ℝ) * h - (i : ℝ) * h)) =
      (∏ i ∈ S.erase k, (X - C ((i : ℝ) * 1)) / C ((k : ℝ) * 1 - (i : ℝ) * 1)).comp
        (C h⁻¹ * X) := by
  rw [Polynomial.prod_comp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.div_C, Polynomial.div_C, Polynomial.mul_comp, Polynomial.C_comp,
    lin_grid_comp hh i,
    show (k : ℝ) * h - (i : ℝ) * h = ((k : ℝ) * 1 - (i : ℝ) * 1) * h by ring, mul_inv_rev,
    C_mul (a := h⁻¹)]
  have hcancel : C h * C h⁻¹ = (1 : Polynomial ℝ) := by
    rw [← C_mul, mul_inv_cancel₀ hh, C_1]
  linear_combination ((X - C ((i : ℝ) * 1)).comp (C h⁻¹ * X)) *
    C (((k : ℝ) * 1 - (i : ℝ) * 1)⁻¹) * hcancel

/-- Scaling identity `h_{k, h}(x) = h_{k, 1}(x / h)` (`h ≠ 0`). -/
theorem balancedHermiteFirst_eq_comp (l r : ℕ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    balancedHermiteFirst l r h k = (balancedHermiteFirst l r 1 k).comp (C h⁻¹ * X) := by
  set S := Finset.Icc (-(l : ℤ)) r
  rw [balancedHermiteFirst, balancedHermiteFirst,
    unbalancedHermiteFirst_def, unbalancedHermiteFirst_def]
  dsimp only
  split_ifs with hk
  · set Lh := ∏ i ∈ S.erase k, (X - C ((i : ℝ) * h)) / C ((k : ℝ) * h - (i : ℝ) * h)
    set L1 := ∏ i ∈ S.erase k, (X - C ((i : ℝ) * 1)) / C ((k : ℝ) * 1 - (i : ℝ) * 1)
    have hL : Lh = L1.comp (C h⁻¹ * X) := lagrangeGridProd_comp S hh k
    have hderiv : Lh.derivative.eval ((k : ℝ) * h) = h⁻¹ * L1.derivative.eval ((k : ℝ) * 1) := by
      rw [hL, derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_comp,
        eval_C, eval_mul, eval_C, eval_X,
        show h⁻¹ * ((k : ℝ) * h) = (k : ℝ) * 1 by field_simp [hh], mul_comm]
    have hlin : (1 - C (Lh.derivative.eval ((k : ℝ) * h) + Lh.derivative.eval ((k : ℝ) * h)) *
          (X - C ((k : ℝ) * h))) =
        (1 - C (L1.derivative.eval ((k : ℝ) * 1) + L1.derivative.eval ((k : ℝ) * 1)) *
          (X - C ((k : ℝ) * 1))).comp (C h⁻¹ * X) := by
      rw [hderiv, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp]
      rw [lin_grid_comp hh k, ← mul_assoc, ← C_mul]
      rw [show (h⁻¹ * L1.derivative.eval ((k : ℝ) * 1) + h⁻¹ * L1.derivative.eval ((k : ℝ) * 1)) *
          h = L1.derivative.eval ((k : ℝ) * 1) + L1.derivative.eval ((k : ℝ) * 1) by
          field_simp [hh] ]
    change (1 - C (Lh.derivative.eval ((k : ℝ) * h) + Lh.derivative.eval ((k : ℝ) * h)) *
        (X - C ((k : ℝ) * h))) * Lh * Lh = _
    rw [Polynomial.mul_comp, Polynomial.mul_comp, hlin, ← hL]
  · rw [Polynomial.zero_comp]

/-- Scaling identity `g_{k, h}(x) = h * g_{k, 1}(x / h)` (`h ≠ 0`). -/
theorem balancedHermiteSecond_eq_comp (l r : ℕ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    balancedHermiteSecond l r h k = C h * (balancedHermiteSecond l r 1 k).comp (C h⁻¹ * X) := by
  set S := Finset.Icc (-(l : ℤ)) r
  rw [balancedHermiteSecond, balancedHermiteSecond,
    unbalancedHermiteSecond_def, unbalancedHermiteSecond_def]
  split_ifs with hk
  · rw [Polynomial.mul_comp, Polynomial.mul_comp, ← lagrangeGridProd_comp S hh k,
      lin_grid_comp hh k]; ring
  · simp

private theorem secondDeriv_comp_C_mul_X (P : Polynomial ℝ) (c : ℝ) :
    (P.comp (C c * X)).derivative.derivative.eval 0 = P.derivative.derivative.eval 0 * c ^ 2 := by
  have hd (Q : Polynomial ℝ) :
      (Q.comp (C c * X)).derivative = (Q.derivative.comp (C c * X)) * C c := by
    rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, mul_comm]
  rw [hd P, derivative_mul, derivative_C, mul_zero, add_zero, hd P.derivative,
    eval_mul, eval_mul, eval_comp, eval_C, eval_mul, eval_C, eval_X, mul_zero]; ring

private theorem grid_one_eq_cast : (fun ν : ℤ ↦ (ν : ℝ) * 1) = (Int.cast : ℤ → ℝ) :=
  funext fun ν ↦ mul_one (ν : ℝ)

/-- Hybrid-variable cell-difference weight identity (`eq:hermite_hv_coef` part 1). -/
theorem hvCellDiffWeight_eq_secondDeriv_balanced {l r : ℕ} {h : ℝ} (hh : h ≠ 0)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    hvCellDiffWeight l r l r k =
      h ^ 2 * (balancedHermiteFirst l r h k).derivative.derivative.eval 0 := by
  rw [balancedHermiteFirst_eq_comp l r hh k, secondDeriv_comp_C_mul_X, balancedHermiteFirst,
    grid_one_eq_cast, ← hvCellDiffWeight_eq_secondDeriv le_rfl (by omega) le_rfl (by omega) hk]
  field_simp [hh]

/-- Hybrid-variable nodal weight identity (`eq:hermite_hv_coef` part 2). -/
theorem hvNodeWeight_eq_secondDeriv_balanced {l r : ℕ} {h : ℝ} (hh : h ≠ 0)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    hvNodeWeight l r l r k =
      h * (balancedHermiteSecond l r h k).derivative.derivative.eval 0 := by
  rw [balancedHermiteSecond_eq_comp l r hh k, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    secondDeriv_comp_C_mul_X, balancedHermiteSecond, grid_one_eq_cast,
    ← hvNodeWeight_eq_secondDeriv le_rfl le_rfl hk]; field_simp [hh]

/-! ### 2. Conservative HWENO `k`-Exact Reconstruction, Fluxes, and Semi-Discrete Equations -/

private theorem cumulSum_sub_prev_aux {R : Type*} [CommRing R] (u : ℤ → R) (j k : ℤ) :
    (if 0 ≤ k then ∑ ν ∈ Finset.Icc 1 k, u (j + ν)
      else -∑ ν ∈ Finset.Icc 1 (-k), u (j - ν + 1)) -
    (if 0 ≤ k - 1 then ∑ ν ∈ Finset.Icc 1 (k - 1), u (j + ν)
      else -∑ ν ∈ Finset.Icc 1 (-(k - 1)), u (j - ν + 1)) = u (j + k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      show Finset.Icc 1 (-(k - 1)) = insert (-(k - 1)) (Finset.Icc 1 (-k)) by
        ext ν; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega)),
      show j - -(k - 1) + 1 = j + k by omega]; abel
  · simp
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
        ext ν; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega))]; abel

private theorem cumulSum_sub_left_shift_aux {R : Type*} [CommRing R] (u : ℤ → R) (j k : ℤ) :
    (if 0 ≤ k then ∑ ν ∈ Finset.Icc 1 k, u (j + ν)
      else -∑ ν ∈ Finset.Icc 1 (-k), u (j - ν + 1)) -
    (if 0 ≤ k then ∑ ν ∈ Finset.Icc 1 k, u (j - 1 + ν)
      else -∑ ν ∈ Finset.Icc 1 (-k), u (j - 1 - ν + 1)) = u (j + k) - u j := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := cumulSum_sub_prev_aux u j ((k : ℤ) + 1)
    have h2 := cumulSum_sub_prev_aux u (j - 1) ((k : ℤ) + 1)
    simp only [add_sub_cancel_right] at h1 h2
    rw [show j - 1 + ((k : ℤ) + 1) = j + k by omega] at h2; linear_combination ih + h1 - h2
  | pred k ih =>
    have h1 := cumulSum_sub_prev_aux u j (-(k : ℤ))
    have h2 := cumulSum_sub_prev_aux u (j - 1) (-(k : ℤ))
    rw [show j - 1 + -(k : ℤ) = j + (-(k : ℤ) - 1) by omega] at h2
    linear_combination ih - h1 + h2

/-- Cumulative grid sum `U_k^j` (`section_hermite.tex`, lines 86–95). -/
def hwenoCumulSum (u : ℤ → ℝ) (j k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ ν ∈ Finset.Icc 1 k, u (j + ν) else -∑ ν ∈ Finset.Icc 1 (-k), u (j - ν + 1)

@[simp, grind =]
theorem hwenoCumulSum_zero (u : ℤ → ℝ) (j : ℤ) : hwenoCumulSum u j 0 = 0 := by simp [hwenoCumulSum]

/-- First difference of `hwenoCumulSum` in `k`: `U_k^j - U_{k-1}^j = u (j + k)`. -/
theorem hwenoCumulSum_sub_prev (u : ℤ → ℝ) (j k : ℤ) :
    hwenoCumulSum u j k - hwenoCumulSum u j (k - 1) = u (j + k) := cumulSum_sub_prev_aux u j k

/-- Spatial shift identity for `hwenoCumulSum`: `U_k^j - U_k^{j-1} = u (j + k) - u j`. -/
theorem hwenoCumulSum_sub_left_shift (u : ℤ → ℝ) (j k : ℤ) :
    hwenoCumulSum u j k - hwenoCumulSum u (j - 1) k = u (j + k) - u j :=
  cumulSum_sub_left_shift_aux u j k

private theorem Icc_erase_split (l r : ℕ) {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    (Finset.Icc (-(l : ℤ)) r).erase k = Finset.Ico (-(l : ℤ)) k ∪ Finset.Icc (k + 1) (r : ℤ) ∧
      Disjoint (Finset.Ico (-(l : ℤ)) k) (Finset.Icc (k + 1) (r : ℤ)) := by
  rw [Finset.mem_Icc] at hk
  exact ⟨by ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_Ico]; omega,
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega⟩

/-- Top-degree coefficient `(2 * l + 2 * r + 1)` of `balancedHermiteSecond l r 1 k`. -/
theorem coeff_top_balancedHermiteSecond_one {l r : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteSecond l r 1 k).coeff (2 * l + 2 * r + 1) =
      1 / (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2 := by
  set S := Finset.Icc (-(l : ℤ)) r; set D := ∏ i ∈ S.erase k, ((k : ℝ) - (i : ℝ))
  set M := ∏ i ∈ S.erase k, (X - C (i : ℝ))
  rw [balancedHermiteSecond, grid_one_eq_cast, unbalancedHermiteSecond_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  have hL : (∏ i ∈ S.erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))) = C D⁻¹ * M := by
    simp only [Polynomial.div_C, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]; ring
  have hM : M.Monic :=
    monic_prod_of_monic (S.erase k) (fun i : ℤ ↦ X - C (i : ℝ)) fun i _ ↦ monic_X_sub_C (i : ℝ)
  have hdegM (T : Finset ℤ) : (∏ i ∈ T, (X - C (i : ℝ))).natDegree = T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have ht := monic_prod_of_monic T (fun j : ℤ ↦ X - C (j : ℝ)) fun j _ ↦ monic_X_sub_C (j : ℝ)
      rw [Finset.prod_insert hi, natDegree_mul (monic_X_sub_C (i : ℝ)).ne_zero ht.ne_zero,
        natDegree_X_sub_C, ih, Finset.card_insert_of_notMem hi, add_comm]
  have hP : ((X - C (k : ℝ)) * M * M).natDegree = 2 * l + 2 * r + 1 := by
    rw [natDegree_mul ((monic_X_sub_C (k : ℝ)).mul hM).ne_zero hM.ne_zero,
      natDegree_mul (monic_X_sub_C (k : ℝ)).ne_zero hM.ne_zero, natDegree_X_sub_C, hdegM,
      Finset.card_erase_of_mem hk, card_Icc_neg_left_right]; omega
  have hprodL (n : ℕ) : ∏ i ∈ Finset.Ico (k - n) k, ((k : ℝ) - (i : ℝ)) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | @succ n ih =>
      rw [show Finset.Ico (k - ((n + 1 : ℕ) : ℤ)) k =
          insert (k - ((n + 1 : ℕ) : ℤ)) (Finset.Ico (k - (n : ℤ)) k) by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (Finset.mem_Ico.not.mpr (by omega)), ih, Nat.factorial_succ]
      push_cast; ring
  have hprodR (n : ℕ) :
      ∏ i ∈ Finset.Icc (k + 1) (k + n), ((k : ℝ) - (i : ℝ)) = (-1 : ℝ) ^ n * (n.factorial : ℝ) :=
    by induction n with
      | zero => simp
      | @succ n ih =>
        rw [show Finset.Icc (k + 1) (k + ((n + 1 : ℕ) : ℤ)) =
            insert (k + ((n + 1 : ℕ) : ℤ)) (Finset.Icc (k + 1) (k + (n : ℤ))) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (Finset.mem_Icc.not.mpr (by omega)), ih, Nat.factorial_succ,
          pow_succ]; push_cast; ring
  have hD2 : D ^ 2 = (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2 := by
    have hk' := Finset.mem_Icc.mp hk; obtain ⟨hs, hd⟩ := Icc_erase_split l r hk
    have hsq : ((-1 : ℝ) ^ (r - k).toNat) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [D, S]
    rw [hs, Finset.prod_union hd, show -(l : ℤ) = k - ((l + k).toNat : ℤ) by omega, hprodL,
      show (r : ℤ) = k + ((r - k).toNat : ℤ) by omega, hprodR, mul_pow, mul_pow, hsq, one_mul]
    push_cast; rw [show (k + ((r - k).toNat : ℤ) - k).toNat = (r - k).toNat by omega]; ring
  rw [show (X - C (k : ℝ)) * (∏ i ∈ S.erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))) *
      (∏ i ∈ S.erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))) =
      C (D ^ 2)⁻¹ * ((X - C (k : ℝ)) * M * M) by
        rw [hL, show (D ^ 2)⁻¹ = D⁻¹ * D⁻¹ by ring, map_mul]; ring,
    coeff_C_mul, ← hP, coeff_natDegree, ((monic_X_sub_C (k : ℝ)).mul hM).mul hM |>.leadingCoeff,
    mul_one, ← one_div, hD2]

/-- Top-degree coefficient `(2 * l + 2 * r + 1)` of `balancedHermiteFirst l r 1 k`. -/
theorem coeff_top_balancedHermiteFirst_one {l r : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    (balancedHermiteFirst l r 1 k).coeff (2 * l + 2 * r + 1) =
      -2 * stencilHarmonicDiff l r k /
        (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2 := by
  have hk' := Finset.mem_Icc.mp hk; have h2 := coeff_top_balancedHermiteSecond_one hk
  rw [balancedHermiteSecond, grid_one_eq_cast, unbalancedHermiteSecond_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at h2
  rw [balancedHermiteFirst, grid_one_eq_cast, unbalancedHermiteFirst_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  set S := Finset.Icc (-(l : ℤ)) r
  set ℓ : Polynomial ℝ := ∏ i ∈ S.erase k, (X - C (i : ℝ)) / C ((k : ℝ) - (i : ℝ))
  have hsumL (n : ℕ) :
      ∑ i ∈ Finset.Ico (k - n) k, (1 : ℝ) / ((k : ℝ) - (i : ℝ)) = (harmonic n : ℝ) := by
    induction n with
    | zero => simp
    | @succ n ih =>
      rw [show Finset.Ico (k - ((n + 1 : ℕ) : ℤ)) k =
          insert (k - ((n + 1 : ℕ) : ℤ)) (Finset.Ico (k - (n : ℤ)) k) by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (Finset.mem_Ico.not.mpr (by omega)), ih, harmonic_succ]
      push_cast; ring
  have hsumR (n : ℕ) :
      ∑ i ∈ Finset.Icc (k + 1) (k + n), (1 : ℝ) / ((k : ℝ) - (i : ℝ)) = -(harmonic n : ℝ) := by
    induction n with
    | zero => simp
    | @succ n ih =>
      rw [show Finset.Icc (k + 1) (k + ((n + 1 : ℕ) : ℤ)) =
          insert (k + ((n + 1 : ℕ) : ℤ)) (Finset.Icc (k + 1) (k + (n : ℤ))) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (Finset.mem_Icc.not.mpr (by omega)), ih, harmonic_succ]
      push_cast; rw [show (k : ℝ) - ((k : ℝ) + ((n : ℝ) + 1)) = -((n : ℝ) + 1) by ring, div_neg]
      ring
  have hℓ_deriv : ℓ.derivative.eval (k : ℝ) = stencilHarmonicDiff l r k := by
    have hder : ℓ.derivative.eval (k : ℝ) = ∑ i ∈ S.erase k, 1 / ((k : ℝ) - (i : ℝ)) := by
      rw [show ℓ = _ from rfl, derivative_prod_finset, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod : (∏ j ∈ (S.erase k).erase i,
          (X - C (j : ℝ)) / C ((k : ℝ) - (j : ℝ))).eval (k : ℝ) = 1 := by
        rw [eval_prod]; refine Finset.prod_eq_one fun j hj ↦ ?_
        have hkj : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by
          exact_mod_cast (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm)
        rw [Polynomial.div_C, eval_mul, eval_sub, eval_X, eval_C, eval_C, mul_inv_cancel₀ hkj]
      rw [eval_mul, hprod, one_mul, Polynomial.div_C, derivative_mul, derivative_C, mul_zero,
        add_zero, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_C, one_div]
    obtain ⟨hs, hd⟩ := Icc_erase_split l r hk
    rw [hder, hs, Finset.sum_union hd, show -(l : ℤ) = k - ((l + k).toNat : ℤ) by omega, hsumL,
      show (r : ℤ) = k + ((r - k).toNat : ℤ) by omega, hsumR,
      stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)]; ring
  have hℓ_deg : ℓ.natDegree ≤ l + r :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ by
      rw [Polynomial.div_C]; exact (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C _).le).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hk,
        card_Icc_neg_left_right]; omega))
  rw [show (1 - C (ℓ.derivative.eval (k : ℝ) + ℓ.derivative.eval (k : ℝ)) * (X - C (k : ℝ))) *
      ℓ * ℓ = ℓ * ℓ - C (2 * stencilHarmonicDiff l r k) * ((X - C (k : ℝ)) * ℓ * ℓ) by
      rw [hℓ_deriv]; simp only [← two_mul]; ring,
    coeff_sub, coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by omega)), zero_sub,
    coeff_C_mul, h2]; ring

/-- Interface constant `C = P(x_{j+1/2}) / h` (`section_hermite.tex`, line 104). -/
noncomputable def hwenoInterfaceConst (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k *
    (2 * stencilHarmonicDiff l r k / h * hwenoCumulSum u j k - hwenoCumulSum v j k)

/-- Ratio representation of `hwenoInterfaceConst` (`section_hermite.tex`, line 104). -/
theorem hwenoInterfaceConst_eq_ratio (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) :
    hwenoInterfaceConst l r u v h j =
      -(∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          (hwenoCumulSum v j k - 2 * stencilHarmonicDiff l r k / h * hwenoCumulSum u j k) /
            (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2) /
        (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          1 / (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2) := by
  have hF_ne : ((l + r).factorial : ℝ) ^ 2 ≠ 0 := by positivity
  have hC_ne : (Nat.choose (2 * l + 2 * r) (l + r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : l + r ≤ 2 * l + 2 * r)).ne'
  have hw_eq : ∀ k ∈ Finset.Icc (-(l : ℤ)) r,
      (1 : ℝ) / (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2 =
        ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ) / ((l + r).factorial : ℝ) ^ 2) *
          hwenoWeight l r k := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    have hmul : (Nat.choose (l + r) (l + k).toNat : ℝ) *
        (((l + k).toNat.factorial : ℝ) * ((r - k).toNat.factorial : ℝ)) = ((l + r).factorial : ℝ) :=
      by rw [← show l + r - (l + k).toNat = (r - k).toNat by omega, ← mul_assoc]
         exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : (l + k).toNat ≤ l + r)
    rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h0 ↦ absurd hk' h0), Nat.cast_mul,
      eq_div_of_mul_eq (by positivity) hmul]; field_simp [hF_ne, hC_ne]
  have hden : ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      (1 : ℝ) / (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2 =
      (Nat.choose (2 * l + 2 * r) (l + r) : ℝ) / ((l + r).factorial : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl hw_eq, ← Finset.mul_sum, sum_hwenoWeight_eq_one, mul_one]
  rw [hden, eq_div_iff (div_ne_zero hC_ne hF_ne), mul_comm, hwenoInterfaceConst, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  linear_combination
    (hwenoCumulSum v j k - 2 * stencilHarmonicDiff l r k / h * hwenoCumulSum u j k) *
      hw_eq k hk

/-- Antiderivative polynomial `Q(x) = ∫_{x_{j+1/2}}^x P(y) dy` (`eq:hermite_weno_q`). -/
noncomputable def hwenoAntiderivPoly (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) : Polynomial ℝ :=
  let xHalf := ((j : ℝ) + 1 / 2) * h; let C0 := hwenoInterfaceConst l r u v h j
  C h * (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      C (hwenoCumulSum u j k) * (balancedHermiteFirst l r h k).comp (X - C xHalf)) +
    C h * (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      C (C0 + hwenoCumulSum v j k) * (balancedHermiteSecond l r h k).comp (X - C xHalf))

/-- Conservative HWENO `k`-exact reconstruction polynomial `P(x) = Q'(x)`. -/
noncomputable def hwenoReconstructPoly (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) :
    Polynomial ℝ := (hwenoAntiderivPoly l r u v h j).derivative

/-- Interface value interpolation `Q(x_{j+k+1/2}) = h * U_k^j` (`eq:hermite_weno_qval` part 1). -/
theorem eval_hwenoAntiderivPoly_interface (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    (hwenoAntiderivPoly l r u v h j).eval ((((j + k : ℤ) : ℝ) + 1 / 2) * h) =
      h * hwenoCumulSum u j k := by
  have hdx : (((j + k : ℤ) : ℝ) + 1 / 2) * h - ((j : ℝ) + 1 / 2) * h = (k : ℝ) * h := by
    push_cast; ring
  rw [hwenoAntiderivPoly]
  simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_comp, eval_sub, eval_X, hdx,
    eval_balancedHermiteSecond l r h _ hk, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by
      rw [eval_balancedHermiteFirst hh m hk, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hm),
        mul_zero]) (fun h0 ↦ absurd hk h0),
    eval_balancedHermiteFirst hh k hk]
  simp only [↓reduceIte, mul_one]

/-- Interface derivative interpolation `Q'(x_{j+k+1/2}) = h * (C + V_k^j)`. -/
theorem eval_deriv_hwenoAntiderivPoly_interface (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) {k : ℤ} (hk : k ∈ Finset.Icc (-(l : ℤ)) r) :
    (hwenoAntiderivPoly l r u v h j).derivative.eval ((((j + k : ℤ) : ℝ) + 1 / 2) * h) =
      h * (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j k) := by
  have hdx : (((j + k : ℤ) : ℝ) + 1 / 2) * h - ((j : ℝ) + 1 / 2) * h = (k : ℝ) * h := by
    push_cast; ring
  have hd (p : Polynomial ℝ) (a : ℝ) :
      (p.comp (X - C a)).derivative = p.derivative.comp (X - C a) := by
    rw [derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [hwenoAntiderivPoly]
  simp only [derivative_add, derivative_C_mul, derivative_sum, hd, eval_add, eval_mul, eval_C,
    eval_finsetSum, eval_comp, eval_sub, eval_X, hdx,
    eval_derivative_balancedHermiteFirst hh _ hk, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by
      rw [eval_derivative_balancedHermiteSecond hh m hk,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hm), mul_zero]) (fun h0 ↦ absurd hk h0),
    eval_derivative_balancedHermiteSecond hh k hk]
  simp only [↓reduceIte, mul_one]

private theorem coeff_comp_X_sub_C_of_le (p : Polynomial ℝ) (a : ℝ) {N : ℕ}
    (hp : p.natDegree ≤ N) : (p.comp (X - C a)).coeff N = p.coeff N := by
  have hsum : p = ∑ m ∈ Finset.range (N + 1), C (p.coeff m) * X ^ m := by
    conv_lhs => rw [p.as_sum_range' (N + 1) (Nat.lt_succ_of_le hp)]
    exact Finset.sum_congr rfl fun m _ ↦ C_mul_X_pow_eq_monomial.symm
  conv_lhs => rw [hsum]; simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le).trans_lt
        (by simpa [natDegree_X_sub_C] using Finset.mem_range.mp hm)), mul_zero],
    zero_add, coeff_C_mul]
  have hm := ((monic_X_sub_C a).pow N).leadingCoeff
  rw [leadingCoeff, natDegree_pow' (by simp [(monic_X_sub_C a).leadingCoeff]),
    natDegree_X_sub_C, mul_one] at hm; rw [hm, mul_one]

/-- Degree bound `(hwenoReconstructPoly l r u v h j).natDegree ≤ 2 * l + 2 * r - 1`. -/
theorem natDegree_hwenoReconstructPoly_le {l r : ℕ} (hlr : 1 ≤ l + r) (u v : ℤ → ℝ)
    {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    (hwenoReconstructPoly l r u v h j).natDegree ≤ 2 * l + 2 * r - 1 := by
  set N := 2 * l + 2 * r; set Q := hwenoAntiderivPoly l r u v h j
  set xHalf := ((j : ℝ) + 1 / 2) * h
  set denom : ℤ → ℝ := fun k ↦ (((l + k).toNat.factorial * (r - k).toNat.factorial : ℕ) : ℝ) ^ 2
  have hQ_coeff : Q.coeff (N + 1) = 0 := by
    rw [show Q = hwenoAntiderivPoly l r u v h j from rfl, hwenoAntiderivPoly,
      coeff_add, coeff_C_mul, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    have hsum1 : ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          (C (hwenoCumulSum u j k) * (balancedHermiteFirst l r h k).comp (X - C xHalf)).coeff
            (N + 1) =
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoCumulSum u j k * (h⁻¹ ^ (N + 1) *
          (-2 * stencilHarmonicDiff l r k / denom k)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [coeff_C_mul, coeff_comp_X_sub_C_of_le _ _ (natDegree_balancedHermiteFirst_le l r h k),
          balancedHermiteFirst_eq_comp l r hh k, comp_C_mul_X_coeff,
          coeff_top_balancedHermiteFirst_one hk, mul_comm _ (h⁻¹ ^ _)]
    have hsum2 : ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          (C (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j k) *
            (balancedHermiteSecond l r h k).comp (X - C xHalf)).coeff (N + 1) =
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r, (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j k) *
          (h * h⁻¹ ^ (N + 1) * (1 / denom k)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [coeff_C_mul, coeff_comp_X_sub_C_of_le _ _ (natDegree_balancedHermiteSecond_le l r h k),
          balancedHermiteSecond_eq_comp l r hh k, coeff_C_mul, comp_C_mul_X_coeff,
          coeff_top_balancedHermiteSecond_one hk, show 2 * l + 2 * r + 1 = N + 1 by omega]; ring
    rw [hsum1, hsum2, hwenoInterfaceConst_eq_ratio]
    set S_den := ∑ k ∈ Finset.Icc (-(l : ℤ)) r, 1 / denom k
    have hS_ne : S_den ≠ 0 := (Finset.sum_pos (fun k _ ↦ by positivity) ⟨0, zero_mem_Icc l r⟩).ne'
    set S_num := ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      (hwenoCumulSum v j k - 2 * stencilHarmonicDiff l r k / h * hwenoCumulSum u j k) / denom k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun k _ ↦ show h * (hwenoCumulSum u j k * (h⁻¹ ^ (N + 1) *
          (-2 * stencilHarmonicDiff l r k / denom k))) +
        h * ((-S_num / S_den + hwenoCumulSum v j k) * (h * h⁻¹ ^ (N + 1) * (1 / denom k))) =
        (h ^ 2 * h⁻¹ ^ (N + 1)) * ((-S_num / S_den) * (1 / denom k) +
          (hwenoCumulSum v j k - 2 * stencilHarmonicDiff l r k / h * hwenoCumulSum u j k) /
            denom k) by field_simp [hh]; ring),
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ * (-S_num / S_den * S_den + S_num) = 0
    rw [show (-S_num / S_den) * S_den + S_num = 0 by field_simp [hS_ne]; ring, mul_zero]
  have hQ_le1 : Q.natDegree ≤ N + 1 := by
    rw [show Q = hwenoAntiderivPoly l r u v h j from rfl, hwenoAntiderivPoly]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_))
    · exact (Nat.mul_le_mul (natDegree_balancedHermiteFirst_le l r h k)
        (natDegree_X_sub_C xHalf).le).trans (by omega)
    · exact (Nat.mul_le_mul (natDegree_balancedHermiteSecond_le l r h k)
        (natDegree_X_sub_C xHalf).le).trans (by omega)
  have hQ_le : Q.natDegree ≤ N := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hne : Q.natDegree ≠ N + 1 := fun hEq ↦
        (leadingCoeff_ne_zero.mpr hQ0) (by rwa [leadingCoeff, hEq])
      omega
  have hN1 : 1 ≤ N := by omega
  rw [← Nat.sub_add_cancel hN1] at hQ_le
  exact (natDegree_derivative_le Q).trans
    ((Nat.sub_le_sub_right hQ_le 1).trans_eq (Nat.add_sub_cancel _ 1))

private theorem interval_avg_deriv_eq (p : Polynomial ℝ) (h : ℝ) (m : ℤ) :
    (1 / h) * (∫ x in (((m : ℝ) - 1 / 2) * h)..(((m : ℝ) + 1 / 2) * h), p.derivative.eval x) =
      (p.eval (((m : ℝ) + 1 / 2) * h) - p.eval (((m : ℝ) - 1 / 2) * h)) / h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ p.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)]; ring

/-- Cell-average `k`-exactness (`eq:hermite_weno_kexact` part 1) for `-l + 1 ≤ k ≤ r`. -/
theorem hwenoReconstructPoly_cell_avg {l r : ℕ} (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) {k : ℤ} (hk1 : -(l : ℤ) + 1 ≤ k) (hk2 : k ≤ (r : ℤ)) :
    (1 / h) * (∫ x in ((((j + k : ℤ) : ℝ) - 1 / 2) * h)..((((j + k : ℤ) : ℝ) + 1 / 2) * h),
      (hwenoReconstructPoly l r u v h j).eval x) = u (j + k) := by
  have hleft : ((((j + (k - 1) : ℤ) : ℝ) + 1 / 2) * h) =
      (((j + k : ℤ) : ℝ) - 1 / 2) * h := by push_cast; ring
  rw [hwenoReconstructPoly, interval_avg_deriv_eq, ← hleft,
    eval_hwenoAntiderivPoly_interface l r u v hh j (Finset.mem_Icc.mpr ⟨by omega, hk2⟩),
    eval_hwenoAntiderivPoly_interface l r u v hh j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    ← mul_sub, hwenoCumulSum_sub_prev]; field_simp [hh]

/-- Derivative cell-average `k`-exactness (`eq:hermite_weno_kexact` part 2) for `-l + 1 ≤ k ≤ r`. -/
theorem hwenoReconstructPoly_deriv_avg {l r : ℕ} (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (j : ℤ) {k : ℤ} (hk1 : -(l : ℤ) + 1 ≤ k) (hk2 : k ≤ (r : ℤ)) :
    (1 / h) * (∫ x in ((((j + k : ℤ) : ℝ) - 1 / 2) * h)..((((j + k : ℤ) : ℝ) + 1 / 2) * h),
      (hwenoReconstructPoly l r u v h j).derivative.eval x) = v (j + k) := by
  have hleft : ((((j + (k - 1) : ℤ) : ℝ) + 1 / 2) * h) =
      (((j + k : ℤ) : ℝ) - 1 / 2) * h := by push_cast; ring
  rw [hwenoReconstructPoly, interval_avg_deriv_eq, ← hleft,
    eval_deriv_hwenoAntiderivPoly_interface l r u v hh j (Finset.mem_Icc.mpr ⟨by omega, hk2⟩),
    eval_deriv_hwenoAntiderivPoly_interface l r u v hh j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    show h * (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j k) -
      h * (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j (k - 1)) =
      h * (hwenoCumulSum v j k - hwenoCumulSum v j (k - 1)) by ring,
    hwenoCumulSum_sub_prev]; field_simp [hh]

/-- Conservative HWENO cell-average numerical flux `F_{j+1/2} = P(x_{j+1/2})`. -/
noncomputable def hwenoFluxF (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) : ℝ :=
  (hwenoReconstructPoly l r u v h j).eval (((j : ℝ) + 1 / 2) * h)

/-- Conservative HWENO derivative numerical flux `H_{j+1/2} = P'(x_{j+1/2})`. -/
noncomputable def hwenoFluxH (l r : ℕ) (u v : ℤ → ℝ) (h : ℝ) (j : ℤ) : ℝ :=
  (hwenoReconstructPoly l r u v h j).derivative.eval (((j : ℝ) + 1 / 2) * h)

/-- Explicit closed-form formula for `F_{j+1/2}` (`section_hermite.tex`, line 109). -/
theorem hwenoFluxF_eq (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    hwenoFluxF l r u v h j =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        2 * hwenoWeight l r k * stencilHarmonicDiff l r k * hwenoCumulSum u j k -
      h * ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k * hwenoCumulSum v j k := by
  have hval := eval_deriv_hwenoAntiderivPoly_interface l r u v hh j (zero_mem_Icc l r)
  rw [show ((((j + (0 : ℤ) : ℤ) : ℝ) + 1 / 2) * h) = ((j : ℝ) + 1 / 2) * h by push_cast; ring,
    hwenoCumulSum_zero, add_zero] at hval
  rw [hwenoFluxF, hwenoReconstructPoly, hval, hwenoInterfaceConst,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hh]

/-- Explicit closed-form formula for `H_{j+1/2}` (`section_hermite.tex`, line 110). -/
theorem hwenoFluxH_eq (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    hwenoFluxH l r u v h j =
      let b₀ : ℝ := ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvNodeWeight l r l r k;
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvCellDiffWeight l r l r k +
          2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) / h) * hwenoCumulSum u j k +
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hvNodeWeight l r l r k - hwenoWeight l r k * b₀) * hwenoCumulSum v j k := by
  dsimp only; set S := Finset.Icc (-(l : ℤ)) r; set b₀ := ∑ k ∈ S, hvNodeWeight l r l r k
  have hd (q : Polynomial ℝ) : (q.comp (X - C (((j : ℝ) + 1 / 2) * h))).derivative =
      q.derivative.comp (X - C (((j : ℝ) + 1 / 2) * h)) := by
    rw [derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [hwenoFluxH, hwenoReconstructPoly, hwenoAntiderivPoly]
  simp only [derivative_add, derivative_C_mul, derivative_sum, hd, eval_add, eval_mul, eval_C,
    eval_finsetSum, eval_comp, eval_sub, eval_X, sub_self]
  have h1 : h * ∑ k ∈ S, hwenoCumulSum u j k *
      (balancedHermiteFirst l r h k).derivative.derivative.eval 0 =
      ∑ k ∈ S, (hvCellDiffWeight l r l r k / h) * hwenoCumulSum u j k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hvCellDiffWeight_eq_secondDeriv_balanced hh hk]; field_simp [hh]
  have h2 : h * ∑ k ∈ S, (hwenoInterfaceConst l r u v h j + hwenoCumulSum v j k) *
      (balancedHermiteSecond l r h k).derivative.derivative.eval 0 =
      b₀ * hwenoInterfaceConst l r u v h j +
        ∑ k ∈ S, hvNodeWeight l r l r k * hwenoCumulSum v j k := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hvNodeWeight_eq_secondDeriv_balanced hh hk]; field_simp [hh]
  rw [h1, h2, hwenoInterfaceConst, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem sum_shift_mul_cumul {S : Finset ℤ} (w : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    (∑ k ∈ S, w k * hwenoCumulSum u j k) - (∑ k ∈ S, w k * hwenoCumulSum u (j - 1) k) =
      ∑ k ∈ S, w k * (u (j + k) - u j) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, hwenoCumulSum_sub_left_shift]

/-- Semi-discrete HWENO update equation for `u_j'` (`section_hermite.tex`, line 115). -/
theorem hweno_semi_u_eq (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    -(hwenoFluxF l r u v h j - hwenoFluxF l r u v h (j - 1)) / h =
      -∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          (2 * hwenoWeight l r k * stencilHarmonicDiff l r k / h) * (u (j + k) - u j) +
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k * (v (j + k) - v j) := by
  set S := Finset.Icc (-(l : ℤ)) r
  set cu : ℤ → ℝ := fun k ↦ 2 * hwenoWeight l r k * stencilHarmonicDiff l r k
  rw [hwenoFluxF_eq l r u v hh j, hwenoFluxF_eq l r u v hh (j - 1), sub_sub_sub_comm,
    sum_shift_mul_cumul (S := S) cu u j, ← mul_sub, sum_shift_mul_cumul (S := S) _ v j,
    neg_sub, sub_div, mul_div_cancel_left₀ _ hh, Finset.sum_div,
    Finset.sum_congr rfl fun k _ ↦ mul_div_right_comm (cu k) (u (j + k) - u j) h]; ring

/-- Semi-discrete HWENO update equation for `v_j'` (`section_hermite.tex`, line 116). -/
theorem hweno_semi_v_eq (l r : ℕ) (u v : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    -(hwenoFluxH l r u v h j - hwenoFluxH l r u v h (j - 1)) / h =
      let b₀ : ℝ := ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hvNodeWeight l r l r k;
      -∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          ((hvCellDiffWeight l r l r k +
            2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) / h ^ 2) *
            (u (j + k) - u j) -
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          ((hvNodeWeight l r l r k - hwenoWeight l r k * b₀) / h) * (v (j + k) - v j) := by
  dsimp only; set S := Finset.Icc (-(l : ℤ)) r; set b₀ := ∑ k ∈ S, hvNodeWeight l r l r k
  set cu : ℤ → ℝ := fun k ↦
    (hvCellDiffWeight l r l r k + 2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) / h
  set cv : ℤ → ℝ := fun k ↦ hvNodeWeight l r l r k - hwenoWeight l r k * b₀
  rw [hwenoFluxH_eq l r u v hh j, hwenoFluxH_eq l r u v hh (j - 1)]; dsimp only
  rw [add_sub_add_comm, sum_shift_mul_cumul (S := S) cu u j, sum_shift_mul_cumul (S := S) cv v j,
    neg_div, add_div, Finset.sum_div, Finset.sum_div,
    Finset.sum_congr rfl (fun k _ ↦ show cu k * (u (j + k) - u j) / h =
      ((hvCellDiffWeight l r l r k + 2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) /
        h ^ 2) * (u (j + k) - u j) by simp only [cu]; field_simp [hh]),
    Finset.sum_congr rfl (fun k _ ↦ mul_div_right_comm (cv k) (v (j + k) - v j) h)]; ring

/-! ### 3. Bloch Fourier Matrix, Alternating Harmonic Identity, and Theorem 4.1 -/

/-- Bloch Fourier symbol matrix of the semi-discretized conservative HWENO scheme at phase `θ`
(`section_hermite.tex`, lines 131–134), continuously extended at `θ = 0`. -/
noncomputable def hwenoFourierMatrix (l r : ℕ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let b₀ : ℝ := (hvSymbolH l r l r 0).re
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, (2 * hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)
    | ⟨0, _⟩, ⟨1, _⟩ =>
      -(Complex.I * (θ : ℂ)) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)
    | ⟨1, _⟩, ⟨0, _⟩ =>
      if θ = 0 then ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvCellDiffWeight l r l r k +
          2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) * (k : ℝ) : ℂ)
      else ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvCellDiffWeight l r l r k +
          2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) : ℂ) *
          ((Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1) / (Complex.I * (θ : ℂ)))
    | ⟨1, _⟩, ⟨1, _⟩ =>
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvNodeWeight l r l r k - hwenoWeight l r k * b₀) : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) - 1)

/-- Trace of `hwenoFourierMatrix l r θ` equals `hwenoTraceSymbol l r θ` (`eq:hermite_trace`). -/
theorem trace_hwenoFourierMatrix (l r : ℕ) (θ : ℝ) :
    Matrix.trace (hwenoFourierMatrix l r θ) = hwenoTraceSymbol l r θ := by
  rw [Matrix.trace_fin_two]; rfl

/-- Simplified conservative HWENO trace symbol (`eq:hermite_weno_trace`). -/
theorem hwenoTraceSymbol_eq_paper (l r : ℕ) (θ : ℝ) :
    hwenoTraceSymbol l r θ =
      2 * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) +
      hvSymbolH l r l r θ -
      (∑ k ∈ Finset.Icc (-(l : ℤ)) r, (hvNodeWeight l r l r k : ℂ)) *
        ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
          (hwenoWeight l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [hwenoTraceSymbol_eq, hvSymbolH_zero]

/-- Open von Neumann eigenvalue locus of `hwenoFourierMatrix l r θ` for `0 < θ < 2 * π`. -/
def hwenoOpenSpectrum (l r : ℕ) : Set ℂ :=
  {μ : ℂ | ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
    (Matrix.charpoly (hwenoFourierMatrix l r θ)).IsRoot μ}

/-- Linear stability predicate for the semi-discretized conservative HWENO scheme on `(l, r)`. -/
def IsHwenoStable (l r : ℕ) : Prop := ∀ μ ∈ hwenoOpenSpectrum l r, 0 < μ.re

private theorem charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.charpoly M = X ^ 2 - C (Matrix.trace M) * X + C (Matrix.det M) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true, Fin.isValue, map_sub, map_add, map_mul]; ring

/-- Instability criterion from negative trace real part. -/
theorem not_isHwenoStable_of_re_trace_neg {l r : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hneg : (hwenoTraceSymbol l r θ).re < 0) :
    ¬ IsHwenoStable l r ∧
      ∃ μ : ℂ, (Matrix.charpoly (hwenoFourierMatrix l r θ)).IsRoot μ ∧ μ.re < 0 := by
  set M := hwenoFourierMatrix l r θ
  have hdeg : (Matrix.charpoly M).degree ≠ 0 := fun h0 ↦ by
    have hnat : (Matrix.charpoly M).natDegree = 2 := by rw [charpoly_fin_two_eq]; compute_degree!
    rw [natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)] at hnat; omega
  obtain ⟨μ₁, hμ₁⟩ := IsAlgClosed.exists_root (Matrix.charpoly M) hdeg
  set μ₂ : ℂ := Matrix.trace M - μ₁
  have hμ₂ : (Matrix.charpoly M).IsRoot μ₂ := by
    have h1 : μ₁ ^ 2 - Matrix.trace M * μ₁ + Matrix.det M = 0 := by
      simpa [IsRoot, charpoly_fin_two_eq] using hμ₁
    simpa [IsRoot, charpoly_fin_two_eq, μ₂] using show
      μ₂ ^ 2 - Matrix.trace M * μ₂ + Matrix.det M = 0 by simp only [μ₂]; linear_combination h1
  have htr : (Matrix.trace M).re < 0 := by rwa [trace_hwenoFourierMatrix]
  have hsum : μ₁.re + μ₂.re = (Matrix.trace M).re := by simp [μ₂]
  have ⟨μ, hμ, hμ_neg⟩ : ∃ μ : ℂ, (Matrix.charpoly M).IsRoot μ ∧ μ.re < 0 := by
    rcases le_total μ₁.re μ₂.re with hle | hle
    · exact ⟨μ₁, hμ₁, by linarith⟩
    · exact ⟨μ₂, hμ₂, by linarith⟩
  exact ⟨fun hstab ↦ absurd (hstab μ ⟨θ, hθ, hμ⟩) (not_lt.mpr hμ_neg.le), ⟨μ, hμ, hμ_neg⟩⟩

/-- Complexified cumulative grid sum `U_k^j` for Bloch eigenmode verification. -/
def hwenoCumulSumComplex (u : ℤ → ℂ) (j k : ℤ) : ℂ :=
  if 0 ≤ k then ∑ ν ∈ Finset.Icc 1 k, u (j + ν) else -∑ ν ∈ Finset.Icc 1 (-k), u (j - ν + 1)

/-- Complexified conservative HWENO cell-average flux `F_{j+1/2}`. -/
noncomputable def hwenoFluxFComplex (l r : ℕ) (u v : ℤ → ℂ) (h : ℝ) (j : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
    (2 * hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) * hwenoCumulSumComplex u j k -
  (h : ℂ) * ∑ k ∈ Finset.Icc (-(l : ℤ)) r, (hwenoWeight l r k : ℂ) * hwenoCumulSumComplex v j k

/-- Complexified conservative HWENO derivative flux `H_{j+1/2}`. -/
noncomputable def hwenoFluxHComplex (l r : ℕ) (u v : ℤ → ℂ) (h : ℝ) (j : ℤ) : ℂ :=
  let b₀ : ℝ := (hvSymbolH l r l r 0).re
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
    ((hvCellDiffWeight l r l r k +
      2 * hwenoWeight l r k * stencilHarmonicDiff l r k * b₀) / h : ℂ) *
      hwenoCumulSumComplex u j k +
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
    ((hvNodeWeight l r l r k - hwenoWeight l r k * b₀) : ℂ) * hwenoCumulSumComplex v j k

private theorem sum_shift_complex {S : Finset ℤ} (w : ℤ → ℂ) (a : ℂ) (θ : ℝ) (j : ℤ)
    (hu : ℤ → ℂ) (hhu : ∀ m, hu m = a * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) :
    (∑ m ∈ S, w m * hwenoCumulSumComplex hu j m) -
      (∑ m ∈ S, w m * hwenoCumulSumComplex hu (j - 1) m) =
    (∑ m ∈ S, w m * (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) - 1)) * a *
      Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_sub, hwenoCumulSumComplex, hwenoCumulSumComplex, cumulSum_sub_left_shift_aux]
  simp only [hhu]
  rw [show Complex.I * ((j + m : ℤ) : ℂ) * (θ : ℂ) =
    Complex.I * (m : ℂ) * (θ : ℂ) + Complex.I * (j : ℂ) * (θ : ℂ) by push_cast; ring,
    Complex.exp_add]; ring

/-- Periodic `N`-grid Bloch eigenvector correspondence (`eq:hermite_weno_semi`). -/
theorem hwenoPeriodicBlochMode {l r N k : ℕ} (hN : 1 ≤ N) (hk0 : 0 < k) (hkN : k < N)
    {μ : ℂ} (hchar : (Matrix.charpoly (hwenoFourierMatrix l r (2 * Real.pi * k / N))).IsRoot μ) :
    let h : ℝ := 1 / (N : ℝ)
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    ∃ U₀ V₀ : ℂ,
      let u : ℤ → ℂ := fun j ↦ U₀ * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
      let v : ℤ → ℂ := fun j ↦
        (Complex.I * (θ : ℂ) / (h : ℂ)) * V₀ * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
      θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
      (∀ j : ℤ, u (j + N) = u j ∧ v (j + N) = v j) ∧
      (∀ j : ℤ,
        -(hwenoFluxFComplex l r u v h j - hwenoFluxFComplex l r u v h (j - 1)) / (h : ℂ) =
          -(μ / (h : ℂ)) * u j ∧
        -(hwenoFluxHComplex l r u v h j - hwenoFluxHComplex l r u v h (j - 1)) / (h : ℂ) =
          -(μ / (h : ℂ)) * v j) := by
  intro h θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨div_pos (by positivity) hN_pos, (div_lt_iff₀ hN_pos).mpr
      (by nlinarith [Real.pi_pos, show (k : ℝ) < N from Nat.cast_lt.mpr hkN])⟩
  have hθ_ne : θ ≠ 0 := hθ_mem.1.ne'
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hN_pos.ne')
  have hiθ_c : Complex.I * (θ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ_ne)
  set M := hwenoFourierMatrix l r θ
  have hdet : (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
    have h1 : (Matrix.charpoly M).eval μ = 0 := hchar
    rw [charpoly_fin_two_eq, Matrix.trace_fin_two, Matrix.det_fin_two] at h1
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h1; linear_combination h1
  obtain ⟨U₀, V₀, hUV_ne, hrow0, hrow1⟩ :
      ∃ U₀ V₀ : ℂ, (U₀ ≠ 0 ∨ V₀ ≠ 0) ∧
        M 0 0 * U₀ + M 0 1 * V₀ = μ * U₀ ∧ M 1 0 * U₀ + M 1 1 * V₀ = μ * V₀ := by
    by_cases h1 : M 0 1 ≠ 0 ∨ μ - M 0 0 ≠ 0
    · exact ⟨M 0 1, μ - M 0 0, h1, by ring, by linear_combination -hdet⟩
    · rw [not_or, not_ne_iff, not_ne_iff] at h1
      by_cases h2 : μ - M 1 1 ≠ 0 ∨ M 1 0 ≠ 0
      · exact ⟨μ - M 1 1, M 1 0, h2, by linear_combination -hdet, by ring⟩
      · rw [not_or, not_ne_iff, not_ne_iff] at h2
        exact ⟨1, 0, Or.inl one_ne_zero, by rw [show M 0 0 = μ by linear_combination -h1.2]; ring,
          by rw [h2.2, show M 1 1 = μ by linear_combination -h2.1]; ring⟩
  refine ⟨U₀, V₀, hθ_mem, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact hUV_ne.imp id (mul_ne_zero (div_ne_zero hiθ_c hh_c))
  · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hper : Complex.exp (Complex.I * ((j + N : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [show Complex.I * ((j + N : ℤ) : ℂ) * (θ : ℂ) =
          Complex.I * (j : ℂ) * (θ : ℂ) + ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [θ]; push_cast; field_simp [hNc],
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact ⟨by simp only [hper], by simp only [hper]⟩
  · set S := Finset.Icc (-(l : ℤ)) r
    set u : ℤ → ℂ := fun m ↦ U₀ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    set v : ℤ → ℂ := fun m ↦
      (Complex.I * (θ : ℂ) / (h : ℂ)) * V₀ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    have hm10 : M 1 0 * (Complex.I * (θ : ℂ) / (h : ℂ)) =
        ∑ m ∈ S, ((hvCellDiffWeight l r l r m +
          2 * hwenoWeight l r m * stencilHarmonicDiff l r m * (hvSymbolH l r l r 0).re) / h : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) - 1) := by
      simp only [M, hwenoFourierMatrix, S, Matrix.of_apply,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hθ_ne)]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hh_c, hiθ_c, Complex.ofReal_ne_zero.mpr hθ_ne]
    have hF_diff : hwenoFluxFComplex l r u v h j - hwenoFluxFComplex l r u v h (j - 1) =
        (M 0 0 * U₀ + M 0 1 * V₀) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [hwenoFluxFComplex, hwenoFluxFComplex, sub_sub_sub_comm, ← mul_sub,
        sum_shift_complex (S := S) _ U₀ θ j u (fun _ ↦ rfl),
        sum_shift_complex (S := S) _ ((Complex.I * (θ : ℂ) / (h : ℂ)) * V₀) θ j v (fun _ ↦ rfl),
        show ∑ m ∈ S, (2 * hwenoWeight l r m * stencilHarmonicDiff l r m : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) - 1) = M 0 0 from rfl]
      set W1 : ℂ := ∑ m ∈ S, (hwenoWeight l r m : ℂ) *
        (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) - 1)
      rw [show M 0 1 = -(Complex.I * (θ : ℂ)) * W1 from rfl]; field_simp [hh_c]; ring
    have hH_diff : hwenoFluxHComplex l r u v h j - hwenoFluxHComplex l r u v h (j - 1) =
        (Complex.I * (θ : ℂ) / (h : ℂ)) * (M 1 0 * U₀ + M 1 1 * V₀) *
          Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [hwenoFluxHComplex, hwenoFluxHComplex, add_sub_add_comm,
        sum_shift_complex (S := S) _ U₀ θ j u (fun _ ↦ rfl),
        sum_shift_complex (S := S) _ ((Complex.I * (θ : ℂ) / (h : ℂ)) * V₀) θ j v (fun _ ↦ rfl),
        ← hm10, show ∑ m ∈ S, ((hvNodeWeight l r l r m - hwenoWeight l r m *
          (hvSymbolH l r l r 0).re) : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) - 1) = M 1 1 from rfl]; ring
    exact ⟨by rw [hF_diff, hrow0]; simp only [u]; ring,
      by rw [hH_diff, hrow1]; simp only [v]; ring⟩

/-- Alternating squared-binomial harmonic sum `S_n` (`eq:app_harm_ct`, `app_harm.tex` line 10). -/
noncomputable def sigmaHarmonicSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * n + 2),
    (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2)

/-- Two-term block summand `f_{n,k}` (`eq:app_harm_ct`, `app_harm.tex` line 11). -/
noncomputable def sigmaBlockTerm (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (2 * k) (2 * k + 1),
    (-1 : ℝ) ^ j * (harmonic j : ℝ) * ((Nat.choose (2 * n + 1) j : ℝ) ^ 2)

/-- Block-sum representation `S_n = ∑_{k=0}^n f_{n,k}` (`eq:app_harm_ct`). -/
theorem sigmaHarmonicSum_eq_sum_sigmaBlockTerm (n : ℕ) :
    sigmaHarmonicSum n = ∑ k ∈ Finset.range (n + 1), sigmaBlockTerm n k := by
  have hblk (f : ℕ → ℝ) (m : ℕ) :
      ∑ k ∈ Finset.range m, ∑ j ∈ Finset.Icc (2 * k) (2 * k + 1), f j =
        ∑ j ∈ Finset.range (2 * m), f j := by
    induction m with
    | zero => simp
    | @succ m ih =>
      rw [Finset.sum_range_succ, ih, show Finset.Icc (2 * m) (2 * m + 1) =
          insert (2 * m) {2 * m + 1} by ext j; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_singleton,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  rw [sigmaHarmonicSum, show 2 * n + 2 = 2 * (n + 1) by omega, ← hblk]; rfl

/-- Closed-form alternating harmonic binomial identity (`eq:hermite_h_identity`). -/
theorem hermite_harmonic_identity (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 (2 * n + 1),
      (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2) =
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) * (n.factorial : ℝ)) /
        (((2 * n + 1).factorial : ℝ)) := by
  rw [show Finset.Icc 0 (2 * n + 1) = Finset.range (2 * n + 2) by ext k; simp; omega,
    sum_alternating_harmonic_choose_sq n]; ring

private noncomputable def sigmaHomBasis0 (m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m * (2 : ℝ) ^ (4 * m) * ((m.factorial : ℝ) ^ 2)) / (((2 * m + 1).factorial : ℝ))

private theorem sigmaHomBasis0_step (m : ℕ) :
    sigmaHomBasis0 (m + 1) = -(8 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) * sigmaHomBasis0 m := by
  simp only [sigmaHomBasis0]
  rw [Nat.factorial_succ m, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
    Nat.factorial_succ (2 * m + 2), show 2 * m + 2 = (2 * m + 1) + 1 by omega,
    Nat.factorial_succ (2 * m + 1), pow_succ (-1 : ℝ) m,
    show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1)),
    show (2 : ℝ) * m + 2 ≠ 0 by positivity, show (2 : ℝ) * m + 3 ≠ 0 by positivity]; ring

/-- Creative telescoping recurrence (`eq:app_harm_ct_recur`, `app_harm.tex` line 24). -/
theorem sigma_creative_telescoping_recurrence (n : ℕ) :
    64 * ((n : ℝ) + 1) ^ 2 * (8 * (n : ℝ) + 17) * sigmaHarmonicSum n +
      8 * (32 * (n : ℝ) ^ 3 + 164 * (n : ℝ) ^ 2 + 270 * (n : ℝ) + 141) *
        sigmaHarmonicSum (n + 1) +
      (8 * (n : ℝ) + 9) * (2 * (n : ℝ) + 5) ^ 2 * sigmaHarmonicSum (n + 2) = 0 := by
  have hS (m : ℕ) : sigmaHarmonicSum m = -sigmaHomBasis0 m := by
    rw [sigmaHarmonicSum, sum_alternating_harmonic_choose_sq m, sigmaHomBasis0, pow_succ (-1 : ℝ) m]
    ring
  rw [hS n, hS (n + 1), hS (n + 2), show n + 2 = (n + 1) + 1 by omega,
    sigmaHomBasis0_step (n + 1), sigmaHomBasis0_step n]; push_cast
  field_simp [show (2 : ℝ) * n + 3 ≠ 0 by positivity, show (2 : ℝ) * n + 5 ≠ 0 by positivity]; ring

private noncomputable def sigmaFactor (m : ℕ) : ℝ :=
  2 * (harmonic m : ℝ) +
    12 * ((harmonic (2 * m + 1) : ℝ) - 1 - (1 / 2 : ℝ) * (harmonic m : ℝ))

/-- Homogeneous basis solutions of the creative telescoping recurrence
(`eq:app_harm_ct_recur_sol`, `app_harm.tex` line 35). -/
theorem sigma_homogeneous_basis_recurrence (n : ℕ) :
    let h₀ : ℕ → ℝ := fun m ↦
      ((-1 : ℝ) ^ m * (2 : ℝ) ^ (4 * m) * ((m.factorial : ℝ) ^ 2)) /
        (((2 * m + 1).factorial : ℝ));
    let h₁ : ℕ → ℝ := fun m ↦
      h₀ m * (2 * (harmonic m : ℝ) +
        12 * ((harmonic (2 * m + 1) : ℝ) - 1 - (1 / 2 : ℝ) * (harmonic m : ℝ)));
    (64 * ((n : ℝ) + 1) ^ 2 * (8 * (n : ℝ) + 17) * h₁ n +
      8 * (32 * (n : ℝ) ^ 3 + 164 * (n : ℝ) ^ 2 + 270 * (n : ℝ) + 141) * h₁ (n + 1) +
      (8 * (n : ℝ) + 9) * (2 * (n : ℝ) + 5) ^ 2 * h₁ (n + 2) = 0) ∧
    sigmaHarmonicSum n = (-1) * h₀ n + 0 * h₁ n := by
  intro h₀ h₁
  have h1m (m : ℕ) : h₁ m = sigmaHomBasis0 m * sigmaFactor m := rfl
  have hf (m : ℕ) :
      sigmaFactor (m + 1) = sigmaFactor m + 2 / ((m : ℝ) + 1) + 12 / (2 * (m : ℝ) + 3) := by
    simp only [sigmaFactor, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, harmonic_succ]
    push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  refine ⟨?_, ?_⟩
  · simp only [h1m, show n + 2 = (n + 1) + 1 by omega, hf (n + 1), hf n,
      sigmaHomBasis0_step (n + 1), sigmaHomBasis0_step n]; push_cast
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity,
      show 2 * (n : ℝ) + 3 ≠ 0 by positivity, show 2 * (n : ℝ) + 5 ≠ 0 by positivity]; ring
  · rw [sigmaHarmonicSum, sum_alternating_harmonic_choose_sq n, pow_succ (-1 : ℝ) n]
    simp only [h₀]; ring

private theorem cexp_int_mul_pi (k : ℤ) :
    Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
      Complex.ofReal ((-1 : ℝ) ^ k.natAbs) := by
  have hsq : ((-1 : ℂ) ^ k.natAbs) * ((-1 : ℂ) ^ k.natAbs) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rcases Int.natAbs_eq k with hk | hk
  · rw [show (k : ℂ) = (k.natAbs : ℂ) by exact congrArg Int.cast hk,
      show Complex.I * (k.natAbs : ℂ) * Real.pi = (k.natAbs : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]; simp
  · rw [show (k : ℂ) = -(k.natAbs : ℂ) by exact_mod_cast (by simpa [neg_eq_iff_eq_neg] using hk),
      show Complex.I * -(k.natAbs : ℂ) * Real.pi = -((k.natAbs : ℂ) * (Real.pi * Complex.I)) by
        ring, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
      inv_eq_of_mul_eq_one_right hsq]; simp

/-- Closed-form evaluation of `(hwenoTraceSymbol (t + 3) t Real.pi).re` (`section_hermite.tex`,
lines 166–192). -/
theorem hwenoTraceSymbol_upwind_pi_re (t : ℕ) :
    (hwenoTraceSymbol (t + 3) t Real.pi).re =
      -((2 : ℝ) ^ (4 * t + 6) * (((t + 1).factorial : ℝ) ^ 2)) /
        (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) -
      (8 / ((t : ℝ) + 1)) *
        (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
        ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) := by
  rw [hwenoTraceSymbol_eq, Complex.sub_re, Complex.add_re]
  have h1 : (2 * ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * Real.pi)).re =
      -((2 : ℝ) ^ (4 * t + 6) * (((t + 1).factorial : ℝ) ^ 2)) /
        (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) := by
    simp_rw [cexp_int_mul_pi, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      Complex.ofReal_re, show ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k * (-1 : ℝ) ^ k.natAbs =
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k from
          Finset.sum_congr rfl fun k _ ↦ by ring,
      (sum_alternating_hwenoWeight_mul_harmonic_upwind t).1,
      show 4 * t + 6 = (4 * t + 5) + 1 by omega, pow_succ]; ring
  have h3 : (hvSymbolH (t + 3) t (t + 3) t 0 *
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
          (hwenoWeight (t + 3) t k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * Real.pi)).re = 0 := by
    simp_rw [cexp_int_mul_pi, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, show ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        hwenoWeight (t + 3) t k * (-1 : ℝ) ^ k.natAbs =
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k from
          Finset.sum_congr rfl fun k _ ↦ by ring,
      sum_alternating_hwenoWeight_upwind_eq_zero, Complex.ofReal_zero, mul_zero, Complex.zero_re]
  rw [h1, (hvSymbolH_upwind_pi_re t).1, h3, sub_zero]; ring

/-- **Theorem 4.1 (`thm:hermite_weno_instab`)**: For every `t : ℕ`, conservative HWENO on
`(t + 3, t)` satisfies `(hwenoTraceSymbol (t + 3) t Real.pi).re < 0` and `¬ IsHwenoStable`. -/
theorem thm_hermite_weno_instab (t : ℕ) :
    (hwenoTraceSymbol (t + 3) t Real.pi).re < 0 ∧ ¬ IsHwenoStable (t + 3) t := by
  have hpi := hwenoTraceSymbol_re_pi_neg t
  exact ⟨hpi, (not_isHwenoStable_of_re_trace_neg ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hpi).1⟩

/-- Explicit unstable Bloch eigenmode on every even periodic grid `N = 2 * M` (`M ≥ 1`). -/
theorem thm_hermite_weno_instab_even_grid (t M : ℕ) (hM : 1 ≤ M) :
    let N : ℕ := 2 * M; let h : ℝ := 1 / (N : ℝ)
    ∃ (μ : ℂ) (U₀ V₀ : ℂ),
      let u : ℤ → ℂ := fun j ↦ U₀ * Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ))
      let v : ℤ → ℂ := fun j ↦
        (Complex.I * (Real.pi : ℂ) / (h : ℂ)) * V₀ *
          Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ))
      μ.re < 0 ∧ 0 < (-(μ / (h : ℂ))).re ∧ (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
      (∀ j : ℤ, u (j + N) = u j ∧ v (j + N) = v j) ∧
      (∀ j : ℤ,
        -(hwenoFluxFComplex (t + 3) t u v h j - hwenoFluxFComplex (t + 3) t u v h (j - 1)) /
          (h : ℂ) = -(μ / (h : ℂ)) * u j ∧
        -(hwenoFluxHComplex (t + 3) t u v h j - hwenoFluxHComplex (t + 3) t u v h (j - 1)) /
          (h : ℂ) = -(μ / (h : ℂ)) * v j) := by
  intro N h
  have hθ_eq : 2 * Real.pi * (M : ℝ) / (N : ℝ) = Real.pi := by
    simp only [N]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  obtain ⟨μ, hchar, hμ_neg⟩ := (not_isHwenoStable_of_re_trace_neg
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ (hwenoTraceSymbol_re_pi_neg t)).2
  obtain ⟨U₀, V₀, _, hne, hper, heig⟩ := hwenoPeriodicBlochMode (by omega : 1 ≤ N) hM
    (by omega : M < N) (by rwa [hθ_eq])
  rw [hθ_eq] at hne hper heig
  refine ⟨μ, U₀, V₀, hμ_neg, ?_, hne, hper, heig⟩
  rw [Complex.neg_re, Complex.div_ofReal_re, ← neg_div]
  exact div_pos (neg_pos.mpr hμ_neg) (div_pos one_pos (Nat.cast_pos.mpr (by omega : 0 < N)))

/-- Counterexample to the exponent `-2` printed on `\binom{2l+2r}{l+r}` in `section_hermite.tex`,
line 122: for every nontrivial stencil `1 ≤ l + r`, the printed expressions
`\binom{2l+2r}{l+r}^{-2} \binom{l+r}{l+k}^2` sum to `\binom{2l+2r}{l+r}^{-1} ≠ 1`, violating the
partition-of-unity condition `\sum_{k=-l}^r c_k = 1` (`section_hermite.tex`, line 151). -/
theorem hwenoWeight_printed_exponent_ne_one {l r : ℕ} (hlr : 1 ≤ l + r) :
    ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ) ^ 2)⁻¹ *
        ((Nat.choose (l + r) (l + k).toNat : ℝ) ^ 2) ≠ 1 := by
  set C : ℝ := (Nat.choose (2 * l + 2 * r) (l + r) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega : l + r ≤ 2 * l + 2 * r))
  have hsum : ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
      (C ^ 2)⁻¹ * ((Nat.choose (l + r) (l + k).toNat : ℝ) ^ 2) = C⁻¹ := by
    have heq : ∀ k ∈ Finset.Icc (-(l : ℤ)) r,
        (C ^ 2)⁻¹ * ((Nat.choose (l + r) (l + k).toNat : ℝ) ^ 2) =
          C⁻¹ * hwenoWeight l r k := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h),
        ← show C = (Nat.choose (2 * l + 2 * r) (l + r) : ℝ) from rfl]
      field_simp [hC_pos.ne']
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, sum_hwenoWeight_eq_one, mul_one]
  rw [hsum]
  have hsub : ({-(l : ℤ), (r : ℤ)} : Finset ℤ) ⊆ Finset.Icc (-(l : ℤ)) r := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hwenoWeight_nonneg l r k
  rw [Finset.sum_pair (by omega : -(l : ℤ) ≠ (r : ℤ)), sum_hwenoWeight_eq_one] at hle
  have hl_val : hwenoWeight l r (-(l : ℤ)) = 1 / C := by
    rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, by omega⟩ h),
      show ((l : ℤ) + -(l : ℤ)).toNat = 0 by omega, Nat.choose_zero_right]
    simp [C]
  have hr_val : hwenoWeight l r (r : ℤ) = 1 / C := by
    rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, le_rfl⟩ h),
      show ((l : ℤ) + (r : ℤ)).toNat = l + r by omega, Nat.choose_self]
    simp [C]
  rw [hl_val, hr_val] at hle
  intro hinv
  have hC1 : C = 1 := inv_eq_one.mp hinv
  rw [hC1] at hle
  norm_num at hle

end Papers.arxiv_2505_05792
