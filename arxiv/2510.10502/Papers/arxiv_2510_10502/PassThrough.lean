module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.UpdateDowndate

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtraction-Free Bidiagonal Passing-Through Operations

This module formalizes Section 3's three subtraction-free bidiagonal passing-through recurrences
(`eq:pt1`, `eq:pt2`, `eq:pt3`) and Appendix A's (`secA1`) matrix factorization and support
preservation proofs for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_10502.PassThroughULOut`, `Papers.arxiv_2510_10502.passThroughUL`:
  upper-past-lower passing-through $U L = \bar{L} \bar{U}$, preserving `(1, 0)` slots where
  $x_i = 0$.
* `Papers.arxiv_2510_10502.PassThroughUDOut`, `Papers.arxiv_2510_10502.passThroughUD`:
  upper-past-diagonal passing-through $U D = \bar{D} \bar{U}$.
* `Papers.arxiv_2510_10502.PassThroughUUOut`, `Papers.arxiv_2510_10502.passThroughUU`,
  `Papers.arxiv_2510_10502.passThroughLL`: upper-past-upper and lower-past-lower passing-through
  $U_{a:m} U'_{a:m} = \bar{U}'_{a:m} \bar{U}_{a+1:m}$ and
  $L'_{a:n} L_{a:n} = \bar{L}_{a+1:n} \bar{L}'_{a:n}$.
* `Papers.arxiv_2510_10502.pt1_paper_tiebreak_not_mem_lowerFactor_range`: concrete `3 × 3`
  witness showing that testing $w_i = 0 \land y_i = 0$ instead of $w_i = 0 \land x_i = 0$ writes a
  zero diagonal entry outside the active interval of `BDRep.lowerFactor 2`, whereas `passThroughUL`
  preserves `BDRep.lowerFactor 2` and forwards the zero to `BDRep.diagFactor`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–455) and Appendix A (`\label{secA1}`,
  lines 1220–1272).

## Formalization Notes

* In `(\ref{pt1})` (line 430), when $w_i = z_i + x_i y_i = 0$ with $x_i = y_i = 0$ (e.g. at the
  final diagonal entry $i = n$, or outside the support $[k - 1, \min(n - 1, m + k - 1))$ of
  $L_k$), testing $w_i = 0 \land y_i = 0$ sets $\bar{x}'_i = 0$ at a diagonal position where
  `BDRep.lowerFactor k` is fixed to $1$ (`pt1_paper_tiebreak_not_mem_lowerFactor_range`). Testing
  $w_i = 0 \land x_i = 0$ in `passThroughUL` keeps $(\bar{x}'_i, x'_i) = (1, 0)$ whenever
  $x_i = 0$ and carries the zero in $\bar{y}'_i = 0$ to $D$.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section PassThroughUL

/-- Output element-pair arrays `(xBar, x, yBar, y)` of `passThroughUL`. -/
structure PassThroughULOut (R : Type*) where
  /-- Diagonal entries $\bar{x}'_i \in \{0, 1\}$ of the output lower bidiagonal factor. -/
  xBar : ℕ → R
  /-- Subdiagonal entries $x'_i$ of the output lower bidiagonal factor. -/
  x : ℕ → R
  /-- Diagonal entries $\bar{y}'_i$ of the output upper bidiagonal factor. -/
  yBar : ℕ → R
  /-- Superdiagonal entries $y'_i$ of the output upper bidiagonal factor. -/
  y : ℕ → R

/-- Auxiliary subtraction-free scalar recurrence $z_i$ for `passThroughUL`. -/
def passThroughULZ {R : Type*} [Field R] [DecidableEq R] (n : ℕ)
    (yBar y xBar x : ℕ → R) : ℕ → R
  | 0 => yBar 0 * xBar 0
  | i + 1 =>
    let zi := passThroughULZ n yBar y xBar x i
    let xi := if i + 1 < n then x i else 0; let yi := if i + 1 < n then y i else 0
    let yBarNext := if i + 1 < n then yBar (i + 1) else 1
    let xBarNext := if i + 1 < n then xBar (i + 1) else 1; let w := zi + xi * yi
    if w ≠ 0 then yBarNext * xBarNext * zi / w else yBarNext * xBarNext
/-- Subtraction-free upper-past-lower passing-through preserving `(1, 0)` lower slots. -/
def passThroughUL {R : Type*} [Field R] [DecidableEq R] (n : ℕ)
    (yBar y xBar x : ℕ → R) : PassThroughULOut R where
  xBar i := if i < n then
      let xi := if i + 1 < n then x i else 0
      let w := passThroughULZ n yBar y xBar x i + xi * (if i + 1 < n then y i else 0)
      if w ≠ 0 then 1 else if xi = 0 then 1 else 0 else 1
  x i := if i < n then
      let xi := if i + 1 < n then x i else 0
      let yBarNext := if i + 1 < n then yBar (i + 1) else 1
      let w := passThroughULZ n yBar y xBar x i + xi * (if i + 1 < n then y i else 0)
      if w ≠ 0 then yBarNext * xi / w else if xi = 0 then 0 else yBarNext * xi else 0
  yBar i := if i < n then
      let xi := if i + 1 < n then x i else 0
      let w := passThroughULZ n yBar y xBar x i + xi * (if i + 1 < n then y i else 0)
      if w ≠ 0 then w else if xi = 0 then 0 else 1 else 1
  y i := if i < n then
      let xi := if i + 1 < n then x i else 0; let yi := if i + 1 < n then y i else 0
      let xBarNext := if i + 1 < n then xBar (i + 1) else 1
      let w := passThroughULZ n yBar y xBar x i + xi * yi
      if w ≠ 0 then yi * xBarNext else if xi = 0 then yi * xBarNext else 0 else 0
/-- Support preservation of `passThroughUL` at any index `p` where `x` vanishes. -/
theorem passThroughUL_xBar_x_of_eq_zero {R : Type*} [Field R] [DecidableEq R] (n : ℕ)
    (yBar y xBar x : ℕ → R) {p : ℕ} (hx0 : p + 1 < n → x p = 0) :
    (passThroughUL n yBar y xBar x).xBar p = 1 ∧ (passThroughUL n yBar y xBar x).x p = 0 := by
  dsimp [passThroughUL]; by_cases hp : p < n
  · have hxi : (if p + 1 < n then x p else 0) = 0 := by split_ifs with h1; exacts [hx0 h1, rfl]
    simp [hp, hxi]
  · simp [hp]
/-- Nonnegativity of `passThroughULZ` under nonnegative bidiagonal inputs. -/
theorem passThroughULZ_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < n, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p)
    (hxBar : ∀ p < n, 0 ≤ xBar p) (hx : ∀ p, p + 1 < n → 0 ≤ x p) :
    ∀ i ≤ n, (0 < n → 0 ≤ passThroughULZ n yBar y xBar x i) := by
  intro i hin hn0; induction i with
  | zero => exact mul_nonneg (hyBar 0 hn0) (hxBar 0 hn0)
  | succ i ih =>
    let zi := passThroughULZ n yBar y xBar x i
    let xi := if i + 1 < n then x i else 0; let yi := if i + 1 < n then y i else 0
    let ybn := if i + 1 < n then yBar (i + 1) else 1
    let xbn := if i + 1 < n then xBar (i + 1) else 1
    have hzi : 0 ≤ zi := ih (by omega)
    have hxi : 0 ≤ xi := by dsimp [xi]; split_ifs with h1; exacts [hx i h1, le_rfl]
    have hyi : 0 ≤ yi := by dsimp [yi]; split_ifs with h1; exacts [hy i h1, le_rfl]
    have hybn : 0 ≤ ybn := by dsimp [ybn]; split_ifs with h1; exacts [hyBar _ h1, zero_le_one]
    have hxbn : 0 ≤ xbn := by dsimp [xbn]; split_ifs with h1; exacts [hxBar _ h1, zero_le_one]
    change 0 ≤ if zi + xi * yi ≠ 0 then ybn * xbn * zi / (zi + xi * yi) else ybn * xbn
    by_cases hw : zi + xi * yi = 0
    · simp [hw, mul_nonneg hybn hxbn]
    · simp [hw, div_nonneg (mul_nonneg (mul_nonneg hybn hxbn) hzi)
        (add_nonneg hzi (mul_nonneg hxi hyi))]
/-- Step-by-step nonnegativity, unit-normalization, and tridiagonal equations of `passThroughUL`. -/
theorem passThroughUL_step_eqns {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < n, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p)
    (hxBar : ∀ p < n, 0 ≤ xBar p) (hx : ∀ p, p + 1 < n → 0 ≤ x p) {i : ℕ} (hi : i < n) :
    let out := passThroughUL n yBar y xBar x; let zi := passThroughULZ n yBar y xBar x i
    let xi := if i + 1 < n then x i else 0; let yi := if i + 1 < n then y i else 0
    let yBarNext := if i + 1 < n then yBar (i + 1) else 1
    let xBarNext := if i + 1 < n then xBar (i + 1) else 1
    0 ≤ out.xBar i ∧ 0 ≤ out.x i ∧ 0 ≤ out.yBar i ∧ 0 ≤ out.y i ∧
      (out.xBar i = 0 ∨ out.xBar i = 1) ∧ out.xBar i * out.yBar i = zi + xi * yi ∧
      out.x i * out.yBar i = yBarNext * xi ∧ out.xBar i * out.y i = yi * xBarNext ∧
      passThroughULZ n yBar y xBar x (i + 1) + out.x i * out.y i = yBarNext * xBarNext := by
  intro out zi xi yi yBarNext xBarNext
  have hzi : 0 ≤ zi := passThroughULZ_nonneg n hyBar hy hxBar hx i hi.le (by omega)
  have hxi : 0 ≤ xi := by dsimp [xi]; split_ifs with h1; exacts [hx i h1, le_rfl]
  have hyi : 0 ≤ yi := by dsimp [yi]; split_ifs with h1; exacts [hy i h1, le_rfl]
  have hybn : 0 ≤ yBarNext := by
    dsimp [yBarNext]; split_ifs with h1; exacts [hyBar _ h1, zero_le_one]
  have hxbn : 0 ≤ xBarNext := by
    dsimp [xBarNext]; split_ifs with h1; exacts [hxBar _ h1, zero_le_one]
  have hw0 : 0 ≤ zi + xi * yi := add_nonneg hzi (mul_nonneg hxi hyi)
  have hz_succ : passThroughULZ n yBar y xBar x (i + 1) =
      if zi + xi * yi ≠ 0 then yBarNext * xBarNext * zi / (zi + xi * yi)
      else yBarNext * xBarNext := rfl
  have hxBar_eq : out.xBar i = if zi + xi * yi ≠ 0 then 1 else if xi = 0 then 1 else 0 := by
    dsimp [out, passThroughUL, zi, xi, yi]; exact ite_eq_left hi
  have hx_eq : out.x i = if zi + xi * yi ≠ 0 then yBarNext * xi / (zi + xi * yi)
      else if xi = 0 then 0 else yBarNext * xi := by
    dsimp [out, passThroughUL, zi, xi, yi, yBarNext]; exact ite_eq_left hi
  have hyBar_eq : out.yBar i = if zi + xi * yi ≠ 0 then zi + xi * yi
      else if xi = 0 then 0 else 1 := by
    dsimp [out, passThroughUL, zi, xi, yi]; exact ite_eq_left hi
  have hy_eq : out.y i = if zi + xi * yi ≠ 0 then yi * xBarNext
      else if xi = 0 then yi * xBarNext else 0 := by
    dsimp [out, passThroughUL, zi, xi, yi, xBarNext]; exact ite_eq_left hi
  rw [hxBar_eq, hx_eq, hyBar_eq, hy_eq, hz_succ]; by_cases hw : zi + xi * yi = 0
  · simp only [ne_eq, hw, not_true_eq_false, ↓reduceIte]
    have hmul0 : xi * yi = 0 := by linarith [mul_nonneg hxi hyi]
    by_cases hxi0 : xi = 0
    · simp [hxi0, zero_le_one, mul_nonneg hyi hxbn]
    · have hyi0 : yi = 0 := (mul_eq_zero.mp hmul0).resolve_left hxi0
      simp [hxi0, hyi0, zero_le_one, mul_nonneg hybn hxi]
  · simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
    refine ⟨zero_le_one, div_nonneg (mul_nonneg hybn hxi) hw0, hw0, mul_nonneg hyi hxbn,
      by simp, one_mul _, div_mul_cancel₀ _ hw, one_mul _, ?_⟩
    field_simp [hw]
/-- Nonnegativity and unit-normalization of all output entries of `passThroughUL`. -/
theorem passThroughUL_nonneg_and_unit {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < n, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p)
    (hxBar : ∀ p < n, 0 ≤ xBar p) (hx : ∀ p, p + 1 < n → 0 ≤ x p) :
    let out := passThroughUL n yBar y xBar x
    (∀ p, 0 ≤ out.xBar p) ∧ (∀ p, 0 ≤ out.x p) ∧ (∀ p, 0 ≤ out.yBar p) ∧ (∀ p, 0 ≤ out.y p) ∧
      (∀ p, out.xBar p = 0 ∨ out.xBar p = 1) := by
  intro out
  have hall : ∀ p, 0 ≤ out.xBar p ∧ 0 ≤ out.x p ∧ 0 ≤ out.yBar p ∧ 0 ≤ out.y p ∧
      (out.xBar p = 0 ∨ out.xBar p = 1) := fun p ↦ by
    by_cases hp : p < n
    · obtain ⟨h1, h2, h3, h4, h5, _⟩ := passThroughUL_step_eqns n hyBar hy hxBar hx hp
      exact ⟨h1, h2, h3, h4, h5⟩
    · dsimp [out, passThroughUL]; simp [hp, zero_le_one]
  exact ⟨fun p ↦ (hall p).1, fun p ↦ (hall p).2.1, fun p ↦ (hall p).2.2.1,
    fun p ↦ (hall p).2.2.2.1, fun p ↦ (hall p).2.2.2.2⟩
private theorem biupp_mul_bilow_entry {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (yBar y xBar x : ℕ → R) (r c : Fin n) : (biupp n 0 n yBar y * bilow n 0 n xBar x) r c =
      if (r : ℕ) = (c : ℕ) then yBar r * xBar r + (if (r : ℕ) + 1 < n then y r * x r else 0)
      else if (r : ℕ) = (c : ℕ) + 1 then yBar r * x c
      else if (c : ℕ) = (r : ℕ) + 1 then y r * xBar ((r : ℕ) + 1) else 0 := by
  rw [biupp_mul_apply]; have := r.2; have := c.2; by_cases h1 : (r : ℕ) + 1 < n
  · rw [dite_eq_left h1, ite_eq_left ⟨Nat.zero_le _, r.2⟩, ite_eq_left ⟨Nat.zero_le _, r.2⟩,
      bilow_zero_self_apply, bilow_zero_self_apply]; dsimp only
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left hrc, ite_eq_left hrc, ite_eq_left h1,
        ite_eq_right (show ¬ ((r : ℕ) + 1 = (c : ℕ)) by omega),
        ite_eq_left (show (r : ℕ) + 1 = (c : ℕ) + 1 by omega), hrc]
    · rw [ite_eq_right hrc, ite_eq_right hrc]; by_cases hsub : (r : ℕ) = (c : ℕ) + 1
      · rw [ite_eq_left hsub, ite_eq_left hsub,
          ite_eq_right (show ¬ ((r : ℕ) + 1 = (c : ℕ)) by omega),
          ite_eq_right (show ¬ ((r : ℕ) + 1 = (c : ℕ) + 1) by omega), mul_zero, add_zero]
      · rw [ite_eq_right hsub, ite_eq_right hsub, mul_zero, zero_add]
        by_cases hsup : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_left hsup.symm, ite_eq_left hsup]
        · rw [ite_eq_right (Ne.symm hsup),
            ite_eq_right (show ¬ ((r : ℕ) + 1 = (c : ℕ) + 1) by omega), mul_zero, ite_eq_right hsup]
  · rw [dite_eq_right h1, add_zero, ite_eq_left ⟨Nat.zero_le _, r.2⟩, bilow_zero_self_apply]
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left hrc, ite_eq_left hrc, ite_eq_right h1, add_zero]
    · rw [ite_eq_right hrc, ite_eq_right hrc]; by_cases hsub : (r : ℕ) = (c : ℕ) + 1
      · rw [ite_eq_left hsub, ite_eq_left hsub]
      · rw [ite_eq_right hsub, ite_eq_right hsub,
          ite_eq_right (show ¬ ((c : ℕ) = (r : ℕ) + 1) by omega), mul_zero]
private theorem bilow_mul_biupp_entry {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (xBar x yBar y : ℕ → R) (r c : Fin n) : (bilow n 0 n xBar x * biupp n 0 n yBar y) r c =
      if (r : ℕ) = (c : ℕ) then
        xBar r * yBar r + (if 0 < (r : ℕ) then x ((r : ℕ) - 1) * y ((r : ℕ) - 1) else 0)
      else if (r : ℕ) = (c : ℕ) + 1 then x c * yBar c
      else if (c : ℕ) = (r : ℕ) + 1 then xBar r * y r else 0 := by
  rw [bilow_mul_apply]; have := r.2; have := c.2; by_cases h0 : 0 < (r : ℕ)
  · rw [dite_eq_left h0, ite_eq_left ⟨Nat.zero_le _, r.2⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩,
      biupp_zero_self_apply, biupp_zero_self_apply]; dsimp only
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left hrc, ite_eq_left hrc, ite_eq_left h0,
        ite_eq_right (show ¬ ((r : ℕ) - 1 = (c : ℕ)) by omega),
        ite_eq_left (show (c : ℕ) = (r : ℕ) - 1 + 1 by omega)]
    · rw [ite_eq_right hrc, ite_eq_right hrc]; by_cases hsub : (r : ℕ) = (c : ℕ) + 1
      · rw [ite_eq_right (show ¬ ((c : ℕ) = (r : ℕ) + 1) by omega), mul_zero, zero_add,
          ite_eq_left (show (r : ℕ) - 1 = (c : ℕ) by omega), ite_eq_left hsub,
          show (r : ℕ) - 1 = (c : ℕ) by omega]
      · rw [ite_eq_right hsub]; by_cases hsup : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_left hsup, ite_eq_right (show ¬ ((r : ℕ) - 1 = (c : ℕ)) by omega),
            ite_eq_right (show ¬ ((c : ℕ) = (r : ℕ) - 1 + 1) by omega), mul_zero, add_zero,
            ite_eq_left hsup]
        · rw [ite_eq_right hsup, mul_zero, zero_add,
            ite_eq_right (show ¬ ((r : ℕ) - 1 = (c : ℕ)) by omega),
            ite_eq_right (show ¬ ((c : ℕ) = (r : ℕ) - 1 + 1) by omega), mul_zero, ite_eq_right hsup]
  · rw [dite_eq_right h0, add_zero, ite_eq_left ⟨Nat.zero_le _, r.2⟩, biupp_zero_self_apply]
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left hrc, ite_eq_left hrc, ite_eq_right h0, add_zero]
    · rw [ite_eq_right hrc, ite_eq_right hrc,
        ite_eq_right (show ¬ ((r : ℕ) = (c : ℕ) + 1) by omega)]
      by_cases hsup : (c : ℕ) = (r : ℕ) + 1 <;> simp [hsup]
/-- Upper-past-lower passing-through matrix factorization identity. -/
theorem passThroughUL_biupp_mul_bilow {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < n, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p)
    (hxBar : ∀ p < n, 0 ≤ xBar p) (hx : ∀ p, p + 1 < n → 0 ≤ x p) :
    let out := passThroughUL n yBar y xBar x
    biupp n 0 n yBar y * bilow n 0 n xBar x =
      bilow n 0 n out.xBar out.x * biupp n 0 n out.yBar out.y := by
  intro out; ext r c; rw [biupp_mul_bilow_entry, bilow_mul_biupp_entry]
  obtain ⟨_, _, _, _, _, hdiag, _, hsup, _⟩ := passThroughUL_step_eqns n hyBar hy hxBar hx r.2
  by_cases hrc : (r : ℕ) = (c : ℕ)
  · rw [ite_eq_left hrc, ite_eq_left hrc, hdiag]
    have hxy : (if (r : ℕ) + 1 < n then y r * x r else 0) =
        (if (r : ℕ) + 1 < n then x r else 0) * (if (r : ℕ) + 1 < n then y r else 0) := by
      by_cases h1 : (r : ℕ) + 1 < n <;> simp [h1, mul_comm]
    rw [hxy]; by_cases hr0 : 0 < (r : ℕ)
    · rw [ite_eq_left hr0]
      obtain ⟨_, _, _, _, _, _, _, _, hz_prev⟩ :=
        passThroughUL_step_eqns n hyBar hy hxBar hx (i := (r : ℕ) - 1) (by omega)
      rw [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega, ite_eq_left r.2, ite_eq_left r.2] at hz_prev
      linarith
    · rw [ite_eq_right hr0, add_zero, show (r : ℕ) = 0 by omega]; simp [passThroughULZ]
  · rw [ite_eq_right hrc, ite_eq_right hrc]; by_cases hsub : (r : ℕ) = (c : ℕ) + 1
    · rw [ite_eq_left hsub, ite_eq_left hsub]
      obtain ⟨_, _, _, _, _, _, hsub_c, _, _⟩ := passThroughUL_step_eqns n hyBar hy hxBar hx c.2
      have hc1 : (c : ℕ) + 1 < n := hsub ▸ r.2
      rw [ite_eq_left hc1, ite_eq_left hc1, ← hsub] at hsub_c; exact hsub_c.symm
    · rw [ite_eq_right hsub, ite_eq_right hsub]; by_cases hsup_rc : (c : ℕ) = (r : ℕ) + 1
      · have hr1 : (r : ℕ) + 1 < n := hsup_rc ▸ c.2
        rw [ite_eq_left hsup_rc, ite_eq_left hsup_rc]
        rw [ite_eq_left hr1, ite_eq_left hr1] at hsup; exact hsup.symm
      · rw [ite_eq_right hsup_rc, ite_eq_right hsup_rc]
/-- Support-preserving corollary of `passThroughUL` for a range-restricted lower factor. -/
theorem passThroughUL_bilow_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n a b : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < n, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p)
    (hxBar : ∀ p < n, 0 ≤ xBar p) (hx : ∀ p, p + 1 < n → 0 ≤ x p)
    (hid : ∀ p < n, (p < a ∨ b ≤ p) → xBar p = 1 ∧ (p + 1 < n → x p = 0)) :
    let out := passThroughUL n yBar y xBar x
    biupp n 0 n yBar y * bilow n a b xBar x =
      bilow n a b out.xBar out.x * biupp n 0 n out.yBar out.y := by
  intro out
  rw [← bilow_eq_bilow_of_outside_id n a b hid, passThroughUL_biupp_mul_bilow n hyBar hy hxBar hx,
    bilow_eq_bilow_of_outside_id n a b (fun p hp hout ↦ ?_)]
  obtain ⟨h1, h2⟩ := passThroughUL_xBar_x_of_eq_zero n yBar y xBar x (hid p hp hout).2
  exact ⟨h1, fun _ ↦ h2⟩
end PassThroughUL

section PassThroughUD
/-- Output `(dBar, yBar, y)` of `passThroughUD`. -/
structure PassThroughUDOut (n m : ℕ) (R : Type*) where
  /-- Diagonal entries $\bar{d}_i$ of the output rectangular diagonal matrix. -/
  dBar : Fin (min n m) → R
  /-- Diagonal entries $\bar{y}'_p \in \{0, 1\}$ of the output upper bidiagonal factor. -/
  yBar : ℕ → R
  /-- Superdiagonal entries $y'_p$ of the output upper bidiagonal factor. -/
  y : ℕ → R
/-- Subtraction-free upper-past-diagonal passing-through. -/
def passThroughUD {R : Type*} [Field R] [DecidableEq R] (n m : ℕ)
    (yBar y : ℕ → R) (d : Fin (min n m) → R) : PassThroughUDOut n m R where
  dBar i := if (i : ℕ) + 1 = m then d i * yBar i else if d i * yBar i ≠ 0 then d i * yBar i else 1
  yBar p := if hp : p < min n m then
      if p + 1 = m then 1 else if d ⟨p, hp⟩ * yBar p ≠ 0 then 1 else 0 else 1
  y p := if hp : p < min n m then if p + 1 = m then 0 else
      let yi := if p + 1 < n then y p else 0
      let dNext := if h1 : p + 1 < min n m then d ⟨p + 1, h1⟩ else 0
      if d ⟨p, hp⟩ * yBar p ≠ 0 then dNext * yi / (d ⟨p, hp⟩ * yBar p) else dNext * yi else 0
/-- Unit-normalization and `[0, min (m - 1) n)` tail support of `passThroughUD`. -/
theorem passThroughUD_unit_and_tail {R : Type*} [Field R] [DecidableEq R] (n m : ℕ)
    (yBar y : ℕ → R) (d : Fin (min n m) → R) :
    let out := passThroughUD n m yBar y d
    (∀ p, out.yBar p = 0 ∨ out.yBar p = 1) ∧
      (∀ p, min (m - 1) n ≤ p → out.yBar p = 1 ∧ out.y p = 0) := by
  intro out; refine ⟨fun p ↦ by dsimp [out, passThroughUD]; split_ifs <;> simp, fun p hp ↦ ?_⟩
  dsimp [out, passThroughUD]
  by_cases hlt : p < min n m <;> [simp [hlt, show p + 1 = m by omega]; simp [hlt]]
/-- Nonnegativity preservation of `passThroughUD`. -/
theorem passThroughUD_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n m : ℕ) {yBar y : ℕ → R} {d : Fin (min n m) → R}
    (hyBar : ∀ p < min n m, 0 ≤ yBar p) (hy : ∀ p, p + 1 < n → 0 ≤ y p) (hd : ∀ i, 0 ≤ d i) :
    let out := passThroughUD n m yBar y d
    (∀ i, 0 ≤ out.dBar i) ∧ (∀ p, 0 ≤ out.yBar p) ∧ (∀ p, 0 ≤ out.y p) := by
  intro out; refine ⟨fun i ↦ ?_,
    fun p ↦ by dsimp [out, passThroughUD]; split_ifs <;> simp [zero_le_one], fun p ↦ ?_⟩
  · dsimp [out, passThroughUD]; have hprod := mul_nonneg (hd i) (hyBar i i.2)
    by_cases hm1 : (i : ℕ) + 1 = m
    · rw [ite_eq_left hm1]; exact hprod
    · rw [ite_eq_right hm1]; by_cases h0 : d i * yBar i = 0 <;> simp [h0, hprod, zero_le_one]
  · dsimp [out, passThroughUD]; by_cases hp : p < min n m
    · rw [dite_eq_left hp]; by_cases hm1 : p + 1 = m
      · rw [ite_eq_left hm1]
      · rw [ite_eq_right hm1]; let yi := if p + 1 < n then y p else 0
        let dn := if h1 : p + 1 < min n m then d ⟨p + 1, h1⟩ else 0
        have hyi : 0 ≤ yi := by dsimp [yi]; split_ifs with h1; exacts [hy p h1, le_rfl]
        have hdn : 0 ≤ dn := by dsimp [dn]; split_ifs with h1; exacts [hd _, le_rfl]
        change 0 ≤ if d ⟨p, hp⟩ * yBar p ≠ 0 then dn * yi / (d ⟨p, hp⟩ * yBar p) else dn * yi
        by_cases h0 : d ⟨p, hp⟩ * yBar p = 0 <;>
          [simp [h0, mul_nonneg hdn hyi];
            simp [h0, div_nonneg (mul_nonneg hdn hyi) (mul_nonneg (hd _) (hyBar p hp))]]
    · rw [dite_eq_right hp]
/-- Upper-past-diagonal passing-through matrix factorization identity. -/
theorem passThroughUD_biupp_mul_rectDiagMatrix {R : Type*} [Field R] [DecidableEq R] (n m : ℕ)
    (yBar y : ℕ → R) (d : Fin (min n m) → R) :
    let out := passThroughUD n m yBar y d
    biupp n 0 n yBar y * Matrix.rectDiagMatrix (m := n) (n := m) d =
      Matrix.rectDiagMatrix (m := n) (n := m) out.dBar *
        biupp m 0 (min (m - 1) n) out.yBar out.y := by
  intro out; have htail := (passThroughUD_unit_and_tail n m yBar y d).2
  rw [← biupp_eq_biupp_of_tail_id m (show min (m - 1) n ≤ m by omega)
    (fun p hp _ _ ↦ ⟨(htail p hp).1, fun _ ↦ (htail p hp).2⟩)]
  ext r c; rw [biupp_mul_apply, ite_eq_left ⟨Nat.zero_le _, r.2⟩, rectDiagMatrix_mul_apply]
  by_cases hrm : (r : ℕ) < m
  · rw [dite_eq_left hrm, biupp_zero_self_apply]; dsimp only
    have hr_min : (r : ℕ) < min n m := Nat.lt_min.mpr ⟨r.2, hrm⟩
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · have hL2 : (if h : (r : ℕ) + 1 < n then
          (if 0 ≤ (r : ℕ) ∧ (r : ℕ) < n then y r else 0) *
            Matrix.rectDiagMatrix (m := n) (n := m) d ⟨(r : ℕ) + 1, h⟩ c else 0) = 0 := by
        by_cases h1 : (r : ℕ) + 1 < n
        · rw [dite_eq_left h1, Matrix.rectDiagMatrix_apply,
            dite_eq_right (by dsimp; omega), mul_zero]
        · exact dite_eq_right h1
      rw [hL2, add_zero, Matrix.rectDiagMatrix_apply, dite_eq_left hrc, ite_eq_left hrc]
      dsimp [out, passThroughUD]; rw [dite_eq_left hr_min]; by_cases hrm1 : (r : ℕ) + 1 = m
      · rw [ite_eq_left hrm1, ite_eq_left hrm1, mul_one, mul_comm]
      · rw [ite_eq_right hrm1, ite_eq_right hrm1]; by_cases hdy : d ⟨r, hr_min⟩ * yBar r = 0
        · simp only [hdy, not_true_eq_false, ↓reduceIte, mul_zero]; exact hdy.symm ▸ mul_comm ..
        · simp only [hdy, not_false_eq_true, ↓reduceIte, mul_one]; exact mul_comm ..
    · rw [Matrix.rectDiagMatrix_apply, dite_eq_right hrc, mul_zero, zero_add, ite_eq_right hrc]
      by_cases hs : (c : ℕ) = (r : ℕ) + 1
      · have hrm1 : (r : ℕ) + 1 ≠ m := by have := c.2; omega
        rw [ite_eq_left hs]; dsimp [out, passThroughUD]
        rw [dite_eq_left hr_min, ite_eq_right hrm1, ite_eq_right hrm1]
        let prod_rhs := (if h1 : (r : ℕ) + 1 < min n m then d ⟨(r : ℕ) + 1, h1⟩ else 0) *
          (if (r : ℕ) + 1 < n then y r else 0)
        have hd_prod : (if d ⟨r, hr_min⟩ * yBar r ≠ 0 then d ⟨r, hr_min⟩ * yBar r else 1) *
            (if d ⟨r, hr_min⟩ * yBar r ≠ 0 then prod_rhs / (d ⟨r, hr_min⟩ * yBar r)
             else prod_rhs) = prod_rhs := by
          by_cases hdy : d ⟨r, hr_min⟩ * yBar r = 0 <;> [simp [hdy]; simp [hdy, mul_div_cancel₀]]
        change _ = (if d ⟨r, hr_min⟩ * yBar r ≠ 0 then d ⟨r, hr_min⟩ * yBar r else 1) *
          (if d ⟨r, hr_min⟩ * yBar r ≠ 0 then prod_rhs / (d ⟨r, hr_min⟩ * yBar r) else prod_rhs)
        rw [hd_prod]; dsimp [prod_rhs]; by_cases hr1 : (r : ℕ) + 1 < n
        · have hr1_min : (r : ℕ) + 1 < min n m := Nat.lt_min.mpr ⟨hr1, hs ▸ c.2⟩
          rw [dite_eq_left hr1, ite_eq_left ⟨Nat.zero_le _, r.2⟩, dite_eq_left hs.symm,
            dite_eq_left hr1_min, ite_eq_left hr1, mul_comm]
        · rw [dite_eq_right hr1, dite_eq_right (fun h ↦ hr1 (Nat.lt_min.mp h).1), zero_mul]
      · rw [ite_eq_right hs, mul_zero]; by_cases hr1 : (r : ℕ) + 1 < n
        · rw [dite_eq_left hr1, Matrix.rectDiagMatrix_apply,
            dite_eq_right (by dsimp; omega), mul_zero]
        · exact dite_eq_right hr1
  · rw [dite_eq_right hrm, Matrix.rectDiagMatrix_apply,
      dite_eq_right (by have := c.2; omega), mul_zero, zero_add]
    by_cases hr1 : (r : ℕ) + 1 < n
    · rw [dite_eq_left hr1, Matrix.rectDiagMatrix_apply,
        dite_eq_right (by have := c.2; dsimp; omega), mul_zero]
    · exact dite_eq_right hr1
end PassThroughUD

section PassThroughUU

/-- Output element-pair arrays `(xBar, x, yBar, y)` of `passThroughUU` and `passThroughLL`. -/
structure PassThroughUUOut (R : Type*) where
  /-- Diagonal entries $\bar{x}'_p$ of the outer output bidiagonal factor. -/
  xBar : ℕ → R
  /-- Off-diagonal entries $x'_p$ of the outer output bidiagonal factor. -/
  x : ℕ → R
  /-- Diagonal entries $\bar{y}'_p \in \{0, 1\}$ of the shifted inner output bidiagonal factor. -/
  yBar : ℕ → R
  /-- Off-diagonal entries $y'_p$ of the shifted inner output bidiagonal factor. -/
  y : ℕ → R

/-- Auxiliary subtraction-free scalar recurrence $z_{a + k}$ for `passThroughUU`. -/
def passThroughUUZ {R : Type*} [Field R] [DecidableEq R] (m a : ℕ)
    (yBar y xBar x : ℕ → R) : ℕ → R
  | 0 => yBar a * (if a + 1 < m then x a else 0)
  | k + 1 =>
    let i := a + k; let zi := passThroughUUZ m a yBar y xBar x k
    let xi1 := if i + 2 < m then x (i + 1) else 0; let w := zi + xBar (i + 1) * y i
    if w ≠ 0 then xi1 * yBar (i + 1) * zi / w else xi1 * yBar (i + 1)

/-- Subtraction-free upper-past-upper passing-through starting at index `a`. -/
def passThroughUU {R : Type*} [Field R] [DecidableEq R] (m a : ℕ)
    (yBar y xBar x : ℕ → R) : PassThroughUUOut R where
  xBar p := if a ≤ p ∧ p < m then if p = a then xBar a * yBar a else
      let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
      if w ≠ 0 then xBar p * yBar p else if y (p - 1) ≠ 0 then 0 else xBar p * yBar p else 1
  x p := if a ≤ p ∧ p + 1 < m then
      let w := passThroughUUZ m a yBar y xBar x (p - a) + xBar (p + 1) * y p
      if w ≠ 0 then w else if y p ≠ 0 then 1 else 0 else 0
  yBar p := if a + 1 ≤ p ∧ p < m then
      let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
      if w ≠ 0 then 1 else if y (p - 1) ≠ 0 then 0 else 1 else 1
  y p := if a + 1 ≤ p ∧ p + 1 < m then
      let w := passThroughUUZ m a yBar y xBar x (p - 1 - a) + xBar p * y (p - 1)
      if w ≠ 0 then x p * y (p - 1) / w else if y (p - 1) ≠ 0 then x p * y (p - 1) else 0 else 0

/-- Nonnegativity of `passThroughUUZ` under nonnegative bidiagonal inputs. -/
theorem passThroughUUZ_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p) :
    ∀ k, a + k < m → 0 ≤ passThroughUUZ m a yBar y xBar x k := by
  intro k hkm; induction k with
  | zero =>
    dsimp [passThroughUUZ]; refine mul_nonneg (hyBar a le_rfl (by omega)) ?_
    split_ifs with h1; exacts [hx a le_rfl h1, le_rfl]
  | succ k ih =>
    let zk := passThroughUUZ m a yBar y xBar x k
    let xi1 := if a + k + 2 < m then x (a + k + 1) else 0
    have hzk : 0 ≤ zk := ih (by omega)
    have hxi1 : 0 ≤ xi1 := by dsimp [xi1]; split_ifs with h2; exacts [hx _ (by omega) h2, le_rfl]
    have hyb1 := hyBar (a + k + 1) (by omega) hkm; have hxb1 := hxBar (a + k + 1) (by omega) hkm
    have hyk := hy (a + k) (by omega) hkm
    change 0 ≤ if zk + xBar (a + k + 1) * y (a + k) ≠ 0 then
      xi1 * yBar (a + k + 1) * zk / (zk + xBar (a + k + 1) * y (a + k)) else xi1 * yBar (a + k + 1)
    by_cases hw : zk + xBar (a + k + 1) * y (a + k) = 0
    · simp [hw, mul_nonneg hxi1 hyb1]
    · simp [hw, div_nonneg (mul_nonneg (mul_nonneg hxi1 hyb1) hzk)
        (add_nonneg hzk (mul_nonneg hxb1 hyk))]

/-- Step-by-step recurrence equations of `passThroughUU`. -/
theorem passThroughUU_step_eqns {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p)
    {i : ℕ} (hai : a ≤ i) (him : i + 1 < m) :
    let out := passThroughUU m a yBar y xBar x; let zi := passThroughUUZ m a yBar y xBar x (i - a)
    out.yBar (i + 1) * out.x i = zi + xBar (i + 1) * y i ∧
      out.xBar (i + 1) * out.yBar (i + 1) = yBar (i + 1) * xBar (i + 1) ∧
      (i + 2 < m → out.x i * out.y (i + 1) = y i * x (i + 1)) ∧
      (i + 2 < m → passThroughUUZ m a yBar y xBar x (i - a + 1) +
        out.xBar (i + 1) * out.y (i + 1) = yBar (i + 1) * x (i + 1)) := by
  intro out zi; have hik : a + (i - a) = i := by omega
  have hzi := passThroughUUZ_nonneg m a hyBar hy hxBar hx (i - a) (by omega)
  have hxb1 := hxBar (i + 1) (by omega) him; have hyi := hy i hai him
  have hy1_eq : ∀ hi2 : i + 2 < m, out.y (i + 1) =
      if zi + xBar (i + 1) * y i ≠ 0 then x (i + 1) * y i / (zi + xBar (i + 1) * y i)
      else if y i ≠ 0 then x (i + 1) * y i else 0 := fun hi2 ↦ by
    dsimp [out, passThroughUU, zi]; simp [show a + 1 ≤ i + 1 by omega, hi2]
  have hz_succ : ∀ hi2 : i + 2 < m, passThroughUUZ m a yBar y xBar x (i - a + 1) =
      if zi + xBar (i + 1) * y i ≠ 0 then x (i + 1) * yBar (i + 1) * zi / (zi + xBar (i + 1) * y i)
      else x (i + 1) * yBar (i + 1) := fun hi2 ↦ by dsimp [passThroughUUZ, zi]; simp [hik, hi2]
  have hxBar1 : out.xBar (i + 1) = if zi + xBar (i + 1) * y i ≠ 0 then xBar (i + 1) * yBar (i + 1)
      else if y i ≠ 0 then 0 else xBar (i + 1) * yBar (i + 1) := by
    dsimp [out, passThroughUU, zi]; simp [show a ≤ i + 1 by omega, him, show i + 1 ≠ a by omega]
  have hx_i : out.x i = if zi + xBar (i + 1) * y i ≠ 0 then zi + xBar (i + 1) * y i
      else if y i ≠ 0 then 1 else 0 := by
    dsimp [out, passThroughUU, zi]; exact ite_eq_left ⟨hai, him⟩
  have hyBar1 : out.yBar (i + 1) = if zi + xBar (i + 1) * y i ≠ 0 then 1
      else if y i ≠ 0 then 0 else 1 := by
    dsimp [out, passThroughUU, zi]; simp [show a + 1 ≤ i + 1 by omega, him]
  rw [hxBar1, hx_i, hyBar1]; by_cases hw : zi + xBar (i + 1) * y i = 0
  · simp only [ne_eq, hw, not_true_eq_false, ↓reduceIte]
    have hmul0 : xBar (i + 1) * y i = 0 := by linarith [mul_nonneg hxb1 hyi]
    by_cases hy0 : y i = 0
    · have hzi0 : zi = 0 := by simpa [hy0] using hw
      refine ⟨by simp [hy0], by simp [hy0, mul_comm],
        fun hi2 ↦ by rw [hy1_eq hi2]; simp [hy0, hzi0],
        fun hi2 ↦ by rw [hz_succ hi2, hy1_eq hi2]; simp [hy0, hzi0, mul_comm]⟩
    · have hxb_zero : xBar (i + 1) = 0 := (mul_eq_zero.mp hmul0).resolve_right hy0
      have hzi0 : zi = 0 := by simpa [hxb_zero] using hw
      refine ⟨by simp [hy0], by simp [hy0, hxb_zero],
        fun hi2 ↦ by rw [hy1_eq hi2]; simp [hy0, hxb_zero, hzi0, mul_comm],
        fun hi2 ↦ by rw [hz_succ hi2, hy1_eq hi2]; simp [hy0, hxb_zero, hzi0, mul_comm]⟩
  · simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
    refine ⟨one_mul _, by ring, fun hi2 ↦ ?_, fun hi2 ↦ ?_⟩
    · rw [hy1_eq hi2]; simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
      rw [mul_div_cancel₀ _ hw, mul_comm]
    · rw [hz_succ hi2, hy1_eq hi2]; simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
      field_simp [hw]
/-- Nonnegativity and unit-normalization of all output entries of `passThroughUU`. -/
theorem passThroughUU_nonneg_and_unit {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p) :
    let out := passThroughUU m a yBar y xBar x
    (∀ p, 0 ≤ out.xBar p) ∧ (∀ p, 0 ≤ out.x p) ∧ (∀ p, 0 ≤ out.yBar p) ∧ (∀ p, 0 ≤ out.y p) ∧
      (∀ p, out.yBar p = 0 ∨ out.yBar p = 1) := by
  intro out; let z := passThroughUUZ m a yBar y xBar x; refine ⟨fun p ↦ ?_, fun p ↦ ?_,
    fun p ↦ by dsimp [out, passThroughUU]; split_ifs <;> simp [zero_le_one], fun p ↦ ?_,
    fun p ↦ by dsimp [out, passThroughUU]; split_ifs <;> simp⟩
  · dsimp [out, passThroughUU]; by_cases h1 : a ≤ p ∧ p < m
    · rw [ite_eq_left h1]; have hprod := mul_nonneg (hxBar p h1.1 h1.2) (hyBar p h1.1 h1.2)
      by_cases hpa : p = a <;> [rw [ite_eq_left hpa]; rw [ite_eq_right hpa]]
      · subst hpa; exact hprod
      · split_ifs; exacts [hprod, le_rfl, hprod]
    · rw [ite_eq_right h1]; exact zero_le_one
  · dsimp [out, passThroughUU]; by_cases h1 : a ≤ p ∧ p + 1 < m
    · rw [ite_eq_left h1]; let w := z (p - a) + xBar (p + 1) * y p
      have hw0 : 0 ≤ w := add_nonneg (passThroughUUZ_nonneg m a hyBar hy hxBar hx (p - a)
        (by omega)) (mul_nonneg (hxBar (p + 1) (by omega) h1.2) (hy p h1.1 h1.2))
      change 0 ≤ if w ≠ 0 then w else if y p ≠ 0 then 1 else 0
      by_cases hw : w = 0 <;> [by_cases hy0 : y p = 0 <;> simp [hw, hy0, zero_le_one];
        simp [hw, hw0]]
    · rw [ite_eq_right h1]
  · dsimp [out, passThroughUU]; by_cases h1 : a + 1 ≤ p ∧ p + 1 < m
    · rw [ite_eq_left h1]; let w := z (p - 1 - a) + xBar p * y (p - 1)
      have hw0 : 0 ≤ w := add_nonneg (passThroughUUZ_nonneg m a hyBar hy hxBar hx (p - 1 - a)
        (by omega)) (mul_nonneg (hxBar p (by omega) (by omega)) (hy (p - 1) (by omega) (by omega)))
      have hnum := mul_nonneg (hx p (by omega) h1.2) (hy (p - 1) (by omega) (by omega))
      change 0 ≤ if w ≠ 0 then x p * y (p - 1) / w else if y (p - 1) ≠ 0 then x p * y (p - 1) else 0
      by_cases hw : w = 0 <;> [by_cases hy0 : y (p - 1) = 0 <;> simp [hw, hy0, hnum];
        simp [hw, div_nonneg hnum hw0]]
    · rw [ite_eq_right h1]
private theorem biupp_mul_biupp_entry {m : ℕ} (a₁ a₂ : ℕ) {R : Type*} [NonAssocSemiring R]
    (uBar u vBar v : ℕ → R) (r c : Fin m) :
    (biupp m a₁ m uBar u * biupp m a₂ m vBar v) r c =
      if (r : ℕ) = (c : ℕ) then
        (if a₁ ≤ (r : ℕ) then uBar r else 1) * (if a₂ ≤ (r : ℕ) then vBar r else 1)
      else if (c : ℕ) = (r : ℕ) + 1 then
        (if a₁ ≤ (r : ℕ) then uBar r else 1) * (if a₂ ≤ (r : ℕ) then v r else 0) +
          (if a₁ ≤ (r : ℕ) then u r else 0) * (if a₂ ≤ (r : ℕ) + 1 then vBar ((r : ℕ) + 1) else 1)
      else if (c : ℕ) = (r : ℕ) + 2 then
        (if a₁ ≤ (r : ℕ) then u r else 0) * (if a₂ ≤ (r : ℕ) + 1 then v ((r : ℕ) + 1) else 0)
      else 0 := by
  rw [biupp_mul_apply, biupp_apply]; have := r.2; have := c.2; by_cases hr1 : (r : ℕ) + 1 < m
  · rw [dite_eq_left hr1, biupp_apply]; dsimp only
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · rw [dite_eq_right hr1]; split_ifs <;> first | (exfalso; omega) | simp

/-- Upper-past-upper passing-through matrix factorization identity starting at index `a`. -/
theorem passThroughUU_biupp_mul_biupp {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p) :
    let out := passThroughUU m a yBar y xBar x
    biupp m a m yBar y * biupp m a m xBar x =
      biupp m a m out.xBar out.x * biupp m (a + 1) m out.yBar out.y := by
  intro out; ext r c; rw [biupp_mul_biupp_entry, biupp_mul_biupp_entry]
  by_cases har : a ≤ (r : ℕ)
  · simp only [har, show a ≤ (r : ℕ) + 1 by omega, show a + 1 ≤ (r : ℕ) + 1 by omega, ↓reduceIte]
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left hrc, ite_eq_left hrc]; rcases eq_or_lt_of_le har with ha_eq | ha_lt
      · rw [ite_eq_right (show ¬ (a + 1 ≤ (r : ℕ)) by omega), mul_one]; dsimp [out, passThroughUU]
        rw [ite_eq_left ⟨har, r.2⟩, ite_eq_left ha_eq.symm, ← ha_eq, mul_comm]
      · rw [ite_eq_left (show a + 1 ≤ (r : ℕ) by omega)]
        obtain ⟨_, hdiag, _, _⟩ :=
          passThroughUU_step_eqns m a hyBar hy hxBar hx (i := (r : ℕ) - 1) (by omega) (by omega)
        simpa [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega] using hdiag.symm
    · rw [ite_eq_right hrc, ite_eq_right hrc]; by_cases hs1 : (c : ℕ) = (r : ℕ) + 1
      · have hr1 : (r : ℕ) + 1 < m := hs1 ▸ c.2
        rw [ite_eq_left hs1, ite_eq_left hs1]
        obtain ⟨hw_eq, _, _, _⟩ := passThroughUU_step_eqns m a hyBar hy hxBar hx har hr1
        rcases eq_or_lt_of_le har with ha_eq | ha_lt
        · rw [ite_eq_right (show ¬ (a + 1 ≤ (r : ℕ)) by omega), mul_zero, zero_add,
            mul_comm (out.x r), hw_eq, ← ha_eq]; simp [passThroughUUZ, ha_eq ▸ hr1]; ring
        · rw [ite_eq_left (show a + 1 ≤ (r : ℕ) by omega), mul_comm (out.x r), hw_eq]
          obtain ⟨_, _, _, hz_prev⟩ :=
            passThroughUU_step_eqns m a hyBar hy hxBar hx (i := (r : ℕ) - 1) (by omega) (by omega)
          have hz' := hz_prev (by omega)
          rw [show (r : ℕ) - 1 + 1 = (r : ℕ) by omega,
            show (r : ℕ) - 1 - a + 1 = (r : ℕ) - a by omega] at hz'
          linarith [mul_comm (xBar ((r : ℕ) + 1)) (y r)]
      · rw [ite_eq_right hs1, ite_eq_right hs1]; by_cases hs2 : (c : ℕ) = (r : ℕ) + 2
        · have hr2 : (r : ℕ) + 2 < m := hs2 ▸ c.2; rw [ite_eq_left hs2, ite_eq_left hs2]
          exact ((passThroughUU_step_eqns m a hyBar hy hxBar hx har (by omega)).2.2.1 hr2).symm
        · rw [ite_eq_right hs2, ite_eq_right hs2]
  · simp [har, show ¬ (a + 1 ≤ (r : ℕ)) by omega]
/-- Specialization of `passThroughUU_biupp_mul_biupp` to `a = 0`. -/
theorem passThroughUU_zero_biupp_mul_biupp {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (m : ℕ) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p < m, 0 ≤ yBar p) (hy : ∀ p, p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p < m, 0 ≤ xBar p) (hx : ∀ p, p + 1 < m → 0 ≤ x p) :
    let out := passThroughUU m 0 yBar y xBar x
    biupp m 0 m yBar y * biupp m 0 m xBar x =
      biupp m 0 m out.xBar out.x * biupp m 1 m out.yBar out.y :=
  passThroughUU_biupp_mul_biupp m 0 (fun p _ ↦ hyBar p) (fun p _ ↦ hy p)
    (fun p _ ↦ hxBar p) (fun p _ ↦ hx p)

/-- Tail `(1, 0)` support preservation on `[b, m)` for `passThroughUU`. -/
theorem passThroughUU_tail_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a b : ℕ) (hab : a ≤ b) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p)
    (hy_tail : ∀ p, b ≤ p → p < m → yBar p = 1 ∧ (p + 1 < m → y p = 0))
    (hx_tail : ∀ p, b ≤ p → p < m → xBar p = 1 ∧ (p + 1 < m → x p = 0)) :
    let out := passThroughUU m a yBar y xBar x
    (∀ p, b ≤ p → out.xBar p = 1 ∧ out.x p = 0) ∧
      (∀ p, b ≤ p → out.yBar p = 1 ∧ out.y p = 0) := by
  intro out
  have hz_zero : ∀ d, a + (b - a + d) < m → passThroughUUZ m a yBar y xBar x (b - a + d) = 0 := by
    intro d hdm; induction d with
    | zero =>
      rw [Nat.add_zero]; rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [Nat.sub_self]; dsimp [passThroughUUZ]; rw [(hy_tail a le_rfl (by omega)).1, one_mul]
        split_ifs with h1; exacts [(hx_tail a le_rfl (by omega)).2 h1, rfl]
      · obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
        rw [hk]; dsimp [passThroughUUZ]
        have hxi1 : (if a + k + 2 < m then x (a + k + 1) else 0) = 0 := by
          split_ifs with h2; exacts [(hx_tail (a + k + 1) (by omega) (by omega)).2 h2, rfl]
        simp [hxi1]
    | succ d _ =>
      rw [← Nat.add_assoc]; dsimp [passThroughUUZ]
      have hxi1 : (if a + (b - a + d) + 2 < m then x (a + (b - a + d) + 1) else 0) = 0 := by
        split_ifs with h2; exacts [(hx_tail _ (by omega) (by omega)).2 h2, rfl]
      simp [hxi1]
  have hw_one : ∀ p, a < p → p < m →
      (if passThroughUUZ m a yBar y xBar x (p - 1 - a) + y (p - 1) ≠ 0 then (1 : R)
       else if y (p - 1) ≠ 0 then 0 else 1) = 1 := fun p _ _ ↦ by
    have hzp := passThroughUUZ_nonneg m a hyBar hy hxBar hx (p - 1 - a) (by omega)
    have hyp1 := hy (p - 1) (by omega) (by omega)
    by_cases hw : passThroughUUZ m a yBar y xBar x (p - 1 - a) + y (p - 1) = 0 <;>
      [simp [show y (p - 1) = 0 by linarith]; simp [hw]]
  have hall : ∀ p, b ≤ p → (out.xBar p = 1 ∧ out.x p = 0) ∧ (out.yBar p = 1 ∧ out.y p = 0) := by
    intro p hbp; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [out, passThroughUU]; by_cases hpm : a ≤ p ∧ p < m
      · rw [ite_eq_left hpm]; by_cases hpa : p = a
        · subst hpa; rw [ite_eq_left rfl, (hx_tail p hbp hpm.2).1, (hy_tail p hbp hpm.2).1, mul_one]
        · rw [ite_eq_right hpa, (hx_tail p hbp hpm.2).1, (hy_tail p hbp hpm.2).1]
          simp only [one_mul]; exact hw_one p (by omega) hpm.2
      · exact ite_eq_right hpm
    · dsimp [out, passThroughUU]; by_cases hpm : a ≤ p ∧ p + 1 < m
      · rw [ite_eq_left hpm]
        have hzp0 : passThroughUUZ m a yBar y xBar x (p - a) = 0 := by
          simpa [show b - a + (p - b) = p - a by omega] using hz_zero (p - b) (by omega)
        simp [hzp0, (hy_tail p hbp (by omega)).2 hpm.2]
      · exact ite_eq_right hpm
    · dsimp [out, passThroughUU]; by_cases hpm : a + 1 ≤ p ∧ p < m
      · rw [ite_eq_left hpm, (hx_tail p hbp hpm.2).1, one_mul]; exact hw_one p (by omega) hpm.2
      · exact ite_eq_right hpm
    · dsimp [out, passThroughUU]; by_cases hpm : a + 1 ≤ p ∧ p + 1 < m
      · rw [ite_eq_left hpm, (hx_tail p hbp (by omega)).2 hpm.2, zero_mul, zero_div]
        split_ifs <;> rfl
      · exact ite_eq_right hpm
  exact ⟨fun p hp ↦ (hall p hp).1, fun p hp ↦ (hall p hp).2⟩
/-- Range-restricted `[a, b)` corollary of `passThroughUU`. -/
theorem passThroughUU_biupp_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m) {yBar y xBar x : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < m → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < m → 0 ≤ y p)
    (hxBar : ∀ p, a ≤ p → p < m → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < m → 0 ≤ x p)
    (hy_tail : ∀ p, b ≤ p → p < m → yBar p = 1 ∧ (p + 1 < m → y p = 0))
    (hx_tail : ∀ p, b ≤ p → p < m → xBar p = 1 ∧ (p + 1 < m → x p = 0)) :
    let out := passThroughUU m a yBar y xBar x
    biupp m a b yBar y * biupp m a b xBar x =
      biupp m a b out.xBar out.x * biupp m (a + 1) b out.yBar out.y := by
  intro out
  obtain ⟨hx_out, hy_out⟩ := passThroughUU_tail_support m a b hab hyBar hy hxBar hx hy_tail hx_tail
  rw [← biupp_eq_biupp_of_tail_id m hbm (fun p hp hpm _ ↦ hy_tail p hp hpm),
    ← biupp_eq_biupp_of_tail_id m hbm (fun p hp hpm _ ↦ hx_tail p hp hpm),
    passThroughUU_biupp_mul_biupp m a hyBar hy hxBar hx,
    biupp_eq_biupp_of_tail_id m hbm (fun p hp _ _ ↦ ⟨(hx_out p hp).1, fun _ ↦ (hx_out p hp).2⟩)]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [biupp_of_le m (Nat.le_succ a)]
    rcases le_or_gt m (a + 1) with hma | ham; · rw [biupp_of_dim_le hma]
    rw [biupp_eq_biupp_of_tail_id m ham.le
      (fun p hp _ _ ↦ ⟨(hy_out p (by omega)).1, fun _ ↦ (hy_out p (by omega)).2⟩),
      biupp_of_le m (le_rfl : a + 1 ≤ a + 1)]
  · rw [biupp_eq_biupp_of_tail_id m hbm
      (fun p hp _ _ ↦ ⟨(hy_out p hp).1, fun _ ↦ (hy_out p hp).2⟩)]

/-- Subtraction-free lower-past-lower passing-through via transpose duality. -/
def passThroughLL {R : Type*} [Field R] [DecidableEq R] (n a : ℕ)
    (xBar x yBar y : ℕ → R) : PassThroughUUOut R := passThroughUU n a yBar y xBar x
/-- Lower-past-lower passing-through matrix factorization identity starting at index `a`. -/
theorem passThroughLL_bilow_mul_bilow {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n a : ℕ) {xBar x yBar y : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < n → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < n → 0 ≤ x p)
    (hyBar : ∀ p, a ≤ p → p < n → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < n → 0 ≤ y p) :
    let out := passThroughLL n a xBar x yBar y
    bilow n a n xBar x * bilow n a n yBar y =
      bilow n (a + 1) n out.yBar out.y * bilow n a n out.xBar out.x := by
  intro out; rw [← transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul, transpose_bilow,
    transpose_bilow, transpose_bilow, transpose_bilow]
  exact passThroughUU_biupp_mul_biupp n a hyBar hy hxBar hx
/-- Nonnegativity and unit-normalization of all output entries of `passThroughLL`. -/
theorem passThroughLL_nonneg_and_unit {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n a : ℕ) {xBar x yBar y : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < n → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < n → 0 ≤ x p)
    (hyBar : ∀ p, a ≤ p → p < n → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < n → 0 ≤ y p) :
    let out := passThroughLL n a xBar x yBar y
    (∀ p, 0 ≤ out.xBar p) ∧ (∀ p, 0 ≤ out.x p) ∧ (∀ p, 0 ≤ out.yBar p) ∧ (∀ p, 0 ≤ out.y p) ∧
      (∀ p, out.yBar p = 0 ∨ out.yBar p = 1) :=
  passThroughUU_nonneg_and_unit n a hyBar hy hxBar hx
/-- Tail `(1, 0)` support preservation on `[b, n)` for `passThroughLL`. -/
theorem passThroughLL_tail_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n a b : ℕ) (hab : a ≤ b) {xBar x yBar y : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < n → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < n → 0 ≤ x p)
    (hyBar : ∀ p, a ≤ p → p < n → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < n → 0 ≤ y p)
    (hx_tail : ∀ p, b ≤ p → p < n → xBar p = 1 ∧ (p + 1 < n → x p = 0))
    (hy_tail : ∀ p, b ≤ p → p < n → yBar p = 1 ∧ (p + 1 < n → y p = 0)) :
    let out := passThroughLL n a xBar x yBar y
    (∀ p, b ≤ p → out.xBar p = 1 ∧ out.x p = 0) ∧
      (∀ p, b ≤ p → out.yBar p = 1 ∧ out.y p = 0) :=
  passThroughUU_tail_support n a b hab hyBar hy hxBar hx hy_tail hx_tail
/-- Range-restricted `[a, b)` corollary of `passThroughLL`. -/
theorem passThroughLL_bilow_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) {xBar x yBar y : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < n → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p + 1 < n → 0 ≤ x p)
    (hyBar : ∀ p, a ≤ p → p < n → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p + 1 < n → 0 ≤ y p)
    (hx_tail : ∀ p, b ≤ p → p < n → xBar p = 1 ∧ (p + 1 < n → x p = 0))
    (hy_tail : ∀ p, b ≤ p → p < n → yBar p = 1 ∧ (p + 1 < n → y p = 0)) :
    let out := passThroughLL n a xBar x yBar y
    bilow n a b xBar x * bilow n a b yBar y =
      bilow n (a + 1) b out.yBar out.y * bilow n a b out.xBar out.x := by
  intro out; rw [← transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul, transpose_bilow,
    transpose_bilow, transpose_bilow, transpose_bilow]
  exact passThroughUU_biupp_support n a b hab hbn hyBar hy hxBar hx hy_tail hx_tail
/-- Unit-normalization preservation of `passThroughLL` when both input `xBar` and `yBar` take
values in `{0, 1}`. -/
theorem passThroughLL_unit_of_unit {R : Type*} [Field R] [DecidableEq R] (n a : ℕ)
    {xBar x yBar y : ℕ → R} (hx : ∀ q, xBar q = 0 ∨ xBar q = 1)
    (hy : ∀ q, yBar q = 0 ∨ yBar q = 1) :
    let out := passThroughLL n a xBar x yBar y
    (∀ q, out.xBar q = 0 ∨ out.xBar q = 1) ∧ (∀ q, out.yBar q = 0 ∨ out.yBar q = 1) := by
  have hm01 : ∀ {u v : R}, u = 0 ∨ u = 1 → v = 0 ∨ v = 1 → u * v = 0 ∨ u * v = 1 := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  refine ⟨fun q ↦ ?_, fun q ↦ by dsimp [passThroughLL, passThroughUU]; split_ifs <;> simp⟩
  dsimp [passThroughLL, passThroughUU]; split_ifs
  exacts [hm01 (hx a) (hy a), hm01 (hx q) (hy q), Or.inl rfl, hm01 (hx q) (hy q), Or.inr rfl]
end PassThroughUU

section TieBreakSupportWitness

/-- On `3 × 3` nonnegative inputs `U = diag(1, 1, 0)` and `B = BDRep.identity 3 ℚ` (satisfying
`B.IsNonneg`, `B.IsUnitNormalized`, and `B.HasNonzeroDiagPrefix`), setting `xBar' 2 = 0` under
the condition `w_2 = 0 ∧ y_2 = 0` produces a `3 × 3` lower bidiagonal matrix whose `(2, 2)` entry
is `0`, outside the range of `(·.lowerFactor 2)` for every `B' : BDRep 3 3 ℚ`; by contrast,
`passThroughUL` preserves `B.lowerFactor 2 = 1` and forwards `yBar' 2 = 0`. -/
theorem pt1_paper_tiebreak_not_mem_lowerFactor_range :
    let B : BDRep 3 3 ℚ := BDRep.identity 3 ℚ
    let yBar : ℕ → ℚ := fun p ↦ if p = 2 then 0 else 1
    let y : ℕ → ℚ := fun _ ↦ 0
    let xBar : ℕ → ℚ := fun _ ↦ 1
    let x : ℕ → ℚ := fun _ ↦ 0
    let xBarPaper : ℕ → ℚ := fun i ↦
      if i < 3 then
        let xi := if i + 1 < 3 then x i else 0
        let yi := if i + 1 < 3 then y i else 0
        let w := passThroughULZ 3 yBar y xBar x i + xi * yi
        if w ≠ 0 then 1 else if yi = 0 then 0 else 1
      else 1
    let out := passThroughUL 3 yBar y xBar x
    B.IsNonneg ∧ B.IsUnitNormalized ∧ B.HasNonzeroDiagPrefix ∧
      B.lowerFactor 2 = bilow 3 0 3 xBar x ∧
      (∀ p < 3, 0 ≤ yBar p) ∧ (∀ p, p + 1 < 3 → 0 ≤ y p) ∧
      (∀ B' : BDRep 3 3 ℚ, B'.lowerFactor 2 ≠ bilow 3 0 3 xBarPaper x) ∧
      bilow 3 0 3 out.xBar out.x = B.lowerFactor 2 ∧ out.yBar 2 = 0 := by
  intro B yBar y xBar x xBarPaper out
  have hB2 : B.lowerFactor 2 = bilow 3 0 3 xBar x := by
    rw [B.lowerFactor_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, BDRep.identity_gBar, BDRep.identity_g, bilow_apply, xBar, x]
  refine ⟨(BDRep.isNonneg_identity 3 ℚ).1, (BDRep.isNonneg_identity 3 ℚ).2, ?_, hB2, ?_,
    fun _ _ ↦ le_rfl, fun B' hEq ↦ ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i <;> simp [B, BDRep.identity_g] at hi ⊢
  · intro p _
    dsimp [yBar]
    split_ifs <;> norm_num
  · have h22 := congrFun (congrFun hEq 2) 2
    have hlhs : B'.lowerFactor 2 2 2 = 1 := by rw [B'.lowerFactor_def]; simp [bilow_apply]
    have hrhs : bilow 3 0 3 xBarPaper x 2 2 = 0 := by
      simp [bilow_apply, xBarPaper, passThroughULZ, yBar, y, xBar, x]
    rw [hlhs, hrhs] at h22
    exact one_ne_zero h22
  · rw [hB2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bilow_apply, out, passThroughUL, yBar, y, xBar, x]
  · simp [out, passThroughUL, passThroughULZ, yBar, y, xBar, x]

end TieBreakSupportWitness

end Papers.arxiv_2510_10502
