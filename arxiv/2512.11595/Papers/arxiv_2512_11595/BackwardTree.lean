module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Basic

/-!
# Backward Farey Polynomial Tree and Backward $x$-Continued Fractions

Formalizes Section 3 (`\label{sec:other trees}`) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`),
under standard Lean axioms.

## Main declarations

* `backwardGaussMap`, `backwardDigit`, `backwardFareyMap`: Fast backward $x$-Gauss map `T_x`,
  digit function `a(t)`, and slow backward $x$-Farey map `F_x` (`\label{eq:F_x backwards}`).
* `backwardPhi0RatFunc`, `backwardPhi1RatFunc`, `backwardRootRatFunc`, `backwardTreeRatFunc`:
  Backward offspring operators (`\label{eqn: Phibackward}`) and rational-function tree rooted
  at `1 / (X + 1)` (`\label{fig:FareyPolybackward}`).
* `backwardInv0`, `backwardInv1`, `evalBackwardTree`, `eval_backwardTreeRatFunc_eq`,
  `evalBackwardTree_injective`, `thm_backwardcf_part1_lt_one`: Real inverse branches,
  evaluation bridge from `RatFunc ℚ`, injectivity for `x > 0`, and non-density in `(0, 1)`.
* `backwardGaussMap_eq_farey_iter`, `exists_iterate_backwardGaussMap_eq_zero_iff_mem_range`:
  Speed-up identity linking `T_x` to iterates of `F_x`, rationality for `x ∈ ℚ`, and finite
  `T_x`-expansion equivalence.
* `backwardTreeRatFunc_rightSpine`, `denom_backwardTreeRatFunc_rightSpine`,
  `isRoot_rightSpineDenom_rootOfUnity`, `dense_backwardDenominatorRoots_unitCircle`,
  `printed_rightSpine_root_formula_false`: Right-spine formula, `RatFunc.denom` computation,
  unit-circle density of denominator roots, and proof-formula erratum counterexample.
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial Filter Set Metric

/-! ### Maps, Tree Operators, and Evaluation API -/

/-- Fast backward $x$-Gauss map `T_x(t) = x / (1 - t) - x - ⌊x / (1 - t) - x⌋` on `[0, 1)`. -/
noncomputable def backwardGaussMap (x t : ℝ) : ℝ :=
  if t = 1 then 0 else (x / (1 - t) - x) - (⌊x / (1 - t) - x⌋ : ℝ)

theorem backwardGaussMap_def : backwardGaussMap = fun x t ↦
    if t = 1 then 0 else (x / (1 - t) - x) - (⌊x / (1 - t) - x⌋ : ℝ) := by rfl

@[simp] theorem backwardGaussMap_apply (x t : ℝ) : backwardGaussMap x t =
    if t = 1 then 0 else (x / (1 - t) - x) - (⌊x / (1 - t) - x⌋ : ℝ) := by rfl

theorem backwardGaussMap_one (x : ℝ) : backwardGaussMap x 1 = 0 := by simp

theorem backwardGaussMap_of_ne_one {x t : ℝ} (ht : t ≠ 1) :
    backwardGaussMap x t = (x / (1 - t) - x) - (⌊x / (1 - t) - x⌋ : ℝ) := by simp [ht]

/-- Backward continued-fraction digit `a(t) = 1 + ⌊x / (1 - t) - x⌋` on `[0, 1)`. -/
noncomputable def backwardDigit (x t : ℝ) : ℕ :=
  if t = 1 then 0 else 1 + Int.toNat ⌊x / (1 - t) - x⌋

theorem backwardDigit_def : backwardDigit = fun x t ↦
    if t = 1 then 0 else 1 + Int.toNat ⌊x / (1 - t) - x⌋ := by rfl

@[simp] theorem backwardDigit_apply (x t : ℝ) : backwardDigit x t =
    if t = 1 then 0 else 1 + Int.toNat ⌊x / (1 - t) - x⌋ := by rfl

theorem backwardDigit_one (x : ℝ) : backwardDigit x 1 = 0 := by simp

/-- Slow backward $x$-Farey map `F_x` on `[0, 1]`. -/
noncomputable def backwardFareyMap (x t : ℝ) : ℝ :=
  if t < 1 / (x + 1) then x * t / (1 - t) else 1 - x * (t - 1) / (1 - t - x)

theorem backwardFareyMap_def : backwardFareyMap = fun x t ↦
    if t < 1 / (x + 1) then x * t / (1 - t) else 1 - x * (t - 1) / (1 - t - x) := by rfl

@[simp] theorem backwardFareyMap_apply (x t : ℝ) : backwardFareyMap x t =
    if t < 1 / (x + 1) then x * t / (1 - t) else 1 - x * (t - 1) / (1 - t - x) := by rfl

/-- Offspring operator `Φ₀(p/q) = ((X - 1)p + q) / ((X + 1)q - p)` for the backward tree. -/
noncomputable def backwardPhi0RatFunc (f : RatFunc ℚ) : RatFunc ℚ :=
  ((RatFunc.X - 1) * f + 1) / ((RatFunc.X + 1) - f)

theorem backwardPhi0RatFunc_def : backwardPhi0RatFunc =
    fun f ↦ ((RatFunc.X - 1) * f + 1) / ((RatFunc.X + 1) - f) := by rfl

@[simp] theorem backwardPhi0RatFunc_apply (f : RatFunc ℚ) :
    backwardPhi0RatFunc f = ((RatFunc.X - 1) * f + 1) / ((RatFunc.X + 1) - f) := by rfl

/-- Offspring operator `Φ₁(p/q) = p / (X q + p)` for the backward tree. -/
noncomputable def backwardPhi1RatFunc (f : RatFunc ℚ) : RatFunc ℚ := f / (RatFunc.X + f)

theorem backwardPhi1RatFunc_def : backwardPhi1RatFunc = fun f ↦ f / (RatFunc.X + f) := by rfl

@[simp] theorem backwardPhi1RatFunc_apply (f : RatFunc ℚ) :
    backwardPhi1RatFunc f = f / (RatFunc.X + f) := by rfl

/-- Root rational function `1 / (X + 1)` of the backward Farey polynomial tree. -/
noncomputable def backwardRootRatFunc : RatFunc ℚ := 1 / (RatFunc.X + 1)

theorem backwardRootRatFunc_def : backwardRootRatFunc = 1 / (RatFunc.X + 1) := by rfl

@[simp] theorem backwardRootRatFunc_eq : backwardRootRatFunc = 1 / (RatFunc.X + 1) := by rfl

/-- Vertex rational function of the backward Farey polynomial tree along binary path `w`. -/
noncomputable def backwardTreeRatFunc : List Bool → RatFunc ℚ
  | [] => backwardRootRatFunc
  | false :: w => backwardPhi0RatFunc (backwardTreeRatFunc w)
  | true :: w => backwardPhi1RatFunc (backwardTreeRatFunc w)

theorem backwardTreeRatFunc_def : backwardTreeRatFunc = fun w ↦ match w with
    | [] => backwardRootRatFunc
    | false :: w' => backwardPhi0RatFunc (backwardTreeRatFunc w')
    | true :: w' => backwardPhi1RatFunc (backwardTreeRatFunc w') := by
  funext w; cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp] theorem backwardTreeRatFunc_nil : backwardTreeRatFunc [] = backwardRootRatFunc := by rfl

@[simp] theorem backwardTreeRatFunc_cons_false (w : List Bool) :
    backwardTreeRatFunc (false :: w) = backwardPhi0RatFunc (backwardTreeRatFunc w) := by rfl

@[simp] theorem backwardTreeRatFunc_cons_true (w : List Bool) :
    backwardTreeRatFunc (true :: w) = backwardPhi1RatFunc (backwardTreeRatFunc w) := by rfl

/-- Inverse branch `Φ_{x,0}(y) = ((x - 1) y + 1) / ((x + 1) - y)` mapping `(0, 1)` to
`(1 / (x + 1), 1)`. -/
noncomputable def backwardInv0 (x y : ℝ) : ℝ := ((x - 1) * y + 1) / ((x + 1) - y)

theorem backwardInv0_def :
    backwardInv0 = fun x y ↦ ((x - 1) * y + 1) / ((x + 1) - y) := by rfl

@[simp] theorem backwardInv0_apply (x y : ℝ) :
    backwardInv0 x y = ((x - 1) * y + 1) / ((x + 1) - y) := by rfl

/-- Inverse branch `Φ_{x,1}(y) = y / (x + y)` mapping `(0, 1)` to `(0, 1 / (x + 1))`. -/
noncomputable def backwardInv1 (x y : ℝ) : ℝ := y / (x + y)

theorem backwardInv1_def : backwardInv1 = fun x y ↦ y / (x + y) := by rfl

@[simp] theorem backwardInv1_apply (x y : ℝ) : backwardInv1 x y = y / (x + y) := by rfl

/-- Real evaluation `v(x)` at `x : ℝ` of vertex `w` in the backward Farey polynomial tree. -/
noncomputable def evalBackwardTree (x : ℝ) : List Bool → ℝ
  | [] => 1 / (x + 1)
  | false :: w => backwardInv0 x (evalBackwardTree x w)
  | true :: w => backwardInv1 x (evalBackwardTree x w)

theorem evalBackwardTree_def (x : ℝ) : evalBackwardTree x = fun w ↦ match w with
    | [] => 1 / (x + 1)
    | false :: w' => backwardInv0 x (evalBackwardTree x w')
    | true :: w' => backwardInv1 x (evalBackwardTree x w') := by
  funext w; cases w with | nil => rfl | cons b _ => cases b <;> rfl

@[simp] theorem evalBackwardTree_nil (x : ℝ) : evalBackwardTree x [] = 1 / (x + 1) := by rfl

@[simp] theorem evalBackwardTree_cons_false (x : ℝ) (w : List Bool) :
    evalBackwardTree x (false :: w) = backwardInv0 x (evalBackwardTree x w) := by rfl

@[simp] theorem evalBackwardTree_cons_true (x : ℝ) (w : List Bool) :
    evalBackwardTree x (true :: w) = backwardInv1 x (evalBackwardTree x w) := by rfl

private lemma ratFunc_X_add_nat_ne_zero (n : ℕ) : (RatFunc.X + (n : RatFunc ℚ)) ≠ 0 := by
  have hp := (Polynomial.monic_X_add_C (n : ℚ)).ne_zero
  simpa only [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_natCast] using
    RatFunc.algebraMap_ne_zero hp

/-- Sanity checks on low-depth vertices of the backward Farey polynomial tree:
`[false] ↦ 2 / (X + 2)`, `[true] ↦ 1 / (X^2 + X + 1)`, `[false, false] ↦ 3 / (X + 3)`. -/
theorem backwardTreeRatFunc_low_depth_checks :
    backwardTreeRatFunc [false] = 2 / (RatFunc.X + 2) ∧
      backwardTreeRatFunc [true] = 1 / (RatFunc.X ^ 2 + RatFunc.X + 1) ∧
      backwardTreeRatFunc [false, false] = 3 / (RatFunc.X + 3) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by simpa using ratFunc_X_add_nat_ne_zero 1
  have h2 : (RatFunc.X + 2 : RatFunc ℚ) ≠ 0 := by simpa using ratFunc_X_add_nat_ne_zero 2
  have h3 : (RatFunc.X + 3 : RatFunc ℚ) ≠ 0 := by simpa using ratFunc_X_add_nat_ne_zero 3
  have hq1 : (RatFunc.X ^ 2 + RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
    have hp : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
      have := congr_arg (Polynomial.eval 0) h0; simp at this
    simpa only [map_add, map_pow, map_one, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero hp
  have hfalse : backwardTreeRatFunc [false] = 2 / (RatFunc.X + 2) := by
    simp only [backwardTreeRatFunc_cons_false, backwardTreeRatFunc_nil,
      backwardRootRatFunc_eq, backwardPhi0RatFunc_apply]
    rw [show (RatFunc.X + 1 : RatFunc ℚ) - 1 / (RatFunc.X + 1) =
        RatFunc.X * (RatFunc.X + 2) / (RatFunc.X + 1) by field_simp [h1]; ring]
    field_simp [hX, h1, h2]; ring
  have htrue : backwardTreeRatFunc [true] = 1 / (RatFunc.X ^ 2 + RatFunc.X + 1) := by
    simp only [backwardTreeRatFunc_cons_true, backwardTreeRatFunc_nil,
      backwardRootRatFunc_eq, backwardPhi1RatFunc_apply]
    rw [show (RatFunc.X : RatFunc ℚ) + 1 / (RatFunc.X + 1) =
        (RatFunc.X ^ 2 + RatFunc.X + 1) / (RatFunc.X + 1) by field_simp [h1]]
    field_simp [h1, hq1]
  have hff : backwardTreeRatFunc [false, false] = 3 / (RatFunc.X + 3) := by
    simp only [backwardTreeRatFunc_cons_false, hfalse, backwardPhi0RatFunc_apply]
    rw [show (RatFunc.X + 1 : RatFunc ℚ) - 2 / (RatFunc.X + 2) =
        RatFunc.X * (RatFunc.X + 3) / (RatFunc.X + 2) by field_simp [h2]; ring]
    field_simp [hX, h2, h3]; ring
  exact ⟨hfalse, htrue, hff⟩

/-! ### Inverse Branches, Injectivity, and Non-Density for `0 < x < 1` -/

theorem backwardInv1_mem_Ioo {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y < 1) :
    backwardInv1 x y ∈ Set.Ioo 0 (1 / (x + 1)) := by
  rw [backwardInv1_apply]; have hden : 0 < x + y := by linarith
  exact ⟨div_pos hy0 hden, (div_lt_div_iff₀ hden (by linarith)).mpr (by nlinarith)⟩

theorem backwardInv0_mem_Ioo {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y) (hy1 : y < 1) :
    backwardInv0 x y ∈ Set.Ioo (1 / (x + 1)) 1 := by
  rw [backwardInv0_apply]; have hden : 0 < (x + 1) - y := by linarith
  exact ⟨(div_lt_div_iff₀ (by linarith) hden).mpr (by nlinarith [mul_pos (sq_pos_of_pos hx) hy0]),
    (div_lt_one hden).mpr (by nlinarith)⟩

theorem evalBackwardTree_mem_Ioo {x : ℝ} (hx : 0 < x) (w : List Bool) :
    evalBackwardTree x w ∈ Set.Ioo 0 1 := by
  induction w with
  | nil =>
    simp only [evalBackwardTree_nil, Set.mem_Ioo]
    exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  | cons b w ih => cases b with
    | false =>
      have h0 := backwardInv0_mem_Ioo hx ih.1 ih.2
      exact ⟨lt_trans (one_div_pos.mpr (by linarith)) h0.1, h0.2⟩
    | true =>
      have h1 := backwardInv1_mem_Ioo hx ih.1 ih.2
      exact ⟨h1.1, lt_trans h1.2 ((div_lt_one (by linarith)).mpr (by linarith))⟩

private lemma eval₂_denom_ne_zero_and_eval_eq_of_eq_div {f : RatFunc ℚ} {p q : ℚ[X]}
    {x : ℝ} (hq : q ≠ 0)
    (hf : f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
    (hqx : q.eval₂ (algebraMap ℚ ℝ) x ≠ 0) :
    f.denom.eval₂ (algebraMap ℚ ℝ) x ≠ 0 ∧
      RatFunc.eval (algebraMap ℚ ℝ) x f =
        p.eval₂ (algebraMap ℚ ℝ) x / q.eval₂ (algebraMap ℚ ℝ) x := by
  have hdvd : f.denom ∣ q := hf ▸ RatFunc.denom_div_dvd p q
  have hden : f.denom.eval₂ (algebraMap ℚ ℝ) x ≠ 0 := fun h0 ↦
    hqx (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdvd h0)
  have hmul : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have heval := congr_arg (Polynomial.eval₂ (algebraMap ℚ ℝ) x) hmul
  simp only [Polynomial.eval₂_mul] at heval
  refine ⟨hden, ?_⟩
  rw [RatFunc.eval, div_eq_div_iff hden hqx]
  exact heval

/-- Evaluating the symbolic rational function `backwardTreeRatFunc w : RatFunc ℚ` at any `x > 0`
has nonvanishing denominator and coincides with `evalBackwardTree x w`. -/
theorem eval_backwardTreeRatFunc_eq {x : ℝ} (hx : 0 < x) (w : List Bool) :
    (backwardTreeRatFunc w).denom.eval₂ (algebraMap ℚ ℝ) x ≠ 0 ∧
      RatFunc.eval (algebraMap ℚ ℝ) x (backwardTreeRatFunc w) = evalBackwardTree x w := by
  induction w with
  | nil =>
    have hq : (Polynomial.X + 1 : ℚ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℚ)).ne_zero
    have hf : backwardTreeRatFunc [] =
        algebraMap ℚ[X] (RatFunc ℚ) 1 /
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) := by
      simp [backwardTreeRatFunc_nil, backwardRootRatFunc_eq, RatFunc.algebraMap_X]
    have hqx : (Polynomial.X + 1 : ℚ[X]).eval₂ (algebraMap ℚ ℝ) x ≠ 0 := by
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]; linarith
    simpa [evalBackwardTree_nil, Polynomial.eval₂_one, Polynomial.eval₂_add, Polynomial.eval₂_X]
      using eval₂_denom_ne_zero_and_eval_eq_of_eq_div hq hf hqx
  | cons b w ih =>
    rcases ih with ⟨hden_w, heval_w⟩
    set f : RatFunc ℚ := backwardTreeRatFunc w
    set y : ℝ := evalBackwardTree x w
    have hy : y ∈ Set.Ioo 0 1 := evalBackwardTree_mem_Ioo hx w
    set d : ℝ := f.denom.eval₂ (algebraMap ℚ ℝ) x
    set n : ℝ := f.num.eval₂ (algebraMap ℚ ℝ) x
    have hn_eq : n = y * d := by
      have hev : n / d = y := by simpa [n, d, RatFunc.eval] using heval_w
      exact (div_eq_iff hden_w).mp hev
    have hd_rf : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    cases b with
    | false =>
      set p' : ℚ[X] := (Polynomial.X - 1) * f.num + f.denom
      set q' : ℚ[X] := (Polynomial.X + 1) * f.denom - f.num
      have hq'x_eq : q'.eval₂ (algebraMap ℚ ℝ) x = (x + 1 - y) * d := by
        dsimp [q']; simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_one]
        change (x + 1) * d - n = (x + 1 - y) * d
        rw [hn_eq]; ring
      have hq'x : q'.eval₂ (algebraMap ℚ ℝ) x ≠ 0 := by
        rw [hq'x_eq]; exact mul_ne_zero (by linarith [hy.2]) hden_w
      have hq' : q' ≠ 0 := fun h0 ↦ hq'x (by simp [h0])
      have hq'rf : algebraMap ℚ[X] (RatFunc ℚ) q' ≠ 0 := RatFunc.algebraMap_ne_zero hq'
      have hf' : backwardTreeRatFunc (false :: w) =
          algebraMap ℚ[X] (RatFunc ℚ) p' / algebraMap ℚ[X] (RatFunc ℚ) q' := by
        rw [backwardTreeRatFunc_cons_false, backwardPhi0RatFunc_apply]
        change ((RatFunc.X - 1) * f + 1) / ((RatFunc.X + 1) - f) = _
        conv_lhs => rw [← RatFunc.num_div_denom f]
        simp only [p', q', map_add, map_sub, map_mul, map_one, RatFunc.algebraMap_X]
        field_simp [hd_rf, hq'rf]
      obtain ⟨hden', heval'⟩ := eval₂_denom_ne_zero_and_eval_eq_of_eq_div hq' hf' hq'x
      refine ⟨hden', heval'.trans ?_⟩
      have hp'x_eq : p'.eval₂ (algebraMap ℚ ℝ) x = ((x - 1) * y + 1) * d := by
        dsimp [p']; simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
          Polynomial.eval₂_X, Polynomial.eval₂_one]
        change (x - 1) * n + d = ((x - 1) * y + 1) * d
        rw [hn_eq]; ring
      rw [hp'x_eq, hq'x_eq, evalBackwardTree_cons_false, backwardInv0_apply]
      field_simp [hden_w]; rfl
    | true =>
      set p' : ℚ[X] := f.num
      set q' : ℚ[X] := Polynomial.X * f.denom + f.num
      have hq'x_eq : q'.eval₂ (algebraMap ℚ ℝ) x = (x + y) * d := by
        dsimp [q']; simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        change x * d + n = (x + y) * d
        rw [hn_eq]; ring
      have hq'x : q'.eval₂ (algebraMap ℚ ℝ) x ≠ 0 := by
        rw [hq'x_eq]; exact mul_ne_zero (by linarith [hy.1]) hden_w
      have hq' : q' ≠ 0 := fun h0 ↦ hq'x (by simp [h0])
      have hq'rf : algebraMap ℚ[X] (RatFunc ℚ) q' ≠ 0 := RatFunc.algebraMap_ne_zero hq'
      have hf' : backwardTreeRatFunc (true :: w) =
          algebraMap ℚ[X] (RatFunc ℚ) p' / algebraMap ℚ[X] (RatFunc ℚ) q' := by
        rw [backwardTreeRatFunc_cons_true, backwardPhi1RatFunc_apply]
        change f / (RatFunc.X + f) = _
        conv_lhs => rw [← RatFunc.num_div_denom f]
        simp only [p', q', map_add, map_mul, RatFunc.algebraMap_X]
        field_simp [hd_rf, hq'rf]
      obtain ⟨hden', heval'⟩ := eval₂_denom_ne_zero_and_eval_eq_of_eq_div hq' hf' hq'x
      refine ⟨hden', heval'.trans ?_⟩
      have hp'x_eq : p'.eval₂ (algebraMap ℚ ℝ) x = y * d := by
        change n = y * d; exact hn_eq
      rw [hp'x_eq, hq'x_eq, evalBackwardTree_cons_true, backwardInv1_apply]
      field_simp [hden_w]; rfl

theorem backwardInv0_injOn {x : ℝ} (hx : 0 < x) :
    Set.InjOn (backwardInv0 x) (Set.Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ h; simp only [backwardInv0_apply] at h
  rw [div_eq_div_iff (by linarith [hy₁.2]) (by linarith [hy₂.2])] at h
  have : x ^ 2 * (y₁ - y₂) = 0 := by linear_combination h
  linarith [(mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx.ne')]

theorem backwardInv1_injOn {x : ℝ} (hx : 0 < x) :
    Set.InjOn (backwardInv1 x) (Set.Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ h; simp only [backwardInv1_apply] at h
  rw [div_eq_div_iff (by linarith [hy₁.1]) (by linarith [hy₂.1])] at h
  have : x * (y₁ - y₂) = 0 := by linear_combination h
  linarith [(mul_eq_zero.mp this).resolve_left hx.ne']

/-- For every `x > 0`, the backward tree evaluation map `w ↦ evalBackwardTree x w` is injective. -/
theorem evalBackwardTree_injective {x : ℝ} (hx : 0 < x) :
    Function.Injective (evalBackwardTree x) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b w₂ =>
      have hw₂ := evalBackwardTree_mem_Ioo hx w₂
      cases b <;> simp only [evalBackwardTree_nil, evalBackwardTree_cons_false,
        evalBackwardTree_cons_true] at h
      · linarith [(backwardInv0_mem_Ioo hx hw₂.1 hw₂.2).1]
      · linarith [(backwardInv1_mem_Ioo hx hw₂.1 hw₂.2).2]
  | cons b₁ w₁ ih =>
    intro w₂ h; have hw₁ := evalBackwardTree_mem_Ioo hx w₁
    cases w₂ with
    | nil =>
      cases b₁ <;> simp only [evalBackwardTree_nil, evalBackwardTree_cons_false,
        evalBackwardTree_cons_true] at h
      · linarith [(backwardInv0_mem_Ioo hx hw₁.1 hw₁.2).1]
      · linarith [(backwardInv1_mem_Ioo hx hw₁.1 hw₁.2).2]
    | cons b₂ w₂ =>
      have hw₂ := evalBackwardTree_mem_Ioo hx w₂
      cases b₁ <;> cases b₂ <;> simp only [evalBackwardTree_cons_false,
        evalBackwardTree_cons_true] at h
      · rw [ih (backwardInv0_injOn hx hw₁ hw₂ h)]
      · linarith [(backwardInv0_mem_Ioo hx hw₁.1 hw₁.2).1,
          (backwardInv1_mem_Ioo hx hw₂.1 hw₂.2).2]
      · linarith [(backwardInv1_mem_Ioo hx hw₁.1 hw₁.2).2,
          (backwardInv0_mem_Ioo hx hw₂.1 hw₂.2).1]
      · rw [ih (backwardInv1_injOn hx hw₁ hw₂ h)]

/-- For `0 < x < 1`, every vertex of the backward tree evaluates strictly above `1 - x`. -/
theorem one_sub_lt_evalBackwardTree_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (w : List Bool) : 1 - x < evalBackwardTree x w := by
  induction w with
  | nil => rw [evalBackwardTree_nil, lt_div_iff₀ (by linarith)]; nlinarith
  | cons b w ih =>
    have hw := evalBackwardTree_mem_Ioo hx0 w
    cases b with
    | false =>
      have h0 := backwardInv0_mem_Ioo hx0 hw.1 hw.2
      have hbase : 1 - x < 1 / (x + 1) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
      rw [evalBackwardTree_cons_false]; linarith [h0.1]
    | true =>
      rw [evalBackwardTree_cons_true, backwardInv1_apply, lt_div_iff₀ (by linarith [hw.1])]
      nlinarith

/-- For `0 < x < 1`, `evalBackwardTree x` is injective into `(0, 1)` and its image is not dense
in `(0, 1)`. -/
theorem thm_backwardcf_part1_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Function.Injective (evalBackwardTree x) ∧
      (∀ w, evalBackwardTree x w ∈ Set.Ioo 0 1) ∧
      ¬ Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range (evalBackwardTree x)) := by
  refine ⟨evalBackwardTree_injective hx0, evalBackwardTree_mem_Ioo hx0, fun hsub ↦ ?_⟩
  have hcl := hsub (⟨by linarith, by linarith⟩ : (1 - x) / 2 ∈ Set.Ioo (0 : ℝ) 1)
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨y, ⟨w, rfl⟩, hdist⟩ := hcl ((1 - x) / 2) (by linarith)
  have hgt := one_sub_lt_evalBackwardTree_of_lt_one hx0 hx1 w
  rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.2]

/-! ### Dynamics of `T_x`, Speed-Up Identity, and Finite Expansions -/

theorem backwardGaussMap_nonneg (x t : ℝ) : 0 ≤ backwardGaussMap x t := by
  by_cases ht : t = 1
  · simp [ht]
  · rw [backwardGaussMap_of_ne_one ht, sub_nonneg]; exact Int.floor_le _

theorem backwardGaussMap_lt_one (x t : ℝ) : backwardGaussMap x t < 1 := by
  by_cases ht : t = 1
  · simp [ht]
  · rw [backwardGaussMap_of_ne_one ht, sub_lt_iff_lt_add']; exact Int.lt_floor_add_one _

theorem backwardDigit_pos {x t : ℝ} (ht : t < 1) : 1 ≤ backwardDigit x t := by simp [ht.ne]

theorem backwardDigit_sub_one_eq_floor {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((backwardDigit x t - 1 : ℕ) : ℝ) = (⌊x / (1 - t) - x⌋ : ℝ) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hnonneg : 0 ≤ x / (1 - t) - x := by rw [sub_nonneg, le_div_iff₀ h1t]; nlinarith
  simp only [backwardDigit_apply, ht1.ne, ↓reduceIte, Nat.add_sub_cancel_left]
  exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)

/-- Fundamental backward step `1 - t = x / (x + (a(t) - 1) + T_x(t))`. -/
theorem one_sub_eq_div_add_backwardDigit_add_backwardGaussMap {x t : ℝ} (hx : 0 < x)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 - t = x / (x + ((backwardDigit x t : ℝ) - 1) + backwardGaussMap x t) := by
  have hsub : (backwardDigit x t : ℝ) - 1 = (⌊x / (1 - t) - x⌋ : ℝ) := by
    have := backwardDigit_sub_one_eq_floor hx ht0 ht1
    rwa [Nat.cast_sub (backwardDigit_pos ht1), Nat.cast_one] at this
  have hT := backwardGaussMap_of_ne_one (x := x) ht1.ne
  rw [show x + ((backwardDigit x t : ℝ) - 1) + backwardGaussMap x t = x / (1 - t) by
    rw [hsub, hT]; ring, div_div_cancel₀ hx.ne']

theorem backwardGaussMap_root {x : ℝ} (hx : 0 < x) : backwardGaussMap x (1 / (x + 1)) = 0 := by
  have hx1 : 0 < x + 1 := by linarith
  have hne : 1 / (x + 1) ≠ 1 := ne_of_lt ((div_lt_one hx1).mpr (by linarith))
  have heq : x / (1 - 1 / (x + 1)) - x = 1 := by field_simp [hx.ne', hx1.ne']; ring
  rw [backwardGaussMap_of_ne_one hne, heq]; simp

theorem backwardGaussMap_backwardInv0 {x y : ℝ} (hx : 0 < x) (hy1 : y < 1) :
    backwardGaussMap x (backwardInv0 x y) = backwardGaussMap x y := by
  have hden : 0 < (x + 1) - y := by linarith
  have hinv_lt : backwardInv0 x y < 1 := by rw [backwardInv0_apply, div_lt_one hden]; nlinarith
  have hsub : 1 - backwardInv0 x y = x * (1 - y) / ((x + 1) - y) := by
    rw [backwardInv0_apply]; field_simp [hden.ne']; ring
  have hu : x / (1 - backwardInv0 x y) - x = (x / (1 - y) - x) + 1 := by
    rw [hsub]; field_simp [hx.ne', hden.ne', (sub_pos.mpr hy1).ne']; ring
  rw [backwardGaussMap_of_ne_one hinv_lt.ne, backwardGaussMap_of_ne_one hy1.ne, hu,
    Int.floor_add_one]
  push_cast; ring

theorem backwardGaussMap_backwardInv1 {x y : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    backwardGaussMap x (backwardInv1 x y) = y := by
  have hden : 0 < x + y := by linarith
  have hinv_lt : backwardInv1 x y < 1 := by rw [backwardInv1_apply, div_lt_one hden]; linarith
  have hsub : 1 - backwardInv1 x y = x / (x + y) := by
    rw [backwardInv1_apply]; field_simp [hden.ne']; ring
  have hu : x / (1 - backwardInv1 x y) - x = y := by
    rw [hsub]; field_simp [hx.ne', hden.ne']; ring
  rw [backwardGaussMap_of_ne_one hinv_lt.ne, hu, Int.floor_eq_zero_iff.mpr ⟨hy0, hy1⟩]; simp

/-- Iterates of the right branch `F_{x,0}(s) = 1 - x (s - 1) / (1 - s - x)`. -/
lemma backwardFareyBranch0_iter (x : ℝ) (n : ℕ) {t : ℝ}
    (hden : ∀ k ≤ n, x - (k : ℝ) * (1 - t) ≠ 0) :
    (fun s ↦ 1 - x * (s - 1) / (1 - s - x))^[n] t =
      1 - x * (1 - t) / (x - (n : ℝ) * (1 - t)) := by
  induction n with
  | zero =>
    have hx_ne : x ≠ 0 := by simpa using hden 0 le_rfl
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_zero]
    field_simp [hx_ne]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk ↦ hden k (Nat.le_succ_of_le hk))]
    set D : ℝ := x - (n : ℝ) * (1 - t)
    set D' : ℝ := x - ((n : ℝ) + 1) * (1 - t)
    have hx : x ≠ 0 := by simpa using hden 0 (Nat.zero_le _)
    have hn : D ≠ 0 := hden n (Nat.le_succ n)
    have hns0 : x - ((n + 1 : ℕ) : ℝ) * (1 - t) ≠ 0 := hden (n + 1) le_rfl
    have hns : D' ≠ 0 := by push_cast at hns0; exact hns0
    have hD : D' = D - (1 - t) := by dsimp [D, D']; ring
    have hden_s : 1 - (1 - x * (1 - t) / D) - x = -x * D' / D := by
      rw [hD]; field_simp [hn]; ring
    have hden_s_ne : -x * D' / D ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hns) hn
    rw [hden_s]
    have heq : 1 - x * (1 - x * (1 - t) / D - 1) / (-x * D' / D) = 1 - x * (1 - t) / D' := by
      field_simp [hx, hn, hns, hden_s_ne]; rw [hD]; ring
    simpa [D, D'] using heq

private lemma backward_iter_den_pos {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) {m : ℕ}
    (hm : (m : ℝ) ≤ x / (1 - t) - x) : ∀ k ≤ m, 0 < x - (k : ℝ) * (1 - t) := by
  intro k hk
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1 : (m : ℝ) * (1 - t) ≤ x - x * (1 - t) := by
    have := (mul_le_mul_iff_of_pos_right h1t).mpr hm
    rwa [sub_mul, div_mul_cancel₀ _ h1t.ne'] at this
  have hkt : (k : ℝ) * (1 - t) ≤ x - x * (1 - t) := by
    nlinarith [Nat.cast_le (α := ℝ).mpr hk]
  linarith [mul_pos hx h1t]

/-- Speed-up identity for `backwardGaussMap`: `T_x(t) = F_{x,1}(F_{x,0}^{a(t)-1}(t))` when
`T_x(t) > 0`, and `F_{x,0}^{a(t)-2}(t) = 1 / (x + 1)` when `T_x(t) = 0`. -/
theorem backwardGaussMap_eq_farey_iter {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht1 : t < 1) :
    (0 < backwardGaussMap x t →
      backwardGaussMap x t =
        (fun s ↦ x * s / (1 - s))
          ((fun s ↦ 1 - x * (s - 1) / (1 - s - x))^[backwardDigit x t - 1] t)) ∧
    (backwardGaussMap x t = 0 →
      2 ≤ backwardDigit x t ∧
        (fun s ↦ 1 - x * (s - 1) / (1 - s - x))^[backwardDigit x t - 2] t = 1 / (x + 1)) := by
  set m := backwardDigit x t - 1
  have hm_eq : (m : ℝ) = (⌊x / (1 - t) - x⌋ : ℝ) :=
    backwardDigit_sub_one_eq_floor hx ht0.le ht1
  have hle : (m : ℝ) ≤ x / (1 - t) - x := hm_eq ▸ Int.floor_le _
  have hpos := backward_iter_den_pos hx ht1 hle
  have hxm_pos : 0 < x - (m : ℝ) * (1 - t) := hpos m le_rfl
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨fun _ ↦ ?_, fun hzero ↦ ?_⟩
  · rw [backwardFareyBranch0_iter x m (fun k hk ↦ (hpos k hk).ne'),
      backwardGaussMap_of_ne_one ht1.ne, ← hm_eq]
    dsimp only; set D : ℝ := x - (m : ℝ) * (1 - t)
    rw [show 1 - (1 - x * (1 - t) / D) = x * (1 - t) / D by field_simp [hxm_pos.ne']; ring]
    field_simp [hx.ne', h1t.ne', hxm_pos.ne']; dsimp [D]; ring
  · have hu_pos : 0 < x / (1 - t) - x := by rw [sub_pos, lt_div_iff₀ h1t]; nlinarith
    have hm_val : (m : ℝ) = x / (1 - t) - x := by
      rw [backwardGaussMap_of_ne_one ht1.ne, sub_eq_zero] at hzero; rw [hm_eq, ← hzero]
    have hm_pos : 0 < m := by exact_mod_cast (hm_val ▸ hu_pos : (0 : ℝ) < m)
    have hdig1 : 1 ≤ backwardDigit x t := backwardDigit_pos ht1
    refine ⟨by omega, ?_⟩
    rw [show backwardDigit x t - 2 = m - 1 by omega,
      backwardFareyBranch0_iter x (m - 1) (fun k hk ↦ (hpos k (le_trans hk (Nat.sub_le m 1))).ne')]
    have hden1 : x - ((m - 1 : ℕ) : ℝ) * (1 - t) = (x + 1) * (1 - t) := by
      rw [Nat.cast_sub hm_pos, Nat.cast_one, hm_val]; field_simp [h1t.ne']; ring
    rw [hden1]; field_simp [hx.ne', h1t.ne', (by linarith : 0 < x + 1).ne']; ring

/-- Every backward tree vertex evaluates to a rational number whenever `x ∈ ℚ`. -/
theorem evalBackwardTree_mem_range_rat {x : ℝ} (_hx : 0 < x)
    (hxQ : x ∈ Set.range ((↑) : ℚ → ℝ)) (w : List Bool) :
    evalBackwardTree x w ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases hxQ with ⟨qx, rfl⟩
  induction w with
  | nil => exact ⟨1 / (qx + 1), by push_cast; rfl⟩
  | cons b w ih =>
    rcases ih with ⟨qy, hqy⟩
    cases b with
    | false =>
      refine ⟨((qx - 1) * qy + 1) / ((qx + 1) - qy), ?_⟩
      simp only [evalBackwardTree_cons_false, backwardInv0_apply, ← hqy]; push_cast; rfl
    | true =>
      refine ⟨qy / (qx + qy), ?_⟩
      simp only [evalBackwardTree_cons_true, backwardInv1_apply, ← hqy]; push_cast; rfl

private lemma evalBackwardTree_replicate_false (x : ℝ) (m : ℕ) (w : List Bool) :
    evalBackwardTree x (List.replicate m false ++ w) =
      (backwardInv0 x)^[m] (evalBackwardTree x w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, evalBackwardTree_cons_false, ih,
      Function.iterate_succ_apply']

private lemma backwardInv0_iter_fareyBranch0 {x : ℝ} (hx : 0 < x) (m : ℕ) {t : ℝ}
    (_ht0 : 0 ≤ t) (ht1 : t < 1) (hm : (m : ℝ) ≤ x / (1 - t) - x) :
    (backwardInv0 x)^[m] ((fun s ↦ 1 - x * (s - 1) / (1 - s - x))^[m] t) = t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    set s := 1 - x * (t - 1) / (1 - t - x)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hden_pos : 0 < x - (1 - t) := by
      have hge1 : (1 : ℝ) ≤ x / (1 - t) - x := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
        linarith
      have := (mul_le_mul_iff_of_pos_right h1t).mpr hge1
      rw [one_mul, sub_mul, div_mul_cancel₀ _ h1t.ne'] at this; linarith [mul_pos hx h1t]
    have h1tx : 1 - t - x = -(x - (1 - t)) := by ring
    have hs_sub : 1 - s = x * (1 - t) / (x - (1 - t)) := by
      dsimp [s]; rw [h1tx]; field_simp [hden_pos.ne']; ring
    have hm_s : (m : ℝ) ≤ x / (1 - s) - x := by
      rw [hs_sub]; field_simp [hx.ne', h1t.ne', hden_pos.ne']
      have := (mul_le_mul_iff_of_pos_right h1t).mpr hm
      rw [sub_mul, div_mul_cancel₀ _ h1t.ne'] at this
      push_cast at this; nlinarith
    have hs_lt1 : s < 1 := by rw [← sub_pos, hs_sub]; exact div_pos (mul_pos hx h1t) hden_pos
    have hs_nonneg : 0 ≤ s := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs_lt1
      have := (mul_le_mul_iff_of_pos_right h1s).mpr (le_trans (Nat.cast_nonneg m) hm_s)
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ h1s.ne', sub_nonneg] at this; nlinarith
    have hinv_s : backwardInv0 x s = t := by
      rw [backwardInv0_apply]; dsimp [s]; rw [h1tx]
      rw [show (x + 1) - (1 - x * (t - 1) / -(x - (1 - t))) = x ^ 2 / (x - (1 - t)) by
        field_simp [hden_pos.ne']; ring]
      field_simp [hx.ne', hden_pos.ne']; ring
    rw [Function.iterate_succ_apply' (backwardInv0 x) m,
      Function.iterate_succ_apply (fun s ↦ 1 - x * (s - 1) / (1 - s - x)) m t,
      ih hs_nonneg hs_lt1 hm_s, hinv_s]

/-- Every vertex evaluation `evalBackwardTree x w` reaches `0` under finitely many iterates of
`backwardGaussMap x`. -/
theorem exists_iterate_backwardGaussMap_eq_zero_of_mem_range {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Set.range (evalBackwardTree x)) :
    ∃ n ≥ 1, (backwardGaussMap x)^[n] t = 0 := by
  rcases ht with ⟨w, rfl⟩
  induction w with
  | nil => exact ⟨1, le_rfl, backwardGaussMap_root hx⟩
  | cons b w ih =>
    rcases ih with ⟨n, hn, hiter⟩; have hw := evalBackwardTree_mem_Ioo hx w
    cases b with
    | false =>
      refine ⟨n, hn, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [evalBackwardTree_cons_false, Function.iterate_succ_apply,
        backwardGaussMap_backwardInv0 hx hw.2]
      simpa [Function.iterate_succ_apply] using hiter
    | true =>
      refine ⟨n + 1, by omega, ?_⟩
      rw [evalBackwardTree_cons_true, Function.iterate_succ_apply,
        backwardGaussMap_backwardInv1 hx hw.1.le hw.2]
      exact hiter

/-- Conversely, every `t ∈ (0, 1)` reaching `0` under `n ≥ 1` iterates of `backwardGaussMap x`
lies in `Set.range (evalBackwardTree x)`. -/
theorem mem_range_evalBackwardTree_of_iterate_backwardGaussMap_eq_zero {x t : ℝ} (hx : 0 < x)
    (ht0 : 0 < t) (ht1 : t < 1) (hfin : ∃ n ≥ 1, (backwardGaussMap x)^[n] t = 0) :
    t ∈ Set.range (evalBackwardTree x) := by
  rcases hfin with ⟨n, hn, hiter⟩
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hiter
    set m := backwardDigit x t - 1
    have hm_le : (m : ℝ) ≤ x / (1 - t) - x :=
      backwardDigit_sub_one_eq_floor hx ht0.le ht1 ▸ Int.floor_le _
    have hspeed := backwardGaussMap_eq_farey_iter hx ht0 ht1
    by_cases hT0 : backwardGaussMap x t = 0
    · obtain ⟨_, hroot⟩ := hspeed.2 hT0
      have hback := backwardInv0_iter_fareyBranch0 hx (m - 1) ht0.le ht1
        (le_trans (Nat.cast_le.mpr (Nat.sub_le m 1)) hm_le)
      rw [show backwardDigit x t - 2 = m - 1 by omega] at hroot; rw [hroot] at hback
      refine ⟨List.replicate (m - 1) false, ?_⟩
      rw [← List.append_nil (List.replicate (m - 1) false), evalBackwardTree_replicate_false,
        evalBackwardTree_nil, hback]
    · have hT_pos : 0 < backwardGaussMap x t :=
        lt_of_le_of_ne (backwardGaussMap_nonneg x t) (Ne.symm hT0)
      have hn1 : 1 ≤ n := by
        cases n with
        | zero => rw [Function.iterate_zero_apply] at hiter; exact absurd hiter hT0
        | succ _ => omega
      obtain ⟨w, hw⟩ := ih hT_pos (backwardGaussMap_lt_one x t) hn1 hiter
      set s₁ := (fun s ↦ 1 - x * (s - 1) / (1 - s - x))^[m] t
      have hpos := backward_iter_den_pos hx ht1 hm_le
      have hs₁_lt1 : s₁ < 1 := by
        dsimp [s₁]; rw [backwardFareyBranch0_iter x m (fun k hk ↦ (hpos k hk).ne')]
        exact sub_lt_self _ (div_pos (mul_pos hx (sub_pos.mpr ht1)) (hpos m le_rfl))
      have hinv1 : backwardInv1 x (backwardGaussMap x t) = s₁ := by
        rw [backwardInv1_apply, hspeed.1 hT_pos]
        have hden1 : 1 - s₁ ≠ 0 := sub_ne_zero.mpr hs₁_lt1.ne'
        have hden2 : x + x * s₁ / (1 - s₁) ≠ 0 := by
          rw [show x + x * s₁ / (1 - s₁) = x / (1 - s₁) by field_simp [hden1]; ring]
          exact div_ne_zero hx.ne' hden1
        field_simp [hx.ne', hden1, hden2]; ring
      refine ⟨List.replicate m false ++ true :: w, ?_⟩
      rw [evalBackwardTree_replicate_false, evalBackwardTree_cons_true, hw, hinv1]
      exact backwardInv0_iter_fareyBranch0 hx m ht0.le ht1 hm_le

/-- For `x > 0` and `t ∈ (0, 1)`, `t` has a finite `T_x`-expansion if and only if `t` lies in
the image of `evalBackwardTree x`. -/
theorem exists_iterate_backwardGaussMap_eq_zero_iff_mem_range {x t : ℝ} (hx : 0 < x)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (∃ n ≥ 1, (backwardGaussMap x)^[n] t = 0) ↔ t ∈ Set.range (evalBackwardTree x) :=
  ⟨mem_range_evalBackwardTree_of_iterate_backwardGaussMap_eq_zero hx ht0 ht1,
    exists_iterate_backwardGaussMap_eq_zero_of_mem_range hx⟩

/-! ### Proposition 3.4: Right-Spine Denominators and Density on the Unit Circle -/

private lemma geom_sum_monic (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (Polynomial.X : ℚ[X]) ^ j).Monic := by
  rw [Finset.sum_range_succ, add_comm]
  refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_)
  rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (WithBot.natCast_ne_bot m))]
  intro j hj; rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)

/-- Right-spine formula `Φ₁^n(1 / (X + 1)) = 1 / ∑_{j=0}^{n+1} X^j` in `RatFunc ℚ`. -/
theorem backwardTreeRatFunc_rightSpine (n : ℕ) :
    backwardTreeRatFunc (List.replicate n true) =
      1 / algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, backwardTreeRatFunc_nil, backwardRootRatFunc_eq,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
      map_add, map_one, RatFunc.algebraMap_X]
    rw [add_comm]
  | succ n ih =>
    simp only [List.replicate_succ, backwardTreeRatFunc_cons_true, backwardPhi1RatFunc_apply, ih]
    have hsum_ne : algebraMap ℚ[X] (RatFunc ℚ)
        (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (geom_sum_monic (n + 1)).ne_zero
    have hsum_succ : (∑ j ∈ Finset.range (n + 3), (Polynomial.X : ℚ[X]) ^ j) =
        Polynomial.X * (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ']
    have hsucc_ne : (RatFunc.X : RatFunc ℚ) *
        algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) + 1 ≠ 0 := by
      have h0 := RatFunc.algebraMap_ne_zero (geom_sum_monic (n + 2)).ne_zero
      rwa [hsum_succ, map_add, map_mul, map_one, RatFunc.algebraMap_X] at h0
    have hden_ne : (RatFunc.X : RatFunc ℚ) +
        1 / algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) ≠ 0 := by
      rw [show (RatFunc.X : RatFunc ℚ) +
          1 / algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) =
          ((RatFunc.X : RatFunc ℚ) *
            algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) + 1) /
            algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j) by
        field_simp [hsum_ne]]
      exact div_ne_zero hsucc_ne hsum_ne
    rw [hsum_succ, map_add, map_mul, map_one, RatFunc.algebraMap_X]; field_simp [hsum_ne, hden_ne]

private lemma denom_one_div_monic {K : Type*} [Field K] {q : K[X]} (hq : q.Monic) :
    (algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) q).denom = q := by
  classical
  rw [RatFunc.denom_div (1 : K[X]) hq.ne_zero]
  have hunit : IsUnit (GCDMonoid.gcd (1 : K[X]) q) :=
    isUnit_of_dvd_one (GCDMonoid.gcd_dvd_left 1 q)
  have hmul : GCDMonoid.gcd (1 : K[X]) q * (q / GCDMonoid.gcd (1 : K[X]) q) = q :=
    EuclideanDomain.mul_div_cancel' hunit.ne_zero (GCDMonoid.gcd_dvd_right 1 q)
  have hq_ne : q / GCDMonoid.gcd (1 : K[X]) q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact hq.ne_zero hmul.symm
  have hCu : IsUnit (Polynomial.C (q / GCDMonoid.gcd (1 : K[X]) q).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)).isUnit
  have hassoc : Associated (Polynomial.C (q / GCDMonoid.gcd (1 : K[X]) q).leadingCoeff⁻¹ *
      (q / GCDMonoid.gcd (1 : K[X]) q)) q :=
    (associated_unit_mul_left _ _ hCu).trans
      ⟨hunit.unit, by rw [IsUnit.unit_spec, mul_comm, hmul]⟩
  have hmon : (Polynomial.C (q / GCDMonoid.gcd (1 : K[X]) q).leadingCoeff⁻¹ *
      (q / GCDMonoid.gcd (1 : K[X]) q)).Monic := by
    rw [← RatFunc.denom_div (1 : K[X]) hq.ne_zero]; exact RatFunc.monic_denom _
  exact Polynomial.eq_of_monic_of_associated hmon hq hassoc

/-- Exact denominator `RatFunc.denom` of the right-spine vertex `List.replicate n true`. -/
theorem denom_backwardTreeRatFunc_rightSpine (n : ℕ) :
    (backwardTreeRatFunc (List.replicate n true)).denom =
      ∑ j ∈ Finset.range (n + 2), Polynomial.X ^ j := by
  rw [backwardTreeRatFunc_rightSpine n, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))]
  exact denom_one_div_monic (geom_sum_monic (n + 1))

private lemma geom_sum_mul_sub_one (ζ : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range m, ζ ^ j) * (ζ - 1) = ζ ^ m - 1 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- Every `(n + 2)`-th root of unity `exp(2 π i k / (n + 2))` (`1 ≤ k ≤ n + 1`) lies on the unit
circle and is a root of `∑_{j=0}^{n+1} X^j`. -/
theorem isRoot_rightSpineDenom_rootOfUnity (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ))
    ζ ∈ Metric.sphere (0 : ℂ) 1 ∧
      (∑ j ∈ Finset.range (n + 2), (Polynomial.X : ℂ[X]) ^ j).eval ζ = 0 := by
  intro ζ
  have hn2_ne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ)) =
      (((2 * Real.pi * (k : ℝ) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]; dsimp [ζ]; rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne_one : ζ ≠ 1 := by
    rw [ne_eq]; dsimp [ζ]; rw [Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩; have him := congr_arg Complex.im hm
    rw [harg, show ((m : ℤ) * (2 * Real.pi * Complex.I) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hk_eq : (k : ℝ) = (m : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      field_simp [hn2_pos.ne'] at him; nlinarith [him]
    have hm_int : (k : ℤ) = m * ((n + 2 : ℕ) : ℤ) := by exact_mod_cast hk_eq
    have hm_pos : 0 < m := by
      nlinarith [Int.ofNat_lt.mpr hk1, show (0 : ℤ) < ((n + 2 : ℕ) : ℤ) by omega]
    have : ((n + 2 : ℕ) : ℤ) ≤ m * ((n + 2 : ℕ) : ℤ) := by nlinarith
    omega
  have hpow : ζ ^ (n + 2) = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [show ((n + 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ)) =
        (k : ℤ) * (2 * Real.pi * Complex.I) by field_simp [hn2_ne]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨hnorm, ?_⟩
  rw [Polynomial.eval_geom_sum]
  have hgeom := geom_sum_mul_sub_one ζ (n + 2); rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne_one)

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hsub : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- Complex roots of denominators `(backwardTreeRatFunc w).denom` of vertices in the backward
Farey polynomial tree are dense on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem dense_backwardDenominatorRoots_unitCircle :
    Dense {z : Metric.sphere (0 : ℂ) 1 |
      ∃ w : List Bool,
        ((backwardTreeRatFunc w).denom.map (algebraMap ℚ ℂ)).eval (z : ℂ) = 0} := by
  rw [Metric.dense_iff]
  intro z ε hε
  set θ : ℝ := Complex.arg (z : ℂ)
  have harg : (z : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ), mem_sphere_zero_iff_norm.mp z.2]; simp [θ]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ε)
  set M := max N 2
  have hM_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set unit : ℝ := 2 * Real.pi / ((M + 2 : ℕ) : ℝ)
  have hunit : 0 < unit := div_pos h2pi hM_pos
  have hstep : unit < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hN' : 2 * Real.pi < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hNM : (N : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (le_max_left N 2) (Nat.le_add_right M 2)
    nlinarith
  set m0 : ℤ := ⌊θ / (2 * Real.pi)⌋; set φ : ℝ := θ - (m0 : ℝ) * (2 * Real.pi)
  have hφ0 : 0 ≤ φ := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))]
  have hφ2pi : φ < 2 * Real.pi := by
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
  set k0 : ℕ := Int.toNat ⌊φ / unit⌋
  have hk0_cast : (k0 : ℝ) = (⌊φ / unit⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hφ0 hunit.le))
  have hk0_le : k0 ≤ M + 1 := by
    have hfl_lt : (k0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by
      rw [hk0_cast]
      calc (⌊φ / unit⌋ : ℝ) ≤ φ / unit := Int.floor_le _
        _ < (2 * Real.pi) / unit := div_lt_div_of_pos_right hφ2pi hunit
        _ = ((M + 2 : ℕ) : ℝ) := by dsimp [unit]; field_simp [h2pi.ne']
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hfl_lt)
  set k : ℕ := max 1 k0
  have hroot := isRoot_rightSpineDenom_rootOfUnity M k (le_max_left 1 k0)
    (max_le (by omega) hk0_le)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((M + 2 : ℕ) : ℂ))
  have heval_denom : ((backwardTreeRatFunc (List.replicate M true)).denom.map
      (algebraMap ℚ ℂ)).eval ζ = 0 := by
    rw [denom_backwardTreeRatFunc_rightSpine M, Polynomial.map_sum]
    simpa only [Polynomial.map_pow, Polynomial.map_X] using hroot.2
  refine ⟨⟨ζ, hroot.1⟩, ?_, ⟨List.replicate M true, heval_denom⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Complex.dist_eq]; dsimp only
  have hz_eq : (z : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [harg, show (θ : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + (m0 : ℤ) * (2 * Real.pi * Complex.I) by
      rw [show θ = φ + (m0 : ℝ) * (2 * Real.pi) by ring]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hζ_eq : ζ = Complex.exp (((k : ℝ) * unit : ℝ) * Complex.I) := by
    dsimp [ζ, unit]; congr 1; push_cast; ring
  have hlow : (k0 : ℝ) * unit ≤ φ := by
    rw [hk0_cast]; exact (le_div_iff₀ hunit).mp (Int.floor_le _)
  have hhigh : φ < ((k0 : ℝ) + 1) * unit := by
    rw [hk0_cast]; exact (div_lt_iff₀ hunit).mp (Int.lt_floor_add_one _)
  have hdiff_angle : |(k : ℝ) * unit - φ| < ε := by
    by_cases hk0_zero : k0 = 0
    · have hk1 : (k : ℝ) = 1 := by simp [k, hk0_zero]
      have hφ_lt : φ < unit := by simpa [hk0_zero] using hhigh
      rw [hk1, one_mul, abs_lt]; refine ⟨by linarith, by linarith⟩
    · have hkeq : (k : ℝ) = (k0 : ℝ) := by
        simp [k, Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr hk0_zero)]
      rw [hkeq, abs_lt]; refine ⟨by linarith, by linarith⟩
  rw [hz_eq, hζ_eq]; exact lt_of_le_of_lt (norm_exp_ofReal_mul_I_sub_le _ _) hdiff_angle

/-- Erratum counterexample: the proof formula `exp(k π i / n)` at `n = 1, k = 1` evaluates
to `-1`, which is not a root of `(backwardTreeRatFunc [true]).denom = 1 + X + X^2`. -/
theorem printed_rightSpine_root_formula_false :
    let ζ : ℂ := Complex.exp (Real.pi * Complex.I * (1 : ℂ) / (1 : ℂ))
    ζ = -1 ∧
      ((backwardTreeRatFunc (List.replicate 1 true)).denom.map (algebraMap ℚ ℂ)).eval ζ = 1 ∧
      ((backwardTreeRatFunc (List.replicate 1 true)).denom.map (algebraMap ℚ ℂ)).eval ζ ≠ 0 := by
  intro ζ
  have hζ : ζ = -1 := by dsimp [ζ]; simp [Complex.exp_pi_mul_I]
  have heval : ((backwardTreeRatFunc (List.replicate 1 true)).denom.map
      (algebraMap ℚ ℂ)).eval ζ = 1 := by
    rw [hζ, denom_backwardTreeRatFunc_rightSpine 1, Polynomial.map_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_geom_sum]
    norm_num [Finset.sum_range_succ]
  exact ⟨hζ, heval, by rw [heval]; exact one_ne_zero⟩

end Papers.arxiv_2512_11595
