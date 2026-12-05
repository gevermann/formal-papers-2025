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
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.PNat.Notation
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.MeasureTheory.Function.Floor

/-!
# Forward Farey Polynomial Tree and $x$-Continued Fractions (`arXiv:2512.11595`)

Formalizes Sections 1 and 2.1 (up to Proposition 2.5 and the $F_x$/$T_x$ speed-up identity) of
Niels Langeveld and David Ralston, *On a tree of rational functions related to continued
fractions* (`arXiv:2512.11595v1`), proved under standard Lean axioms.

## Main declarations

* `evalIntPoly`, `evalIntRat`, `toRatFuncQ`: Polynomial and rational-function evaluation.
* `forwardPhi0`, `forwardPhi1`, `forwardRoot`, `forwardVertex`, `forwardTreeRatFunc`,
  `evalForwardTree`: Forward Farey polynomial tree (`\label{eqn: Phi}`, `\label{fig:FareyPoly}`).
* `IsReducedFareyPair`, `forwardVertex_props`: Proposition 2.5 vertex polynomial invariant.
* `forwardBracket`, `pathToCFWord`, `cfWordToPath`, `exists_forwardVertex_eq_forwardBracket`:
  Bracket representation `[a₁, ..., aₖ]_x` (`\label{eqn: vertex labels}`) and path encoding.
* `evalRat_forwardPhi1_iter_one`, `evalRat_forwardPhi1_iter_phi0`,
  `toRatFuncQ_forwardPhi1_iter_one`, `toRatFuncQ_forwardPhi1_iter_phi0`: Closed-form vertex
  evaluation (`Lemma 2.2`, `\label{lem: CF notation for vertices}`).
* `forwardFareyMap`, `forwardGaussMap`, `forwardDigit`, `forwardGaussMap_eq_farey_iter`:
  Slow $x$-Farey map (`\label{eq:F_x}`), fast $x$-Gauss map (`\label{eq:T_x}`), speed-up
  identity (`\label{eqn: N-CF functional}`), and finite $T_x$-expansions on vertices.
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial MeasureTheory Filter Set

/-! ### Polynomial and rational-function evaluation helpers -/

/-- Real evaluation of an integer polynomial `p : ℤ[X]` at `x : ℝ`. -/
noncomputable def evalIntPoly (p : ℤ[X]) (x : ℝ) : ℝ := (p.map (Int.castRingHom ℝ)).eval x

theorem evalIntPoly_def :
    evalIntPoly = fun (p : ℤ[X]) (x : ℝ) ↦ (p.map (Int.castRingHom ℝ)).eval x := by rfl
theorem evalIntPoly_apply (p : ℤ[X]) (x : ℝ) :
    evalIntPoly p x = (p.map (Int.castRingHom ℝ)).eval x := by rfl
@[simp] theorem evalIntPoly_zero (x : ℝ) : evalIntPoly 0 x = 0 := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_one (x : ℝ) : evalIntPoly 1 x = 1 := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_X (x : ℝ) : evalIntPoly X x = x := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_intCast (n : ℤ) (x : ℝ) : evalIntPoly (n : ℤ[X]) x = (n : ℝ) := by
  simp [evalIntPoly]
theorem evalIntPoly_C (n : ℤ) (x : ℝ) : evalIntPoly (C n) x = (n : ℝ) := by
  simp [evalIntPoly]
@[simp] theorem evalIntPoly_add (p q : ℤ[X]) (x : ℝ) :
    evalIntPoly (p + q) x = evalIntPoly p x + evalIntPoly q x := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_neg (p : ℤ[X]) (x : ℝ) :
    evalIntPoly (-p) x = -evalIntPoly p x := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_sub (p q : ℤ[X]) (x : ℝ) :
    evalIntPoly (p - q) x = evalIntPoly p x - evalIntPoly q x := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_mul (p q : ℤ[X]) (x : ℝ) :
    evalIntPoly (p * q) x = evalIntPoly p x * evalIntPoly q x := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_pow (p : ℤ[X]) (n : ℕ) (x : ℝ) :
    evalIntPoly (p ^ n) x = evalIntPoly p x ^ n := by simp [evalIntPoly]
@[simp] theorem evalIntPoly_at_zero (p : ℤ[X]) : evalIntPoly p 0 = ((p.eval 0 : ℤ) : ℝ) := by
  rw [evalIntPoly_apply, Polynomial.eval_zero_map]; rfl

theorem X_mul_divX_eq_of_eval_zero {p : ℤ[X]} (hp0 : p.eval 0 = 0) : X * p.divX = p := by
  have hc0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  simpa [hc0] using p.X_mul_divX_add

theorem evalIntPoly_X_mul_divX {p : ℤ[X]} (hp0 : p.eval 0 = 0) (x : ℝ) :
    x * evalIntPoly p.divX x = evalIntPoly p x := by
  calc x * evalIntPoly p.divX x = evalIntPoly (X * p.divX) x := by simp
    _ = evalIntPoly p x := by rw [X_mul_divX_eq_of_eval_zero hp0]

theorem evalIntPoly_divX {p : ℤ[X]} (hp0 : p.eval 0 = 0) {x : ℝ} (hx : x ≠ 0) :
    evalIntPoly p.divX x = evalIntPoly p x / x := by
  rw [← evalIntPoly_X_mul_divX hp0 x, mul_div_cancel_left₀ _ hx]

/-- Rational evaluation `p(x) / q(x)` of `(p, q) : ℤ[X] × ℤ[X]`. -/
noncomputable def evalIntRat (pq : ℤ[X] × ℤ[X]) (x : ℝ) : ℝ :=
  evalIntPoly pq.1 x / evalIntPoly pq.2 x

theorem evalIntRat_def :
    evalIntRat = fun (pq : ℤ[X] × ℤ[X]) (x : ℝ) ↦ evalIntPoly pq.1 x / evalIntPoly pq.2 x := by
  rfl
@[simp] theorem evalIntRat_apply (pq : ℤ[X] × ℤ[X]) (x : ℝ) :
    evalIntRat pq x = evalIntPoly pq.1 x / evalIntPoly pq.2 x := by rfl

/-- Canonical embedding of an integer polynomial pair `(p, q)` into `RatFunc ℚ`. -/
noncomputable def toRatFuncQ (pq : ℤ[X] × ℤ[X]) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (pq.1.map (Int.castRingHom ℚ)) /
    algebraMap ℚ[X] (RatFunc ℚ) (pq.2.map (Int.castRingHom ℚ))

theorem toRatFuncQ_def :
    toRatFuncQ = fun (pq : ℤ[X] × ℤ[X]) ↦
      algebraMap ℚ[X] (RatFunc ℚ) (pq.1.map (Int.castRingHom ℚ)) /
        algebraMap ℚ[X] (RatFunc ℚ) (pq.2.map (Int.castRingHom ℚ)) := by rfl
@[simp] theorem toRatFuncQ_apply (pq : ℤ[X] × ℤ[X]) :
    toRatFuncQ pq =
      algebraMap ℚ[X] (RatFunc ℚ) (pq.1.map (Int.castRingHom ℚ)) /
        algebraMap ℚ[X] (RatFunc ℚ) (pq.2.map (Int.castRingHom ℚ)) := by rfl

/-! ### Forward Farey polynomial tree -/

/-- Left offspring operator `Φ₀` on integer polynomial pairs. -/
noncomputable def forwardPhi0 (pq : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
  if pq.1.eval 0 = 0 then (pq.2, pq.2 + pq.1.divX) else (X * pq.2, X * pq.2 + pq.1)

theorem forwardPhi0_def :
    forwardPhi0 = fun pq ↦
      if pq.1.eval 0 = 0 then (pq.2, pq.2 + pq.1.divX) else (X * pq.2, X * pq.2 + pq.1) := by
  rfl
theorem forwardPhi0_apply (pq : ℤ[X] × ℤ[X]) :
    forwardPhi0 pq =
      if pq.1.eval 0 = 0 then (pq.2, pq.2 + pq.1.divX) else (X * pq.2, X * pq.2 + pq.1) := by
  rfl
@[simp] theorem forwardPhi0_of_eval_zero {pq : ℤ[X] × ℤ[X]} (hp : pq.1.eval 0 = 0) :
    forwardPhi0 pq = (pq.2, pq.2 + pq.1.divX) := by rw [forwardPhi0_apply, ite_eq_left]; exact hp
@[simp] theorem forwardPhi0_of_eval_ne_zero {pq : ℤ[X] × ℤ[X]} (hp : pq.1.eval 0 ≠ 0) :
    forwardPhi0 pq = (X * pq.2, X * pq.2 + pq.1) := by
  rw [forwardPhi0_apply, ite_eq_right]; exact hp

/-- Right offspring operator `Φ₁` on integer polynomial pairs. -/
noncomputable def forwardPhi1 (pq : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
  if pq.1.eval 0 = 0 then (pq.1, pq.2 + pq.1.divX) else (X * pq.1, X * pq.2 + pq.1)

theorem forwardPhi1_def :
    forwardPhi1 = fun pq ↦
      if pq.1.eval 0 = 0 then (pq.1, pq.2 + pq.1.divX) else (X * pq.1, X * pq.2 + pq.1) := by
  rfl
theorem forwardPhi1_apply (pq : ℤ[X] × ℤ[X]) :
    forwardPhi1 pq =
      if pq.1.eval 0 = 0 then (pq.1, pq.2 + pq.1.divX) else (X * pq.1, X * pq.2 + pq.1) := by
  rfl
@[simp] theorem forwardPhi1_of_eval_zero {pq : ℤ[X] × ℤ[X]} (hp : pq.1.eval 0 = 0) :
    forwardPhi1 pq = (pq.1, pq.2 + pq.1.divX) := by rw [forwardPhi1_apply, ite_eq_left]; exact hp
@[simp] theorem forwardPhi1_of_eval_ne_zero {pq : ℤ[X] × ℤ[X]} (hp : pq.1.eval 0 ≠ 0) :
    forwardPhi1 pq = (X * pq.1, X * pq.2 + pq.1) := by
  rw [forwardPhi1_apply, ite_eq_right]; exact hp

/-- Root vertex `(X, X + 1)` of the forward Farey polynomial tree. -/
noncomputable def forwardRoot : ℤ[X] × ℤ[X] := (X, X + 1)

theorem forwardRoot_def : forwardRoot = (X, X + 1) := by rfl
@[simp] theorem forwardRoot_fst : forwardRoot.1 = X := by rfl
@[simp] theorem forwardRoot_snd : forwardRoot.2 = X + 1 := by rfl

/-- Vertex `(p, q)` of the forward Farey polynomial tree along binary path `w`. -/
noncomputable def forwardVertex : List Bool → ℤ[X] × ℤ[X]
  | [] => forwardRoot
  | false :: w => forwardPhi0 (forwardVertex w)
  | true :: w => forwardPhi1 (forwardVertex w)

theorem forwardVertex_def :
    forwardVertex = fun w ↦ match w with
      | [] => forwardRoot
      | false :: w => forwardPhi0 (forwardVertex w)
      | true :: w => forwardPhi1 (forwardVertex w) := by
  funext w; cases w with | nil => rfl | cons b w => cases b <;> rfl
@[simp] theorem forwardVertex_nil : forwardVertex [] = forwardRoot := by rfl
@[simp] theorem forwardVertex_cons_false (w : List Bool) :
    forwardVertex (false :: w) = forwardPhi0 (forwardVertex w) := by rfl
@[simp] theorem forwardVertex_cons_true (w : List Bool) :
    forwardVertex (true :: w) = forwardPhi1 (forwardVertex w) := by rfl

/-- Rational function `p(x) / q(x) ∈ RatFunc ℚ` at binary path `w`. -/
noncomputable def forwardTreeRatFunc (w : List Bool) : RatFunc ℚ := toRatFuncQ (forwardVertex w)

theorem forwardTreeRatFunc_def :
    forwardTreeRatFunc = fun w ↦ toRatFuncQ (forwardVertex w) := by rfl
@[simp] theorem forwardTreeRatFunc_apply (w : List Bool) :
    forwardTreeRatFunc w = toRatFuncQ (forwardVertex w) := by rfl

/-- Real evaluation `v(x)` at `x : ℝ` of vertex `w` in the forward Farey polynomial tree. -/
noncomputable def evalForwardTree (x : ℝ) (w : List Bool) : ℝ := evalIntRat (forwardVertex w) x

theorem evalForwardTree_def :
    evalForwardTree = fun x w ↦ evalIntRat (forwardVertex w) x := by rfl
@[simp] theorem evalForwardTree_apply (x : ℝ) (w : List Bool) :
    evalForwardTree x w = evalIntRat (forwardVertex w) x := by rfl

theorem evalIntPoly_nonneg_pos_forwardPhi0 {pq : ℤ[X] × ℤ[X]} {x : ℝ} (hx : 0 < x)
    (hp : 0 ≤ evalIntPoly pq.1 x) (hq : 0 < evalIntPoly pq.2 x) :
    0 ≤ evalIntPoly (forwardPhi0 pq).1 x ∧ 0 < evalIntPoly (forwardPhi0 pq).2 x := by
  by_cases hp0 : pq.1.eval 0 = 0
  · have hdiv := nonneg_of_mul_nonneg_right ((evalIntPoly_X_mul_divX hp0 x).symm ▸ hp) hx
    simp only [forwardPhi0_of_eval_zero hp0, evalIntPoly_add]; exact ⟨hq.le, by linarith⟩
  · simp only [forwardPhi0_of_eval_ne_zero hp0, evalIntPoly_mul, evalIntPoly_X, evalIntPoly_add]
    exact ⟨mul_nonneg hx.le hq.le, by nlinarith⟩

theorem evalIntPoly_nonneg_pos_forwardPhi1 {pq : ℤ[X] × ℤ[X]} {x : ℝ} (hx : 0 < x)
    (hp : 0 ≤ evalIntPoly pq.1 x) (hq : 0 < evalIntPoly pq.2 x) :
    0 ≤ evalIntPoly (forwardPhi1 pq).1 x ∧ 0 < evalIntPoly (forwardPhi1 pq).2 x := by
  by_cases hp0 : pq.1.eval 0 = 0
  · have hdiv := nonneg_of_mul_nonneg_right ((evalIntPoly_X_mul_divX hp0 x).symm ▸ hp) hx
    simp only [forwardPhi1_of_eval_zero hp0, evalIntPoly_add]; exact ⟨hp, by linarith⟩
  · simp only [forwardPhi1_of_eval_ne_zero hp0, evalIntPoly_mul, evalIntPoly_X, evalIntPoly_add]
    exact ⟨mul_nonneg hx.le hp, by nlinarith⟩

theorem evalIntPoly_nonneg_pos_forwardPhi1_iter {pq : ℤ[X] × ℤ[X]} {x : ℝ} (hx : 0 < x)
    (hp : 0 ≤ evalIntPoly pq.1 x) (hq : 0 < evalIntPoly pq.2 x) (n : ℕ) :
    0 ≤ evalIntPoly (forwardPhi1^[n] pq).1 x ∧ 0 < evalIntPoly (forwardPhi1^[n] pq).2 x := by
  induction n with
  | zero => exact ⟨hp, hq⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact evalIntPoly_nonneg_pos_forwardPhi1 hx ih.1 ih.2

theorem evalIntRat_forwardPhi0 {pq : ℤ[X] × ℤ[X]} {x : ℝ} (hx : x ≠ 0)
    (hq : evalIntPoly pq.2 x ≠ 0) (hden : x + evalIntRat pq x ≠ 0) :
    evalIntRat (forwardPhi0 pq) x = x / (x + evalIntRat pq x) := by
  have hxq : x * evalIntPoly pq.2 x + evalIntPoly pq.1 x ≠ 0 := by
    intro h0; apply hden; rw [evalIntRat_apply]; field_simp [hq]; rw [mul_zero]; exact h0
  by_cases hp0 : pq.1.eval 0 = 0
  · have hpx := evalIntPoly_X_mul_divX hp0 x
    have hq' : evalIntPoly pq.2 x + evalIntPoly pq.1.divX x ≠ 0 :=
      fun h0 ↦ hxq (by rw [← hpx]; linear_combination x * h0)
    simp only [forwardPhi0_of_eval_zero hp0, evalIntRat_apply, evalIntPoly_add]
    rw [← hpx]; field_simp [hx, hq, hq', hxq]
  · simp only [forwardPhi0_of_eval_ne_zero hp0, evalIntRat_apply, evalIntPoly_mul, evalIntPoly_X,
      evalIntPoly_add]; field_simp [hq, hxq]

theorem evalIntRat_forwardPhi1 {pq : ℤ[X] × ℤ[X]} {x : ℝ} (hx : x ≠ 0)
    (hq : evalIntPoly pq.2 x ≠ 0) (hden : x + evalIntRat pq x ≠ 0) :
    evalIntRat (forwardPhi1 pq) x = x * evalIntRat pq x / (x + evalIntRat pq x) := by
  have hxq : x * evalIntPoly pq.2 x + evalIntPoly pq.1 x ≠ 0 := by
    intro h0; apply hden; rw [evalIntRat_apply]; field_simp [hq]; rw [mul_zero]; exact h0
  by_cases hp0 : pq.1.eval 0 = 0
  · have hpx := evalIntPoly_X_mul_divX hp0 x
    have hq' : evalIntPoly pq.2 x + evalIntPoly pq.1.divX x ≠ 0 :=
      fun h0 ↦ hxq (by rw [← hpx]; linear_combination x * h0)
    simp only [forwardPhi1_of_eval_zero hp0, evalIntRat_apply, evalIntPoly_add]
    rw [← hpx]; field_simp [hx, hq, hq', hxq]
  · simp only [forwardPhi1_of_eval_ne_zero hp0, evalIntRat_apply, evalIntPoly_mul, evalIntPoly_X,
      evalIntPoly_add]; field_simp [hq, hxq]

theorem forwardVertex_fig1_levels :
    forwardVertex [] = (X, X + 1) ∧ forwardVertex [true] = (X, X + 2) ∧
    forwardVertex [false] = (X + 1, X + 2) ∧ forwardVertex [true, true] = (X, X + 3) ∧
    forwardVertex [false, true] = (X + 2, X + 3) ∧
    forwardVertex [true, false] = (X ^ 2 + X, X ^ 2 + 3 * X + 1) ∧
    forwardVertex [false, false] = (X ^ 2 + 2 * X, X ^ 2 + 3 * X + 1) := by
  have hdivX : (X : ℤ[X]).divX = 1 := by simpa using Polynomial.divX_X_pow (R := ℤ) (n := 1)
  have hx0 : (X : ℤ[X]).eval 0 = 0 := by simp
  have hx1 : (X + 1 : ℤ[X]).eval 0 ≠ 0 := by simp
  have h0 : forwardVertex [] = (X, X + 1) := by simp [forwardRoot_def]
  have ht : forwardVertex [true] = (X, X + 2) := by
    rw [forwardVertex_cons_true, h0, forwardPhi1_of_eval_zero (pq := (X, X + 1)) hx0, hdivX]
    exact Prod.ext rfl (by ring)
  have hf : forwardVertex [false] = (X + 1, X + 2) := by
    rw [forwardVertex_cons_false, h0, forwardPhi0_of_eval_zero (pq := (X, X + 1)) hx0, hdivX]
    exact Prod.ext rfl (by ring)
  refine ⟨h0, ht, hf, ?_, ?_, ?_, ?_⟩
  · rw [forwardVertex_cons_true, ht, forwardPhi1_of_eval_zero (pq := (X, X + 2)) hx0, hdivX]
    exact Prod.ext rfl (by ring)
  · rw [forwardVertex_cons_false, ht, forwardPhi0_of_eval_zero (pq := (X, X + 2)) hx0, hdivX]
    exact Prod.ext rfl (by ring)
  · rw [forwardVertex_cons_true, hf, forwardPhi1_of_eval_ne_zero (pq := (X + 1, X + 2)) hx1]
    exact Prod.ext (by ring) (by ring)
  · rw [forwardVertex_cons_false, hf, forwardPhi0_of_eval_ne_zero (pq := (X + 1, X + 2)) hx1]
    exact Prod.ext (by ring) (by ring)

/-! ### Elementary vertex properties -/

/-- Structural invariant on `(p, q) : ℤ[X] × ℤ[X]` preserved by `forwardPhi0` and `forwardPhi1`. -/
def IsReducedFareyPair (pq : ℤ[X] × ℤ[X]) : Prop :=
  pq.1.natDegree = pq.2.natDegree ∧ 1 ≤ pq.2.natDegree ∧ pq.1.Monic ∧ pq.2.Monic ∧
  0 ≤ pq.1.coeff 0 ∧ (∀ i, 1 ≤ i → i ≤ pq.1.natDegree → 0 < pq.1.coeff i) ∧
  (∀ i, i ≤ pq.2.natDegree → 0 < pq.2.coeff i) ∧
  (∀ i, i < pq.2.natDegree → pq.1.coeff i < pq.2.coeff i)

theorem IsReducedFareyPair_def :
    IsReducedFareyPair = fun pq ↦
      pq.1.natDegree = pq.2.natDegree ∧ 1 ≤ pq.2.natDegree ∧ pq.1.Monic ∧ pq.2.Monic ∧
      0 ≤ pq.1.coeff 0 ∧ (∀ i, 1 ≤ i → i ≤ pq.1.natDegree → 0 < pq.1.coeff i) ∧
      (∀ i, i ≤ pq.2.natDegree → 0 < pq.2.coeff i) ∧
      (∀ i, i < pq.2.natDegree → pq.1.coeff i < pq.2.coeff i) := by rfl

theorem IsReducedFareyPair_iff (pq : ℤ[X] × ℤ[X]) :
    IsReducedFareyPair pq ↔
      pq.1.natDegree = pq.2.natDegree ∧ 1 ≤ pq.2.natDegree ∧ pq.1.Monic ∧ pq.2.Monic ∧
      0 ≤ pq.1.coeff 0 ∧ (∀ i, 1 ≤ i → i ≤ pq.1.natDegree → 0 < pq.1.coeff i) ∧
      (∀ i, i ≤ pq.2.natDegree → 0 < pq.2.coeff i) ∧
      (∀ i, i < pq.2.natDegree → pq.1.coeff i < pq.2.coeff i) := by rw [IsReducedFareyPair_def]

namespace IsReducedFareyPair

theorem natDegree_eq {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) :
    pq.1.natDegree = pq.2.natDegree := (IsReducedFareyPair_iff pq).mp h |>.1
theorem one_le_natDegree {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) :
    1 ≤ pq.2.natDegree := (IsReducedFareyPair_iff pq).mp h |>.2.1
theorem monic_fst {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) : pq.1.Monic :=
  (IsReducedFareyPair_iff pq).mp h |>.2.2.1
theorem monic_snd {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) : pq.2.Monic :=
  (IsReducedFareyPair_iff pq).mp h |>.2.2.2.1
theorem coeff_snd_pos {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) {i : ℕ}
    (hi : i ≤ pq.2.natDegree) : 0 < pq.2.coeff i :=
  (IsReducedFareyPair_iff pq).mp h |>.2.2.2.2.2.2.1 i hi
theorem coeff_lt {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) {i : ℕ}
    (hi : i < pq.2.natDegree) : pq.1.coeff i < pq.2.coeff i :=
  (IsReducedFareyPair_iff pq).mp h |>.2.2.2.2.2.2.2 i hi

theorem coeff_fst_nonneg {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) (i : ℕ) :
    0 ≤ pq.1.coeff i := by
  have h' := (IsReducedFareyPair_iff pq).mp h
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h'.2.2.2.2.1
  · by_cases hi : i ≤ pq.1.natDegree
    · exact (h'.2.2.2.2.2.1 i hi0 hi).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]

theorem eval_fst_zero_eq_or_pos {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) :
    pq.1.eval 0 = 0 ∨ 0 < pq.1.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact (eq_or_lt_of_le (h.coeff_fst_nonneg 0)).imp Eq.symm id

theorem eval_snd_zero_pos {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) : 0 < pq.2.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h.coeff_snd_pos (Nat.zero_le _)

theorem evalIntPoly_pos {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) {x : ℝ} (hx : 0 < x) :
    0 < evalIntPoly pq.1 x ∧ 0 < evalIntPoly pq.2 x := by
  have hpos : ∀ r : ℤ[X], r.Monic → (∀ i, 0 ≤ r.coeff i) → 0 < evalIntPoly r x := by
    intro r hr hnn
    have hdeg := Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective) r
    rw [evalIntPoly_apply, Polynomial.eval_eq_sum_range, hdeg]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨r.natDegree, Finset.self_mem_range_succ _, ?_⟩
    · simpa [Polynomial.coeff_map] using mul_nonneg (Int.cast_nonneg (hnn i)) (pow_nonneg hx.le i)
    · have hc : (r.map (Int.castRingHom ℝ)).coeff r.natDegree = 1 := by
        simp [Polynomial.coeff_map, hr.coeff_natDegree]
      rw [hc, one_mul]; exact pow_pos hx _
  exact ⟨hpos pq.1 h.monic_fst h.coeff_fst_nonneg, hpos pq.2 h.monic_snd fun i ↦ by
    by_cases hi : i ≤ pq.2.natDegree
    · exact (h.coeff_snd_pos hi).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]⟩

theorem evalIntRat_mem_Ioo {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq)
    {x : ℝ} (hx : 0 < x) : evalIntRat pq x ∈ Set.Ioo 0 1 := by
  obtain ⟨hp, hq⟩ := h.evalIntPoly_pos hx
  rw [evalIntRat_apply, Set.mem_Ioo, div_lt_one hq]
  refine ⟨div_pos hp hq, ?_⟩
  rw [← sub_pos, ← evalIntPoly_sub, evalIntPoly_apply, Polynomial.eval_eq_sum_range]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  · have hci : 0 ≤ (pq.2 - pq.1).coeff i := by
      rw [Polynomial.coeff_sub]
      rcases lt_trichotomy i pq.2.natDegree with hi | rfl | hi
      · exact sub_nonneg.mpr (h.coeff_lt hi).le
      · rw [h.monic_snd.coeff_natDegree, ← h.natDegree_eq, h.monic_fst.coeff_natDegree, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi,
          Polynomial.coeff_eq_zero_of_natDegree_lt (h.natDegree_eq ▸ hi), sub_self]
    simpa [Polynomial.coeff_map] using mul_nonneg (Int.cast_nonneg hci) (pow_nonneg hx.le i)
  · have h0' : (0 : ℝ) < ((pq.2.coeff 0 - pq.1.coeff 0 : ℤ) : ℝ) := by
      exact_mod_cast sub_pos.mpr (h.coeff_lt h.one_le_natDegree)
    simpa [Polynomial.coeff_map, Polynomial.coeff_sub] using h0'

private theorem deg_monic_of_le_one {r : ℤ[X]} (n : ℕ) (hle : r.natDegree ≤ n)
    (h1 : r.coeff n = 1) : r.natDegree = n ∧ r.Monic :=
  ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [h1]),
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hle h1⟩

private theorem add_divX_deg_monic {p q : ℤ[X]} (hdeg : p.natDegree = q.natDegree)
    (hq : q.Monic) : (q + p.divX).natDegree = q.natDegree ∧ (q + p.divX).Monic :=
  deg_monic_of_le_one q.natDegree (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [Polynomial.coeff_add, Polynomial.coeff_divX, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ Nat.lt_succ_of_lt hk), add_zero])
    (by rw [Polynomial.coeff_add, Polynomial.coeff_divX, hq.coeff_natDegree,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ Nat.lt_succ_self _), add_zero])

private theorem X_mul_deg_monic {r : ℤ[X]} (hr : r.Monic) :
    (X * r).natDegree = r.natDegree + 1 ∧ (X * r).Monic :=
  deg_monic_of_le_one (r.natDegree + 1) (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    cases k with | zero => simp | succ m =>
      rw [Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.succ_lt_succ_iff.mp hk)])
    (by rw [Polynomial.coeff_X_mul, hr.coeff_natDegree])

private theorem X_mul_add_deg_monic {p q : ℤ[X]} (hdeg : p.natDegree = q.natDegree)
    (hq : q.Monic) : (X * q + p).natDegree = q.natDegree + 1 ∧ (X * q + p).Monic :=
  deg_monic_of_le_one (q.natDegree + 1) (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    cases k with | zero => omega | succ m =>
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.succ_lt_succ_iff.mp hk),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ Nat.lt_trans (Nat.lt_succ_self _) hk),
        add_zero])
    (by rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, hq.coeff_natDegree,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ Nat.lt_succ_self _), add_zero])

theorem forwardPhi0 {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) :
    IsReducedFareyPair (forwardPhi0 pq) := by
  have h' := (IsReducedFareyPair_iff pq).mp h
  rcases pq with ⟨p, q⟩
  by_cases hp0 : p.eval 0 = 0
  · rw [forwardPhi0_of_eval_zero (pq := (p, q)) hp0]
    obtain ⟨hqd, hqm⟩ := add_divX_deg_monic h.natDegree_eq h.monic_snd
    refine (IsReducedFareyPair_iff _).mpr ⟨hqd.symm, hqd ▸ h.one_le_natDegree, h.monic_snd, hqm,
      (h.coeff_snd_pos (Nat.zero_le _)).le, fun i _ hi ↦ h.coeff_snd_pos hi,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hqd] at hi; rw [Polynomial.coeff_add, Polynomial.coeff_divX]; dsimp only
      linarith [h.coeff_snd_pos hi, h.coeff_fst_nonneg (i + 1)]
    · rw [hqd] at hi; rw [Polynomial.coeff_add, Polynomial.coeff_divX]; dsimp only
      linarith [h'.2.2.2.2.2.1 (i + 1) (Nat.succ_pos i) (h.natDegree_eq ▸ hi)]
  · rw [forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0]
    obtain ⟨hxd, hxm⟩ := X_mul_deg_monic h.monic_snd
    obtain ⟨had, ham⟩ := X_mul_add_deg_monic h.natDegree_eq h.monic_snd
    have hp0_pos : 0 < p.coeff 0 := lt_of_le_of_ne (h.coeff_fst_nonneg 0)
      (Ne.symm (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
    refine (IsReducedFareyPair_iff _).mpr ⟨hxd.trans had.symm, had ▸ Nat.le_add_left 1 _,
      hxm, ham, by simp, ?_, ?_, ?_⟩
    · intro i hi1 hi2; rw [hxd] at hi2; cases i with | zero => omega | succ m =>
        rw [Polynomial.coeff_X_mul]; exact h.coeff_snd_pos (Nat.succ_le_succ_iff.mp hi2)
    · intro i hi; rw [had] at hi; cases i with | zero => simpa using hp0_pos | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
        linarith [h.coeff_snd_pos (Nat.succ_le_succ_iff.mp hi), h.coeff_fst_nonneg (m + 1)]
    · intro i hi; rw [had] at hi; cases i with | zero => simpa using hp0_pos | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
        linarith [h'.2.2.2.2.2.1 (m + 1) (Nat.succ_pos m) (h.natDegree_eq ▸ Nat.lt_succ_iff.mp hi)]

theorem forwardPhi1 {pq : ℤ[X] × ℤ[X]} (h : IsReducedFareyPair pq) :
    IsReducedFareyPair (forwardPhi1 pq) := by
  have h' := (IsReducedFareyPair_iff pq).mp h
  rcases pq with ⟨p, q⟩
  by_cases hp0 : p.eval 0 = 0
  · rw [forwardPhi1_of_eval_zero (pq := (p, q)) hp0]
    obtain ⟨hqd, hqm⟩ := add_divX_deg_monic h.natDegree_eq h.monic_snd
    refine (IsReducedFareyPair_iff _).mpr ⟨h.natDegree_eq.trans hqd.symm, hqd ▸ h.one_le_natDegree,
      h.monic_fst, hqm, h.coeff_fst_nonneg 0, h'.2.2.2.2.2.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hqd] at hi; rw [Polynomial.coeff_add, Polynomial.coeff_divX]; dsimp only
      linarith [h.coeff_snd_pos hi, h.coeff_fst_nonneg (i + 1)]
    · rw [hqd] at hi; rw [Polynomial.coeff_add, Polynomial.coeff_divX]; dsimp only
      linarith [h.coeff_lt hi, h.coeff_fst_nonneg (i + 1)]
  · rw [forwardPhi1_of_eval_ne_zero (pq := (p, q)) hp0]
    obtain ⟨hxd, hxm⟩ := X_mul_deg_monic h.monic_fst
    obtain ⟨had, ham⟩ := X_mul_add_deg_monic h.natDegree_eq h.monic_snd
    have hp0_pos : 0 < p.coeff 0 := lt_of_le_of_ne (h.coeff_fst_nonneg 0)
      (Ne.symm (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
    refine (IsReducedFareyPair_iff _).mpr
      ⟨hxd.trans (congrArg (· + 1) h.natDegree_eq) |>.trans had.symm,
      had ▸ Nat.le_add_left 1 _, hxm, ham, by simp, ?_, ?_, ?_⟩
    · intro i hi1 hi2; rw [hxd] at hi2; cases i with | zero => omega | succ m =>
        rw [Polynomial.coeff_X_mul]; rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact hp0_pos
        · exact h'.2.2.2.2.2.1 m hm0 (Nat.succ_le_succ_iff.mp hi2)
    · intro i hi; rw [had] at hi; cases i with | zero => simpa using hp0_pos | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
        linarith [h.coeff_snd_pos (Nat.succ_le_succ_iff.mp hi), h.coeff_fst_nonneg (m + 1)]
    · intro i hi; rw [had] at hi; cases i with | zero => simpa using hp0_pos | succ m =>
        rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
        linarith [h.coeff_lt (Nat.succ_lt_succ_iff.mp hi), h.coeff_fst_nonneg (m + 1)]

end IsReducedFareyPair

theorem isReducedFareyPair_forwardRoot : IsReducedFareyPair forwardRoot := by
  refine (IsReducedFareyPair_iff _).mpr
    ⟨by simp, by simp, Polynomial.monic_X, Polynomial.monic_X_add_C (1 : ℤ), by simp, ?_, ?_, ?_⟩
  · intro i _ hi2
    have hi : i = 1 := by simp only [forwardRoot_fst, Polynomial.natDegree_X] at hi2; omega
    subst hi; simp
  · intro i hi
    have hi' : i ≤ 1 := by simpa [forwardRoot_snd, Polynomial.natDegree_X_add_C] using hi
    interval_cases i <;> simp [Polynomial.coeff_one]
  · intro i hi
    have hi' : i = 0 := by simpa [forwardRoot_snd, Polynomial.natDegree_X_add_C] using hi
    subst hi'; simp

/-- Every vertex of the forward Farey polynomial tree satisfies `IsReducedFareyPair`. -/
theorem forwardVertex_props (w : List Bool) : IsReducedFareyPair (forwardVertex w) := by
  induction w with
  | nil => exact isReducedFareyPair_forwardRoot
  | cons b w ih => cases b <;> [exact ih.forwardPhi0; exact ih.forwardPhi1]

theorem evalIntPoly_pos_forwardVertex {x : ℝ} (hx : 0 < x) (w : List Bool) :
    0 < evalIntPoly (forwardVertex w).1 x ∧ 0 < evalIntPoly (forwardVertex w).2 x :=
  (forwardVertex_props w).evalIntPoly_pos hx

theorem evalForwardTree_mem_Ioo {x : ℝ} (hx : 0 < x) (w : List Bool) :
    evalForwardTree x w ∈ Set.Ioo 0 1 :=
  (forwardVertex_props w).evalIntRat_mem_Ioo hx

/-! ### Continued-fraction bracket representation and Lemma 2.2 -/

/-- Continued-fraction bracket vertex `[a₁, ..., aₖ]_x` (`\label{eqn: vertex labels}`). -/
noncomputable def forwardBracket : List ℕ+ → ℤ[X] × ℤ[X]
  | [] => (1, 1)
  | [a] => forwardPhi1^[(a : ℕ) - 1] (1, 1)
  | a :: b :: rest => forwardPhi1^[(a : ℕ) - 1] (forwardPhi0 (forwardBracket (b :: rest)))

theorem forwardBracket_def :
    forwardBracket = fun l ↦ match l with
      | [] => (1, 1)
      | [a] => forwardPhi1^[(a : ℕ) - 1] (1, 1)
      | a :: b :: rest =>
        forwardPhi1^[(a : ℕ) - 1] (forwardPhi0 (forwardBracket (b :: rest))) := by
  funext l; rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
@[simp] theorem forwardBracket_nil : forwardBracket [] = (1, 1) := by rfl
@[simp] theorem forwardBracket_singleton (a : ℕ+) :
    forwardBracket [a] = forwardPhi1^[(a : ℕ) - 1] (1, 1) := by rfl
@[simp] theorem forwardBracket_cons_cons (a b : ℕ+) (rest : List ℕ+) :
    forwardBracket (a :: b :: rest) =
      forwardPhi1^[(a : ℕ) - 1] (forwardPhi0 (forwardBracket (b :: rest))) := by rfl

theorem forwardPhi1_one_one : forwardPhi1 (1, 1) = forwardRoot := by
  rw [forwardPhi1_of_eval_ne_zero (pq := (1, 1)) (by simp), forwardRoot_def]; simp
theorem forwardPhi0_one_one : forwardPhi0 (1, 1) = forwardRoot := by
  rw [forwardPhi0_of_eval_ne_zero (pq := (1, 1)) (by simp), forwardRoot_def]; simp
theorem forwardBracket_two : forwardBracket [2] = forwardRoot := by
  rw [forwardBracket_singleton]; simpa using forwardPhi1_one_one
theorem forwardBracket_one_one : forwardBracket [1, 1] = forwardRoot := by
  rw [forwardBracket_cons_cons, forwardBracket_singleton]; simpa using forwardPhi0_one_one
theorem forwardPhi0_forwardBracket {l : List ℕ+} (hl : l ≠ []) :
    forwardPhi0 (forwardBracket l) = forwardBracket (1 :: l) := by
  cases l with | nil => contradiction | cons b rest => simp

theorem forwardPhi1_forwardBracket {l : List ℕ+} (hl : l ≠ []) :
    forwardPhi1 (forwardBracket l) = forwardBracket (Nat.succPNat (l.head hl) :: l.tail) := by
  cases l with
  | nil => contradiction
  | cons a rest =>
    have ha : (Nat.succPNat a : ℕ) - 1 = ((a : ℕ) - 1) + 1 := by
      have := a.pos; simp only [Nat.succPNat_coe]; omega
    cases rest with
    | nil =>
      simp only [List.head_cons, List.tail_cons, forwardBracket_singleton, ha,
        Function.iterate_succ_apply']
    | cons b bs =>
      simp only [List.head_cons, List.tail_cons, forwardBracket_cons_cons, ha,
        Function.iterate_succ_apply']

theorem forwardBracket_append_succ_eq_append_one (pre : List ℕ+) (a : ℕ+) :
    forwardBracket (pre ++ [Nat.succPNat a]) = forwardBracket (pre ++ [a, 1]) := by
  induction pre with
  | nil =>
    have ha : (Nat.succPNat a : ℕ) - 1 = ((a : ℕ) - 1) + 1 := by
      have := a.pos; simp only [Nat.succPNat_coe]; omega
    have h1 : ((1 : ℕ+) : ℕ) - 1 = 0 := by decide
    simp only [List.nil_append, forwardBracket_singleton, forwardBracket_cons_cons, h1,
      Function.iterate_zero_apply, forwardPhi0_one_one, ha, Function.iterate_succ_apply,
      forwardPhi1_one_one]
  | cons x xs ih =>
    cases xs with
    | nil =>
      change forwardBracket (x :: [Nat.succPNat a]) = forwardBracket (x :: [a, 1])
      rw [forwardBracket_cons_cons, forwardBracket_cons_cons]
      simpa using congrArg (fun p ↦ forwardPhi1^[(x : ℕ) - 1] (forwardPhi0 p)) ih
    | cons y ys =>
      change forwardBracket (x :: (y :: ys ++ [Nat.succPNat a])) =
        forwardBracket (x :: (y :: ys ++ [a, 1]))
      simp only [List.cons_append, forwardBracket_cons_cons] at ih ⊢; rw [ih]

/-- Maps a binary path `w : List Bool` from the root to its canonical partial-quotient word. -/
def pathToCFWord : List Bool → List ℕ+
  | [] => [2]
  | false :: w => 1 :: pathToCFWord w
  | true :: w =>
    match pathToCFWord w with | [] => [2] | a :: rest => Nat.succPNat a :: rest

theorem pathToCFWord_def :
    pathToCFWord = fun w ↦ match w with
      | [] => [2]
      | false :: w => 1 :: pathToCFWord w
      | true :: w =>
        match pathToCFWord w with | [] => [2] | a :: rest => Nat.succPNat a :: rest := by
  funext w; cases w with | nil => rfl | cons b w => cases b <;> rfl

theorem pathToCFWord_ne_nil (w : List Bool) : pathToCFWord w ≠ [] := by
  induction w with
  | nil => rw [pathToCFWord_def]; simp
  | cons b w _ => cases b <;> [ (rw [pathToCFWord_def]; simp) ;
      (rw [pathToCFWord_def]; cases h : pathToCFWord w <;> simp [h]) ]

@[simp] theorem pathToCFWord_nil : pathToCFWord [] = [2] := by rfl
@[simp] theorem pathToCFWord_cons_false (w : List Bool) :
    pathToCFWord (false :: w) = 1 :: pathToCFWord w := by rfl
@[simp] theorem pathToCFWord_cons_true (w : List Bool) :
    pathToCFWord (true :: w) =
      Nat.succPNat ((pathToCFWord w).head (pathToCFWord_ne_nil w)) :: (pathToCFWord w).tail := by
  rcases List.exists_cons_of_ne_nil (pathToCFWord_ne_nil w) with ⟨a, rest, hcw⟩
  conv_lhs => rw [pathToCFWord_def]; simp [hcw]
  simp [hcw]

theorem two_le_getLast_pathToCFWord (w : List Bool) :
    2 ≤ ((pathToCFWord w).getLast (pathToCFWord_ne_nil w) : ℕ) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · simpa [List.getLast_cons (pathToCFWord_ne_nil w)] using ih
    · rcases List.exists_cons_of_ne_nil (pathToCFWord_ne_nil w) with ⟨a, rest, hcw⟩
      have hct : pathToCFWord (true :: w) = Nat.succPNat a :: rest := by simp [hcw]
      cases rest with
      | nil =>
        have hlast : (pathToCFWord (true :: w)).getLast (pathToCFWord_ne_nil _) =
            Nat.succPNat a := by simp [hct]
        simp only [hcw, List.getLast_singleton] at ih; rw [hlast, Nat.succPNat_coe]; omega
      | cons c cs => simpa [hct, hcw, List.getLast_cons] using ih

/-- Inverse map sending any admissible CF word to a binary tree path realizing the same vertex. -/
def cfWordToPath (l : List ℕ+) : List Bool :=
  match l with
  | [] => []
  | [a] => if (a : ℕ) ≤ 2 then [] else true :: cfWordToPath [Nat.succPNat ((a : ℕ) - 2)]
  | a :: b :: rest =>
    if (a : ℕ) = 1 then
      if (b : ℕ) = 1 ∧ rest = [] then [] else false :: cfWordToPath (b :: rest)
    else true :: cfWordToPath (Nat.succPNat ((a : ℕ) - 2) :: b :: rest)
termination_by (l.map PNat.val).sum
decreasing_by
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.succPNat_coe]
    change (a : ℕ) - 2 + 1 + 0 < (a : ℕ) + 0; omega
  · simp only [List.map_cons, List.sum_cons]; exact Nat.lt_add_of_pos_left a.pos
  · simp only [List.map_cons, List.sum_cons, Nat.succPNat_coe]
    change (a : ℕ) - 2 + 1 + _ < (a : ℕ) + _; have := a.pos; omega

theorem cfWordToPath_def :
    cfWordToPath = fun l ↦ match l with
      | [] => []
      | [a] => if (a : ℕ) ≤ 2 then [] else true :: cfWordToPath [Nat.succPNat ((a : ℕ) - 2)]
      | a :: b :: rest =>
        if (a : ℕ) = 1 then
          if (b : ℕ) = 1 ∧ rest = [] then [] else false :: cfWordToPath (b :: rest)
        else true :: cfWordToPath (Nat.succPNat ((a : ℕ) - 2) :: b :: rest) := by
  funext l; cases l with | nil => rw [cfWordToPath] | cons a rest => cases rest with
    | nil => rw [cfWordToPath] | cons b bs => rw [cfWordToPath]

@[simp] theorem cfWordToPath_nil : cfWordToPath [] = [] := by conv_lhs => rw [cfWordToPath_def]
@[simp] theorem cfWordToPath_singleton_le_two {a : ℕ+} (ha : (a : ℕ) ≤ 2) :
    cfWordToPath [a] = [] := by conv_lhs => rw [cfWordToPath_def]; simp [ha]
@[simp] theorem cfWordToPath_singleton_gt_two {a : ℕ+} (ha : 2 < (a : ℕ)) :
    cfWordToPath [a] = true :: cfWordToPath [Nat.succPNat ((a : ℕ) - 2)] := by
  conv_lhs => rw [cfWordToPath_def]; simp [Nat.not_le.mpr ha]
theorem cfWordToPath_one_one : cfWordToPath [1, 1] = [] := by
  conv_lhs => rw [cfWordToPath_def]; simp
theorem cfWordToPath_cons_cons_one {b : ℕ+} {rest : List ℕ+}
    (h : ¬((b : ℕ) = 1 ∧ rest = [])) :
    cfWordToPath (1 :: b :: rest) = false :: cfWordToPath (b :: rest) := by
  have h' : ¬(b = 1 ∧ rest = []) := by simpa using h
  conv_lhs => rw [cfWordToPath_def]
  simp [h']
@[simp] theorem cfWordToPath_cons_cons_gt_one {a b : ℕ+} (ha : 1 < (a : ℕ)) (rest : List ℕ+) :
    cfWordToPath (a :: b :: rest) =
      true :: cfWordToPath (Nat.succPNat ((a : ℕ) - 2) :: b :: rest) := by
  conv_lhs => rw [cfWordToPath_def]; simp [Nat.ne_of_gt ha]

theorem cfWordToPath_pathToCFWord (w : List Bool) : cfWordToPath (pathToCFWord w) = w := by
  induction w with
  | nil => rw [pathToCFWord_nil, cfWordToPath_singleton_le_two (by decide)]
  | cons b w ih =>
    cases b
    · rcases List.exists_cons_of_ne_nil (pathToCFWord_ne_nil w) with ⟨c, rest, hcw⟩
      have hnot : ¬((c : ℕ) = 1 ∧ rest = []) := by
        rintro ⟨hc, rfl⟩
        have h2 := two_le_getLast_pathToCFWord w
        simp only [hcw, List.getLast_singleton] at h2; omega
      rw [pathToCFWord_cons_false, hcw, cfWordToPath_cons_cons_one hnot, ← hcw, ih]
    · rcases List.exists_cons_of_ne_nil (pathToCFWord_ne_nil w) with ⟨a, rest, hcw⟩
      have hct : pathToCFWord (true :: w) = Nat.succPNat a :: rest := by simp [hcw]
      have hpred : Nat.succPNat ((Nat.succPNat a : ℕ) - 2) = a :=
        PNat.eq (by simp [Nat.succPNat_coe]; have := a.pos; omega)
      rw [hct]
      cases rest with
      | nil =>
        have h2 := two_le_getLast_pathToCFWord w; simp only [hcw, List.getLast_singleton] at h2
        rw [cfWordToPath_singleton_gt_two (by simp [Nat.succPNat_coe]; omega), hpred, ← hcw, ih]
      | cons c cs =>
        rw [cfWordToPath_cons_cons_gt_one (by simp [Nat.succPNat_coe]), hpred, ← hcw, ih]

theorem pathToCFWord_injective : Function.Injective pathToCFWord := by
  intro w₁ w₂ h; rw [← cfWordToPath_pathToCFWord w₁, h, cfWordToPath_pathToCFWord]

theorem forwardVertex_eq_forwardBracket_pathToCFWord (w : List Bool) :
    forwardVertex w = forwardBracket (pathToCFWord w) := by
  induction w with
  | nil => rw [forwardVertex_nil, pathToCFWord_nil, forwardBracket_two]
  | cons b w ih =>
    cases b
    · simp only [forwardVertex_cons_false, pathToCFWord_cons_false, ih]
      exact forwardPhi0_forwardBracket (pathToCFWord_ne_nil w)
    · simp only [forwardVertex_cons_true, ih]
      have h1 := forwardPhi1_forwardBracket (pathToCFWord_ne_nil w)
      rcases List.exists_cons_of_ne_nil (pathToCFWord_ne_nil w) with ⟨a, rest, hcw⟩
      simpa [hcw] using h1

theorem forwardVertex_cfWordToPath {l : List ℕ+}
    (hl : 2 ≤ l.length ∨ ∃ a : ℕ+, 2 ≤ (a : ℕ) ∧ l = [a]) :
    forwardVertex (cfWordToPath l) = forwardBracket l := by
  induction l using cfWordToPath.induct with
  | case1 => simp at hl
  | case2 a ha =>
    rcases hl with hlen | ⟨a', ha', heq⟩
    · simp at hlen
    · have : a = a' := by simpa using heq
      subst this; have ha2 : (a : ℕ) = 2 := by omega
      have : a = 2 := PNat.eq (by rw [ha2]; rfl)
      subst this
      rw [cfWordToPath_singleton_le_two (by decide), forwardVertex_nil, forwardBracket_two]
  | case3 a ha ih =>
    have hgt : 2 < (a : ℕ) := by omega
    let a' : ℕ+ := Nat.succPNat ((a : ℕ) - 2)
    have ha'2 : 2 ≤ (a' : ℕ) := by simp [a', Nat.succPNat_coe]; omega
    have hsuc : Nat.succPNat a' = a := PNat.eq (by simp [a', Nat.succPNat_coe]; omega)
    rw [cfWordToPath_singleton_gt_two hgt, forwardVertex_cons_true, ih (Or.inr ⟨a', ha'2, rfl⟩)]
    change forwardPhi1 (forwardBracket [a']) = forwardBracket [a]
    rw [forwardPhi1_forwardBracket (List.cons_ne_nil _ _), List.head_cons, List.tail_cons, hsuc]
  | case4 a b rest ha h11 =>
    have : a = 1 := PNat.eq ha; subst this; have : b = 1 := PNat.eq h11.1; subst this
    rcases h11 with ⟨_, rfl⟩; rw [cfWordToPath_one_one, forwardVertex_nil, forwardBracket_one_one]
  | case5 a b rest ha h11 ih =>
    have : a = 1 := PNat.eq ha; subst this
    have hl' : 2 ≤ (b :: rest).length ∨ ∃ c : ℕ+, 2 ≤ (c : ℕ) ∧ b :: rest = [c] := by
      cases rest with
      | nil =>
        have hb2 : 2 ≤ (b : ℕ) := by
          by_cases hb1 : (b : ℕ) = 1
          · exact False.elim (h11 ⟨hb1, rfl⟩)
          · have := b.pos; omega
        exact Or.inr ⟨b, hb2, rfl⟩
      | cons c cs => exact Or.inl (by simp)
    rw [cfWordToPath_cons_cons_one h11, forwardVertex_cons_false, ih hl',
      forwardPhi0_forwardBracket (List.cons_ne_nil _ _)]
  | case6 a b rest ha ih =>
    have hgt : 1 < (a : ℕ) := by have := a.pos; omega
    let a' : ℕ+ := Nat.succPNat ((a : ℕ) - 2)
    have hsuc : Nat.succPNat a' = a := PNat.eq (by simp [a', Nat.succPNat_coe]; omega)
    rw [cfWordToPath_cons_cons_gt_one hgt rest, forwardVertex_cons_true, ih (Or.inl (by simp))]
    change forwardPhi1 (forwardBracket (a' :: b :: rest)) = forwardBracket (a :: b :: rest)
    rw [forwardPhi1_forwardBracket (List.cons_ne_nil _ _), List.head_cons, List.tail_cons, hsuc]

/-- Every `l : List ℕ+` with `l.length ≥ 2` or `l = [a]` (`a ≥ 2`) equals `forwardVertex w`. -/
theorem exists_forwardVertex_eq_forwardBracket {l : List ℕ+}
    (hl : 2 ≤ l.length ∨ ∃ a : ℕ+, 2 ≤ (a : ℕ) ∧ l = [a]) :
    ∃ w : List Bool, forwardVertex w = forwardBracket l :=
  ⟨cfWordToPath l, forwardVertex_cfWordToPath hl⟩

/-- Lemma 2.2(1) in `ℝ`: `Φ₁^{a-1}(1/1) = x / (x + a - 1)`. -/
theorem evalRat_forwardPhi1_iter_one {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    evalIntRat (forwardPhi1^[a - 1] (1, 1)) x = x / (x + (a : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; clear ha
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, evalIntRat_apply, evalIntPoly_one]
    rw [Nat.cast_one, add_sub_cancel_right, div_self hx.ne', div_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpos := evalIntPoly_nonneg_pos_forwardPhi1_iter hx (pq := (1, 1)) (by simp) (by simp) k
    have hden_k : 0 < x + ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hden : x + evalIntRat (forwardPhi1^[k] (1, 1)) x ≠ 0 := by
      rw [ih]; exact (by positivity : 0 < x + x / (x + ((k + 1 : ℕ) : ℝ) - 1)).ne'
    rw [evalIntRat_forwardPhi1 hx.ne' hpos.2.ne' hden, ih]
    have hden_s : x + ((k + 1 + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    field_simp [hx.ne', hden_k.ne', hden_s]; push_cast; ring

/-- Lemma 2.2(2) in `ℝ`: `Φ₁^{a-1}(Φ₀(p/q)) = x / (x + (a - 1) + p/q)`. -/
theorem evalRat_forwardPhi1_iter_phi0 {a : ℕ} (ha : 1 ≤ a) {pq : ℤ[X] × ℤ[X]} {x : ℝ}
    (hx : 0 < x) (hp : 0 ≤ evalIntPoly pq.1 x) (hq : 0 < evalIntPoly pq.2 x) :
    evalIntRat (forwardPhi1^[a - 1] (forwardPhi0 pq)) x =
      x / (x + ((a : ℝ) - 1) + evalIntRat pq x) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; clear ha
  have hv_nonneg : 0 ≤ evalIntRat pq x := div_nonneg hp hq.le
  have h0_pos := evalIntPoly_nonneg_pos_forwardPhi0 hx hp hq
  induction k with
  | zero =>
    have hden : x + evalIntRat pq x ≠ 0 := by linarith
    rw [Function.iterate_zero_apply, evalIntRat_forwardPhi0 hx.ne' hq.ne' hden,
      Nat.cast_one, sub_self, add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk_pos := evalIntPoly_nonneg_pos_forwardPhi1_iter hx h0_pos.1 h0_pos.2 k
    have hden_k : 0 < x + (((k + 1 : ℕ) : ℝ) - 1) + evalIntRat pq x := by push_cast; linarith
    have hden : x + evalIntRat (forwardPhi1^[k] (forwardPhi0 pq)) x ≠ 0 := by
      rw [ih]; exact (by positivity :
        0 < x + x / (x + (((k + 1 : ℕ) : ℝ) - 1) + evalIntRat pq x)).ne'
    rw [evalIntRat_forwardPhi1 hx.ne' hk_pos.2.ne' hden, ih]
    have hden_s : x + (((k + 1 + 1 : ℕ) : ℝ) - 1) + evalIntRat pq x ≠ 0 := by push_cast; linarith
    field_simp [hx.ne', hden_k.ne', hden_s]; push_cast; ring

private noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

private theorem intPolyToRatFunc_eq_zero_iff (p : ℤ[X]) : intPolyToRatFunc p = 0 ↔ p = 0 := by
  simp only [intPolyToRatFunc, RingHom.coe_comp, Function.comp_apply]
  rw [map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ)),
    Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff Int.cast_injective]

private theorem intPolyToRatFunc_X : intPolyToRatFunc X = RatFunc.X := by
  simp [intPolyToRatFunc, RatFunc.algebraMap_X]

private theorem toRatFuncQ_step {pq : ℤ[X] × ℤ[X]} (hq : pq.2 ≠ 0)
    (hden : RatFunc.X + toRatFuncQ pq ≠ 0) :
    (forwardPhi0 pq).2 ≠ 0 ∧
      toRatFuncQ (forwardPhi0 pq) = RatFunc.X / (RatFunc.X + toRatFuncQ pq) ∧
    (forwardPhi1 pq).2 ≠ 0 ∧
      toRatFuncQ (forwardPhi1 pq) = RatFunc.X * toRatFuncQ pq / (RatFunc.X + toRatFuncQ pq) := by
  rcases pq with ⟨p, q⟩; change q ≠ 0 at hq
  have hq_rf : intPolyToRatFunc q ≠ 0 := (intPolyToRatFunc_eq_zero_iff q).not.mpr hq
  have hxq_p_rf : intPolyToRatFunc (X * q + p) ≠ 0 := by
    rw [map_add, map_mul, intPolyToRatFunc_X]
    intro h0; apply hden; rw [toRatFuncQ_apply]
    change RatFunc.X + intPolyToRatFunc p / intPolyToRatFunc q = 0
    field_simp [hq_rf]; rw [mul_zero]; exact h0
  have hxq_p : X * q + p ≠ 0 := (intPolyToRatFunc_eq_zero_iff _).not.mp hxq_p_rf
  by_cases hp0 : p.eval 0 = 0
  · have hq' : q + p.divX ≠ 0 := fun h0 ↦ hxq_p <| by
      calc X * q + p = X * q + X * p.divX := by rw [X_mul_divX_eq_of_eval_zero hp0]
        _ = X * (q + p.divX) := by ring
        _ = 0 := by simp [h0]
    have hq'_rf : intPolyToRatFunc q + intPolyToRatFunc p.divX ≠ 0 := by
      rw [← map_add]; exact (intPolyToRatFunc_eq_zero_iff _).not.mpr hq'
    have hdiv : intPolyToRatFunc p = RatFunc.X * intPolyToRatFunc p.divX := by
      rw [← intPolyToRatFunc_X, ← map_mul, X_mul_divX_eq_of_eval_zero hp0]
    have hd : RatFunc.X + RatFunc.X * intPolyToRatFunc p.divX / intPolyToRatFunc q =
        RatFunc.X * (intPolyToRatFunc q + intPolyToRatFunc p.divX) / intPolyToRatFunc q := by
      field_simp [hq_rf]
    refine ⟨by rw [forwardPhi0_of_eval_zero (pq := (p, q)) hp0]; exact hq', ?_,
      by rw [forwardPhi1_of_eval_zero (pq := (p, q)) hp0]; exact hq', ?_⟩ <;>
    · first
      | (rw [forwardPhi0_of_eval_zero (pq := (p, q)) hp0, toRatFuncQ_apply, toRatFuncQ_apply]
         change intPolyToRatFunc q / intPolyToRatFunc (q + p.divX) =
           RatFunc.X / (RatFunc.X + intPolyToRatFunc p / intPolyToRatFunc q))
      | (rw [forwardPhi1_of_eval_zero (pq := (p, q)) hp0, toRatFuncQ_apply, toRatFuncQ_apply]
         change intPolyToRatFunc p / intPolyToRatFunc (q + p.divX) =
           RatFunc.X * (intPolyToRatFunc p / intPolyToRatFunc q) /
             (RatFunc.X + intPolyToRatFunc p / intPolyToRatFunc q))
      rw [map_add, hdiv, hd]; field_simp [RatFunc.X_ne_zero, hq_rf, hq'_rf]
  · refine ⟨by rw [forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0]; exact hxq_p, ?_,
      by rw [forwardPhi1_of_eval_ne_zero (pq := (p, q)) hp0]; exact hxq_p, ?_⟩ <;>
    · first
      | (rw [forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0, toRatFuncQ_apply, toRatFuncQ_apply]
         change intPolyToRatFunc (X * q) / intPolyToRatFunc (X * q + p) =
           RatFunc.X / (RatFunc.X + intPolyToRatFunc p / intPolyToRatFunc q))
      | (rw [forwardPhi1_of_eval_ne_zero (pq := (p, q)) hp0, toRatFuncQ_apply, toRatFuncQ_apply]
         change intPolyToRatFunc (X * p) / intPolyToRatFunc (X * q + p) =
           RatFunc.X * (intPolyToRatFunc p / intPolyToRatFunc q) /
             (RatFunc.X + intPolyToRatFunc p / intPolyToRatFunc q))
      rw [map_mul, map_add, map_mul, intPolyToRatFunc_X]; field_simp [hq_rf, hxq_p_rf, hden]

theorem toRatFuncQ_forwardPhi0 {pq : ℤ[X] × ℤ[X]} (hq : pq.2 ≠ 0)
    (hden : RatFunc.X + toRatFuncQ pq ≠ 0) :
    toRatFuncQ (forwardPhi0 pq) = RatFunc.X / (RatFunc.X + toRatFuncQ pq) :=
  (toRatFuncQ_step hq hden).2.1

theorem toRatFuncQ_forwardPhi1 {pq : ℤ[X] × ℤ[X]} (hq : pq.2 ≠ 0)
    (hden : RatFunc.X + toRatFuncQ pq ≠ 0) :
    toRatFuncQ (forwardPhi1 pq) = RatFunc.X * toRatFuncQ pq / (RatFunc.X + toRatFuncQ pq) :=
  (toRatFuncQ_step hq hden).2.2.2

/-- Lemma 2.2(1) in `RatFunc ℚ`: `Φ₁^{a-1}(1/1) = X / (X + a - 1)`. -/
theorem toRatFuncQ_forwardPhi1_iter_one {a : ℕ} (ha : 1 ≤ a) :
    toRatFuncQ (forwardPhi1^[a - 1] (1, 1)) = RatFunc.X / (RatFunc.X + ((a : RatFunc ℚ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; clear ha
  have hden_nn : ∀ m : ℕ, RatFunc.X + (m : RatFunc ℚ) ≠ 0 := fun m hm ↦ by
    have hdeg : ((Polynomial.X + Polynomial.C (m : ℚ) : ℚ[X])).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    have h0 : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + Polynomial.C (m : ℚ)) = 0 := by
      simpa [RatFunc.algebraMap_X] using hm
    have hp := (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h0
    rw [hp, Polynomial.natDegree_zero] at hdeg; exact Nat.one_ne_zero hdeg.symm
  have hstep : ∀ m : ℕ, (forwardPhi1^[m] (1, 1)).2 ≠ 0 ∧
      toRatFuncQ (forwardPhi1^[m] (1, 1)) = RatFunc.X / (RatFunc.X + (m : RatFunc ℚ)) := by
    intro m; induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, ne_eq, one_ne_zero, not_false_eq_true,
        toRatFuncQ_apply, Polynomial.map_one, map_one, div_one, Nat.cast_zero, add_zero, true_and]
      exact (div_self RatFunc.X_ne_zero).symm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hden_m : RatFunc.X + toRatFuncQ (forwardPhi1^[m] (1, 1)) ≠ 0 := by
        rw [ih.2]
        have heq : RatFunc.X + RatFunc.X / (RatFunc.X + (m : RatFunc ℚ)) =
            RatFunc.X * (RatFunc.X + ((m + 1 : ℕ) : RatFunc ℚ)) /
              (RatFunc.X + (m : RatFunc ℚ)) := by field_simp [hden_nn m]; push_cast; ring
        rw [heq]; exact div_ne_zero (mul_ne_zero RatFunc.X_ne_zero (hden_nn (m + 1))) (hden_nn m)
      obtain ⟨_, _, hq', hrf⟩ := toRatFuncQ_step ih.1 hden_m
      refine ⟨hq', ?_⟩
      rw [hrf, ih.2]; field_simp [hden_nn m, hden_nn (m + 1)]; push_cast; ring
  simpa [Nat.cast_add, Nat.cast_one] using (hstep k).2

/-- Lemma 2.2(2) in `RatFunc ℚ`: `Φ₁^{a-1}(Φ₀(p/q)) = X / (X + (a - 1) + p/q)`. -/
theorem toRatFuncQ_forwardPhi1_iter_phi0 {a : ℕ} (ha : 1 ≤ a) {pq : ℤ[X] × ℤ[X]}
    (hq : pq.2 ≠ 0) (hden : ∀ k < a, RatFunc.X + (k : RatFunc ℚ) + toRatFuncQ pq ≠ 0) :
    toRatFuncQ (forwardPhi1^[a - 1] (forwardPhi0 pq)) =
      RatFunc.X / (RatFunc.X + ((a : RatFunc ℚ) - 1) + toRatFuncQ pq) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; clear ha
  have hstep : ∀ m ≤ k, (forwardPhi1^[m] (forwardPhi0 pq)).2 ≠ 0 ∧
      toRatFuncQ (forwardPhi1^[m] (forwardPhi0 pq)) =
        RatFunc.X / (RatFunc.X + (m : RatFunc ℚ) + toRatFuncQ pq) := by
    intro m hm; induction m with
    | zero =>
      have h0 := toRatFuncQ_step hq (by simpa using hden 0 (Nat.succ_pos _))
      exact ⟨h0.1, by simpa using h0.2.1⟩
    | succ m ih =>
      obtain ⟨hqm, hrfm⟩ := ih (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      have hden_m : RatFunc.X + (m : RatFunc ℚ) + toRatFuncQ pq ≠ 0 :=
        hden m (Nat.lt_succ_of_le (Nat.le_of_succ_le hm))
      have hden_m1 : RatFunc.X + ((m + 1 : ℕ) : RatFunc ℚ) + toRatFuncQ pq ≠ 0 :=
        hden (m + 1) (Nat.succ_lt_succ hm)
      have hadd : RatFunc.X + ((m + 1 : ℕ) : RatFunc ℚ) + toRatFuncQ pq =
          RatFunc.X + (m : RatFunc ℚ) + toRatFuncQ pq + 1 := by push_cast; ring
      have hden_phi : RatFunc.X + toRatFuncQ (forwardPhi1^[m] (forwardPhi0 pq)) ≠ 0 := by
        rw [hrfm]
        have heq : RatFunc.X + RatFunc.X / (RatFunc.X + (m : RatFunc ℚ) + toRatFuncQ pq) =
            RatFunc.X * (RatFunc.X + ((m + 1 : ℕ) : RatFunc ℚ) + toRatFuncQ pq) /
              (RatFunc.X + (m : RatFunc ℚ) + toRatFuncQ pq) := by rw [hadd]; field_simp [hden_m]
        rw [heq]; exact div_ne_zero (mul_ne_zero RatFunc.X_ne_zero hden_m1) hden_m
      obtain ⟨_, _, hq', hrf⟩ := toRatFuncQ_step hqm hden_phi
      refine ⟨hq', ?_⟩; rw [hrf, hrfm, hadd] at *; field_simp [hden_m, hden_m1]
  simpa [Nat.cast_add, Nat.cast_one] using (hstep k le_rfl).2

/-! ### Slow Farey map `F_x`, fast Gauss map `T_x`, and dynamical bridge -/

/-- Slow $x$-Farey map `F_x : [0, 1] → [0, 1]` (`\label{eq:F_x}`). -/
noncomputable def forwardFareyMap (x t : ℝ) : ℝ :=
  if x / (x + 1) ≤ t then x * (1 - t) / t else x * t / (x - t)

theorem forwardFareyMap_def :
    forwardFareyMap = fun x t ↦ if x / (x + 1) ≤ t then x * (1 - t) / t else x * t / (x - t) := by
  rfl
theorem forwardFareyMap_apply (x t : ℝ) :
    forwardFareyMap x t = if x / (x + 1) ≤ t then x * (1 - t) / t else x * t / (x - t) := by rfl
@[simp] theorem forwardFareyMap_of_le {x t : ℝ} (ht : x / (x + 1) ≤ t) :
    forwardFareyMap x t = x * (1 - t) / t := by rw [forwardFareyMap_apply, ite_eq_left]; exact ht
@[simp] theorem forwardFareyMap_of_lt {x t : ℝ} (ht : t < x / (x + 1)) :
    forwardFareyMap x t = x * t / (x - t) := by
  rw [forwardFareyMap_apply, ite_eq_right]; exact not_le_of_gt ht

/-- Fast $x$-Gauss map `T_x : [0, 1] → [0, 1]` (`\label{eq:T_x}`). -/
noncomputable def forwardGaussMap (x t : ℝ) : ℝ :=
  if t = 0 then 0 else (x / t - x) - (⌊x / t - x⌋ : ℝ)

theorem forwardGaussMap_def :
    forwardGaussMap = fun x t ↦ if t = 0 then 0 else (x / t - x) - (⌊x / t - x⌋ : ℝ) := by rfl
theorem forwardGaussMap_apply (x t : ℝ) :
    forwardGaussMap x t = if t = 0 then 0 else (x / t - x) - (⌊x / t - x⌋ : ℝ) := by rfl
@[simp] theorem forwardGaussMap_zero (x : ℝ) : forwardGaussMap x 0 = 0 := by
  rw [forwardGaussMap_apply, ite_eq_left]; rfl
@[simp] theorem forwardGaussMap_of_ne_zero {x t : ℝ} (ht : t ≠ 0) :
    forwardGaussMap x t = (x / t - x) - (⌊x / t - x⌋ : ℝ) := by
  rw [forwardGaussMap_apply, ite_eq_right]; exact ht

theorem forwardGaussMap_nonneg (x t : ℝ) : 0 ≤ forwardGaussMap x t := by
  by_cases ht : t = 0 <;> [simp [ht];
    (simp only [forwardGaussMap_of_ne_zero ht, sub_nonneg]; exact Int.floor_le _)]
theorem forwardGaussMap_lt_one (x t : ℝ) : forwardGaussMap x t < 1 := by
  by_cases ht : t = 0 <;> [simp [ht];
    (simp only [forwardGaussMap_of_ne_zero ht]; linarith [Int.lt_floor_add_one (x / t - x)])]
theorem forwardGaussMap_mem_Ico (x t : ℝ) : forwardGaussMap x t ∈ Set.Ico 0 1 :=
  ⟨forwardGaussMap_nonneg x t, forwardGaussMap_lt_one x t⟩

/-- Digit function `a(x, t) = ⌊x / t - x⌋ + 1` for `t ≠ 0`. -/
noncomputable def forwardDigit (x t : ℝ) : ℕ :=
  if t = 0 then 0 else Int.toNat ⌊x / t - x⌋ + 1

theorem forwardDigit_def :
    forwardDigit = fun x t ↦ if t = 0 then 0 else Int.toNat ⌊x / t - x⌋ + 1 := by rfl
theorem forwardDigit_apply (x t : ℝ) :
    forwardDigit x t = if t = 0 then 0 else Int.toNat ⌊x / t - x⌋ + 1 := by rfl
@[simp] theorem forwardDigit_zero (x : ℝ) : forwardDigit x 0 = 0 := by
  rw [forwardDigit_apply, ite_eq_left]; rfl
@[simp] theorem forwardDigit_of_ne_zero {x t : ℝ} (ht : t ≠ 0) :
    forwardDigit x t = Int.toNat ⌊x / t - x⌋ + 1 := by
  rw [forwardDigit_apply, ite_eq_right]; exact ht
theorem forwardDigit_pos {x t : ℝ} (ht0 : 0 < t) : 1 ≤ forwardDigit x t := by simp [ht0.ne']

theorem forwardDigit_sub_one_eq_floor {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht1 : t < 1) :
    ((forwardDigit x t - 1 : ℕ) : ℝ) = (⌊x / t - x⌋ : ℝ) := by
  have hnonneg : 0 ≤ x / t - x := by rw [sub_nonneg, le_div_iff₀ ht0]; nlinarith
  simp only [forwardDigit_of_ne_zero ht0.ne', Nat.add_sub_cancel]
  exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)

/-- Fundamental $x$-continued-fraction step: `t = x / (x + (a₁(t) - 1) + T_x(t))`. -/
theorem self_eq_div_add_forwardDigit_add_forwardGaussMap {x t : ℝ} (hx : 0 < x)
    (ht0 : 0 < t) (ht1 : t < 1) :
    t = x / (x + ((forwardDigit x t : ℝ) - 1) + forwardGaussMap x t) := by
  have hsub : ((forwardDigit x t : ℝ) - 1) = (⌊x / t - x⌋ : ℝ) := by
    have := forwardDigit_sub_one_eq_floor hx ht0 ht1
    rwa [Nat.cast_sub (forwardDigit_pos ht0), Nat.cast_one] at this
  have hden : x + ((forwardDigit x t : ℝ) - 1) + forwardGaussMap x t = x / t := by
    rw [hsub, forwardGaussMap_of_ne_zero ht0.ne']; ring
  rw [hden, div_div_cancel₀ hx.ne']

theorem forwardFareyBranch1_iter (x : ℝ) (n : ℕ) {t : ℝ}
    (hden : ∀ k ≤ n, x - (k : ℝ) * t ≠ 0) :
    (fun s ↦ x * s / (x - s))^[n] t = x * t / (x - (n : ℝ) * t) := by
  induction n with
  | zero =>
    have hx_ne : x ≠ 0 := by simpa using hden 0 le_rfl
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_zero]; field_simp [hx_ne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk ↦ hden k (Nat.le_succ_of_le hk))]
    have hn : x - (n : ℝ) * t ≠ 0 := hden n (Nat.le_succ n)
    have hx : x ≠ 0 := by simpa using hden 0 (Nat.zero_le _)
    have hsub : x - x * t / (x - (n : ℝ) * t) =
        x * (x - ((n + 1 : ℕ) : ℝ) * t) / (x - (n : ℝ) * t) := by rw [sub_div' hn]; push_cast; ring
    have hnum : x * (x * t / (x - (n : ℝ) * t)) = x * (x * t) / (x - (n : ℝ) * t) := by ring
    rw [hsub, hnum, div_div_div_cancel_right₀ hn, mul_div_mul_left _ _ hx]

/-- Induced speed-up identity `T_x(t) = F_{x,0}(F_{x,1}^{a(x,t)-1}(t))`. -/
theorem forwardGaussMap_eq_farey_iter {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht1 : t < 1) :
    forwardGaussMap x t =
      (fun s ↦ x * (1 - s) / s) ((fun s ↦ x * s / (x - s))^[forwardDigit x t - 1] t) := by
  set m := forwardDigit x t - 1
  have hm_eq : (m : ℝ) = (⌊x / t - x⌋ : ℝ) := forwardDigit_sub_one_eq_floor hx ht0 ht1
  have hle : (m : ℝ) ≤ x / t - x := hm_eq ▸ Int.floor_le _
  have h1 : (m : ℝ) * t ≤ x - x * t := by
    have := (mul_le_mul_iff_of_pos_right ht0).mpr hle
    rwa [sub_mul, div_mul_cancel₀ _ ht0.ne'] at this
  have hxt : 0 < x * t := mul_pos hx ht0
  have hden : ∀ k ≤ m, x - (k : ℝ) * t ≠ 0 := fun k hk ↦ by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ht0.le; linarith
  rw [forwardFareyBranch1_iter x m hden]
  have hxm : x - (m : ℝ) * t ≠ 0 := hden m le_rfl
  rw [forwardGaussMap_of_ne_zero ht0.ne', ← hm_eq]; dsimp only
  have hnum : x * (1 - x * t / (x - (m : ℝ) * t)) =
      x * (x - (m : ℝ) * t - x * t) / (x - (m : ℝ) * t) := by rw [one_sub_div hxm]; ring
  rw [hnum, div_div_div_cancel_right₀ hxm, mul_div_mul_left _ _ hx.ne', sub_div, sub_div,
    mul_div_cancel_right₀ _ ht0.ne', mul_div_cancel_right₀ _ ht0.ne']; ring

theorem measurable_forwardGaussMap (x : ℝ) : Measurable (forwardGaussMap x) := by
  have heq : forwardGaussMap x = fun t ↦
      if t ∈ ({0} : Set ℝ) then 0 else (x / t - x) - (⌊x / t - x⌋ : ℝ) := by
    ext t; simp [forwardGaussMap_apply]
  have hbase : Measurable (fun t : ℝ ↦ x / t - x) :=
    (measurable_const.div measurable_id).sub measurable_const
  rw [heq]; exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (hbase.sub (measurable_from_top.comp (Int.measurable_floor.comp hbase)))

theorem measurable_forwardDigit (x : ℝ) : Measurable (forwardDigit x) := by
  have heq : forwardDigit x = fun t ↦
      if t ∈ ({0} : Set ℝ) then 0 else Int.toNat ⌊x / t - x⌋ + 1 := by
    ext t; simp [forwardDigit_apply]
  have hbase : Measurable (fun t : ℝ ↦ x / t - x) :=
    (measurable_const.div measurable_id).sub measurable_const
  rw [heq]; exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_from_top (f := fun z : ℤ ↦ Int.toNat z + 1)).comp
      (Int.measurable_floor.comp hbase))

theorem evalIntPoly_nonneg_pos_forwardBracket {x : ℝ} (hx : 0 < x) (l : List ℕ+) :
    0 ≤ evalIntPoly (forwardBracket l).1 x ∧ 0 < evalIntPoly (forwardBracket l).2 x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [forwardBracket_singleton]
      exact evalIntPoly_nonneg_pos_forwardPhi1_iter hx (pq := (1, 1)) (by simp) (by simp) _
    | cons b bs =>
      rw [forwardBracket_cons_cons]
      have h0 := evalIntPoly_nonneg_pos_forwardPhi0 hx ih.1 ih.2
      exact evalIntPoly_nonneg_pos_forwardPhi1_iter hx h0.1 h0.2 _

theorem forwardGaussMap_evalForwardTree_bracket_one {a : ℕ} (ha : 2 ≤ a) {x : ℝ} (hx : 0 < x) :
    forwardGaussMap x (evalIntRat (forwardBracket [⟨a, by omega⟩]) x) = 0 ∧
      forwardDigit x (evalIntRat (forwardBracket [⟨a, by omega⟩]) x) = a := by
  let ap : ℕ+ := ⟨a, by omega⟩
  have hfb : forwardBracket [⟨a, by omega⟩] = forwardPhi1^[a - 1] (1, 1) := by
    change forwardBracket [ap] = forwardPhi1^[a - 1] (1, 1); rw [forwardBracket_singleton]; rfl
  have heval : evalIntRat (forwardBracket [⟨a, by omega⟩]) x = x / (x + (a : ℝ) - 1) := by
    rw [hfb]; exact evalRat_forwardPhi1_iter_one (by omega) hx
  set t := evalIntRat (forwardBracket [⟨a, by omega⟩]) x
  have hden : 0 < x + (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have ht0 : t ≠ 0 := heval ▸ (div_pos hx hden).ne'
  have harg : x / t - x = ((a - 1 : ℕ) : ℝ) := by
    rw [heval, div_div_eq_mul_div, mul_div_cancel_left₀ _ hx.ne', Nat.cast_sub (by omega),
      Nat.cast_one]; ring
  have hfl : ⌊x / t - x⌋ = ((a - 1 : ℕ) : ℤ) := by rw [harg, Int.floor_natCast]
  exact ⟨by rw [forwardGaussMap_of_ne_zero ht0, hfl, harg]; simp,
    by rw [forwardDigit_of_ne_zero ht0, hfl, Int.toNat_natCast]; omega⟩

theorem forwardGaussMap_evalForwardTree_bracket_cons {a : ℕ+} {l : List ℕ+} (hl : l ≠ [])
    {x : ℝ} (hx : 0 < x) (hv0 : 0 < evalIntRat (forwardBracket l) x)
    (hv1 : evalIntRat (forwardBracket l) x < 1) :
    forwardGaussMap x (evalIntRat (forwardBracket (a :: l)) x) =
        evalIntRat (forwardBracket l) x ∧
      forwardDigit x (evalIntRat (forwardBracket (a :: l)) x) = (a : ℕ) := by
  rcases List.exists_cons_of_ne_nil hl with ⟨b, rest, rfl⟩
  set v := evalIntRat (forwardBracket (b :: rest)) x
  obtain ⟨hp, hq⟩ := evalIntPoly_nonneg_pos_forwardBracket hx (b :: rest)
  have heval : evalIntRat (forwardBracket (a :: b :: rest)) x =
      x / (x + ((a : ℝ) - 1) + v) := by
    rw [forwardBracket_cons_cons]; exact evalRat_forwardPhi1_iter_phi0 a.pos hx hp hq
  set t := evalIntRat (forwardBracket (a :: b :: rest)) x
  have hden : 0 < x + ((a : ℝ) - 1) + v := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast a.pos
    linarith
  have ht0 : t ≠ 0 := heval ▸ (div_pos hx hden).ne'
  have harg : x / t - x = (((a : ℕ) - 1 : ℕ) : ℝ) + v := by
    rw [heval, div_div_eq_mul_div, mul_div_cancel_left₀ _ hx.ne', Nat.cast_sub a.pos, Nat.cast_one]
    ring
  have hfl : ⌊x / t - x⌋ = (((a : ℕ) - 1 : ℕ) : ℤ) := by
    rw [harg, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hv0.le, hv1⟩, add_zero]
  exact ⟨by rw [forwardGaussMap_of_ne_zero ht0, hfl, harg]; simp,
    by rw [forwardDigit_of_ne_zero ht0, hfl, Int.toNat_natCast]; have := a.pos; omega⟩

/-- Every vertex `evalForwardTree x w` (`x > 0`) has a finite `T_x`-expansion. -/
theorem exists_iterate_forwardGaussMap_evalForwardTree_eq_zero {x : ℝ} (hx : 0 < x)
    (w : List Bool) :
    ∃ n ≥ 1, (forwardGaussMap x)^[n] (evalForwardTree x w) = 0 := by
  have hlem : ∀ l : List ℕ+, (hl : l ≠ []) → 2 ≤ (l.getLast hl : ℕ) →
      0 < evalIntRat (forwardBracket l) x ∧ evalIntRat (forwardBracket l) x < 1 ∧
        (forwardGaussMap x)^[l.length] (evalIntRat (forwardBracket l) x) = 0 := by
    intro l; induction l with
    | nil => intro hl _; exact absurd rfl hl
    | cons a rest ih =>
      intro hl hlast; cases rest with
      | nil =>
        have ha2 : 2 ≤ (a : ℕ) := by simpa using hlast
        have heval : evalIntRat (forwardBracket [a]) x = x / (x + (a : ℝ) - 1) := by
          rw [forwardBracket_singleton]; exact evalRat_forwardPhi1_iter_one a.pos hx
        have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        have hden : 0 < x + (a : ℝ) - 1 := by linarith
        have hstep := (forwardGaussMap_evalForwardTree_bracket_one ha2 hx).1
        rw [show (⟨(a : ℕ), by omega⟩ : ℕ+) = a from PNat.eq rfl] at hstep
        exact ⟨heval ▸ div_pos hx hden, by rw [heval, div_lt_one hden]; linarith,
          by simpa using hstep⟩
      | cons b bs =>
        obtain ⟨hv0, hv1, hiter⟩ := ih (List.cons_ne_nil _ _)
          (by simpa [List.getLast_cons] using hlast)
        obtain ⟨hp, hq⟩ := evalIntPoly_nonneg_pos_forwardBracket hx (b :: bs)
        have heval : evalIntRat (forwardBracket (a :: b :: bs)) x =
            x / (x + ((a : ℝ) - 1) + evalIntRat (forwardBracket (b :: bs)) x) := by
          rw [forwardBracket_cons_cons]; exact evalRat_forwardPhi1_iter_phi0 a.pos hx hp hq
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast a.pos
        have hden : 0 < x + ((a : ℝ) - 1) + evalIntRat (forwardBracket (b :: bs)) x := by linarith
        have hstep := (forwardGaussMap_evalForwardTree_bracket_cons (a := a)
          (List.cons_ne_nil b bs) hx hv0 hv1).1
        exact ⟨heval ▸ div_pos hx hden, by rw [heval, div_lt_one hden]; linarith,
          by rw [List.length_cons, Function.iterate_succ_apply, hstep, hiter]⟩
  have hne := pathToCFWord_ne_nil w
  obtain ⟨_, _, hiter⟩ := hlem (pathToCFWord w) hne (two_le_getLast_pathToCFWord w)
  refine ⟨(pathToCFWord w).length, List.length_pos_of_ne_nil hne, ?_⟩
  simpa [evalForwardTree_apply, forwardVertex_eq_forwardBracket_pathToCFWord] using hiter

end Papers.arxiv_2512_11595
