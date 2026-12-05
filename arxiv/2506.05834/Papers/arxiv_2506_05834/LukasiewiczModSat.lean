module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Preto, Marcelo Finger, "Regional,
   Lattice and Logical Representations of Neural Networks", arXiv:2506.05834,
   https://arxiv.org/abs/2506.05834, DOI: https://doi.org/10.4204/EPTCS.421.4. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.McNaughton
public import Mathlib.Data.Rat.Defs

import PaperLib.Optimization.PiecewiseLinear.MaxMinLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Łukasiewicz Infinitely-Valued Logic and Representation Modulo Satisfiability

This module formalizes the syntax, `[0, 1]`-valued semantics, derived connectives, and semantics
modulo satisfiability (`\text{\L}_\infty\text{-MODSAT}`) of Łukasiewicz infinitely-valued
propositional logic, culminating in the constructive representation modulo satisfiability of
rational constants and of arbitrary continuous rational piecewise-affine functions on `[0, 1]^n`.

## Main declarations

- `Papers.arxiv_2506_05834.LukFormula`: propositional formulas freely generated from variables in
  `V` by truncated disjunction `lorPlus` (`⊕`) and negation `lnot` (`¬`), together with derived
  connectives `landTimes` (`⊙`), `limp` (`→`), `lmax` (`∨`), `lmin` (`∧`), `liff` (`↔`), constant
  `botFormula` (`\mathbf{0}`), iterated disjunction `nsmulFormula`, and nonempty finite lattice
  aggregations `listMaxFormula`, `listMinFormula`, `finsetMaxFormula`, and `finsetMinFormula`.
- `Papers.arxiv_2506_05834.LukValuation`,
  `Papers.arxiv_2506_05834.LukValuation.ofAssign`,
  `Papers.arxiv_2506_05834.lukValuationEquivAssign`,
  `Papers.arxiv_2506_05834.LukValuation.toUnitInterval`: bundled `[0, 1]`-valued Łukasiewicz
  valuations, their equivalence with variable assignments `V → unitInterval`, exact real evaluation
  laws for all primitive and derived connectives, and compatibility with `MVAlgebra` operations on
  `unitInterval`.
- `Papers.arxiv_2506_05834.ValMod`, `Papers.arxiv_2506_05834.RepresentsModSat`,
  `Papers.arxiv_2506_05834.RepresentsModSat.of_exists_and_eval`: semantics modulo satisfiability
  `\mathbf{Val}_Φ` and representation of functions `[0, 1]^n → [0, 1]` modulo satisfiability.
- `Papers.arxiv_2506_05834.invConstAx`,
  `Papers.arxiv_2506_05834.valMod_invConstAx_nonempty`,
  `Papers.arxiv_2506_05834.val_var_of_mem_valMod_invConstAx`,
  `Papers.arxiv_2506_05834.representsModSat_invConst`,
  `Papers.arxiv_2506_05834.representsModSat_ratConst`: exact `\text{\L}_\infty\text{-MODSAT}`
  representation of rational constants `1 / b` and `a / b` in `[0, 1]`.
- `Papers.arxiv_2506_05834.exists_representsModSat_of_ratAffine_cover`: constructive existence of
  a finite-axiom `\text{\L}_\infty\text{-MODSAT}` representation `(φ, Φ)` for every continuous
  `[0, 1]`-valued function on `McNaughton.unitCube n` covered by finitely many rational affine
  pieces.

## Source correspondence

All anchors refer to `latlognn.tex` (`arXiv:2506.05834v1`, Section 2,
lines 287–318):

- Lines 287–291: `LukFormula`, `LukValuation`,
  `LukValuation.ofAssign`, `lukValuationEquivAssign`, `LukValuation.toUnitInterval`.
- Lines 292–299: `LukFormula.landTimes`, `LukFormula.limp`, `LukFormula.lmax`, `LukFormula.lmin`,
  `LukFormula.liff`, `val_landTimes`, `val_limp`, `val_lmax`, `val_lmin`, `val_liff`,
  `val_limp_eq_one_iff`, `val_liff_eq_one_iff`, `botFormula`, `nsmulFormula`, `finsetMaxFormula`,
  `finsetMinFormula`.
- Lines 302–310: `not_representsModSat_empty_half`, `ValMod`, `RepresentsModSat`,
  `RepresentsModSat.of_exists_and_eval`.
- Lines 311–315: `invConstAx`,
  `valMod_invConstAx_nonempty`, `val_var_of_mem_valMod_invConstAx`, `representsModSat_invConst`,
  `representsModSat_ratConst`.
- Line 317: `exists_representsModSat_of_ratAffine_cover`,
  `exists_representsModSat_example_piecewise`.

## Formalization Notes

None. Note that in line 315 (`arXiv:2506.05834v1`), constant functions taking value `a / b` with
`a ∈ ℕ` are rational McNaughton functions `[0, 1]^n → [0, 1]` when `a ≤ b` (so that `a / b ≤ 1`);
this standing range condition is stated explicitly in `representsModSat_ratConst`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05834

/-! ### Part 1: Syntax and Valuations of Łukasiewicz Infinitely-Valued Logic -/

/-- Formulas of Łukasiewicz infinitely-valued propositional logic freely generated from atomic
propositional variables in `V` by truncated disjunction `⊕` (`lorPlus`) and involutive negation
`¬` (`lnot`). -/
inductive LukFormula (V : Type*) : Type _
  | /-- Atomic propositional variable. -/
    var (x : V) : LukFormula V
  | /-- Łukasiewicz truncated disjunction `φ ⊕ ψ`. -/
    lorPlus (φ ψ : LukFormula V) : LukFormula V
  | /-- Łukasiewicz involutive negation `¬φ`. -/
    lnot (φ : LukFormula V) : LukFormula V

namespace LukFormula

variable {V : Type*}

/-- Decidable equality on `LukFormula V` whenever `V` has decidable equality. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (LukFormula V)
  | .var x, .var y => decidable_of_iff (x = y) (by simp)
  | .lorPlus φ₁ ψ₁, .lorPlus φ₂ ψ₂ =>
    let _ := instDecidableEq φ₁ φ₂
    let _ := instDecidableEq ψ₁ ψ₂
    decidable_of_iff (φ₁ = φ₂ ∧ ψ₁ = ψ₂) (by simp)
  | .lnot φ₁, .lnot φ₂ =>
    let _ := instDecidableEq φ₁ φ₂
    decidable_of_iff (φ₁ = φ₂) (by simp)
  | .var _, .lorPlus _ _ => isFalse (by simp)
  | .var _, .lnot _ => isFalse (by simp)
  | .lorPlus _ _, .var _ => isFalse (by simp)
  | .lorPlus _ _, .lnot _ => isFalse (by simp)
  | .lnot _, .var _ => isFalse (by simp)
  | .lnot _, .lorPlus _ _ => isFalse (by simp)

/-- `LukFormula V` is inhabited whenever `V` is inhabited. -/
instance instInhabited [Inhabited V] : Inhabited (LukFormula V) := ⟨.var default⟩

/-- Łukasiewicz strong conjunction `φ ⊙ ψ := ¬(¬φ ⊕ ¬ψ)`. -/
def landTimes (φ ψ : LukFormula V) : LukFormula V :=
  (φ.lnot.lorPlus ψ.lnot).lnot

/-- Definitional unfolding of `LukFormula.landTimes`. -/
theorem landTimes_def (φ ψ : LukFormula V) :
    φ.landTimes ψ = (φ.lnot.lorPlus ψ.lnot).lnot := rfl

/-- Łukasiewicz implication `φ → ψ := ¬φ ⊕ ψ`. -/
def limp (φ ψ : LukFormula V) : LukFormula V :=
  φ.lnot.lorPlus ψ

/-- Definitional unfolding of `LukFormula.limp`. -/
theorem limp_def (φ ψ : LukFormula V) :
    φ.limp ψ = φ.lnot.lorPlus ψ := rfl

/-- Derived Łukasiewicz lattice join (maximum) `φ ∨ ψ := ¬(¬φ ⊕ ψ) ⊕ ψ`. -/
def lmax (φ ψ : LukFormula V) : LukFormula V :=
  ((φ.lnot.lorPlus ψ).lnot).lorPlus ψ

/-- Definitional unfolding of `LukFormula.lmax`. -/
theorem lmax_def (φ ψ : LukFormula V) :
    φ.lmax ψ = ((φ.lnot.lorPlus ψ).lnot).lorPlus ψ := rfl

/-- Derived Łukasiewicz lattice meet (minimum) `φ ∧ ψ := ¬(¬φ ∨ ¬ψ)`. -/
def lmin (φ ψ : LukFormula V) : LukFormula V :=
  (φ.lnot.lmax ψ.lnot).lnot

/-- Definitional unfolding of `LukFormula.lmin`. -/
theorem lmin_def (φ ψ : LukFormula V) :
    φ.lmin ψ = (φ.lnot.lmax ψ.lnot).lnot := rfl

/-- Derived Łukasiewicz bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def liff (φ ψ : LukFormula V) : LukFormula V :=
  (φ.limp ψ).lmin (ψ.limp φ)

/-- Definitional unfolding of `LukFormula.liff`. -/
theorem liff_def (φ ψ : LukFormula V) :
    φ.liff ψ = (φ.limp ψ).lmin (ψ.limp φ) := rfl

/-- Recursive truth-value evaluation in `ℝ` induced by a propositional variable assignment
`α : V → unitInterval`. -/
def evalAssign (α : V → unitInterval) : LukFormula V → ℝ
  | .var x => (α x : ℝ)
  | .lorPlus φ ψ => min 1 (evalAssign α φ + evalAssign α ψ)
  | .lnot φ => 1 - evalAssign α φ

/-- Atomic evaluation of `LukFormula.evalAssign`. -/
@[simp, grind =] theorem evalAssign_var (α : V → unitInterval) (x : V) :
    evalAssign α (.var x) = (α x : ℝ) := rfl

/-- Disjunction clause for `LukFormula.evalAssign`. -/
@[simp, grind =] theorem evalAssign_lorPlus (α : V → unitInterval) (φ ψ : LukFormula V) :
    evalAssign α (φ.lorPlus ψ) = min 1 (evalAssign α φ + evalAssign α ψ) := rfl

/-- Negation clause for `LukFormula.evalAssign`. -/
@[simp, grind =] theorem evalAssign_lnot (α : V → unitInterval) (φ : LukFormula V) :
    evalAssign α φ.lnot = 1 - evalAssign α φ := rfl

/-- Every formula evaluates under `evalAssign α` into `[0, 1]`. -/
theorem evalAssign_mem_Icc (α : V → unitInterval) :
    ∀ φ : LukFormula V, 0 ≤ evalAssign α φ ∧ evalAssign α φ ≤ 1
  | .var x => (α x).2
  | .lorPlus φ ψ =>
    ⟨le_min zero_le_one (add_nonneg (evalAssign_mem_Icc α φ).1 (evalAssign_mem_Icc α ψ).1),
      min_le_left 1 _⟩
  | .lnot φ =>
    ⟨sub_nonneg.mpr (evalAssign_mem_Icc α φ).2, sub_le_self 1 (evalAssign_mem_Icc α φ).1⟩

end LukFormula

/-- A valuation `v : LukFormula V → ℝ` of Łukasiewicz infinitely-valued logic assigning to every
formula a real truth value in `[0, 1]` and satisfying `v (φ ⊕ ψ) = min 1 (v φ + v ψ)` and
`v (¬φ) = 1 - v φ`. -/
structure LukValuation (V : Type*) where
  /-- Underlying truth-value function into `ℝ`. -/
  toFun : LukFormula V → ℝ
  /-- Every formula receives a truth value in `[0, 1]`. -/
  mem_Icc' : ∀ φ : LukFormula V, 0 ≤ toFun φ ∧ toFun φ ≤ 1
  /-- Semantic law for Łukasiewicz truncated disjunction `⊕`. -/
  map_lorPlus' : ∀ φ ψ : LukFormula V, toFun (φ.lorPlus ψ) = min 1 (toFun φ + toFun ψ)
  /-- Semantic law for Łukasiewicz negation `¬`. -/
  map_lnot' : ∀ φ : LukFormula V, toFun φ.lnot = 1 - toFun φ

namespace LukValuation

variable {V : Type*}

/-- Function coercion from `LukValuation V` to `LukFormula V → ℝ`. -/
instance instFunLike : FunLike (LukValuation V) (LukFormula V) ℝ where
  coe := LukValuation.toFun
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- `LukValuation.toFun` agrees with function coercion. -/
@[simp] theorem toFun_eq_coe (v : LukValuation V) : v.toFun = v := rfl

/-- Coercing a constructed `LukValuation V` yields its underlying function. -/
@[simp] theorem coe_mk (f : LukFormula V → ℝ) (hI hplus hnot) :
    ⇑(⟨f, hI, hplus, hnot⟩ : LukValuation V) = f := rfl

/-- Pointwise extensionality for Łukasiewicz valuations. -/
@[ext] theorem ext {v₁ v₂ : LukValuation V} (h : ∀ φ : LukFormula V, v₁ φ = v₂ φ) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- Nonnegativity `0 ≤ v φ` of any Łukasiewicz valuation. -/
theorem val_nonneg (v : LukValuation V) (φ : LukFormula V) : 0 ≤ v φ :=
  (v.mem_Icc' φ).1

/-- Upper bound `v φ ≤ 1` of any Łukasiewicz valuation. -/
theorem val_le_one (v : LukValuation V) (φ : LukFormula V) : v φ ≤ 1 :=
  (v.mem_Icc' φ).2

/-- Membership `v φ ∈ Set.Icc 0 1` of any Łukasiewicz valuation value. -/
theorem val_mem_Icc (v : LukValuation V) (φ : LukFormula V) : v φ ∈ Set.Icc (0 : ℝ) 1 :=
  v.mem_Icc' φ

/-- Semantic law `v (φ ⊕ ψ) = min 1 (v φ + v ψ)` for Łukasiewicz disjunction. -/
@[simp, grind =] theorem val_lorPlus (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.lorPlus ψ) = min 1 (v φ + v ψ) :=
  v.map_lorPlus' φ ψ

/-- Semantic law `v (¬φ) = 1 - v φ` for Łukasiewicz negation. -/
@[simp, grind =] theorem val_lnot (v : LukValuation V) (φ : LukFormula V) :
    v φ.lnot = 1 - v φ :=
  v.map_lnot' φ

/-- Two Łukasiewicz valuations are equal whenever they agree on all propositional variables. -/
theorem ext_var {v₁ v₂ : LukValuation V}
    (h : ∀ x : V, v₁ (.var x) = v₂ (.var x)) : v₁ = v₂ := by
  ext φ
  induction φ with
  | var x => exact h x
  | lorPlus φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | lnot φ ihφ => simp [ihφ]

/-- Bundled Łukasiewicz valuation induced by a variable assignment `α : V → unitInterval`. -/
def ofAssign (α : V → unitInterval) : LukValuation V where
  toFun := LukFormula.evalAssign α
  mem_Icc' := by exact LukFormula.evalAssign_mem_Icc α
  map_lorPlus' := by intro φ ψ; rfl
  map_lnot' := by intro φ; rfl

/-- Coercion of `ofAssign α` equals `LukFormula.evalAssign α`. -/
theorem coe_ofAssign (α : V → unitInterval) :
    ⇑(ofAssign α) = LukFormula.evalAssign α := rfl

/-- Evaluation of `ofAssign α` on an atomic variable `x` equals `(α x : ℝ)`. -/
@[simp, grind =] theorem ofAssign_var (α : V → unitInterval) (x : V) :
    ofAssign α (.var x) = (α x : ℝ) := rfl

/-- Bundled Łukasiewicz valuation constructed from a real assignment `α : V → ℝ` bounded in
`[0, 1]`. -/
def ofRealAssign (α : V → ℝ) (hα : ∀ x : V, 0 ≤ α x ∧ α x ≤ 1) : LukValuation V :=
  ofAssign (fun x ↦ ⟨α x, hα x⟩)

/-- Evaluation of `ofRealAssign α hα` on an atomic variable `x` equals `α x`. -/
@[simp, grind =] theorem ofRealAssign_var (α : V → ℝ) (hα : ∀ x : V, 0 ≤ α x ∧ α x ≤ 1) (x : V) :
    ofRealAssign α hα (.var x) = α x := rfl

/-- `LukValuation V` is inhabited by the identically-zero variable assignment. -/
instance instInhabited : Inhabited (LukValuation V) :=
  ⟨ofAssign (fun _ ↦ 0)⟩

/-- Truth value of `φ` under `v` bundled as an element of `unitInterval = Set.Icc (0 : ℝ) 1`. -/
def toUnitInterval (v : LukValuation V) (φ : LukFormula V) : unitInterval :=
  ⟨v φ, by exact v.mem_Icc' φ⟩

/-- Definitional unfolding of `LukValuation.toUnitInterval`. -/
theorem toUnitInterval_def (v : LukValuation V) (φ : LukFormula V) :
    v.toUnitInterval φ = ⟨v φ, v.mem_Icc' φ⟩ := rfl

/-- Real coercion of `v.toUnitInterval φ` equals `v φ`. -/
@[simp, grind =] theorem coe_toUnitInterval (v : LukValuation V) (φ : LukFormula V) :
    ((v.toUnitInterval φ : unitInterval) : ℝ) = v φ := rfl

/-- `LukValuation.toUnitInterval` sends `lorPlus` to `MVAlgebra.mvAdd` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_lorPlus (v : LukValuation V) (φ ψ : LukFormula V) :
    v.toUnitInterval (φ.lorPlus ψ) =
      MVAlgebra.mvAdd (v.toUnitInterval φ) (v.toUnitInterval ψ) := by
  ext
  simp [coe_mvAdd_icc, min_comm]

/-- `LukValuation.toUnitInterval` sends `lnot` to `MVAlgebra.mvNeg` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_lnot (v : LukValuation V) (φ : LukFormula V) :
    v.toUnitInterval φ.lnot = MVAlgebra.mvNeg (v.toUnitInterval φ) := by
  ext
  simp [coe_mvNeg_icc]

/-- `LukValuation.toUnitInterval` sends `landTimes` to `MVAlgebra.mvMul` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_landTimes (v : LukValuation V) (φ ψ : LukFormula V) :
    v.toUnitInterval (φ.landTimes ψ) =
      MVAlgebra.mvMul (v.toUnitInterval φ) (v.toUnitInterval ψ) := by
  simp [LukFormula.landTimes_def, MVAlgebra.mvMul_def]

/-- `LukValuation.toUnitInterval` sends `limp` to `MVAlgebra.mvImp` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_limp (v : LukValuation V) (φ ψ : LukFormula V) :
    v.toUnitInterval (φ.limp ψ) =
      MVAlgebra.mvImp (v.toUnitInterval φ) (v.toUnitInterval ψ) := by
  simp [LukFormula.limp_def, MVAlgebra.mvImp_def]

/-- `LukValuation.toUnitInterval` sends `lmax` to `MVAlgebra.mvSup` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_lmax (v : LukValuation V) (φ ψ : LukFormula V) :
    v.toUnitInterval (φ.lmax ψ) =
      MVAlgebra.mvSup (v.toUnitInterval φ) (v.toUnitInterval ψ) := by
  simp [LukFormula.lmax_def, MVAlgebra.mvSup_def]

/-- `LukValuation.toUnitInterval` sends `lmin` to `MVAlgebra.mvInf` on `unitInterval`. -/
@[simp, grind =] theorem toUnitInterval_lmin (v : LukValuation V) (φ ψ : LukFormula V) :
    v.toUnitInterval (φ.lmin ψ) =
      MVAlgebra.mvInf (v.toUnitInterval φ) (v.toUnitInterval ψ) := by
  simp [LukFormula.lmin_def, MVAlgebra.mvInf_def]

end LukValuation

/-- Canonical bijection between Łukasiewicz valuations on `LukFormula V` and `[0, 1]`-valued
assignments on the propositional variables `V`. -/
def lukValuationEquivAssign {V : Type*} : LukValuation V ≃ (V → unitInterval) where
  toFun v x := v.toUnitInterval (.var x)
  invFun := LukValuation.ofAssign
  left_inv := by intro v; exact LukValuation.ext_var (fun _ ↦ rfl)
  right_inv := by intro α; ext x; rfl

/-- Applying `lukValuationEquivAssign` restricts a valuation to atomic propositional variables. -/
@[simp, grind =] theorem lukValuationEquivAssign_apply {V : Type*}
    (v : LukValuation V) (x : V) :
    lukValuationEquivAssign v x = v.toUnitInterval (.var x) := rfl

/-- Inverse of `lukValuationEquivAssign` is `LukValuation.ofAssign`. -/
@[simp, grind =] theorem lukValuationEquivAssign_symm_apply {V : Type*}
    (α : V → unitInterval) :
    lukValuationEquivAssign.symm α = LukValuation.ofAssign α := rfl

/-! ### Part 2: Derived Operators, Semantic Laws, Iterated Disjunction, and Lattice Aggregations -/

section DerivedSemantics

variable {V : Type*}

/-- Valuation law `v (φ ⊙ ψ) = max 0 (v φ + v ψ - 1)` for Łukasiewicz strong conjunction. -/
@[simp, grind =] theorem val_landTimes (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.landTimes ψ) = max 0 (v φ + v ψ - 1) := by
  simp only [LukFormula.landTimes_def, LukValuation.val_lnot, LukValuation.val_lorPlus]
  rcases le_total 0 (v φ + v ψ - 1) with h | h
  · rw [min_eq_right (by linarith), max_eq_right h]; ring
  · rw [min_eq_left (by linarith), max_eq_left h]; ring

/-- Valuation law `v (φ → ψ) = min 1 (1 - v φ + v ψ)` for Łukasiewicz implication. -/
@[simp, grind =] theorem val_limp (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.limp ψ) = min 1 (1 - v φ + v ψ) := by
  simp [LukFormula.limp_def]

/-- Valuation law `v (φ ∨ ψ) = max (v φ) (v ψ)` for Łukasiewicz maximum. -/
@[simp, grind =] theorem val_lmax (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.lmax ψ) = max (v φ) (v ψ) := by
  have hφ := v.val_le_one φ
  have hψ := v.val_le_one ψ
  simp only [LukFormula.lmax_def, LukValuation.val_lorPlus, LukValuation.val_lnot]
  rcases le_total (v φ) (v ψ) with h | h
  · have hmin : min 1 (1 - v φ + v ψ) = 1 := min_eq_left (by linarith)
    rw [hmin, show 1 - 1 + v ψ = v ψ by ring, min_eq_right hψ, max_eq_right h]
  · have hmin : min 1 (1 - v φ + v ψ) = 1 - v φ + v ψ := min_eq_right (by linarith)
    rw [hmin, show 1 - (1 - v φ + v ψ) + v ψ = v φ by ring, min_eq_right hφ, max_eq_left h]

/-- Valuation law `v (φ ∧ ψ) = min (v φ) (v ψ)` for Łukasiewicz minimum. -/
@[simp, grind =] theorem val_lmin (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.lmin ψ) = min (v φ) (v ψ) := by
  simp only [LukFormula.lmin_def, LukValuation.val_lnot, val_lmax]
  rcases le_total (v φ) (v ψ) with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]; ring
  · rw [max_eq_right (by linarith), min_eq_right h]; ring

/-- Valuation law `v (φ ↔ ψ) = 1 - |v φ - v ψ|` for Łukasiewicz bi-implication. -/
@[simp, grind =] theorem val_liff (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.liff ψ) = 1 - |v φ - v ψ| := by
  have hφ0 := v.val_nonneg φ
  have hψ0 := v.val_nonneg ψ
  simp only [LukFormula.liff_def, val_lmin, val_limp]
  rcases le_total (v φ) (v ψ) with h | h
  · rw [min_eq_left (by linarith : 1 ≤ 1 - v φ + v ψ),
      min_eq_right (by linarith : 1 - v ψ + v φ ≤ 1),
      min_eq_right (by linarith : 1 - v ψ + v φ ≤ 1), abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith : 1 - v φ + v ψ ≤ 1),
      min_eq_left (by linarith : 1 ≤ 1 - v ψ + v φ),
      min_eq_left (by linarith : 1 - v φ + v ψ ≤ 1), abs_of_nonneg (by linarith)]
    ring

/-- Łukasiewicz implication `φ → ψ` evaluates to `1` if and only if `v φ ≤ v ψ`. -/
@[grind =] theorem val_limp_eq_one_iff (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.limp ψ) = 1 ↔ v φ ≤ v ψ := by
  rw [val_limp]
  refine ⟨fun h ↦ ?_, fun h ↦ min_eq_left (by linarith)⟩
  have hle : min 1 (1 - v φ + v ψ) ≤ 1 - v φ + v ψ := min_le_right 1 _
  linarith

/-- Łukasiewicz bi-implication `φ ↔ ψ` evaluates to `1` if and only if `v φ = v ψ`. -/
@[grind =] theorem val_liff_eq_one_iff (v : LukValuation V) (φ ψ : LukFormula V) :
    v (φ.liff ψ) = 1 ↔ v φ = v ψ := by
  rw [val_liff]
  refine ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (by linarith)), fun h ↦ by simp [h]⟩

/-- Falsum constant formula `\mathbf{0} := x₀ ⊙ ¬x₀` constructed from a variable `x₀ : V`. -/
def botFormula (x₀ : V) : LukFormula V :=
  (LukFormula.var x₀).landTimes (LukFormula.var x₀).lnot

/-- Definitional unfolding of `botFormula`. -/
theorem botFormula_def (x₀ : V) :
    botFormula x₀ = (LukFormula.var x₀).landTimes (LukFormula.var x₀).lnot := rfl

/-- Every valuation assigns truth value `0` to `botFormula x₀`. -/
@[simp, grind =] theorem val_botFormula (v : LukValuation V) (x₀ : V) :
    v (botFormula x₀) = 0 := by
  simp [botFormula_def]

/-- Iterated Łukasiewicz disjunction `k φ` (`0 ↦ botFormula x₀`, `1 ↦ φ`,
`k + 2 ↦ (k + 1) φ ⊕ φ`). -/
def nsmulFormula (x₀ : V) : ℕ → LukFormula V → LukFormula V
  | 0, _ => botFormula x₀
  | 1, φ => φ
  | k + 2, φ => (nsmulFormula x₀ (k + 1) φ).lorPlus φ

/-- Base case `k = 0` of `nsmulFormula`. -/
@[simp, grind =] theorem nsmulFormula_zero (x₀ : V) (φ : LukFormula V) :
    nsmulFormula x₀ 0 φ = botFormula x₀ := rfl

/-- Base case `k = 1` of `nsmulFormula`. -/
@[simp, grind =] theorem nsmulFormula_one (x₀ : V) (φ : LukFormula V) :
    nsmulFormula x₀ 1 φ = φ := rfl

/-- Recursive step `k + 2` of `nsmulFormula`. -/
theorem nsmulFormula_add_two (x₀ : V) (k : ℕ) (φ : LukFormula V) :
    nsmulFormula x₀ (k + 2) φ = (nsmulFormula x₀ (k + 1) φ).lorPlus φ := rfl

private lemma min_one_add_of_nonneg {a b : ℝ} (hb : 0 ≤ b) :
    min 1 (min 1 a + b) = min 1 (a + b) := by
  rcases le_total 1 a with ha | ha
  · rw [min_eq_left ha, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [min_eq_right ha]

/-- Valuation law `v (nsmulFormula x₀ k φ) = min 1 (k * v φ)` for all `k : ℕ`. -/
@[simp, grind =] theorem val_nsmulFormula (v : LukValuation V) (x₀ : V) (k : ℕ)
    (φ : LukFormula V) :
    v (nsmulFormula x₀ k φ) = min 1 ((k : ℝ) * v φ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [min_eq_right (v.val_le_one φ)]
    | succ m =>
      rw [nsmulFormula_add_two, LukValuation.val_lorPlus, ih,
        min_one_add_of_nonneg (v.val_nonneg φ)]
      congr 1
      push_cast
      ring

/-- Right-associated Łukasiewicz maximum over a nonempty list of indices. -/
def listMaxFormula {ι : Type*} : (l : List ι) → l ≠ [] → (ι → LukFormula V) → LukFormula V
  | [a], _, F => F a
  | a :: b :: tl, _, F => (F a).lmax (listMaxFormula (b :: tl) (List.cons_ne_nil b tl) F)

/-- Right-associated Łukasiewicz minimum over a nonempty list of indices. -/
def listMinFormula {ι : Type*} : (l : List ι) → l ≠ [] → (ι → LukFormula V) → LukFormula V
  | [a], _, F => F a
  | a :: b :: tl, _, F => (F a).lmin (listMinFormula (b :: tl) (List.cons_ne_nil b tl) F)

private lemma le_val_listMaxFormula (v : LukValuation V) {ι : Type*} :
    ∀ (l : List ι) (hl : l ≠ []) (F : ι → LukFormula V) {i : ι},
      i ∈ l → v (F i) ≤ v (listMaxFormula l hl F)
  | [a], _, F, _, hi => by
    rcases List.mem_singleton.mp hi with rfl
    exact le_rfl
  | a :: b :: tl, _, F, i, hi => by
    rw [listMaxFormula, val_lmax]
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact le_max_left _ _
    · exact (le_val_listMaxFormula v (b :: tl) (List.cons_ne_nil b tl) F hi').trans
        (le_max_right _ _)

private lemma val_listMaxFormula_le (v : LukValuation V) {ι : Type*} :
    ∀ (l : List ι) (hl : l ≠ []) (F : ι → LukFormula V) {c : ℝ},
      (∀ i ∈ l, v (F i) ≤ c) → v (listMaxFormula l hl F) ≤ c
  | [a], _, F, _, hc => hc a (List.mem_singleton.mpr rfl)
  | a :: b :: tl, _, F, _, hc => by
    rw [listMaxFormula, val_lmax]
    exact max_le (hc a List.mem_cons_self)
      (val_listMaxFormula_le v (b :: tl) (List.cons_ne_nil b tl) F
        fun i hi ↦ hc i (List.mem_cons_of_mem a hi))

private lemma val_listMinFormula_le (v : LukValuation V) {ι : Type*} :
    ∀ (l : List ι) (hl : l ≠ []) (F : ι → LukFormula V) {i : ι},
      i ∈ l → v (listMinFormula l hl F) ≤ v (F i)
  | [a], _, F, _, hi => by
    rcases List.mem_singleton.mp hi with rfl
    exact le_rfl
  | a :: b :: tl, _, F, i, hi => by
    rw [listMinFormula, val_lmin]
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans
        (val_listMinFormula_le v (b :: tl) (List.cons_ne_nil b tl) F hi')

private lemma le_val_listMinFormula (v : LukValuation V) {ι : Type*} :
    ∀ (l : List ι) (hl : l ≠ []) (F : ι → LukFormula V) {c : ℝ},
      (∀ i ∈ l, c ≤ v (F i)) → c ≤ v (listMinFormula l hl F)
  | [a], _, F, _, hc => hc a (List.mem_singleton.mpr rfl)
  | a :: b :: tl, _, F, _, hc => by
    rw [listMinFormula, val_lmin]
    exact le_min (hc a List.mem_cons_self)
      (le_val_listMinFormula v (b :: tl) (List.cons_ne_nil b tl) F
        fun i hi ↦ hc i (List.mem_cons_of_mem a hi))

/-- Nonempty `Finset` Łukasiewicz maximum aggregating `F : ι → LukFormula V` over `S`. -/
noncomputable def finsetMaxFormula {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (F : ι → LukFormula V) : LukFormula V :=
  listMaxFormula S.toList (by exact Finset.Nonempty.toList_ne_nil hS) F

/-- Nonempty `Finset` Łukasiewicz minimum aggregating `F : ι → LukFormula V` over `S`. -/
noncomputable def finsetMinFormula {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (F : ι → LukFormula V) : LukFormula V :=
  listMinFormula S.toList (by exact Finset.Nonempty.toList_ne_nil hS) F

/-- Valuation of `finsetMaxFormula S hS F` equals `S.sup' hS (fun i ↦ v (F i))`. -/
@[simp, grind =] theorem val_finsetMaxFormula (v : LukValuation V) {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (F : ι → LukFormula V) :
    v (finsetMaxFormula S hS F) = S.sup' hS (fun i ↦ v (F i)) := by
  refine le_antisymm ?_ ?_
  · exact val_listMaxFormula_le v S.toList _ F fun i hi ↦
      Finset.le_sup' (fun j ↦ v (F j)) (Finset.mem_toList.mp hi)
  · exact Finset.sup'_le hS _ fun i hi ↦
      le_val_listMaxFormula v S.toList _ F (Finset.mem_toList.mpr hi)

/-- Valuation of `finsetMinFormula S hS F` equals `S.inf' hS (fun i ↦ v (F i))`. -/
@[simp, grind =] theorem val_finsetMinFormula (v : LukValuation V) {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (F : ι → LukFormula V) :
    v (finsetMinFormula S hS F) = S.inf' hS (fun i ↦ v (F i)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hS _ fun i hi ↦
      val_listMinFormula_le v S.toList _ F (Finset.mem_toList.mpr hi)
  · exact le_val_listMinFormula v S.toList _ F fun i hi ↦
      Finset.inf'_le (fun j ↦ v (F j)) (Finset.mem_toList.mp hi)

end DerivedSemantics

/-! ### Part 3: Semantics Modulo Satisfiability (`ValMod` and `RepresentsModSat`) -/

/-- Semantics modulo satisfiability `\mathbf{Val}_Φ`, consisting of all Łukasiewicz valuations `v`
that satisfy `v ψ = 1` for every formula `ψ ∈ Φ`. -/
def ValMod {V : Type*} (Φ : Set (LukFormula V)) : Set (LukValuation V) :=
  {v | ∀ ψ ∈ Φ, v ψ = 1}

/-- Definitional unfolding of `ValMod`. -/
theorem valMod_def {V : Type*} (Φ : Set (LukFormula V)) :
    ValMod Φ = {v | ∀ ψ ∈ Φ, v ψ = 1} := rfl

/-- Membership characterization for `ValMod Φ`. -/
@[simp, grind =] theorem mem_valMod_iff {V : Type*} {Φ : Set (LukFormula V)}
    {v : LukValuation V} :
    v ∈ ValMod Φ ↔ ∀ ψ ∈ Φ, v ψ = 1 := Iff.rfl

/-- Antitonicity of `ValMod` with respect to set inclusion of axiom sets. -/
theorem valMod_anti {V : Type*} {Φ Ψ : Set (LukFormula V)} (h : Φ ⊆ Ψ) :
    ValMod Ψ ⊆ ValMod Φ :=
  fun _ hv ψ hψ ↦ hv ψ (h hψ)

/-- Representation modulo satisfiability (`\text{\L}_\infty\text{-MODSAT}`): relative to
distinguished propositional variables `X : Fin n → V`, the pair `(φ, Φ)` represents
`f : (Fin n → ℝ) → ℝ` on `[0, 1]^n` if:
1. every input vector in `McNaughton.unitCube n` is realized on `X` by some `v ∈ ValMod Φ`;
2. valuations in `ValMod Φ` agreeing on `X` agree on `φ`; and
3. `f (fun i ↦ v (var (X i))) = v φ` for every `v ∈ ValMod Φ`. -/
def RepresentsModSat {V : Type*} {n : ℕ} (X : Fin n → V) (φ : LukFormula V)
    (Φ : Set (LukFormula V)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x ∈ McNaughton.unitCube n, ∃ v ∈ ValMod Φ, ∀ i : Fin n, v (LukFormula.var (X i)) = x i) ∧
  (∀ v ∈ ValMod Φ, ∀ v' ∈ ValMod Φ,
    (∀ i : Fin n, v (LukFormula.var (X i)) = v' (LukFormula.var (X i))) → v φ = v' φ) ∧
  (∀ v ∈ ValMod Φ, f (fun i ↦ v (LukFormula.var (X i))) = v φ)

/-- Definitional unfolding of `RepresentsModSat`. -/
theorem representsModSat_def {V : Type*} {n : ℕ} (X : Fin n → V) (φ : LukFormula V)
    (Φ : Set (LukFormula V)) (f : (Fin n → ℝ) → ℝ) :
    RepresentsModSat X φ Φ f =
      ((∀ x ∈ McNaughton.unitCube n,
          ∃ v ∈ ValMod Φ, ∀ i : Fin n, v (LukFormula.var (X i)) = x i) ∧
       (∀ v ∈ ValMod Φ, ∀ v' ∈ ValMod Φ,
          (∀ i : Fin n, v (LukFormula.var (X i)) = v' (LukFormula.var (X i))) → v φ = v' φ) ∧
       (∀ v ∈ ValMod Φ, f (fun i ↦ v (LukFormula.var (X i))) = v φ)) := rfl

/-- Logical equivalence unfolding `RepresentsModSat`. -/
@[simp, grind =] theorem representsModSat_iff {V : Type*} {n : ℕ} {X : Fin n → V}
    {φ : LukFormula V} {Φ : Set (LukFormula V)} {f : (Fin n → ℝ) → ℝ} :
    RepresentsModSat X φ Φ f ↔
      (∀ x ∈ McNaughton.unitCube n,
        ∃ v ∈ ValMod Φ, ∀ i : Fin n, v (LukFormula.var (X i)) = x i) ∧
      (∀ v ∈ ValMod Φ, ∀ v' ∈ ValMod Φ,
        (∀ i : Fin n, v (LukFormula.var (X i)) = v' (LukFormula.var (X i))) → v φ = v' φ) ∧
      (∀ v ∈ ValMod Φ, f (fun i ↦ v (LukFormula.var (X i))) = v φ) := Iff.rfl

/-- Constructor for `RepresentsModSat` from input realizability and evaluation agreement, deriving
functional uniqueness on `ValMod Φ` automatically. -/
theorem RepresentsModSat.of_exists_and_eval {V : Type*} {n : ℕ} {X : Fin n → V}
    {φ : LukFormula V} {Φ : Set (LukFormula V)} {f : (Fin n → ℝ) → ℝ}
    (hexists : ∀ x ∈ McNaughton.unitCube n,
      ∃ v ∈ ValMod Φ, ∀ i : Fin n, v (LukFormula.var (X i)) = x i)
    (heval : ∀ v ∈ ValMod Φ, f (fun i ↦ v (LukFormula.var (X i))) = v φ) :
    RepresentsModSat X φ Φ f := by
  refine ⟨hexists, fun v hv v' hv' hX ↦ ?_, heval⟩
  rw [← heval v hv, ← heval v' hv', funext hX]

/-- Every function representable in `\text{\L}_\infty\text{-MODSAT}` maps `McNaughton.unitCube n`
into `[0, 1]`. -/
theorem RepresentsModSat.mem_Icc_of_mem_unitCube {V : Type*} {n : ℕ} {X : Fin n → V}
    {φ : LukFormula V} {Φ : Set (LukFormula V)} {f : (Fin n → ℝ) → ℝ}
    (hrep : RepresentsModSat X φ Φ f) {x : Fin n → ℝ} (hx : x ∈ McNaughton.unitCube n) :
    0 ≤ f x ∧ f x ≤ 1 := by
  rcases hrep.1 x hx with ⟨v, hv, hvx⟩
  have hfx : f x = v φ := by rw [← funext hvx, hrep.2.2 v hv]
  rw [hfx]
  exact v.mem_Icc' φ

private lemma ofAssign_zero_eq_zero_or_one {V : Type*} :
    ∀ φ : LukFormula V,
      LukValuation.ofAssign (fun _ : V ↦ (0 : unitInterval)) φ = 0 ∨
      LukValuation.ofAssign (fun _ : V ↦ (0 : unitInterval)) φ = 1
  | .var _ => Or.inl rfl
  | .lorPlus φ ψ => by
    rw [LukValuation.val_lorPlus]
    rcases ofAssign_zero_eq_zero_or_one φ with hφ | hφ <;>
      rcases ofAssign_zero_eq_zero_or_one ψ with hψ | hψ <;>
      simp [hφ, hψ]
  | .lnot φ => by
    rw [LukValuation.val_lnot]
    rcases ofAssign_zero_eq_zero_or_one φ with hφ | hφ <;> simp [hφ]

/-- Plain `\text{\L}_\infty` without satisfiability axioms (`Φ = ∅`) cannot represent the rational
constant function `x ↦ 1 / 2` on `[0, 1]^n`, witnessing the necessity of representation modulo
satisfiability for rational McNaughton functions. -/
theorem not_representsModSat_empty_half {V : Type*} {n : ℕ} (X : Fin n → V) :
    ¬ ∃ φ : LukFormula V, RepresentsModSat X φ ∅ (fun _ ↦ (1 / 2 : ℝ)) := by
  rintro ⟨φ, _, _, heval⟩
  let v₀ : LukValuation V := LukValuation.ofAssign (fun _ ↦ 0)
  have hv₀ : v₀ ∈ ValMod (∅ : Set (LukFormula V)) := by simp
  have hhalf : (1 / 2 : ℝ) = v₀ φ := heval v₀ hv₀
  rcases ofAssign_zero_eq_zero_or_one (V := V) φ with h0 | h1 <;> linarith

/-! ### Part 4: Representation Modulo Satisfiability of Rational Constants -/

/-- Axiom formula `Z_{1/b} ↔ ¬(b - 1) Z_{1/b}` defining the reciprocal constant `1 / b` in
`\text{\L}_\infty\text{-MODSAT}`. -/
def invConstAx {V : Type*} (z : V) (b : ℕ) : LukFormula V :=
  (LukFormula.var z).liff (nsmulFormula z (b - 1) (LukFormula.var z)).lnot

/-- Definitional unfolding of `invConstAx`. -/
theorem invConstAx_def {V : Type*} (z : V) (b : ℕ) :
    invConstAx z b =
      (LukFormula.var z).liff (nsmulFormula z (b - 1) (LukFormula.var z)).lnot := rfl

/-- For `0 < b`, a valuation `v` satisfies `invConstAx z b` if and only if `v (var z) = 1 / b`. -/
theorem mem_valMod_invConstAx_iff {V : Type*} {z : V} {b : ℕ} (hb : 0 < b)
    {v : LukValuation V} :
    v ∈ ValMod ({invConstAx z b} : Set (LukFormula V)) ↔
      v (LukFormula.var z) = 1 / (b : ℝ) := by
  have hb1 : 1 ≤ b := hb
  have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [mem_valMod_iff, Set.forall_mem_singleton, invConstAx_def, val_liff_eq_one_iff,
    LukValuation.val_lnot, val_nsmulFormula]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases le_or_gt (((b - 1 : ℕ) : ℝ) * v (.var z)) 1 with hle | hgt
    · rw [min_eq_right hle, hb_cast] at h
      have hmul : (b : ℝ) * v (.var z) = 1 := by linarith
      exact (eq_div_iff hb_pos.ne').mpr (by linarith)
    · rw [min_eq_left hgt.le] at h
      have hz0 : v (.var z) = 0 := by linarith
      rw [hz0, mul_zero] at hgt
      linarith
  · rw [h, hb_cast]
    have hprod : ((b : ℝ) - 1) * (1 / (b : ℝ)) = 1 - 1 / (b : ℝ) := by field_simp
    have hle : ((b : ℝ) - 1) * (1 / (b : ℝ)) ≤ 1 := by
      rw [hprod]; linarith [one_div_nonneg.mpr hb_pos.le]
    rw [min_eq_right hle, hprod]
    ring

/-- For `0 < b`, the semantics modulo satisfiability `ValMod {invConstAx z b}` is nonempty. -/
theorem valMod_invConstAx_nonempty {V : Type*} (z : V) {b : ℕ} (hb : 0 < b) :
    (ValMod ({invConstAx z b} : Set (LukFormula V))).Nonempty := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hIcc : 0 ≤ 1 / (b : ℝ) ∧ 1 / (b : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ hb1 (by positivity)⟩
  refine ⟨LukValuation.ofRealAssign (fun _ ↦ 1 / (b : ℝ)) (fun _ ↦ hIcc), ?_⟩
  rw [mem_valMod_invConstAx_iff hb, LukValuation.ofRealAssign_var]

/-- For `0 < b`, every valuation in `ValMod {invConstAx z b}` assigns value `1 / b` to `var z`. -/
theorem val_var_of_mem_valMod_invConstAx {V : Type*} {z : V} {b : ℕ} (hb : 0 < b)
    {v : LukValuation V} (hv : v ∈ ValMod ({invConstAx z b} : Set (LukFormula V))) :
    v (LukFormula.var z) = 1 / (b : ℝ) :=
  (mem_valMod_invConstAx_iff hb).mp hv

/-- Representation of the constant function `1 / b` (`0 < b`) in `\text{\L}_\infty\text{-MODSAT}`
by `(var z, {invConstAx z b})` whenever `X` is injective and `z` is fresh with respect to `X`. -/
theorem representsModSat_invConst {V : Type*} {n : ℕ} {X : Fin n → V}
    (hX : Function.Injective X) {z : V} (hz : ∀ i : Fin n, z ≠ X i) {b : ℕ} (hb : 0 < b) :
    RepresentsModSat X (LukFormula.var z) ({invConstAx z b} : Set (LukFormula V))
      (fun _ ↦ 1 / (b : ℝ)) := by
  classical
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hIcc_inv : 0 ≤ 1 / (b : ℝ) ∧ 1 / (b : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ hb1 (by positivity)⟩
  refine RepresentsModSat.of_exists_and_eval (fun x hx ↦ ?_)
    (fun v hv ↦ (val_var_of_mem_valMod_invConstAx hb hv).symm)
  let α : V → ℝ := fun w ↦ if h : ∃ i : Fin n, X i = w then x h.choose else 1 / (b : ℝ)
  have hα : ∀ w : V, 0 ≤ α w ∧ α w ≤ 1 := fun w ↦ by
    dsimp only [α]
    split_ifs with h
    · exact hx h.choose
    · exact hIcc_inv
  refine ⟨LukValuation.ofRealAssign α hα, ?_, fun i ↦ ?_⟩
  · rw [mem_valMod_invConstAx_iff hb, LukValuation.ofRealAssign_var]
    dsimp only [α]
    split_ifs with h
    · rcases h with ⟨i, hi⟩
      exact absurd hi.symm (hz i)
    · rfl
  · rw [LukValuation.ofRealAssign_var]
    dsimp only [α]
    split_ifs with hex
    · rw [hX hex.choose_spec]
    · exact absurd ⟨i, rfl⟩ hex

/-- Representation of the rational constant function `a / b` (`0 < b`, `a ≤ b`) in
`\text{\L}_\infty\text{-MODSAT}` by `(nsmulFormula z a (var z), {invConstAx z b})`. -/
theorem representsModSat_ratConst {V : Type*} {n : ℕ} {X : Fin n → V}
    (hX : Function.Injective X) {z : V} (hz : ∀ i : Fin n, z ≠ X i)
    {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) :
    RepresentsModSat X (nsmulFormula z a (LukFormula.var z))
      ({invConstAx z b} : Set (LukFormula V)) (fun _ ↦ (a : ℝ) / (b : ℝ)) := by
  refine RepresentsModSat.of_exists_and_eval (representsModSat_invConst hX hz hb).1 (fun v hv ↦ ?_)
  have hvz := val_var_of_mem_valMod_invConstAx hb hv
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [val_nsmulFormula, hvz, mul_one_div,
    min_eq_right (div_le_one_of_le₀ hab_real hb_pos.le)]

/-! ### Part 5: Constructive MODSAT Representation of Rational Piecewise-Affine Functions -/

section PiecewiseAffineModSat

private def ratPieceAffine {n : ℕ} (c : ℚ × (Fin n → ℚ)) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (c.1 : ℝ) + ∑ r : Fin n, (c.2 r : ℝ) * x r
  linear := ∑ r : Fin n, (c.2 r : ℝ) • LinearMap.proj r
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring

@[simp] private lemma ratPieceAffine_apply {n : ℕ} (c : ℚ × (Fin n → ℚ)) (x : Fin n → ℝ) :
    ratPieceAffine c x = (c.1 : ℝ) + ∑ r : Fin n, (c.2 r : ℝ) * x r := rfl

private def trunc01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma trunc01_mono : Monotone trunc01 :=
  fun _ _ h ↦ max_le_max_left 0 (min_le_min_left 1 h)

private lemma trunc01_eq_self {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) : trunc01 t = t := by
  rw [trunc01, min_eq_right ht.2, max_eq_right ht.1]

private lemma min_one_max_zero_eq_trunc01 (t : ℝ) : min 1 (max 0 t) = trunc01 t := by
  dsimp only [trunc01]
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_left ht0, min_eq_right (ht0.trans zero_le_one), max_eq_left ht0,
      min_eq_right zero_le_one]
  · rcases le_total t 1 with ht1 | ht1
    · rw [max_eq_right ht0, min_eq_right ht1, max_eq_right ht0]
    · rw [max_eq_right ht0, min_eq_left ht1, max_eq_right zero_le_one]

private lemma mono_map_sup' {α : Type*} {m : ℝ → ℝ} (hm : Monotone m) (S : Finset α)
    (hS : S.Nonempty) (u : α → ℝ) :
    m (S.sup' hS u) = S.sup' hS (fun a ↦ m (u a)) := by
  refine le_antisymm ?_ (Finset.sup'_le hS _ fun a ha ↦ hm (Finset.le_sup' u ha))
  rcases Finset.exists_mem_eq_sup' hS u with ⟨a, ha, heq⟩
  rw [heq]
  exact Finset.le_sup' (fun b ↦ m (u b)) ha

private lemma mono_map_inf' {α : Type*} {m : ℝ → ℝ} (hm : Monotone m) (S : Finset α)
    (hS : S.Nonempty) (u : α → ℝ) :
    m (S.inf' hS u) = S.inf' hS (fun a ↦ m (u a)) := by
  refine le_antisymm (Finset.le_inf' hS _ fun a ha ↦ hm (Finset.inf'_le u ha)) ?_
  rcases Finset.exists_mem_eq_inf' hS u with ⟨a, ha, heq⟩
  rw [heq]
  exact Finset.inf'_le (fun b ↦ m (u b)) ha

private def intNum (d : ℕ) (q : ℚ) : ℤ :=
  q.num * ((d / q.den : ℕ) : ℤ)

private lemma cast_intNum_eq {d : ℕ} {q : ℚ} (hq : q.den ∣ d) :
    (intNum d q : ℝ) = (q : ℝ) * (d : ℝ) := by
  have hmul : (q.den : ℝ) * ((d / q.den : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hq
  calc (intNum d q : ℝ)
      = (q.num : ℝ) * ((d / q.den : ℕ) : ℝ) := by
          rw [intNum, Int.cast_mul, Int.cast_natCast]
    _ = ((q : ℝ) * (q.den : ℝ)) * ((d / q.den : ℕ) : ℝ) := by
          rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
    _ = (q : ℝ) * ((q.den : ℝ) * ((d / q.den : ℕ) : ℝ)) := by ring
    _ = (q : ℝ) * (d : ℝ) := by rw [hmul]

private lemma toNat_sub_neg_toNat (m : ℤ) :
    ((m.toNat : ℕ) : ℝ) - (((-m).toNat : ℕ) : ℝ) = (m : ℝ) := by
  have hz : (m.toNat : ℤ) - ((-m).toNat : ℤ) = m := by omega
  exact_mod_cast hz

private lemma toNat_le_natAbs (m : ℤ) : m.toNat ≤ m.natAbs := by omega

private def finLorPlus {V : Type*} (x₀ : V) : {n : ℕ} → (Fin n → LukFormula V) → LukFormula V
  | 0, _ => botFormula x₀
  | _ + 1, F => (F 0).lorPlus (finLorPlus x₀ (fun i ↦ F i.succ))

private lemma val_finLorPlus {V : Type*} (v : LukValuation V) (x₀ : V) :
    ∀ {n : ℕ} (F : Fin n → LukFormula V),
      v (finLorPlus x₀ F) = min 1 (∑ r : Fin n, v (F r))
  | 0, _ => by simp [finLorPlus]
  | _ + 1, F => by
    rw [finLorPlus, LukValuation.val_lorPlus, val_finLorPlus v x₀ (fun i ↦ F i.succ),
      add_comm (v (F 0)), min_one_add_of_nonneg (v.val_nonneg (F 0)), add_comm,
      Fin.sum_univ_succ]

/-- Every continuous `[0, 1]`-valued function on `McNaughton.unitCube n` covered by finitely many
rational affine pieces admits a finite-axiom representation `(φ, Φ)` in
`\text{\L}_\infty\text{-MODSAT}` over countable propositional variables `ℕ`. -/
theorem exists_representsModSat_of_ratAffine_cover {n : ℕ} {X : Fin n → ℕ}
    (hX : Function.Injective X) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (McNaughton.unitCube n))
    (hf_bdd : ∀ x ∈ McNaughton.unitCube n, 0 ≤ f x ∧ f x ≤ 1)
    (hf_cov : ∃ P : Finset (ℚ × (Fin n → ℚ)), ∀ x ∈ McNaughton.unitCube n,
      ∃ c ∈ P, f x = (c.1 : ℝ) + ∑ r : Fin n, (c.2 r : ℝ) * x r) :
    ∃ (φ : LukFormula ℕ) (Φ : Finset (LukFormula ℕ)),
      RepresentsModSat X φ (Φ : Set (LukFormula ℕ)) f := by
  classical
  obtain ⟨P, hP⟩ := hf_cov
  let 𝒜 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := P.image ratPieceAffine
  have hcube_ne : (McNaughton.unitCube n).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have h𝒜_cov : ∀ x ∈ McNaughton.unitCube n, ∃ g ∈ 𝒜, f x = g x := fun x hx ↦
    let ⟨c, hcP, hfx⟩ := hP x hx
    ⟨ratPieceAffine c, Finset.mem_image_of_mem _ hcP, hfx⟩
  obtain ⟨𝒮, h𝒮, h𝒮_sub, h𝒮_rep⟩ :=
    Optimization.exists_max_min_affine_of_continuousOn_convex
      (McNaughton.convex_unitCube n) hcube_ne hf_cont h𝒜_cov
  let pullS : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) → Finset (ℚ × (Fin n → ℚ)) :=
    fun S ↦ P.filter (fun c ↦ ratPieceAffine c ∈ S)
  have hpull_ne : ∀ S ∈ 𝒮, (pullS S).Nonempty := fun S hS ↦ by
    rcases (h𝒮_sub S hS).2 with ⟨g, hgS⟩
    rcases Finset.mem_image.mp ((h𝒮_sub S hS).1 hgS) with ⟨c, hcP, rfl⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨hcP, hgS⟩⟩
  have hpull_inf : ∀ (S : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) (hS : S ∈ 𝒮) (x : Fin n → ℝ),
      (pullS S).inf' (hpull_ne S hS) (fun c ↦ ratPieceAffine c x) =
        S.inf' (h𝒮_sub S hS).2 (fun g ↦ g x) := fun S hS x ↦ by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (h𝒮_sub S hS).2 _ fun g hgS ↦ ?_
      rcases Finset.mem_image.mp ((h𝒮_sub S hS).1 hgS) with ⟨c, hcP, rfl⟩
      exact Finset.inf'_le (fun c' ↦ ratPieceAffine c' x) (Finset.mem_filter.mpr ⟨hcP, hgS⟩)
    · exact Finset.le_inf' (hpull_ne S hS) _ fun c hc ↦
        Finset.inf'_le (fun g ↦ g x) (Finset.mem_filter.mp hc).2
  have hf_trunc : ∀ x ∈ McNaughton.unitCube n,
      f x = 𝒮.attach.sup' h𝒮.attach (fun S ↦
        (pullS S.1).inf' (hpull_ne S.1 S.2) (fun c ↦ trunc01 (ratPieceAffine c x))) := by
    intro x hx
    have h1 := congrArg trunc01 (h𝒮_rep x hx)
    rw [trunc01_eq_self (hf_bdd x hx), mono_map_sup' trunc01_mono] at h1
    rw [h1]
    have hterm : ∀ (S : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) (hS : S ∈ 𝒮),
        trunc01 (if hSne : S.Nonempty then S.inf' hSne (fun g ↦ g x) else 0) =
          (pullS S).inf' (hpull_ne S hS) (fun c ↦ trunc01 (ratPieceAffine c x)) := by
      intro S hS
      have hSne : S.Nonempty := (h𝒮_sub S hS).2
      split_ifs
      rw [← hpull_inf S hS x, mono_map_inf' trunc01_mono]
    refine le_antisymm (Finset.sup'_le h𝒮 _ fun S hS ↦ ?_)
      (Finset.sup'_le h𝒮.attach _ fun S _ ↦ ?_)
    · rw [hterm S hS]
      exact Finset.le_sup'
        (fun T : {T // T ∈ 𝒮} ↦
          (pullS T.1).inf' (hpull_ne T.1 T.2) (fun c ↦ trunc01 (ratPieceAffine c x)))
        (Finset.mem_attach 𝒮 ⟨S, hS⟩)
    · rw [← hterm S.1 S.2]
      exact Finset.le_sup'
        (fun T ↦ trunc01 (if hT : T.Nonempty then T.inf' hT (fun g ↦ g x) else 0)) S.2
  let d : ℕ := ∏ c ∈ P, (c.1.den * ∏ r : Fin n, (c.2 r).den)
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun c _ ↦
      mul_ne_zero c.1.den_nz (Finset.prod_ne_zero_iff.mpr fun r _ ↦ (c.2 r).den_nz)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hdvd1 : ∀ {c : ℚ × (Fin n → ℚ)}, c ∈ P → c.1.den ∣ d := fun {c} hc ↦
    dvd_trans (dvd_mul_right _ _)
      (Finset.dvd_prod_of_mem (fun p : ℚ × (Fin n → ℚ) ↦ p.1.den * ∏ s : Fin n, (p.2 s).den) hc)
  have hdvd2 : ∀ {c : ℚ × (Fin n → ℚ)}, c ∈ P → ∀ r : Fin n, (c.2 r).den ∣ d := fun {c} hc r ↦
    dvd_trans
      (dvd_trans (Finset.dvd_prod_of_mem (fun s : Fin n ↦ (c.2 s).den) (Finset.mem_univ r))
        (dvd_mul_left _ _))
      (Finset.dvd_prod_of_mem (fun p : ℚ × (Fin n → ℚ) ↦ p.1.den * ∏ s : Fin n, (p.2 s).den) hc)
  let a₀ : ℚ × (Fin n → ℚ) → ℤ := fun c ↦ intNum d c.1
  let aCoeff : (ℚ × (Fin n → ℚ)) → Fin n → ℤ := fun c r ↦ intNum d (c.2 r)
  let K : ℕ := 1 + P.sup (fun c ↦ (a₀ c).natAbs + ∑ r : Fin n, (aCoeff c r).natAbs)
  have hK_pos : 0 < K := by omega
  let D : ℕ := K * d
  have hD_pos : 0 < D := Nat.mul_pos hK_pos hd_pos
  have hD_cast : (D : ℝ) = (K : ℝ) * (d : ℝ) := Nat.cast_mul K d
  have hK_div_D_le_one : (K : ℝ) / (D : ℝ) ≤ 1 := by
    have hKd : (K : ℝ) ≤ (D : ℝ) := by
      rw [hD_cast]
      exact le_mul_of_one_le_right (Nat.cast_nonneg K) hd_ge_one
    exact div_le_one_of_le₀ hKd (Nat.cast_pos.mpr hD_pos).le
  let z : ℕ := 1 + Finset.univ.sup X
  let y : Fin n → ℕ := fun r ↦ z + 1 + r.1
  have hX_lt_z : ∀ i : Fin n, X i < z := fun i ↦ by
    have hle : X i ≤ Finset.univ.sup X := Finset.le_sup (f := X) (Finset.mem_univ i)
    omega
  have hz_lt_y : ∀ r : Fin n, z < y r := fun r ↦ by dsimp only [y]; omega
  have hy_inj : Function.Injective y := fun r s hrs ↦ Fin.ext (by dsimp only [y] at hrs; omega)
  let Φ : Finset (LukFormula ℕ) :=
    insert (invConstAx z D)
      (Finset.univ.biUnion fun r : Fin n ↦
        {(nsmulFormula z D (.var (y r))).liff (.var (X r)),
         (LukFormula.var (y r)).limp (.var z)})
  let ψSign : (ℚ × (Fin n → ℚ) → ℤ) → ((ℚ × (Fin n → ℚ)) → Fin n → ℤ) →
      (ℚ × (Fin n → ℚ)) → LukFormula ℕ :=
    fun b₀ bCoeff c ↦
      (nsmulFormula z (b₀ c).toNat (.var z)).lorPlus
        (finLorPlus z (fun r ↦ nsmulFormula z (bCoeff c r).toNat (.var (y r))))
  let pieceFormula : (ℚ × (Fin n → ℚ)) → LukFormula ℕ := fun c ↦
    nsmulFormula z K ((ψSign a₀ aCoeff c).landTimes (ψSign (fun c' ↦ -a₀ c')
      (fun c' r ↦ -aCoeff c' r) c).lnot)
  let φ : LukFormula ℕ :=
    finsetMaxFormula 𝒮.attach h𝒮.attach (fun S ↦
      finsetMinFormula (pullS S.1) (hpull_ne S.1 S.2) pieceFormula)
  refine ⟨φ, Φ, RepresentsModSat.of_exists_and_eval (fun x hx ↦ ?_) (fun v hv ↦ ?_)⟩
  · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    let α : ℕ → ℝ := fun w ↦
      if w = z then 1 / (D : ℝ)
      else if h : ∃ r : Fin n, y r = w then x h.choose / (D : ℝ)
      else if h : ∃ i : Fin n, X i = w then x h.choose
      else 0
    have hα : ∀ w : ℕ, 0 ≤ α w ∧ α w ≤ 1 := fun w ↦ by
      dsimp only [α]
      split_ifs with hwz hyw hXw
      · exact ⟨by positivity, div_le_one_of_le₀ hD1 (by positivity)⟩
      · exact ⟨div_nonneg (hx hyw.choose).1 (by positivity),
          div_le_one_of_le₀ ((hx hyw.choose).2.trans hD1) (by positivity)⟩
      · exact hx hXw.choose
      · exact ⟨le_rfl, zero_le_one⟩
    let v : LukValuation ℕ := LukValuation.ofRealAssign α hα
    have hvz : v (.var z) = 1 / (D : ℝ) := by simp [v, α]
    have hvy : ∀ r : Fin n, v (.var (y r)) = x r / (D : ℝ) := fun r ↦ by
      rw [LukValuation.ofRealAssign_var]
      dsimp only [α]
      split_ifs with hwz hex <;>
        first
        | exact absurd hwz (hz_lt_y r).ne'
        | rw [hy_inj hex.choose_spec]
        | exact absurd ⟨r, rfl⟩ hex
    have hvX : ∀ i : Fin n, v (.var (X i)) = x i := fun i ↦ by
      rw [LukValuation.ofRealAssign_var]
      dsimp only [α]
      split_ifs with hwz hexy hexX
      · exact absurd hwz (hX_lt_z i).ne
      · rcases hexy with ⟨r, hr⟩
        linarith [hX_lt_z i, hz_lt_y r]
      · rw [hX hexX.choose_spec]
      · exact absurd ⟨i, rfl⟩ hexX
    refine ⟨v, mem_valMod_iff.mpr fun ψ hψ ↦ ?_, hvX⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hψ) with rfl | hψ'
    · exact mem_valMod_iff.mp ((mem_valMod_invConstAx_iff hD_pos).mpr hvz) _ rfl
    · rcases Finset.mem_biUnion.mp hψ' with ⟨r, -, hψr⟩
      rcases Finset.mem_insert.mp hψr with rfl | hψr'
      · rw [val_liff_eq_one_iff, val_nsmulFormula, hvy r, hvX r,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hD_pos.ne'), min_eq_right (hx r).2]
      · rw [Finset.mem_singleton.mp hψr', val_limp_eq_one_iff, hvy r, hvz]
        exact div_le_div_of_nonneg_right (hx r).2 (Nat.cast_nonneg D)
  · have hvΦ : ∀ ψ ∈ Φ, v ψ = 1 := fun ψ hψ ↦ mem_valMod_iff.mp hv ψ (Finset.mem_coe.mpr hψ)
    have hvz : v (.var z) = 1 / (D : ℝ) :=
      val_var_of_mem_valMod_invConstAx hD_pos
        (mem_valMod_iff.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; exact hvΦ _ (Finset.mem_insert_self _ _))
    let x : Fin n → ℝ := fun i ↦ v (.var (X i))
    have hx_cube : x ∈ McNaughton.unitCube n := fun i ↦ v.mem_Icc' (.var (X i))
    have hvy : ∀ r : Fin n, v (.var (y r)) = x r / (D : ℝ) := fun r ↦ by
      have hmem1 : (nsmulFormula z D (.var (y r))).liff (.var (X r)) ∈ Φ :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, Finset.mem_insert_self _ _⟩)
      have hmem2 : (LukFormula.var (y r)).limp (.var z) ∈ Φ :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      have hle : v (.var (y r)) ≤ 1 / (D : ℝ) := by
        rw [← hvz]; exact (val_limp_eq_one_iff v _ _).mp (hvΦ _ hmem2)
      have hmul_le : (D : ℝ) * v (.var (y r)) ≤ 1 := by
        calc (D : ℝ) * v (.var (y r)) ≤ (D : ℝ) * (1 / (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg D)
          _ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hD_pos.ne')
      have heq := (val_liff_eq_one_iff v _ _).mp (hvΦ _ hmem1)
      rw [val_nsmulFormula, min_eq_right hmul_le] at heq
      exact (eq_div_iff (Nat.cast_ne_zero.mpr hD_pos.ne')).mpr (by linarith [heq])
    have hψSign_val : ∀ (b₀ : ℚ × (Fin n → ℚ) → ℤ)
        (bCoeff : (ℚ × (Fin n → ℚ)) → Fin n → ℤ) (c : ℚ × (Fin n → ℚ)),
        (b₀ c).natAbs + ∑ r : Fin n, (bCoeff c r).natAbs ≤ K →
        v (ψSign b₀ bCoeff c) =
          (((b₀ c).toNat : ℝ) + ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r) / (D : ℝ) := by
      intro b₀ bCoeff c hbK
      have hb0_le : (b₀ c).toNat ≤ K :=
        (toNat_le_natAbs _).trans ((Nat.le_add_right _ _).trans hbK)
      have hb0_val : ((b₀ c).toNat : ℝ) * (1 / (D : ℝ)) ≤ 1 := by
        calc ((b₀ c).toNat : ℝ) * (1 / (D : ℝ))
            ≤ (K : ℝ) * (1 / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hb0_le) (by positivity)
          _ = (K : ℝ) / (D : ℝ) := mul_one_div _ _
          _ ≤ 1 := hK_div_D_le_one
      have hbr_val : ∀ r : Fin n, ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ)) ≤ 1 := fun r ↦ by
        have hbr_le : (bCoeff c r).toNat ≤ K :=
          (toNat_le_natAbs _).trans <|
            (Finset.single_le_sum (fun s _ ↦ Nat.zero_le ((bCoeff c s).natAbs))
              (Finset.mem_univ r)).trans ((Nat.le_add_left _ _).trans hbK)
        calc ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ))
            ≤ (K : ℝ) * (1 / (D : ℝ)) :=
              mul_le_mul (by exact_mod_cast hbr_le)
                (div_le_div_of_nonneg_right (hx_cube r).2 (Nat.cast_nonneg D))
                (div_nonneg (hx_cube r).1 (Nat.cast_nonneg D)) (Nat.cast_nonneg K)
          _ = (K : ℝ) / (D : ℝ) := mul_one_div _ _
          _ ≤ 1 := hK_div_D_le_one
      have hsum_le_K :
          ((b₀ c).toNat : ℝ) + ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r ≤ (K : ℝ) := by
        have h1 : ((b₀ c).toNat : ℝ) ≤ ((b₀ c).natAbs : ℝ) := by
          exact_mod_cast toNat_le_natAbs (b₀ c)
        have h2 : ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r ≤
            ∑ r : Fin n, ((bCoeff c r).natAbs : ℝ) :=
          Finset.sum_le_sum fun r _ ↦
            (mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_cube r).2).trans
              (by exact_mod_cast toNat_le_natAbs (bCoeff c r))
        have h3 : (((b₀ c).natAbs : ℝ) + ∑ r : Fin n, ((bCoeff c r).natAbs : ℝ)) ≤ (K : ℝ) := by
          exact_mod_cast hbK
        linarith
      have htot_le : (((b₀ c).toNat : ℝ) + ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r) /
          (D : ℝ) ≤ 1 :=
        (div_le_div_of_nonneg_right hsum_le_K (Nat.cast_nonneg D)).trans hK_div_D_le_one
      have hsplit : ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ)) =
          (∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r) / (D : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hpart_le : (∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ))) ≤ 1 := by
        have hnonneg : 0 ≤ ((b₀ c).toNat : ℝ) / (D : ℝ) := by positivity
        rw [hsplit]
        linarith [add_div ((b₀ c).toNat : ℝ) (∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r) (D : ℝ)]
      dsimp only [ψSign]
      rw [LukValuation.val_lorPlus, val_nsmulFormula, hvz, min_eq_right hb0_val, val_finLorPlus]
      have hcongr : (∑ r : Fin n, v (nsmulFormula z (bCoeff c r).toNat (.var (y r)))) =
          ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ)) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [val_nsmulFormula, hvy r, min_eq_right (hbr_val r)]
      rw [hcongr, min_eq_right hpart_le]
      have hcomb : ((b₀ c).toNat : ℝ) * (1 / (D : ℝ)) +
          ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * (x r / (D : ℝ)) =
          (((b₀ c).toNat : ℝ) + ∑ r : Fin n, ((bCoeff c r).toNat : ℝ) * x r) / (D : ℝ) := by
        rw [hsplit, add_div, mul_one_div]
      rw [hcomb, min_eq_right htot_le]
    have hpiece_val : ∀ {c : ℚ × (Fin n → ℚ)}, c ∈ P →
        v (pieceFormula c) = trunc01 (ratPieceAffine c x) := fun {c} hcP ↦ by
      have hcK : (a₀ c).natAbs + ∑ r : Fin n, (aCoeff c r).natAbs ≤ K :=
        (Finset.le_sup
          (f := fun c' ↦ (a₀ c').natAbs + ∑ r : Fin n, (aCoeff c' r).natAbs) hcP).trans
          (Nat.le_add_left _ 1)
      have hcK_neg : (-a₀ c).natAbs + ∑ r : Fin n, (-aCoeff c r).natAbs ≤ K := by
        simpa only [Int.natAbs_neg] using hcK
      have hvpos := hψSign_val a₀ aCoeff c hcK
      have hvneg := hψSign_val (fun c' ↦ -a₀ c') (fun c' r ↦ -aCoeff c' r) c hcK_neg
      have hdiff : v (ψSign a₀ aCoeff c) -
          v (ψSign (fun c' ↦ -a₀ c') (fun c' r ↦ -aCoeff c' r) c) =
          ratPieceAffine c x / (K : ℝ) := by
        have hsum_sub : (∑ r : Fin n, ((aCoeff c r).toNat : ℝ) * x r) -
            (∑ r : Fin n, ((-aCoeff c r).toNat : ℝ) * x r) =
            ∑ r : Fin n, (((aCoeff c r).toNat : ℝ) - (((-aCoeff c r).toNat : ℝ))) * x r := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hvpos, hvneg, ← sub_div,
          show (((a₀ c).toNat : ℝ) + ∑ r : Fin n, ((aCoeff c r).toNat : ℝ) * x r) -
              (((-a₀ c).toNat : ℝ) + ∑ r : Fin n, ((-aCoeff c r).toNat : ℝ) * x r) =
              (((a₀ c).toNat : ℝ) - (((-a₀ c).toNat : ℝ))) +
              ∑ r : Fin n, (((aCoeff c r).toNat : ℝ) - (((-aCoeff c r).toNat : ℝ))) * x r by
            linarith [hsum_sub],
          toNat_sub_neg_toNat (a₀ c)]
        have hsum_int : (∑ r : Fin n, (((aCoeff c r).toNat : ℝ) -
            (((-aCoeff c r).toNat : ℝ))) * x r) =
            ∑ r : Fin n, (aCoeff c r : ℝ) * x r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [toNat_sub_neg_toNat (aCoeff c r)]
        rw [hsum_int]
        have ha0_eq : (a₀ c : ℝ) = (c.1 : ℝ) * (d : ℝ) := cast_intNum_eq (hdvd1 hcP)
        have har_eq : (∑ r : Fin n, (aCoeff c r : ℝ) * x r) =
            (d : ℝ) * ∑ r : Fin n, (c.2 r : ℝ) * x r := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [cast_intNum_eq (hdvd2 hcP r)]; ring
        rw [ha0_eq, har_eq, hD_cast, ratPieceAffine_apply]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        field_simp [hd_ne]
      dsimp only [pieceFormula]
      rw [val_nsmulFormula, val_landTimes, LukValuation.val_lnot,
        show v (ψSign a₀ aCoeff c) + (1 - v (ψSign (fun c' ↦ -a₀ c')
          (fun c' r ↦ -aCoeff c' r) c)) - 1 =
          v (ψSign a₀ aCoeff c) - v (ψSign (fun c' ↦ -a₀ c')
          (fun c' r ↦ -aCoeff c' r) c) by ring,
        hdiff, mul_max_of_nonneg _ _ (Nat.cast_nonneg K), mul_zero,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne'), min_one_max_zero_eq_trunc01]
    rw [hf_trunc x hx_cube]
    dsimp only [φ]
    rw [val_finsetMaxFormula]
    refine (Finset.sup'_congr h𝒮.attach rfl fun S _ ↦ ?_).symm
    rw [val_finsetMinFormula]
    exact Finset.inf'_congr (hpull_ne S.1 S.2) rfl fun c hc ↦
      hpiece_val (Finset.mem_filter.mp hc).1

/-- Non-vacuity witness on `[0, 1]^2`: the non-integer rational piecewise-linear function
`f(x₀, x₁) = max 0 (min 1 (4/3 * x₀ - x₁))` satisfies all hypotheses of
`exists_representsModSat_of_ratAffine_cover` and admits a finite-axiom
`\text{\L}_\infty\text{-MODSAT}` representation. -/
theorem exists_representsModSat_example_piecewise :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ max 0 (min 1 ((4 / 3 : ℝ) * x 0 - x 1))
    ∃ (φ : LukFormula ℕ) (Φ : Finset (LukFormula ℕ)),
      RepresentsModSat ![0, 1] φ (Φ : Set (LukFormula ℕ)) f := by
  intro f
  have hX : Function.Injective (![0, 1] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hf_cont : ContinuousOn f (McNaughton.unitCube 2) :=
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)))).continuousOn
  have hf_bdd : ∀ x ∈ McNaughton.unitCube 2, 0 ≤ f x ∧ f x ≤ 1 := fun x _ ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  let c₀ : ℚ × (Fin 2 → ℚ) := (0, 0)
  let c₁ : ℚ × (Fin 2 → ℚ) := (1, 0)
  let c₂ : ℚ × (Fin 2 → ℚ) := (0, ![4 / 3, -1])
  refine exists_representsModSat_of_ratAffine_cover hX hf_cont hf_bdd
    ⟨{c₀, c₁, c₂}, fun x _ ↦ ?_⟩
  let t : ℝ := (4 / 3 : ℝ) * x 0 - x 1
  have hfx_eq : f x = max 0 (min 1 t) := rfl
  rcases le_total t 0 with ht0 | ht0
  · refine ⟨c₀, by simp [c₀], ?_⟩
    rw [hfx_eq, min_eq_right (ht0.trans zero_le_one), max_eq_left ht0]
    simp [c₀]
  · rcases le_total t 1 with ht1 | ht1
    · refine ⟨c₂, by simp [c₂], ?_⟩
      rw [hfx_eq, min_eq_right ht1, max_eq_right ht0]
      simp [t, c₂, Fin.sum_univ_two]
      ring
    · refine ⟨c₁, by simp [c₁], ?_⟩
      rw [hfx_eq, min_eq_left ht1, max_eq_right zero_le_one]
      simp [c₁]

end PiecewiseAffineModSat

end Papers.arxiv_2506_05834
