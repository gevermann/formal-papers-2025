module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPSCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Polynomial-Time Compilation of `FO^0` Formulas to `QPS⁰`

This module defines the variable-slice `FO^0` formula compiler `compileFormula` and proves its
variable bounds, soundness, and polynomial-time computability, supporting the forward direction of
Theorem 3 (`satz:dkt-fuer-exr`) of Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.formulaSize`: fresh variable count for an `FO^0` formula.
* `Papers.arxiv_2502_00680.compileFormula`: closed-form variable-slice `FO^0` formula compiler.

## Main results

* `Papers.arxiv_2502_00680.compileFormula_sound`: soundness of `compileFormula`.
* `Papers.arxiv_2502_00680.pt_compileFormula`: polynomial-time computability of `compileFormula`.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Formula compilation, soundness, completeness, and polynomial time -/

/-- Number of fresh `QPS⁰` variables allocated for compiling an `FO^0` formula on size `n`. -/
@[expose] def formulaSize {σ : RSignature} {d : ℕ} : FO0Formula σ d → ℕ → ℕ
  | .idxEq _ _, _ => 1
  | .rel _ _, _ => 1
  | .numEq t₁ t₂, _ => numTermSize t₁ + numTermSize t₂ + 3
  | .numLe t₁ t₂, _ => numTermSize t₁ + numTermSize t₂ + 4
  | .numLt t₁ t₂, _ => numTermSize t₁ + numTermSize t₂ + 5
  | .not φ, n => formulaSize φ n + 1
  | .and φ ψ, n => formulaSize φ n + formulaSize ψ n + 1
  | .or φ ψ, n => formulaSize φ n + formulaSize ψ n + 1
  | .existsVar φ, n => n * formulaSize φ n + (n + 1)
  | .forallVar φ, n => n * formulaSize φ n + (n + 1)

@[simp] theorem formulaSize_idxEq {σ : RSignature} {d : ℕ} (a b : FO0IdxTerm σ d) (n : ℕ) :
    formulaSize (FO0Formula.idxEq a b) n = 1 := rfl
@[simp] theorem formulaSize_rel {σ : RSignature} {d : ℕ} (r : Fin σ.numRels)
    (args : Fin (σ.relArity r) → FO0IdxTerm σ d) (n : ℕ) :
    formulaSize (FO0Formula.rel r args) n = 1 := rfl
@[simp] theorem formulaSize_numEq {σ : RSignature} {d : ℕ} (t₁ t₂ : FO0NumTerm σ d) (n : ℕ) :
    formulaSize (FO0Formula.numEq t₁ t₂) n = numTermSize t₁ + numTermSize t₂ + 3 := rfl
@[simp] theorem formulaSize_numLe {σ : RSignature} {d : ℕ} (t₁ t₂ : FO0NumTerm σ d) (n : ℕ) :
    formulaSize (FO0Formula.numLe t₁ t₂) n = numTermSize t₁ + numTermSize t₂ + 4 := rfl
@[simp] theorem formulaSize_numLt {σ : RSignature} {d : ℕ} (t₁ t₂ : FO0NumTerm σ d) (n : ℕ) :
    formulaSize (FO0Formula.numLt t₁ t₂) n = numTermSize t₁ + numTermSize t₂ + 5 := rfl
@[simp] theorem formulaSize_not {σ : RSignature} {d : ℕ} (φ : FO0Formula σ d) (n : ℕ) :
    formulaSize (FO0Formula.not φ) n = formulaSize φ n + 1 := rfl
@[simp] theorem formulaSize_and {σ : RSignature} {d : ℕ} (φ ψ : FO0Formula σ d) (n : ℕ) :
    formulaSize (FO0Formula.and φ ψ) n = formulaSize φ n + formulaSize ψ n + 1 := rfl
@[simp] theorem formulaSize_or {σ : RSignature} {d : ℕ} (φ ψ : FO0Formula σ d) (n : ℕ) :
    formulaSize (FO0Formula.or φ ψ) n = formulaSize φ n + formulaSize ψ n + 1 := rfl
@[simp] theorem formulaSize_existsVar {σ : RSignature} {d : ℕ} (φ : FO0Formula σ (d + 1)) (n : ℕ) :
    formulaSize (FO0Formula.existsVar φ) n = n * formulaSize φ n + (n + 1) := rfl
@[simp] theorem formulaSize_forallVar {σ : RSignature} {d : ℕ} (φ : FO0Formula σ (d + 1)) (n : ℕ) :
    formulaSize (FO0Formula.forallVar φ) n = n * formulaSize φ n + (n + 1) := rfl

/-- Positivity of `formulaSize`. -/
theorem formulaSize_pos {σ : RSignature} {d : ℕ} (φ : FO0Formula σ d) (n : ℕ) :
    0 < formulaSize φ n := by
  cases φ <;> simp [formulaSize]

/-- Polynomial-time computability of `formulaSize`. -/
theorem pt_formulaSize {σ : RSignature} {d : ℕ} (φ : FO0Formula σ d) :
    ComputableInPolyTime (formulaSize φ) encUnary encUnary := by
  induction φ with
  | idxEq _ _ => exact .const 1
  | rel _ _ => exact .const 1
  | numEq t₁ t₂ => exact .const (numTermSize t₁ + numTermSize t₂ + 3)
  | numLe t₁ t₂ => exact .const (numTermSize t₁ + numTermSize t₂ + 4)
  | numLt t₁ t₂ => exact .const (numTermSize t₁ + numTermSize t₂ + 5)
  | not _ ih => exact unary_add' ih (.const 1)
  | and _ _ ih₁ ih₂ => exact unary_add' (unary_add' ih₁ ih₂) (.const 1)
  | or _ _ ih₁ ih₂ => exact unary_add' (unary_add' ih₁ ih₂) (.const 1)
  | existsVar _ ih => exact unary_add' (unary_mul' .id' ih) (unary_add' .id' (.const 1))
  | forallVar _ ih => exact unary_add' (unary_mul' .id' ih) (unary_add' .id' (.const 1))

/-- Compile an `FO^0` formula into `QuadPoly` equations starting at variable `base`. -/
@[expose] def compileFormula {σ : RSignature} (hExt : IsDiscreteExt σ) :
    {d : ℕ} → FO0Formula σ d → List Bool → List ℕ → ℕ → List QuadPoly
  | _, .idxEq h₁ h₂, _, ρ, base =>
    [qpConst base (if ρ.getD (hExt.idxTermVar h₁).val 0 = ρ.getD (hExt.idxTermVar h₂).val 0 then
      1 else 0)]
  | _, .rel r args, w, ρ, base =>
    let b : Bool :=
      if hr0 : r.val = 0 then
        w.getD (ρ.getD
          (hExt.idxTermVar (args ⟨0, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val
          0)
          false
      else
        decide (ρ.getD
          (hExt.idxTermVar (args ⟨0, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val
          0 <
          ρ.getD
          (hExt.idxTermVar (args ⟨1, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val
          0)
    [qpConst base (if b then 1 else 0)]
  | _, .numEq t₁ t₂, w, ρ, base =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    let v₁ := base + s₁ - 1
    let v₂ := base + s₁ + s₂ - 1
    let diff := base + s₁ + s₂
    let inv := base + s₁ + s₂ + 1
    let b := base + s₁ + s₂ + 2
    compileNumTerm hExt t₁ w.length ρ base ++
    compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
    [ qpAssign diff 0 [(v₁, 1), (v₂, -1)] [],
      qpBool b,
      ⟨0, [], [((b, diff), 1)]⟩,
      ⟨-1, [(b, 1)], [((diff, inv), 1)]⟩ ]
  | _, .numLe t₁ t₂, w, ρ, base =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    let v₁ := base + s₁ - 1
    let v₂ := base + s₁ + s₂ - 1
    let diff := base + s₁ + s₂
    let u := base + s₁ + s₂ + 1
    let inv := base + s₁ + s₂ + 2
    let b := base + s₁ + s₂ + 3
    compileNumTerm hExt t₁ w.length ρ base ++
    compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
    [ qpAssign diff 0 [(v₂, 1), (v₁, -1)] [],
      qpBool b,
      ⟨0, [(diff, -1)], [((b, diff), 2), ((u, u), -1)]⟩,
      ⟨-1, [(b, 1)], [((u, inv), 1)]⟩ ]
  | _, .numLt t₁ t₂, w, ρ, base =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    let v₁ := base + s₁ - 1
    let v₂ := base + s₁ + s₂ - 1
    let diff := base + s₁ + s₂
    let u := base + s₁ + s₂ + 1
    let inv := base + s₁ + s₂ + 2
    let b' := base + s₁ + s₂ + 3
    let b := base + s₁ + s₂ + 4
    compileNumTerm hExt t₁ w.length ρ base ++
    compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
    [ qpAssign diff 0 [(v₁, 1), (v₂, -1)] [],
      qpBool b',
      ⟨0, [(diff, -1)], [((b', diff), 2), ((u, u), -1)]⟩,
      ⟨-1, [(b', 1)], [((u, inv), 1)]⟩,
      qpAssign b 1 [(b', -1)] [] ]
  | _, .not φ, w, ρ, base =>
    let s := formulaSize φ w.length
    compileFormula hExt φ w ρ base ++
    [qpAssign (base + s) 1 [(base + s - 1, -1)] []]
  | _, .and φ ψ, w, ρ, base =>
    let s₁ := formulaSize φ w.length
    let s₂ := formulaSize ψ w.length
    compileFormula hExt φ w ρ base ++
    compileFormula hExt ψ w ρ (base + s₁) ++
    [qpMulEq (base + s₁ - 1) (base + s₁ + s₂ - 1) (base + s₁ + s₂)]
  | _, .or φ ψ, w, ρ, base =>
    let s₁ := formulaSize φ w.length
    let s₂ := formulaSize ψ w.length
    compileFormula hExt φ w ρ base ++
    compileFormula hExt ψ w ρ (base + s₁) ++
    [qpAssign (base + s₁ + s₂) 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, 1)]
      [((base + s₁ - 1, base + s₁ + s₂ - 1), -1)]]
  | _, .existsVar φ, w, ρ, base =>
    let n := w.length
    let s := formulaSize φ n
    let subs := (List.range n).flatMap fun i =>
      compileFormula hExt φ w (ρ ++ [i]) (base + i * s)
    let accBase := base + n * s
    let chain := qpConst accBase 0 ::
      (List.range n).map fun i =>
        let ai := accBase + i
        let bi := base + (i + 1) * s - 1
        qpAssign (accBase + i + 1) 0 [(ai, 1), (bi, 1)] [((ai, bi), -1)]
    subs ++ chain
  | _, .forallVar φ, w, ρ, base =>
    let n := w.length
    let s := formulaSize φ n
    let subs := (List.range n).flatMap fun i =>
      compileFormula hExt φ w (ρ ++ [i]) (base + i * s)
    let accBase := base + n * s
    let chain := qpConst accBase 1 ::
      (List.range n).map fun i =>
        let ai := accBase + i
        let bi := base + (i + 1) * s - 1
        qpMulEq ai bi (accBase + i + 1)
    subs ++ chain

theorem compileFormula_idxEq {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (h₁ h₂ : FO0IdxTerm σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.idxEq h₁ h₂) w ρ base =
      [qpConst base (if ρ.getD (hExt.idxTermVar h₁).val 0 = ρ.getD (hExt.idxTermVar h₂).val 0
        then 1 else 0)] := rfl

theorem compileFormula_rel {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (r : Fin σ.numRels) (args : Fin (σ.relArity r) → FO0IdxTerm σ d)
    (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.rel r args) w ρ base =
      [qpConst base (if (if hr0 : r.val = 0 then
          w.getD (ρ.getD (hExt.idxTermVar
            (args ⟨0, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val 0) false
        else decide (ρ.getD (hExt.idxTermVar
            (args ⟨0, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val 0 <
          ρ.getD (hExt.idxTermVar
            (args ⟨1, by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val 0))
        then 1 else 0)] := rfl

theorem compileFormula_numEq {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t₁ t₂ : FO0NumTerm σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.numEq t₁ t₂) w ρ base =
      let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
      compileNumTerm hExt t₁ w.length ρ base ++
      compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
      [ qpAssign (base + s₁ + s₂) 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, -1)] [],
        qpBool (base + s₁ + s₂ + 2),
        ⟨0, [], [((base + s₁ + s₂ + 2, base + s₁ + s₂), 1)]⟩,
        ⟨-1, [(base + s₁ + s₂ + 2, 1)], [((base + s₁ + s₂, base + s₁ + s₂ + 1), 1)]⟩ ] := rfl

theorem compileFormula_numLe {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t₁ t₂ : FO0NumTerm σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.numLe t₁ t₂) w ρ base =
      let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
      let diff := base + s₁ + s₂; let u := diff + 1; let inv := diff + 2; let b := diff + 3
      compileNumTerm hExt t₁ w.length ρ base ++
      compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
      [ qpAssign diff 0 [(base + s₁ + s₂ - 1, 1), (base + s₁ - 1, -1)] [],
        qpBool b, ⟨0, [(diff, -1)], [((b, diff), 2), ((u, u), -1)]⟩,
        ⟨-1, [(b, 1)], [((u, inv), 1)]⟩ ] := rfl

theorem compileFormula_numLt {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t₁ t₂ : FO0NumTerm σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.numLt t₁ t₂) w ρ base =
      let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
      let diff := base + s₁ + s₂; let u := diff + 1; let inv := diff + 2
      let b' := diff + 3; let b := diff + 4
      compileNumTerm hExt t₁ w.length ρ base ++
      compileNumTerm hExt t₂ w.length ρ (base + s₁) ++
      [ qpAssign diff 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, -1)] [],
        qpBool b', ⟨0, [(diff, -1)], [((b', diff), 2), ((u, u), -1)]⟩,
        ⟨-1, [(b', 1)], [((u, inv), 1)]⟩, qpAssign b 1 [(b', -1)] [] ] := rfl

theorem compileFormula_not {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.not φ) w ρ base =
      let s := formulaSize φ w.length
      compileFormula hExt φ w ρ base ++ [qpAssign (base + s) 1 [(base + s - 1, -1)] []] := rfl

theorem compileFormula_and {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ ψ : FO0Formula σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.and φ ψ) w ρ base =
      let s₁ := formulaSize φ w.length; let s₂ := formulaSize ψ w.length
      compileFormula hExt φ w ρ base ++ compileFormula hExt ψ w ρ (base + s₁) ++
      [qpMulEq (base + s₁ - 1) (base + s₁ + s₂ - 1) (base + s₁ + s₂)] := rfl

theorem compileFormula_or {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ ψ : FO0Formula σ d) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.or φ ψ) w ρ base =
      let s₁ := formulaSize φ w.length; let s₂ := formulaSize ψ w.length
      compileFormula hExt φ w ρ base ++ compileFormula hExt ψ w ρ (base + s₁) ++
      [qpAssign (base + s₁ + s₂) 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, 1)]
        [((base + s₁ - 1, base + s₁ + s₂ - 1), -1)]] := rfl

theorem compileFormula_existsVar {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ (d + 1)) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.existsVar φ) w ρ base =
      let n := w.length; let s := formulaSize φ n; let accBase := base + n * s
      ((List.range n).flatMap fun i => compileFormula hExt φ w (ρ ++ [i]) (base + i * s)) ++
      (qpConst accBase 0 :: (List.range n).map fun i =>
        qpAssign (accBase + i + 1) 0 [(accBase + i, 1), (base + (i + 1) * s - 1, 1)]
          [((accBase + i, base + (i + 1) * s - 1), -1)]) := rfl

theorem compileFormula_forallVar {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ (d + 1)) (w : List Bool) (ρ : List ℕ) (base : ℕ) :
    compileFormula hExt (.forallVar φ) w ρ base =
      let n := w.length; let s := formulaSize φ n; let accBase := base + n * s
      ((List.range n).flatMap fun i => compileFormula hExt φ w (ρ ++ [i]) (base + i * s)) ++
      (qpConst accBase 1 :: (List.range n).map fun i =>
        qpMulEq (accBase + i) (base + (i + 1) * s - 1) (accBase + i + 1)) := rfl

/-- Variable bound for equations emitted by `compileFormula`. -/
theorem compileFormula_vars_lt {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ d) (w : List Bool) (ρ : Fin d → Fin w.length)
    (base : ℕ) (hBase : hExt.totalWit w.length ≤ base) :
    ∀ p ∈ compileFormula hExt φ w (envToList ρ) base,
      (∀ u ∈ p.lin, u.1 < base + formulaSize φ w.length) ∧
      (∀ u ∈ p.quad, u.1.1 < base + formulaSize φ w.length ∧
        u.1.2 < base + formulaSize φ w.length) := by
  induction φ generalizing base with
  | idxEq h₁ h₂ =>
    intro p hp; simp only [compileFormula, List.mem_singleton] at hp; subst hp
    simp [formulaSize]
  | rel r args =>
    intro p hp; simp only [compileFormula, List.mem_singleton] at hp; subst hp
    simp [formulaSize]
  | numEq t₁ t₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileFormula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> (dsimp only; omega),
        fun _ h => h.elim⟩
    · simp only [qpBool_lin, qpBool_quad, List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [List.mem_singleton, List.not_mem_nil, formulaSize]
      exact ⟨fun _ h => h.elim, fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
  | numLe t₁ t₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileFormula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> (dsimp only; omega),
        fun _ h => h.elim⟩
    · simp only [qpBool_lin, qpBool_quad, List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by rcases hu with rfl | rfl <;> (dsimp only; omega)⟩
    · simp only [List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
  | numLt t₁ t₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileFormula, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · obtain ⟨h1, h2⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> (dsimp only; omega),
        fun _ h => h.elim⟩
    · simp only [qpBool_lin, qpBool_quad, List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by rcases hu with rfl | rfl <;> (dsimp only; omega)⟩
    · simp only [List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl <;> (dsimp only; omega),
        fun _ h => h.elim⟩
  | not φ ih =>
    intro p hp
    have hs := formulaSize_pos φ w.length
    simp only [compileFormula, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨h1, h2⟩ := ih ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl <;> (dsimp only; omega),
        fun _ h => h.elim⟩
  | and φ ψ ih₁ ih₂ =>
    intro p hp
    have hs1 := formulaSize_pos φ w.length; have hs2 := formulaSize_pos ψ w.length
    simp only [compileFormula, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨h1, h2⟩ := ih₁ ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · obtain ⟨h1, h2⟩ := ih₂ ρ (base + formulaSize φ w.length) (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpMulEq_lin, qpMulEq_quad, List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
  | or φ ψ ih₁ ih₂ =>
    intro p hp
    have hs1 := formulaSize_pos φ w.length; have hs2 := formulaSize_pos ψ w.length
    simp only [compileFormula, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨h1, h2⟩ := ih₁ ρ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · obtain ⟨h1, h2⟩ := ih₂ ρ (base + formulaSize φ w.length) (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [formulaSize]; omega,
        fun u hu => by have := h2 u hu; simp [formulaSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> (dsimp only; omega),
        fun u hu => by subst hu; dsimp only; omega⟩
  | existsVar φ ih =>
    intro p hp
    have hs := formulaSize_pos φ w.length
    simp only [compileFormula, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_map] at hp
    rcases hp with ⟨i, hi, hp⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [← envToList_snoc ρ ⟨i, hi⟩] at hp
      obtain ⟨h1, h2⟩ := ih (Fin.snoc ρ ⟨i, hi⟩) (base + i * formulaSize φ w.length)
        (by omega) p hp
      have hmul : (i + 1) * formulaSize φ w.length ≤ w.length * formulaSize φ w.length :=
        Nat.mul_le_mul_right _ hi
      exact ⟨fun u hu => by have := h1 u hu; simp only [formulaSize]; nlinarith,
        fun u hu => by
          obtain ⟨ha, hb⟩ := h2 u hu
          simp only [formulaSize]
          exact ⟨by nlinarith, by nlinarith⟩⟩
    · simp only [qpConst_lin, qpConst_quad, List.mem_singleton, List.not_mem_nil, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega, fun _ h => h.elim⟩
    · have hmul : (i + 1) * formulaSize φ w.length ≤ w.length * formulaSize φ w.length :=
        Nat.mul_le_mul_right _ hi
      simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        formulaSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> (dsimp only; omega),
        fun u hu => by subst hu; dsimp only; omega⟩
  | forallVar φ ih =>
    intro p hp
    have hs := formulaSize_pos φ w.length
    simp only [compileFormula, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_map] at hp
    rcases hp with ⟨i, hi, hp⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [← envToList_snoc ρ ⟨i, hi⟩] at hp
      obtain ⟨h1, h2⟩ := ih (Fin.snoc ρ ⟨i, hi⟩) (base + i * formulaSize φ w.length)
        (by omega) p hp
      have hmul : (i + 1) * formulaSize φ w.length ≤ w.length * formulaSize φ w.length :=
        Nat.mul_le_mul_right _ hi
      exact ⟨fun u hu => by have := h1 u hu; simp only [formulaSize]; nlinarith,
        fun u hu => by
          obtain ⟨ha, hb⟩ := h2 u hu
          simp only [formulaSize]
          exact ⟨by nlinarith, by nlinarith⟩⟩
    · simp only [qpConst_lin, qpConst_quad, List.mem_singleton, List.not_mem_nil, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega, fun _ h => h.elim⟩
    · have hmul : (i + 1) * formulaSize φ w.length ≤ w.length * formulaSize φ w.length :=
        Nat.mul_le_mul_right _ hi
      simp only [qpMulEq_lin, qpMulEq_quad, List.mem_singleton, formulaSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩

/-- Soundness of `compileFormula`. -/
theorem compileFormula_sound {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ d) (w : List Bool) (ρ : Fin d → Fin w.length)
    (base : ℕ) (hBase : hExt.totalWit w.length ≤ base) {m : ℕ} (x : Fin m → ℝ)
    (hSat : ∀ p ∈ compileFormula hExt φ w (envToList ρ) base, p.eval x = 0) :
    padVal x (base + formulaSize φ w.length - 1) =
      @ite ℝ
        (φ.eval (hExt.structOfVec w (padVal x))
          (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)))
        (Classical.propDecidable _) 1 0 := by
  classical
  induction φ generalizing base with
  | idxEq h₁ h₂ =>
    have hp := hSat _ (List.mem_singleton.mpr rfl)
    rw [eval_qpConst_eq_zero] at hp
    simp only [formulaSize, Nat.add_sub_cancel, FO0Formula.eval_idxEq, hExt.eval_idxTermVar]
    rw [hp, envToList_getD, envToList_getD]
    have hiff : (ρ (hExt.idxTermVar h₁)).val = (ρ (hExt.idxTermVar h₂)).val ↔
        Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ (hExt.idxTermVar h₁)) =
        Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ (hExt.idxTermVar h₂)) := by
      constructor
      · intro h; ext; exact h
      · intro h; simpa using congrArg Fin.val h
    by_cases h : (ρ (hExt.idxTermVar h₁)).val = (ρ (hExt.idxTermVar h₂)).val
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  | rel r args =>
    have hp := hSat _ (List.mem_singleton.mpr rfl)
    rw [eval_qpConst_eq_zero] at hp
    simp only [formulaSize, Nat.add_sub_cancel, FO0Formula.eval_rel, hExt.structOfVec_rel]
    rw [hp]
    by_cases hr0 : r.val = 0
    · have h0 : 0 < σ.relArity r := by
        have := hExt.relArity_eq r; simp only [hr0, ↓reduceIte] at this; omega
      simp only [hr0, ↓reduceDIte, hExt.eval_idxTermVar, Fin.val_cast, envToList_getD]
      cases w.getD (ρ (hExt.idxTermVar (args ⟨0, h0⟩))).val false <;> simp
    · have h0 : 0 < σ.relArity r := by
        have := hExt.relArity_eq r; simp only [hr0, ↓reduceIte] at this; omega
      have h1 : 1 < σ.relArity r := by
        have := hExt.relArity_eq r; simp only [hr0, ↓reduceIte] at this; omega
      simp only [hr0, ↓reduceDIte, hExt.eval_idxTermVar, Fin.val_cast, envToList_getD]
      by_cases hlt : (ρ (hExt.idxTermVar (args ⟨0, h0⟩))).val <
          (ρ (hExt.idxTermVar (args ⟨1, h1⟩))).val
      · simp [hlt]
      · simp [hlt]
  | numEq t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := compileNumTerm_sound hExt t₁ w ρ base hBase x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have h2 := compileNumTerm_sound hExt t₂ w ρ (base + numTermSize t₁) (by omega) x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have hpD := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂) 0
        [(base + numTermSize t₁ - 1, 1), (base + numTermSize t₁ + numTermSize t₂ - 1, -1)] [])
      (by simp [compileFormula])
    have hpB := hSat (qpBool (base + numTermSize t₁ + numTermSize t₂ + 2))
      (by simp [compileFormula])
    have hpM := hSat ⟨0, [], [((base + numTermSize t₁ + numTermSize t₂ + 2,
        base + numTermSize t₁ + numTermSize t₂), 1)]⟩
      (by simp [compileFormula])
    have hpI := hSat ⟨-1, [(base + numTermSize t₁ + numTermSize t₂ + 2, 1)],
        [((base + numTermSize t₁ + numTermSize t₂,
          base + numTermSize t₁ + numTermSize t₂ + 1), 1)]⟩
      (by simp [compileFormula])
    rw [eval_qpAssign_eq_zero] at hpD
    rw [eval_eq_padVal] at hpB hpM hpI
    simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero,
      zero_add] at hpD hpB hpM hpI
    have hdiff : padVal x (base + numTermSize t₁ + numTermSize t₂) =
        padVal x (base + numTermSize t₁ - 1) -
        padVal x (base + numTermSize t₁ + numTermSize t₂ - 1) := by linarith
    have heq := eq_gadget_sound
      (d := padVal x (base + numTermSize t₁ + numTermSize t₂))
      (inv := padVal x (base + numTermSize t₁ + numTermSize t₂ + 1))
      (b := padVal x (base + numTermSize t₁ + numTermSize t₂ + 2))
      (by linarith) (by linarith) (by linarith)
    simp only [formulaSize, FO0Formula.eval_numEq]
    have hidx : base + (numTermSize t₁ + numTermSize t₂ + 3) - 1 =
        base + numTermSize t₁ + numTermSize t₂ + 2 := by omega
    rw [hidx, heq, hdiff, h1, h2]
    simp only [sub_eq_zero]
  | numLe t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := compileNumTerm_sound hExt t₁ w ρ base hBase x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have h2 := compileNumTerm_sound hExt t₂ w ρ (base + numTermSize t₁) (by omega) x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have hpD := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂) 0
        [(base + numTermSize t₁ + numTermSize t₂ - 1, 1), (base + numTermSize t₁ - 1, -1)] [])
      (by simp [compileFormula])
    have hpB := hSat (qpBool (base + numTermSize t₁ + numTermSize t₂ + 3))
      (by simp [compileFormula])
    have hpSq := hSat ⟨0, [(base + numTermSize t₁ + numTermSize t₂, -1)],
        [((base + numTermSize t₁ + numTermSize t₂ + 3,
          base + numTermSize t₁ + numTermSize t₂), 2),
         ((base + numTermSize t₁ + numTermSize t₂ + 1,
          base + numTermSize t₁ + numTermSize t₂ + 1), -1)]⟩
      (by simp [compileFormula])
    have hpI := hSat ⟨-1, [(base + numTermSize t₁ + numTermSize t₂ + 3, 1)],
        [((base + numTermSize t₁ + numTermSize t₂ + 1,
          base + numTermSize t₁ + numTermSize t₂ + 2), 1)]⟩
      (by simp [compileFormula])
    rw [eval_qpAssign_eq_zero] at hpD
    rw [eval_eq_padVal] at hpB hpSq hpI
    simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
      neg_one_mul, add_zero, zero_add] at hpD hpB hpSq hpI
    have hsg := sg_gadget_sound
      (v := padVal x (base + numTermSize t₁ + numTermSize t₂))
      (u := padVal x (base + numTermSize t₁ + numTermSize t₂ + 1))
      (inv := padVal x (base + numTermSize t₁ + numTermSize t₂ + 2))
      (b := padVal x (base + numTermSize t₁ + numTermSize t₂ + 3))
      (by linarith) (by linarith) (by linarith)
    simp only [formulaSize, FO0Formula.eval_numLe]
    have hidx : base + (numTermSize t₁ + numTermSize t₂ + 4) - 1 =
        base + numTermSize t₁ + numTermSize t₂ + 3 := by omega
    rw [hidx, hsg]
    have hdiff : padVal x (base + numTermSize t₁ + numTermSize t₂) =
        padVal x (base + numTermSize t₁ + numTermSize t₂ - 1) -
        padVal x (base + numTermSize t₁ - 1) := by linarith
    rw [hdiff, h1, h2]
    by_cases h : t₁.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) ≤
        t₂.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))
    · rw [realSg_of_nonneg (sub_nonneg.mpr h)]; simp only [h, ↓reduceIte]
    · rw [realSg_of_not_nonneg (mt sub_nonneg.mp h)]; simp only [h, ↓reduceIte]
  | numLt t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := compileNumTerm_sound hExt t₁ w ρ base hBase x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have h2 := compileNumTerm_sound hExt t₂ w ρ (base + numTermSize t₁) (by omega) x fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have hpD := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂) 0
        [(base + numTermSize t₁ - 1, 1), (base + numTermSize t₁ + numTermSize t₂ - 1, -1)] [])
      (by simp [compileFormula])
    have hpB := hSat (qpBool (base + numTermSize t₁ + numTermSize t₂ + 3))
      (by simp [compileFormula])
    have hpSq := hSat ⟨0, [(base + numTermSize t₁ + numTermSize t₂, -1)],
        [((base + numTermSize t₁ + numTermSize t₂ + 3,
          base + numTermSize t₁ + numTermSize t₂), 2),
         ((base + numTermSize t₁ + numTermSize t₂ + 1,
          base + numTermSize t₁ + numTermSize t₂ + 1), -1)]⟩
      (by simp [compileFormula])
    have hpI := hSat ⟨-1, [(base + numTermSize t₁ + numTermSize t₂ + 3, 1)],
        [((base + numTermSize t₁ + numTermSize t₂ + 1,
          base + numTermSize t₁ + numTermSize t₂ + 2), 1)]⟩
      (by simp [compileFormula])
    have hpN := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂ + 4) 1
        [(base + numTermSize t₁ + numTermSize t₂ + 3, -1)] [])
      (by simp [compileFormula])
    rw [eval_qpAssign_eq_zero] at hpD hpN
    rw [eval_eq_padVal] at hpB hpSq hpI
    simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
      neg_one_mul, add_zero, zero_add] at hpD hpB hpSq hpI hpN
    have hsg := sg_gadget_sound
      (v := padVal x (base + numTermSize t₁ + numTermSize t₂))
      (u := padVal x (base + numTermSize t₁ + numTermSize t₂ + 1))
      (inv := padVal x (base + numTermSize t₁ + numTermSize t₂ + 2))
      (b := padVal x (base + numTermSize t₁ + numTermSize t₂ + 3))
      (by linarith) (by linarith) (by linarith)
    simp only [formulaSize, FO0Formula.eval_numLt]
    have hidx : base + (numTermSize t₁ + numTermSize t₂ + 5) - 1 =
        base + numTermSize t₁ + numTermSize t₂ + 4 := by omega
    rw [hidx]
    have hbEq : padVal x (base + numTermSize t₁ + numTermSize t₂ + 4) =
        1 - realSg (padVal x (base + numTermSize t₁ - 1) -
          padVal x (base + numTermSize t₁ + numTermSize t₂ - 1)) := by
      have hd : padVal x (base + numTermSize t₁ + numTermSize t₂) =
          padVal x (base + numTermSize t₁ - 1) -
          padVal x (base + numTermSize t₁ + numTermSize t₂ - 1) := by linarith
      rw [hd] at hsg
      linarith
    rw [hbEq, h1, h2]
    by_cases hlt : t₁.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) <
        t₂.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))
    · have hge : ¬(0 ≤ t₁.eval (hExt.structOfVec w (padVal x))
          (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) -
          t₂.eval (hExt.structOfVec w (padVal x))
          (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))) := by linarith
      rw [realSg_of_not_nonneg hge]; simp only [hlt, ↓reduceIte, sub_zero]
    · have hge : 0 ≤ t₁.eval (hExt.structOfVec w (padVal x))
          (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) -
          t₂.eval (hExt.structOfVec w (padVal x))
          (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) := by linarith
      rw [realSg_of_nonneg hge]; simp only [hlt, ↓reduceIte, sub_self]
  | not φ ih =>
    have h1 := ih ρ base hBase fun p hp => hSat p (by simp [compileFormula, hp])
    have hp := hSat (qpAssign (base + formulaSize φ w.length) 1
        [(base + formulaSize φ w.length - 1, -1)] [])
      (by simp [compileFormula])
    rw [eval_qpAssign_eq_zero] at hp
    simp only [Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, neg_one_mul, add_zero] at hp
    have hidx : base + formulaSize (.not φ) w.length - 1 = base + formulaSize φ w.length := by
      simp only [formulaSize]; omega
    simp only [hidx, FO0Formula.eval_not]
    rw [hp, h1]
    by_cases h : φ.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))
    · simp only [h, not_true_eq_false, ↓reduceIte]; ring
    · simp only [h, not_false_eq_true, ↓reduceIte]; ring
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ ρ base hBase fun p hp => hSat p (by simp [compileFormula, hp])
    have h2 := ih₂ ρ (base + formulaSize φ w.length) (by omega) fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have hp := hSat (qpMulEq (base + formulaSize φ w.length - 1)
        (base + formulaSize φ w.length + formulaSize ψ w.length - 1)
        (base + formulaSize φ w.length + formulaSize ψ w.length))
      (by simp [compileFormula])
    rw [eval_qpMulEq_eq_zero] at hp
    have hidx : base + formulaSize (.and φ ψ) w.length - 1 =
        base + formulaSize φ w.length + formulaSize ψ w.length := by
      simp only [formulaSize]; omega
    simp only [hidx, FO0Formula.eval_and]
    rw [← hp, h1, h2]
    by_cases ha : φ.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) <;>
      by_cases hb : ψ.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) <;>
      simp only [ha, hb, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ ρ base hBase fun p hp => hSat p (by simp [compileFormula, hp])
    have h2 := ih₂ ρ (base + formulaSize φ w.length) (by omega) fun p hp =>
      hSat p (by simp [compileFormula, hp])
    have hp := hSat (qpAssign (base + formulaSize φ w.length + formulaSize ψ w.length) 0
        [(base + formulaSize φ w.length - 1, 1),
         (base + formulaSize φ w.length + formulaSize ψ w.length - 1, 1)]
        [((base + formulaSize φ w.length - 1,
          base + formulaSize φ w.length + formulaSize ψ w.length - 1), -1)])
      (by simp [compileFormula])
    rw [eval_qpAssign_eq_zero] at hp
    simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add] at hp
    have hidx : base + formulaSize (.or φ ψ) w.length - 1 =
        base + formulaSize φ w.length + formulaSize ψ w.length := by
      simp only [formulaSize]; omega
    simp only [hidx, FO0Formula.eval_or]
    rw [hp, h1, h2]; split_ifs <;> simp_all
  | existsVar φ ih =>
    let n := w.length
    let s := formulaSize φ n
    let accBase := base + n * s
    have hAcc : ∀ k ≤ n, padVal x (accBase + k) =
        if ∃ i : Fin n, i.val < k ∧ φ.eval (hExt.structOfVec w (padVal x))
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        have hp0 := hSat (qpConst accBase 0) (by simp [compileFormula, accBase, n, s])
        rw [eval_qpConst_eq_zero] at hp0
        simp [hp0, accBase, n, s]
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_lt hk)
        have hstep := hSat _ (by
          simp only [compileFormula, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
          right; right; exact ⟨k, hk, rfl⟩)
        rw [eval_qpAssign_eq_zero] at hstep
        simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add] at hstep
        have hsub := ih (Fin.snoc ρ ⟨k, hk⟩) (base + k * s) (by omega) fun p hp => by
          refine hSat p ?_
          simp only [compileFormula, List.mem_append, List.mem_flatMap, List.mem_range]
          left; refine ⟨k, hk, ?_⟩
          rwa [← envToList_snoc ρ ⟨k, hk⟩]
        have hsnoc : (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm
            (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, hk⟩ j)) =
            Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm ⟨k, hk⟩) := by
          funext j
          refine Fin.lastCases ?_ (fun j0 => ?_) j <;> simp
        rw [hsnoc] at hsub
        have hbi : base + (k + 1) * s - 1 = base + k * s + s - 1 := by
          rw [Nat.add_mul, one_mul, Nat.add_assoc]
        rw [show accBase + (k + 1) = accBase + k + 1 by omega, hstep, hprev, hbi, hsub]
        by_cases h1 : ∃ i : Fin n, i.val < k ∧ φ.eval (hExt.structOfVec w (padVal x))
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i))
        · have h2 : ∃ i : Fin n, i.val < k + 1 ∧ φ.eval (hExt.structOfVec w (padVal x))
              (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) := by
            obtain ⟨i, hi, hev⟩ := h1; exact ⟨i, by omega, hev⟩
          simp only [h1, h2, ↓reduceIte]; ring
        · by_cases hk_ev : φ.eval (hExt.structOfVec w (padVal x))
              (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                (Fin.cast (hExt.structOfVec_size w (padVal x)).symm ⟨k, hk⟩))
          · have h2 : ∃ i : Fin n, i.val < k + 1 ∧ φ.eval (hExt.structOfVec w (padVal x))
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) :=
              ⟨⟨k, hk⟩, Nat.lt_succ_self k, hk_ev⟩
            simp only [h1, hk_ev, h2, ↓reduceIte]; ring
          · have h2 : ¬∃ i : Fin n, i.val < k + 1 ∧ φ.eval (hExt.structOfVec w (padVal x))
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) := by
              rintro ⟨i, hi, hev⟩
              by_cases hik : i.val < k
              · exact h1 ⟨i, hik, hev⟩
              · have hieq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                subst hieq; exact hk_ev hev
            simp only [h1, hk_ev, h2, ↓reduceIte]; ring
    have hidx : base + formulaSize (.existsVar φ) w.length - 1 = accBase + n := by
      simp only [formulaSize, accBase, n, s]; omega
    rw [hidx, hAcc n le_rfl]
    simp only [FO0Formula.eval_existsVar]
    have hiff : (∃ i : Fin n, i.val < n ∧ φ.eval (hExt.structOfVec w (padVal x))
        (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
          (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i))) ↔
        ∃ a : Fin (hExt.structOfVec w (padVal x)).size, φ.eval (hExt.structOfVec w (padVal x))
          (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j)) a) := by
      constructor
      · rintro ⟨i, _, hev⟩; exact ⟨Fin.cast (hExt.structOfVec_size w (padVal x)).symm i, hev⟩
      · rintro ⟨a, hev⟩
        refine ⟨Fin.cast (hExt.structOfVec_size w (padVal x)) a, (Fin.cast _ a).isLt, ?_⟩
        simpa using hev
    by_cases h : ∃ a : Fin (hExt.structOfVec w (padVal x)).size,
        φ.eval (hExt.structOfVec w (padVal x))
          (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j)) a)
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  | forallVar φ ih =>
    let n := w.length
    let s := formulaSize φ n
    let accBase := base + n * s
    have hAcc : ∀ k ≤ n, padVal x (accBase + k) =
        if ∀ i : Fin n, i.val < k → φ.eval (hExt.structOfVec w (padVal x))
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        have hp0 := hSat (qpConst accBase 1) (by simp [compileFormula, accBase, n, s])
        rw [eval_qpConst_eq_zero] at hp0
        simp [hp0, accBase, n, s]
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_lt hk)
        have hstep := hSat _ (by
          simp only [compileFormula, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
          right; right; exact ⟨k, hk, rfl⟩)
        rw [eval_qpMulEq_eq_zero] at hstep
        have hsub := ih (Fin.snoc ρ ⟨k, hk⟩) (base + k * s) (by omega) fun p hp => by
          refine hSat p ?_
          simp only [compileFormula, List.mem_append, List.mem_flatMap, List.mem_range]
          left; refine ⟨k, hk, ?_⟩
          rwa [← envToList_snoc ρ ⟨k, hk⟩]
        have hsnoc : (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm
            (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, hk⟩ j)) =
            Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm ⟨k, hk⟩) := by
          funext j
          refine Fin.lastCases ?_ (fun j0 => ?_) j <;> simp
        rw [hsnoc] at hsub
        have hbi : base + (k + 1) * s - 1 = base + k * s + s - 1 := by
          rw [Nat.add_mul, one_mul, Nat.add_assoc]
        rw [show accBase + (k + 1) = accBase + k + 1 by omega, ← hstep, hprev, hbi, hsub]
        by_cases h1 : ∀ i : Fin n, i.val < k → φ.eval (hExt.structOfVec w (padVal x))
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i))
        · by_cases hk_ev : φ.eval (hExt.structOfVec w (padVal x))
              (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                (Fin.cast (hExt.structOfVec_size w (padVal x)).symm ⟨k, hk⟩))
          · have h2 : ∀ i : Fin n, i.val < k + 1 → φ.eval (hExt.structOfVec w (padVal x))
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) := by
              intro i hi
              by_cases hik : i.val < k
              · exact h1 i hik
              · have hieq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
                subst hieq; exact hk_ev
            rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h1),
              ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true hk_ev),
              ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h2), mul_one]
          · have h2 : ¬∀ i : Fin n, i.val < k + 1 → φ.eval (hExt.structOfVec w (padVal x))
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) :=
              fun hall => hk_ev (hall ⟨k, hk⟩ (Nat.lt_succ_self k))
            rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h1),
              ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false hk_ev),
              ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h2), mul_zero]
        · have h2 : ¬∀ i : Fin n, i.val < k + 1 → φ.eval (hExt.structOfVec w (padVal x))
              (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
                (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)) :=
            fun hall => h1 fun i hi => hall i (by omega)
          rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h1),
            ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h2), zero_mul]
    have hidx : base + formulaSize (.forallVar φ) w.length - 1 = accBase + n := by
      simp only [formulaSize, accBase, n, s]; omega
    rw [hidx, hAcc n le_rfl]
    have hiff : (∀ i : Fin n, i.val < n → φ.eval (hExt.structOfVec w (padVal x))
        (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j))
          (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i))) ↔
        φ.forallVar.eval (hExt.structOfVec w (padVal x))
          (fun j => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ j)) := by
      constructor
      · intro hall a
        simpa using hall (Fin.cast (hExt.structOfVec_size w (padVal x)) a) (Fin.cast _ a).isLt
      · intro hall i _
        exact hall (Fin.cast (hExt.structOfVec_size w (padVal x)).symm i)
    by_cases h : φ.forallVar.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))
    · rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h),
        ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true (hiff.mpr h))]
    · rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h),
        ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false (mt hiff.mp h))]


/-- Binary encoding for `compileFormula` inputs. -/
abbrev encFrmIn : (List Bool × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encBits (encList encUnary)) encUnary

/-- Polynomial-time computability of `compileFormula`. -/
theorem pt_compileFormula {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ d) :
    ComputableInPolyTime (fun x : (List Bool × List ℕ) × ℕ => compileFormula hExt φ x.1.1 x.1.2 x.2)
      encFrmIn (encList encQuadPoly) := by
  have hw : ComputableInPolyTime (fun x : (List Bool × List ℕ) × ℕ => x.1.1) encFrmIn encBits :=
    (fst _ _).comp (fst _ _)
  have hn : ComputableInPolyTime (fun x : (List Bool × List ℕ) × ℕ => x.1.1.length)
      encFrmIn encUnary := (encoding_length encBits).comp hw
  have hρ : ComputableInPolyTime (fun x : (List Bool × List ℕ) × ℕ => x.1.2)
      encFrmIn (encList encUnary) := (snd _ _).comp (fst _ _)
  have hbase : ComputableInPolyTime (fun x : (List Bool × List ℕ) × ℕ => x.2) encFrmIn encUnary :=
    snd _ _
  have hnumIn : ComputableInPolyTime
      (fun x : (List Bool × List ℕ) × ℕ => ((x.1.1.length, x.1.2), x.2))
      encFrmIn encNumIn := (hn.prod hρ).prod hbase
  induction φ with
  | idxEq h₁ h₂ =>
    have hv1 := listGetDWithInput hρ (.const (hExt.idxTermVar h₁).val) 0
    have hv2 := listGetDWithInput hρ (.const (hExt.idxTermVar h₂).val) 0
    exact pt_listSingleton (pt_qpConst hbase
      (pt_propIte (pt_unary_eq hv1 hv2) (.const (1 : ℚ)) (.const (0 : ℚ))))
  | rel r args =>
    by_cases hr0 : r.val = 0
    · have h0 := listGetDWithInput hρ
        (.const (hExt.idxTermVar (args ⟨0,
          by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val) 0
      refine pt_of_eq (pt_listSingleton (pt_qpConst hbase
        (ComputableInPolyTime.ite' (bitsGetDWithInput hw h0 false)
          (.const (1 : ℚ)) (.const (0 : ℚ))))) fun x => ?_
      simp [compileFormula, hr0]
    · have h0 := listGetDWithInput hρ
        (.const (hExt.idxTermVar (args ⟨0,
          by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val) 0
      have h1 := listGetDWithInput hρ
        (.const (hExt.idxTermVar (args ⟨1,
          by simp only [hExt.relArity_eq, hr0, ↓reduceIte]; decide⟩)).val) 0
      refine pt_of_eq (pt_listSingleton (pt_qpConst hbase
        (ComputableInPolyTime.ite' (pt_unary_lt h0 h1)
          (.const (1 : ℚ)) (.const (0 : ℚ))))) fun x => ?_
      simp [compileFormula, hr0]
  | numEq t₁ t₂ =>
    let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
    have ht1 := (pt_compileNumTerm hExt t₁).comp hnumIn
    have ht2 := (pt_compileNumTerm hExt t₂).comp ((hn.prod hρ).prod (unary_add' hbase (.const s₁)))
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hd := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    have hinv := unary_add' hd (.const 1)
    have hb := unary_add' hd (.const 2)
    exact pt_listAppend (pt_listAppend ht1 ht2)
      (pt_listCons (pt_qpAssign hd (.const 0)
          (pt_listCons (hv1.prod (.const (1 : ℚ))) (pt_listSingleton (hv2.prod (.const (-1 : ℚ)))))
          (.const []))
        (pt_listCons (pt_qpBool hb)
          (pt_listCons (pt_mkQuadPoly (.const 0) (.const [])
              (pt_listSingleton ((hb.prod hd).prod (.const (1 : ℚ)))))
            (pt_listSingleton (pt_mkQuadPoly (.const (-1 : ℚ))
              (pt_listSingleton (hb.prod (.const (1 : ℚ))))
              (pt_listSingleton ((hd.prod hinv).prod (.const (1 : ℚ)))))))))
  | numLe t₁ t₂ =>
    let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
    have ht1 := (pt_compileNumTerm hExt t₁).comp hnumIn
    have ht2 := (pt_compileNumTerm hExt t₂).comp ((hn.prod hρ).prod (unary_add' hbase (.const s₁)))
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hd := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    have hu := unary_add' hd (.const 1)
    have hinv := unary_add' hd (.const 2)
    have hb := unary_add' hd (.const 3)
    exact pt_listAppend (pt_listAppend ht1 ht2)
      (pt_listCons (pt_qpAssign hd (.const 0)
          (pt_listCons (hv2.prod (.const (1 : ℚ))) (pt_listSingleton (hv1.prod (.const (-1 : ℚ)))))
          (.const []))
        (pt_listCons (pt_qpBool hb)
          (pt_listCons (pt_mkQuadPoly (.const 0) (pt_listSingleton (hd.prod (.const (-1 : ℚ))))
              (pt_listCons ((hb.prod hd).prod (.const (2 : ℚ)))
                (pt_listSingleton ((hu.prod hu).prod (.const (-1 : ℚ))))))
            (pt_listSingleton (pt_mkQuadPoly (.const (-1 : ℚ))
              (pt_listSingleton (hb.prod (.const (1 : ℚ))))
              (pt_listSingleton ((hu.prod hinv).prod (.const (1 : ℚ)))))))))
  | numLt t₁ t₂ =>
    let s₁ := numTermSize t₁; let s₂ := numTermSize t₂
    have ht1 := (pt_compileNumTerm hExt t₁).comp hnumIn
    have ht2 := (pt_compileNumTerm hExt t₂).comp ((hn.prod hρ).prod (unary_add' hbase (.const s₁)))
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hd := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    have hu := unary_add' hd (.const 1)
    have hinv := unary_add' hd (.const 2)
    have hb' := unary_add' hd (.const 3)
    have hb := unary_add' hd (.const 4)
    exact pt_listAppend (pt_listAppend ht1 ht2)
      (pt_listCons (pt_qpAssign hd (.const 0)
          (pt_listCons (hv1.prod (.const (1 : ℚ))) (pt_listSingleton (hv2.prod (.const (-1 : ℚ)))))
          (.const []))
        (pt_listCons (pt_qpBool hb')
          (pt_listCons (pt_mkQuadPoly (.const 0) (pt_listSingleton (hd.prod (.const (-1 : ℚ))))
              (pt_listCons ((hb'.prod hd).prod (.const (2 : ℚ)))
                (pt_listSingleton ((hu.prod hu).prod (.const (-1 : ℚ))))))
            (pt_listCons (pt_mkQuadPoly (.const (-1 : ℚ))
                (pt_listSingleton (hb'.prod (.const (1 : ℚ))))
                (pt_listSingleton ((hu.prod hinv).prod (.const (1 : ℚ)))))
              (pt_listSingleton (pt_qpAssign hb (.const 1)
                (pt_listSingleton (hb'.prod (.const (-1 : ℚ)))) (.const [])))))))
  | not φ ih =>
    have hs := (pt_formulaSize φ).comp hn
    have hv := unary_sub' (unary_add' hbase hs) (.const 1)
    have hvOut := unary_add' hbase hs
    exact pt_listAppend ih (pt_listSingleton (pt_qpAssign hvOut (.const 1)
      (pt_listSingleton (hv.prod (.const (-1 : ℚ)))) (.const [])))
  | and φ ψ ih₁ ih₂ =>
    have hs1 := (pt_formulaSize φ).comp hn
    have hs2 := (pt_formulaSize ψ).comp hn
    have h2 := ih₂.comp ((fst _ _).prod (unary_add' hbase hs1))
    have hv1 := unary_sub' (unary_add' hbase hs1) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase hs1) hs2) (.const 1)
    have hvOut := unary_add' (unary_add' hbase hs1) hs2
    exact pt_listAppend (pt_listAppend ih₁ h2) (pt_listSingleton (pt_qpMulEq hv1 hv2 hvOut))
  | or φ ψ ih₁ ih₂ =>
    have hs1 := (pt_formulaSize φ).comp hn
    have hs2 := (pt_formulaSize ψ).comp hn
    have h2 := ih₂.comp ((fst _ _).prod (unary_add' hbase hs1))
    have hv1 := unary_sub' (unary_add' hbase hs1) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase hs1) hs2) (.const 1)
    have hvOut := unary_add' (unary_add' hbase hs1) hs2
    exact pt_listAppend (pt_listAppend ih₁ h2)
      (pt_listSingleton (pt_qpAssign hvOut (.const 0)
        (pt_listCons (hv1.prod (.const (1 : ℚ))) (pt_listSingleton (hv2.prod (.const (1 : ℚ)))))
        (pt_listSingleton ((hv1.prod hv2).prod (.const (-1 : ℚ))))))
  | existsVar φ ih =>
    have hs := (pt_formulaSize φ).comp hn
    have hSub : ComputableInPolyTime
        (fun x : (List Bool × List ℕ) × ℕ =>
          (List.range x.1.1.length).flatMap fun i =>
            compileFormula hExt φ x.1.1 (x.1.2 ++ [i]) (x.2 + i * formulaSize φ x.1.1.length))
        encFrmIn (encList encQuadPoly) := by
      let encI := encPair encFrmIn encUnary
      have hx : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.1)
          encI encFrmIn := fst _ _
      have hi : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.2)
          encI encUnary := snd _ _
      have harg : ComputableInPolyTime
          (fun y : ((List Bool × List ℕ) × ℕ) × ℕ =>
            ((y.1.1.1, y.1.1.2 ++ [y.2]), y.1.2 + y.2 * formulaSize φ y.1.1.1.length))
          encI encFrmIn :=
        ((hw.comp hx).prod (pt_listAppend (hρ.comp hx) (pt_listSingleton hi))).prod
          (unary_add' (hbase.comp hx) (unary_mul' hi (hs.comp hx)))
      exact flatMapWithInput (unary_range' hn) (ih.comp harg)
    have hAccBase := unary_add' hbase (unary_mul' hn hs)
    have hChain : ComputableInPolyTime
        (fun x : (List Bool × List ℕ) × ℕ =>
          (List.range x.1.1.length).map fun i =>
            let s := formulaSize φ x.1.1.length
            let accBase := x.2 + x.1.1.length * s
            let ai := accBase + i
            let bi := x.2 + (i + 1) * s - 1
            qpAssign (accBase + i + 1) 0 [(ai, 1), (bi, 1)] [((ai, bi), -1)])
        encFrmIn (encList encQuadPoly) := by
      let encI := encPair encFrmIn encUnary
      have hx : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.1)
          encI encFrmIn := fst _ _
      have hi : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.2)
          encI encUnary := snd _ _
      have hai := unary_add' (hAccBase.comp hx) hi
      have hbi := unary_sub' (unary_add' (hbase.comp hx)
        (unary_mul' (unary_add' hi (.const 1)) (hs.comp hx))) (.const 1)
      have haNext := unary_add' hai (.const 1)
      exact mapWith (par := id)
        (list := fun x : (List Bool × List ℕ) × ℕ => List.range x.1.1.length)
        (pt_qpAssign haNext (.const 0)
          (pt_listCons (hai.prod (.const (1 : ℚ))) (pt_listSingleton (hbi.prod (.const (1 : ℚ)))))
          (pt_listSingleton ((hai.prod hbi).prod (.const (-1 : ℚ)))))
        .id' (unary_range' hn)
    exact pt_listAppend hSub (pt_listCons (pt_qpConst hAccBase (.const 0)) hChain)
  | forallVar φ ih =>
    have hs := (pt_formulaSize φ).comp hn
    have hSub : ComputableInPolyTime
        (fun x : (List Bool × List ℕ) × ℕ =>
          (List.range x.1.1.length).flatMap fun i =>
            compileFormula hExt φ x.1.1 (x.1.2 ++ [i]) (x.2 + i * formulaSize φ x.1.1.length))
        encFrmIn (encList encQuadPoly) := by
      let encI := encPair encFrmIn encUnary
      have hx : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.1)
          encI encFrmIn := fst _ _
      have hi : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.2)
          encI encUnary := snd _ _
      have harg : ComputableInPolyTime
          (fun y : ((List Bool × List ℕ) × ℕ) × ℕ =>
            ((y.1.1.1, y.1.1.2 ++ [y.2]), y.1.2 + y.2 * formulaSize φ y.1.1.1.length))
          encI encFrmIn :=
        ((hw.comp hx).prod (pt_listAppend (hρ.comp hx) (pt_listSingleton hi))).prod
          (unary_add' (hbase.comp hx) (unary_mul' hi (hs.comp hx)))
      exact flatMapWithInput (unary_range' hn) (ih.comp harg)
    have hAccBase := unary_add' hbase (unary_mul' hn hs)
    have hChain : ComputableInPolyTime
        (fun x : (List Bool × List ℕ) × ℕ =>
          (List.range x.1.1.length).map fun i =>
            let s := formulaSize φ x.1.1.length
            let accBase := x.2 + x.1.1.length * s
            let ai := accBase + i
            let bi := x.2 + (i + 1) * s - 1
            qpMulEq ai bi (accBase + i + 1))
        encFrmIn (encList encQuadPoly) := by
      let encI := encPair encFrmIn encUnary
      have hx : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.1)
          encI encFrmIn := fst _ _
      have hi : ComputableInPolyTime (fun y : ((List Bool × List ℕ) × ℕ) × ℕ => y.2)
          encI encUnary := snd _ _
      have hai := unary_add' (hAccBase.comp hx) hi
      have hbi := unary_sub' (unary_add' (hbase.comp hx)
        (unary_mul' (unary_add' hi (.const 1)) (hs.comp hx))) (.const 1)
      have haNext := unary_add' hai (.const 1)
      exact mapWith (par := id)
        (list := fun x : (List Bool × List ℕ) × ℕ => List.range x.1.1.length)
        (pt_qpMulEq hai hbi haNext) .id' (unary_range' hn)
    exact pt_listAppend hSub (pt_listCons (pt_qpConst hAccBase (.const 1)) hChain)

end Papers.arxiv_2502_00680
