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

public import Papers.arxiv_2502_00680.QPS
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Foundations: Discrete `ℝ`-Structures, `FO^0`, `SO^0`, and `ESO^0`

This module formalizes Definitions 4–7 and the Remark on first-order definability of tuple orders
and successors from Section 3 of Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.RSignature`, `Papers.arxiv_2502_00680.RStructure`: general finite
  `ℝ`-structures of signature `σ = (L_s, L_f)` over `(ℝ, 0, 1, +, -, *, /, sg, <)`
  (Definition 4).
* `Papers.arxiv_2502_00680.discreteSig`, `Papers.arxiv_2502_00680.DiscreteRStructure`: discrete
  `ℝ`-structures encoding bit strings `w ∈ {0, 1}*` on `A = {0, ..., |w| - 1}` with unary bit
  relation `X`, linear order `<`, and `real : A → ℝ` (Definition 5).
* `Papers.arxiv_2502_00680.FO0IdxTerm`, `Papers.arxiv_2502_00680.FO0NumTerm`,
  `Papers.arxiv_2502_00680.FO0Formula`: constant-free first-order logic `FO^0` over `ℝ`-structures
  (Definition 6).
* `Papers.arxiv_2502_00680.SO0Formula`, `Papers.arxiv_2502_00680.ESO0Formula`,
  `Papers.arxiv_2502_00680.DiscreteESO0`: second-order logic `SO^0` and existential second-order
  logic `ESO^0` (Definition 7).
* `Papers.arxiv_2502_00680.foIsMin`, `foIsMax`, `foTupleEq`, `foTupleLt`, `foTupleSucc`:
  first-order definability of endpoints, lexicographic order, and successor on `A^m` (Remark).

## Main results

* `Papers.arxiv_2502_00680.evalFO0_foTupleLt`, `evalFO0_foTupleSucc`: exact base-`n` semantics of
  lexicographic order and successor on `A^m`.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Definition 4: `ℝ`-structures -/

/-- Sign function `sg : ℝ → {0, 1}` mapping negative values to `0` and nonnegative values to `1`. -/
@[expose] noncomputable def realSg (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else 0

/-- `realSg r = 1` when `0 ≤ r`. -/
theorem realSg_of_nonneg {r : ℝ} (h : 0 ≤ r) : realSg r = 1 := ite_eq_left h

/-- `realSg r = 0` when `r < 0`. -/
theorem realSg_of_neg {r : ℝ} (h : r < 0) : realSg r = 0 := ite_eq_right (not_le.mpr h)

/-- `realSg r = 0` when `¬ 0 ≤ r`. -/
theorem realSg_of_not_nonneg {r : ℝ} (h : ¬ 0 ≤ r) : realSg r = 0 := ite_eq_right h

/-- `realSg r = 1` iff `0 ≤ r`. -/
theorem realSg_eq_one_iff {r : ℝ} : realSg r = 1 ↔ 0 ≤ r := by
  unfold realSg; split_ifs with h <;> simp [h]

/-- `realSg r = 0` iff `r < 0`. -/
theorem realSg_eq_zero_iff {r : ℝ} : realSg r = 0 ↔ r < 0 := by
  unfold realSg; split_ifs with h <;> constructor <;> intro h' <;> linarith

/-- `realSg r` is always `0` or `1`. -/
theorem realSg_zero_or_one (r : ℝ) : realSg r = 0 ∨ realSg r = 1 := by
  unfold realSg; split_ifs <;> simp

/-- Signature `σ = (L_s, L_f)` of an `ℝ`-structure: finite families of primary relation symbols,
primary index-function symbols, and real-valued function symbols with specified arities. -/
@[ext] structure RSignature where
  /-- Number of relation symbols in `L_s`. -/
  numRels : ℕ
  /-- Arity of each relation symbol in `L_s`. -/
  relArity : Fin numRels → ℕ
  /-- Number of function symbols in `L_s`. -/
  numIdxFuns : ℕ
  /-- Arity of each function symbol in `L_s`. -/
  idxFunArity : Fin numIdxFuns → ℕ
  /-- Number of real-valued function symbols in `L_f`. -/
  numRealFuns : ℕ
  /-- Arity of each function symbol in `L_f`. -/
  realFunArity : Fin numRealFuns → ℕ

/-- Adjoin a new `k`-ary real-valued function symbol to `L_f` (placed at index `Fin.last`). -/
@[expose] def RSignature.addRealFun (σ : RSignature) (k : ℕ) : RSignature where
  numRels := σ.numRels
  relArity := σ.relArity
  numIdxFuns := σ.numIdxFuns
  idxFunArity := σ.idxFunArity
  numRealFuns := σ.numRealFuns + 1
  realFunArity := Fin.snoc σ.realFunArity k

@[simp] theorem RSignature.addRealFun_numRels (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).numRels = σ.numRels := rfl

@[simp] theorem RSignature.addRealFun_relArity (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).relArity = σ.relArity := rfl

@[simp] theorem RSignature.addRealFun_numIdxFuns (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).numIdxFuns = σ.numIdxFuns := rfl

@[simp] theorem RSignature.addRealFun_idxFunArity (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).idxFunArity = σ.idxFunArity := rfl

@[simp] theorem RSignature.addRealFun_numRealFuns (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).numRealFuns = σ.numRealFuns + 1 := rfl

@[simp] theorem RSignature.addRealFun_realFunArity (σ : RSignature) (k : ℕ) :
    (σ.addRealFun k).realFunArity = Fin.snoc σ.realFunArity k := rfl

/-- Adjoin a finite list of real-valued function symbols with arities `ks` to `L_f`. -/
@[expose] def RSignature.addRealFuns (σ : RSignature) : List ℕ → RSignature
  | [] => σ
  | k :: ks => (σ.addRealFun k).addRealFuns ks

/-- **Definition 4**: An `ℝ`-structure `D = (A, R, F)` of signature `σ = (L_s, L_f)` with finite
universe `A = Fin size` (size `|D| = size`), primary interpretations of `L_s`, and real-valued
functions interpreting `L_f`. -/
structure RStructure (σ : RSignature) where
  /-- Size `|A|` of the finite skeleton universe `A = Fin size`. -/
  size : ℕ
  /-- Interpretations of primary relation symbols `P ∈ L_s`. -/
  relInterp : ∀ r : Fin σ.numRels, (Fin (σ.relArity r) → Fin size) → Prop
  /-- Interpretations of primary function symbols `f ∈ L_s`. -/
  idxFunInterp : ∀ f : Fin σ.numIdxFuns, (Fin (σ.idxFunArity f) → Fin size) → Fin size
  /-- Interpretations of real-valued function symbols `X ∈ L_f`. -/
  realFunInterp : ∀ g : Fin σ.numRealFuns, (Fin (σ.realFunArity g) → Fin size) → ℝ

/-- Extend an `ℝ`-structure `D` of signature `σ` by interpreting a newly adjoined `k`-ary real
function symbol by `Y : (Fin k → Fin D.size) → ℝ`. -/
@[expose] def RStructure.extendRealFun {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) : RStructure (σ.addRealFun k) where
  size := D.size
  relInterp := D.relInterp
  idxFunInterp := D.idxFunInterp
  realFunInterp g := Fin.lastCases (motive := fun g =>
      (Fin ((σ.addRealFun k).realFunArity g) → Fin D.size) → ℝ)
    (fun args => Y (args ∘ Fin.cast (Fin.snoc_last (α := fun _ => ℕ) k σ.realFunArity).symm))
    (fun g0 args => D.realFunInterp g0
      (args ∘ Fin.cast (Fin.snoc_castSucc (α := fun _ => ℕ) k σ.realFunArity g0).symm))
    g

@[simp] theorem RStructure.extendRealFun_size {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) :
    (D.extendRealFun k Y).size = D.size := rfl

@[simp] theorem RStructure.extendRealFun_relInterp {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) :
    (D.extendRealFun k Y).relInterp = D.relInterp := rfl

@[simp] theorem RStructure.extendRealFun_idxFunInterp {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) :
    (D.extendRealFun k Y).idxFunInterp = D.idxFunInterp := rfl

@[simp] theorem RStructure.extendRealFun_last {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (args : Fin ((σ.addRealFun k).realFunArity (Fin.last _)) →
      Fin D.size) :
    (D.extendRealFun k Y).realFunInterp (Fin.last σ.numRealFuns) args =
      Y (args ∘ Fin.cast (Fin.snoc_last (α := fun _ => ℕ) k σ.realFunArity).symm) := by
  simp [RStructure.extendRealFun]

@[simp] theorem RStructure.extendRealFun_castSucc {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (g0 : Fin σ.numRealFuns)
    (args : Fin ((σ.addRealFun k).realFunArity g0.castSucc) → Fin D.size) :
    (D.extendRealFun k Y).realFunInterp g0.castSucc args =
      D.realFunInterp g0
        (args ∘ Fin.cast (Fin.snoc_castSucc (α := fun _ => ℕ) k σ.realFunArity g0).symm) := by
  simp [RStructure.extendRealFun]

/-! ### Definition 5: Discrete `ℝ`-structures -/

/-- Canonical signature of discrete `ℝ`-structures encoding bit strings: `L_s = {X (unary),
< (binary)}` and `L_f = {real (unary)}`. -/
@[expose] def discreteSig : RSignature where
  numRels := 2
  relArity := ![1, 2]
  numIdxFuns := 0
  idxFunArity := Fin.elim0
  numRealFuns := 1
  realFunArity := ![1]

@[simp] theorem discreteSig_numRels : discreteSig.numRels = 2 := rfl
theorem discreteSig_relArity_zero : discreteSig.relArity ⟨0, by decide⟩ = 1 := rfl
theorem discreteSig_relArity_one : discreteSig.relArity ⟨1, by decide⟩ = 2 := rfl
@[simp] theorem discreteSig_numIdxFuns : discreteSig.numIdxFuns = 0 := rfl
@[simp] theorem discreteSig_numRealFuns : discreteSig.numRealFuns = 1 := rfl
theorem discreteSig_realFunArity_zero : discreteSig.realFunArity ⟨0, by decide⟩ = 1 := rfl

/-- **Definition 5**: Discrete `ℝ`-structure representing a bit string `w ∈ {0, 1}*` on universe
`A = Fin w.length`, with `X(i) ↔ w[i] = true`, `<` the standard linear order, and
`real(i) = 0` for `i = 0`, `1` for `i ≠ 0`. -/
@[expose] def DiscreteRStructure (w : List Bool) : RStructure discreteSig where
  size := w.length
  relInterp r args :=
    match r with
    | ⟨0, _⟩ =>
      w[(args ⟨0, by simp [discreteSig]⟩).val]'(args ⟨0, by simp [discreteSig]⟩).isLt = true
    | ⟨1, _⟩ => (args ⟨0, by simp [discreteSig]⟩).val < (args ⟨1, by simp [discreteSig]⟩).val
  idxFunInterp f := Fin.elim0 f
  realFunInterp g args :=
    if (args ⟨0, by fin_cases g; simp [discreteSig]⟩).val = 0 then 0 else 1

@[simp] theorem DiscreteRStructure_size (w : List Bool) :
    (DiscreteRStructure w).size = w.length := rfl

theorem DiscreteRStructure_relInterp_zero (w : List Bool)
    (args : Fin (discreteSig.relArity ⟨0, by decide⟩) → Fin w.length) :
    (DiscreteRStructure w).relInterp ⟨0, by decide⟩ args ↔
      w[(args ⟨0, by decide⟩).val]'(args ⟨0, by decide⟩).isLt = true := Iff.rfl

theorem DiscreteRStructure_relInterp_one (w : List Bool)
    (args : Fin (discreteSig.relArity ⟨1, by decide⟩) → Fin w.length) :
    (DiscreteRStructure w).relInterp ⟨1, by decide⟩ args ↔
      (args ⟨0, by decide⟩).val < (args ⟨1, by decide⟩).val := Iff.rfl

@[simp] theorem DiscreteRStructure_realFunInterp (w : List Bool)
    (g : Fin discreteSig.numRealFuns)
    (args : Fin (discreteSig.realFunArity g) → Fin w.length) :
    (DiscreteRStructure w).realFunInterp g args =
      if (args ⟨0, by fin_cases g; decide⟩).val = 0 then 0 else 1 := rfl

/-! ### Definition 6: Constant-free first-order logic `FO^0` -/

/-- Index terms of `FO^0` in a context of `d` first-order variables over signature `σ`. -/
inductive FO0IdxTerm (σ : RSignature) (d : ℕ) : Type
  | var : Fin d → FO0IdxTerm σ d
  | app : (f : Fin σ.numIdxFuns) → (Fin (σ.idxFunArity f) → FO0IdxTerm σ d) → FO0IdxTerm σ d

/-- Number terms of `FO^0` in a context of `d` first-order variables over signature `σ`, built from
rational constants, `L_f` function applications, `+`, `-`, `*`, and `sg`. -/
inductive FO0NumTerm (σ : RSignature) (d : ℕ) : Type
  | rat : ℚ → FO0NumTerm σ d
  | app : (g : Fin σ.numRealFuns) → (Fin (σ.realFunArity g) → FO0IdxTerm σ d) → FO0NumTerm σ d
  | add : FO0NumTerm σ d → FO0NumTerm σ d → FO0NumTerm σ d
  | sub : FO0NumTerm σ d → FO0NumTerm σ d → FO0NumTerm σ d
  | mul : FO0NumTerm σ d → FO0NumTerm σ d → FO0NumTerm σ d
  | sg : FO0NumTerm σ d → FO0NumTerm σ d

/-- Formulas of `FO^0` in a context of `d` first-order variables over signature `σ`. -/
inductive FO0Formula (σ : RSignature) : ℕ → Type
  | idxEq {d : ℕ} : FO0IdxTerm σ d → FO0IdxTerm σ d → FO0Formula σ d
  | numEq {d : ℕ} : FO0NumTerm σ d → FO0NumTerm σ d → FO0Formula σ d
  | numLt {d : ℕ} : FO0NumTerm σ d → FO0NumTerm σ d → FO0Formula σ d
  | numLe {d : ℕ} : FO0NumTerm σ d → FO0NumTerm σ d → FO0Formula σ d
  | rel {d : ℕ} : (r : Fin σ.numRels) → (Fin (σ.relArity r) → FO0IdxTerm σ d) → FO0Formula σ d
  | not {d : ℕ} : FO0Formula σ d → FO0Formula σ d
  | and {d : ℕ} : FO0Formula σ d → FO0Formula σ d → FO0Formula σ d
  | or {d : ℕ} : FO0Formula σ d → FO0Formula σ d → FO0Formula σ d
  | existsVar {d : ℕ} : FO0Formula σ (d + 1) → FO0Formula σ d
  | forallVar {d : ℕ} : FO0Formula σ (d + 1) → FO0Formula σ d

/-- Evaluate an `FO^0` index term in `D` under variable assignment `ρ : Fin d → Fin D.size`. -/
@[expose] def FO0IdxTerm.eval {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) : FO0IdxTerm σ d → Fin D.size
  | .var v => ρ v
  | .app f args => D.idxFunInterp f fun i => (args i).eval D ρ

@[simp] theorem FO0IdxTerm.eval_var {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (v : Fin d) :
    (FO0IdxTerm.var v).eval D ρ = ρ v := rfl

@[simp] theorem FO0IdxTerm.eval_app {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (f : Fin σ.numIdxFuns)
    (args : Fin (σ.idxFunArity f) → FO0IdxTerm σ d) :
    (FO0IdxTerm.app f args).eval D ρ = D.idxFunInterp f (fun i => (args i).eval D ρ) := rfl

/-- Evaluate an `FO^0` number term in `D` under variable assignment `ρ : Fin d → Fin D.size`. -/
@[expose] noncomputable def FO0NumTerm.eval {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) : FO0NumTerm σ d → ℝ
  | .rat q => (q : ℝ)
  | .app g args => D.realFunInterp g fun i => (args i).eval D ρ
  | .add t₁ t₂ => t₁.eval D ρ + t₂.eval D ρ
  | .sub t₁ t₂ => t₁.eval D ρ - t₂.eval D ρ
  | .mul t₁ t₂ => t₁.eval D ρ * t₂.eval D ρ
  | .sg t => realSg (t.eval D ρ)

@[simp] theorem FO0NumTerm.eval_rat {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (q : ℚ) :
    (FO0NumTerm.rat q).eval D ρ = (q : ℝ) := rfl

@[simp] theorem FO0NumTerm.eval_app {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (g : Fin σ.numRealFuns)
    (args : Fin (σ.realFunArity g) → FO0IdxTerm σ d) :
    (FO0NumTerm.app g args).eval D ρ = D.realFunInterp g (fun i => (args i).eval D ρ) := rfl

@[simp] theorem FO0NumTerm.eval_add {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0NumTerm.add t₁ t₂).eval D ρ = t₁.eval D ρ + t₂.eval D ρ := rfl

@[simp] theorem FO0NumTerm.eval_sub {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0NumTerm.sub t₁ t₂).eval D ρ = t₁.eval D ρ - t₂.eval D ρ := rfl

@[simp] theorem FO0NumTerm.eval_mul {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0NumTerm.mul t₁ t₂).eval D ρ = t₁.eval D ρ * t₂.eval D ρ := rfl

@[simp] theorem FO0NumTerm.eval_sg {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t : FO0NumTerm σ d) :
    (FO0NumTerm.sg t).eval D ρ = realSg (t.eval D ρ) := rfl

/-- Evaluate an `FO^0` formula in `D` under variable assignment `ρ : Fin d → Fin D.size`.
Quantifiers append the newly bound variable at `Fin.last d` via `Fin.snoc`. -/
@[expose] def FO0Formula.eval {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) : FO0Formula σ d → Prop
  | .idxEq h₁ h₂ => h₁.eval D ρ = h₂.eval D ρ
  | .numEq t₁ t₂ => t₁.eval D ρ = t₂.eval D ρ
  | .numLt t₁ t₂ => t₁.eval D ρ < t₂.eval D ρ
  | .numLe t₁ t₂ => t₁.eval D ρ ≤ t₂.eval D ρ
  | .rel r args => D.relInterp r fun i => (args i).eval D ρ
  | .not φ => ¬φ.eval D ρ
  | .and φ ψ => φ.eval D ρ ∧ ψ.eval D ρ
  | .or φ ψ => φ.eval D ρ ∨ ψ.eval D ρ
  | .existsVar φ => ∃ a : Fin D.size, φ.eval D (Fin.snoc ρ a)
  | .forallVar φ => ∀ a : Fin D.size, φ.eval D (Fin.snoc ρ a)

@[simp] theorem FO0Formula.eval_idxEq {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (h₁ h₂ : FO0IdxTerm σ d) :
    (FO0Formula.idxEq h₁ h₂).eval D ρ ↔ h₁.eval D ρ = h₂.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_numEq {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0Formula.numEq t₁ t₂).eval D ρ ↔ t₁.eval D ρ = t₂.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_numLt {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0Formula.numLt t₁ t₂).eval D ρ ↔ t₁.eval D ρ < t₂.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_numLe {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t₁ t₂ : FO0NumTerm σ d) :
    (FO0Formula.numLe t₁ t₂).eval D ρ ↔ t₁.eval D ρ ≤ t₂.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_rel {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (r : Fin σ.numRels) (args : Fin (σ.relArity r) → FO0IdxTerm σ d) :
    (FO0Formula.rel r args).eval D ρ ↔ D.relInterp r (fun i => (args i).eval D ρ) := Iff.rfl

@[simp] theorem FO0Formula.eval_not {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (φ : FO0Formula σ d) :
    (FO0Formula.not φ).eval D ρ ↔ ¬φ.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_and {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (φ ψ : FO0Formula σ d) :
    (FO0Formula.and φ ψ).eval D ρ ↔ φ.eval D ρ ∧ ψ.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_or {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (φ ψ : FO0Formula σ d) :
    (FO0Formula.or φ ψ).eval D ρ ↔ φ.eval D ρ ∨ ψ.eval D ρ := Iff.rfl

@[simp] theorem FO0Formula.eval_existsVar {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (φ : FO0Formula σ (d + 1)) :
    (FO0Formula.existsVar φ).eval D ρ ↔ ∃ a : Fin D.size, φ.eval D (Fin.snoc ρ a) := Iff.rfl

@[simp] theorem FO0Formula.eval_forallVar {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (φ : FO0Formula σ (d + 1)) :
    (FO0Formula.forallVar φ).eval D ρ ↔ ∀ a : Fin D.size, φ.eval D (Fin.snoc ρ a) := Iff.rfl

/-- Derived Boolean implication `φ → ψ` in `FO^0`. -/
@[expose] def FO0Formula.imp {σ : RSignature} {d : ℕ} (φ ψ : FO0Formula σ d) : FO0Formula σ d :=
  .or (.not φ) ψ

/-- Derived Boolean biconditional `φ ↔ ψ` in `FO^0`. -/
@[expose] def FO0Formula.iff {σ : RSignature} {d : ℕ} (φ ψ : FO0Formula σ d) : FO0Formula σ d :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Derived tautology `⊤` (`0 = 0`) in `FO^0`. -/
@[expose] def FO0Formula.top {σ : RSignature} {d : ℕ} : FO0Formula σ d :=
  .numEq (.rat 0) (.rat 0)

/-- Derived falsehood `⊥` (`0 = 1`) in `FO^0`. -/
@[expose] def FO0Formula.bot {σ : RSignature} {d : ℕ} : FO0Formula σ d :=
  .numEq (.rat 0) (.rat 1)

/-- Finite conjunction of `FO^0` formulas. -/
@[expose] def FO0Formula.bigAnd {σ : RSignature} {d : ℕ} : List (FO0Formula σ d) → FO0Formula σ d
  | [] => .top
  | φ :: rest => .and φ (bigAnd rest)

/-- Finite disjunction of `FO^0` formulas. -/
@[expose] def FO0Formula.bigOr {σ : RSignature} {d : ℕ} : List (FO0Formula σ d) → FO0Formula σ d
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

theorem FO0Formula.eval_imp {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size)
    (φ ψ : FO0Formula σ d) : (φ.imp ψ).eval D ρ ↔ (φ.eval D ρ → ψ.eval D ρ) := by
  simp only [imp, eval]; tauto

theorem FO0Formula.eval_iff {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size)
    (φ ψ : FO0Formula σ d) : (φ.iff ψ).eval D ρ ↔ (φ.eval D ρ ↔ ψ.eval D ρ) := by
  simp only [iff, eval, eval_imp]; tauto

theorem FO0Formula.eval_top {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size) :
    (FO0Formula.top (σ := σ) (d := d)).eval D ρ := by
  simp [top]

theorem FO0Formula.eval_bot {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size) :
    ¬(FO0Formula.bot (σ := σ) (d := d)).eval D ρ := by
  simp [bot]

theorem FO0Formula.eval_bigAnd {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size)
    (l : List (FO0Formula σ d)) :
    (FO0Formula.bigAnd l).eval D ρ ↔ ∀ φ ∈ l, φ.eval D ρ := by
  induction l with
  | nil => simp [bigAnd, eval_top]
  | cons φ rest ih => simp [bigAnd, ih]

theorem FO0Formula.eval_bigOr {σ : RSignature} {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size)
    (l : List (FO0Formula σ d)) :
    (FO0Formula.bigOr l).eval D ρ ↔ ∃ φ ∈ l, φ.eval D ρ := by
  induction l with
  | nil => simp [bigOr, eval_bot]
  | cons φ rest ih => simp [bigOr, ih]

/-- Rename variables in an `FO^0` index term along `f : Fin d → Fin d'`. -/
@[expose] def FO0IdxTerm.rename {σ : RSignature} {d d' : ℕ} (f : Fin d → Fin d') :
    FO0IdxTerm σ d → FO0IdxTerm σ d'
  | .var v => .var (f v)
  | .app g args => .app g fun i => (args i).rename f

/-- Rename variables in an `FO^0` number term along `f : Fin d → Fin d'`. -/
@[expose] def FO0NumTerm.rename {σ : RSignature} {d d' : ℕ} (f : Fin d → Fin d') :
    FO0NumTerm σ d → FO0NumTerm σ d'
  | .rat q => .rat q
  | .app g args => .app g fun i => (args i).rename f
  | .add a b => .add (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
  | .sg a => .sg (a.rename f)

/-- Lift a renaming `f : Fin d → Fin d'` across one bound variable at `Fin.last`. -/
@[expose] def liftRename {d d' : ℕ} (f : Fin d → Fin d') : Fin (d + 1) → Fin (d' + 1) :=
  Fin.lastCases (Fin.last d') (fun i => (f i).castSucc)

/-- Rename free variables in an `FO^0` formula along `f : Fin d → Fin d'`. -/
@[expose] def FO0Formula.rename {σ : RSignature} :
    {d d' : ℕ} → (Fin d → Fin d') → FO0Formula σ d → FO0Formula σ d'
  | _, _, f, .idxEq a b => .idxEq (a.rename f) (b.rename f)
  | _, _, f, .numEq a b => .numEq (a.rename f) (b.rename f)
  | _, _, f, .numLt a b => .numLt (a.rename f) (b.rename f)
  | _, _, f, .numLe a b => .numLe (a.rename f) (b.rename f)
  | _, _, f, .rel r args => .rel r fun i => (args i).rename f
  | _, _, f, .not φ => .not (φ.rename f)
  | _, _, f, .and φ ψ => .and (φ.rename f) (ψ.rename f)
  | _, _, f, .or φ ψ => .or (φ.rename f) (ψ.rename f)
  | _, _, f, .existsVar φ => .existsVar (φ.rename (liftRename f))
  | _, _, f, .forallVar φ => .forallVar (φ.rename (liftRename f))

theorem FO0IdxTerm.eval_rename {σ : RSignature} {d d' : ℕ} (D : RStructure σ)
    (f : Fin d → Fin d') (ρ : Fin d' → Fin D.size) (t : FO0IdxTerm σ d) :
    (t.rename f).eval D ρ = t.eval D (ρ ∘ f) := by
  induction t with
  | var v => rfl
  | app g args ih => simp [rename, eval, ih]

theorem FO0NumTerm.eval_rename {σ : RSignature} {d d' : ℕ} (D : RStructure σ)
    (f : Fin d → Fin d') (ρ : Fin d' → Fin D.size) (t : FO0NumTerm σ d) :
    (t.rename f).eval D ρ = t.eval D (ρ ∘ f) := by
  induction t with
  | rat q => rfl
  | app g args => simp [rename, eval, FO0IdxTerm.eval_rename]
  | add a b iha ihb => simp [rename, eval, iha, ihb]
  | sub a b iha ihb => simp [rename, eval, iha, ihb]
  | mul a b iha ihb => simp [rename, eval, iha, ihb]
  | sg a iha => simp [rename, eval, iha]

private theorem snoc_comp_liftRename {α : Type*} {d d' : ℕ} (f : Fin d → Fin d')
    (ρ : Fin d' → α) (a : α) :
    Fin.snoc ρ a ∘ liftRename f = Fin.snoc (ρ ∘ f) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftRename]
  · simp [liftRename]

theorem FO0Formula.eval_rename {σ : RSignature} {d d' : ℕ} (D : RStructure σ)
    (f : Fin d → Fin d') (ρ : Fin d' → Fin D.size) (φ : FO0Formula σ d) :
    (φ.rename f).eval D ρ ↔ φ.eval D (ρ ∘ f) := by
  induction φ generalizing d' with
  | idxEq a b => simp [rename, eval, FO0IdxTerm.eval_rename]
  | numEq a b => simp [rename, eval, FO0NumTerm.eval_rename]
  | numLt a b => simp [rename, eval, FO0NumTerm.eval_rename]
  | numLe a b => simp [rename, eval, FO0NumTerm.eval_rename]
  | rel r args => simp [rename, eval, FO0IdxTerm.eval_rename]
  | not φ ih => simp [rename, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | existsVar φ ih =>
    simp only [rename, eval]
    refine exists_congr fun a => ?_
    rw [ih (liftRename f) (Fin.snoc ρ a), snoc_comp_liftRename]
  | forallVar φ ih =>
    simp only [rename, eval]
    refine forall_congr' fun a => ?_
    rw [ih (liftRename f) (Fin.snoc ρ a), snoc_comp_liftRename]

/-- Universally quantify an `m`-tuple of variables appended to context `d`. -/
@[expose] def FO0Formula.forallTuple {σ : RSignature} :
    {d : ℕ} → (m : ℕ) → FO0Formula σ (d + m) → FO0Formula σ d
  | _, 0, φ => φ
  | _, m + 1, φ => forallTuple m (.forallVar φ)

/-- Existentially quantify an `m`-tuple of variables appended to context `d`. -/
@[expose] def FO0Formula.existsTuple {σ : RSignature} :
    {d : ℕ} → (m : ℕ) → FO0Formula σ (d + m) → FO0Formula σ d
  | _, 0, φ => φ
  | _, m + 1, φ => existsTuple m (.existsVar φ)

private theorem append_snoc_eq {α : Type*} {d m : ℕ} (ρ : Fin d → α)
    (x : Fin m → α) (a : α) :
    Fin.snoc (Fin.append ρ x) a = Fin.append ρ (Fin.snoc x a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    have h : Fin.last (d.add m) = Fin.natAdd d (Fin.last m) := by ext; simp [Nat.add_eq]
    rw [h, Fin.append_right, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) j
    · rw [Fin.append_left]
      have h : (Fin.castAdd m i₁).castSucc = Fin.castAdd (m + 1) i₁ := by ext; simp
      rw [h, Fin.append_left]
    · rw [Fin.append_right]
      have h : (Fin.natAdd d i₂).castSucc = Fin.natAdd d i₂.castSucc := by ext; simp
      rw [h, Fin.append_right, Fin.snoc_castSucc]

theorem FO0Formula.eval_forallTuple {σ : RSignature} {d : ℕ} (D : RStructure σ) (m : ℕ)
    (ρ : Fin d → Fin D.size) (φ : FO0Formula σ (d + m)) :
    (FO0Formula.forallTuple m φ).eval D ρ ↔
      ∀ x : Fin m → Fin D.size, φ.eval D (Fin.append ρ x) := by
  induction m with
  | zero =>
    simp only [forallTuple]
    constructor
    · intro h x
      have : Fin.append ρ x = ρ := by
        funext i
        have : i = Fin.castAdd 0 i := by ext; simp
        conv_lhs => rw [this]
        exact Fin.append_left ρ x i
      rwa [this]
    · intro h
      have := h Fin.elim0
      have heq : Fin.append ρ Fin.elim0 = ρ := by
        funext i
        have : i = Fin.castAdd 0 i := by ext; simp
        conv_lhs => rw [this]
        exact Fin.append_left ρ Fin.elim0 i
      rwa [heq] at this
  | succ m ih =>
    simp only [forallTuple, ih, eval]
    constructor
    · intro h x
      have hx : x = Fin.snoc (Fin.init x) (x (Fin.last m)) := (Fin.snoc_init_self x).symm
      rw [hx, ← append_snoc_eq]
      exact h (Fin.init x) (x (Fin.last m))
    · intro h x a
      rw [append_snoc_eq]
      exact h (Fin.snoc x a)

theorem FO0Formula.eval_existsTuple {σ : RSignature} {d : ℕ} (D : RStructure σ) (m : ℕ)
    (ρ : Fin d → Fin D.size) (φ : FO0Formula σ (d + m)) :
    (FO0Formula.existsTuple m φ).eval D ρ ↔
      ∃ x : Fin m → Fin D.size, φ.eval D (Fin.append ρ x) := by
  induction m with
  | zero =>
    simp only [existsTuple]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : Fin.append ρ Fin.elim0 = ρ := by
        funext i
        have : i = Fin.castAdd 0 i := by ext; simp
        conv_lhs => rw [this]
        exact Fin.append_left ρ Fin.elim0 i
      rwa [heq]
    · rintro ⟨x, hx⟩
      have heq : Fin.append ρ x = ρ := by
        funext i
        have : i = Fin.castAdd 0 i := by ext; simp
        conv_lhs => rw [this]
        exact Fin.append_left ρ x i
      rwa [heq] at hx
  | succ m ih =>
    simp only [existsTuple, ih, eval]
    constructor
    · rintro ⟨x, a, h⟩
      refine ⟨Fin.snoc x a, ?_⟩
      rwa [← append_snoc_eq]
    · rintro ⟨x, h⟩
      refine ⟨Fin.init x, x (Fin.last m), ?_⟩
      rw [append_snoc_eq, Fin.snoc_init_self]
      exact h

/-! ### Definition 7: Second-order (`SO^0`) and existential second-order (`ESO^0`) logic -/

/-- **Definition 7**: Closed second-order formulas `SO^0` over signature `σ`, quantifying over
real-valued functions `Y : A^k → ℝ`. -/
inductive SO0Formula : RSignature → Type
  | fo {σ : RSignature} : FO0Formula σ 0 → SO0Formula σ
  | existsFun {σ : RSignature} (k : ℕ) : SO0Formula (σ.addRealFun k) → SO0Formula σ
  | forallFun {σ : RSignature} (k : ℕ) : SO0Formula (σ.addRealFun k) → SO0Formula σ

/-- Satisfaction `D ⊨ ψ` of an `SO^0` sentence on an `ℝ`-structure `D`. -/
@[expose] def SO0Formula.eval : {σ : RSignature} → SO0Formula σ → RStructure σ → Prop
  | _, .fo φ, D => φ.eval D Fin.elim0
  | _, .existsFun k ψ, D => ∃ Y : (Fin k → Fin D.size) → ℝ, ψ.eval (D.extendRealFun k Y)
  | _, .forallFun k ψ, D => ∀ Y : (Fin k → Fin D.size) → ℝ, ψ.eval (D.extendRealFun k Y)

/-- **Definition 7**: Closed existential second-order formulas `ESO^0` (`∃SO^0`) over signature `σ`,
where all second-order function quantifiers are existential. -/
inductive ESO0Formula : RSignature → Type
  | fo {σ : RSignature} : FO0Formula σ 0 → ESO0Formula σ
  | existsFun {σ : RSignature} (k : ℕ) : ESO0Formula (σ.addRealFun k) → ESO0Formula σ

/-- Canonical embedding of `ESO^0` into `SO^0`. -/
@[expose] def ESO0Formula.toSO0 : {σ : RSignature} → ESO0Formula σ → SO0Formula σ
  | _, .fo φ => .fo φ
  | _, .existsFun k ψ => .existsFun k ψ.toSO0

/-- Satisfaction `D ⊨ ψ` of an `ESO^0` sentence on an `ℝ`-structure `D`. -/
@[expose] def ESO0Formula.eval : {σ : RSignature} → ESO0Formula σ → RStructure σ → Prop
  | _, .fo φ, D => φ.eval D Fin.elim0
  | _, .existsFun k ψ, D => ∃ Y : (Fin k → Fin D.size) → ℝ, ψ.eval (D.extendRealFun k Y)

@[simp] theorem ESO0Formula.eval_fo {σ : RSignature} (φ : FO0Formula σ 0) (D : RStructure σ) :
    (ESO0Formula.fo φ).eval D ↔ φ.eval D Fin.elim0 := Iff.rfl

@[simp] theorem ESO0Formula.eval_existsFun {σ : RSignature} (k : ℕ)
    (ψ : ESO0Formula (σ.addRealFun k)) (D : RStructure σ) :
    (ESO0Formula.existsFun k ψ).eval D ↔
      ∃ Y : (Fin k → Fin D.size) → ℝ, ψ.eval (D.extendRealFun k Y) := Iff.rfl

theorem ESO0Formula.eval_eq_toSO0_eval {σ : RSignature} (ψ : ESO0Formula σ) (D : RStructure σ) :
    ψ.eval D ↔ ψ.toSO0.eval D := by
  induction ψ with
  | fo φ => rfl
  | existsFun k ψ ih => exact exists_congr fun Y => ih (D.extendRealFun k Y)

/-- Class of Boolean languages `L ⊆ {0, 1}*` definable by an `ESO^0` sentence over discrete
`ℝ`-structures. -/
@[expose] def DiscreteESO0 : Set (Set (List Bool)) :=
  {L | ∃ ψ : ESO0Formula discreteSig, ∀ w : List Bool, w ∈ L ↔ ψ.eval (DiscreteRStructure w)}

/-! ### Remark: First-order definability of `0`, `n - 1`, tuple order, and tuple successor -/

/-- Any signature containing a binary relation symbol `ltRel` interpreted as standard `<` on
`Fin D.size`. -/
@[expose] def HasStdOrder {σ : RSignature} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) (D : RStructure σ) : Prop :=
  ∀ a b : Fin D.size,
    D.relInterp ltRel (fun i => if (Fin.cast har i).val = 0 then a else b) ↔ a.val < b.val

/-- Atomic `<` formula `h₁ < h₂` using relation symbol `ltRel`. -/
@[expose] def foLt {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels) (har : σ.relArity ltRel = 2)
    (h₁ h₂ : FO0IdxTerm σ d) : FO0Formula σ d :=
  .rel ltRel fun i => if (Fin.cast har i).val = 0 then h₁ else h₂

theorem evalFO0_foLt {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels} {har : σ.relArity ltRel = 2}
    {D : RStructure σ} (hOrd : HasStdOrder ltRel har D) (ρ : Fin d → Fin D.size)
    (h₁ h₂ : FO0IdxTerm σ d) :
    (foLt ltRel har h₁ h₂).eval D ρ ↔ (h₁.eval D ρ).val < (h₂.eval D ρ).val := by
  have heq : (fun i : Fin (σ.relArity ltRel) =>
      (if (Fin.cast har i).val = 0 then h₁ else h₂).eval D ρ) =
      fun i => if (Fin.cast har i).val = 0 then h₁.eval D ρ else h₂.eval D ρ := by
    funext i; split_ifs <;> rfl
  simp only [foLt, FO0Formula.eval, heq]
  exact hOrd (h₁.eval D ρ) (h₂.eval D ρ)

/-- `FO^0` formula asserting `h` is the minimum element `0` of `A`. -/
@[expose] def foIsMin {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels) (har : σ.relArity ltRel = 2)
    (h : FO0IdxTerm σ d) : FO0Formula σ d :=
  .forallVar (.not (foLt ltRel har (.var (Fin.last d)) (h.rename Fin.castSucc)))

/-- `FO^0` formula asserting `h` is the maximum element `n - 1` of `A`. -/
@[expose] def foIsMax {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels) (har : σ.relArity ltRel = 2)
    (h : FO0IdxTerm σ d) : FO0Formula σ d :=
  .forallVar (.not (foLt ltRel har (h.rename Fin.castSucc) (.var (Fin.last d))))

/-- `FO^0` formula asserting `h₂` is the immediate successor of `h₁` in `(A, <)`. -/
@[expose] def foIsSucc {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) (h₁ h₂ : FO0IdxTerm σ d) : FO0Formula σ d :=
  .and (foLt ltRel har h₁ h₂)
    (.forallVar (.not (.and
      (foLt ltRel har (h₁.rename Fin.castSucc) (.var (Fin.last d)))
      (foLt ltRel har (.var (Fin.last d)) (h₂.rename Fin.castSucc)))))

theorem evalFO0_foIsMin {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) (h : FO0IdxTerm σ d) :
    (foIsMin ltRel har h).eval D ρ ↔ (h.eval D ρ).val = 0 := by
  simp only [foIsMin, FO0Formula.eval, evalFO0_foLt hOrd, FO0IdxTerm.eval, Fin.snoc_last,
    FO0IdxTerm.eval_rename, Fin.snoc_comp_castSucc]
  constructor
  · intro hall
    by_contra hne
    have h0 : 0 < D.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (h.eval D ρ).isLt
    exact hall ⟨0, h0⟩ (Nat.pos_of_ne_zero hne)
  · intro h0 a ha
    omega

theorem evalFO0_foIsMax {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) (h : FO0IdxTerm σ d) :
    (foIsMax ltRel har h).eval D ρ ↔ (h.eval D ρ).val + 1 = D.size := by
  simp only [foIsMax, FO0Formula.eval, evalFO0_foLt hOrd, FO0IdxTerm.eval, Fin.snoc_last,
    FO0IdxTerm.eval_rename, Fin.snoc_comp_castSucc]
  constructor
  · intro hall
    by_contra hne
    have hlt : (h.eval D ρ).val + 1 < D.size := by omega
    exact hall ⟨(h.eval D ρ).val + 1, hlt⟩ (Nat.lt_succ_self _)
  · intro hmax a ha
    omega

theorem evalFO0_foIsSucc {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) (h₁ h₂ : FO0IdxTerm σ d) :
    (foIsSucc ltRel har h₁ h₂).eval D ρ ↔ (h₂.eval D ρ).val = (h₁.eval D ρ).val + 1 := by
  simp only [foIsSucc, FO0Formula.eval, evalFO0_foLt hOrd, FO0IdxTerm.eval, Fin.snoc_last,
    FO0IdxTerm.eval_rename, Fin.snoc_comp_castSucc]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hmid : (h₁.eval D ρ).val + 1 < (h₂.eval D ρ).val := by omega
    have hltD : (h₁.eval D ρ).val + 1 < D.size := lt_trans hmid (h₂.eval D ρ).isLt
    exact hno ⟨(h₁.eval D ρ).val + 1, hltD⟩ ⟨Nat.lt_succ_self _, hmid⟩
  · intro heq
    refine ⟨by omega, fun a ⟨h1, h2⟩ => by omega⟩

/-- Big-endian base-`n` numerical value of an `m`-tuple `x : Fin m → Fin n`. -/
@[expose] def tupleVal {n : ℕ} : {m : ℕ} → (Fin m → Fin n) → ℕ
  | 0, _ => 0
  | m + 1, x => tupleVal (Fin.tail x) + (x 0).val * n ^ m

@[simp] theorem tupleVal_zero {n : ℕ} (x : Fin 0 → Fin n) : tupleVal x = 0 := rfl

theorem tupleVal_succ {n m : ℕ} (x : Fin (m + 1) → Fin n) :
    tupleVal x = tupleVal (Fin.tail x) + (x 0).val * n ^ m := rfl

theorem tupleVal_lt {n : ℕ} : {m : ℕ} → (x : Fin m → Fin n) → tupleVal x < n ^ m
  | 0, _ => by simp [tupleVal]
  | m + 1, x => by
    have ih := tupleVal_lt (Fin.tail x)
    have h0 : (x 0).val + 1 ≤ n := (x 0).isLt
    have hmul : ((x 0).val + 1) * n ^ m ≤ n * n ^ m := Nat.mul_le_mul_right _ h0
    simp only [tupleVal, pow_succ']
    linarith

/-- Inverse of `tupleVal`: convert `v < n ^ m` (`n > 0`) to its big-endian base-`n` `m`-tuple. -/
@[expose] def tupleOfVal {n : ℕ} (hn : 0 < n) : (m : ℕ) → ℕ → (Fin m → Fin n)
  | 0, _ => Fin.elim0
  | m + 1, v =>
    Fin.cons ⟨(v / n ^ m) % n, Nat.mod_lt _ hn⟩ (tupleOfVal hn m (v % n ^ m))

theorem tupleVal_tupleOfVal {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (v : ℕ), v < n ^ m → tupleVal (tupleOfVal hn m v) = v
  | 0, v, hv => by simp [tupleVal] at hv ⊢; omega
  | m + 1, v, hv => by
    simp only [tupleOfVal, tupleVal, Fin.cons_zero, Fin.tail_cons]
    have hpow : 0 < n ^ m := pow_pos hn m
    have hmod : v % n ^ m < n ^ m := Nat.mod_lt v hpow
    rw [tupleVal_tupleOfVal hn m (v % n ^ m) hmod]
    have hdiv : v / n ^ m < n := by
      rw [Nat.div_lt_iff_lt_mul hpow, ← pow_succ']
      exact hv
    rw [Nat.mod_eq_of_lt hdiv, Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]

theorem tupleVal_injective {n m : ℕ} {x y : Fin m → Fin n} (h : tupleVal x = tupleVal y) :
    x = y := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [tupleVal] at h
    have hx := tupleVal_lt (Fin.tail x)
    have hy := tupleVal_lt (Fin.tail y)
    have hpow : 0 < n ^ m := pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt) m
    have h0 : (x 0).val = (y 0).val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((x 0).val + 1) * n ^ m ≤ (y 0).val * n ^ m :=
          Nat.mul_le_mul_right _ hlt
        linarith
      · have hle : ((y 0).val + 1) * n ^ m ≤ (x 0).val * n ^ m :=
          Nat.mul_le_mul_right _ hgt
        linarith
    have htail : Fin.tail x = Fin.tail y := ih (by nlinarith)
    funext i
    refine Fin.cases (Fin.ext h0) (fun j => ?_) i
    exact congrFun htail j

/-- `FO^0` formula for tuple equality `a = b` on `A^m`. -/
@[expose] def foTupleEq {σ : RSignature} {d m : ℕ}
    (a b : Fin m → FO0IdxTerm σ d) : FO0Formula σ d :=
  FO0Formula.bigAnd ((List.finRange m).map fun i => .idxEq (a i) (b i))

/-- `FO^0` formula for lexicographic order `a < b` on `A^m`. -/
@[expose] def foTupleLt {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) : {m : ℕ} →
    (Fin m → FO0IdxTerm σ d) → (Fin m → FO0IdxTerm σ d) → FO0Formula σ d
  | 0, _, _ => .bot
  | _ + 1, a, b =>
    .or (foLt ltRel har (a 0) (b 0))
      (.and (.idxEq (a 0) (b 0)) (foTupleLt ltRel har (Fin.tail a) (Fin.tail b)))

/-- `FO^0` formula for the minimum tuple `(0, ..., 0)` in `A^m`. -/
@[expose] def foTupleIsMin {σ : RSignature} {d m : ℕ} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) (a : Fin m → FO0IdxTerm σ d) : FO0Formula σ d :=
  FO0Formula.bigAnd ((List.finRange m).map fun i => foIsMin ltRel har (a i))

/-- `FO^0` formula for the maximum tuple `(n - 1, ..., n - 1)` in `A^m`. -/
@[expose] def foTupleIsMax {σ : RSignature} {d m : ℕ} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) (a : Fin m → FO0IdxTerm σ d) : FO0Formula σ d :=
  FO0Formula.bigAnd ((List.finRange m).map fun i => foIsMax ltRel har (a i))

/-- `FO^0` formula for immediate lexicographic successor `b = a + 1` in `A^m`. -/
@[expose] def foTupleSucc {σ : RSignature} {d : ℕ} (ltRel : Fin σ.numRels)
    (har : σ.relArity ltRel = 2) : {m : ℕ} →
    (Fin m → FO0IdxTerm σ d) → (Fin m → FO0IdxTerm σ d) → FO0Formula σ d
  | 0, _, _ => .bot
  | _ + 1, a, b =>
    .or
      (.and (.idxEq (a 0) (b 0)) (foTupleSucc ltRel har (Fin.tail a) (Fin.tail b)))
      (.and (foIsSucc ltRel har (a 0) (b 0))
        (.and (foTupleIsMax ltRel har (Fin.tail a)) (foTupleIsMin ltRel har (Fin.tail b))))

theorem evalFO0_foTupleEq {σ : RSignature} {d m : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size)
    (a b : Fin m → FO0IdxTerm σ d) :
    (foTupleEq a b).eval D ρ ↔ (fun i => (a i).eval D ρ) = (fun i => (b i).eval D ρ) := by
  simp only [foTupleEq, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, FO0Formula.eval, funext_iff]

theorem evalFO0_foTupleLt {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) :
    ∀ {m : ℕ} (a b : Fin m → FO0IdxTerm σ d),
      (foTupleLt ltRel har a b).eval D ρ ↔
        tupleVal (fun i => (a i).eval D ρ) < tupleVal (fun i => (b i).eval D ρ)
  | 0, a, b => by simp [foTupleLt, FO0Formula.eval_bot, tupleVal]
  | m + 1, a, b => by
    simp only [foTupleLt, FO0Formula.eval, evalFO0_foLt hOrd, evalFO0_foTupleLt hOrd]
    have hta : (fun i => (Fin.tail a i).eval D ρ) = Fin.tail (fun i => (a i).eval D ρ) := rfl
    have htb : (fun i => (Fin.tail b i).eval D ρ) = Fin.tail (fun i => (b i).eval D ρ) := rfl
    rw [hta, htb]
    simp only [tupleVal]
    have ha := tupleVal_lt (Fin.tail (fun i => (a i).eval D ρ))
    have hb := tupleVal_lt (Fin.tail (fun i => (b i).eval D ρ))
    constructor
    · rintro (hlt | ⟨heq, htail⟩)
      · have hle : (((a 0).eval D ρ).val + 1) * D.size ^ m ≤ ((b 0).eval D ρ).val * D.size ^ m :=
          Nat.mul_le_mul_right _ hlt
        linarith
      · rw [heq]; linarith
    · intro hlt
      by_cases h0 : ((a 0).eval D ρ).val < ((b 0).eval D ρ).val
      · exact Or.inl h0
      · by_cases heq : ((a 0).eval D ρ).val = ((b 0).eval D ρ).val
        · exact Or.inr ⟨Fin.ext heq, by rw [heq] at hlt; linarith⟩
        · have hgt : ((b 0).eval D ρ).val + 1 ≤ ((a 0).eval D ρ).val := by omega
          have hle : (((b 0).eval D ρ).val + 1) * D.size ^ m ≤
              ((a 0).eval D ρ).val * D.size ^ m := Nat.mul_le_mul_right _ hgt
          linarith

theorem evalFO0_foTupleIsMin {σ : RSignature} {d m : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) (a : Fin m → FO0IdxTerm σ d) :
    (foTupleIsMin ltRel har a).eval D ρ ↔ tupleVal (fun i => (a i).eval D ρ) = 0 := by
  simp only [foTupleIsMin, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, evalFO0_foIsMin hOrd]
  induction m with
  | zero => simp [tupleVal]
  | succ m ih =>
    simp only [tupleVal]
    constructor
    · intro h
      have h0 := h 0
      have ht := (ih (Fin.tail a)).mp fun i => h i.succ
      change tupleVal (Fin.tail fun i => (a i).eval D ρ) = 0 at ht
      rw [h0, ht]; simp
    · intro hsum i
      have hpow : 0 < D.size ^ m :=
        pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) ((a 0).eval D ρ).isLt) m
      have h0 : ((a 0).eval D ρ).val = 0 := by
        by_contra hne
        have hpos : 0 < ((a 0).eval D ρ).val * D.size ^ m :=
          Nat.mul_pos (Nat.pos_of_ne_zero hne) hpow
        omega
      have ht : tupleVal (fun j => (Fin.tail a j).eval D ρ) = 0 := by
        change tupleVal (Fin.tail fun j => (a j).eval D ρ) = 0
        rw [h0] at hsum; simpa using hsum
      exact Fin.cases h0 ((ih (Fin.tail a)).mpr ht) i

theorem evalFO0_foTupleIsMax {σ : RSignature} {d m : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) (a : Fin m → FO0IdxTerm σ d) :
    (foTupleIsMax ltRel har a).eval D ρ ↔ tupleVal (fun i => (a i).eval D ρ) + 1 = D.size ^ m := by
  simp only [foTupleIsMax, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, evalFO0_foIsMax hOrd]
  induction m with
  | zero => simp [tupleVal]
  | succ m ih =>
    simp only [tupleVal, pow_succ']
    have htlt := tupleVal_lt (Fin.tail (fun i => (a i).eval D ρ))
    constructor
    · intro h
      have h0 := h 0
      have ht := (ih (Fin.tail a)).mp fun i => h i.succ
      change tupleVal (Fin.tail fun i => (a i).eval D ρ) + 1 = D.size ^ m at ht
      have hmul : (((a 0).eval D ρ).val + 1) * D.size ^ m = D.size * D.size ^ m := by rw [h0]
      linarith
    · intro hmax i
      have h0lt : ((a 0).eval D ρ).val < D.size := ((a 0).eval D ρ).isLt
      have h0 : ((a 0).eval D ρ).val + 1 = D.size := by
        by_contra hne
        have hle : ((a 0).eval D ρ).val + 1 ≤ D.size - 1 := by omega
        have hmul : (((a 0).eval D ρ).val + 1) * D.size ^ m ≤ (D.size - 1) * D.size ^ m :=
          Nat.mul_le_mul_right _ hle
        have hsub : (D.size - 1) * D.size ^ m + D.size ^ m = D.size * D.size ^ m := by
          cases hsz : D.size with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        linarith
      have hmul : (((a 0).eval D ρ).val + 1) * D.size ^ m = D.size * D.size ^ m := by rw [h0]
      have ht : tupleVal (fun j => (Fin.tail a j).eval D ρ) + 1 = D.size ^ m := by
        change tupleVal (Fin.tail fun j => (a j).eval D ρ) + 1 = D.size ^ m
        linarith
      exact Fin.cases h0 ((ih (Fin.tail a)).mpr ht) i

theorem evalFO0_foTupleSucc {σ : RSignature} {d : ℕ} {ltRel : Fin σ.numRels}
    {har : σ.relArity ltRel = 2} {D : RStructure σ} (hOrd : HasStdOrder ltRel har D)
    (ρ : Fin d → Fin D.size) :
    ∀ {m : ℕ} (a b : Fin m → FO0IdxTerm σ d),
      (foTupleSucc ltRel har a b).eval D ρ ↔
        tupleVal (fun i => (b i).eval D ρ) = tupleVal (fun i => (a i).eval D ρ) + 1
  | 0, a, b => by simp [foTupleSucc, FO0Formula.eval_bot, tupleVal]
  | m + 1, a, b => by
    simp only [foTupleSucc, FO0Formula.eval, evalFO0_foTupleSucc hOrd, evalFO0_foIsSucc hOrd,
      evalFO0_foTupleIsMax hOrd, evalFO0_foTupleIsMin hOrd]
    have hta : (fun i => (Fin.tail a i).eval D ρ) = Fin.tail (fun i => (a i).eval D ρ) := rfl
    have htb : (fun i => (Fin.tail b i).eval D ρ) = Fin.tail (fun i => (b i).eval D ρ) := rfl
    rw [hta, htb]
    simp only [tupleVal]
    have ha := tupleVal_lt (Fin.tail (fun i => (a i).eval D ρ))
    have hb := tupleVal_lt (Fin.tail (fun i => (b i).eval D ρ))
    constructor
    · rintro (⟨h0, ht⟩ | ⟨h0, hmax, hmin⟩)
      · rw [h0, ht]; ring
      · rw [h0, hmin]; linarith
    · intro heq
      by_cases h0 : ((a 0).eval D ρ).val = ((b 0).eval D ρ).val
      · left
        refine ⟨Fin.ext h0, ?_⟩
        rw [h0] at heq; linarith
      · right
        have hlt : ((a 0).eval D ρ).val < ((b 0).eval D ρ).val := by
          by_contra hge
          have hgt : ((b 0).eval D ρ).val + 1 ≤ ((a 0).eval D ρ).val := by omega
          have hmul : (((b 0).eval D ρ).val + 1) * D.size ^ m ≤
              ((a 0).eval D ρ).val * D.size ^ m := Nat.mul_le_mul_right _ hgt
          linarith
        have hsucc : ((b 0).eval D ρ).val = ((a 0).eval D ρ).val + 1 := by
          by_contra hne
          have hge : ((a 0).eval D ρ).val + 2 ≤ ((b 0).eval D ρ).val := by omega
          have hmul : (((a 0).eval D ρ).val + 2) * D.size ^ m ≤
              ((b 0).eval D ρ).val * D.size ^ m := Nat.mul_le_mul_right _ hge
          linarith
        rw [hsucc] at heq
        refine ⟨hsucc, by linarith, by linarith⟩

/-! ### Small-length `FO^0` sentences on `discreteSig` -/

/-- `discreteSig` always has standard `<` at relation index `1`. -/
theorem hasStdOrder_discreteRStructure (w : List Bool) :
    HasStdOrder (σ := discreteSig) ⟨1, by decide⟩ rfl (DiscreteRStructure w) :=
  fun _ _ => Iff.rfl

/-- `FO^0` sentence asserting `w = []` (`|A| = 0`). -/
@[expose] def foIsEmpty : FO0Formula discreteSig 0 :=
  .not (.existsVar .top)

/-- `FO^0` sentence asserting `w = [false]`. -/
@[expose] def foIsSingle0 : FO0Formula discreteSig 0 :=
  .and (.existsVar (.forallVar (.idxEq (.var 1) (.var 0))))
    (.forallVar (.not (.rel ⟨0, by decide⟩ fun _ => .var 0)))

/-- `FO^0` sentence asserting `w = [true]`. -/
@[expose] def foIsSingle1 : FO0Formula discreteSig 0 :=
  .and (.existsVar (.forallVar (.idxEq (.var 1) (.var 0))))
    (.forallVar (.rel ⟨0, by decide⟩ fun _ => .var 0))

/-- `FO^0` sentence asserting `|w| ≥ 2`. -/
@[expose] def foHasTwo : FO0Formula discreteSig 0 :=
  .existsVar (.existsVar (foLt ⟨1, by decide⟩ rfl (.var 0) (.var 1)))

theorem evalFO0_foIsEmpty (w : List Bool) :
    foIsEmpty.eval (DiscreteRStructure w) Fin.elim0 ↔ w = [] := by
  simp only [foIsEmpty, FO0Formula.eval, FO0Formula.eval_top, DiscreteRStructure]
  cases w with
  | nil => simp
  | cons b t =>
    simp only [List.length_cons, reduceCtorEq, iff_false, not_not]
    exact ⟨⟨0, Nat.zero_lt_succ _⟩, trivial⟩

theorem evalFO0_foIsSingle0 (w : List Bool) :
    foIsSingle0.eval (DiscreteRStructure w) Fin.elim0 ↔ w = [false] := by
  simp only [foIsSingle0, FO0Formula.eval, FO0IdxTerm.eval, DiscreteRStructure]
  cases w with
  | nil => simp
  | cons b t =>
    cases t with
    | nil =>
      cases b
      · simp only [List.length_singleton, iff_true]
        refine ⟨⟨0, fun a => by fin_cases a; rfl⟩, fun a => by fin_cases a; simp⟩
      · simp only [List.length_singleton, List.cons.injEq, Bool.true_eq_false, and_true,
          iff_false, not_and, not_forall, not_not]
        intro _; exact ⟨⟨0, by decide⟩, rfl⟩
    | cons b₂ t₂ =>
      simp only [List.length_cons, List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
      rintro ⟨a, ha⟩ _
      have h0 := ha ⟨0, by omega⟩
      have h1 := ha ⟨1, by omega⟩
      simp only [Fin.snoc] at h0 h1
      have : (⟨0, by omega⟩ : Fin (t₂.length + 2)) = ⟨1, by omega⟩ := h0.trans h1.symm
      exact absurd (congrArg Fin.val this) (by simp)

theorem evalFO0_foIsSingle1 (w : List Bool) :
    foIsSingle1.eval (DiscreteRStructure w) Fin.elim0 ↔ w = [true] := by
  simp only [foIsSingle1, FO0Formula.eval, FO0IdxTerm.eval, DiscreteRStructure]
  cases w with
  | nil => simp
  | cons b t =>
    cases t with
    | nil =>
      cases b
      · simp only [List.length_singleton, List.cons.injEq, Bool.false_eq_true, and_true,
          iff_false, not_and, not_forall]
        intro _; exact ⟨⟨0, by decide⟩, by simp⟩
      · simp only [List.length_singleton, iff_true]
        refine ⟨⟨0, fun a => by fin_cases a; rfl⟩, fun a => by fin_cases a; rfl⟩
    | cons b₂ t₂ =>
      simp only [List.length_cons, List.cons.injEq, reduceCtorEq, and_false, iff_false, not_and]
      rintro ⟨a, ha⟩ _
      have h0 := ha ⟨0, by omega⟩
      have h1 := ha ⟨1, by omega⟩
      simp only [Fin.snoc] at h0 h1
      have : (⟨0, by omega⟩ : Fin (t₂.length + 2)) = ⟨1, by omega⟩ := h0.trans h1.symm
      exact absurd (congrArg Fin.val this) (by simp)

theorem evalFO0_foHasTwo (w : List Bool) :
    foHasTwo.eval (DiscreteRStructure w) Fin.elim0 ↔ 2 ≤ w.length := by
  unfold foHasTwo
  simp only [FO0Formula.eval, evalFO0_foLt (hasStdOrder_discreteRStructure w), FO0IdxTerm.eval]
  constructor
  · rintro ⟨a, b, hlt⟩
    simp only [Fin.snoc] at hlt
    have : a.val < b.val := hlt
    have := b.isLt; simp only [DiscreteRStructure] at this; omega
  · intro hge
    refine ⟨⟨0, by rw [DiscreteRStructure_size]; omega⟩,
      ⟨1, by rw [DiscreteRStructure_size]; omega⟩, ?_⟩
    exact Nat.zero_lt_one

end Papers.arxiv_2502_00680
