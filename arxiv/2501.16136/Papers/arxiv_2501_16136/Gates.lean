module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Gates and CCZ Phase Polynomials

This module formalizes Section 2.1 (quantum gates and the Hadamard–CCZ–Toffoli identity) and
Section 2.2 (polynomial representation of CCZ circuits and CNOT basis-change optimization) of
`arXiv:2501.16136`, built directly on `Cslib.Quantum`.

## Main definitions

* `Papers.arxiv_2501_16136.zmod2Phase`: complex sign `(-1)^b` for `b : ZMod 2`.
* `Papers.arxiv_2501_16136.cczGate`: the 3-qubit Controlled-Controlled-Z gate
  `|a, b, c⟩ ↦ (-1)^(abc) |a, b, c⟩` as a `Cslib.Quantum.Gate 3`.
* `Papers.arxiv_2501_16136.PaperGate`: concrete placed gates from `{H, CNOT, CCZ, Toffoli}`
  compiling to `Cslib.Quantum.PlacedGate n`.
* `Papers.arxiv_2501_16136.CczTriple`, `Papers.arxiv_2501_16136.cczCircuit`,
  `Papers.arxiv_2501_16136.cubicPhasePoly`: third-order multilinear homogeneous polynomial over
  `ZMod 2` associated with a CCZ-only circuit.

## Main results

* `Papers.arxiv_2501_16136.hadamard_ccz_hadamard_eq_toffoli`: Equation `eq:ccz_toffoli`
  (`main.tex:137-139`), conjugating CCZ by Hadamard on the target qubit yields Toffoli.
* `Papers.arxiv_2501_16136.eval_cczCircuit_ket`: Section 2.2 (`main.tex:166-172`), every CCZ-only
  circuit acts diagonally as `|x⟩ ↦ (-1)^(cubicPhasePoly ts x) |x⟩`.
* `Papers.arxiv_2501_16136.fourQubit_ccz_opt_example`: Section 2.2 (`main.tex:176-191`),
  CNOT basis-change reduction of `x₁ x₃ x₄ ⊕ x₂ x₃ x₄ = (x₁ ⊕ x₂) x₃ x₄` from 2 CCZs to 1 CCZ.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Finset

/-! ### Phase sign helper over `ZMod 2` -/

/-- Phase factor `(-1 : ℂ)` when `b = 1` and `1` when `b = 0` for `b : ZMod 2`. -/
def zmod2Phase (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else -1

@[simp]
theorem zmod2Phase_zero : zmod2Phase 0 = 1 := by
  simp [zmod2Phase]

@[simp]
theorem zmod2Phase_one : zmod2Phase 1 = -1 := by
  simp [zmod2Phase]

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : bitEquiv.symm (bitEquiv a) = a := bitEquiv.symm_apply_apply a
  cases hb : bitEquiv a
  · rw [hb, bitEquiv_symm_false] at h; exact Or.inl h.symm
  · rw [hb, bitEquiv_symm_true] at h; exact Or.inr h.symm

theorem zmod2Phase_add (a b : ZMod 2) :
    zmod2Phase (a + b) = zmod2Phase a * zmod2Phase b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h11]

theorem zmod2Phase_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Phase (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Phase_add, ih]

theorem zmod2Phase_bool (b : Bool) :
    zmod2Phase (bitEquiv.symm b) = if b then -1 else 1 := by
  cases b <;> simp [zmod2Phase, bitEquiv_symm_false, bitEquiv_symm_true]

theorem zmod2Phase_mul_self (a : ZMod 2) : zmod2Phase a * zmod2Phase a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-! ### Wire embeddings of small arities -/

/-- Embedding of a single wire `t : Fin n` as `Fin 1 ↪ Fin n`. -/
def wireEmb1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ t, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Embedding of two distinct wires `c, t : Fin n` as `Fin 2 ↪ Fin n`. -/
def wireEmb2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Embedding of three distinct wires `a, b, c : Fin n` as `Fin 3 ↪ Fin n`. -/
def wireEmb3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem wireEmb1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wireEmb1 t i = t := by
  rfl

@[simp]
theorem wireEmb2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wireEmb2 c t h 0 = c := by
  rfl

@[simp]
theorem wireEmb2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wireEmb2 c t h 1 = t := by
  rfl

@[simp]
theorem wireEmb3_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireEmb3 a b c hab hac hbc 0 = a := by
  rfl

@[simp]
theorem wireEmb3_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireEmb3 a b c hab hac hbc 1 = b := by
  rfl

@[simp]
theorem wireEmb3_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireEmb3 a b c hab hac hbc 2 = c := by
  rfl

/-! ### The Controlled-Controlled-Z (CCZ) gate and Section 2.1 identities -/

/-- The 3-qubit Controlled-Controlled-Z (CCZ) gate `|a, b, c⟩ ↦ (-1)^(abc) |a, b, c⟩`. -/
noncomputable def cczGate : Gate 3 :=
  ⟨Matrix.diagonal (fun x : Fin 3 → Bool ↦ if x 0 && x 1 && x 2 then (-1 : ℂ) else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one with x
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [h0, h1, h2]⟩

theorem cczGate_apply (y x : Fin 3 → Bool) :
    (cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) else 0 := by
  by_cases h : y = x
  · subst h
    simp [cczGate, Matrix.diagonal]
  · simp [cczGate, Matrix.diagonal, h]

theorem cczGate_mul_self : cczGate * cczGate = 1 := by
  apply Subtype.ext
  change cczGate.1 * cczGate.1 = 1
  ext y x
  change (Matrix.diagonal (fun z : Fin 3 → Bool ↦ if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) *
    Matrix.diagonal (fun z : Fin 3 → Bool ↦ if z 0 && z 1 && z 2 then (-1 : ℂ) else 1)) y x =
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
  rw [diagonal_mul_diagonal]
  by_cases h : y = x
  · subst h
    cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp [Matrix.diagonal, h0, h1, h2]
  · simp [Matrix.diagonal, h]

theorem cnot_mul_self : Gate.cnot * Gate.cnot = 1 := by
  apply Subtype.ext
  change Gate.cnot.1 * Gate.cnot.1 = 1
  ext y x
  rw [Matrix.mul_apply]
  simp only [Gate.cnot_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
      ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) = x := by
    funext i
    fin_cases i <;> simp [Function.update]
  rw [hinv]

theorem toffoli_apply (y x : Fin 3 → Bool) :
    (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
  unfold Gate.toffoli Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  rfl

theorem toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 := by
  apply Subtype.ext
  change Gate.toffoli.1 * Gate.toffoli.1 = 1
  ext y x
  rw [Matrix.mul_apply]
  simp only [toffoli_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hinv : Function.update (Function.update x 2 (x 2 ^^ (x 0 && x 1))) 2
      ((Function.update x 2 (x 2 ^^ (x 0 && x 1))) 2 ^^
        ((Function.update x 2 (x 2 ^^ (x 0 && x 1))) 0 &&
          (Function.update x 2 (x 2 ^^ (x 0 && x 1))) 1)) = x := by
    funext i
    fin_cases i <;> simp [Function.update]
  rw [hinv]

/-! ### Elementary gate set `{H, CNOT, CCZ, Toffoli}` -/

/-- The four elementary quantum gates used in `arXiv:2501.16136` Section 2.1, placed on distinct
wires of an `n`-qubit register. -/
inductive PaperGate (n : ℕ) where
  /-- Single-qubit Hadamard gate on wire `t`. -/
  | hadamard (t : Fin n)
  /-- Two-qubit CNOT gate with control `c` and target `t`. -/
  | cnot (c t : Fin n) (h : c ≠ t)
  /-- Three-qubit CCZ gate on pairwise distinct wires `a, b, c`. -/
  | ccz (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  /-- Three-qubit Toffoli gate with controls `a, b` and target `c`. -/
  | toffoli (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  deriving DecidableEq

namespace PaperGate

/-- Compile a `PaperGate n` to a `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate {n : ℕ} : PaperGate n → PlacedGate n
  | .hadamard t => PlacedGate.mk 1 Gate.hadamard (wireEmb1 t)
  | .cnot c t h => PlacedGate.mk 2 Gate.cnot (wireEmb2 c t h)
  | .ccz a b c hab hac hbc => PlacedGate.mk 3 cczGate (wireEmb3 a b c hab hac hbc)
  | .toffoli a b c hab hac hbc => PlacedGate.mk 3 Gate.toffoli (wireEmb3 a b c hab hac hbc)

/-- Finite set of qubit wires acted upon by a `PaperGate n`. -/
def wires {n : ℕ} : PaperGate n → Finset (Fin n)
  | .hadamard t => {t}
  | .cnot c t _ => {c, t}
  | .ccz a b c _ _ _ => {a, b, c}
  | .toffoli a b c _ _ _ => {a, b, c}

/-- Remap a `PaperGate m` into an `N`-qubit register along an injection `e : Fin m ↪ Fin N`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) : PaperGate m → PaperGate N
  | .hadamard t => .hadamard (e t)
  | .cnot c t h => .cnot (e c) (e t) (e.injective.ne h)
  | .ccz a b c hab hac hbc =>
      .ccz (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  | .toffoli a b c hab hac hbc =>
      .toffoli (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)

/-- Indicator for whether a gate is a CNOT gate. -/
def isCnot {n : ℕ} : PaperGate n → Bool
  | .cnot _ _ _ => true
  | _ => false

/-- Indicator for whether a gate is a CCZ gate. -/
def isCcz {n : ℕ} : PaperGate n → Bool
  | .ccz _ _ _ _ _ _ => true
  | _ => false

/-- Indicator for whether a gate is a Toffoli gate. -/
def isToffoli {n : ℕ} : PaperGate n → Bool
  | .toffoli _ _ _ _ _ _ => true
  | _ => false

/-- Indicator for whether a gate is a Hadamard gate. -/
def isHadamard {n : ℕ} : PaperGate n → Bool
  | .hadamard _ => true
  | _ => false

@[simp]
theorem wires_hadamard {n : ℕ} (t : Fin n) : (PaperGate.hadamard t).wires = {t} := by rfl

@[simp]
theorem wires_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) : (PaperGate.cnot c t h).wires = {c, t} := by
  rfl

@[simp]
theorem wires_ccz {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.ccz a b c hab hac hbc).wires = {a, b, c} := by rfl

@[simp]
theorem wires_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.toffoli a b c hab hac hbc).wires = {a, b, c} := by rfl

@[simp]
theorem isCnot_hadamard {n : ℕ} (t : Fin n) : (PaperGate.hadamard t).isCnot = false := by rfl

@[simp]
theorem isCnot_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (PaperGate.cnot c t h).isCnot = true := by rfl

@[simp]
theorem isCnot_ccz {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.ccz a b c hab hac hbc).isCnot = false := by rfl

@[simp]
theorem isCnot_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.toffoli a b c hab hac hbc).isCnot = false := by rfl

@[simp]
theorem isCcz_hadamard {n : ℕ} (t : Fin n) : (PaperGate.hadamard t).isCcz = false := by rfl

@[simp]
theorem isCcz_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (PaperGate.cnot c t h).isCcz = false := by rfl

@[simp]
theorem isCcz_ccz {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.ccz a b c hab hac hbc).isCcz = true := by rfl

@[simp]
theorem isCcz_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.toffoli a b c hab hac hbc).isCcz = false := by rfl

@[simp]
theorem isToffoli_hadamard {n : ℕ} (t : Fin n) : (PaperGate.hadamard t).isToffoli = false := by rfl

@[simp]
theorem isToffoli_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (PaperGate.cnot c t h).isToffoli = false := by rfl

@[simp]
theorem isToffoli_ccz {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.ccz a b c hab hac hbc).isToffoli = false := by rfl

@[simp]
theorem isToffoli_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.toffoli a b c hab hac hbc).isToffoli = true := by rfl

@[simp]
theorem isHadamard_hadamard {n : ℕ} (t : Fin n) :
    (PaperGate.hadamard t).isHadamard = true := by rfl

@[simp]
theorem isHadamard_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (PaperGate.cnot c t h).isHadamard = false := by rfl

@[simp]
theorem isHadamard_ccz {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.ccz a b c hab hac hbc).isHadamard = false := by rfl

@[simp]
theorem isHadamard_toffoli {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (PaperGate.toffoli a b c hab hac hbc).isHadamard = false := by rfl

@[simp]
theorem isCnot_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).isCnot = g.isCnot := by
  cases g <;> rfl

@[simp]
theorem isCcz_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).isCcz = g.isCcz := by
  cases g <;> rfl

@[simp]
theorem isToffoli_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).isToffoli = g.isToffoli := by
  cases g <;> rfl

@[simp]
theorem isHadamard_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).isHadamard = g.isHadamard := by
  cases g <;> rfl

theorem mem_wires_iff {n : ℕ} (g : PaperGate n) (j : Fin n) :
    j ∈ g.wires ↔ ∃ i, g.toPlacedGate.wires i = j := by
  cases g with
  | hadamard t =>
    simp only [wires, Finset.mem_singleton, toPlacedGate]
    constructor
    · rintro rfl; exact ⟨0, wireEmb1_apply j 0⟩
    · rintro ⟨i, rfl⟩; exact (wireEmb1_apply t i).symm
  | cnot c t h =>
    simp only [wires, Finset.mem_insert, Finset.mem_singleton, toPlacedGate]
    constructor
    · intro hj
      rcases hj with rfl | rfl
      · exact ⟨0, wireEmb2_zero j t h⟩
      · exact ⟨1, wireEmb2_one c j h⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (wireEmb2_zero c t h)
      · exact Or.inr (wireEmb2_one c t h)
  | ccz a b c hab hac hbc =>
    simp only [wires, Finset.mem_insert, Finset.mem_singleton, toPlacedGate]
    constructor
    · intro hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨0, wireEmb3_zero j b c hab hac hbc⟩
      · exact ⟨1, wireEmb3_one a j c hab hac hbc⟩
      · exact ⟨2, wireEmb3_two a b j hab hac hbc⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (wireEmb3_zero a b c hab hac hbc)
      · exact Or.inr (Or.inl (wireEmb3_one a b c hab hac hbc))
      · exact Or.inr (Or.inr (wireEmb3_two a b c hab hac hbc))
  | toffoli a b c hab hac hbc =>
    simp only [wires, Finset.mem_insert, Finset.mem_singleton, toPlacedGate]
    constructor
    · intro hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨0, wireEmb3_zero j b c hab hac hbc⟩
      · exact ⟨1, wireEmb3_one a j c hab hac hbc⟩
      · exact ⟨2, wireEmb3_two a b j hab hac hbc⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (wireEmb3_zero a b c hab hac hbc)
      · exact Or.inr (Or.inl (wireEmb3_one a b c hab hac hbc))
      · exact Or.inr (Or.inr (wireEmb3_two a b c hab hac hbc))

@[simp]
theorem wires_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).wires = g.wires.map e := by
  cases g <;> simp [mapWires, wires]

theorem toPlacedGate_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (g : PaperGate m) :
    (g.mapWires e).toPlacedGate = g.toPlacedGate.mapWires e := by
  cases g with
  | hadamard t =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    rfl
  | cnot c t h =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    congr 1
    ext i
    fin_cases i <;> rfl
  | ccz a b c hab hac hbc =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    congr 1
    ext i
    fin_cases i <;> rfl
  | toffoli a b c hab hac hbc =>
    simp only [mapWires, toPlacedGate, PlacedGate.mapWires]
    congr 1
    ext i
    fin_cases i <;> rfl

theorem matrix_mul_self {n : ℕ} (g : PaperGate n) :
    g.toPlacedGate.matrix * g.toPlacedGate.matrix = 1 := by
  cases g with
  | hadamard t =>
    rw [toPlacedGate, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one]
  | cnot c t h =>
    rw [toPlacedGate, PlacedGate.matrix, ← map_mul, cnot_mul_self, map_one]
  | ccz a b c hab hac hbc =>
    rw [toPlacedGate, PlacedGate.matrix, ← map_mul, cczGate_mul_self, map_one]
  | toffoli a b c hab hac hbc =>
    rw [toPlacedGate, PlacedGate.matrix, ← map_mul, toffoli_mul_self, map_one]

theorem eval_eval {n : ℕ} (g : PaperGate n) (ψ : Qubits n) :
    g.toPlacedGate.eval (g.toPlacedGate.eval ψ) = ψ := by
  rw [PlacedGate.eval, ← unitaryEquiv_mul, g.matrix_mul_self, unitaryEquiv_one]

/-- Action of a placed CNOT gate on a computational basis state (Section 2.1 Eq. 1). -/
theorem eval_cnot_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (PaperGate.cnot c t h).toPlacedGate.eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ i, wireEmb2 c t h i = j) → y j = x j then
    (Gate.cnot : Matrix _ _ ℂ) (y ∘ wireEmb2 c t h) (x ∘ wireEmb2 c t h) else 0) = _
  rw [Gate.cnot_apply]
  by_cases hy : y = Function.update x t (x t ^^ x c)
  · subst hy
    have hall : ∀ j, (¬∃ i, wireEmb2 c t h i = j) →
        Function.update x t (x t ^^ x c) j = x j := by
      intro j hj
      have hjt : j ≠ t := fun h' ↦ hj ⟨1, by rw [wireEmb2_one, h']⟩
      exact Function.update_of_ne hjt _ x
    have hcomp : Function.update x t (x t ^^ x c) ∘ wireEmb2 c t h =
        Function.update (x ∘ wireEmb2 c t h) 1
          ((x ∘ wireEmb2 c t h) 1 ^^ (x ∘ wireEmb2 c t h) 0) := by
      funext i
      fin_cases i
      · change Function.update x t (x t ^^ x c) (wireEmb2 c t h 0) =
          Function.update (x ∘ wireEmb2 c t h) 1
            ((x ∘ wireEmb2 c t h) 1 ^^ (x ∘ wireEmb2 c t h) 0) 0
        rw [wireEmb2_zero, Function.update_of_ne h,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rfl
      · change Function.update x t (x t ^^ x c) (wireEmb2 c t h 1) =
          Function.update (x ∘ wireEmb2 c t h) 1
            ((x ∘ wireEmb2 c t h) 1 ^^ (x ∘ wireEmb2 c t h) 0) 1
        simp only [Function.comp_apply, wireEmb2_one, wireEmb2_zero, Function.update_self]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hall h')]
    simp only [hcomp, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hy
      funext j
      by_cases hjc : j = c
      · subst hjc
        have h0 := congr_fun h2 0
        simp only [Function.comp_apply, wireEmb2_zero,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        rw [Function.update_of_ne h]
        exact h0
      · by_cases hjt : j = t
        · subst hjt
          have h1' := congr_fun h2 1
          simp only [Function.comp_apply, wireEmb2_one, wireEmb2_zero,
            Function.update_self] at h1'
          rw [Function.update_self]
          exact h1'
        · rw [Function.update_of_ne hjt]
          apply h1
          rintro ⟨i, rfl⟩
          fin_cases i
          · exact hjc (wireEmb2_zero c t h)
          · exact hjt (wireEmb2_one c t h)
    · rfl
    · rfl

/-- Action of a placed Toffoli gate on a computational basis state (Section 2.1 Eq. 2). -/
theorem eval_toffoli_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    (PaperGate.toffoli a b c hab hac hbc).toPlacedGate.eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ i, wireEmb3 a b c hab hac hbc i = j) → y j = x j then
    (Gate.toffoli : Matrix _ _ ℂ) (y ∘ wireEmb3 a b c hab hac hbc)
      (x ∘ wireEmb3 a b c hab hac hbc) else 0) = _
  rw [toffoli_apply]
  by_cases hy : y = Function.update x c (x c ^^ (x a && x b))
  · subst hy
    have hall : ∀ j, (¬∃ i, wireEmb3 a b c hab hac hbc i = j) →
        Function.update x c (x c ^^ (x a && x b)) j = x j := by
      intro j hj
      have hjc : j ≠ c := fun h' ↦ hj ⟨2, by rw [wireEmb3_two, h']⟩
      exact Function.update_of_ne hjc _ x
    have hcomp : Function.update x c (x c ^^ (x a && x b)) ∘ wireEmb3 a b c hab hac hbc =
        Function.update (x ∘ wireEmb3 a b c hab hac hbc) 2
          ((x ∘ wireEmb3 a b c hab hac hbc) 2 ^^
            ((x ∘ wireEmb3 a b c hab hac hbc) 0 && (x ∘ wireEmb3 a b c hab hac hbc) 1)) := by
      funext i
      fin_cases i
      · change Function.update x c (x c ^^ (x a && x b)) (wireEmb3 a b c hab hac hbc 0) =
          Function.update (x ∘ wireEmb3 a b c hab hac hbc) 2 _ 0
        rw [wireEmb3_zero, Function.update_of_ne hac,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        rfl
      · change Function.update x c (x c ^^ (x a && x b)) (wireEmb3 a b c hab hac hbc 1) =
          Function.update (x ∘ wireEmb3 a b c hab hac hbc) 2 _ 1
        rw [wireEmb3_one, Function.update_of_ne hbc,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        rfl
      · change Function.update x c (x c ^^ (x a && x b)) (wireEmb3 a b c hab hac hbc 2) =
          Function.update (x ∘ wireEmb3 a b c hab hac hbc) 2 _ 2
        simp only [Function.comp_apply, wireEmb3_two, wireEmb3_zero, wireEmb3_one,
          Function.update_self]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hall h')]
    simp only [hcomp, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hy
      funext j
      by_cases hja : j = a
      · subst hja
        have h0 := congr_fun h2 0
        simp only [Function.comp_apply, wireEmb3_zero,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] at h0
        rw [Function.update_of_ne hac]
        exact h0
      · by_cases hjb : j = b
        · subst hjb
          have h1' := congr_fun h2 1
          simp only [Function.comp_apply, wireEmb3_one,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at h1'
          rw [Function.update_of_ne hbc]
          exact h1'
        · by_cases hjc : j = c
          · subst hjc
            have h2' := congr_fun h2 2
            simp only [Function.comp_apply, wireEmb3_two, wireEmb3_zero, wireEmb3_one,
              Function.update_self] at h2'
            rw [Function.update_self]
            exact h2'
          · rw [Function.update_of_ne hjc]
            apply h1
            rintro ⟨i, rfl⟩
            fin_cases i
            · exact hja (wireEmb3_zero a b c hab hac hbc)
            · exact hjb (wireEmb3_one a b c hab hac hbc)
            · exact hjc (wireEmb3_two a b c hab hac hbc)
    · rfl
    · rfl

/-- Action of a placed CCZ gate on a computational basis state (Section 2.1 Eq. 3). -/
theorem eval_ccz_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n → Bool) :
    (PaperGate.ccz a b c hab hac hbc).toPlacedGate.eval (ket x) =
      (if x a && x b && x c then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  change (if ∀ j, (¬∃ i, wireEmb3 a b c hab hac hbc i = j) → y j = x j then
    (cczGate : Matrix _ _ ℂ) (y ∘ wireEmb3 a b c hab hac hbc)
      (x ∘ wireEmb3 a b c hab hac hbc) else 0) = _
  rw [cczGate_apply]
  by_cases hy : y = x
  · subst hy
    simp [wireEmb3_zero, wireEmb3_one, wireEmb3_two]
  · simp only [hy, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ j, (¬∃ i, wireEmb3 a b c hab hac hbc i = j) → y j = x j
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h')]
      have hne : y ∘ wireEmb3 a b c hab hac hbc ≠ x ∘ wireEmb3 a b c hab hac hbc := by
        intro h2
        apply hy
        funext j
        by_cases hja : j = a
        · subst hja
          simpa [wireEmb3_zero] using congr_fun h2 0
        · by_cases hjb : j = b
          · subst hjb
            simpa [wireEmb3_one] using congr_fun h2 1
          · by_cases hjc : j = c
            · subst hjc
              simpa [wireEmb3_two] using congr_fun h2 2
            · apply h1
              rintro ⟨i, rfl⟩
              fin_cases i
              · exact hja (wireEmb3_zero a b c hab hac hbc)
              · exact hjb (wireEmb3_one a b c hab hac hbc)
              · exact hjc (wireEmb3_two a b c hab hac hbc)
      simp only [hne, ↓reduceIte]
    · exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)

/-- Action of a placed Hadamard gate on a computational basis state (Section 2.1 Eq. 4). -/
theorem eval_hadamard_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (PaperGate.hadamard t).toPlacedGate.eval (ket x) =
      ∑ u : Bool,
        (((if u && x t then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x t u)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i, wireEmb1 t i = j) → y j = x j then
    (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wireEmb1 t) (x ∘ wireEmb1 t) else 0) = _
  rw [Gate.hadamard_apply]
  have hsum : (∑ u : Bool,
      (((if u && x t then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x t u))).ofLp y =
      ∑ u : Bool,
        ((if u && x t then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (if y = Function.update x t u then 1 else 0) := by
    rw [Fintype.sum_bool, Fintype.sum_bool, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
  rw [hsum]
  by_cases hoff : ∀ j, j ≠ t → y j = x j
  · have h1 : ∀ j, (¬∃ i, wireEmb1 t i = j) → y j = x j := by
      intro j hj
      exact hoff j (fun hjt ↦ hj ⟨0, hjt.symm⟩)
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h')]
    have hy : y = Function.update x t (y t) := by
      funext j
      by_cases hj : j = t
      · subst hj; simp
      · rw [Function.update_of_ne hj, hoff j hj]
    have huniq : ∀ u : Bool, (y = Function.update x t u) ↔ u = y t := by
      intro u
      constructor
      · intro hu
        have := congr_fun hu t
        simpa using this.symm
      · rintro rfl
        exact hy
    simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  · have h1 : ¬ ∀ j, (¬∃ i, wireEmb1 t i = j) → y j = x j := by
      intro hall
      apply hoff
      intro j hj
      exact hall j (by rintro ⟨i, rfl⟩; exact hj (wireEmb1_apply t i))
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]
    symm
    apply Finset.sum_eq_zero
    intro u _
    have hne : y ≠ Function.update x t u := by
      intro hy
      apply hoff
      intro j hj
      rw [hy, Function.update_of_ne hj]
    simp [hne]

/-- Two `PaperGate`s acting on disjoint wire sets have commuting unitaries. -/
theorem matrix_comm_of_disjoint {n : ℕ} {g₁ g₂ : PaperGate n}
    (hdisj : Disjoint g₁.wires g₂.wires) :
    g₁.toPlacedGate.matrix * g₂.toPlacedGate.matrix =
      g₂.toPlacedGate.matrix * g₁.toPlacedGate.matrix := by
  apply Subtype.ext
  change g₁.toPlacedGate.matrix.1 * g₂.toPlacedGate.matrix.1 =
    g₂.toPlacedGate.matrix.1 * g₁.toPlacedGate.matrix.1
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hdisj' : ∀ j, j ∈ g₁.wires → j ∉ g₂.wires := fun j hj ↦
    Finset.disjoint_left.mp hdisj hj
  let z12 : Fin n → Bool := fun j ↦ if j ∈ g₁.wires then x j else y j
  let z21 : Fin n → Bool := fun j ↦ if j ∈ g₂.wires then x j else y j
  by_cases hboth : ∀ j, j ∉ g₁.wires → j ∉ g₂.wires → y j = x j
  · have hsum1 : ∑ z : Fin n → Bool,
        (g₁.toPlacedGate.matrix : Matrix _ _ ℂ) y z *
          (g₂.toPlacedGate.matrix : Matrix _ _ ℂ) z x =
        (g₁.toPlacedGate.gate : Matrix _ _ ℂ) (y ∘ g₁.toPlacedGate.wires)
            (x ∘ g₁.toPlacedGate.wires) *
          (g₂.toPlacedGate.gate : Matrix _ _ ℂ) (y ∘ g₂.toPlacedGate.wires)
            (x ∘ g₂.toPlacedGate.wires) := by
      rw [Finset.sum_eq_single z12]
      · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        have ha : ∀ j, (¬∃ i, g₁.toPlacedGate.wires i = j) → y j = z12 j := by
          intro j hj
          have hjm : j ∉ g₁.wires := by rwa [mem_wires_iff]
          simp [z12, hjm]
        have hb : ∀ j, (¬∃ i, g₂.toPlacedGate.wires i = j) → z12 j = x j := by
          intro j hj
          have hjm : j ∉ g₂.wires := by rwa [mem_wires_iff]
          by_cases hjm1 : j ∈ g₁.wires
          · simp [z12, hjm1]
          · simp [z12, hjm1, hboth j hjm1 hjm]
        have hc1 : z12 ∘ g₁.toPlacedGate.wires = x ∘ g₁.toPlacedGate.wires := by
          funext i
          have hi : g₁.toPlacedGate.wires i ∈ g₁.wires := (mem_wires_iff g₁ _).mpr ⟨i, rfl⟩
          simp [z12, hi]
        have hc2 : z12 ∘ g₂.toPlacedGate.wires = y ∘ g₂.toPlacedGate.wires := by
          funext i
          have hi2 : g₂.toPlacedGate.wires i ∈ g₂.wires := (mem_wires_iff g₂ _).mpr ⟨i, rfl⟩
          have hi1 : g₂.toPlacedGate.wires i ∉ g₁.wires := Finset.disjoint_right.mp hdisj hi2
          simp [z12, hi1]
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ha h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd hb h'), hc1, hc2]
      · intro z _ hzne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        split_ifs with ha hb
        · exfalso
          apply hzne
          funext j
          by_cases hj1 : j ∈ g₁.wires
          · have hj2 : ¬∃ i, g₂.toPlacedGate.wires i = j := by
              rw [← mem_wires_iff]
              exact hdisj' j hj1
            simp [z12, hj1, hb j hj2]
          · have hj1' : ¬∃ i, g₁.toPlacedGate.wires i = j := by rwa [← mem_wires_iff]
            simp [z12, hj1, (ha j hj1').symm]
        · ring
        · ring
        · ring
      · intro h; exact absurd (Finset.mem_univ z12) h
    have hsum2 : ∑ z : Fin n → Bool,
        (g₂.toPlacedGate.matrix : Matrix _ _ ℂ) y z *
          (g₁.toPlacedGate.matrix : Matrix _ _ ℂ) z x =
        (g₂.toPlacedGate.gate : Matrix _ _ ℂ) (y ∘ g₂.toPlacedGate.wires)
            (x ∘ g₂.toPlacedGate.wires) *
          (g₁.toPlacedGate.gate : Matrix _ _ ℂ) (y ∘ g₁.toPlacedGate.wires)
            (x ∘ g₁.toPlacedGate.wires) := by
      rw [Finset.sum_eq_single z21]
      · rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        have ha : ∀ j, (¬∃ i, g₂.toPlacedGate.wires i = j) → y j = z21 j := by
          intro j hj
          have hjm : j ∉ g₂.wires := by rwa [mem_wires_iff]
          simp [z21, hjm]
        have hb : ∀ j, (¬∃ i, g₁.toPlacedGate.wires i = j) → z21 j = x j := by
          intro j hj
          have hjm : j ∉ g₁.wires := by rwa [mem_wires_iff]
          by_cases hjm2 : j ∈ g₂.wires
          · simp [z21, hjm2]
          · simp [z21, hjm2, hboth j hjm hjm2]
        have hc2 : z21 ∘ g₂.toPlacedGate.wires = x ∘ g₂.toPlacedGate.wires := by
          funext i
          have hi : g₂.toPlacedGate.wires i ∈ g₂.wires := (mem_wires_iff g₂ _).mpr ⟨i, rfl⟩
          simp [z21, hi]
        have hc1 : z21 ∘ g₁.toPlacedGate.wires = y ∘ g₁.toPlacedGate.wires := by
          funext i
          have hi1 : g₁.toPlacedGate.wires i ∈ g₁.wires := (mem_wires_iff g₁ _).mpr ⟨i, rfl⟩
          have hi2 : g₁.toPlacedGate.wires i ∉ g₂.wires := hdisj' _ hi1
          simp [z21, hi2]
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ha h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd hb h'), hc1, hc2]
      · intro z _ hzne
        rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
        split_ifs with ha hb
        · exfalso
          apply hzne
          funext j
          by_cases hj2 : j ∈ g₂.wires
          · have hj1 : ¬∃ i, g₁.toPlacedGate.wires i = j := by
              rw [← mem_wires_iff]
              exact Finset.disjoint_right.mp hdisj hj2
            simp [z21, hj2, hb j hj1]
          · have hj2' : ¬∃ i, g₂.toPlacedGate.wires i = j := by rwa [← mem_wires_iff]
            simp [z21, hj2, (ha j hj2').symm]
        · ring
        · ring
        · ring
      · intro h; exact absurd (Finset.mem_univ z21) h
    rw [hsum1, hsum2, mul_comm]
  · push Not at hboth
    rcases hboth with ⟨j0, hj1, hj2, hjne⟩
    have hz1 : ∑ z : Fin n → Bool,
        (g₁.toPlacedGate.matrix : Matrix _ _ ℂ) y z *
          (g₂.toPlacedGate.matrix : Matrix _ _ ℂ) z x = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      split_ifs with ha hb
      · exfalso
        have h1' := ha j0 (by rwa [← mem_wires_iff])
        have h2' := hb j0 (by rwa [← mem_wires_iff])
        exact hjne (h1'.trans h2')
      · ring
      · ring
      · ring
    have hz2 : ∑ z : Fin n → Bool,
        (g₂.toPlacedGate.matrix : Matrix _ _ ℂ) y z *
          (g₁.toPlacedGate.matrix : Matrix _ _ ℂ) z x = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      split_ifs with ha hb
      · exfalso
        have h1' := ha j0 (by rwa [← mem_wires_iff])
        have h2' := hb j0 (by rwa [← mem_wires_iff])
        exact hjne (h1'.trans h2')
      · ring
      · ring
      · ring
    rw [hz1, hz2]

end PaperGate

/-! ### Section 2.1 Eq. `eq:ccz_toffoli`: Hadamard conjugation between CCZ and Toffoli -/

/-- Equation `eq:ccz_toffoli` (`main.tex:137-139`): conjugating a CCZ gate by a Hadamard gate on
its third wire produces a Toffoli gate on the same three wires. -/
theorem hadamard_ccz_hadamard_eq_toffoli {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ψ : Qubits n) :
    Circuit.eval
      [(PaperGate.hadamard c).toPlacedGate,
        (PaperGate.ccz a b c hab hac hbc).toPlacedGate,
        (PaperGate.hadamard c).toPlacedGate] ψ =
      (PaperGate.toffoli a b c hab hac hbc).toPlacedGate.eval ψ := by
  have hket : ∀ x : Fin n → Bool,
      Circuit.eval
        [(PaperGate.hadamard c).toPlacedGate,
          (PaperGate.ccz a b c hab hac hbc).toPlacedGate,
          (PaperGate.hadamard c).toPlacedGate] (ket x) =
        (PaperGate.toffoli a b c hab hac hbc).toPlacedGate.eval (ket x) := by
    intro x
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [PaperGate.eval_hadamard_ket, map_sum]
    have hmid : ∑ u : Bool,
        (PaperGate.ccz a b c hab hac hbc).toPlacedGate.eval
          (((if u && x c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update x c u)) =
        (PaperGate.hadamard c).toPlacedGate.eval
          (ket (Function.update x c (x c ^^ (x a && x b)))) := by
      rw [PaperGate.eval_hadamard_ket]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, PaperGate.eval_ccz_ket, smul_smul]
      have hua : Function.update x c u a = x a := Function.update_of_ne hac u x
      have hub : Function.update x c u b = x b := Function.update_of_ne hbc u x
      have huc : Function.update x c u c = u := Function.update_self c u x
      have hupd : Function.update (Function.update x c (x c ^^ (x a && x b))) c u =
          Function.update x c u := by
        simp [Function.update_idem]
      rw [hua, hub, huc, hupd, Function.update_self]
      congr 1
      cases u <;> cases x a <;> cases x b <;> cases x c <;> simp
    rw [hmid, PaperGate.eval_eval, PaperGate.eval_toffoli_ket]
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, hket x]

/-- Dual form of Equation `eq:ccz_toffoli`: conjugating a Toffoli gate by a Hadamard gate on its
target wire produces a CCZ gate. -/
theorem hadamard_toffoli_hadamard_eq_ccz {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ψ : Qubits n) :
    Circuit.eval
      [(PaperGate.hadamard c).toPlacedGate,
        (PaperGate.toffoli a b c hab hac hbc).toPlacedGate,
        (PaperGate.hadamard c).toPlacedGate] ψ =
      (PaperGate.ccz a b c hab hac hbc).toPlacedGate.eval ψ := by
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [← hadamard_ccz_hadamard_eq_toffoli a b c hab hac hbc]
  simp only [Circuit.eval_cons, Circuit.eval_nil, PaperGate.eval_eval]

/-! ### Section 2.2: Polynomial representation of CCZ circuits and CNOT optimization -/

/-- A triple of pairwise distinct qubit indices representing one CCZ gate. -/
@[ext]
structure CczTriple (n : ℕ) where
  /-- First qubit index. -/
  i : Fin n
  /-- Second qubit index. -/
  j : Fin n
  /-- Third qubit index. -/
  k : Fin n
  /-- Distinctness of first and second wires. -/
  hij : i ≠ j
  /-- Distinctness of first and third wires. -/
  hik : i ≠ k
  /-- Distinctness of second and third wires. -/
  hjk : j ≠ k

/-- Convert a `CczTriple n` to its placed `PaperGate n`. -/
def CczTriple.toPaperGate {n : ℕ} (t : CczTriple n) : PaperGate n :=
  .ccz t.i t.j t.k t.hij t.hik t.hjk

/-- Convert a list of CCZ triples into a `Cslib.Quantum.Circuit n`. -/
noncomputable def cczCircuit {n : ℕ} (ts : List (CczTriple n)) : Circuit n :=
  ts.map (fun t ↦ t.toPaperGate.toPlacedGate)

/-- Third-order multilinear homogeneous polynomial over `ZMod 2` defined by a list of CCZ gates
(Section 2.2 Eqs. 6–7, `main.tex:166-172`). -/
def cubicPhasePoly {n : ℕ} (ts : List (CczTriple n)) (x : Fin n → Bool) : ZMod 2 :=
  (ts.map fun t ↦ bitEquiv.symm (x t.i) * bitEquiv.symm (x t.j) * bitEquiv.symm (x t.k)).sum

/-- Section 2.2 (`main.tex:166-172`): a circuit composed solely of CCZ gates acts diagonally on
every computational basis state `|x⟩` as `(-1)^(cubicPhasePoly ts x) |x⟩`. -/
theorem eval_cczCircuit_ket {n : ℕ} (ts : List (CczTriple n)) (x : Fin n → Bool) :
    Circuit.eval (cczCircuit ts) (ket x) = zmod2Phase (cubicPhasePoly ts x) • ket x := by
  induction ts with
  | nil =>
    simp [cczCircuit, cubicPhasePoly]
  | cons t ts ih =>
    have hc : cczCircuit (t :: ts) = t.toPaperGate.toPlacedGate :: cczCircuit ts := rfl
    have hp : cubicPhasePoly (t :: ts) x =
        bitEquiv.symm (x t.i) * bitEquiv.symm (x t.j) * bitEquiv.symm (x t.k) +
          cubicPhasePoly ts x := rfl
    rw [hc, Circuit.eval_cons, hp, CczTriple.toPaperGate, PaperGate.eval_ccz_ket, map_smul, ih,
      smul_smul, zmod2Phase_add]
    congr 1
    congr 1
    cases x t.i <;> cases x t.j <;> cases x t.k <;>
      simp [zmod2Phase, bitEquiv_symm_false, bitEquiv_symm_true]

/-- Section 2.2 CNOT basis-change example (`main.tex:176-191`): the 4-qubit cubic phase
`x₀ x₂ x₃ ⊕ x₁ x₂ x₃ = (x₀ ⊕ x₁) x₂ x₃` implemented with 2 CCZ gates has the exact same unitary
action as the optimized circuit using 1 CCZ gate conjugated by 2 CNOT gates. -/
theorem fourQubit_ccz_opt_example (ψ : Qubits 4) :
    Circuit.eval
      [(PaperGate.ccz 0 2 3 (by decide) (by decide) (by decide)).toPlacedGate,
        (PaperGate.ccz 1 2 3 (by decide) (by decide) (by decide)).toPlacedGate] ψ =
    Circuit.eval
      [(PaperGate.cnot 1 0 (by decide)).toPlacedGate,
        (PaperGate.ccz 0 2 3 (by decide) (by decide) (by decide)).toPlacedGate,
        (PaperGate.cnot 1 0 (by decide)).toPlacedGate] ψ := by
  have hket : ∀ x : Fin 4 → Bool,
      Circuit.eval
        [(PaperGate.ccz 0 2 3 (by decide) (by decide) (by decide)).toPlacedGate,
          (PaperGate.ccz 1 2 3 (by decide) (by decide) (by decide)).toPlacedGate] (ket x) =
      Circuit.eval
        [(PaperGate.cnot 1 0 (by decide)).toPlacedGate,
          (PaperGate.ccz 0 2 3 (by decide) (by decide) (by decide)).toPlacedGate,
          (PaperGate.cnot 1 0 (by decide)).toPlacedGate] (ket x) := by
    intro x
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [PaperGate.eval_ccz_ket, map_smul, PaperGate.eval_ccz_ket, smul_smul]
    rw [PaperGate.eval_cnot_ket, PaperGate.eval_ccz_ket, map_smul, PaperGate.eval_cnot_ket]
    have hinv : Function.update (Function.update x 0 (x 0 ^^ x 1)) 0
        (Function.update x 0 (x 0 ^^ x 1) 0 ^^ Function.update x 0 (x 0 ^^ x 1) 1) = x := by
      funext i
      fin_cases i <;> simp [Function.update]
    rw [hinv]
    congr 1
    simp only [Function.update, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, hket x]

end Papers.arxiv_2501_16136
