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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith

/-!
# Blum–Shub–Smale Machines Over `ℝ` and `ℚ`, and Oracle Classes

This module formalizes the Blum–Shub–Smale (BSS) machine model over `ℝ` (with arbitrary real
constants for full `P_R`/`NP_R`, and rational machine constants only for `P_R^0`/`NP_R^0`),
together with Definitions 2 and 3 of Meer and Wurm (`arXiv:2502.00680`):

* `BSSMachine K`: finite-program BSS machine with constants in `K`, supporting exact arithmetic
  (`+`, `-`, `*`, `/` with division by zero rejecting), `0 ≤ x` branching, tape load/store and
  head movement, read-only witness access (`loadWitness`), and an oracle query buffer
  (`queryClear`, `queryPush`, `queryOracle`). Because every machine has finite code, it accesses
  only finitely many registers `0 .. M.maxReg`.
* `RationalBSSMachine` (`K = ℚ`) and `RealBSSMachine` (`K = ℝ`), together with
  `countable_rationalBSSMachine` (used in Proposition 1 and Theorem 6).
* **Definition 2**: Boolean parts `BP_PR0` (`BP(P_R^0)`) and `BP_NPR0` (`BP(NP_R^0)`).
* **Definition 3**: Oracle classes `PRWithOracle A`, `NPRWithOracle A`, and
  `ExistsRWithOracle A` (`∃ℝ^A`).

## Main definitions

* `Papers.arxiv_2502_00680.BSSInstr`, `Papers.arxiv_2502_00680.BSSMachine`
* `Papers.arxiv_2502_00680.RationalBSSMachine`, `Papers.arxiv_2502_00680.RealBSSMachine`
* `Papers.arxiv_2502_00680.BSSConfig`, `Papers.arxiv_2502_00680.BSSMachine.run`
* `Papers.arxiv_2502_00680.BP_PR0`, `Papers.arxiv_2502_00680.BP_NPR0`
* `Papers.arxiv_2502_00680.PRWithOracle`, `Papers.arxiv_2502_00680.NPRWithOracle`
* `Papers.arxiv_2502_00680.ExistsRWithOracle`

## Main results

* `Papers.arxiv_2502_00680.countable_rationalBSSMachine`
* `Papers.arxiv_2502_00680.BP_PR0_subset_BP_NPR0`
* `Papers.arxiv_2502_00680.PRWithOracle_subset_NPRWithOracle`
* `Papers.arxiv_2502_00680.ExistsRWithOracle_empty`
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Instructions, machines, and countability of `RationalBSSMachine` -/

/-- A single BSS instruction parameterized by constant field `K`. -/
inductive BSSInstr (K : Type) where
  /-- Load a constant `c : K` into register `r` and jump to `next`. -/
  | const (r : ℕ) (c : K) (next : ℕ)
  /-- Copy register `src` into register `dst` and jump to `next`. -/
  | copy (dst src : ℕ) (next : ℕ)
  /-- Set `regs dst := regs a + regs b` and jump to `next`. -/
  | add (dst a b : ℕ) (next : ℕ)
  /-- Set `regs dst := regs a - regs b` and jump to `next`. -/
  | sub (dst a b : ℕ) (next : ℕ)
  /-- Set `regs dst := regs a * regs b` and jump to `next`. -/
  | mul (dst a b : ℕ) (next : ℕ)
  /-- If `regs b = 0`, reject; else set `regs dst := regs a / regs b` and jump to `next`. -/
  | div (dst a b : ℕ) (next : ℕ)
  /-- Load `tape head` into register `r` and jump to `next`. -/
  | load (r : ℕ) (next : ℕ)
  /-- Load `wit head` from the read-only real witness tape into `r` and jump to `next`. -/
  | loadWitness (r : ℕ) (next : ℕ)
  /-- Store register `r` into `tape head` and jump to `next`. -/
  | store (r : ℕ) (next : ℕ)
  /-- Move the tape head left (clamped at `0`) and jump to `next`. -/
  | moveLeft (next : ℕ)
  /-- Move the tape head right by `1` and jump to `next`. -/
  | moveRight (next : ℕ)
  /-- Branch to `nextGe` if `0 ≤ regs r`, else to `nextLt`. -/
  | branchGe (r : ℕ) (nextGe nextLt : ℕ)
  /-- Clear the oracle query buffer (`qlen := 0`) and jump to `next`. -/
  | queryClear (next : ℕ)
  /-- Append register `r` to the oracle query buffer and jump to `next`. -/
  | queryPush (r : ℕ) (next : ℕ)
  /-- Query the oracle on the query buffer, clear it, and jump to `nextYes` or `nextNo`. -/
  | queryOracle (nextYes nextNo : ℕ)
  /-- Halt and accept. -/
  | accept
  /-- Halt and reject. -/
  | reject
  deriving DecidableEq

/-- Largest register index referenced by an instruction. -/
@[expose] def BSSInstr.maxReg {K : Type} : BSSInstr K → ℕ
  | .const r _ _ => r
  | .copy d s _ => max d s
  | .add d a b _ => max d (max a b)
  | .sub d a b _ => max d (max a b)
  | .mul d a b _ => max d (max a b)
  | .div d a b _ => max d (max a b)
  | .load r _ => r
  | .loadWitness r _ => r
  | .store r _ => r
  | .moveLeft _ => 0
  | .moveRight _ => 0
  | .branchGe r _ _ => r
  | .queryClear _ => 0
  | .queryPush r _ => r
  | .queryOracle _ _ => 0
  | .accept => 0
  | .reject => 0

@[simp] theorem BSSInstr.maxReg_const {K : Type} (r : ℕ) (c : K) (n : ℕ) :
    (BSSInstr.const r c n).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_copy {K : Type} (d s n : ℕ) :
    (BSSInstr.copy d s n : BSSInstr K).maxReg = max d s := rfl
@[simp] theorem BSSInstr.maxReg_add {K : Type} (d a b n : ℕ) :
    (BSSInstr.add d a b n : BSSInstr K).maxReg = max d (max a b) := rfl
@[simp] theorem BSSInstr.maxReg_sub {K : Type} (d a b n : ℕ) :
    (BSSInstr.sub d a b n : BSSInstr K).maxReg = max d (max a b) := rfl
@[simp] theorem BSSInstr.maxReg_mul {K : Type} (d a b n : ℕ) :
    (BSSInstr.mul d a b n : BSSInstr K).maxReg = max d (max a b) := rfl
@[simp] theorem BSSInstr.maxReg_div {K : Type} (d a b n : ℕ) :
    (BSSInstr.div d a b n : BSSInstr K).maxReg = max d (max a b) := rfl
@[simp] theorem BSSInstr.maxReg_load {K : Type} (r n : ℕ) :
    (BSSInstr.load r n : BSSInstr K).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_loadWitness {K : Type} (r n : ℕ) :
    (BSSInstr.loadWitness r n : BSSInstr K).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_store {K : Type} (r n : ℕ) :
    (BSSInstr.store r n : BSSInstr K).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_moveLeft {K : Type} (n : ℕ) :
    (BSSInstr.moveLeft n : BSSInstr K).maxReg = 0 := rfl
@[simp] theorem BSSInstr.maxReg_moveRight {K : Type} (n : ℕ) :
    (BSSInstr.moveRight n : BSSInstr K).maxReg = 0 := rfl
@[simp] theorem BSSInstr.maxReg_branchGe {K : Type} (r g l : ℕ) :
    (BSSInstr.branchGe r g l : BSSInstr K).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_queryClear {K : Type} (n : ℕ) :
    (BSSInstr.queryClear n : BSSInstr K).maxReg = 0 := rfl
@[simp] theorem BSSInstr.maxReg_queryPush {K : Type} (r n : ℕ) :
    (BSSInstr.queryPush r n : BSSInstr K).maxReg = r := rfl
@[simp] theorem BSSInstr.maxReg_queryOracle {K : Type} (y n : ℕ) :
    (BSSInstr.queryOracle y n : BSSInstr K).maxReg = 0 := rfl
@[simp] theorem BSSInstr.maxReg_accept {K : Type} :
    (BSSInstr.accept : BSSInstr K).maxReg = 0 := rfl
@[simp] theorem BSSInstr.maxReg_reject {K : Type} :
    (BSSInstr.reject : BSSInstr K).maxReg = 0 := rfl

/-- Map constants of a `BSSInstr` along `f : K₁ → K₂`. -/
@[expose] def BSSInstr.map {K₁ K₂ : Type} (f : K₁ → K₂) : BSSInstr K₁ → BSSInstr K₂
  | .const r c next => .const r (f c) next
  | .copy d s next => .copy d s next
  | .add d a b next => .add d a b next
  | .sub d a b next => .sub d a b next
  | .mul d a b next => .mul d a b next
  | .div d a b next => .div d a b next
  | .load r next => .load r next
  | .loadWitness r next => .loadWitness r next
  | .store r next => .store r next
  | .moveLeft next => .moveLeft next
  | .moveRight next => .moveRight next
  | .branchGe r g l => .branchGe r g l
  | .queryClear next => .queryClear next
  | .queryPush r next => .queryPush r next
  | .queryOracle y n => .queryOracle y n
  | .accept => .accept
  | .reject => .reject

@[simp] theorem BSSInstr.map_const {K₁ K₂ : Type} (f : K₁ → K₂) (r : ℕ) (c : K₁) (n : ℕ) :
    (BSSInstr.const r c n).map f = .const r (f c) n := rfl
@[simp] theorem BSSInstr.map_copy {K₁ K₂ : Type} (f : K₁ → K₂) (d s n : ℕ) :
    (BSSInstr.copy d s n).map f = .copy d s n := rfl
@[simp] theorem BSSInstr.map_add {K₁ K₂ : Type} (f : K₁ → K₂) (d a b n : ℕ) :
    (BSSInstr.add d a b n).map f = .add d a b n := rfl
@[simp] theorem BSSInstr.map_sub {K₁ K₂ : Type} (f : K₁ → K₂) (d a b n : ℕ) :
    (BSSInstr.sub d a b n).map f = .sub d a b n := rfl
@[simp] theorem BSSInstr.map_mul {K₁ K₂ : Type} (f : K₁ → K₂) (d a b n : ℕ) :
    (BSSInstr.mul d a b n).map f = .mul d a b n := rfl
@[simp] theorem BSSInstr.map_div {K₁ K₂ : Type} (f : K₁ → K₂) (d a b n : ℕ) :
    (BSSInstr.div d a b n).map f = .div d a b n := rfl
@[simp] theorem BSSInstr.map_load {K₁ K₂ : Type} (f : K₁ → K₂) (r n : ℕ) :
    (BSSInstr.load r n).map f = .load r n := rfl
@[simp] theorem BSSInstr.map_loadWitness {K₁ K₂ : Type} (f : K₁ → K₂) (r n : ℕ) :
    (BSSInstr.loadWitness r n).map f = .loadWitness r n := rfl
@[simp] theorem BSSInstr.map_store {K₁ K₂ : Type} (f : K₁ → K₂) (r n : ℕ) :
    (BSSInstr.store r n).map f = .store r n := rfl
@[simp] theorem BSSInstr.map_moveLeft {K₁ K₂ : Type} (f : K₁ → K₂) (n : ℕ) :
    (BSSInstr.moveLeft n).map f = .moveLeft n := rfl
@[simp] theorem BSSInstr.map_moveRight {K₁ K₂ : Type} (f : K₁ → K₂) (n : ℕ) :
    (BSSInstr.moveRight n).map f = .moveRight n := rfl
@[simp] theorem BSSInstr.map_branchGe {K₁ K₂ : Type} (f : K₁ → K₂) (r g l : ℕ) :
    (BSSInstr.branchGe r g l).map f = .branchGe r g l := rfl
@[simp] theorem BSSInstr.map_queryClear {K₁ K₂ : Type} (f : K₁ → K₂) (n : ℕ) :
    (BSSInstr.queryClear n).map f = .queryClear n := rfl
@[simp] theorem BSSInstr.map_queryPush {K₁ K₂ : Type} (f : K₁ → K₂) (r n : ℕ) :
    (BSSInstr.queryPush r n).map f = .queryPush r n := rfl
@[simp] theorem BSSInstr.map_queryOracle {K₁ K₂ : Type} (f : K₁ → K₂) (y n : ℕ) :
    (BSSInstr.queryOracle y n).map f = .queryOracle y n := rfl
@[simp] theorem BSSInstr.map_accept {K₁ K₂ : Type} (f : K₁ → K₂) :
    (BSSInstr.accept : BSSInstr K₁).map f = .accept := rfl
@[simp] theorem BSSInstr.map_reject {K₁ K₂ : Type} (f : K₁ → K₂) :
    (BSSInstr.reject : BSSInstr K₁).map f = .reject := rfl

/-- An instruction is oracle-free if it does not perform an oracle query. -/
@[expose] def BSSInstr.IsOracleFree {K : Type} : BSSInstr K → Prop
  | .queryOracle _ _ => False
  | _ => True

/-- A Blum–Shub–Smale machine with constants in `K`. -/
@[ext]
structure BSSMachine (K : Type) where
  /-- Finite instruction sequence. -/
  code : List (BSSInstr K)
  deriving DecidableEq

/-- Number of registers accessed by `M` (strictly greater than every register index in `M.code`). -/
def BSSMachine.numRegs {K : Type} (M : BSSMachine K) : ℕ :=
  (M.code.foldl (fun acc i => max acc i.maxReg) 0) + 1

/-- Every instruction in `M.code` references only registers `< M.numRegs`. -/
theorem BSSMachine.maxReg_lt_numRegs {K : Type} {M : BSSMachine K} {inst : BSSInstr K}
    (h : inst ∈ M.code) : inst.maxReg < M.numRegs := by
  have hfold : ∀ (l : List (BSSInstr K)) (init : ℕ),
      init ≤ l.foldl (fun acc i => max acc i.maxReg) init ∧
      ∀ i ∈ l, i.maxReg ≤ l.foldl (fun acc i => max acc i.maxReg) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ hi => by cases hi⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.maxReg)
      refine ⟨(le_max_left init a.maxReg).trans h1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (le_max_right init i.maxReg).trans h1
      · exact h2 i hi
  have hle := (hfold M.code 0).2 inst h
  unfold BSSMachine.numRegs
  omega

/-- A BSS machine using only rational machine constants (`P_R^0` / `NP_R^0` model). -/
abbrev RationalBSSMachine := BSSMachine ℚ

/-- A BSS machine with arbitrary real machine constants (full `P_R` / `NP_R` model). -/
abbrev RealBSSMachine := BSSMachine ℝ

/-- Embed a rational-constant BSS machine into the real BSS model. -/
@[expose] def BSSMachine.toReal (M : RationalBSSMachine) : RealBSSMachine :=
  ⟨M.code.map (BSSInstr.map ((↑) : ℚ → ℝ))⟩

@[simp] theorem BSSMachine.toReal_code (M : RationalBSSMachine) :
    M.toReal.code = M.code.map (BSSInstr.map ((↑) : ℚ → ℝ)) := rfl

theorem BSSMachine.toReal_code_length (M : RationalBSSMachine) :
    M.toReal.code.length = M.code.length := List.length_map _

theorem BSSMachine.toReal_code_getElem? (M : RationalBSSMachine) (i : ℕ) :
    M.toReal.code[i]? = M.code[i]?.map (BSSInstr.map ((↑) : ℚ → ℝ)) :=
  List.getElem?_map ..

/-- A BSS machine is oracle-free if none of its instructions query an oracle. -/
@[expose] def BSSMachine.IsOracleFree {K : Type} (M : BSSMachine K) : Prop :=
  ∀ i ∈ M.code, i.IsOracleFree

/-- Oracle-freeness is preserved under `toReal`. -/
theorem BSSMachine.isOracleFree_toReal {M : RationalBSSMachine} (h : M.IsOracleFree) :
    M.toReal.IsOracleFree := by
  intro inst hinst
  rw [BSSMachine.toReal] at hinst
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hinst
  have hfree := h i hi
  cases i <;> simp [BSSInstr.map, BSSInstr.IsOracleFree] at hfree ⊢

/-- Remove oracle queries from a machine (replacing `queryOracle _ nextNo` with
`queryClear nextNo`), preserving exact execution against the empty oracle `∅`. -/
def BSSMachine.stripOracle {K : Type} (M : BSSMachine K) : BSSMachine K :=
  ⟨M.code.map fun i => match i with
    | .queryOracle _ nextNo => .queryClear nextNo
    | other => other⟩

/-- `stripOracle` always produces an oracle-free machine. -/
theorem BSSMachine.isOracleFree_stripOracle {K : Type} (M : BSSMachine K) :
    M.stripOracle.IsOracleFree := by
  intro inst hinst
  rw [BSSMachine.stripOracle] at hinst
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hinst
  cases i <;> trivial

/-- Replace every `loadWitness r next` with `const r 0 next`, making execution independent of the
witness tape and identical to running `M` with empty witness `[]`. -/
def BSSMachine.ignoreWitness {K : Type} [Zero K] (M : BSSMachine K) : BSSMachine K :=
  ⟨M.code.map fun i => match i with
    | .loadWitness r next => .const r 0 next
    | other => other⟩

/-- `ignoreWitness` preserves oracle-freeness. -/
theorem BSSMachine.isOracleFree_ignoreWitness {K : Type} [Zero K] {M : BSSMachine K}
    (h : M.IsOracleFree) : M.ignoreWitness.IsOracleFree := by
  intro inst hinst
  rw [BSSMachine.ignoreWitness] at hinst
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hinst
  have hfree := h i hi
  cases i <;> simp [BSSInstr.IsOracleFree] at hfree ⊢

/-- `BSSInstr ℚ` is countable. -/
theorem countable_bssInstr_rat : Countable (BSSInstr ℚ) := by
  let enc : BSSInstr ℚ → ℕ × ℕ × ℕ × ℕ × ℚ × ℕ × ℕ
    | .const r c n => (0, r, 0, 0, c, n, 0)
    | .copy d s n => (1, d, s, 0, 0, n, 0)
    | .add d a b n => (2, d, a, b, 0, n, 0)
    | .sub d a b n => (3, d, a, b, 0, n, 0)
    | .mul d a b n => (4, d, a, b, 0, n, 0)
    | .div d a b n => (5, d, a, b, 0, n, 0)
    | .load r n => (6, r, 0, 0, 0, n, 0)
    | .loadWitness r n => (7, r, 0, 0, 0, n, 0)
    | .store r n => (8, r, 0, 0, 0, n, 0)
    | .moveLeft n => (9, 0, 0, 0, 0, n, 0)
    | .moveRight n => (10, 0, 0, 0, 0, n, 0)
    | .branchGe r g l => (11, r, 0, 0, 0, g, l)
    | .queryClear n => (12, 0, 0, 0, 0, n, 0)
    | .queryPush r n => (13, r, 0, 0, 0, n, 0)
    | .queryOracle y n => (14, 0, 0, 0, 0, y, n)
    | .accept => (15, 0, 0, 0, 0, 0, 0)
    | .reject => (16, 0, 0, 0, 0, 0, 0)
  have hinj : Function.Injective enc := by
    intro a b hab
    cases a <;> cases b <;> simp [enc] at hab <;> simp [hab]
  exact Function.Injective.countable hinj

/-- **Countability of rational-constant BSS machines** (key observation after Theorem 1 of
`arXiv:2502.00680`). -/
theorem countable_rationalBSSMachine : Countable RationalBSSMachine := by
  have : Countable (BSSInstr ℚ) := countable_bssInstr_rat
  have hinj : Function.Injective (fun M : RationalBSSMachine => M.code) := by
    intro M₁ M₂ h
    cases M₁; cases M₂
    simpa using h
  exact Function.Injective.countable hinj

/-! ### Operational semantics of BSS machines -/

/-- Instantaneous configuration of a BSS machine. -/
@[ext]
structure BSSConfig where
  /-- Program counter. -/
  pc : ℕ
  /-- Current tape head position. -/
  head : ℕ
  /-- Register bank (a finite-code machine accesses only indices `< M.numRegs`). -/
  regs : ℕ → ℝ
  /-- Unbounded real work tape (`tape 0 = |y|`, `tape (i + 1) = y[i]`, else `0`). -/
  tape : ℕ → ℝ
  /-- Read-only real witness tape (`wit j = z[j]` for `j < |z|`, else `0`). -/
  wit : ℕ → ℝ
  /-- Current length of the oracle query buffer. -/
  qlen : ℕ
  /-- Oracle query buffer tape. -/
  qtape : ℕ → ℝ
  /-- Halting status: `none` while running, `some true` on accept, `some false` on reject. -/
  halted : Option Bool

/-- Initial BSS configuration for input `y : List ℝ` and optional witness `z : List ℝ`. -/
@[expose] def BSSConfig.init (y z : List ℝ) : BSSConfig where
  pc := 0
  head := 0
  regs := fun _ => 0
  tape := fun i =>
    if i = 0 then (y.length : ℝ)
    else if h1 : i - 1 < y.length then y[i - 1]
    else 0
  wit := fun j => if h : j < z.length then z[j] else 0
  qlen := 0
  qtape := fun _ => 0
  halted := none

@[simp] theorem BSSConfig.init_pc (y z : List ℝ) : (BSSConfig.init y z).pc = 0 := rfl
@[simp] theorem BSSConfig.init_head (y z : List ℝ) : (BSSConfig.init y z).head = 0 := rfl
@[simp] theorem BSSConfig.init_regs (y z : List ℝ) (r : ℕ) :
    (BSSConfig.init y z).regs r = 0 := rfl
@[simp] theorem BSSConfig.init_tape_zero (y z : List ℝ) :
    (BSSConfig.init y z).tape 0 = (y.length : ℝ) := rfl
theorem BSSConfig.init_tape_succ_lt (y z : List ℝ) {i : ℕ} (hi : i < y.length) :
    (BSSConfig.init y z).tape (i + 1) = y[i] := by
  simp [BSSConfig.init, hi]
theorem BSSConfig.init_tape_of_gt (y z : List ℝ) {i : ℕ} (hi : y.length < i) :
    (BSSConfig.init y z).tape i = 0 := by
  have h0 : i ≠ 0 := by omega
  have h1 : ¬ i - 1 < y.length := by omega
  simp [BSSConfig.init, h0, h1]
theorem BSSConfig.init_tape_apply (y z : List ℝ) (i : ℕ) :
    (BSSConfig.init y z).tape i =
      if i = 0 then (y.length : ℝ)
      else if h1 : i - 1 < y.length then y[i - 1]
      else 0 := rfl
theorem BSSConfig.init_wit_of_lt (y z : List ℝ) {j : ℕ} (hj : j < z.length) :
    (BSSConfig.init y z).wit j = z[j] := by
  simp [BSSConfig.init, hj]
theorem BSSConfig.init_wit_of_ge (y z : List ℝ) {j : ℕ} (hj : z.length ≤ j) :
    (BSSConfig.init y z).wit j = 0 := by
  have hnot : ¬ j < z.length := by omega
  simp [BSSConfig.init, hnot]
theorem BSSConfig.init_wit_apply (y z : List ℝ) (j : ℕ) :
    (BSSConfig.init y z).wit j = if h : j < z.length then z[j] else 0 := rfl
@[simp] theorem BSSConfig.init_qlen (y z : List ℝ) : (BSSConfig.init y z).qlen = 0 := rfl
@[simp] theorem BSSConfig.init_qtape (y z : List ℝ) (i : ℕ) :
    (BSSConfig.init y z).qtape i = 0 := rfl
@[simp] theorem BSSConfig.init_halted (y z : List ℝ) :
    (BSSConfig.init y z).halted = none := rfl

/-- Extract the current oracle query vector from a configuration. -/
@[expose] def BSSConfig.currentQuery (cfg : BSSConfig) : List ℝ :=
  List.ofFn fun i : Fin cfg.qlen => cfg.qtape i.val

@[simp] theorem BSSConfig.currentQuery_length (cfg : BSSConfig) :
    cfg.currentQuery.length = cfg.qlen := List.length_ofFn

theorem BSSConfig.currentQuery_getElem (cfg : BSSConfig) {i : ℕ}
    (hi : i < cfg.currentQuery.length) :
    cfg.currentQuery[i] = cfg.qtape i := by
  simp [BSSConfig.currentQuery]

theorem BSSConfig.currentQuery_eq_ofFn (cfg : BSSConfig) :
    cfg.currentQuery = List.ofFn fun i : Fin cfg.qlen => cfg.qtape i.val := rfl

/-- Single-step transition of a real BSS machine with oracle `A : Set (List ℝ)`. -/
@[expose] noncomputable def BSSMachine.step (M : RealBSSMachine) (A : Set (List ℝ))
    (cfg : BSSConfig) : BSSConfig :=
  match cfg.halted with
  | some _ => cfg
  | none =>
    match M.code[cfg.pc]? with
    | none => { cfg with halted := some false }
    | some (.const r c next) =>
        { cfg with regs := Function.update cfg.regs r c, pc := next }
    | some (.copy d s next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs s), pc := next }
    | some (.add d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a + cfg.regs b), pc := next }
    | some (.sub d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a - cfg.regs b), pc := next }
    | some (.mul d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a * cfg.regs b), pc := next }
    | some (.div d a b next) =>
        if cfg.regs b = 0 then { cfg with halted := some false }
        else
          { cfg with regs := Function.update cfg.regs d (cfg.regs a / cfg.regs b), pc := next }
    | some (.load r next) =>
        { cfg with regs := Function.update cfg.regs r (cfg.tape cfg.head), pc := next }
    | some (.loadWitness r next) =>
        { cfg with regs := Function.update cfg.regs r (cfg.wit cfg.head), pc := next }
    | some (.store r next) =>
        { cfg with tape := Function.update cfg.tape cfg.head (cfg.regs r), pc := next }
    | some (.moveLeft next) =>
        { cfg with head := cfg.head - 1, pc := next }
    | some (.moveRight next) =>
        { cfg with head := cfg.head + 1, pc := next }
    | some (.branchGe r nextGe nextLt) =>
        { cfg with pc := if 0 ≤ cfg.regs r then nextGe else nextLt }
    | some (.queryClear next) =>
        { cfg with qlen := 0, pc := next }
    | some (.queryPush r next) =>
        { cfg with
          qtape := Function.update cfg.qtape cfg.qlen (cfg.regs r)
          qlen := cfg.qlen + 1
          pc := next }
    | some (.queryOracle nextYes nextNo) =>
        { cfg with
          qlen := 0
          pc := @ite _ (cfg.currentQuery ∈ A) (Classical.propDecidable _) nextYes nextNo }
    | some .accept => { cfg with halted := some true }
    | some .reject => { cfg with halted := some false }

/-- Step when running with no instruction at `cfg.pc`. -/
theorem BSSMachine.step_of_none {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    (hh : cfg.halted = none) (hc : M.code[cfg.pc]? = none) :
    M.step A cfg = { cfg with halted := some false } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.const r c next`. -/
theorem BSSMachine.step_const {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r next : ℕ} {c : ℝ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.const r c next)) :
    M.step A cfg = { cfg with regs := Function.update cfg.regs r c, pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.copy d s next`. -/
theorem BSSMachine.step_copy {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {d s next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.copy d s next)) :
    M.step A cfg = { cfg with regs := Function.update cfg.regs d (cfg.regs s), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.add d a b next`. -/
theorem BSSMachine.step_add {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {d a b next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.add d a b next)) :
    M.step A cfg =
      { cfg with regs := Function.update cfg.regs d (cfg.regs a + cfg.regs b), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.sub d a b next`. -/
theorem BSSMachine.step_sub {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {d a b next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.sub d a b next)) :
    M.step A cfg =
      { cfg with regs := Function.update cfg.regs d (cfg.regs a - cfg.regs b), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.mul d a b next`. -/
theorem BSSMachine.step_mul {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {d a b next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.mul d a b next)) :
    M.step A cfg =
      { cfg with regs := Function.update cfg.regs d (cfg.regs a * cfg.regs b), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.div d a b next`. -/
theorem BSSMachine.step_div {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {d a b next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.div d a b next)) :
    M.step A cfg =
      if cfg.regs b = 0 then { cfg with halted := some false }
      else
        { cfg with regs := Function.update cfg.regs d (cfg.regs a / cfg.regs b), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.load r next`. -/
theorem BSSMachine.step_load {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.load r next)) :
    M.step A cfg =
      { cfg with regs := Function.update cfg.regs r (cfg.tape cfg.head), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.loadWitness r next`. -/
theorem BSSMachine.step_loadWitness {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.loadWitness r next)) :
    M.step A cfg =
      { cfg with regs := Function.update cfg.regs r (cfg.wit cfg.head), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.store r next`. -/
theorem BSSMachine.step_store {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.store r next)) :
    M.step A cfg =
      { cfg with tape := Function.update cfg.tape cfg.head (cfg.regs r), pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.moveLeft next`. -/
theorem BSSMachine.step_moveLeft {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.moveLeft next)) :
    M.step A cfg = { cfg with head := cfg.head - 1, pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.moveRight next`. -/
theorem BSSMachine.step_moveRight {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.moveRight next)) :
    M.step A cfg = { cfg with head := cfg.head + 1, pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.branchGe r nextGe nextLt`. -/
theorem BSSMachine.step_branchGe {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r nextGe nextLt : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.branchGe r nextGe nextLt)) :
    M.step A cfg = { cfg with pc := if 0 ≤ cfg.regs r then nextGe else nextLt } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.queryClear next`. -/
theorem BSSMachine.step_queryClear {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.queryClear next)) :
    M.step A cfg = { cfg with qlen := 0, pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.queryPush r next`. -/
theorem BSSMachine.step_queryPush {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {r next : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.queryPush r next)) :
    M.step A cfg =
      { cfg with
        qtape := Function.update cfg.qtape cfg.qlen (cfg.regs r)
        qlen := cfg.qlen + 1
        pc := next } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.queryOracle nextYes nextNo`. -/
theorem BSSMachine.step_queryOracle {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    {nextYes nextNo : ℕ} (hh : cfg.halted = none)
    (hc : M.code[cfg.pc]? = some (.queryOracle nextYes nextNo)) :
    M.step A cfg =
      { cfg with
        qlen := 0
        pc := @ite _ (cfg.currentQuery ∈ A) (Classical.propDecidable _) nextYes nextNo } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.accept`. -/
theorem BSSMachine.step_accept {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    (hh : cfg.halted = none) (hc : M.code[cfg.pc]? = some .accept) :
    M.step A cfg = { cfg with halted := some true } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Step on `.reject`. -/
theorem BSSMachine.step_reject {M : RealBSSMachine} {A : Set (List ℝ)} {cfg : BSSConfig}
    (hh : cfg.halted = none) (hc : M.code[cfg.pc]? = some .reject) :
    M.step A cfg = { cfg with halted := some false } := by
  unfold BSSMachine.step; rw [hh, hc]

/-- Configuration of `M` on `(y, z)` with oracle `A` after `t` steps. -/
noncomputable def BSSMachine.run (M : RealBSSMachine) (A : Set (List ℝ))
    (y z : List ℝ) (t : ℕ) : BSSConfig :=
  (M.step A)^[t] (BSSConfig.init y z)

/-- `M.run A y z 0` is the initial configuration. -/
theorem BSSMachine.run_zero (M : RealBSSMachine) (A : Set (List ℝ)) (y z : List ℝ) :
    M.run A y z 0 = BSSConfig.init y z := by
  unfold BSSMachine.run
  rfl

/-- One step of `M.run`. -/
theorem BSSMachine.run_succ (M : RealBSSMachine) (A : Set (List ℝ)) (y z : List ℝ) (t : ℕ) :
    M.run A y z (t + 1) = M.step A (M.run A y z t) :=
  Function.iterate_succ_apply' (M.step A) t (BSSConfig.init y z)

/-- A halted configuration is a fixed point of `M.step A`. -/
theorem BSSMachine.step_of_halted {M : RealBSSMachine} {A : Set (List ℝ)}
    {cfg : BSSConfig} {b : Bool} (h : cfg.halted = some b) :
    M.step A cfg = cfg := by
  unfold BSSMachine.step
  simp [h]

/-- The read-only witness tape `wit` never changes during a step. -/
theorem BSSMachine.step_wit (M : RealBSSMachine) (A : Set (List ℝ))
    (cfg : BSSConfig) : (M.step A cfg).wit = cfg.wit := by
  unfold BSSMachine.step
  cases cfg.halted with
  | some _ => rfl
  | none =>
    cases M.code[cfg.pc]? with
    | none => rfl
    | some inst =>
      cases inst with
      | div _ _ _ _ => dsimp only; split_ifs <;> rfl
      | _ => rfl

/-- The read-only witness tape `wit` stays equal to its initial value at every step `t`. -/
theorem BSSMachine.run_wit (M : RealBSSMachine) (A : Set (List ℝ)) (y z : List ℝ) (t : ℕ) :
    (M.run A y z t).wit = (BSSConfig.init y z).wit := by
  induction t with
  | zero => rw [BSSMachine.run_zero]
  | succ t ih => rw [BSSMachine.run_succ, BSSMachine.step_wit, ih]

/-- Once halted at step `t`, the configuration stays unchanged at all `t' ≥ t`. -/
theorem BSSMachine.run_eq_of_halted {M : RealBSSMachine} {A : Set (List ℝ)}
    {y z : List ℝ} {t t' : ℕ} {b : Bool} (hle : t ≤ t')
    (h : (M.run A y z t).halted = some b) :
    M.run A y z t' = M.run A y z t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, BSSMachine.run_succ, ih (by omega),
      BSSMachine.step_of_halted h]

/-- `M` accepts `(y, z)` with oracle `A` within `T` steps. -/
@[expose] def BSSMachine.AcceptsIn (M : RealBSSMachine) (A : Set (List ℝ))
    (y z : List ℝ) (T : ℕ) : Prop :=
  (M.run A y z T).halted = some true

theorem BSSMachine.acceptsIn_iff {M : RealBSSMachine} {A : Set (List ℝ)}
    {y z : List ℝ} {T : ℕ} :
    M.AcceptsIn A y z T ↔ (M.run A y z T).halted = some true := Iff.rfl

/-- `M` deterministically outputs `b` on `y` with oracle `A` within `T` steps. -/
@[expose] def BSSMachine.DecidesIn (M : RealBSSMachine) (A : Set (List ℝ))
    (y : List ℝ) (T : ℕ) (b : Bool) : Prop :=
  (M.run A y [] T).halted = some b

theorem BSSMachine.decidesIn_iff {M : RealBSSMachine} {A : Set (List ℝ)}
    {y : List ℝ} {T : ℕ} {b : Bool} :
    M.DecidesIn A y T b ↔ (M.run A y [] T).halted = some b := Iff.rfl

/-- Monotonicity of `AcceptsIn` in the step bound `T`. -/
theorem BSSMachine.AcceptsIn.mono {M : RealBSSMachine} {A : Set (List ℝ)}
    {y z : List ℝ} {T₁ T₂ : ℕ} (h : M.AcceptsIn A y z T₁) (hle : T₁ ≤ T₂) :
    M.AcceptsIn A y z T₂ := by
  unfold BSSMachine.AcceptsIn at h ⊢
  rw [BSSMachine.run_eq_of_halted hle h, h]

/-- Monotonicity of `DecidesIn` in the step bound `T`. -/
theorem BSSMachine.DecidesIn.mono {M : RealBSSMachine} {A : Set (List ℝ)}
    {y : List ℝ} {T₁ T₂ : ℕ} {b : Bool} (h : M.DecidesIn A y T₁ b) (hle : T₁ ≤ T₂) :
    M.DecidesIn A y T₂ b := by
  unfold BSSMachine.DecidesIn at h ⊢
  rw [BSSMachine.run_eq_of_halted hle h, h]

/-- Head position and query length grow by at most `1` per step, so both stay `≤ t` at step `t`. -/
theorem BSSMachine.head_and_qlen_le (M : RealBSSMachine) (A : Set (List ℝ))
    (y z : List ℝ) (t : ℕ) :
    (M.run A y z t).head ≤ t ∧ (M.run A y z t).qlen ≤ t := by
  induction t with
  | zero => simp [BSSMachine.run_zero, BSSConfig.init]
  | succ t ih =>
    rw [BSSMachine.run_succ]
    unfold BSSMachine.step
    cases (M.run A y z t).halted with
    | some _ => exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
    | none =>
      cases M.code[(M.run A y z t).pc]? with
      | none => exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
      | some inst =>
        cases inst <;> dsimp only
        all_goals try exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
        · split_ifs <;> exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
        · exact ⟨by omega, Nat.le_succ_of_le ih.2⟩
        · exact ⟨by omega, Nat.le_succ_of_le ih.2⟩
        · exact ⟨Nat.le_succ_of_le ih.1, Nat.zero_le _⟩
        · exact ⟨Nat.le_succ_of_le ih.1, by omega⟩
        · exact ⟨Nat.le_succ_of_le ih.1, Nat.zero_le _⟩

private theorem BSSMachine.step_congr_nonWit (M : RealBSSMachine) (A : Set (List ℝ))
    {c₁ c₂ : BSSConfig}
    (hpc : c₁.pc = c₂.pc) (hhd : c₁.head = c₂.head) (hrg : c₁.regs = c₂.regs)
    (htp : c₁.tape = c₂.tape) (hql : c₁.qlen = c₂.qlen) (hqt : c₁.qtape = c₂.qtape)
    (hha : c₁.halted = c₂.halted) (hwit : c₁.wit c₁.head = c₂.wit c₂.head) :
    (M.step A c₁).pc = (M.step A c₂).pc ∧
    (M.step A c₁).head = (M.step A c₂).head ∧
    (M.step A c₁).regs = (M.step A c₂).regs ∧
    (M.step A c₁).tape = (M.step A c₂).tape ∧
    (M.step A c₁).qlen = (M.step A c₂).qlen ∧
    (M.step A c₁).qtape = (M.step A c₂).qtape ∧
    (M.step A c₁).halted = (M.step A c₂).halted := by
  unfold BSSMachine.step
  cases hh : c₁.halted with
  | some b =>
    have hh2 : c₂.halted = some b := hha.symm.trans hh
    simp [hh, hh2, hpc, hhd, hrg, htp, hql, hqt]
  | none =>
    have hh2 : c₂.halted = none := hha.symm.trans hh
    simp only [hh2, hpc]
    cases hcode : M.code[c₂.pc]? with
    | none => simp [hhd, hrg, htp, hql, hqt]
    | some inst =>
      cases inst with
      | div d a b next =>
        dsimp only
        rw [hrg]
        split_ifs <;> simp [hhd, htp, hql, hqt]
      | loadWitness r next =>
        rw [hhd] at hwit
        simp [hhd, hrg, htp, hql, hqt, hwit]
      | queryOracle nYes nNo =>
        have hqeq : c₁.currentQuery = c₂.currentQuery := by
          unfold BSSConfig.currentQuery; simp [hql, hqt]
        rw [hqeq]
        simp [hhd, hrg, htp, hqt]
      | _ =>
        simp [hhd, hrg, htp, hql, hqt]

/-- Execution of `M` up to step `T` depends only on witness cells `0 .. T`, so truncating `z` to
length `T + 1` leaves `M.run A y z t` identical on all non-witness fields for all `t ≤ T`. -/
theorem BSSMachine.run_take_witness (M : RealBSSMachine) (A : Set (List ℝ))
    (y z : List ℝ) (T : ℕ) :
    ∀ t ≤ T,
      (M.run A y z t).pc = (M.run A y (z.take (T + 1)) t).pc ∧
      (M.run A y z t).head = (M.run A y (z.take (T + 1)) t).head ∧
      (M.run A y z t).regs = (M.run A y (z.take (T + 1)) t).regs ∧
      (M.run A y z t).tape = (M.run A y (z.take (T + 1)) t).tape ∧
      (M.run A y z t).qlen = (M.run A y (z.take (T + 1)) t).qlen ∧
      (M.run A y z t).qtape = (M.run A y (z.take (T + 1)) t).qtape ∧
      (M.run A y z t).halted = (M.run A y (z.take (T + 1)) t).halted := by
  intro t
  induction t with
  | zero => intro _; simp [BSSMachine.run_zero, BSSConfig.init]
  | succ t ih =>
    intro ht
    obtain ⟨hpc, hhd, hrg, htp, hql, hqt, hha⟩ := ih (Nat.le_of_succ_le ht)
    have hhd_le : (M.run A y z t).head < T + 1 :=
      Nat.lt_succ_of_le ((M.head_and_qlen_le A y z t).1.trans (Nat.le_of_succ_le ht))
    have hwit : (M.run A y z t).wit (M.run A y z t).head =
        (M.run A y (z.take (T + 1)) t).wit (M.run A y (z.take (T + 1)) t).head := by
      rw [BSSMachine.run_wit, BSSMachine.run_wit, ← hhd]
      simp only [BSSConfig.init]
      split_ifs with h1 h2 h2
      · simp [List.getElem_take]
      · simp only [List.length_take, lt_min_iff] at h2
        exact absurd ⟨hhd_le, h1⟩ h2
      · simp only [List.length_take, lt_min_iff] at h2
        exact absurd h2.2 h1
      · rfl
    rw [BSSMachine.run_succ, BSSMachine.run_succ]
    exact M.step_congr_nonWit A hpc hhd hrg htp hql hqt hha hwit

/-- For an oracle-free machine, execution does not depend on the oracle `A`. -/
theorem BSSMachine.run_oracleFree (M : RealBSSMachine) (hfree : M.IsOracleFree)
    (A B : Set (List ℝ)) (y z : List ℝ) (t : ℕ) :
    M.run A y z t = M.run B y z t := by
  induction t with
  | zero => rw [BSSMachine.run_zero, BSSMachine.run_zero]
  | succ t ih =>
    rw [BSSMachine.run_succ, BSSMachine.run_succ, ih]
    unfold BSSMachine.step
    cases (M.run B y z t).halted with
    | some _ => rfl
    | none =>
      cases hcode : M.code[(M.run B y z t).pc]? with
      | none => rfl
      | some inst =>
        cases inst with
        | queryOracle y n =>
          have hmem : BSSInstr.queryOracle y n ∈ M.code := List.mem_of_getElem? hcode
          exact absurd (hfree _ hmem) id
        | _ => rfl

/-- Executing `M.stripOracle` against `∅` is identical to executing `M` against `∅`. -/
theorem BSSMachine.run_stripOracle_empty (M : RealBSSMachine) (y z : List ℝ) (t : ℕ) :
    M.stripOracle.run ∅ y z t = M.run ∅ y z t := by
  induction t with
  | zero => rw [BSSMachine.run_zero, BSSMachine.run_zero]
  | succ t ih =>
    rw [BSSMachine.run_succ, BSSMachine.run_succ, ih]
    unfold BSSMachine.step
    cases (M.run ∅ y z t).halted with
    | some _ => rfl
    | none =>
      simp only [BSSMachine.stripOracle, List.getElem?_map]
      cases M.code[(M.run ∅ y z t).pc]? with
      | none => rfl
      | some inst =>
        cases inst with
        | queryOracle nYes nNo => simp
        | _ => rfl

/-- `stripOracle` commutes with `toReal`. -/
theorem BSSMachine.toReal_stripOracle (M : RationalBSSMachine) :
    M.stripOracle.toReal = M.toReal.stripOracle := by
  apply BSSMachine.ext
  simp only [BSSMachine.toReal, BSSMachine.stripOracle, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  cases i <;> rfl

/-- `ignoreWitness` commutes with `toReal`. -/
theorem BSSMachine.toReal_ignoreWitness (M : RationalBSSMachine) :
    M.ignoreWitness.toReal = M.toReal.ignoreWitness := by
  apply BSSMachine.ext
  simp only [BSSMachine.toReal, BSSMachine.ignoreWitness, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  cases i <;> simp [BSSInstr.map]

/-- Running `M.ignoreWitness` on `(y, z)` produces the exact same non-witness state as running
`M` on `(y, [])`. -/
theorem BSSMachine.run_ignoreWitness (M : RealBSSMachine) (A : Set (List ℝ))
    (y z : List ℝ) (t : ℕ) :
    (M.ignoreWitness.run A y z t).pc = (M.run A y [] t).pc ∧
    (M.ignoreWitness.run A y z t).head = (M.run A y [] t).head ∧
    (M.ignoreWitness.run A y z t).regs = (M.run A y [] t).regs ∧
    (M.ignoreWitness.run A y z t).tape = (M.run A y [] t).tape ∧
    (M.ignoreWitness.run A y z t).qlen = (M.run A y [] t).qlen ∧
    (M.ignoreWitness.run A y z t).qtape = (M.run A y [] t).qtape ∧
    (M.ignoreWitness.run A y z t).halted = (M.run A y [] t).halted := by
  induction t with
  | zero => simp [BSSMachine.run_zero, BSSConfig.init]
  | succ t ih =>
    obtain ⟨hpc, hhd, hrg, htp, hql, hqt, hha⟩ := ih
    rw [BSSMachine.run_succ, BSSMachine.run_succ]
    set c₁ := M.ignoreWitness.run A y z t
    set c₂ := M.run A y [] t
    unfold BSSMachine.step
    cases hh : c₂.halted with
    | some b =>
      have hh1 : c₁.halted = some b := hha.trans hh
      simp [hh, hh1, hpc, hhd, hrg, htp, hql, hqt]
    | none =>
      have hh1 : c₁.halted = none := hha.trans hh
      simp only [hh1, hpc, BSSMachine.ignoreWitness, List.getElem?_map]
      cases hcode : M.code[c₂.pc]? with
      | none => simp [hhd, hrg, htp, hql, hqt]
      | some inst =>
        simp only [Option.map_some]
        cases inst with
        | div d a b next =>
          dsimp only
          rw [hrg]
          split_ifs <;> simp [hhd, htp, hql, hqt]
        | loadWitness r next =>
          have hw0 : c₂.wit c₂.head = 0 := by
            dsimp [c₂]; rw [BSSMachine.run_wit]; simp [BSSConfig.init]
          simp [hhd, hrg, htp, hql, hqt, hw0]
        | queryOracle nYes nNo =>
          have hqeq : c₁.currentQuery = c₂.currentQuery := by
            unfold BSSConfig.currentQuery; simp [hql, hqt]
          rw [hqeq]
          simp [hhd, hrg, htp, hqt]
        | _ =>
          simp [hhd, hrg, htp, hql, hqt]

/-! ### Boolean encodings and complexity classes (Definitions 2 and 3) -/

/-- Embed a bitstring `w ∈ {0, 1}^*` into `ℝ^*` via `false ↦ 0, true ↦ 1`. -/
@[expose] def bitsToReals (w : List Bool) : List ℝ :=
  w.map fun b => if b then 1 else 0

/-- `bitsToReals` preserves length. -/
@[simp]
theorem length_bitsToReals (w : List Bool) : (bitsToReals w).length = w.length :=
  List.length_map _

@[simp] theorem bitsToReals_nil : bitsToReals [] = [] := rfl

@[simp] theorem bitsToReals_cons (b : Bool) (w : List Bool) :
    bitsToReals (b :: w) = (if b then (1 : ℝ) else 0) :: bitsToReals w := rfl

@[simp] theorem bitsToReals_getElem (w : List Bool) {i : ℕ} (hi : i < (bitsToReals w).length) :
    (bitsToReals w)[i] = if w[i]'(by simpa using hi) then (1 : ℝ) else 0 := by
  simp [bitsToReals]

theorem bitsToReals_map_eq (w : List Bool) :
    bitsToReals w = w.map fun b => if b then (1 : ℝ) else 0 := rfl

/-- `bitsToReals` is injective. -/
theorem bitsToReals_injective : Function.Injective bitsToReals := by
  intro w₁ w₂ h
  have hlen : w₁.length = w₂.length := by
    simpa [bitsToReals] using congrArg List.length h
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi := congrArg (fun l => l[i]?) h
  simp only [bitsToReals, List.getElem?_map, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at hi
  cases h1 : w₁[i] <;> cases h2 : w₂[i] <;> simp_all

/-- **Full BSS oracle class `P_R^A`**: real languages decided in deterministic polynomial time by a
real BSS machine with oracle `A`. -/
@[expose] def PRWithOracle (A : Set (List ℝ)) : Set (Set (List ℝ)) :=
  {L | ∃ (M : RealBSSMachine) (p : Polynomial ℕ),
    ∀ y : List ℝ,
      (y ∈ L → M.DecidesIn A y (p.eval y.length) true) ∧
      (y ∉ L → M.DecidesIn A y (p.eval y.length) false)}

/-- **Full BSS oracle class `NP_R^A`**: real languages verified in polynomial time by a real BSS
machine with oracle `A` and a real witness vector. -/
@[expose] def NPRWithOracle (A : Set (List ℝ)) : Set (Set (List ℝ)) :=
  {L | ∃ (M : RealBSSMachine) (p : Polynomial ℕ),
    ∀ y : List ℝ, y ∈ L ↔ ∃ z : List ℝ, M.AcceptsIn A y z (p.eval y.length)}

/-- **Definition 2(a) (`BP(P_R^0)`)**: discrete languages decided in algebraic polynomial time by
an oracle-free BSS machine using only rational machine constants. -/
@[expose] def BP_PR0 : Set (Set (List Bool)) :=
  {L | ∃ (M : RationalBSSMachine) (_ : M.IsOracleFree) (p : Polynomial ℕ),
    ∀ w : List Bool,
      (w ∈ L → M.toReal.DecidesIn ∅ (bitsToReals w) (p.eval w.length) true) ∧
      (w ∉ L → M.toReal.DecidesIn ∅ (bitsToReals w) (p.eval w.length) false)}

/-- **Definition 2(b) (`BP(NP_R^0)`)**: discrete languages verified in algebraic polynomial time by
an oracle-free BSS machine using only rational machine constants and a real witness vector. -/
@[expose] def BP_NPR0 : Set (Set (List Bool)) :=
  {L | ∃ (M : RationalBSSMachine) (_ : M.IsOracleFree) (p : Polynomial ℕ),
    ∀ w : List Bool,
      w ∈ L ↔ ∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z (p.eval w.length)}

/-- **Definition 3 (`∃ℝ^A`)**: discrete languages verified in algebraic polynomial time by a
rational-constant `NP_R^0` machine equipped with oracle `A ⊆ ℝ^*`. -/
@[expose] def ExistsRWithOracle (A : Set (List ℝ)) : Set (Set (List Bool)) :=
  {L | ∃ (M : RationalBSSMachine) (p : Polynomial ℕ),
    ∀ w : List Bool,
      w ∈ L ↔ ∃ z : List ℝ, M.toReal.AcceptsIn A (bitsToReals w) z (p.eval w.length)}

/-- `P_R^A ⊆ NP_R^A` for every real oracle `A`. -/
theorem PRWithOracle_subset_NPRWithOracle (A : Set (List ℝ)) :
    PRWithOracle A ⊆ NPRWithOracle A := by
  rintro L ⟨M, p, hM⟩
  refine ⟨M.ignoreWitness, p, fun y => ?_⟩
  constructor
  · intro hy
    refine ⟨[], ?_⟩
    unfold BSSMachine.AcceptsIn
    rw [(M.run_ignoreWitness A y [] (p.eval y.length)).2.2.2.2.2.2]
    exact (hM y).1 hy
  · rintro ⟨z, hz⟩
    unfold BSSMachine.AcceptsIn at hz
    rw [(M.run_ignoreWitness A y z (p.eval y.length)).2.2.2.2.2.2] at hz
    by_contra hny
    have hf := (hM y).2 hny
    unfold BSSMachine.DecidesIn at hf
    rw [hf] at hz
    simp at hz

/-- `BP(P_R^0) ⊆ BP(NP_R^0)`. -/
theorem BP_PR0_subset_BP_NPR0 : BP_PR0 ⊆ BP_NPR0 := by
  rintro L ⟨M, hfree, p, hM⟩
  refine ⟨M.ignoreWitness, M.isOracleFree_ignoreWitness hfree, p, fun w => ?_⟩
  constructor
  · intro hw
    refine ⟨[], ?_⟩
    unfold BSSMachine.AcceptsIn
    rw [M.toReal_ignoreWitness,
      (M.toReal.run_ignoreWitness ∅ (bitsToReals w) [] (p.eval w.length)).2.2.2.2.2.2]
    exact (hM w).1 hw
  · rintro ⟨z, hz⟩
    unfold BSSMachine.AcceptsIn at hz
    rw [M.toReal_ignoreWitness,
      (M.toReal.run_ignoreWitness ∅ (bitsToReals w) z (p.eval w.length)).2.2.2.2.2.2] at hz
    by_contra hnw
    have hf := (hM w).2 hnw
    unfold BSSMachine.DecidesIn at hf
    rw [hf] at hz
    simp at hz

/-- `∃ℝ^∅ = BP(NP_R^0)`. -/
theorem ExistsRWithOracle_empty : ExistsRWithOracle ∅ = BP_NPR0 := by
  ext L
  constructor
  · rintro ⟨M, p, hM⟩
    refine ⟨M.stripOracle, M.isOracleFree_stripOracle, p, fun w => ?_⟩
    rw [hM w]
    refine exists_congr fun z => ?_
    unfold BSSMachine.AcceptsIn
    rw [M.toReal_stripOracle, M.toReal.run_stripOracle_empty]
  · rintro ⟨M, _, p, hM⟩
    exact ⟨M, p, hM⟩

end Papers.arxiv_2502_00680
