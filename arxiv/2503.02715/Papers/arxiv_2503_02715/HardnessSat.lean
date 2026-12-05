module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2503_02715.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Reduction Spine for Theorem 4.4: Exact 3-SAT to Planar Grid 3-SAT

Provides the purely combinatorial reduction pipeline underlying the unconditional
$\mathrm{NP}$-hardness proof of Theorem 4.4 (`\label{thm:hardness}`, `main.tex:182-233`) without
external megatheorems:

1. **Exact 3-SAT $\to$ Bounded `ThreeCNF`** (`cnfToThreeCNF`, `cnfToThreeCNF_isBounded`,
   `cnfToThreeCNF_sat_iff`): indexes the variables of a `Cslib.Logic.PL.CNF ℕ` formula with
   clauses of length `3` into `0, ..., φ.vars.length - 1` via `φ.vars.idxOf`.
2. **3-CNF $\to$ Grid-Embedded Planar 3-SAT** (`PlanarGrid`, `threeCNFToPlanarGrid`,
   `threeCNFToPlanarGrid_sat_iff`): eliminates all wire crossings via the 18-clause planar
   4-corner crossover gadget (`cross`) together with `tapPos`, `tapNeg`, `pass`, and top-row
   clause cells, producing a uniform rectilinear grid of constant-size cells.
-/

public section

namespace Papers.arxiv_2503_02715

section ThreeCNFReduction

/-- A Boolean literal `(var, pos)`, representing `x_var` when `pos = true` and `¬x_var` when
`pos = false`. -/
@[ext] structure Literal where
  /-- Variable index. -/
  var : ℕ
  /-- Polarity (`true` for positive, `false` for negated). -/
  pos : Bool

/-- Evaluate a literal under truth assignment `α : ℕ → Bool`. -/
@[expose]
def evalLit (α : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then α l.var else !α l.var

/-- A 3-literal disjunctive clause. -/
@[ext] structure ThreeClause where
  /-- First literal. -/
  l₁ : Literal
  /-- Second literal. -/
  l₂ : Literal
  /-- Third literal. -/
  l₃ : Literal

/-- Evaluate a 3-literal clause under truth assignment `α`. -/
@[expose]
def evalClause (α : ℕ → Bool) (c : ThreeClause) : Bool :=
  evalLit α c.l₁ || evalLit α c.l₂ || evalLit α c.l₃

/-- A 3-CNF formula with `numVars` variables and clause list `clauses`. -/
@[ext] structure ThreeCNF where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- List of 3-literal clauses. -/
  clauses : List ThreeClause

/-- Every literal in `φ` references a variable strictly below `φ.numVars`. -/
@[expose]
def ThreeCNF.IsBounded (φ : ThreeCNF) : Prop :=
  ∀ c ∈ φ.clauses, c.l₁.var < φ.numVars ∧ c.l₂.var < φ.numVars ∧ c.l₃.var < φ.numVars

/-- Satisfiability of a 3-CNF formula `φ`. -/
@[expose]
def ThreeCNF.Satisfiable (φ : ThreeCNF) : Prop :=
  ∃ α : ℕ → Bool, ∀ c ∈ φ.clauses, evalClause α c = true

/-- Translate a `Cslib.Logic.PL.CNF ℕ` formula whose clauses have length `3` into a bounded
`ThreeCNF` over variables `0, ..., φ.vars.length - 1` by indexing each variable at its first
occurrence in `φ.vars`. -/
def cnfToThreeCNF (φ : Cslib.Logic.PL.CNF ℕ) : ThreeCNF where
  numVars := φ.vars.length
  clauses := φ.map fun c ↦
    let l₁ := c.getD 0 (0, true)
    let l₂ := c.getD 1 (0, true)
    let l₃ := c.getD 2 (0, true)
    ⟨⟨φ.vars.idxOf l₁.1, l₁.2⟩, ⟨φ.vars.idxOf l₂.1, l₂.2⟩, ⟨φ.vars.idxOf l₃.1, l₃.2⟩⟩

/-- Every literal in `cnfToThreeCNF φ` references a variable strictly below
`(cnfToThreeCNF φ).numVars` whenever every clause of `φ` has length `3`. -/
theorem cnfToThreeCNF_isBounded {φ : Cslib.Logic.PL.CNF ℕ} (hlen : ∀ c ∈ φ, c.length = 3) :
    (cnfToThreeCNF φ).IsBounded := by
  intro c' hc'
  simp only [cnfToThreeCNF, List.mem_map] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  have hc3 := hlen c hc
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hc3
  have h1 : l₁.1 ∈ φ.vars :=
    Cslib.Logic.PL.CNF.mem_vars.mpr ⟨[l₁, l₂, l₃], hc, l₁.2, by simp⟩
  have h2 : l₂.1 ∈ φ.vars :=
    Cslib.Logic.PL.CNF.mem_vars.mpr ⟨[l₁, l₂, l₃], hc, l₂.2, by simp⟩
  have h3 : l₃.1 ∈ φ.vars :=
    Cslib.Logic.PL.CNF.mem_vars.mpr ⟨[l₁, l₂, l₃], hc, l₃.2, by simp⟩
  exact ⟨List.idxOf_lt_length_iff.mpr h1, List.idxOf_lt_length_iff.mpr h2,
    List.idxOf_lt_length_iff.mpr h3⟩

/-- A nonempty formula whose clauses all have length `3` has strictly positive variable count. -/
theorem cnfToThreeCNF_numVars_pos {φ : Cslib.Logic.PL.CNF ℕ}
    (hne : φ ≠ []) (hlen : ∀ c ∈ φ, c.length = 3) :
    0 < (cnfToThreeCNF φ).numVars := by
  rcases φ with _ | ⟨c, rest⟩
  · exact absurd rfl hne
  · have hc3 := hlen c List.mem_cons_self
    rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hc3
    have hmem : l₁.1 ∈ Cslib.Logic.PL.CNF.vars ([l₁, l₂, l₃] :: rest) :=
      Cslib.Logic.PL.CNF.mem_vars.mpr ⟨[l₁, l₂, l₃], List.mem_cons_self, l₁.2, by simp⟩
    exact List.length_pos_of_mem hmem

/-- Exact equisatisfiability of `cnfToThreeCNF φ` and `φ` whenever every clause of `φ` has
length `3`. -/
theorem cnfToThreeCNF_sat_iff {φ : Cslib.Logic.PL.CNF ℕ} (hlen : ∀ c ∈ φ, c.length = 3) :
    (cnfToThreeCNF φ).Satisfiable ↔ φ.Satisfiable := by
  have hevalLit : ∀ (α : ℕ → Bool) (l : Cslib.Logic.PL.Literal ℕ),
      evalLit α ⟨φ.vars.idxOf l.1, l.2⟩ = (α (φ.vars.idxOf l.1) == l.2) := by
    intro α ⟨v, b⟩
    cases b <;> rfl
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun v ↦ α (φ.vars.idxOf v), ?_⟩
    rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
    intro c hc
    have hc3 := hlen c hc
    have hcl := hα _ (List.mem_map_of_mem hc)
    rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hc3
    simp only [evalClause, List.getD_cons_zero, List.getD_cons_succ, hevalLit,
      Bool.or_eq_true, beq_iff_eq] at hcl
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
    rcases hcl with (h1 | h2) | h3
    · exact ⟨l₁, by simp, h1⟩
    · exact ⟨l₂, by simp, h2⟩
    · exact ⟨l₃, by simp, h3⟩
  · rintro ⟨σ, hσ⟩
    rw [Cslib.Logic.PL.CNF.eval_eq_true_iff] at hσ
    refine ⟨fun i ↦ σ (φ.vars.getD i 0), fun c' hc' ↦ ?_⟩
    simp only [cnfToThreeCNF, List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    have hc3 := hlen c hc
    have hcl := (Cslib.Logic.PL.Clause.eval_eq_true_iff σ c).mp (hσ c hc)
    rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hc3
    have hget : ∀ l ∈ ([l₁, l₂, l₃] : Cslib.Logic.PL.Clause ℕ),
        φ.vars.getD (φ.vars.idxOf l.1) 0 = l.1 := by
      intro l hl
      have hmem : l.1 ∈ φ.vars := Cslib.Logic.PL.CNF.mem_vars.mpr ⟨[l₁, l₂, l₃], hc, l.2, hl⟩
      have hlt : φ.vars.idxOf l.1 < φ.vars.length := List.idxOf_lt_length_iff.mpr hmem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_idxOf]
    simp only [evalClause, List.getD_cons_zero, List.getD_cons_succ, hevalLit,
      Bool.or_eq_true, beq_iff_eq]
    obtain ⟨l, hl, hval⟩ := hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · left; left; rwa [hget l (by simp)]
    · left; right; rwa [hget l (by simp)]
    · right; rwa [hget l (by simp)]

end ThreeCNFReduction

section PlanarGridFormula

/-- Type of each `(col, row)` grid cell in the planarized 3-SAT grid. -/
inductive CellKind where
  /-- Horizontal pass-through (`H_R ↔ H_L`, ignoring vertical track). -/
  | pass
  /-- Positive literal tap (`H_R ↔ H_L` and `U_T ↔ H_L`). -/
  | tapPos
  /-- Negative literal tap (`H_R ↔ H_L` and `U_T ↔ ¬H_L`). -/
  | tapNeg
  /-- Planar 18-clause crossover (`H_R ↔ H_L` and `U_T ↔ U_B`). -/
  | cross
  deriving DecidableEq

/-- A uniform planar grid 3-SAT instance with `numClauses` top clauses (hence `3 * numClauses`
columns) and `numRows` horizontal variable tracks. -/
structure PlanarGrid where
  /-- Number of top-row 3-clauses `C`. -/
  numClauses : ℕ
  /-- Number of horizontal variable rows `V`. -/
  numRows : ℕ
  /-- Cell kind at `(col, row)` for `col < 3 * numClauses` and `row < numRows`. -/
  cell : Fin (3 * numClauses) → Fin numRows → CellKind

/-- Variables of a `PlanarGrid` instance, corresponding 1-to-1 with the variable cycles in the
geometric construction. -/
inductive GridVar (G : PlanarGrid) where
  /-- Horizontal boundary loop `H(col, row)` on the left edge of cell `(col, row)`. -/
  | h (col : Fin (3 * G.numClauses + 1)) (row : Fin G.numRows)
  /-- Vertical boundary loop `U(col, row)` on the bottom edge of cell `(col, row)`. -/
  | u (col : Fin (3 * G.numClauses)) (row : Fin (G.numRows + 1))
  /-- Interior SW corner loop `α₁` of a `cross` cell `(col, row)`. -/
  | a1 (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
  /-- Interior SE corner loop `α₂` of a `cross` cell `(col, row)`. -/
  | a2 (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
  /-- Interior NE corner loop `α₃` of a `cross` cell `(col, row)`. -/
  | a3 (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
  /-- Interior NW corner loop `α₄` of a `cross` cell `(col, row)`. -/
  | a4 (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
  /-- Interior center loop `u` (used in `cross`, `tapPos`, `tapNeg`, and `pass`). -/
  | mid (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
  /-- Top-clause left lower copy loop `BL_bot(c)`. -/
  | topBLBot (c : Fin G.numClauses)
  /-- Top-clause left upper copy loop `BL_top(c)`. -/
  | topBLTop (c : Fin G.numClauses)
  /-- Top-clause middle copy loop `BM(c)`. -/
  | topBM (c : Fin G.numClauses)
  /-- Top-clause right lower copy loop `BR_bot(c)`. -/
  | topBRBot (c : Fin G.numClauses)
  /-- Top-clause right upper copy loop `BR_top(c)`. -/
  | topBRTop (c : Fin G.numClauses)
  deriving DecidableEq

/-- The 18 planar clauses of a `cross` cell `(a, b, a', b', α₁, α₂, α₃, α₄, u)`. -/
@[expose]
def crossCellSatisfied (a b ap bp a1 a2 a3 a4 u : Bool) : Prop :=
  (!a1 || a) = true ∧ (!a1 || b) = true ∧ (!a || !b || a1) = true ∧
  (!a2 || !ap) = true ∧ (!a2 || b) = true ∧ (ap || !b || a2) = true ∧
  (!a3 || !ap) = true ∧ (!a3 || !bp) = true ∧ (ap || bp || a3) = true ∧
  (!a4 || a) = true ∧ (!a4 || !bp) = true ∧ (!a || bp || a4) = true ∧
  (!a1 || !a2) = true ∧ (!a2 || !a3) = true ∧ (!a3 || !a4) = true ∧ (!a4 || !a1) = true ∧
  (a1 || a2 || u) = true ∧ (!u || a3 || a4) = true

/-- Exact characterization of the 18-clause planar crossover gadget: there exist internal
assignments `(a1, a2, a3, a4, u)` satisfying all 18 clauses iff `ap = a ∧ bp = b`. -/
theorem crossCellSatisfied_iff (a b ap bp : Bool) :
    (∃ a1 a2 a3 a4 u : Bool, crossCellSatisfied a b ap bp a1 a2 a3 a4 u) ↔
      ap = a ∧ bp = b := by
  constructor
  · rintro ⟨a1, a2, a3, a4, u, h⟩
    cases a <;> cases b <;> cases ap <;> cases bp <;>
      cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases u <;>
      simp [crossCellSatisfied] at h ⊢
  · rintro ⟨rfl, rfl⟩
    refine ⟨ap && bp, !ap && bp, !ap && !bp, ap && !bp, !(ap && bp) && !(!ap && bp), ?_⟩
    cases ap <;> cases bp <;> simp [crossCellSatisfied]

/-- Cell-level clause satisfaction predicate for cell `(col, row)` of `G`. -/
@[expose]
def PlanarGrid.CellSatisfied (G : PlanarGrid) (β : GridVar G → Bool)
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) : Prop :=
  let a := β (.h ⟨col.1, by omega⟩ row)
  let b := β (.u col ⟨row.1, by omega⟩)
  let ap := β (.h ⟨col.1 + 1, by omega⟩ row)
  let bp := β (.u col ⟨row.1 + 1, by omega⟩)
  let m := β (.mid col row)
  match G.cell col row with
  | .cross =>
    crossCellSatisfied a b ap bp
      (β (.a1 col row)) (β (.a2 col row)) (β (.a3 col row)) (β (.a4 col row)) m
  | .tapPos =>
    (a || !m) = true ∧ (!a || m) = true ∧
    (!ap || m) = true ∧ (ap || !m) = true ∧
    (!bp || m) = true ∧ (bp || !m) = true
  | .tapNeg =>
    (a || !m) = true ∧ (!a || m) = true ∧
    (!ap || m) = true ∧ (ap || !m) = true ∧
    (!bp || !m) = true ∧ (bp || m) = true
  | .pass =>
    (a || !m) = true ∧ (!a || m) = true ∧
    (!ap || m) = true ∧ (ap || !m) = true

/-- Top-clause satisfaction predicate for clause `c : Fin G.numClauses` of `G`. -/
@[expose]
def PlanarGrid.TopClauseSatisfied (G : PlanarGrid) (β : GridVar G → Bool)
    (c : Fin G.numClauses) : Prop :=
  let u0 := β (.u ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
  let u1 := β (.u ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
  let u2 := β (.u ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
  let blb := β (.topBLBot c)
  let blt := β (.topBLTop c)
  let bm := β (.topBM c)
  let brb := β (.topBRBot c)
  let brt := β (.topBRTop c)
  (u0 || !blb) = true ∧ (!u0 || blb) = true ∧
  (blb || !blt) = true ∧ (!blb || blt) = true ∧
  (u1 || !bm) = true ∧ (!u1 || bm) = true ∧
  (u2 || !brb) = true ∧ (!u2 || brb) = true ∧
  (brb || !brt) = true ∧ (!brb || brt) = true ∧
  (blt || bm || brt) = true

/-- Satisfiability of a `PlanarGrid` formula. -/
@[expose]
def PlanarGrid.Satisfiable (G : PlanarGrid) : Prop :=
  ∃ β : GridVar G → Bool,
    (∀ col row, G.CellSatisfied β col row) ∧
    (∀ c, G.TopClauseSatisfied β c)

/-- Extract the literal targeted by column `col` (`col = 3 * c + t`) of a `ThreeCNF` formula. -/
@[expose]
def threeCNFColLiteral (φ : ThreeCNF) (col : ℕ) : Literal :=
  let cl := φ.clauses.getD (col / 3) ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩
  match col % 3 with
  | 0 => cl.l₁
  | 1 => cl.l₂
  | _ => cl.l₃

/-- Convert any `ThreeCNF` formula `φ` into a uniform `PlanarGrid` formula. -/
@[expose]
def threeCNFToPlanarGrid (φ : ThreeCNF) : PlanarGrid where
  numClauses := φ.clauses.length
  numRows := φ.numVars
  cell col row :=
    let lit := threeCNFColLiteral φ col.1
    if row.1 < lit.var then .pass
    else if row.1 = lit.var then (if lit.pos then .tapPos else .tapNeg)
    else .cross

/-- Soundness and completeness of `threeCNFToPlanarGrid` for bounded 3-CNF formulas. -/
theorem threeCNFToPlanarGrid_sat_iff {φ : ThreeCNF} (hb : φ.IsBounded) :
    (threeCNFToPlanarGrid φ).Satisfiable ↔ φ.Satisfiable := by
  let G := threeCNFToPlanarGrid φ
  have hGc : G.numClauses = φ.clauses.length := rfl
  have hGr : G.numRows = φ.numVars := rfl
  have hGc' : (threeCNFToPlanarGrid φ).numClauses = φ.clauses.length := rfl
  have hGr' : (threeCNFToPlanarGrid φ).numRows = φ.numVars := rfl
  have hcol_lit : ∀ (c : Fin φ.clauses.length),
      threeCNFColLiteral φ (3 * c.1) = (φ.clauses[c.1]'c.2).l₁ ∧
      threeCNFColLiteral φ (3 * c.1 + 1) = (φ.clauses[c.1]'c.2).l₂ ∧
      threeCNFColLiteral φ (3 * c.1 + 2) = (φ.clauses[c.1]'c.2).l₃ := by
    intro c
    have hd0 : (3 * c.1) / 3 = c.1 := by omega
    have hd1 : (3 * c.1 + 1) / 3 = c.1 := by omega
    have hd2 : (3 * c.1 + 2) / 3 = c.1 := by omega
    have hm0 : (3 * c.1) % 3 = 0 := by omega
    have hm1 : (3 * c.1 + 1) % 3 = 1 := by omega
    have hm2 : (3 * c.1 + 2) % 3 = 2 := by omega
    have hget : φ.clauses.getD c.1 ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩ = φ.clauses[c.1]'c.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.2, Option.getD_some]
    exact ⟨by dsimp only [threeCNFColLiteral]; rw [hd0, hm0, hget]; rfl,
      by dsimp only [threeCNFColLiteral]; rw [hd1, hm1, hget]; rfl,
      by dsimp only [threeCNFColLiteral]; rw [hd2, hm2, hget]; rfl⟩
  have hlit_lt : ∀ col : Fin (3 * φ.clauses.length),
      (threeCNFColLiteral φ col.1).var < φ.numVars := by
    intro col
    have hc : col.1 / 3 < φ.clauses.length := by omega
    have hmem : φ.clauses[col.1 / 3]'hc ∈ φ.clauses := List.getElem_mem hc
    have hbd := hb _ hmem
    have hget : φ.clauses.getD (col.1 / 3) ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩ =
        φ.clauses[col.1 / 3]'hc := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    dsimp only [threeCNFColLiteral]; rw [hget]
    rcases (by omega : col.1 % 3 = 0 ∨ col.1 % 3 = 1 ∨ col.1 % 3 = 2) with h0 | h1 | h2
    · rw [h0]; exact hbd.1
    · rw [h1]; exact hbd.2.1
    · rw [h2]; exact hbd.2.2
  constructor
  · rintro ⟨β, hcells, htops⟩
    let α : ℕ → Bool := fun v ↦
      if hv : v < φ.numVars then β (.h ⟨0, by omega⟩ ⟨v, hv⟩) else false
    have hH_const : ∀ (col : Fin (3 * G.numClauses + 1)) (row : Fin G.numRows),
        β (.h col row) = α row.1 := by
      rintro ⟨c, hc⟩ row
      induction c with
      | zero => simp only [α, show row.1 < φ.numVars by omega, ↓reduceDIte]; rfl
      | succ c ih =>
        have hstep := hcells ⟨c, by omega⟩ row
        have hprev := ih (by omega)
        have heq : β (.h ⟨c + 1, hc⟩ row) = β (.h ⟨c, by omega⟩ row) := by
          dsimp only [PlanarGrid.CellSatisfied] at hstep
          cases hk : G.cell ⟨c, by omega⟩ row
          · rw [hk] at hstep
            cases ha : β (.h ⟨c, by omega⟩ row) <;> cases hap : β (.h ⟨c + 1, hc⟩ row) <;>
              cases hm : β (.mid ⟨c, by omega⟩ row) <;> simp_all
          · rw [hk] at hstep
            cases ha : β (.h ⟨c, by omega⟩ row) <;> cases hap : β (.h ⟨c + 1, hc⟩ row) <;>
              cases hm : β (.mid ⟨c, by omega⟩ row) <;> simp_all
          · rw [hk] at hstep
            cases ha : β (.h ⟨c, by omega⟩ row) <;> cases hap : β (.h ⟨c + 1, hc⟩ row) <;>
              cases hm : β (.mid ⟨c, by omega⟩ row) <;> simp_all
          · rw [hk] at hstep
            exact ((crossCellSatisfied_iff _ _ _ _).mp ⟨_, _, _, _, _, hstep⟩).1
        exact heq.trans hprev
    have hU_val : ∀ (col : Fin (3 * G.numClauses)) (r : ℕ) (hr : r ≤ G.numRows),
        (threeCNFColLiteral φ col.1).var < r →
        β (.u col ⟨r, by omega⟩) = evalLit α (threeCNFColLiteral φ col.1) := by
      intro col r
      induction r with
      | zero => intro _ hlt; omega
      | succ r ih =>
        intro hr hlt
        let lit := threeCNFColLiteral φ col.1
        have hlit_var : lit.var = (threeCNFColLiteral φ col.1).var := rfl
        have hstep := hcells col ⟨r, by omega⟩
        have hHr := hH_const ⟨col.1, by omega⟩ ⟨r, by omega⟩
        by_cases heq : r = lit.var
        · have hcell_eq : G.cell col ⟨r, by omega⟩ =
              if lit.pos then .tapPos else .tapNeg := by
            simp [G, threeCNFToPlanarGrid, lit, heq]
          dsimp only [PlanarGrid.CellSatisfied] at hstep
          rw [hcell_eq, hHr] at hstep
          dsimp only at hstep
          cases hpos : lit.pos
          · rw [hpos] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            dsimp only [evalLit]; rw [hpos, ← heq]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases ha : α r <;> cases hbp : β (.u col ⟨r + 1, by omega⟩) <;>
              cases hm : β (.mid col ⟨r, by omega⟩) <;> simp_all
          · rw [hpos] at hstep; simp only [↓reduceIte] at hstep
            dsimp only [evalLit]; rw [hpos, ← heq]; simp only [↓reduceIte]
            cases ha : α r <;> cases hbp : β (.u col ⟨r + 1, by omega⟩) <;>
              cases hm : β (.mid col ⟨r, by omega⟩) <;> simp_all
        · have hgt : lit.var < r := by omega
          have hcell_eq : G.cell col ⟨r, by omega⟩ = .cross := by
            have hn1 : ¬ (r < lit.var) := by omega
            have hn2 : ¬ (r = lit.var) := heq
            simp [G, threeCNFToPlanarGrid, lit, hn1, hn2]
          dsimp only [PlanarGrid.CellSatisfied] at hstep
          rw [hcell_eq] at hstep
          have hbp := ((crossCellSatisfied_iff _ _ _ _).mp ⟨_, _, _, _, _, hstep⟩).2
          exact hbp.trans (ih (by omega) hgt)
    refine ⟨α, fun cl hcl ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcl
    have ht := htops ⟨c, hc⟩
    dsimp only [PlanarGrid.TopClauseSatisfied] at ht
    have hu0 := hU_val ⟨3 * c, by omega⟩ G.numRows le_rfl (hlit_lt ⟨3 * c, by omega⟩)
    have hu1 := hU_val ⟨3 * c + 1, by omega⟩ G.numRows le_rfl (hlit_lt ⟨3 * c + 1, by omega⟩)
    have hu2 := hU_val ⟨3 * c + 2, by omega⟩ G.numRows le_rfl (hlit_lt ⟨3 * c + 2, by omega⟩)
    obtain ⟨hl1, hl2, hl3⟩ := hcol_lit ⟨c, hc⟩
    rw [hl1] at hu0; rw [hl2] at hu1; rw [hl3] at hu2
    dsimp only [evalClause]
    rw [← hu0, ← hu1, ← hu2]
    have hiff : ∀ x y : Bool, (x || !y) = true → (!x || y) = true → x = y := by
      intro x y h1 h2; cases x <;> cases y <;> simp_all
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hclause⟩ := ht
    have hblb := hiff _ _ e1 e2
    have hblt := hiff _ _ e3 e4
    have hbm := hiff _ _ e5 e6
    have hbrb := hiff _ _ e7 e8
    have hbrt := hiff _ _ e9 e10
    rw [hblb, hblt, hbm, hbrb, hbrt]
    exact hclause
  · rintro ⟨α, hα⟩
    let uVal (col : Fin (3 * G.numClauses)) (row : Fin (G.numRows + 1)) : Bool :=
      let lit := threeCNFColLiteral φ col.1
      if lit.var < row.1 then evalLit α lit else false
    let β : GridVar G → Bool
      | .h _ row => α row.1
      | .u col row => uVal col row
      | .a1 col row => α row.1 && uVal col ⟨row.1, by omega⟩
      | .a2 col row => !α row.1 && uVal col ⟨row.1, by omega⟩
      | .a3 col row => !α row.1 && !uVal col ⟨row.1, by omega⟩
      | .a4 col row => α row.1 && !uVal col ⟨row.1, by omega⟩
      | .mid col row =>
        match G.cell col row with
        | .cross => !(α row.1 && uVal col ⟨row.1, by omega⟩) &&
            !(!α row.1 && uVal col ⟨row.1, by omega⟩)
        | _ => α row.1
      | .topBLBot c => uVal ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
      | .topBLTop c => uVal ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
      | .topBM c => uVal ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
      | .topBRBot c => uVal ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
      | .topBRTop c => uVal ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
    refine ⟨β, fun col row ↦ ?_, fun c ↦ ?_⟩
    · let lit := threeCNFColLiteral φ col.1
      dsimp only [PlanarGrid.CellSatisfied]
      by_cases hlt : row.1 < lit.var
      · have hck : G.cell col row = .pass := by simp [G, threeCNFToPlanarGrid, lit, hlt]
        rw [hck]; dsimp only [β]; rw [hck]; cases α row.1 <;> simp
      · by_cases heq : row.1 = lit.var
        · have hubp : uVal col ⟨row.1 + 1, by omega⟩ = evalLit α lit := by
            simp [uVal, lit, heq]
          cases hpos : lit.pos
          · have hck : G.cell col row = .tapNeg := by
              simp [G, threeCNFToPlanarGrid, lit, heq, hpos]
            rw [hck]; dsimp only [β]; rw [hck, hubp]; dsimp only [evalLit]
            rw [hpos, ← heq]; cases α row.1 <;> simp
          · have hck : G.cell col row = .tapPos := by
              simp [G, threeCNFToPlanarGrid, lit, heq, hpos]
            rw [hck]; dsimp only [β]; rw [hck, hubp]; dsimp only [evalLit]
            rw [hpos, ← heq]; cases α row.1 <;> simp
        · have hgt : lit.var < row.1 := by omega
          have hck : G.cell col row = .cross := by
            simp [G, threeCNFToPlanarGrid, lit, hlt, heq]
          have hub_eq : uVal col ⟨row.1 + 1, by omega⟩ = uVal col ⟨row.1, by omega⟩ := by
            simp [uVal, lit, hgt, show lit.var < row.1 + 1 by omega]
          rw [hck]; dsimp only [β]; rw [hck, hub_eq]
          cases α row.1 <;> cases uVal col ⟨row.1, by omega⟩ <;> simp [crossCellSatisfied]
    · dsimp only [PlanarGrid.TopClauseSatisfied, β]
      have hl0 := hlit_lt ⟨3 * c.1, by omega⟩
      have hl1 := hlit_lt ⟨3 * c.1 + 1, by omega⟩
      have hl2 := hlit_lt ⟨3 * c.1 + 2, by omega⟩
      obtain ⟨h0, h1, h2⟩ := hcol_lit c
      have hu0 : uVal ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ =
          evalLit α (φ.clauses[c.1]'c.2).l₁ := by
        dsimp only at hl0; rw [h0] at hl0; simp only [uVal, G, threeCNFToPlanarGrid, h0, hl0,
          ↓reduceIte]
        rfl
      have hu1 : uVal ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ =
          evalLit α (φ.clauses[c.1]'c.2).l₂ := by
        dsimp only at hl1; rw [h1] at hl1; simp only [uVal, G, threeCNFToPlanarGrid, h1, hl1,
          ↓reduceIte]
        rfl
      have hu2 : uVal ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ =
          evalLit α (φ.clauses[c.1]'c.2).l₃ := by
        dsimp only at hl2; rw [h2] at hl2; simp only [uVal, G, threeCNFToPlanarGrid, h2, hl2,
          ↓reduceIte]
        rfl
      have hsat_c : evalClause α (φ.clauses[c.1]'c.2) = true := hα _ (List.getElem_mem c.2)
      rw [hu0, hu1, hu2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsat_c⟩ <;>
        first | (cases evalLit α (φ.clauses[c.1]'c.2).l₁ <;> decide)
              | (cases evalLit α (φ.clauses[c.1]'c.2).l₂ <;> decide)
              | (cases evalLit α (φ.clauses[c.1]'c.2).l₃ <;> decide)

end PlanarGridFormula


section SemanticAPI

/-- Clause count of `threeCNFToPlanarGrid φ`. -/
theorem threeCNFToPlanarGrid_numClauses (φ : ThreeCNF) :
    (threeCNFToPlanarGrid φ).numClauses = φ.clauses.length := rfl

/-- Row count of `threeCNFToPlanarGrid φ`. -/
theorem threeCNFToPlanarGrid_numRows (φ : ThreeCNF) :
    (threeCNFToPlanarGrid φ).numRows = φ.numVars := rfl

/-- Cell kind formula for `threeCNFToPlanarGrid φ`. -/
theorem threeCNFToPlanarGrid_cell (φ : ThreeCNF) (col : Fin (3 * φ.clauses.length))
    (row : Fin φ.numVars) :
    (threeCNFToPlanarGrid φ).cell col row =
      let lit := threeCNFColLiteral φ col.1
      if row.1 < lit.var then .pass
      else if row.1 = lit.var then (if lit.pos then .tapPos else .tapNeg)
      else .cross := rfl

/-- Column literal extraction formula for `threeCNFColLiteral`. -/
theorem threeCNFColLiteral_eq (φ : ThreeCNF) (col : ℕ) :
    threeCNFColLiteral φ col =
      let cl := φ.clauses.getD (col / 3) ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩
      match col % 3 with
      | 0 => cl.l₁
      | 1 => cl.l₂
      | _ => cl.l₃ := rfl

/-- Variable count of `cnfToThreeCNF φ`. -/
theorem cnfToThreeCNF_numVars (φ : Cslib.Logic.PL.CNF ℕ) :
    (cnfToThreeCNF φ).numVars = φ.vars.length := by
  rfl

/-- Clause count of `cnfToThreeCNF φ`. -/
theorem cnfToThreeCNF_clauses_length (φ : Cslib.Logic.PL.CNF ℕ) :
    (cnfToThreeCNF φ).clauses.length = φ.length := by
  exact List.length_map _

/-- Clause extraction formula for `cnfToThreeCNF φ`. -/
theorem cnfToThreeCNF_clauses_getD (φ : Cslib.Logic.PL.CNF ℕ) {idx : ℕ} (hidx : idx < φ.length) :
    (cnfToThreeCNF φ).clauses.getD idx ⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩ =
      let c := φ.getD idx []
      let l₁ := c.getD 0 (0, true)
      let l₂ := c.getD 1 (0, true)
      let l₃ := c.getD 2 (0, true)
      ⟨⟨φ.vars.idxOf l₁.1, l₁.2⟩, ⟨φ.vars.idxOf l₂.1, l₂.2⟩, ⟨φ.vars.idxOf l₃.1, l₃.2⟩⟩ := by
  dsimp only [cnfToThreeCNF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx), Option.getD_some,
    List.getElem_map]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

/-- Explicit `PlanarGrid.CellSatisfied` characterization by `G.cell col row`. -/
theorem PlanarGrid.cellSatisfied_iff (G : PlanarGrid) (β : GridVar G → Bool)
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    G.CellSatisfied β col row ↔
      let a := β (.h ⟨col.1, by omega⟩ row)
      let b := β (.u col ⟨row.1, by omega⟩)
      let ap := β (.h ⟨col.1 + 1, by omega⟩ row)
      let bp := β (.u col ⟨row.1 + 1, by omega⟩)
      let m := β (.mid col row)
      match G.cell col row with
      | .cross =>
        (!β (.a1 col row) || a) = true ∧ (!β (.a1 col row) || b) = true ∧
        (!a || !b || β (.a1 col row)) = true ∧
        (!β (.a2 col row) || !ap) = true ∧ (!β (.a2 col row) || b) = true ∧
        (ap || !b || β (.a2 col row)) = true ∧
        (!β (.a3 col row) || !ap) = true ∧ (!β (.a3 col row) || !bp) = true ∧
        (ap || bp || β (.a3 col row)) = true ∧
        (!β (.a4 col row) || a) = true ∧ (!β (.a4 col row) || !bp) = true ∧
        (!a || bp || β (.a4 col row)) = true ∧
        (!β (.a1 col row) || !β (.a2 col row)) = true ∧
        (!β (.a2 col row) || !β (.a3 col row)) = true ∧
        (!β (.a3 col row) || !β (.a4 col row)) = true ∧
        (!β (.a4 col row) || !β (.a1 col row)) = true ∧
        (β (.a1 col row) || β (.a2 col row) || m) = true ∧
        (!m || β (.a3 col row) || β (.a4 col row)) = true
      | .tapPos =>
        (a || !m) = true ∧ (!a || m) = true ∧
        (!ap || m) = true ∧ (ap || !m) = true ∧
        (!bp || m) = true ∧ (bp || !m) = true
      | .tapNeg =>
        (a || !m) = true ∧ (!a || m) = true ∧
        (!ap || m) = true ∧ (ap || !m) = true ∧
        (!bp || !m) = true ∧ (bp || m) = true
      | .pass =>
        (a || !m) = true ∧ (!a || m) = true ∧
        (!ap || m) = true ∧ (ap || !m) = true := by
  dsimp only [PlanarGrid.CellSatisfied, crossCellSatisfied]
  rfl

/-- Explicit `PlanarGrid.TopClauseSatisfied` characterization. -/
theorem PlanarGrid.topClauseSatisfied_iff (G : PlanarGrid) (β : GridVar G → Bool)
    (c : Fin G.numClauses) :
    G.TopClauseSatisfied β c ↔
      let u0 := β (.u ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
      let u1 := β (.u ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
      let u2 := β (.u ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩)
      let blb := β (.topBLBot c)
      let blt := β (.topBLTop c)
      let bm := β (.topBM c)
      let brb := β (.topBRBot c)
      let brt := β (.topBRTop c)
      (u0 || !blb) = true ∧ (!u0 || blb) = true ∧
      (blb || !blt) = true ∧ (!blb || blt) = true ∧
      (u1 || !bm) = true ∧ (!u1 || bm) = true ∧
      (u2 || !brb) = true ∧ (!u2 || brb) = true ∧
      (brb || !brt) = true ∧ (!brb || brt) = true ∧
      (blt || bm || brt) = true := Iff.rfl

end SemanticAPI

end Papers.arxiv_2503_02715
