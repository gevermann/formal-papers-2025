module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Carcassonne Computer: Weighted Circuits, King's Graph Compilation, and Weight Decomposition

This module formalizes Sections 3.2 and the first half of Section 3.3 of
*Quantum Approaches to the Quadratic Assignment Problem* (`arXiv:2505.00182`):

- **Section 3.2 (`sec:tiles-tiles`)**: Square tile edges (`Edge`), `CircuitTile` with truth tables,
  weights, and restriction/bias decorations, and `WeightedCircuit` assemblies on `ℤ × ℤ` together
  with `WeightedCircuit.toCBOP`.
- **Section 3.3 (`sec:tiles-compile`)**: `CompiledTile` (`4 × 4` king's graph box with unique
  non-corner connecting vertices and no other boundary vertices), `CompiledCircuit` (genuine
  Euclidean unit disk graph via `isUnitDiskGraph_kingGraph_induce`), connecting/internal vertices,
  closed circuits, wire assignments `x(S)`, and circuit weight `w_circ(S, G_C)`.
- **Main results**:
  - `kingGraph_globalCoord_adj_of_ne`: exact cross-tile adjacency characterization in the
    `4m × 4n` king's graph.
  - `circuitWeight_split`: **Lemma 3.2** (`lem:weight`, `main.tex:486-506`), decomposing
    `w_circ(S, G_C)` across any subcircuit split `C = C₁ ⊔ C₂`.
  - `circuitWeight_eq_sum_tiles`: multi-tile decomposition of `w_circ(S, G_C)` over individual
    tiles and shared internal wire edges.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Tile Edges and Grid Neighbors -/

/-- The four edges of a square circuit tile, numbered counterclockwise from the right edge
(`1 = right`, `2 = top`, `3 = left`, `4 = bottom`; Section 3.2, `main.tex:275`, `main.tex:475-476`).
-/
inductive Edge : Type
  /-- Edge 1 (right). -/
  | right
  /-- Edge 2 (top). -/
  | top
  /-- Edge 3 (left). -/
  | left
  /-- Edge 4 (bottom). -/
  | bottom
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Edge`. -/
instance instFintypeEdge : Fintype Edge where
  elems := {.right, .top, .left, .bottom}
  complete e := by cases e <;> simp

/-- The opposite edge across a shared boundary between two adjacent square tiles. -/
@[expose]
def Edge.opp : Edge → Edge
  | .right => .left
  | .top => .bottom
  | .left => .right
  | .bottom => .top

@[simp] theorem Edge.opp_right : Edge.opp .right = .left := rfl
@[simp] theorem Edge.opp_top : Edge.opp .top = .bottom := rfl
@[simp] theorem Edge.opp_left : Edge.opp .left = .right := rfl
@[simp] theorem Edge.opp_bottom : Edge.opp .bottom = .top := rfl

@[simp]
theorem Edge.opp_opp (e : Edge) : e.opp.opp = e := by
  cases e <;> rfl

theorem Edge.opp_ne (e : Edge) : e.opp ≠ e := by
  cases e <;> decide

theorem Edge.opp_injective : Function.Injective Edge.opp := by
  intro a b h
  have := congrArg Edge.opp h
  simpa using this

/-- The unit grid displacement in `ℤ × ℤ` moving across edge `e`. -/
@[expose]
def Edge.step : Edge → ℤ × ℤ
  | .right => (1, 0)
  | .top => (0, 1)
  | .left => (-1, 0)
  | .bottom => (0, -1)

/-- The adjacent grid cell across edge `e` from cell `p`. -/
@[expose]
def Edge.neighbor (p : ℤ × ℤ) (e : Edge) : ℤ × ℤ :=
  (p.1 + e.step.1, p.2 + e.step.2)

@[simp] theorem Edge.neighbor_right (p : ℤ × ℤ) : Edge.neighbor p .right = (p.1 + 1, p.2) := by
  simp [Edge.neighbor, Edge.step]
@[simp] theorem Edge.neighbor_top (p : ℤ × ℤ) : Edge.neighbor p .top = (p.1, p.2 + 1) := by
  simp [Edge.neighbor, Edge.step]
@[simp] theorem Edge.neighbor_left (p : ℤ × ℤ) : Edge.neighbor p .left = (p.1 - 1, p.2) := by
  simp [Edge.neighbor, Edge.step]; ring
@[simp] theorem Edge.neighbor_bottom (p : ℤ × ℤ) : Edge.neighbor p .bottom = (p.1, p.2 - 1) := by
  simp [Edge.neighbor, Edge.step]; ring

@[simp]
theorem Edge.neighbor_opp (p : ℤ × ℤ) (e : Edge) :
    Edge.neighbor (Edge.neighbor p e) e.opp = p := by
  rcases p with ⟨x, y⟩; cases e <;> simp

theorem Edge.neighbor_ne (p : ℤ × ℤ) (e : Edge) : Edge.neighbor p e ≠ p := by
  rcases p with ⟨x, y⟩; cases e <;> simp

theorem Edge.neighbor_inj_edge (p : ℤ × ℤ) {e₁ e₂ : Edge}
    (h : Edge.neighbor p e₁ = Edge.neighbor p e₂) : e₁ = e₂ := by
  rcases p with ⟨x, y⟩; cases e₁ <;> cases e₂ <;> simp at h ⊢ <;> omega

/-- Wire value determined by membership `inS` of the connecting vertex on edge `e`
(Section 3.3, `main.tex:475-476`):
- edges `right` (1) and `bottom` (4): `x = 1` iff `v ∈ S`;
- edges `top` (2) and `left` (3): `x = 0` iff `v ∈ S`. -/
@[expose]
def Edge.wireVal (e : Edge) (inS : Bool) : Bool :=
  match e with
  | .right | .bottom => inS
  | .top | .left => !inS

@[simp] theorem Edge.wireVal_right (b : Bool) : Edge.wireVal .right b = b := rfl
@[simp] theorem Edge.wireVal_top (b : Bool) : Edge.wireVal .top b = !b := rfl
@[simp] theorem Edge.wireVal_left (b : Bool) : Edge.wireVal .left b = !b := rfl
@[simp] theorem Edge.wireVal_bottom (b : Bool) : Edge.wireVal .bottom b = b := rfl

@[simp]
theorem Edge.wireVal_opp (e : Edge) (b : Bool) : e.opp.wireVal b = !(e.wireVal b) := by
  cases e <;> cases b <;> rfl

theorem Edge.wireVal_eq_opp_iff (e : Edge) (b₁ b₂ : Bool) :
    e.wireVal b₁ = e.opp.wireVal b₂ ↔ b₁ = !b₂ := by
  cases e <;> cases b₁ <;> cases b₂ <;> decide

/-! ### Section 3.2: Circuit Tiles and Weighted Circuits -/

/-- A square circuit tile specified by its wire edges `wires ⊆ {1, 2, 3, 4}`, truth table `valid`,
and row weight function `weight` (Section 3.2, `main.tex:268-348`). -/
@[ext]
structure CircuitTile where
  /-- The subset of edges of the tile that carry a wire. -/
  wires : Finset Edge
  /-- The set of valid wire assignments (truth table), depending only on edges in `wires`. -/
  validSet : Set (Edge → Bool)
  /-- `validSet` depends only on the values assigned to edges in `wires`. -/
  valid_congr : ∀ a b : Edge → Bool, (∀ e ∈ wires, a e = b e) → (a ∈ validSet ↔ b ∈ validSet)
  /-- The bias weight applied to each assignment, depending only on edges in `wires`. -/
  weight : (Edge → Bool) → ℝ
  /-- `weight` depends only on the values assigned to edges in `wires`. -/
  weight_congr : ∀ a b : Edge → Bool, (∀ e ∈ wires, a e = b e) → weight a = weight b

/-- Validity predicate for a wire assignment on a `CircuitTile`. -/
@[expose]
def CircuitTile.valid (T : CircuitTile) (a : Edge → Bool) : Prop :=
  a ∈ T.validSet

@[simp] theorem CircuitTile.valid_iff (T : CircuitTile) (a : Edge → Bool) :
    T.valid a ↔ a ∈ T.validSet := Iff.rfl

/-- Apply a restriction decoration deleting a specific truth-table row `row` from a tile
(Section 3.2, `main.tex:346`). -/
def CircuitTile.restrictRow (T : CircuitTile) (row : Edge → Bool) : CircuitTile where
  wires := T.wires
  validSet := {a | T.valid a ∧ ¬ (∀ e ∈ T.wires, a e = row e)}
  valid_congr a b hab := by
    have hv := T.valid_congr a b hab
    have hr : (∀ e ∈ T.wires, a e = row e) ↔ (∀ e ∈ T.wires, b e = row e) :=
      ⟨fun h e he ↦ (hab e he).symm.trans (h e he),
       fun h e he ↦ (hab e he).trans (h e he)⟩
    exact and_congr hv (not_congr hr)
  weight := T.weight
  weight_congr := T.weight_congr

/-- Apply a bias decoration adding weight `w` whenever a tile's wire values match `row`
(Section 3.2, `main.tex:347`). -/
def CircuitTile.addBiasRow (T : CircuitTile) (row : Edge → Bool) (w : ℝ) : CircuitTile where
  wires := T.wires
  validSet := T.validSet
  valid_congr := T.valid_congr
  weight a := T.weight a + if ∀ e ∈ T.wires, a e = row e then w else 0
  weight_congr a b hab := by
    have hw := T.weight_congr a b hab
    have hr : (∀ e ∈ T.wires, a e = row e) ↔ (∀ e ∈ T.wires, b e = row e) :=
      ⟨fun h e he ↦ (hab e he).symm.trans (h e he),
       fun h e he ↦ (hab e he).trans (h e he)⟩
    simp only [hw, hr]

/-- A weighted circuit assembled from tiles placed on a finite subset of the 2D integer grid,
connecting wires to wires and empty edges to empty edges (Section 3.2, `main.tex:407-410`). -/
@[ext]
structure WeightedCircuit where
  /-- The finite set of grid cells occupied by tiles of the circuit. -/
  cells : Finset (ℤ × ℤ)
  /-- The circuit tile placed at each grid cell. -/
  tile : ℤ × ℤ → CircuitTile
  /-- Adjacent tiles in the circuit match wires to wires and empty edges to empty edges. -/
  wire_match :
    ∀ p ∈ cells, ∀ e : Edge, Edge.neighbor p e ∈ cells →
      (e ∈ (tile p).wires ↔ e.opp ∈ (tile (Edge.neighbor p e)).wires)

/-- The subcircuit of `C` induced on a subset `S ⊆ C.cells`. -/
@[expose, simps]
def WeightedCircuit.restrict (C : WeightedCircuit) (S : Finset (ℤ × ℤ))
    (hS : S ⊆ C.cells) : WeightedCircuit where
  cells := S
  tile := C.tile
  wire_match p hp e hq := C.wire_match p (hS hp) e (hS hq)

/-- The single-tile subcircuit of `C` at cell `p ∈ C.cells`. -/
@[expose]
def WeightedCircuit.tileSubcircuit (C : WeightedCircuit) (p : ℤ × ℤ) (hp : p ∈ C.cells) :
    WeightedCircuit :=
  C.restrict {p} (Finset.singleton_subset_iff.mpr hp)

@[simp] theorem WeightedCircuit.tileSubcircuit_cells (C : WeightedCircuit) (p : ℤ × ℤ)
    (hp : p ∈ C.cells) : (C.tileSubcircuit p hp).cells = {p} := rfl
@[simp] theorem WeightedCircuit.tileSubcircuit_tile (C : WeightedCircuit) (p : ℤ × ℤ)
    (hp : p ∈ C.cells) : (C.tileSubcircuit p hp).tile = C.tile := rfl

/-- The type of tile-wire variables `(p, e)` of a weighted circuit `C`, where `p ∈ C.cells` and
`e ∈ (C.tile p).wires` (Section 3.2, `main.tex:410`). -/
abbrev WireId (C : WeightedCircuit) : Type :=
  { pe : (ℤ × ℤ) × Edge // pe.1 ∈ C.cells ∧ pe.2 ∈ (C.tile pe.1).wires }

/-- Read the local edge assignment on tile `p ∈ C.cells` from a circuit wire assignment `x`. -/
def WeightedCircuit.tileEval (C : WeightedCircuit) (x : WireId C → Bool)
    (p : ℤ × ℤ) (hp : p ∈ C.cells) : Edge → Bool :=
  fun e ↦ if he : e ∈ (C.tile p).wires then x ⟨(p, e), hp, he⟩ else false

theorem WeightedCircuit.tileEval_apply (C : WeightedCircuit) (x : WireId C → Bool)
    (p : ℤ × ℤ) (hp : p ∈ C.cells) (e : Edge) :
    C.tileEval x p hp e = if he : e ∈ (C.tile p).wires then x ⟨(p, e), hp, he⟩ else false := by
  rfl

theorem WeightedCircuit.tileEval_of_mem (C : WeightedCircuit) (x : WireId C → Bool)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) {e : Edge} (he : e ∈ (C.tile p).wires) :
    C.tileEval x p hp e = x ⟨(p, e), hp, he⟩ := by
  simp [WeightedCircuit.tileEval, he]

/-- A valid assignment to a weighted circuit `C` satisfies every tile's truth table and assigns
equal values to every pair of connected wires across shared tile edges
(Section 3.2, `main.tex:408`). -/
def WeightedCircuit.IsValidAssignment (C : WeightedCircuit) (x : WireId C → Bool) : Prop :=
  (∀ p (hp : p ∈ C.cells), (C.tile p).valid (C.tileEval x p hp)) ∧
  (∀ p (hp : p ∈ C.cells) (e : Edge) (he : e ∈ (C.tile p).wires)
      (hq : Edge.neighbor p e ∈ C.cells),
    x ⟨(p, e), hp, he⟩ =
      x ⟨(Edge.neighbor p e, e.opp), hq, (C.wire_match p hp e hq).mp he⟩)

theorem WeightedCircuit.isValidAssignment_iff (C : WeightedCircuit) (x : WireId C → Bool) :
    C.IsValidAssignment x ↔
      (∀ p (hp : p ∈ C.cells), (C.tile p).valid (C.tileEval x p hp)) ∧
      (∀ p (hp : p ∈ C.cells) (e : Edge) (he : e ∈ (C.tile p).wires)
          (hq : Edge.neighbor p e ∈ C.cells),
        x ⟨(p, e), hp, he⟩ =
          x ⟨(Edge.neighbor p e, e.opp), hq, (C.wire_match p hp e hq).mp he⟩) := by
  rfl

/-- The weight of an assignment `x` to a weighted circuit `C`: the sum of tile weights across all
tiles of `C` (Section 3.2, `main.tex:408`). -/
def WeightedCircuit.assignmentWeight (C : WeightedCircuit) (x : WireId C → Bool) : ℝ :=
  ∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval x p.1 p.2)

theorem WeightedCircuit.assignmentWeight_eq_sum (C : WeightedCircuit) (x : WireId C → Bool) :
    C.assignmentWeight x = ∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval x p.1 p.2) := by
  rfl

/-- The constrained binary optimization problem `A_C` naturally defined by a weighted circuit `C`
(Section 3.2, `main.tex:410`). -/
def WeightedCircuit.toCBOP (C : WeightedCircuit) : CBOP (WireId C) where
  valid := {x | C.IsValidAssignment x}
  weight := C.assignmentWeight

theorem WeightedCircuit.mem_toCBOP_valid_iff (C : WeightedCircuit) (x : WireId C → Bool) :
    x ∈ C.toCBOP.valid ↔ C.IsValidAssignment x := by
  rfl

theorem WeightedCircuit.toCBOP_weight (C : WeightedCircuit) (x : WireId C → Bool) :
    C.toCBOP.weight x = C.assignmentWeight x := by
  rfl

/-- A circuit `C` is closed if no tile wire exits `C.cells` (equivalently `V_con(G_C) = ∅`;
Section 3.3, `main.tex:471`). -/
def WeightedCircuit.IsClosed (C : WeightedCircuit) : Prop :=
  ∀ p ∈ C.cells, ∀ e ∈ (C.tile p).wires, Edge.neighbor p e ∈ C.cells

theorem WeightedCircuit.isClosed_iff (C : WeightedCircuit) :
    C.IsClosed ↔ ∀ p ∈ C.cells, ∀ e ∈ (C.tile p).wires, Edge.neighbor p e ∈ C.cells := by
  rfl

/-- Canonical undirected set of shared internal wire edges of `C`, oriented toward `right` or
`top` so each adjacent wire pair is counted exactly once. -/
def WeightedCircuit.sharedWireEdges (C : WeightedCircuit) : Finset ((ℤ × ℤ) × Edge) :=
  (C.cells ×ˢ ({Edge.right, Edge.top} : Finset Edge)).filter fun pe ↦
    pe.2 ∈ (C.tile pe.1).wires ∧ Edge.neighbor pe.1 pe.2 ∈ C.cells

theorem WeightedCircuit.mem_sharedWireEdges_iff (C : WeightedCircuit)
    {pe : (ℤ × ℤ) × Edge} :
    pe ∈ C.sharedWireEdges ↔
      pe.1 ∈ C.cells ∧ (pe.2 = .right ∨ pe.2 = .top) ∧
        pe.2 ∈ (C.tile pe.1).wires ∧ Edge.neighbor pe.1 pe.2 ∈ C.cells := by
  simp [WeightedCircuit.sharedWireEdges, and_assoc]

/-! ### Section 3.3: `4 × 4` King's Graph Tile Compilations and Geometry -/

/-- Map local `4 × 4` box coordinates `u` inside tile cell `p` to global `ℤ × ℤ` coordinates. -/
@[expose]
def globalCoord (p : ℤ × ℤ) (u : Fin 4 × Fin 4) : ℤ × ℤ :=
  (4 * p.1 + u.1.val, 4 * p.2 + u.2.val)

theorem globalCoord_eq_pair (p : ℤ × ℤ) (u : Fin 4 × Fin 4) :
    globalCoord p u = (4 * p.1 + u.1.val, 4 * p.2 + u.2.val) := rfl

/-- Recover the grid cell from a global `ℤ × ℤ` coordinate. -/
def cellOfCoord (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 / 4, v.2 / 4)

/-- Recover the local `4 × 4` box coordinate from a global `ℤ × ℤ` coordinate. -/
def localOfCoord (v : ℤ × ℤ) : Fin 4 × Fin 4 :=
  (⟨(v.1 % 4).toNat, by omega⟩, ⟨(v.2 % 4).toNat, by omega⟩)

@[simp]
theorem cellOfCoord_globalCoord (p : ℤ × ℤ) (u : Fin 4 × Fin 4) :
    cellOfCoord (globalCoord p u) = p := by
  rcases p with ⟨px, py⟩
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
  ext <;> dsimp [cellOfCoord, globalCoord] <;> omega

@[simp]
theorem localOfCoord_globalCoord (p : ℤ × ℤ) (u : Fin 4 × Fin 4) :
    localOfCoord (globalCoord p u) = u := by
  rcases p with ⟨px, py⟩
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
  ext <;> dsimp [localOfCoord, globalCoord] <;> omega

theorem globalCoord_eq_iff {p₁ p₂ : ℤ × ℤ} {u₁ u₂ : Fin 4 × Fin 4} :
    globalCoord p₁ u₁ = globalCoord p₂ u₂ ↔ p₁ = p₂ ∧ u₁ = u₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg cellOfCoord h; simpa using this
    · have := congrArg localOfCoord h; simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem globalCoord_inj_right (p : ℤ × ℤ) : Function.Injective (globalCoord p) := by
  intro u₁ u₂ h
  exact (globalCoord_eq_iff.mp h).2

/-- Non-corner boundary positions on edge `e` of a `4 × 4` king's graph tile box
(Section 3.3, `main.tex:469`). -/
@[expose]
def onEdge (e : Edge) (u : Fin 4 × Fin 4) : Prop :=
  match e with
  | .right => u.1 = 3 ∧ (u.2 = 1 ∨ u.2 = 2)
  | .top => (u.1 = 1 ∨ u.1 = 2) ∧ u.2 = 3
  | .left => u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = 2)
  | .bottom => (u.1 = 1 ∨ u.1 = 2) ∧ u.2 = 0

/-- Strict interior positions `{1, 2} × {1, 2}` of a `4 × 4` king's graph tile box. -/
@[expose]
def isInterior (u : Fin 4 × Fin 4) : Prop :=
  (u.1 = 1 ∨ u.1 = 2) ∧ (u.2 = 1 ∨ u.2 = 2)

theorem onEdge_right_iff (u : Fin 4 × Fin 4) :
    onEdge .right u ↔ u.1 = 3 ∧ (u.2 = 1 ∨ u.2 = 2) := Iff.rfl
theorem onEdge_top_iff (u : Fin 4 × Fin 4) :
    onEdge .top u ↔ (u.1 = 1 ∨ u.1 = 2) ∧ u.2 = 3 := Iff.rfl
theorem onEdge_left_iff (u : Fin 4 × Fin 4) :
    onEdge .left u ↔ u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = 2) := Iff.rfl
theorem onEdge_bottom_iff (u : Fin 4 × Fin 4) :
    onEdge .bottom u ↔ (u.1 = 1 ∨ u.1 = 2) ∧ u.2 = 0 := Iff.rfl
theorem isInterior_iff (u : Fin 4 × Fin 4) :
    isInterior u ↔ (u.1 = 1 ∨ u.1 = 2) ∧ (u.2 = 1 ∨ u.2 = 2) := Iff.rfl

theorem onEdge_disjoint {e₁ e₂ : Edge} {u : Fin 4 × Fin 4}
    (h₁ : onEdge e₁ u) (h₂ : onEdge e₂ u) : e₁ = e₂ := by
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
  cases e₁ <;> cases e₂ <;> simp [onEdge, Fin.ext_iff] at h₁ h₂ ⊢ <;> omega

theorem not_isInterior_of_onEdge {e : Edge} {u : Fin 4 × Fin 4} (h : onEdge e u) :
    ¬ isInterior u := by
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
  cases e <;> simp [onEdge, isInterior, Fin.ext_iff] at h ⊢ <;> omega

private theorem int_mul4_add_diff_le_one {x₁ x₂ : ℤ} {a₁ a₂ : ℕ}
    (ha₁ : a₁ < 4) (ha₂ : a₂ < 4)
    (h : (4 * x₁ + (a₁ : ℤ) - (4 * x₂ + (a₂ : ℤ))).natAbs ≤ 1) :
    (x₁ = x₂ ∧ ((a₁ : ℤ) - (a₂ : ℤ)).natAbs ≤ 1) ∨
    (x₂ = x₁ + 1 ∧ a₁ = 3 ∧ a₂ = 0) ∨
    (x₁ = x₂ + 1 ∧ a₁ = 0 ∧ a₂ = 3) := by
  omega

private theorem valid_box_coord_not_corner {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (h : isInterior (⟨a, ha⟩, ⟨b, hb⟩) ∨ ∃ e, onEdge e (⟨a, ha⟩, ⟨b, hb⟩)) :
    (a = 1 ∨ a = 2) ∨ (b = 1 ∨ b = 2) := by
  rcases h with hi | ⟨e, he⟩
  · left; simpa [isInterior, Fin.ext_iff] using hi.1
  · cases e <;> simp [onEdge, Fin.ext_iff] at he <;> omega

/-- Exact cross-tile adjacency characterization in the `4m × 4n` king's graph: two vertices in
distinct `4 × 4` tile boxes (with no corner vertices) are adjacent if and only if they lie on
matching opposite edges of adjacent tiles (Section 3.3, `main.tex:469`). -/
theorem kingGraph_globalCoord_adj_of_ne {p₁ p₂ : ℤ × ℤ} {u₁ u₂ : Fin 4 × Fin 4}
    (hp : p₁ ≠ p₂)
    (h₁ : isInterior u₁ ∨ ∃ e, onEdge e u₁)
    (h₂ : isInterior u₂ ∨ ∃ e, onEdge e u₂) :
    kingGraph.Adj (globalCoord p₁ u₁) (globalCoord p₂ u₂) ↔
      ∃ e : Edge, p₂ = Edge.neighbor p₁ e ∧ onEdge e u₁ ∧ onEdge e.opp u₂ := by
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  rcases u₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases u₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  constructor
  · intro hadj
    rw [kingGraph_adj_iff] at hadj
    have hdx := int_mul4_add_diff_le_one ha₁ ha₂ (le_trans (le_max_left _ _) hadj.2)
    have hdy := int_mul4_add_diff_le_one hb₁ hb₂ (le_trans (le_max_right _ _) hadj.2)
    have hnc₁ := valid_box_coord_not_corner ha₁ hb₁ h₁
    have hnc₂ := valid_box_coord_not_corner ha₂ hb₂ h₂
    rcases hdx with ⟨hx, _⟩ | ⟨hx, ha1, ha2⟩ | ⟨hx, ha1, ha2⟩
    · rcases hdy with ⟨hy, _⟩ | ⟨hy, hb1, hb2⟩ | ⟨hy, hb1, hb2⟩
      · exact absurd (Prod.ext hx hy) hp
      · refine ⟨.top, ?_, ?_, ?_⟩
        · ext <;> simp [Edge.neighbor, Edge.step] <;> omega
        · simp [onEdge, Fin.ext_iff]; omega
        · simp [Edge.opp, onEdge, Fin.ext_iff]; omega
      · refine ⟨.bottom, ?_, ?_, ?_⟩
        · ext <;> simp [Edge.neighbor, Edge.step] <;> omega
        · simp [onEdge, Fin.ext_iff]; omega
        · simp [Edge.opp, onEdge, Fin.ext_iff]; omega
    · rcases hdy with ⟨hy, _⟩ | ⟨_, hb1, _⟩ | ⟨_, hb1, _⟩
      · refine ⟨.right, ?_, ?_, ?_⟩
        · ext <;> simp [Edge.neighbor, Edge.step] <;> omega
        · simp [onEdge, Fin.ext_iff]; omega
        · simp [Edge.opp, onEdge, Fin.ext_iff]; omega
      · omega
      · omega
    · rcases hdy with ⟨hy, _⟩ | ⟨_, hb1, _⟩ | ⟨_, hb1, _⟩
      · refine ⟨.left, ?_, ?_, ?_⟩
        · ext <;> simp [Edge.neighbor, Edge.step] <;> omega
        · simp [onEdge, Fin.ext_iff]; omega
        · simp [Edge.opp, onEdge, Fin.ext_iff]; omega
      · omega
      · omega
  · rintro ⟨e, hnb, he₁, he₂⟩
    rw [kingGraph_adj_iff]
    refine ⟨fun h ↦ hp (by simpa using congrArg cellOfCoord h), ?_⟩
    cases e <;>
      simp only [Edge.neighbor, Edge.step, Edge.opp, onEdge, Prod.mk.injEq, Fin.ext_iff]
        at hnb he₁ he₂ <;>
      dsimp only [globalCoord] <;>
      omega

theorem kingGraph_globalCoord_adj_same (p : ℤ × ℤ) (u₁ u₂ : Fin 4 × Fin 4) :
    kingGraph.Adj (globalCoord p u₁) (globalCoord p u₂) ↔
      kingGraph.Adj ((u₁.1 : ℤ), (u₁.2 : ℤ)) ((u₂.1 : ℤ), (u₂.2 : ℤ)) := by
  rcases p with ⟨x, y⟩
  rcases u₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases u₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  simp only [kingGraph_adj_iff, globalCoord, ne_eq, Prod.mk.injEq]
  constructor <;> intro h <;> constructor <;> omega

/-- A compiled tile graph `G_T` as a weighted induced subgraph of the `4 × 4` king's graph with a
unique non-corner connecting vertex on each wire edge and no other boundary vertices
(Section 3.3, `main.tex:469`). -/
@[ext]
structure CompiledTile (T : CircuitTile) where
  /-- The set of active vertices inside the `4 × 4` king's graph box. -/
  verts : Finset (Fin 4 × Fin 4)
  /-- The unique connecting vertex on each wire edge `e ∈ T.wires`. -/
  conVertex : (e : Edge) → e ∈ T.wires → Fin 4 × Fin 4
  /-- Every connecting vertex belongs to `verts`. -/
  conVertex_mem : ∀ e (he : e ∈ T.wires), conVertex e he ∈ verts
  /-- Every connecting vertex lies on a non-corner position of its edge. -/
  conVertex_onEdge : ∀ e (he : e ∈ T.wires), onEdge e (conVertex e he)
  /-- Every vertex in `verts` is either strictly interior or one of the connecting vertices. -/
  verts_valid :
    ∀ u ∈ verts, isInterior u ∨ ∃ (e : Edge) (he : e ∈ T.wires), u = conVertex e he
  /-- Parametric vertex weights `w_δ(v)` as a function of `δ > 0`. -/
  weight : ℝ → Fin 4 × Fin 4 → ℝ

/-- A compilation of a weighted circuit `C` into a weighted induced subgraph `G_C` of the
`4m × 4n` king's graph obtained by compiling each tile (Section 3.3, `main.tex:437`). -/
@[ext]
structure CompiledCircuit (C : WeightedCircuit) where
  /-- Compiled `4 × 4` tile graph at each grid cell. -/
  compile : ∀ p : ℤ × ℤ, CompiledTile (C.tile p)

/-- Restrict a compiled circuit `G` to any subcircuit `S ⊆ C.cells`
(induced subcircuit graph; Section 3.3, `main.tex:484`). -/
@[expose, simps]
def CompiledCircuit.restrict {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ C.cells) : CompiledCircuit (C.restrict S hS) where
  compile := G.compile

/-- The induced subcircuit graph `G_p` of a single tile `p ∈ C.cells`. -/
@[expose]
def CompiledCircuit.tileSubcircuit {C : WeightedCircuit} (G : CompiledCircuit C)
    (p : ℤ × ℤ) (hp : p ∈ C.cells) : CompiledCircuit (C.tileSubcircuit p hp) :=
  G.restrict {p} (Finset.singleton_subset_iff.mpr hp)

@[simp] theorem CompiledCircuit.tileSubcircuit_compile {C : WeightedCircuit}
    (G : CompiledCircuit C) (p : ℤ × ℤ) (hp : p ∈ C.cells) :
    (G.tileSubcircuit p hp).compile = G.compile := rfl

/-- The finite set of global king's graph vertices `V(G_C) ⊆ ℤ × ℤ`. -/
def CompiledCircuit.vertexSet {C : WeightedCircuit} (G : CompiledCircuit C) : Finset (ℤ × ℤ) :=
  C.cells.biUnion fun p ↦ (G.compile p).verts.image (globalCoord p)

/-- The simple graph `G_C` induced from the 2D king's graph on `G.vertexSet`. -/
def CompiledCircuit.graph {C : WeightedCircuit} (G : CompiledCircuit C) :
    SimpleGraph G.vertexSet :=
  kingGraph.induce (G.vertexSet : Set (ℤ × ℤ))

/-- Every compiled circuit graph `G_C` is a genuine Euclidean unit disk graph in `ℝ²`. -/
theorem CompiledCircuit.isUnitDiskGraph {C : WeightedCircuit} (G : CompiledCircuit C) :
    IsUnitDiskGraph G.graph :=
  isUnitDiskGraph_kingGraph_induce (G.vertexSet : Set (ℤ × ℤ))

/-- Global vertex weight function on `ℤ × ℤ` induced by the tile weights. -/
def CompiledCircuit.vertexWeight {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (v : ℤ × ℤ) : ℝ :=
  (G.compile (cellOfCoord v)).weight δ (localOfCoord v)

/-- Vertex weight function on the subtype `G.vertexSet` of vertices of `G.graph`. -/
def CompiledCircuit.graphWeight {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (v : G.vertexSet) : ℝ :=
  G.vertexWeight δ v.1

@[simp]
theorem CompiledCircuit.vertexWeight_globalCoord {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (p : ℤ × ℤ) (u : Fin 4 × Fin 4) :
    G.vertexWeight δ (globalCoord p u) = (G.compile p).weight δ u := by
  dsimp only [CompiledCircuit.vertexWeight]
  rw [localOfCoord_globalCoord]
  have hp : cellOfCoord (globalCoord p u) = p := cellOfCoord_globalCoord p u
  generalize cellOfCoord (globalCoord p u) = q at hp ⊢
  subst hp
  rfl

theorem CompiledCircuit.mem_vertexSet_iff {C : WeightedCircuit} (G : CompiledCircuit C)
    {v : ℤ × ℤ} :
    v ∈ G.vertexSet ↔
      ∃ p ∈ C.cells, ∃ u ∈ (G.compile p).verts, globalCoord p u = v := by
  simp [CompiledCircuit.vertexSet]

theorem CompiledCircuit.globalCoord_mem_vertexSet_iff {C : WeightedCircuit}
    (G : CompiledCircuit C) {p : ℤ × ℤ} {u : Fin 4 × Fin 4} :
    globalCoord p u ∈ G.vertexSet ↔ p ∈ C.cells ∧ u ∈ (G.compile p).verts := by
  rw [G.mem_vertexSet_iff]
  constructor
  · rintro ⟨q, hq, w, hw, heq⟩
    obtain ⟨rfl, rfl⟩ := globalCoord_eq_iff.mp heq
    exact ⟨hq, hw⟩
  · rintro ⟨hp, hu⟩
    exact ⟨p, hp, u, hu, rfl⟩

/-- The global connecting vertex of tile `p` on wire edge `e`. -/
def CompiledCircuit.conCoord {C : WeightedCircuit} (G : CompiledCircuit C)
    (p : ℤ × ℤ) (e : Edge) (he : e ∈ (C.tile p).wires) : ℤ × ℤ :=
  globalCoord p ((G.compile p).conVertex e he)

theorem CompiledCircuit.conCoord_eq {C : WeightedCircuit} (G : CompiledCircuit C)
    (p : ℤ × ℤ) (e : Edge) (he : e ∈ (C.tile p).wires) :
    G.conCoord p e he = globalCoord p ((G.compile p).conVertex e he) := by
  rfl

theorem CompiledCircuit.conCoord_congr {C : WeightedCircuit} (G : CompiledCircuit C)
    {p₁ p₂ : ℤ × ℤ} {e₁ e₂ : Edge}
    {he₁ : e₁ ∈ (C.tile p₁).wires} {he₂ : e₂ ∈ (C.tile p₂).wires}
    (hp : p₁ = p₂) (he : e₁ = e₂) :
    G.conCoord p₁ e₁ he₁ = G.conCoord p₂ e₂ he₂ := by
  subst hp; subst he; rfl

theorem CompiledCircuit.conCoord_eq_iff {C : WeightedCircuit} (G : CompiledCircuit C)
    {p₁ p₂ : ℤ × ℤ} {e₁ e₂ : Edge}
    {he₁ : e₁ ∈ (C.tile p₁).wires} {he₂ : e₂ ∈ (C.tile p₂).wires} :
    G.conCoord p₁ e₁ he₁ = G.conCoord p₂ e₂ he₂ ↔ p₁ = p₂ ∧ e₁ = e₂ := by
  constructor
  · intro h
    obtain ⟨hp, hu⟩ := globalCoord_eq_iff.mp h
    subst hp
    have hon1 := (G.compile p₁).conVertex_onEdge e₁ he₁
    rw [hu] at hon1
    exact ⟨rfl, onEdge_disjoint hon1 ((G.compile p₁).conVertex_onEdge e₂ he₂)⟩
  · rintro ⟨hp, he⟩
    exact G.conCoord_congr hp he

theorem CompiledCircuit.conCoord_mem_vertexSet {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) {e : Edge} (he : e ∈ (C.tile p).wires) :
    G.conCoord p e he ∈ G.vertexSet :=
  G.globalCoord_mem_vertexSet_iff.mpr ⟨hp, (G.compile p).conVertex_mem e he⟩

theorem CompiledCircuit.conCoord_adj_neighbor {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) {e : Edge} (he : e ∈ (C.tile p).wires)
    (hq : Edge.neighbor p e ∈ C.cells) :
    kingGraph.Adj (G.conCoord p e he)
      (G.conCoord (Edge.neighbor p e) e.opp ((C.wire_match p hp e hq).mp he)) := by
  rw [CompiledCircuit.conCoord, CompiledCircuit.conCoord,
    kingGraph_globalCoord_adj_of_ne (Edge.neighbor_ne p e).symm
      (Or.inr ⟨e, (G.compile p).conVertex_onEdge e he⟩)
      (Or.inr ⟨e.opp, (G.compile (Edge.neighbor p e)).conVertex_onEdge e.opp _⟩)]
  exact ⟨e, rfl, (G.compile p).conVertex_onEdge e he,
    (G.compile (Edge.neighbor p e)).conVertex_onEdge e.opp _⟩

/-- The set `V_con(G_C)` of connecting ("dangling") vertices of a compiled circuit `G_C`:
connecting vertices of tiles in `C` whose neighbor across that edge is not in `C`
(Section 3.3, `main.tex:471`). -/
def CompiledCircuit.connectingVertices {C : WeightedCircuit} (G : CompiledCircuit C) :
    Finset (ℤ × ℤ) :=
  C.cells.biUnion fun p ↦
    ((C.tile p).wires.filter fun e ↦ Edge.neighbor p e ∉ C.cells).attach.image fun e ↦
      G.conCoord p e.1 (Finset.mem_filter.mp e.2).1

theorem CompiledCircuit.mem_connectingVertices_iff {C : WeightedCircuit} (G : CompiledCircuit C)
    {v : ℤ × ℤ} :
    v ∈ G.connectingVertices ↔
      ∃ p ∈ C.cells, ∃ (e : Edge) (he : e ∈ (C.tile p).wires),
        Edge.neighbor p e ∉ C.cells ∧ G.conCoord p e he = v := by
  simp only [CompiledCircuit.connectingVertices, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, e, ⟨he, hnb⟩, rfl⟩
    exact ⟨p, hp, e, he, hnb, rfl⟩
  · rintro ⟨p, hp, e, he, hnb, rfl⟩
    exact ⟨p, hp, e, ⟨he, hnb⟩, rfl⟩

theorem CompiledCircuit.connectingVertices_subset_vertexSet {C : WeightedCircuit}
    (G : CompiledCircuit C) : G.connectingVertices ⊆ G.vertexSet := by
  intro v hv
  obtain ⟨p, hp, e, he, _, rfl⟩ := G.mem_connectingVertices_iff.mp hv
  exact G.conCoord_mem_vertexSet hp he

/-- `V_con(G_C)` coincides with the informal definition in Section 3.3 (`main.tex:471`):
a vertex `v` belongs to `V_con(G_C)` iff it is a connecting vertex of some tile in `C` and is not
adjacent in `kingGraph` to any vertex of another tile in `C`. -/
theorem CompiledCircuit.mem_connectingVertices_iff_no_other_tile_adj {C : WeightedCircuit}
    (G : CompiledCircuit C) {v : ℤ × ℤ} :
    v ∈ G.connectingVertices ↔
      (∃ p ∈ C.cells, ∃ (e : Edge) (he : e ∈ (C.tile p).wires), G.conCoord p e he = v) ∧
      ∀ w ∈ G.vertexSet, cellOfCoord w ≠ cellOfCoord v → ¬ kingGraph.Adj v w := by
  rw [G.mem_connectingVertices_iff]
  constructor
  · rintro ⟨p, hp, e, he, hnb, rfl⟩
    refine ⟨⟨p, hp, e, he, rfl⟩, fun w hw hne hadj ↦ ?_⟩
    obtain ⟨q, hq, u, hu, rfl⟩ := G.mem_vertexSet_iff.mp hw
    have hpq : p ≠ q := by
      intro heq
      apply hne
      simp [CompiledCircuit.conCoord, heq]
    have hvalid_p : isInterior ((G.compile p).conVertex e he) ∨
        ∃ e', onEdge e' ((G.compile p).conVertex e he) :=
      Or.inr ⟨e, (G.compile p).conVertex_onEdge e he⟩
    have hvalid_q : isInterior u ∨ ∃ e', onEdge e' u := by
      rcases (G.compile q).verts_valid u hu with hi | ⟨e', he', rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨e', (G.compile q).conVertex_onEdge e' he'⟩
    rw [CompiledCircuit.conCoord, kingGraph_globalCoord_adj_of_ne hpq hvalid_p hvalid_q] at hadj
    obtain ⟨e', rfl, he'p, _⟩ := hadj
    have hee' : e = e' := onEdge_disjoint ((G.compile p).conVertex_onEdge e he) he'p
    subst hee'
    exact hnb hq
  · rintro ⟨⟨p, hp, e, he, rfl⟩, hno⟩
    refine ⟨p, hp, e, he, fun hq ↦ ?_, rfl⟩
    have he' : e.opp ∈ (C.tile (Edge.neighbor p e)).wires := (C.wire_match p hp e hq).mp he
    have hw : G.conCoord (Edge.neighbor p e) e.opp he' ∈ G.vertexSet :=
      G.conCoord_mem_vertexSet hq he'
    have hne : cellOfCoord (G.conCoord (Edge.neighbor p e) e.opp he') ≠
        cellOfCoord (G.conCoord p e he) := by
      simp [CompiledCircuit.conCoord, Edge.neighbor_ne]
    exact hno _ hw hne (G.conCoord_adj_neighbor hp he hq)

/-- The internal vertices `V_int(G_C) = V(G_C) \ V_con(G_C)` (Section 3.3, `main.tex:469`). -/
def CompiledCircuit.internalVertices {C : WeightedCircuit} (G : CompiledCircuit C) :
    Finset (ℤ × ℤ) :=
  G.vertexSet \ G.connectingVertices

/-- A circuit `C` is closed if and only if `V_con(G_C) = ∅` (Section 3.3, `main.tex:471`). -/
theorem CompiledCircuit.isClosed_iff_connectingVertices_empty {C : WeightedCircuit}
    (G : CompiledCircuit C) :
    C.IsClosed ↔ G.connectingVertices = ∅ := by
  constructor
  · intro hclosed
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨p, hp, e, he, hnb, _⟩ := G.mem_connectingVertices_iff.mp hv
    exact hnb (hclosed p hp e he)
  · intro hempty p hp e he
    by_contra hnb
    have hv : G.conCoord p e he ∈ G.connectingVertices :=
      G.mem_connectingVertices_iff.mpr ⟨p, hp, e, he, hnb, rfl⟩
    rw [hempty] at hv
    exact Finset.notMem_empty _ hv

/-- The wire assignment `x(S) : WireId C → Bool` induced by an independent set `S ⊆ V(G_C)`
(Section 3.3, `main.tex:473-478`). -/
def CompiledCircuit.wireAssignment {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset (ℤ × ℤ)) : WireId C → Bool :=
  fun ⟨(p, e), _, he⟩ ↦ e.wireVal (decide (G.conCoord p e he ∈ S))

theorem CompiledCircuit.wireAssignment_apply {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∈ C.cells) (e : Edge)
    (he : e ∈ (C.tile p).wires) :
    G.wireAssignment S ⟨(p, e), hp, he⟩ = e.wireVal (decide (G.conCoord p e he ∈ S)) := by
  rfl

/-- The wire assignment `x(S)` viewed on a `Finset G.vertexSet` of `G.graph`. -/
def CompiledCircuit.graphWireAssignment {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset G.vertexSet) : WireId C → Bool :=
  G.wireAssignment (S.map ⟨Subtype.val, Subtype.val_injective⟩)

theorem CompiledCircuit.graphWireAssignment_eq {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset G.vertexSet) :
    G.graphWireAssignment S = G.wireAssignment (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rfl

/-- The circuit weight `w_circ(S, G_C) = ∑_{v ∈ S} w(v) + δ · |V_con(G_C) \ S|`
(Section 3.3, `main.tex:480-482`). -/
def CompiledCircuit.circuitWeight {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (S : Finset (ℤ × ℤ)) : ℝ :=
  subsetWeight (G.vertexWeight δ) S + δ * ((G.connectingVertices \ S).card : ℝ)

theorem CompiledCircuit.circuitWeight_eq {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (S : Finset (ℤ × ℤ)) :
    G.circuitWeight δ S =
      subsetWeight (G.vertexWeight δ) S + δ * ((G.connectingVertices \ S).card : ℝ) := by
  rfl

/-- For a closed circuit `C`, `w_circ(S, G_C)` coincides with the ordinary subset weight `w(S)`
(Section 3.3, `main.tex:482`, `main.tex:589`). -/
theorem CompiledCircuit.circuitWeight_eq_subsetWeight_of_closed {C : WeightedCircuit}
    (G : CompiledCircuit C) (hclosed : C.IsClosed) (δ : ℝ) (S : Finset (ℤ × ℤ)) :
    G.circuitWeight δ S = subsetWeight (G.vertexWeight δ) S := by
  have hempty := G.isClosed_iff_connectingVertices_empty.mp hclosed
  simp [CompiledCircuit.circuitWeight, hempty]

/-- Equivalence between independent sets of `G.graph` (`Finset G.vertexSet`) and `kingGraph`
independent subsets `S ⊆ G.vertexSet`. -/
theorem CompiledCircuit.isIndepSet_graph_iff {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset G.vertexSet) :
    G.graph.IsIndepSet (S : Set G.vertexSet) ↔
      kingGraph.IsIndepSet ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ)) := by
  simp only [SimpleGraph.IsIndepSet, CompiledCircuit.graph, Set.Pairwise, Finset.mem_coe,
    Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.induce_adj]
  constructor
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    exact h hu hv (fun heq ↦ hne (congrArg Subtype.val heq))
  · intro h u hu v hv hne
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (fun heq ↦ hne (Subtype.ext heq))

theorem CompiledCircuit.subsetWeight_graphWeight {C : WeightedCircuit} (G : CompiledCircuit C)
    (δ : ℝ) (S : Finset G.vertexSet) :
    subsetWeight (G.graphWeight δ) S =
      subsetWeight (G.vertexWeight δ) (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [subsetWeight_map]
  rfl

/-! ### Subcircuit Splitting and Lemma 3.2 (`lem:weight`) -/

/-- A weighted circuit `C` splits into subcircuits `C₁` and `C₂` if `C₁.cells` and `C₂.cells`
partition `C.cells` and inherit the same tiles (Section 3.3, `main.tex:484`). -/
structure SplitsInto (C C₁ C₂ : WeightedCircuit) : Prop where
  /-- The cells of `C₁` and `C₂` cover `C.cells`. -/
  union_eq : C₁.cells ∪ C₂.cells = C.cells
  /-- The cells of `C₁` and `C₂` are disjoint. -/
  disjoint : Disjoint C₁.cells C₂.cells
  /-- `C₁` has the same tile assignment as `C`. -/
  tile_left : C₁.tile = C.tile
  /-- `C₂` has the same tile assignment as `C`. -/
  tile_right : C₂.tile = C.tile

theorem SplitsInto.subset_left {C C₁ C₂ : WeightedCircuit} (h : SplitsInto C C₁ C₂) :
    C₁.cells ⊆ C.cells := by
  rw [← h.union_eq]
  exact Finset.subset_union_left

theorem SplitsInto.subset_right {C C₁ C₂ : WeightedCircuit} (h : SplitsInto C C₁ C₂) :
    C₂.cells ⊆ C.cells := by
  rw [← h.union_eq]
  exact Finset.subset_union_right

/-- The boundary `B(G₁)` of subcircuit `S₁` relative to `S₂`: connecting vertices of tiles in `S₁`
whose adjacent tile across that edge lies in `S₂` (Section 3.3, `main.tex:484`). -/
def boundaryBetween {C : WeightedCircuit} (G : CompiledCircuit C)
    (S₁ S₂ : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S₁.biUnion fun p ↦
    ((C.tile p).wires.filter fun e ↦ Edge.neighbor p e ∈ S₂).attach.image fun e ↦
      G.conCoord p e.1 (Finset.mem_filter.mp e.2).1

/-- The boundary `B(G₁)` of `C₁` in a split `C = C₁ ⊔ C₂`. -/
def boundaryLeft {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (_ : SplitsInto C C₁ C₂) : Finset (ℤ × ℤ) :=
  boundaryBetween G C₁.cells C₂.cells

/-- The boundary `B(G₂)` of `C₂` in a split `C = C₁ ⊔ C₂`. -/
def boundaryRight {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (_ : SplitsInto C C₁ C₂) : Finset (ℤ × ℤ) :=
  boundaryBetween G C₂.cells C₁.cells

/-- The shared boundary `B(G₁, G₂) = B(G₁) ∪ B(G₂)` (Section 3.3, `main.tex:484`). -/
def sharedBoundary {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) : Finset (ℤ × ℤ) :=
  boundaryLeft G h ∪ boundaryRight G h

theorem sharedBoundary_eq_union {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    sharedBoundary G h = boundaryLeft G h ∪ boundaryRight G h := by
  rfl

theorem mem_boundaryBetween_iff {C : WeightedCircuit} (G : CompiledCircuit C)
    {S₁ S₂ : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ boundaryBetween G S₁ S₂ ↔
      ∃ p ∈ S₁, ∃ (e : Edge) (he : e ∈ (C.tile p).wires),
        Edge.neighbor p e ∈ S₂ ∧ G.conCoord p e he = v := by
  simp only [boundaryBetween, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, e, ⟨he, hnb⟩, rfl⟩
    exact ⟨p, hp, e, he, hnb, rfl⟩
  · rintro ⟨p, hp, e, he, hnb, rfl⟩
    exact ⟨p, hp, e, ⟨he, hnb⟩, rfl⟩

theorem mem_boundaryLeft_iff {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) {v : ℤ × ℤ} :
    v ∈ boundaryLeft G h ↔
      ∃ p ∈ C₁.cells, ∃ (e : Edge) (he : e ∈ (C.tile p).wires),
        Edge.neighbor p e ∈ C₂.cells ∧ G.conCoord p e he = v :=
  mem_boundaryBetween_iff G

theorem mem_boundaryRight_iff {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) {v : ℤ × ℤ} :
    v ∈ boundaryRight G h ↔
      ∃ p ∈ C₂.cells, ∃ (e : Edge) (he : e ∈ (C.tile p).wires),
        Edge.neighbor p e ∈ C₁.cells ∧ G.conCoord p e he = v :=
  mem_boundaryBetween_iff G

/-- `B(G₁)` coincides with `{v₁ ∈ V(G₁) | ∃ v₂ ∈ V(G₂), {v₁,v₂} ∈ E(G_C)}`
(Section 3.3, `main.tex:484`). -/
theorem mem_boundaryLeft_iff_exists_adj {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) {v₁ : ℤ × ℤ} :
    v₁ ∈ boundaryLeft G h ↔
      v₁ ∈ (G.restrict C₁.cells h.subset_left).vertexSet ∧
      ∃ v₂ ∈ (G.restrict C₂.cells h.subset_right).vertexSet, kingGraph.Adj v₁ v₂ := by
  rw [mem_boundaryLeft_iff]
  constructor
  · rintro ⟨p, hp, e, he, hq, rfl⟩
    have he' : e.opp ∈ (C.tile (Edge.neighbor p e)).wires :=
      (C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he
    refine ⟨?_, G.conCoord (Edge.neighbor p e) e.opp he', ?_,
      G.conCoord_adj_neighbor (h.subset_left hp) he (h.subset_right hq)⟩
    · exact (G.restrict C₁.cells h.subset_left).conCoord_mem_vertexSet hp he
    · exact (G.restrict C₂.cells h.subset_right).conCoord_mem_vertexSet hq he'
  · rintro ⟨hv₁, v₂, hv₂, hadj⟩
    obtain ⟨p, hp, u₁, hu₁, rfl⟩ :=
      (G.restrict C₁.cells h.subset_left).mem_vertexSet_iff.mp hv₁
    obtain ⟨q, hq, u₂, hu₂, rfl⟩ :=
      (G.restrict C₂.cells h.subset_right).mem_vertexSet_iff.mp hv₂
    have hpq : p ≠ q := fun heq ↦ Finset.disjoint_left.mp h.disjoint hp (heq ▸ hq)
    have hval₁ : isInterior u₁ ∨ ∃ e, onEdge e u₁ := by
      rcases (G.compile p).verts_valid u₁ hu₁ with hi | ⟨e, he, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨e, (G.compile p).conVertex_onEdge e he⟩
    have hval₂ : isInterior u₂ ∨ ∃ e, onEdge e u₂ := by
      rcases (G.compile q).verts_valid u₂ hu₂ with hi | ⟨e, he, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨e, (G.compile q).conVertex_onEdge e he⟩
    rw [kingGraph_globalCoord_adj_of_ne hpq hval₁ hval₂] at hadj
    obtain ⟨e, rfl, he₁, _⟩ := hadj
    rcases (G.compile p).verts_valid u₁ hu₁ with hi | ⟨e', he', rfl⟩
    · exact absurd hi (not_isInterior_of_onEdge he₁)
    · have hee' : e = e' := onEdge_disjoint he₁ ((G.compile p).conVertex_onEdge e' he')
      subst hee'
      exact ⟨p, hp, e, he', hq, rfl⟩

theorem vertexSet_union_of_split {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    (G.restrict C₁.cells h.subset_left).vertexSet ∪
      (G.restrict C₂.cells h.subset_right).vertexSet = G.vertexSet := by
  ext v
  simp only [Finset.mem_union, CompiledCircuit.mem_vertexSet_iff, WeightedCircuit.restrict,
    CompiledCircuit.restrict]
  constructor
  · rintro (⟨p, hp, u, hu, rfl⟩ | ⟨p, hp, u, hu, rfl⟩)
    · exact ⟨p, h.subset_left hp, u, hu, rfl⟩
    · exact ⟨p, h.subset_right hp, u, hu, rfl⟩
  · rintro ⟨p, hp, u, hu, rfl⟩
    rw [← h.union_eq, Finset.mem_union] at hp
    rcases hp with hp₁ | hp₂
    · exact Or.inl ⟨p, hp₁, u, hu, rfl⟩
    · exact Or.inr ⟨p, hp₂, u, hu, rfl⟩

theorem vertexSet_disjoint_of_split {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    Disjoint (G.restrict C₁.cells h.subset_left).vertexSet
      (G.restrict C₂.cells h.subset_right).vertexSet := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨p, hp, u₁, _, rfl⟩ :=
    (G.restrict C₁.cells h.subset_left).mem_vertexSet_iff.mp hv₁
  obtain ⟨q, hq, u₂, _, heq⟩ :=
    (G.restrict C₂.cells h.subset_right).mem_vertexSet_iff.mp hv₂
  have hpq : q = p := (globalCoord_eq_iff.mp heq).1
  exact Finset.disjoint_left.mp h.disjoint hp (hpq ▸ hq)

theorem boundaryLeft_subset_vertexSet {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    boundaryLeft G h ⊆ (G.restrict C₁.cells h.subset_left).vertexSet := by
  intro v hv
  exact ((mem_boundaryLeft_iff_exists_adj G h).mp hv).1

theorem boundaryRight_subset_vertexSet {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    boundaryRight G h ⊆ (G.restrict C₂.cells h.subset_right).vertexSet := by
  intro v hv
  obtain ⟨p, hp, e, he, _, rfl⟩ := (mem_boundaryRight_iff G h).mp hv
  exact (G.restrict C₂.cells h.subset_right).conCoord_mem_vertexSet hp he

theorem boundary_disjoint {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    Disjoint (boundaryLeft G h) (boundaryRight G h) :=
  (vertexSet_disjoint_of_split G h).mono
    (boundaryLeft_subset_vertexSet G h) (boundaryRight_subset_vertexSet G h)

/-- Canonical bijection pairing each vertex in `B(G₁)` with its unique adjacent partner in `B(G₂)`.
-/
theorem boundary_matching {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    ∃ partner : ℤ × ℤ → ℤ × ℤ,
      (∀ v ∈ boundaryLeft G h, partner v ∈ boundaryRight G h ∧ kingGraph.Adj v (partner v)) ∧
      Set.InjOn partner (boundaryLeft G h) ∧
      (boundaryLeft G h).image partner = boundaryRight G h ∧
      (∀ (p : ℤ × ℤ) (hp : p ∈ C₁.cells) (e : Edge) (he : e ∈ (C.tile p).wires)
        (hq : Edge.neighbor p e ∈ C₂.cells),
        partner (G.conCoord p e he) =
          G.conCoord (Edge.neighbor p e) e.opp
            ((C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he)) := by
  classical
  let partner : ℤ × ℤ → ℤ × ℤ := fun v ↦
    if hv : v ∈ boundaryLeft G h then
      let hex := (mem_boundaryLeft_iff G h).mp hv
      let p := hex.choose
      let hp := hex.choose_spec.1
      let e := hex.choose_spec.2.choose
      let he := hex.choose_spec.2.choose_spec.choose
      let hq := hex.choose_spec.2.choose_spec.choose_spec.1
      G.conCoord (Edge.neighbor p e) e.opp
        ((C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he)
    else v
  have hformula : ∀ (p : ℤ × ℤ) (hp : p ∈ C₁.cells) (e : Edge) (he : e ∈ (C.tile p).wires)
      (hq : Edge.neighbor p e ∈ C₂.cells),
      partner (G.conCoord p e he) =
        G.conCoord (Edge.neighbor p e) e.opp
          ((C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he) := by
    intro p hp e he hq
    have hv : G.conCoord p e he ∈ boundaryLeft G h :=
      (mem_boundaryLeft_iff G h).mpr ⟨p, hp, e, he, hq, rfl⟩
    simp only [partner, hv, ↓reduceDIte]
    generalize_proofs hex
    have hpeq : G.conCoord hex.choose hex.choose_spec.2.choose
        hex.choose_spec.2.choose_spec.choose = G.conCoord p e he :=
      hex.choose_spec.2.choose_spec.choose_spec.2
    obtain ⟨hp_eq, he_eq⟩ := G.conCoord_eq_iff.mp hpeq
    exact G.conCoord_congr (congrArg₂ Edge.neighbor hp_eq he_eq) (congrArg Edge.opp he_eq)
  refine ⟨partner, ?_, ?_, ?_, hformula⟩
  · intro v hv
    obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv
    rw [hformula p hp e he hq]
    refine ⟨?_, G.conCoord_adj_neighbor (h.subset_left hp) he (h.subset_right hq)⟩
    refine (mem_boundaryRight_iff G h).mpr ⟨Edge.neighbor p e, hq, e.opp,
      (C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he, ?_, rfl⟩
    simpa using hp
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨p₁, hp₁, e₁, he₁, hq₁, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv₁
    obtain ⟨p₂, hp₂, e₂, he₂, hq₂, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv₂
    rw [hformula p₁ hp₁ e₁ he₁ hq₁, hformula p₂ hp₂ e₂ he₂ hq₂] at heq
    obtain ⟨hcell, hopp⟩ := G.conCoord_eq_iff.mp heq
    have heeq : e₁ = e₂ := Edge.opp_injective hopp
    subst heeq
    have hpeq : p₁ = p₂ := by
      have := congrArg (fun q ↦ Edge.neighbor q e₁.opp) hcell
      simpa using this
    subst hpeq
    rfl
  · ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv
      rw [hformula p hp e he hq]
      exact (mem_boundaryRight_iff G h).mpr
        ⟨Edge.neighbor p e, hq, e.opp,
          (C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he, by simpa using hp, rfl⟩
    · intro hw
      obtain ⟨q, hq, e, he, hp, rfl⟩ := (mem_boundaryRight_iff G h).mp hw
      have he' : e.opp ∈ (C.tile (Edge.neighbor q e)).wires :=
        (C.wire_match q (h.subset_right hq) e (h.subset_left hp)).mp he
      have hnb : Edge.neighbor (Edge.neighbor q e) e.opp ∈ C₂.cells := by simpa using hq
      have hv : G.conCoord (Edge.neighbor q e) e.opp he' ∈ boundaryLeft G h :=
        (mem_boundaryLeft_iff G h).mpr ⟨Edge.neighbor q e, hp, e.opp, he', hnb, rfl⟩
      refine ⟨_, hv, ?_⟩
      rw [hformula (Edge.neighbor q e) hp e.opp he' hnb]
      exact G.conCoord_congr (Edge.neighbor_opp q e) (Edge.opp_opp e)

theorem card_boundaryRight_eq_left {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    (boundaryRight G h).card = (boundaryLeft G h).card := by
  obtain ⟨partner, _, hinj, himg, _⟩ := boundary_matching G h
  rw [← himg, Finset.card_image_of_injOn hinj]

theorem card_sharedBoundary_eq_two_mul {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) :
    (sharedBoundary G h).card = 2 * (boundaryLeft G h).card := by
  rw [sharedBoundary, Finset.card_union_of_disjoint (boundary_disjoint G h),
    card_boundaryRight_eq_left G h, two_mul]

theorem connectingVertices_partition_of_split {C C₁ C₂ : WeightedCircuit}
    (G : CompiledCircuit C) (h : SplitsInto C C₁ C₂) :
    G.connectingVertices ∪ sharedBoundary G h =
      (G.restrict C₁.cells h.subset_left).connectingVertices ∪
        (G.restrict C₂.cells h.subset_right).connectingVertices ∧
    Disjoint G.connectingVertices (sharedBoundary G h) ∧
    Disjoint (G.restrict C₁.cells h.subset_left).connectingVertices
      (G.restrict C₂.cells h.subset_right).connectingVertices := by
  have hdisj_con :
      Disjoint (G.restrict C₁.cells h.subset_left).connectingVertices
        (G.restrict C₂.cells h.subset_right).connectingVertices :=
    (vertexSet_disjoint_of_split G h).mono
      (CompiledCircuit.connectingVertices_subset_vertexSet _)
      (CompiledCircuit.connectingVertices_subset_vertexSet _)
  have hdisj_b : Disjoint G.connectingVertices (sharedBoundary G h) := by
    rw [Finset.disjoint_left]
    intro v hv hvb
    obtain ⟨p, hp, e, he, hnb, rfl⟩ := G.mem_connectingVertices_iff.mp hv
    rw [sharedBoundary, Finset.mem_union] at hvb
    rcases hvb with hb₁ | hb₂
    · obtain ⟨p', _, e', he', hq', heq⟩ := (mem_boundaryLeft_iff G h).mp hb₁
      obtain ⟨rfl, rfl⟩ := G.conCoord_eq_iff.mp heq
      exact hnb (h.subset_right hq')
    · obtain ⟨p', _, e', he', hq', heq⟩ := (mem_boundaryRight_iff G h).mp hb₂
      obtain ⟨rfl, rfl⟩ := G.conCoord_eq_iff.mp heq
      exact hnb (h.subset_left hq')
  refine ⟨?_, hdisj_b, hdisj_con⟩
  ext v
  simp only [Finset.mem_union, sharedBoundary, CompiledCircuit.mem_connectingVertices_iff,
    mem_boundaryLeft_iff, mem_boundaryRight_iff, WeightedCircuit.restrict,
    CompiledCircuit.restrict]
  constructor
  · rintro (⟨p, hp, e, he, hnb, rfl⟩ | ⟨p, hp, e, he, hq, rfl⟩ | ⟨p, hp, e, he, hq, rfl⟩)
    · rw [← h.union_eq, Finset.mem_union] at hp
      rcases hp with hp₁ | hp₂
      · exact Or.inl ⟨p, hp₁, e, he, fun h1 ↦ hnb (h.subset_left h1), rfl⟩
      · exact Or.inr ⟨p, hp₂, e, he, fun h2 ↦ hnb (h.subset_right h2), rfl⟩
    · exact Or.inl ⟨p, hp, e, he, fun h1 ↦ Finset.disjoint_left.mp h.disjoint h1 hq, rfl⟩
    · exact Or.inr ⟨p, hp, e, he, fun h2 ↦ Finset.disjoint_left.mp h.disjoint hq h2, rfl⟩
  · rintro (⟨p, hp, e, he, hnb₁, rfl⟩ | ⟨p, hp, e, he, hnb₂, rfl⟩)
    · by_cases hnb₂ : Edge.neighbor p e ∈ C₂.cells
      · exact Or.inr (Or.inl ⟨p, hp, e, he, hnb₂, rfl⟩)
      · refine Or.inl ⟨p, h.subset_left hp, e, he, ?_, rfl⟩
        rw [← h.union_eq, Finset.mem_union]
        tauto
    · by_cases hnb₁ : Edge.neighbor p e ∈ C₁.cells
      · exact Or.inr (Or.inr ⟨p, hp, e, he, hnb₁, rfl⟩)
      · refine Or.inl ⟨p, h.subset_right hp, e, he, ?_, rfl⟩
        rw [← h.union_eq, Finset.mem_union]
        tauto

/-- **Lemma 3.2 (`lem:weight`, `main.tex:486-506`)**: If a weighted circuit `C` with compiled graph
`G_C` splits into subcircuits `C₁` and `C₂` with induced subcircuit graphs `G₁` and `G₂`, then for
every subset `S ⊆ V(G_C)`, setting `S₁ = S ∩ V(G₁)` and `S₂ = S ∩ V(G₂)`,
`w_circ(S, G_C) = w_circ(S₁, G₁) + w_circ(S₂, G₂) - δ · |B(G₁, G₂) \ S|`. -/
theorem circuitWeight_split {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) (δ : ℝ) {S : Finset (ℤ × ℤ)} (hS : S ⊆ G.vertexSet) :
    let G₁ := G.restrict C₁.cells h.subset_left
    let G₂ := G.restrict C₂.cells h.subset_right
    G.circuitWeight δ S =
      G₁.circuitWeight δ (S ∩ G₁.vertexSet) + G₂.circuitWeight δ (S ∩ G₂.vertexSet) -
        δ * ((sharedBoundary G h \ S).card : ℝ) := by
  intro G₁ G₂
  have hS_union : (S ∩ G₁.vertexSet) ∪ (S ∩ G₂.vertexSet) = S := by
    rw [← Finset.inter_union_distrib_left, vertexSet_union_of_split G h,
      Finset.inter_eq_left.mpr hS]
  have hS_disj : Disjoint (S ∩ G₁.vertexSet) (S ∩ G₂.vertexSet) :=
    (vertexSet_disjoint_of_split G h).mono Finset.inter_subset_right Finset.inter_subset_right
  have hwS :
      subsetWeight (G.vertexWeight δ) S =
        subsetWeight (G₁.vertexWeight δ) (S ∩ G₁.vertexSet) +
        subsetWeight (G₂.vertexWeight δ) (S ∩ G₂.vertexSet) := by
    conv_lhs => rw [← hS_union]
    rw [subsetWeight_union_of_disjoint _ hS_disj]
    rfl
  obtain ⟨hcon_eq, hdisj_b, hdisj_con⟩ := connectingVertices_partition_of_split G h
  have hsdiff_eq :
      (G.connectingVertices \ S) ∪ (sharedBoundary G h \ S) =
        (G₁.connectingVertices \ (S ∩ G₁.vertexSet)) ∪
          (G₂.connectingVertices \ (S ∩ G₂.vertexSet)) := by
    have h1 : G₁.connectingVertices \ (S ∩ G₁.vertexSet) = G₁.connectingVertices \ S := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨hv, hnot⟩ ↦ ⟨hv, fun hvS ↦ hnot ⟨hvS, G₁.connectingVertices_subset_vertexSet hv⟩⟩,
        fun ⟨hv, hvS⟩ ↦ ⟨hv, fun ⟨h', _⟩ ↦ hvS h'⟩⟩
    have h2 : G₂.connectingVertices \ (S ∩ G₂.vertexSet) = G₂.connectingVertices \ S := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨hv, hnot⟩ ↦ ⟨hv, fun hvS ↦ hnot ⟨hvS, G₂.connectingVertices_subset_vertexSet hv⟩⟩,
        fun ⟨hv, hvS⟩ ↦ ⟨hv, fun ⟨h', _⟩ ↦ hvS h'⟩⟩
    rw [h1, h2, ← Finset.union_sdiff_distrib, ← Finset.union_sdiff_distrib, hcon_eq]
  have hcard :
      (G.connectingVertices \ S).card + (sharedBoundary G h \ S).card =
        (G₁.connectingVertices \ (S ∩ G₁.vertexSet)).card +
          (G₂.connectingVertices \ (S ∩ G₂.vertexSet)).card := by
    rw [← Finset.card_union_of_disjoint
        (hdisj_b.mono Finset.sdiff_subset Finset.sdiff_subset),
      ← Finset.card_union_of_disjoint
        (hdisj_con.mono Finset.sdiff_subset Finset.sdiff_subset),
      hsdiff_eq]
  have hcardR :
      ((G.connectingVertices \ S).card : ℝ) + ((sharedBoundary G h \ S).card : ℝ) =
        ((G₁.connectingVertices \ (S ∩ G₁.vertexSet)).card : ℝ) +
          ((G₂.connectingVertices \ (S ∩ G₂.vertexSet)).card : ℝ) := by
    exact_mod_cast hcard
  dsimp only [CompiledCircuit.circuitWeight]
  rw [hwS]
  have hmul :
      δ * ((G.connectingVertices \ S).card : ℝ) + δ * ((sharedBoundary G h \ S).card : ℝ) =
        δ * ((G₁.connectingVertices \ (S ∩ G₁.vertexSet)).card : ℝ) +
          δ * ((G₂.connectingVertices \ (S ∩ G₂.vertexSet)).card : ℝ) := by
    rw [← mul_add, hcardR, mul_add]
  linarith

/-- Disagreement indicator (`0` if adjacent tiles agree across shared wire edge `(p, e)`,
`1` if they disagree) for an independent set `S`. -/
def edgeDisagreement {C : WeightedCircuit} (G : CompiledCircuit C) (S : Finset (ℤ × ℤ))
    (pe : (ℤ × ℤ) × Edge) : ℕ :=
  if h : pe.1 ∈ C.cells ∧ pe.2 ∈ (C.tile pe.1).wires ∧ Edge.neighbor pe.1 pe.2 ∈ C.cells then
    if G.wireAssignment S ⟨(pe.1, pe.2), h.1, h.2.1⟩ =
        G.wireAssignment S
          ⟨(Edge.neighbor pe.1 pe.2, pe.2.opp), h.2.2,
            (C.wire_match pe.1 h.1 pe.2 h.2.2).mp h.2.1⟩
    then 0 else 1
  else 0

theorem edgeDisagreement_of_mem {C : WeightedCircuit} (G : CompiledCircuit C)
    (S : Finset (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ C.cells) {e : Edge}
    (he : e ∈ (C.tile p).wires) (hnb : Edge.neighbor p e ∈ C.cells) :
    edgeDisagreement G S (p, e) =
      if G.wireAssignment S ⟨(p, e), hp, he⟩ =
          G.wireAssignment S
            ⟨(Edge.neighbor p e, e.opp), hnb, (C.wire_match p hp e hnb).mp he⟩
      then 0 else 1 := by
  have hcond : p ∈ C.cells ∧ e ∈ (C.tile p).wires ∧ Edge.neighbor p e ∈ C.cells :=
    ⟨hp, he, hnb⟩
  unfold edgeDisagreement
  exact dite_eq_left_of_eq_true (eq_true hcond)

/-- Iterated Lemma 3.2 over all tiles of a circuit `C`: for any independent set `S ⊆ V(G_C)`,
`w_circ(S, G_C) = ∑_{p ∈ C} w_circ(S ∩ V(G_p), G_p) - δ · |E_shared(C)| - δ · ∑_{e} t_e(S)`. -/
theorem circuitWeight_eq_sum_tiles {C : WeightedCircuit} (G : CompiledCircuit C) (δ : ℝ)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ G.vertexSet) (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    G.circuitWeight δ S =
      (∑ p ∈ C.cells.attach,
        (G.tileSubcircuit p.1 p.2).circuitWeight δ
          (S ∩ (G.tileSubcircuit p.1 p.2).vertexSet)) -
      δ * (C.sharedWireEdges.card : ℝ) -
      δ * ((∑ pe ∈ C.sharedWireEdges, edgeDisagreement G S pe : ℕ) : ℝ) := by
  classical
  suffices hgen :
      ∀ (U : Finset (ℤ × ℤ)) (hU : U ⊆ C.cells),
        let GU := G.restrict U hU
        GU.circuitWeight δ (S ∩ GU.vertexSet) =
          (∑ p ∈ U.attach,
            (G.tileSubcircuit p.1 (hU p.2)).circuitWeight δ
              (S ∩ (G.tileSubcircuit p.1 (hU p.2)).vertexSet)) -
          δ * ((C.restrict U hU).sharedWireEdges.card : ℝ) -
          δ * ((∑ pe ∈ (C.restrict U hU).sharedWireEdges, edgeDisagreement G S pe : ℕ) : ℝ) by
    have hfull := hgen C.cells (Finset.Subset.refl _)
    dsimp only at hfull
    have hSU : S ∩ (G.restrict C.cells (Finset.Subset.refl _)).vertexSet = S :=
      Finset.inter_eq_left.mpr hS
    rw [hSU] at hfull
    exact hfull
  intro U hU
  induction U using Finset.induction_on with
  | empty =>
    have hv_empty : (G.restrict ∅ hU).vertexSet = ∅ := by
      simp [CompiledCircuit.vertexSet, WeightedCircuit.restrict]
    have hcon_empty : (G.restrict ∅ hU).connectingVertices = ∅ := by
      simp [CompiledCircuit.connectingVertices, WeightedCircuit.restrict]
    have hsh_empty : (C.restrict ∅ hU).sharedWireEdges = ∅ := by
      simp [WeightedCircuit.sharedWireEdges, WeightedCircuit.restrict]
    simp [CompiledCircuit.circuitWeight, hv_empty, hcon_empty, hsh_empty]
  | @insert p s hp_not_mem ih =>
    have hpC : p ∈ C.cells := hU (Finset.mem_insert_self p s)
    have hsC : s ⊆ C.cells := Finset.Subset.trans (Finset.subset_insert p s) hU
    let C' := C.restrict (insert p s) hU
    let G' := G.restrict (insert p s) hU
    have hsplit : SplitsInto C' (C.tileSubcircuit p hpC) (C.restrict s hsC) :=
      { union_eq := by simp [C', WeightedCircuit.restrict, WeightedCircuit.tileSubcircuit]
        disjoint := by
          simp [WeightedCircuit.restrict, WeightedCircuit.tileSubcircuit, hp_not_mem]
        tile_left := rfl
        tile_right := rfl }
    have hSU_sub : S ∩ G'.vertexSet ⊆ G'.vertexSet := Finset.inter_subset_right
    have hw := circuitWeight_split G' hsplit δ hSU_sub
    dsimp only at hw
    -- Note `G'.restrict {p} _` and `G.tileSubcircuit p hpC` are definitionally equal!
    have hsub1 : (G.tileSubcircuit p hpC).vertexSet ⊆ G'.vertexSet := by
      rw [← vertexSet_union_of_split G' hsplit]
      exact Finset.subset_union_left
    have hsub2 : (G.restrict s hsC).vertexSet ⊆ G'.vertexSet := by
      rw [← vertexSet_union_of_split G' hsplit]
      exact Finset.subset_union_right
    have hinter_p : S ∩ G'.vertexSet ∩ (G.tileSubcircuit p hpC).vertexSet =
        S ∩ (G.tileSubcircuit p hpC).vertexSet := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub1]
    have hinter_s : S ∩ G'.vertexSet ∩ (G.restrict s hsC).vertexSet =
        S ∩ (G.restrict s hsC).vertexSet := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub2]
    change G'.circuitWeight δ (S ∩ G'.vertexSet) =
      (G.tileSubcircuit p hpC).circuitWeight δ
          (S ∩ G'.vertexSet ∩ (G.tileSubcircuit p hpC).vertexSet) +
        (G.restrict s hsC).circuitWeight δ
          (S ∩ G'.vertexSet ∩ (G.restrict s hsC).vertexSet) -
        δ * ((sharedBoundary G' hsplit \ (S ∩ G'.vertexSet)).card : ℝ) at hw
    rw [hinter_p, hinter_s, ih hsC] at hw
    let eSet : Finset Edge := (C.tile p).wires.filter fun e ↦ Edge.neighbor p e ∈ s
    let toEdge : Edge → (ℤ × ℤ) × Edge := fun e ↦
      if e = .right ∨ e = .top then (p, e) else (Edge.neighbor p e, e.opp)
    let newEdges : Finset ((ℤ × ℤ) × Edge) := eSet.image toEdge
    have htoEdge_inj : Set.InjOn toEdge eSet := by
      intro e₁ _ e₂ _ heq
      dsimp only [toEdge] at heq
      cases e₁ <;> cases e₂ <;>
        simp only [Edge.opp, ↓reduceIte, or_true, or_false, reduceCtorEq,
          Prod.mk.injEq, and_false, and_true] at heq ⊢
      · exact absurd heq.symm (Edge.neighbor_ne p .left)
      · exact absurd heq.symm (Edge.neighbor_ne p .bottom)
      · exact absurd heq (Edge.neighbor_ne p .left)
      · exact absurd heq (Edge.neighbor_ne p .bottom)
    have hnew_disj : Disjoint (C.restrict s hsC).sharedWireEdges newEdges := by
      rw [Finset.disjoint_left]
      intro pe hpe hnew
      dsimp only [WeightedCircuit.sharedWireEdges, WeightedCircuit.restrict] at hpe
      rw [Finset.mem_filter, Finset.mem_product] at hpe
      simp only [newEdges, eSet, Finset.mem_image, Finset.mem_filter] at hnew
      obtain ⟨e, ⟨_, _⟩, rfl⟩ := hnew
      dsimp only [toEdge] at hpe
      by_cases he : e = .right ∨ e = .top
      · simp only [he, ↓reduceIte] at hpe
        exact hp_not_mem hpe.1.1
      · simp only [he, ↓reduceIte, Edge.neighbor_opp] at hpe
        exact hp_not_mem hpe.2.2
    have hshared_eq : C'.sharedWireEdges = (C.restrict s hsC).sharedWireEdges ∪ newEdges := by
      ext ⟨q, e⟩
      rw [Finset.mem_union]
      dsimp only [WeightedCircuit.sharedWireEdges, WeightedCircuit.restrict, C']
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        newEdges, eSet, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq | hqs, heRT⟩, heW, hnb | hnbs⟩
        · subst hq; exact absurd hnb (Edge.neighbor_ne q e)
        · subst hq
          exact Or.inr ⟨e, ⟨heW, hnbs⟩, by simp [toEdge, heRT]⟩
        · subst hnb
          have he' : e.opp ∈ (C.tile (Edge.neighbor q e)).wires :=
            (C.wire_match q (hsC hqs) e hpC).mp heW
          have hnb' : Edge.neighbor (Edge.neighbor q e) e.opp ∈ s := by simpa using hqs
          refine Or.inr ⟨e.opp, ⟨he', hnb'⟩, ?_⟩
          rcases heRT with rfl | rfl <;>
            simp [toEdge, Edge.opp, Edge.neighbor, Edge.step]
        · exact Or.inl ⟨⟨hqs, heRT⟩, heW, hnbs⟩
      · rintro (⟨⟨hqs, heRT⟩, heW, hnbs⟩ | ⟨e', ⟨he'W, hnb's⟩, heq⟩)
        · exact ⟨⟨Or.inr hqs, heRT⟩, heW, Or.inr hnbs⟩
        · dsimp only [toEdge] at heq
          by_cases he'RT : e' = .right ∨ e' = .top
          · simp only [he'RT, ↓reduceIte] at heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨Or.inl rfl, he'RT⟩, he'W, Or.inr hnb's⟩
          · simp only [he'RT, ↓reduceIte] at heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have hoppRT : e'.opp = .right ∨ e'.opp = .top := by
              cases e' <;> simp [Edge.opp] at he'RT ⊢
            have hoppW : e'.opp ∈ (C.tile (Edge.neighbor p e')).wires :=
              (C.wire_match p hpC e' (hsC hnb's)).mp he'W
            exact ⟨⟨Or.inr hnb's, hoppRT⟩, hoppW, Or.inl (by simp)⟩
    obtain ⟨partner, _, hpart_inj, hpart_img, hpart_form⟩ := boundary_matching G' hsplit
    have hB_sdiff :
        (sharedBoundary G' hsplit \ (S ∩ G'.vertexSet)).card =
          eSet.card + ∑ pe ∈ newEdges, edgeDisagreement G S pe := by
      have hsdiff_eq :
          sharedBoundary G' hsplit \ (S ∩ G'.vertexSet) = sharedBoundary G' hsplit \ S := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨hv, hnot⟩
          refine ⟨hv, fun hvS ↦ hnot ⟨hvS, ?_⟩⟩
          rw [sharedBoundary, Finset.mem_union] at hv
          rw [← vertexSet_union_of_split G' hsplit, Finset.mem_union]
          exact hv.imp (fun h1 ↦ boundaryLeft_subset_vertexSet G' hsplit h1)
            (fun h2 ↦ boundaryRight_subset_vertexSet G' hsplit h2)
        · rintro ⟨hv, hvS⟩
          exact ⟨hv, fun ⟨h', _⟩ ↦ hvS h'⟩
      rw [hsdiff_eq, sharedBoundary, Finset.union_sdiff_distrib,
        Finset.card_union_of_disjoint
          ((boundary_disjoint G' hsplit).mono Finset.sdiff_subset Finset.sdiff_subset)]
      have hL :
          (boundaryLeft G' hsplit \ S).card =
            ∑ v ∈ boundaryLeft G' hsplit, (if v ∉ S then (1 : ℕ) else 0) := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext v; simp
      have hR :
          (boundaryRight G' hsplit \ S).card =
            ∑ v ∈ boundaryLeft G' hsplit, (if partner v ∉ S then (1 : ℕ) else 0) := by
        rw [← hpart_img, Finset.sdiff_eq_filter]
        have hfilt :
            ((boundaryLeft G' hsplit).image partner).filter (fun w ↦ w ∉ S) =
              ((boundaryLeft G' hsplit).filter (fun v ↦ partner v ∉ S)).image partner := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hw⟩
            exact ⟨v, ⟨hv, hw⟩, rfl⟩
          · rintro ⟨v, ⟨hv, hw⟩, rfl⟩
            exact ⟨⟨v, hv, rfl⟩, hw⟩
        rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_image (fun a ha b hb hab ↦
          hpart_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab),
          Finset.sum_filter]
      rw [hL, hR, ← Finset.sum_add_distrib]
      have hBL_eq :
          boundaryLeft G' hsplit =
            eSet.attach.image fun e ↦ G.conCoord p e.1 (Finset.mem_filter.mp e.2).1 := by
        ext v
        rw [mem_boundaryLeft_iff G' hsplit]
        simp only [WeightedCircuit.tileSubcircuit, WeightedCircuit.restrict,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          eSet, Finset.mem_filter]
        constructor
        · rintro ⟨q, rfl, e, he, hnb, rfl⟩
          exact ⟨e, ⟨he, hnb⟩, rfl⟩
        · rintro ⟨e, ⟨he, hnb⟩, rfl⟩
          exact ⟨p, rfl, e, he, hnb, rfl⟩
      have hcon_inj :
          Function.Injective (fun e : {x // x ∈ eSet} ↦
            G.conCoord p e.1 (Finset.mem_filter.mp e.2).1) := by
        intro a b hab
        exact Subtype.ext (G.conCoord_eq_iff.mp hab).2
      rw [hBL_eq, Finset.sum_image (fun a _ b _ hab ↦ hcon_inj hab)]
      have hsum_new :
          ∑ pe ∈ newEdges, edgeDisagreement G S pe =
            ∑ e ∈ eSet.attach, edgeDisagreement G S (toEdge e.1) := by
        rw [Finset.sum_image htoEdge_inj, ← Finset.sum_attach eSet]
      rw [hsum_new]
      have hcard_eSet : eSet.card = ∑ _e ∈ eSet.attach, (1 : ℕ) := by simp
      rw [hcard_eSet, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have heW : e.1 ∈ (C.tile p).wires := (Finset.mem_filter.mp e.2).1
      have hnb : Edge.neighbor p e.1 ∈ s := (Finset.mem_filter.mp e.2).2
      have hnbC : Edge.neighbor p e.1 ∈ C.cells := hsC hnb
      have he'W : e.1.opp ∈ (C.tile (Edge.neighbor p e.1)).wires :=
        (C.wire_match p hpC e.1 hnbC).mp heW
      have hpeq : partner (G.conCoord p e.1 heW) =
          G.conCoord (Edge.neighbor p e.1) e.1.opp he'W :=
        hpart_form p (by simp [WeightedCircuit.tileSubcircuit, WeightedCircuit.restrict])
          e.1 heW hnb
      have hadj : kingGraph.Adj (G.conCoord p e.1 heW)
          (G.conCoord (Edge.neighbor p e.1) e.1.opp he'W) :=
        G.conCoord_adj_neighbor hpC heW hnbC
      have hnotboth : ¬ (G.conCoord p e.1 heW ∈ S ∧
          G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∈ S) :=
        fun ⟨h1, h2⟩ ↦ hSind h1 h2 hadj.ne hadj
      rw [hpeq]
      have hdis_eq :
          edgeDisagreement G S (toEdge e.1) =
            if G.conCoord p e.1 heW ∉ S ∧
                G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∉ S
            then 1 else 0 := by
        dsimp only [toEdge]
        by_cases heRT : e.1 = .right ∨ e.1 = .top
        · simp only [heRT, ↓reduceIte]
          rw [edgeDisagreement_of_mem G S hpC heW hnbC]
          have hagree_iff :
              (G.wireAssignment S ⟨(p, e.1), hpC, heW⟩ =
                G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩) ↔
              ¬ (G.conCoord p e.1 heW ∉ S ∧
                  G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∉ S) := by
            simp only [CompiledCircuit.wireAssignment, Edge.wireVal_eq_opp_iff]
            by_cases h1 : G.conCoord p e.1 heW ∈ S <;>
              by_cases h2 : G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∈ S
            · exact absurd ⟨h1, h2⟩ hnotboth
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          by_cases hnot : G.conCoord p e.1 heW ∉ S ∧
              G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∉ S
          · have hneq : G.wireAssignment S ⟨(p, e.1), hpC, heW⟩ ≠
                G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩ :=
              fun heq ↦ (hagree_iff.mp heq) hnot
            simp [hnot, hneq]
          · have heq : G.wireAssignment S ⟨(p, e.1), hpC, heW⟩ =
                G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩ :=
              hagree_iff.mpr hnot
            simp [hnot, heq]
        · simp only [heRT, ↓reduceIte]
          have hnb_opp : Edge.neighbor (Edge.neighbor p e.1) e.1.opp ∈ C.cells := by
            simpa using hpC
          rw [edgeDisagreement_of_mem G S hnbC he'W hnb_opp]
          have hcon_eq :
              G.conCoord (Edge.neighbor (Edge.neighbor p e.1) e.1.opp) e.1.opp.opp
                ((C.wire_match (Edge.neighbor p e.1) hnbC e.1.opp hnb_opp).mp he'W) =
                G.conCoord p e.1 heW :=
            G.conCoord_congr (Edge.neighbor_opp p e.1) (Edge.opp_opp e.1)
          have hagree_iff :
              (G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩ =
                G.wireAssignment S
                  ⟨(Edge.neighbor (Edge.neighbor p e.1) e.1.opp, e.1.opp.opp), hnb_opp,
                    (C.wire_match (Edge.neighbor p e.1) hnbC e.1.opp hnb_opp).mp he'W⟩) ↔
              ¬ (G.conCoord p e.1 heW ∉ S ∧
                  G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∉ S) := by
            dsimp only [CompiledCircuit.wireAssignment]
            rw [hcon_eq, Edge.wireVal_eq_opp_iff]
            by_cases h1 : G.conCoord p e.1 heW ∈ S <;>
              by_cases h2 : G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∈ S
            · exact absurd ⟨h1, h2⟩ hnotboth
            all_goals simp [h1, h2]
          by_cases hnot : G.conCoord p e.1 heW ∉ S ∧
              G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∉ S
          · have hneq : G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩ ≠
                G.wireAssignment S
                  ⟨(Edge.neighbor (Edge.neighbor p e.1) e.1.opp, e.1.opp.opp), hnb_opp,
                    (C.wire_match (Edge.neighbor p e.1) hnbC e.1.opp hnb_opp).mp he'W⟩ :=
              fun heq ↦ (hagree_iff.mp heq) hnot
            simp only [hnot, hneq, ↓reduceIte, not_false_eq_true, and_self]
          · have heq : G.wireAssignment S ⟨(Edge.neighbor p e.1, e.1.opp), hnbC, he'W⟩ =
                G.wireAssignment S
                  ⟨(Edge.neighbor (Edge.neighbor p e.1) e.1.opp, e.1.opp.opp), hnb_opp,
                    (C.wire_match (Edge.neighbor p e.1) hnbC e.1.opp hnb_opp).mp he'W⟩ :=
              hagree_iff.mpr hnot
            simp only [hnot, heq, ↓reduceIte]
      rw [hdis_eq]
      by_cases h1 : G.conCoord p e.1 heW ∈ S <;>
        by_cases h2 : G.conCoord (Edge.neighbor p e.1) e.1.opp he'W ∈ S
      · exact absurd ⟨h1, h2⟩ hnotboth
      all_goals simp [h1, h2]
    have hsum_attach :
        ∑ q ∈ (insert p s).attach,
            (G.tileSubcircuit q.1 (hU q.2)).circuitWeight δ
              (S ∩ (G.tileSubcircuit q.1 (hU q.2)).vertexSet) =
          (G.tileSubcircuit p hpC).circuitWeight δ (S ∩ (G.tileSubcircuit p hpC).vertexSet) +
          ∑ q ∈ s.attach,
            (G.tileSubcircuit q.1 (hsC q.2)).circuitWeight δ
              (S ∩ (G.tileSubcircuit q.1 (hsC q.2)).vertexSet) := by
      let f : ℤ × ℤ → ℝ := fun q ↦
        if hq : q ∈ C.cells then
          (G.tileSubcircuit q hq).circuitWeight δ (S ∩ (G.tileSubcircuit q hq).vertexSet)
        else 0
      have hLHS : ∑ q ∈ (insert p s).attach, (G.tileSubcircuit q.1 (hU q.2)).circuitWeight δ
            (S ∩ (G.tileSubcircuit q.1 (hU q.2)).vertexSet) = ∑ q ∈ insert p s, f q := by
        rw [← Finset.sum_attach (insert p s)]; exact Finset.sum_congr rfl fun q _ ↦ by simp [f,
          hU q.2]
      have hRHS : ∑ q ∈ s.attach, (G.tileSubcircuit q.1 (hsC q.2)).circuitWeight δ
            (S ∩ (G.tileSubcircuit q.1 (hsC q.2)).vertexSet) = ∑ q ∈ s, f q := by
        rw [← Finset.sum_attach s]; exact Finset.sum_congr rfl fun q _ ↦ by simp [f, hsC q.2]
      rw [hLHS, hRHS, Finset.sum_insert hp_not_mem]; simp [f, hpC]
    have hcard_union : C'.sharedWireEdges.card =
        (C.restrict s hsC).sharedWireEdges.card + eSet.card := by
      rw [hshared_eq, Finset.card_union_of_disjoint hnew_disj,
        Finset.card_image_of_injOn htoEdge_inj]
    have hsum_dis_union : ∑ pe ∈ C'.sharedWireEdges, edgeDisagreement G S pe =
        (∑ pe ∈ (C.restrict s hsC).sharedWireEdges, edgeDisagreement G S pe) +
          ∑ pe ∈ newEdges, edgeDisagreement G S pe := by
      rw [hshared_eq, Finset.sum_union hnew_disj]
    dsimp only [C', G'] at hw hB_sdiff hcard_union hsum_dis_union ⊢
    rw [hw, hB_sdiff, hsum_attach, hcard_union, hsum_dis_union]; push_cast; ring

end Papers.arxiv_2505_00182

end
