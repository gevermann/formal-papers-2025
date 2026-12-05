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

public import Papers.arxiv_2505_00182.Gadgets

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Circuit and Compilation Examples (Examples 3.1 and 3.6)

This module formalizes the two worked examples of Section 3 of
*Quantum Approaches to the Quadratic Assignment Problem* (`arXiv:2505.00182`):

- **Example 3.1 (`ex:circuit-ex`, `main.tex:412-429`)**: `example31CBOP`, `example31Circuit`, and
  `example31Circuit_encodes`.
- **Example 3.6 (`ex:correctness-ex`, `main.tex:598-622`)**: `example36Circuit`,
  `example36TileCompiled`, `example36Compiled`, `example36_tile_correct`,
  `example36_combined_correct_ge_half`, and `example36_combined_not_correct_all_delta`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Example 3.1 (`ex:circuit-ex`, `main.tex:412-429`) -/

/-- The 3-variable CBOP of **Example 3.1 (`ex:circuit-ex`, `main.tex:412-418`)**:
variables `x₁, x₂, x₃`, constraints `xᵢ ∨ xⱼ = 1` for `1 ≤ i < j ≤ 3`, and weight
`w₁ x₁ + w₂ x₂ + w₃ x₃ + w₄ x₁ x₂ x₃`. -/
def example31CBOP (w₁ w₂ w₃ w₄ : ℝ) : CBOP (Fin 3) where
  valid := {x | (x 0 = true ∨ x 1 = true) ∧ (x 0 = true ∨ x 2 = true) ∧ (x 1 = true ∨ x 2 = true)}
  weight x :=
    w₁ * boolToReal (x 0) + w₂ * boolToReal (x 1) + w₃ * boolToReal (x 2) +
    w₄ * boolToReal (x 0) * boolToReal (x 1) * boolToReal (x 2)

/-- Single-wire biased variable tile on edge `left` (`3`) for `x₃` in Example 3.1. -/
private def ex31VarLeftTile (w : ℝ) : CircuitTile where
  wires := {.left}
  validSet := Set.univ
  valid_congr _ _ _ := Iff.rfl
  weight a := if a .left then w else 0
  weight_congr a b hab := by rw [hab .left (by simp)]

/-- `(0,0)`-restricted AND tile on `{top, right, left}` (inputs `top, right`, output `left`) for
Example 3.1. -/
private def ex31AndTile : CircuitTile where
  wires := {.top, .right, .left}
  validSet := {a | (a .top = true ∨ a .right = true) ∧ a .left = (a .top && a .right)}
  valid_congr a b hab := by
    change ((a .top = true ∨ a .right = true) ∧ a .left = (a .top && a .right)) ↔
      ((b .top = true ∨ b .right = true) ∧ b .left = (b .top && b .right))
    rw [hab .top (by simp), hab .right (by simp), hab .left (by simp)]
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Bottom-left `(0,0)`-restricted, `(1,1)`-biased endpoint intersection tile (`main.tex:424,429`).
-/
private def ex31CornerTile (w₄ : ℝ) : CircuitTile where
  wires := {.top, .right}
  validSet := {a | a .top = true ∨ a .right = true}
  valid_congr a b hab := by
    change (a .top = true ∨ a .right = true) ↔ (b .top = true ∨ b .right = true)
    rw [hab .top (by simp), hab .right (by simp)]
  weight a := if a .top && a .right then w₄ else 0
  weight_congr a b hab := by rw [hab .top (by simp), hab .right (by simp)]

private def ex31Cells : Finset (ℤ × ℤ) := {(0, 1), (1, 1), (2, 0), (1, 0), (0, 0)}

private def ex31Tile (w₁ w₂ w₃ w₄ : ℝ) (p : ℤ × ℤ) : CircuitTile :=
  if p = (0, 1) then varBiasTile w₁
  else if p = (1, 1) then varBiasTile w₂
  else if p = (2, 0) then ex31VarLeftTile w₃
  else if p = (1, 0) then ex31AndTile
  else ex31CornerTile w₄

/-- The 5-tile closed weighted circuit of **Example 3.1 (`ex:circuit-ex`, `main.tex:412-429`)**. -/
def example31Circuit (w₁ w₂ w₃ w₄ : ℝ) : WeightedCircuit where
  cells := ex31Cells
  tile := ex31Tile w₁ w₂ w₃ w₄
  wire_match p hp e hq := by
    simp only [ex31Cells, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases e <;>
      simp [ex31Tile, ex31VarLeftTile,
        ex31AndTile, ex31CornerTile] at hq ⊢

/-- **Example 3.1 (`ex:circuit-ex`, `main.tex:412-429`)**: `example31Circuit w₁ w₂ w₃ w₄` is closed
and encodes `example31CBOP w₁ w₂ w₃ w₄` with constant offset `0`. -/
theorem example31Circuit_encodes (w₁ w₂ w₃ w₄ : ℝ) :
    (example31Circuit w₁ w₂ w₃ w₄).IsClosed ∧
    Encodes (example31Circuit w₁ w₂ w₃ w₄).toCBOP (example31CBOP w₁ w₂ w₃ w₄) := by
  let C := example31Circuit w₁ w₂ w₃ w₄
  have hclosed : C.IsClosed := by
    rw [WeightedCircuit.isClosed_iff]
    intro p hp e he
    simp only [C, example31Circuit, ex31Cells, Finset.mem_insert, Finset.mem_singleton] at hp he ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases e <;>
      simp [ex31Tile, ex31VarLeftTile, ex31AndTile,
        ex31CornerTile] at he ⊢
  refine ⟨hclosed, ?_⟩
  have hp01 : (0, 1) ∈ C.cells := by simp [C, example31Circuit, ex31Cells]
  have hp11 : (1, 1) ∈ C.cells := by simp [C, example31Circuit, ex31Cells]
  have hp20 : (2, 0) ∈ C.cells := by simp [C, example31Circuit, ex31Cells]
  have hp10 : (1, 0) ∈ C.cells := by simp [C, example31Circuit, ex31Cells]
  have hp00 : (0, 0) ∈ C.cells := by simp [C, example31Circuit, ex31Cells]
  have he01 : Edge.bottom ∈ (C.tile (0, 1)).wires := by
    simp [C, example31Circuit, ex31Tile]
  have he11 : Edge.bottom ∈ (C.tile (1, 1)).wires := by
    simp [C, example31Circuit, ex31Tile]
  have he20 : Edge.left ∈ (C.tile (2, 0)).wires := by
    simp [C, example31Circuit, ex31Tile, ex31VarLeftTile]
  let f : (WireId C → Bool) → (Fin 3 → Bool) := fun a i ↦
    match i with
    | ⟨0, _⟩ => a ⟨((0, 1), .bottom), hp01, he01⟩
    | ⟨1, _⟩ => a ⟨((1, 1), .bottom), hp11, he11⟩
    | ⟨2, _⟩ => a ⟨((2, 0), .left), hp20, he20⟩
  rw [encodes_iff]
  refine ⟨f, 0, encodesWith_iff.mpr ⟨?_, fun a ha ↦ ?_⟩⟩
  · ext x
    simp only [Set.mem_image, WeightedCircuit.mem_toCBOP_valid_iff, example31CBOP,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [WeightedCircuit.isValidAssignment_iff] at ha
      have he00t : Edge.top ∈ (C.tile (0, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31CornerTile]
      have he00r : Edge.right ∈ (C.tile (0, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31CornerTile]
      have he10t : Edge.top ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      have he10r : Edge.right ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      have he10l : Edge.left ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      have h1_eq : a ⟨((0, 1), .bottom), hp01, he01⟩ = a ⟨((0, 0), .top), hp00, he00t⟩ :=
        ha.2 (0, 1) hp01 .bottom he01 hp00
      have h2_eq : a ⟨((1, 1), .bottom), hp11, he11⟩ = a ⟨((1, 0), .top), hp10, he10t⟩ :=
        ha.2 (1, 1) hp11 .bottom he11 hp10
      have h3_eq : a ⟨((2, 0), .left), hp20, he20⟩ = a ⟨((1, 0), .right), hp10, he10r⟩ :=
        ha.2 (2, 0) hp20 .left he20 hp10
      have h23_eq : a ⟨((1, 0), .left), hp10, he10l⟩ = a ⟨((0, 0), .right), hp00, he00r⟩ :=
        ha.2 (1, 0) hp10 .left he10l hp00
      have hand := ha.1 (1, 0) hp10
      have hcor := ha.1 (0, 0) hp00
      change (C.tileEval a (1, 0) hp10 .top = true ∨ C.tileEval a (1, 0) hp10 .right = true) ∧
        C.tileEval a (1, 0) hp10 .left =
          (C.tileEval a (1, 0) hp10 .top && C.tileEval a (1, 0) hp10 .right) at hand
      change C.tileEval a (0, 0) hp00 .top = true ∨
        C.tileEval a (0, 0) hp00 .right = true at hcor
      rw [WeightedCircuit.tileEval_of_mem C a hp10 he10t,
        WeightedCircuit.tileEval_of_mem C a hp10 he10r,
        WeightedCircuit.tileEval_of_mem C a hp10 he10l] at hand
      rw [WeightedCircuit.tileEval_of_mem C a hp00 he00t,
        WeightedCircuit.tileEval_of_mem C a hp00 he00r] at hcor
      have hf0 : f a 0 = a ⟨((0, 1), .bottom), hp01, he01⟩ := rfl
      have hf1 : f a 1 = a ⟨((1, 1), .bottom), hp11, he11⟩ := rfl
      have hf2 : f a 2 = a ⟨((2, 0), .left), hp20, he20⟩ := rfl
      rw [hf0, hf1, hf2, h1_eq, h2_eq, h3_eq]
      obtain ⟨h23or, h23out⟩ := hand
      rw [← h23_eq, h23out] at hcor
      rcases hcor with h1t | h23t
      · exact ⟨Or.inl h1t, Or.inl h1t, h23or⟩
      · simp only [Bool.and_eq_true] at h23t
        exact ⟨Or.inr h23t.1, Or.inr h23t.2, h23or⟩
    · rintro ⟨h01, h02, h12⟩
      have he00t : Edge.top ∈ (C.tile (0, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31CornerTile]
      have he00r : Edge.right ∈ (C.tile (0, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31CornerTile]
      have he10t : Edge.top ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      have he10r : Edge.right ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      have he10l : Edge.left ∈ (C.tile (1, 0)).wires := by
        simp [C, example31Circuit, ex31Tile, ex31AndTile]
      let a : WireId C → Bool := fun ⟨⟨p, e⟩, _, _⟩ ↦
        if p = (0, 1) then x 0
        else if p = (1, 1) then x 1
        else if p = (2, 0) then x 2
        else if p = (1, 0) then
          match e with
          | .top => x 1
          | .right => x 2
          | _ => x 1 && x 2
        else
          match e with
          | .top => x 0
          | _ => x 1 && x 2
      refine ⟨a, ?_, ?_⟩
      · rw [WeightedCircuit.isValidAssignment_iff]
        refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ ?_⟩
        · have hp' := hp
          simp only [example31Circuit, ex31Cells, Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with rfl | rfl | rfl | rfl | rfl
          · trivial
          · trivial
          · trivial
          · change (C.tileEval a (1, 0) hp .top = true ∨ C.tileEval a (1, 0) hp .right = true) ∧
              C.tileEval a (1, 0) hp .left =
                (C.tileEval a (1, 0) hp .top && C.tileEval a (1, 0) hp .right)
            rw [WeightedCircuit.tileEval_of_mem C a hp he10t,
              WeightedCircuit.tileEval_of_mem C a hp he10r,
              WeightedCircuit.tileEval_of_mem C a hp he10l]
            exact ⟨h12, rfl⟩
          · change C.tileEval a (0, 0) hp .top = true ∨ C.tileEval a (0, 0) hp .right = true
            rw [WeightedCircuit.tileEval_of_mem C a hp he00t,
              WeightedCircuit.tileEval_of_mem C a hp he00r]
            dsimp only [a]
            cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
              simp [hx0, hx1, hx2] at h01 h02 h12 ⊢
        · simp only [example31Circuit, ex31Cells, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases e <;>
            simp [C, example31Circuit, ex31Tile, ex31VarLeftTile, ex31AndTile, ex31CornerTile,
              a] at he hq ⊢
      · ext i; fin_cases i <;> rfl
  · rw [WeightedCircuit.mem_toCBOP_valid_iff, WeightedCircuit.isValidAssignment_iff] at ha
    rw [WeightedCircuit.toCBOP_weight, WeightedCircuit.assignmentWeight_eq_sum]
    have he00t : Edge.top ∈ (C.tile (0, 0)).wires := by
      simp [C, example31Circuit, ex31Tile, ex31CornerTile]
    have he00r : Edge.right ∈ (C.tile (0, 0)).wires := by
      simp [C, example31Circuit, ex31Tile, ex31CornerTile]
    have he10t : Edge.top ∈ (C.tile (1, 0)).wires := by
      simp [C, example31Circuit, ex31Tile, ex31AndTile]
    have he10r : Edge.right ∈ (C.tile (1, 0)).wires := by
      simp [C, example31Circuit, ex31Tile, ex31AndTile]
    have he10l : Edge.left ∈ (C.tile (1, 0)).wires := by
      simp [C, example31Circuit, ex31Tile, ex31AndTile]
    have h1_eq : a ⟨((0, 1), .bottom), hp01, he01⟩ = a ⟨((0, 0), .top), hp00, he00t⟩ :=
      ha.2 (0, 1) hp01 .bottom he01 hp00
    have h2_eq : a ⟨((1, 1), .bottom), hp11, he11⟩ = a ⟨((1, 0), .top), hp10, he10t⟩ :=
      ha.2 (1, 1) hp11 .bottom he11 hp10
    have h3_eq : a ⟨((2, 0), .left), hp20, he20⟩ = a ⟨((1, 0), .right), hp10, he10r⟩ :=
      ha.2 (2, 0) hp20 .left he20 hp10
    have h23_eq : a ⟨((1, 0), .left), hp10, he10l⟩ = a ⟨((0, 0), .right), hp00, he00r⟩ :=
      ha.2 (1, 0) hp10 .left he10l hp00
    have hand := ha.1 (1, 0) hp10
    change (C.tileEval a (1, 0) hp10 .top = true ∨ C.tileEval a (1, 0) hp10 .right = true) ∧
      C.tileEval a (1, 0) hp10 .left =
        (C.tileEval a (1, 0) hp10 .top && C.tileEval a (1, 0) hp10 .right) at hand
    rw [WeightedCircuit.tileEval_of_mem C a hp10 he10t,
      WeightedCircuit.tileEval_of_mem C a hp10 he10r,
      WeightedCircuit.tileEval_of_mem C a hp10 he10l] at hand
    have hsum_cells :
        ∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval a p.1 p.2) =
          (C.tile (0, 1)).weight (C.tileEval a (0, 1) hp01) +
          (C.tile (1, 1)).weight (C.tileEval a (1, 1) hp11) +
          (C.tile (2, 0)).weight (C.tileEval a (2, 0) hp20) +
          (C.tile (1, 0)).weight (C.tileEval a (1, 0) hp10) +
          (C.tile (0, 0)).weight (C.tileEval a (0, 0) hp00) := by
      let g : ℤ × ℤ → ℝ :=
        fun p ↦ if hp : p ∈ C.cells then (C.tile p).weight (C.tileEval a p hp) else 0
      have h1 : ∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval a p.1 p.2) =
          ∑ p ∈ C.cells, g p := by
        rw [← Finset.sum_attach C.cells]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]
      rw [h1]
      change ∑ p ∈ ({(0, 1), (1, 1), (2, 0), (1, 0), (0, 0)} : Finset (ℤ × ℤ)), g p = _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [g, hp01, hp11, hp20, hp10, hp00, ↓reduceDIte]
      ring
    rw [hsum_cells]
    change (w₁ * boolToReal (f a 0) + w₂ * boolToReal (f a 1) + w₃ * boolToReal (f a 2) +
        w₄ * boolToReal (f a 0) * boolToReal (f a 1) * boolToReal (f a 2)) =
      ((if C.tileEval a (0, 1) hp01 .bottom then w₁ else 0) +
        (if C.tileEval a (1, 1) hp11 .bottom then w₂ else 0) +
        (if C.tileEval a (2, 0) hp20 .left then w₃ else 0) + 0 +
        (if C.tileEval a (0, 0) hp00 .top && C.tileEval a (0, 0) hp00 .right then w₄ else 0)) + 0
    rw [WeightedCircuit.tileEval_of_mem C a hp01 he01,
      WeightedCircuit.tileEval_of_mem C a hp11 he11,
      WeightedCircuit.tileEval_of_mem C a hp20 he20,
      WeightedCircuit.tileEval_of_mem C a hp00 he00t,
      WeightedCircuit.tileEval_of_mem C a hp00 he00r]
    have hf0 : f a 0 = a ⟨((0, 1), .bottom), hp01, he01⟩ := rfl
    have hf1 : f a 1 = a ⟨((1, 1), .bottom), hp11, he11⟩ := rfl
    have hf2 : f a 2 = a ⟨((2, 0), .left), hp20, he20⟩ := rfl
    rw [hf0, hf1, hf2, ← h1_eq, ← h23_eq, hand.2, ← h2_eq, ← h3_eq]
    cases a ⟨((0, 1), .bottom), hp01, he01⟩ <;>
      cases a ⟨((1, 1), .bottom), hp11, he11⟩ <;>
      cases a ⟨((2, 0), .left), hp20, he20⟩ <;> simp

/-! ### Example 3.6 (`ex:correctness-ex`, `main.tex:598-622`) -/

/-- Two-tile horizontal unbiased wire circuit of **Example 3.6 (`ex:correctness-ex`,
`main.tex:598-622`)**. -/
def example36Circuit : WeightedCircuit where
  cells := {(0, 0), (1, 0)}
  tile _ := wireHTile
  wire_match p hp e hq := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> cases e <;>
      simp at hq ⊢

/-- Vertex bias offset (`-w` on endpoints, `+w` on interior vertices) in Example 3.6. -/
@[expose]
def ex36Bias (w : ℝ) (u : Fin 4 × Fin 4) : ℝ :=
  if u = pt 0 1 ∨ u = pt 3 1 then -w else if u = pt 1 1 ∨ u = pt 2 1 then w else 0

/-- Biased `4 × 4` horizontal wire tile compilation used in **Example 3.6** (`2δ - w` on
connecting vertices `(0, 1), (3, 1)` and `2δ + w` on internal vertices `(1, 1), (2, 1)`). -/
@[expose]
def example36TileCompiled (w : ℝ) : CompiledTile wireHTile where
  verts := {pt 3 1, pt 0 1, pt 1 1, pt 2 1}
  conVertex e _ := if e = .right then pt 3 1 else pt 0 1
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [wireHTile_wires, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [onEdge_right_iff, onEdge_left_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp, by simp⟩
    · exact Or.inr ⟨.left, by simp, by simp⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ u := 2 * δ + ex36Bias w u

/-- Compiled two-wire circuit graph `G_C` of **Example 3.6 (`main.tex:598-622`)**. -/
def example36Compiled (w : ℝ) : CompiledCircuit example36Circuit where
  compile _ := example36TileCompiled w

/-- On each individual tile `G₁`, `G₂` of **Example 3.6 (`main.tex:621`)**, `Gᵢ` is a correct
compilation for all `δ > 0` with `kᵢ = 5` and sharp parameter `wTildeᵢ = w` (achieved by the
single-vertex invalid independent set `{globalCoord p (1, 1)}` of circuit weight `4δ + w`). -/
theorem example36_tile_correct {w : ℝ} (hw : 0 < w) (p : ℤ × ℤ)
    (hp : p ∈ example36Circuit.cells) :
    IsCorrectCompilationWith ((example36Compiled w).tileSubcircuit p hp) 5 w ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ S : Finset (ℤ × ℤ), S ⊆ ((example36Compiled w).tileSubcircuit p hp).vertexSet ∧
        kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
        ¬ (example36Circuit.tileSubcircuit p hp).IsValidAssignment
            (((example36Compiled w).tileSubcircuit p hp).wireAssignment S) ∧
        ((example36Compiled w).tileSubcircuit p hp).circuitWeight δ S = 4 * δ + w := by
  have hcon : localConVerts (example36TileCompiled w) = {pt 3 1, pt 0 1} := by
    ext u; simp only [mem_localConVerts_iff, wireHTile_wires, example36TileCompiled,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨.right, by simp, by simp⟩
      · exact ⟨.left, by simp, by simp⟩
  have hloc : IsLocalCorrectCompilation (example36TileCompiled w) 5 w := by
    rw [isLocalCorrectCompilation_iff]
    refine ⟨hw.le, fun _ _ ↦ by simp [hw.le],
      fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
    · have ha' : a .right = a .left := ha
      cases hv : a .right
      · have hl : a .left = false := ha'.symm.trans hv
        let S0 : Finset (Fin 4 × Fin 4) := {pt 0 1, pt 2 1}
        have hS0ind : IsLocalIndep S0 :=
          isLocalIndep_of_list_eq [pt 0 1, pt 2 1] (by simp [S0]) (by decide)
        refine ⟨S0, by dsimp only [S0, example36TileCompiled]; decide, hS0ind, fun e he ↦ ?_, ?_⟩
        · simp only [wireHTile_wires, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;>
            rw [localWireAssign_of_mem _ _ (by simp)] <;>
            simp [S0, example36TileCompiled, hv, hl]
        · rw [localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt
            (ex36Bias w) δ (fun _ _ ↦ by simp [example36TileCompiled])
            (by dsimp only [S0, example36TileCompiled]; decide)]
          have hdw : localDeltaWeight uniformTwoDwt (example36TileCompiled w) S0 = 5 := by
            rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
          have hbw : ∑ u ∈ S0, ex36Bias w u = 0 := by
            simp [S0, ex36Bias]
          rw [hdw]; simp [hbw]
      · have hl : a .left = true := ha'.symm.trans hv
        let S0 : Finset (Fin 4 × Fin 4) := {pt 1 1, pt 3 1}
        have hS0ind : IsLocalIndep S0 :=
          isLocalIndep_of_list_eq [pt 1 1, pt 3 1] (by simp [S0]) (by decide)
        refine ⟨S0, by dsimp only [S0, example36TileCompiled]; decide, hS0ind, fun e he ↦ ?_, ?_⟩
        · simp only [wireHTile_wires, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;>
            rw [localWireAssign_of_mem _ _ (by simp)] <;>
            simp [S0, example36TileCompiled, hv, hl]
        · rw [localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt
            (ex36Bias w) δ (fun _ _ ↦ by simp [example36TileCompiled])
            (by dsimp only [S0, example36TileCompiled]; decide)]
          have hdw : localDeltaWeight uniformTwoDwt (example36TileCompiled w) S0 = 5 := by
            rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; dsimp only [S0]; decide
          have hbw : ∑ u ∈ S0, ex36Bias w u = 0 := by
            simp [S0, ex36Bias]
          rw [hdw]; simp [hbw]
    · have hcw := localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt
        (ex36Bias w) δ (fun _ _ ↦ by simp [example36TileCompiled]) hS
      have hbw_eq : ∑ u ∈ S, ex36Bias w u =
          ((if pt 1 1 ∈ S then (1 : ℝ) else 0) + (if pt 2 1 ∈ S then 1 else 0) -
            (if pt 0 1 ∈ S then 1 else 0) - (if pt 3 1 ∈ S then 1 else 0)) * w := by
        have hsub_all : S ⊆ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} := hS
        conv_lhs => rw [← Finset.inter_eq_right.mpr hsub_all]
        have hsum_ite :
            ∑ u ∈ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} ∩ S, ex36Bias w u =
              ∑ u ∈ ({pt 3 1, pt 0 1, pt 1 1, pt 2 1} : Finset (Fin 4 × Fin 4)),
                if u ∈ S then ex36Bias w u else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        rw [hsum_ite]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, ex36Bias, Prod.mk.injEq, Fin.reduceEq, false_and,
          or_self, or_false, not_false_eq_true, ↓reduceIte, or_true]
        have hite_neg : ∀ (P : Prop) [Decidable P],
            (if P then -w else (0 : ℝ)) = -(if P then w else 0) :=
          fun P _ ↦ by split_ifs <;> ring
        simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, hite_neg]
        ring
      have hdw_eq : localDeltaWeight uniformTwoDwt (example36TileCompiled w) S =
          localDeltaWeight uniformTwoDwt wireHCompiled S := by
        rw [localDeltaWeight_eq_sum_add_card, localDeltaWeight_eq_sum_add_card]
        have hcon' : localConVerts wireHCompiled = {pt 3 1, pt 0 1} := by
          ext u; simp only [mem_localConVerts_iff, wireHTile_wires,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨e, he, rfl⟩
            rcases he with rfl | rfl
            · left; rfl
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨.right, by simp, rfl⟩
            · exact ⟨.left, by simp, rfl⟩
        rw [hcon, hcon']
      have ⟨hd5, hdef, _⟩ :=
        wireH_deficit δ (by simpa [example36TileCompiled] using hS) hSind
      rw [← hdw_eq] at hd5 hdef
      have h01_11 : ¬ (pt 0 1 ∈ S ∧ pt 1 1 ∈ S) := fun ⟨h1, h2⟩ ↦ by
        have := isLocalIndep_iff.mp hSind (pt 0 1) h1 (pt 1 1) h2
        simp [localKingAdj_eq_decide] at this
      have h11_21 : ¬ (pt 1 1 ∈ S ∧ pt 2 1 ∈ S) := fun ⟨h1, h2⟩ ↦ by
        have := isLocalIndep_iff.mp hSind (pt 1 1) h1 (pt 2 1) h2
        simp [localKingAdj_eq_decide] at this
      have h21_31 : ¬ (pt 2 1 ∈ S ∧ pt 3 1 ∈ S) := fun ⟨h1, h2⟩ ↦ by
        have := isLocalIndep_iff.mp hSind (pt 2 1) h1 (pt 3 1) h2
        simp [localKingAdj_eq_decide] at this
      have hx1 : localWireAssign (example36TileCompiled w) S .right =
          Edge.right.wireVal (decide (pt 3 1 ∈ S)) := by
        rw [localWireAssign_of_mem _ _ (by simp)]; simp [example36TileCompiled]
      have hx3 : localWireAssign (example36TileCompiled w) S .left =
          Edge.left.wireVal (decide (pt 0 1 ∈ S)) := by
        rw [localWireAssign_of_mem _ _ (by simp)]; simp [example36TileCompiled]
      have hdR : (localDeltaWeight uniformTwoDwt (example36TileCompiled w) S : ℝ) ≤ 5 := by
        exact_mod_cast hd5
      have hdδ : (localDeltaWeight uniformTwoDwt (example36TileCompiled w) S : ℝ) * δ ≤ 5 * δ :=
        mul_le_mul_of_nonneg_right hdR hδ.le
      refine ⟨fun hv ↦ ?_, fun hnot ↦ ?_⟩
      · have heq : localWireAssign (example36TileCompiled w) S .right =
            localWireAssign (example36TileCompiled w) S .left := hv
        rw [hx1, hx3] at heq
        have hwt0 : wireHTile.weight (localWireAssign (example36TileCompiled w) S) = 0 := rfl
        rw [hcw, hbw_eq, hwt0]
        push_cast
        by_cases h1 : pt 1 1 ∈ S
        · have h0 : pt 0 1 ∉ S := fun h ↦ h01_11 ⟨h, h1⟩
          have h2 : pt 2 1 ∉ S := fun h ↦ h11_21 ⟨h1, h⟩
          by_cases h3 : pt 3 1 ∈ S <;> simp [h0, h1, h2, h3] at heq ⊢
          linarith
        · by_cases h2 : pt 2 1 ∈ S
          · have h3 : pt 3 1 ∉ S := fun h ↦ h21_31 ⟨h2, h⟩
            by_cases h0 : pt 0 1 ∈ S <;> simp [h0, h1, h2, h3] at heq ⊢
            linarith
          · by_cases h0 : pt 0 1 ∈ S <;> by_cases h3 : pt 3 1 ∈ S <;>
              simp [h0, h1, h2, h3] at heq ⊢ <;> linarith
      · have hne : localWireAssign wireHCompiled S .right ≠
        localWireAssign wireHCompiled S .left := by
          intro heq
          apply hnot
          have hsame1 : localWireAssign (example36TileCompiled w) S .right =
              localWireAssign wireHCompiled S .right := by
            rw [localWireAssign_of_mem _ _ (by simp),
              localWireAssign_of_mem _ _ (by simp)]
            rfl
          have hsame3 : localWireAssign (example36TileCompiled w) S .left =
              localWireAssign wireHCompiled S .left := by
            rw [localWireAssign_of_mem _ _ (by simp),
              localWireAssign_of_mem _ _ (by simp)]
            rfl
          exact hsame1.trans (heq.trans hsame3.symm)
        simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
        have hd4 : (localDeltaWeight uniformTwoDwt (example36TileCompiled w) S : ℝ) ≤ 4 := by
          exact_mod_cast (show localDeltaWeight uniformTwoDwt (example36TileCompiled w) S ≤
            4 by omega)
        rw [hcw, hbw_eq]
        push_cast
        by_cases h1 : pt 1 1 ∈ S
        · have h0 : pt 0 1 ∉ S := fun h ↦ h01_11 ⟨h, h1⟩
          have h2 : pt 2 1 ∉ S := fun h ↦ h11_21 ⟨h1, h⟩
          by_cases h3 : pt 3 1 ∈ S <;> (simp [h0, h1, h2, h3]; nlinarith)
        · by_cases h2 : pt 2 1 ∈ S
          · have h3 : pt 3 1 ∉ S := fun h ↦ h21_31 ⟨h2, h⟩
            by_cases h0 : pt 0 1 ∈ S <;> (simp [h0, h1, h2, h3]; nlinarith)
          · by_cases h0 : pt 0 1 ∈ S <;> by_cases h3 : pt 3 1 ∈ S <;>
              (simp [h0, h1, h2, h3]; nlinarith)
  refine ⟨isCorrectCompilationWith_tileSubcircuit_of_local (example36Compiled w) hp hloc,
    fun δ _ ↦ ?_⟩
  let S : Finset (ℤ × ℤ) := {globalCoord p (pt 1 1)}
  have hSsub : S ⊆ ((example36Compiled w).tileSubcircuit p hp).vertexSet := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact ((example36Compiled w).tileSubcircuit p hp).globalCoord_mem_vertexSet_iff.mpr
      ⟨Finset.mem_singleton_self p, by
        simp [example36Compiled,
          example36TileCompiled]⟩
  have hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) := by simp [S]
  have hslice : localTileSlice (example36Compiled w) p S = {pt 1 1} := by
    ext u
    simp only [mem_localTileSlice_iff, S, Finset.mem_singleton, globalCoord_eq_iff, true_and]
    exact ⟨And.right, fun h ↦ ⟨by simp [example36Compiled, example36TileCompiled, h], h⟩⟩
  refine ⟨S, hSsub, hSind, ?_, ?_⟩
  · intro hv
    rw [WeightedCircuit.isValidAssignment_iff] at hv
    have htv := hv.1 p (Finset.mem_singleton_self p)
    have her : Edge.right ∈ ((example36Circuit.tileSubcircuit p hp).tile p).wires := by
      simp [example36Circuit]
    have hel : Edge.left ∈ ((example36Circuit.tileSubcircuit p hp).tile p).wires := by
      simp [example36Circuit]
    have hr : (example36Circuit.tileSubcircuit p hp).tileEval
        (((example36Compiled w).tileSubcircuit p hp).wireAssignment S) p
        (Finset.mem_singleton_self p) .right = false := by
      rw [WeightedCircuit.tileEval_of_mem _ _ (Finset.mem_singleton_self p) her,
        CompiledCircuit.wireAssignment_apply _ S p (Finset.mem_singleton_self p) .right her,
        CompiledCircuit.conCoord_eq]
      simp [S, example36Compiled,
        example36TileCompiled, globalCoord_eq_iff]
    have hl : (example36Circuit.tileSubcircuit p hp).tileEval
        (((example36Compiled w).tileSubcircuit p hp).wireAssignment S) p
        (Finset.mem_singleton_self p) .left = true := by
      rw [WeightedCircuit.tileEval_of_mem _ _ (Finset.mem_singleton_self p) hel,
        CompiledCircuit.wireAssignment_apply _ S p (Finset.mem_singleton_self p) .left hel,
        CompiledCircuit.conCoord_eq]
      simp [S, example36Compiled,
        example36TileCompiled, globalCoord_eq_iff]
    have hcontra : (example36Circuit.tileSubcircuit p hp).tileEval
        (((example36Compiled w).tileSubcircuit p hp).wireAssignment S) p
        (Finset.mem_singleton_self p) .right =
        (example36Circuit.tileSubcircuit p hp).tileEval
        (((example36Compiled w).tileSubcircuit p hp).wireAssignment S) p
        (Finset.mem_singleton_self p) .left := htv
    rw [hr, hl] at hcontra
    exact Bool.false_ne_true hcontra
  · have hinter : S ∩ ((example36Compiled w).tileSubcircuit p hp).vertexSet = S :=
      Finset.inter_eq_left.mpr hSsub
    rw [← hinter, tileSubcircuit_circuitWeight_eq_local (example36Compiled w) hp δ S, hslice]
    change localCircuitWeight (example36TileCompiled w) δ {pt 1 1} = 4 * δ + w
    rw [localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt (ex36Bias w)
      δ (fun _ _ ↦ by simp [example36TileCompiled])
      (by dsimp only [example36TileCompiled]; decide)]
    have hdw : localDeltaWeight uniformTwoDwt (example36TileCompiled w) {pt 1 1} = 4 := by
      rw [localDeltaWeight_eq_sum_add_card]; rw [hcon]; decide
    rw [hdw]; simp [ex36Bias]

/-- **Example 3.6 (`ex:correctness-ex`, `main.tex:598-622`)**: For every `w > 0` and every
`δ ≥ w / 2` (in particular all `δ > w`, strictly improving Theorem 3.5's `w̃ = 2w` bound), the
compiled two-wire graph `example36Compiled w` achieves valid circuit weight `9δ` and bounds every
invalid independent set by `8δ + w` (attained by `S = {(1,1), (4,1), (6,1)}`, whose restriction
to tile `(0,0)` has circuit weight `4δ + w`). -/
theorem example36_combined_correct_ge_half {w δ : ℝ} (hw : 0 < w) (hδ : w / 2 ≤ δ) :
    let G := example36Compiled w
    (∀ x : WireId example36Circuit → Bool, example36Circuit.IsValidAssignment x →
      ∃ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet ∧ kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
        G.wireAssignment S = x ∧ G.circuitWeight δ S = 9 * δ) ∧
    (∀ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet → kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) →
      (example36Circuit.IsValidAssignment (G.wireAssignment S) → G.circuitWeight δ S ≤ 9 * δ) ∧
      (¬ example36Circuit.IsValidAssignment (G.wireAssignment S) →
        G.circuitWeight δ S ≤ 8 * δ + w)) ∧
    (∃ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet ∧ kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
      ¬ example36Circuit.IsValidAssignment (G.wireAssignment S) ∧
      G.circuitWeight δ S = 8 * δ + w) := by
  let G := example36Compiled w
  have hδpos : 0 < δ := by linarith
  have hp0 : (0, 0) ∈ example36Circuit.cells := by simp [example36Circuit]
  have hp1 : (1, 0) ∈ example36Circuit.cells := by simp [example36Circuit]
  have hsplit : SplitsInto example36Circuit
      (example36Circuit.tileSubcircuit (0, 0) hp0)
      (example36Circuit.tileSubcircuit (1, 0) hp1) :=
    { union_eq := by ext p; simp [example36Circuit]
      disjoint := by simp
      tile_left := rfl
      tile_right := rfl }
  have hBL_card : (boundaryLeft G hsplit).card = 1 := by
    have hBL : boundaryLeft G hsplit = {globalCoord (0, 0) (pt 3 1)} := by
      ext v
      rw [mem_boundaryLeft_iff]
      simp only [WeightedCircuit.tileSubcircuit_cells, Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl, e, he, hq, rfl⟩
        cases e <;> simp at hq
        rw [CompiledCircuit.conCoord_eq]; simp [G, example36Compiled, example36TileCompiled]
      · rintro rfl
        refine ⟨(0, 0), rfl, .right, by simp [example36Circuit],
          by simp, ?_⟩
        rw [CompiledCircuit.conCoord_eq]; simp [G, example36Compiled, example36TileCompiled]
    rw [hBL, Finset.card_singleton]
  have hcorr := isCorrectCompilationWith_split G hsplit
    (example36_tile_correct hw (0, 0) hp0).1 (example36_tile_correct hw (1, 0) hp1).1
  rw [isCorrectCompilationWith_iff] at hcorr
  have hk9 : (5 + 5 - ((boundaryLeft G hsplit).card : ℤ) : ℤ) = 9 := by rw [hBL_card]; norm_num
  have hw0 : ∀ x, example36Circuit.assignmentWeight x = 0 := fun x ↦ by
    rw [WeightedCircuit.assignmentWeight_eq_sum]
    exact Finset.sum_eq_zero fun p _ ↦ rfl
  refine ⟨fun x hx ↦ ?_, fun S hS hSind ↦ ⟨fun hv ↦ ?_, fun hnot ↦ ?_⟩, ?_⟩
  · obtain ⟨S, hSsub, hSind, hSx, hSw⟩ := (hcorr.2.2 δ hδpos).1 x hx
    rw [hk9, hw0 x] at hSw
    exact ⟨S, hSsub, hSind, hSx, by simpa using hSw⟩
  · have hle := ((hcorr.2.2 δ hδpos).2 S hS hSind).1 hv
    rw [hk9, hw0 _] at hle
    simpa using hle
  · -- Decompose `G.circuitWeight δ S` via `circuitWeight_split` into tile 0 and tile 1!
    have hws := circuitWeight_split G hsplit δ hS
    dsimp only at hws
    let S0 := localTileSlice G (0, 0) S
    let S1 := localTileSlice G (1, 0) S
    have h0 :
        (G.restrict (example36Circuit.tileSubcircuit (0,
          0) hp0).cells hsplit.subset_left).circuitWeight
            δ (S ∩ (G.restrict (example36Circuit.tileSubcircuit (0, 0) hp0).cells
              hsplit.subset_left).vertexSet) =
          localCircuitWeight (example36TileCompiled w) δ S0 :=
      tileSubcircuit_circuitWeight_eq_local G hp0 δ S
    have h1 :
        (G.restrict (example36Circuit.tileSubcircuit (1,
          0) hp1).cells hsplit.subset_right).circuitWeight
            δ (S ∩ (G.restrict (example36Circuit.tileSubcircuit (1, 0) hp1).cells
              hsplit.subset_right).vertexSet) =
          localCircuitWeight (example36TileCompiled w) δ S1 :=
      tileSubcircuit_circuitWeight_eq_local G hp1 δ S
    rw [h0, h1] at hws
    have hS0sub : S0 ⊆ (example36TileCompiled w).verts := localTileSlice_subset G (0, 0) S
    have hS1sub : S1 ⊆ (example36TileCompiled w).verts := localTileSlice_subset G (1, 0) S
    have hS0ind : IsLocalIndep S0 := localTileSlice_isLocalIndep G hp0 hSind
    have hS1ind : IsLocalIndep S1 := localTileSlice_isLocalIndep G hp1 hSind
    have hcw0 := localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt
      (ex36Bias w) δ (fun _ _ ↦ by simp [example36TileCompiled]) hS0sub
    have hcw1 := localCircuitWeight_eq_delta_add_bias (example36TileCompiled w) uniformTwoDwt
      (ex36Bias w) δ (fun _ _ ↦ by simp [example36TileCompiled]) hS1sub
    have hcon : localConVerts (example36TileCompiled w) = {pt 3 1, pt 0 1} := by
      ext u; simp only [mem_localConVerts_iff, wireHTile_wires, example36TileCompiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.right, by simp, by simp⟩
        · exact ⟨.left, by simp, by simp⟩
    have hcon' : localConVerts wireHCompiled = {pt 3 1, pt 0 1} := by
      ext u; simp only [mem_localConVerts_iff, wireHTile_wires,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩
        rcases he with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨.right, by simp, rfl⟩
        · exact ⟨.left, by simp, rfl⟩
    have hdw_tile : ∀ (T : Finset (Fin 4 × Fin 4)), T ⊆ (example36TileCompiled w).verts →
        IsLocalIndep T →
        localDeltaWeight uniformTwoDwt (example36TileCompiled w) T ≤ 5 ∧
        (∑ u ∈ T, ex36Bias w u ≤ if localDeltaWeight uniformTwoDwt (example36TileCompiled w) T = 5
          then 0 else w) := by
      intro T hT hTind
      have hd5 := (wireH_deficit δ (by simpa [example36TileCompiled] using hT) hTind).1
      have hdeq : localDeltaWeight uniformTwoDwt (example36TileCompiled w) T =
          localDeltaWeight uniformTwoDwt wireHCompiled T := by
        rw [localDeltaWeight_eq_sum_add_card, localDeltaWeight_eq_sum_add_card, hcon, hcon']
      rw [← hdeq] at hd5
      have hbw_eq : ∑ u ∈ T, ex36Bias w u =
          ((if pt 1 1 ∈ T then (1 : ℝ) else 0) + (if pt 2 1 ∈ T then 1 else 0) -
            (if pt 0 1 ∈ T then 1 else 0) - (if pt 3 1 ∈ T then 1 else 0)) * w := by
        have hsub_all : T ⊆ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} := hT
        conv_lhs => rw [← Finset.inter_eq_right.mpr hsub_all]
        have hsum_ite :
            ∑ u ∈ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} ∩ T, ex36Bias w u =
              ∑ u ∈ ({pt 3 1, pt 0 1, pt 1 1, pt 2 1} : Finset (Fin 4 × Fin 4)),
                if u ∈ T then ex36Bias w u else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        rw [hsum_ite]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, ex36Bias, Prod.mk.injEq, Fin.reduceEq, false_and,
          or_self, or_false, not_false_eq_true, ↓reduceIte, or_true]
        have hite_neg : ∀ (P : Prop) [Decidable P],
            (if P then -w else (0 : ℝ)) = -(if P then w else 0) :=
          fun P _ ↦ by split_ifs <;> ring
        simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, hite_neg]
        ring
      refine ⟨hd5, ?_⟩
      by_cases h5 : localDeltaWeight uniformTwoDwt (example36TileCompiled w) T = 5
      · simp only [h5, ↓reduceIte]
        have hcheck5 :
            allIndepCheck (fun l ↦
              if listDeltaWeight uniformTwoDwt [pt 3 1, pt 0 1] l = 5 then
                decide ((if l.contains (pt 1 1) then (1 : ℤ) else 0) +
                  (if l.contains (pt 2 1) then 1 else 0) ≤
                  (if l.contains (pt 0 1) then 1 else 0) +
                  (if l.contains (pt 3 1) then 1 else 0))
              else true) [pt 3 1, pt 0 1, pt 1 1, pt 2 1] [] = true := by decide
        have hconL : ([pt 3 1, pt 0 1] : List (Fin 4 × Fin 4)).toFinset =
            localConVerts (example36TileCompiled w) := by
          rw [hcon]; ext u; simp
        obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
          [pt 3 1, pt 0 1, pt 1 1, pt 2 1] hcheck5 (by decide)
          (by simpa [example36TileCompiled] using hT) hTind
        rw [listDeltaWeight_eq_localDeltaWeight (example36TileCompiled w) uniformTwoDwt
          [pt 3 1, pt 0 1] res (by decide) hconL hnodup hres, h5] at hok
        simp only [↓reduceIte, decide_eq_true_eq, list_contains_eq_decide_mem hres] at hok
        rw [hbw_eq]
        have hR : ((if pt 1 1 ∈ T then (1 : ℝ) else 0) + (if pt 2 1 ∈ T then 1 else 0)) ≤
            ((if pt 0 1 ∈ T then (1 : ℝ) else 0) + (if pt 3 1 ∈ T then 1 else 0)) := by
          by_cases a0 : pt 0 1 ∈ T <;> by_cases a1 : pt 1 1 ∈ T <;>
            by_cases a2 : pt 2 1 ∈ T <;> by_cases a3 : pt 3 1 ∈ T <;>
            simp [a0, a1, a2, a3] at hok ⊢
        nlinarith
      · simp only [h5, ↓reduceIte]
        have h11_21 : ¬ (pt 1 1 ∈ T ∧ pt 2 1 ∈ T) := fun ⟨a, b⟩ ↦ by
          have := isLocalIndep_iff.mp hTind (pt 1 1) a (pt 2 1) b
          simp [localKingAdj_eq_decide] at this
        rw [hbw_eq]
        by_cases a1 : pt 1 1 ∈ T
        · have a2 : pt 2 1 ∉ T := fun h ↦ h11_21 ⟨a1, h⟩
          by_cases a0 : pt 0 1 ∈ T <;> by_cases a3 : pt 3 1 ∈ T <;>
            simp [a0, a1, a2, a3] <;> linarith
        · by_cases a0 : pt 0 1 ∈ T <;> by_cases a2 : pt 2 1 ∈ T <;> by_cases a3 : pt 3 1 ∈ T <;>
            simp [a0, a1, a2, a3] <;> linarith
    obtain ⟨hd0_le, hb0_le⟩ := hdw_tile S0 hS0sub hS0ind
    obtain ⟨hd1_le, hb1_le⟩ := hdw_tile S1 hS1sub hS1ind
    have hB_ge : 1 ≤ (sharedBoundary G hsplit \ S).card := by
      obtain ⟨partner, hpm, hpinj, hpimg, _⟩ := boundary_matching G hsplit
      have hBL1 : (boundaryLeft G hsplit).card = 1 := hBL_card
      have hv_ex : ∃ v ∈ boundaryLeft G hsplit, True := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (boundaryLeft G hsplit).card)
        exact ⟨v, hv, trivial⟩
      obtain ⟨v, hv, _⟩ := hv_ex
      have hpv : partner v ∈ boundaryRight G hsplit := (hpm v hv).1
      have hadj : kingGraph.Adj v (partner v) := (hpm v hv).2
      have hv_or : v ∉ S ∨ partner v ∉ S := by
        by_contra hboth; push Not at hboth
        exact hSind hboth.1 hboth.2 hadj.ne hadj
      rcases hv_or with h1 | h2
      · exact Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr
          ⟨by rw [sharedBoundary_eq_union]; exact Finset.mem_union_left _ hv, h1⟩⟩
      · exact Finset.card_pos.mpr ⟨partner v, Finset.mem_sdiff.mpr
          ⟨by rw [sharedBoundary_eq_union]; exact Finset.mem_union_right _ hpv, h2⟩⟩
    have hB_geR : (1 : ℝ) ≤ ((sharedBoundary G hsplit \ S).card : ℝ) := by exact_mod_cast hB_ge
    let d0 := localDeltaWeight uniformTwoDwt (example36TileCompiled w) S0
    let d1 := localDeltaWeight uniformTwoDwt (example36TileCompiled w) S1
    have her0 : Edge.right ∈ (example36Circuit.tile (0, 0)).wires := by
      simp [example36Circuit]
    have hel1 : Edge.left ∈ (example36Circuit.tile (1, 0)).wires := by
      simp [example36Circuit]
    have hvL : globalCoord (0, 0) (pt 3 1) ∈ sharedBoundary G hsplit := by
      rw [sharedBoundary_eq_union]
      refine Finset.mem_union_left _ ((mem_boundaryLeft_iff G hsplit).mpr
        ⟨(0, 0), by simp, .right, her0,
          by simp,
          (G.conCoord_eq (0, 0) .right her0).trans
            (by simp [G, example36Compiled, example36TileCompiled])⟩)
    have hvR : globalCoord (1, 0) (pt 0 1) ∈ sharedBoundary G hsplit := by
      rw [sharedBoundary_eq_union]
      refine Finset.mem_union_right _ ((mem_boundaryRight_iff G hsplit).mpr
        ⟨(1, 0), by simp, .left, hel1,
          by simp,
          (G.conCoord_eq (1, 0) .left hel1).trans
            (by simp [G, example36Compiled, example36TileCompiled])⟩)
    have hne_LR : globalCoord (0, 0) (pt 3 1) ≠ globalCoord (1, 0) (pt 0 1) := by
      intro h; have := (globalCoord_eq_iff.mp h).1; norm_num at this
    rw [hws, hcw0, hcw1]
    by_cases h05 : d0 = 5
    · by_cases h15 : d1 = 5
      · -- Both tiles have `d = 5`, so biases are `≤ 0`; since `S` is invalid, the shared edge
        -- must disagree, so `|B \ S| ≥ 2`!
        have hb0' : ∑ u ∈ S0, ex36Bias w u ≤ 0 := by simpa [d0, h05] using hb0_le
        have hb1' : ∑ u ∈ S1, ex36Bias w u ≤ 0 := by simpa [d1, h15] using hb1_le
        have hvalid0 : (example36Circuit.tile (0, 0)).valid (localWireAssign (G.compile (0,
          0)) S0) := by
          have hd0' := (wireH_deficit δ (by simpa [example36TileCompiled] using hS0sub) hS0ind).2.1
          have hdeq : d0 = localDeltaWeight uniformTwoDwt wireHCompiled S0 := by
            dsimp only [d0]; rw [localDeltaWeight_eq_sum_add_card, localDeltaWeight_eq_sum_add_card,
              hcon, hcon']
          rw [← hdeq, h05] at hd0'
          by_contra hne
          have hne' : localWireAssign wireHCompiled S0 .right ≠
            localWireAssign wireHCompiled S0 .left := by
            intro heq; apply hne
            have hsame1 : localWireAssign (example36TileCompiled w) S0 .right =
                localWireAssign wireHCompiled S0 .right := by
              rw [localWireAssign_of_mem _ _ (by simp),
                localWireAssign_of_mem _ _ (by simp)]; rfl
            have hsame3 : localWireAssign (example36TileCompiled w) S0 .left =
                localWireAssign wireHCompiled S0 .left := by
              rw [localWireAssign_of_mem _ _ (by simp),
                localWireAssign_of_mem _ _ (by simp)]; rfl
            exact hsame1.trans (heq.trans hsame3.symm)
          simp [hne'] at hd0'
        have hvalid1 : (example36Circuit.tile (1, 0)).valid (localWireAssign (G.compile (1,
          0)) S1) := by
          have hd1' := (wireH_deficit δ (by simpa [example36TileCompiled] using hS1sub) hS1ind).2.1
          have hdeq : d1 = localDeltaWeight uniformTwoDwt wireHCompiled S1 := by
            dsimp only [d1]; rw [localDeltaWeight_eq_sum_add_card, localDeltaWeight_eq_sum_add_card,
              hcon, hcon']
          rw [← hdeq, h15] at hd1'
          by_contra hne
          have hne' : localWireAssign wireHCompiled S1 .right ≠
            localWireAssign wireHCompiled S1 .left := by
            intro heq; apply hne
            have hsame1 : localWireAssign (example36TileCompiled w) S1 .right =
                localWireAssign wireHCompiled S1 .right := by
              rw [localWireAssign_of_mem _ _ (by simp),
                localWireAssign_of_mem _ _ (by simp)]; rfl
            have hsame3 : localWireAssign (example36TileCompiled w) S1 .left =
                localWireAssign wireHCompiled S1 .left := by
              rw [localWireAssign_of_mem _ _ (by simp),
                localWireAssign_of_mem _ _ (by simp)]; rfl
            exact hsame1.trans (heq.trans hsame3.symm)
          simp [hne'] at hd1'
        -- Both tiles valid ⇒ shared boundary `(3,1) - (4,1)` must have neither vertex in `S`!
        have hB2 : 2 ≤ (sharedBoundary G hsplit \ S).card := by
          have hnotboth_out : globalCoord (0, 0) (pt 3 1) ∉ S ∧
            globalCoord (1, 0) (pt 0 1) ∉ S := by
            by_contra hmem
            have hagree : G.wireAssignment S ⟨((0, 0), .right), hp0, her0⟩ =
                G.wireAssignment S ⟨((1, 0), .left), hp1, hel1⟩ := by
              rw [CompiledCircuit.wireAssignment_apply G S (0, 0) hp0 .right her0,
                CompiledCircuit.wireAssignment_apply G S (1, 0) hp1 .left hel1,
                CompiledCircuit.conCoord_eq, CompiledCircuit.conCoord_eq]
              simp only [G, example36Compiled, example36TileCompiled, ↓reduceIte, reduceCtorEq]
              have hadj : kingGraph.Adj (globalCoord (0, 0) (pt 3 1)) (globalCoord (1,
                0) (pt 0 1)) := by
                rw [kingGraph_adj_iff]; refine ⟨hne_LR, ?_⟩; simp [globalCoord_eq_pair]
              by_cases hL : globalCoord (0, 0) (pt 3 1) ∈ S <;>
                by_cases hR : globalCoord (1, 0) (pt 0 1) ∈ S
              · exact absurd hadj (hSind hL hR hne_LR)
              · simp [hL, hR]
              · simp [hL, hR]
              · exact absurd ⟨hL, hR⟩ hmem
            apply hnot
            rw [WeightedCircuit.isValidAssignment_iff]
            refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ ?_⟩
            · simp only [example36Circuit, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact ((example36Circuit.tile (0, 0)).valid_congr _ _ fun e he ↦ by
                  rw [WeightedCircuit.tileEval_of_mem _ _ hp he,
                    wireAssignment_eq_localWireAssign G hp he S]).mpr hvalid0
              · exact ((example36Circuit.tile (1, 0)).valid_congr _ _ fun e he ↦ by
                  rw [WeightedCircuit.tileEval_of_mem _ _ hp he,
                    wireAssignment_eq_localWireAssign G hp he S]).mpr hvalid1
            · simp only [example36Circuit, Finset.mem_insert, Finset.mem_singleton] at hp hq
              rcases hp with rfl | rfl <;> cases e
              · exact hagree
              · exfalso; simp at hq
              · exfalso; simp at hq
              · exfalso; simp at hq
              · exfalso; simp at hq
              · exfalso; simp at hq
              · exact hagree.symm
              · exfalso; simp at hq
          have hsub2 : ({globalCoord (0, 0) (pt 3 1), globalCoord (1, 0) (pt 0 1)} :
              Finset (ℤ × ℤ)) ⊆ sharedBoundary G hsplit \ S := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hvL, hnotboth_out.1⟩
            · exact Finset.mem_sdiff.mpr ⟨hvR, hnotboth_out.2⟩
          calc 2 = ({globalCoord (0, 0) (pt 3 1), globalCoord (1, 0) (pt 0 1)} :
                Finset (ℤ × ℤ)).card := (Finset.card_pair hne_LR).symm
            _ ≤ (sharedBoundary G hsplit \ S).card := Finset.card_le_card hsub2
        have hB2R : (2 : ℝ) ≤ ((sharedBoundary G hsplit \ S).card : ℝ) := by exact_mod_cast hB2
        have hd0R : (d0 : ℝ) = 5 := by exact_mod_cast h05
        have hd1R : (d1 : ℝ) = 5 := by exact_mod_cast h15
        change (d0 : ℝ) * δ + (∑ u ∈ S0, ex36Bias w u) +
            ((d1 : ℝ) * δ + ∑ u ∈ S1, ex36Bias w u) -
            δ * ((sharedBoundary G hsplit \ S).card : ℝ) ≤ 8 * δ + w
        nlinarith
      · have hd0R : (d0 : ℝ) = 5 := by exact_mod_cast h05
        have hd1R : (d1 : ℝ) ≤ 4 := by exact_mod_cast (show d1 ≤ 4 by omega)
        have hb0' : ∑ u ∈ S0, ex36Bias w u ≤ 0 := by simpa [d0, h05] using hb0_le
        have hb1' : ∑ u ∈ S1, ex36Bias w u ≤ w := by simpa [d1, h15] using hb1_le
        change (d0 : ℝ) * δ + (∑ u ∈ S0, ex36Bias w u) +
            ((d1 : ℝ) * δ + ∑ u ∈ S1, ex36Bias w u) -
            δ * ((sharedBoundary G hsplit \ S).card : ℝ) ≤ 8 * δ + w
        nlinarith
    · by_cases h15 : d1 = 5
      · have hd0R : (d0 : ℝ) ≤ 4 := by exact_mod_cast (show d0 ≤ 4 by omega)
        have hd1R : (d1 : ℝ) = 5 := by exact_mod_cast h15
        have hb0' : ∑ u ∈ S0, ex36Bias w u ≤ w := by simpa [d0, h05] using hb0_le
        have hb1' : ∑ u ∈ S1, ex36Bias w u ≤ 0 := by simpa [d1, h15] using hb1_le
        change (d0 : ℝ) * δ + (∑ u ∈ S0, ex36Bias w u) +
            ((d1 : ℝ) * δ + ∑ u ∈ S1, ex36Bias w u) -
            δ * ((sharedBoundary G hsplit \ S).card : ℝ) ≤ 8 * δ + w
        nlinarith
      · have hd0R : (d0 : ℝ) ≤ 4 := by exact_mod_cast (show d0 ≤ 4 by omega)
        have hd1R : (d1 : ℝ) ≤ 4 := by exact_mod_cast (show d1 ≤ 4 by omega)
        have hb0' : ∑ u ∈ S0, ex36Bias w u ≤ w := by simpa [d0, h05] using hb0_le
        have hb1' : ∑ u ∈ S1, ex36Bias w u ≤ w := by simpa [d1, h15] using hb1_le
        have hb_con : ∀ (T : Finset (Fin 4 × Fin 4)), T ⊆ (example36TileCompiled w).verts →
            IsLocalIndep T → (pt 3 1 ∈ T ∨ pt 0 1 ∈ T) → ∑ u ∈ T, ex36Bias w u ≤ 0 := by
          intro T hT hTind hmem
          have hsub_all : T ⊆ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} := hT
          have hbw : ∑ u ∈ T, ex36Bias w u =
              ((if pt 1 1 ∈ T then (1 : ℝ) else 0) + (if pt 2 1 ∈ T then 1 else 0) -
                (if pt 0 1 ∈ T then 1 else 0) - (if pt 3 1 ∈ T then 1 else 0)) * w := by
            conv_lhs => rw [← Finset.inter_eq_right.mpr hsub_all]
            have hsum_ite :
                ∑ u ∈ {pt 3 1, pt 0 1, pt 1 1, pt 2 1} ∩ T, ex36Bias w u =
                  ∑ u ∈ ({pt 3 1, pt 0 1, pt 1 1, pt 2 1} : Finset (Fin 4 × Fin 4)),
                    if u ∈ T then ex36Bias w u else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
            rw [hsum_ite]
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
              Finset.mem_singleton, ex36Bias, Prod.mk.injEq, Fin.reduceEq, false_and,
              or_self, or_false, not_false_eq_true, ↓reduceIte, or_true]
            have hite_neg : ∀ (P : Prop) [Decidable P],
                (if P then -w else (0 : ℝ)) = -(if P then w else 0) :=
              fun P _ ↦ by split_ifs <;> ring
            simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, hite_neg]
            ring
          have h11_21 : ¬ (pt 1 1 ∈ T ∧ pt 2 1 ∈ T) := fun ⟨a, b⟩ ↦ by
            have := isLocalIndep_iff.mp hTind (pt 1 1) a (pt 2 1) b
            simp [localKingAdj_eq_decide] at this
          rw [hbw]
          by_cases a1 : pt 1 1 ∈ T
          · have a2 : pt 2 1 ∉ T := fun h ↦ h11_21 ⟨a1, h⟩
            rcases hmem with a3 | a0
            · by_cases a0 : pt 0 1 ∈ T <;> simp [a0, a1, a2, a3]
              linarith
            · by_cases a3 : pt 3 1 ∈ T <;> simp [a0, a1, a2, a3]
              linarith
          · rcases hmem with a3 | a0
            · by_cases a0 : pt 0 1 ∈ T <;> by_cases a2 : pt 2 1 ∈ T <;>
                simp [a0, a1, a2, a3] <;> linarith
            · by_cases a3 : pt 3 1 ∈ T <;> by_cases a2 : pt 2 1 ∈ T <;>
                simp [a0, a1, a2, a3] <;> linarith
        change (d0 : ℝ) * δ + (∑ u ∈ S0, ex36Bias w u) +
            ((d1 : ℝ) * δ + ∑ u ∈ S1, ex36Bias w u) -
            δ * ((sharedBoundary G hsplit \ S).card : ℝ) ≤ 8 * δ + w
        by_cases hL : globalCoord (0, 0) (pt 3 1) ∈ S
        · have h30 : pt 3 1 ∈ S0 :=
            (mem_localTileSlice_iff G (0, 0) S).mpr ⟨by
              simp [G, example36Compiled, example36TileCompiled], hL⟩
          have hb00 := hb_con S0 hS0sub hS0ind (Or.inl h30)
          nlinarith
        · by_cases hR : globalCoord (1, 0) (pt 0 1) ∈ S
          · have h01 : pt 0 1 ∈ S1 :=
              (mem_localTileSlice_iff G (1, 0) S).mpr ⟨by
                simp [G, example36Compiled, example36TileCompiled], hR⟩
            have hb10 := hb_con S1 hS1sub hS1ind (Or.inr h01)
            nlinarith
          · have hsub2 : ({globalCoord (0, 0) (pt 3 1), globalCoord (1, 0) (pt 0 1)} :
                Finset (ℤ × ℤ)) ⊆ sharedBoundary G hsplit \ S := by
              intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨hvL, hL⟩
              · exact Finset.mem_sdiff.mpr ⟨hvR, hR⟩
            have hB2 : 2 ≤ (sharedBoundary G hsplit \ S).card :=
              calc 2 = ({globalCoord (0, 0) (pt 3 1), globalCoord (1, 0) (pt 0 1)} :
                    Finset (ℤ × ℤ)).card := (Finset.card_pair hne_LR).symm
                _ ≤ (sharedBoundary G hsplit \ S).card := Finset.card_le_card hsub2
            have hB2R : (2 : ℝ) ≤ ((sharedBoundary G hsplit \ S).card : ℝ) := by exact_mod_cast hB2
            nlinarith
  · -- Explicit invalid witness `S = {(1,1), (4,1), (6,1)}` achieving `8δ + w`
    let S : Finset (ℤ × ℤ) := {globalCoord (0, 0) (pt 1 1), globalCoord (1, 0) (pt 0 1),
      globalCoord (1, 0) (pt 2 1)}
    have hSsub : S ⊆ G.vertexSet := by
      intro v hv
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact G.globalCoord_mem_vertexSet_iff.mpr ⟨hp0, by simp [G, example36Compiled,
        example36TileCompiled]⟩
      · exact G.globalCoord_mem_vertexSet_iff.mpr ⟨hp1, by simp [G, example36Compiled,
        example36TileCompiled]⟩
      · exact G.globalCoord_mem_vertexSet_iff.mpr ⟨hp1, by simp [G, example36Compiled,
        example36TileCompiled]⟩
    have hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) := by
      intro u hu v hv _ hadj
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [kingGraph_adj_iff, globalCoord_eq_pair] at hadj
    refine ⟨S, hSsub, hSind, ?_, ?_⟩
    · intro hv
      rw [WeightedCircuit.isValidAssignment_iff] at hv
      have h0 := hv.1 (0, 0) hp0
      have her : Edge.right ∈ (example36Circuit.tile (0, 0)).wires := by
        simp [example36Circuit]
      have hel : Edge.left ∈ (example36Circuit.tile (0, 0)).wires := by
        simp [example36Circuit]
      have hr : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .right = false := by
        rw [WeightedCircuit.tileEval_of_mem _ _ hp0 her,
          CompiledCircuit.wireAssignment_apply G S (0, 0) hp0 .right her,
          CompiledCircuit.conCoord_eq]
        simp [S, G, example36Compiled, example36TileCompiled, globalCoord_eq_pair]
      have hl : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .left = true := by
        rw [WeightedCircuit.tileEval_of_mem _ _ hp0 hel,
          CompiledCircuit.wireAssignment_apply G S (0, 0) hp0 .left hel,
          CompiledCircuit.conCoord_eq]
        simp [S, G, example36Compiled, example36TileCompiled, globalCoord_eq_pair]
      have hcontra : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .right =
          example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .left := h0
      rw [hr, hl] at hcontra
      exact Bool.false_ne_true hcontra
    · rw [CompiledCircuit.circuitWeight_eq]
      have hconG : G.connectingVertices =
        {globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} := by
        ext v
        rw [G.mem_connectingVertices_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, hp, e, he, hnb, rfl⟩
          have hp' : p = (0, 0) ∨ p = (1, 0) := by simpa [example36Circuit] using hp
          rcases hp' with rfl | rfl <;> cases e
          · exfalso; simp [example36Circuit] at hnb
          · exfalso; simp [example36Circuit] at he
          · left; exact (G.conCoord_eq (0, 0) .left he).trans (by
              simp [G, example36Compiled, example36TileCompiled])
          · exfalso; simp [example36Circuit] at he
          · right; exact (G.conCoord_eq (1, 0) .right he).trans (by
              simp [G, example36Compiled, example36TileCompiled])
          · exfalso; simp [example36Circuit] at he
          · exfalso; simp [example36Circuit] at hnb
          · exfalso; simp [example36Circuit] at he
        · rintro (rfl | rfl)
          · have hel : Edge.left ∈ (example36Circuit.tile (0, 0)).wires := by
              simp [example36Circuit]
            exact ⟨(0, 0), hp0, .left, hel,
              by simp [example36Circuit],
              (G.conCoord_eq (0, 0) .left hel).trans
                (by simp [G, example36Compiled, example36TileCompiled])⟩
          · have her : Edge.right ∈ (example36Circuit.tile (1, 0)).wires := by
              simp [example36Circuit]
            exact ⟨(1, 0), hp1, .right, her,
              by simp [example36Circuit],
              (G.conCoord_eq (1, 0) .right her).trans
                (by simp [G, example36Compiled, example36TileCompiled])⟩
      have hsdiff : (G.connectingVertices \ S).card = 2 := by
        rw [hconG]
        have heq : ({globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} :
            Finset (ℤ × ℤ)) \ S =
            {globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S]
          constructor
          · exact And.left
          · intro hv
            refine ⟨hv, ?_⟩
            rcases hv with rfl | rfl <;> simp [globalCoord_eq_pair]
        rw [heq, Finset.card_pair (by simp [globalCoord_eq_pair])]
      rw [hsdiff, subsetWeight_eq_sum]
      simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, globalCoord_eq_iff, Prod.mk.injEq,
        Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
        CompiledCircuit.vertexWeight_globalCoord, example36Compiled, example36TileCompiled,
        ex36Bias, ↓reduceIte, or_true, or_false]
      ring

/-- **Public disproof of the literal `∀ δ > 0` correctness claim in Example 3.6
(`main.tex:619`)**: for every `w > 0`, the invalid independent set
`S = {globalCoord (0, 0) (pt 1 1), globalCoord (1, 0) (pt 1 1)}` has circuit weight `6δ + 2w`,
which strictly exceeds `8δ + w` at `δ = w / 4 > 0`. Thus `example36Compiled w` fails
`IsCorrectCompilationWith _ 9 w` for all `δ > 0`, showing that the threshold `δ ≥ w / 2` in
`example36_combined_correct_ge_half` is exact. -/
theorem example36_combined_not_correct_all_delta {w : ℝ} (hw : 0 < w) :
    ¬ IsCorrectCompilationWith (example36Compiled w) 9 w := by
  intro hcorr
  let G := example36Compiled w
  have hp0 : (0, 0) ∈ example36Circuit.cells := by simp [example36Circuit]
  have hp1 : (1, 0) ∈ example36Circuit.cells := by simp [example36Circuit]
  let S : Finset (ℤ × ℤ) := {globalCoord (0, 0) (pt 1 1), globalCoord (1, 0) (pt 1 1)}
  have hSsub : S ⊆ G.vertexSet := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact G.globalCoord_mem_vertexSet_iff.mpr ⟨hp0, by
        simp [G, example36Compiled, example36TileCompiled]⟩
    · exact G.globalCoord_mem_vertexSet_iff.mpr ⟨hp1, by
        simp [G, example36Compiled, example36TileCompiled]⟩
  have hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [kingGraph_adj_iff, globalCoord_eq_pair] at hadj
  have hinv : ¬ example36Circuit.IsValidAssignment (G.wireAssignment S) := by
    intro hv
    rw [WeightedCircuit.isValidAssignment_iff] at hv
    have h0 := hv.1 (0, 0) hp0
    have her : Edge.right ∈ (example36Circuit.tile (0, 0)).wires := by
      simp [example36Circuit]
    have hel : Edge.left ∈ (example36Circuit.tile (0, 0)).wires := by
      simp [example36Circuit]
    have hr : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .right = false := by
      rw [WeightedCircuit.tileEval_of_mem _ _ hp0 her,
        CompiledCircuit.wireAssignment_apply G S (0, 0) hp0 .right her,
        CompiledCircuit.conCoord_eq]
      simp [S, G, example36Compiled, example36TileCompiled, globalCoord_eq_pair]
    have hl : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .left = true := by
      rw [WeightedCircuit.tileEval_of_mem _ _ hp0 hel,
        CompiledCircuit.wireAssignment_apply G S (0, 0) hp0 .left hel,
        CompiledCircuit.conCoord_eq]
      simp [S, G, example36Compiled, example36TileCompiled, globalCoord_eq_pair]
    have hcontra : example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .right =
        example36Circuit.tileEval (G.wireAssignment S) (0, 0) hp0 .left := h0
    rw [hr, hl] at hcontra
    exact Bool.false_ne_true hcontra
  have hconG : G.connectingVertices =
      {globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} := by
    ext v
    rw [G.mem_connectingVertices_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, e, he, hnb, rfl⟩
      have hp' : p = (0, 0) ∨ p = (1, 0) := by simpa [example36Circuit] using hp
      rcases hp' with rfl | rfl <;> cases e
      · exfalso; simp [example36Circuit] at hnb
      · exfalso; simp [example36Circuit] at he
      · left; exact (G.conCoord_eq (0, 0) .left he).trans (by
          simp [G, example36Compiled, example36TileCompiled])
      · exfalso; simp [example36Circuit] at he
      · right; exact (G.conCoord_eq (1, 0) .right he).trans (by
          simp [G, example36Compiled, example36TileCompiled])
      · exfalso; simp [example36Circuit] at he
      · exfalso; simp [example36Circuit] at hnb
      · exfalso; simp [example36Circuit] at he
    · rintro (rfl | rfl)
      · have hel : Edge.left ∈ (example36Circuit.tile (0, 0)).wires := by
          simp [example36Circuit]
        exact ⟨(0, 0), hp0, .left, hel,
          by simp [example36Circuit],
          (G.conCoord_eq (0, 0) .left hel).trans
            (by simp [G, example36Compiled, example36TileCompiled])⟩
      · have her : Edge.right ∈ (example36Circuit.tile (1, 0)).wires := by
          simp [example36Circuit]
        exact ⟨(1, 0), hp1, .right, her,
          by simp [example36Circuit],
          (G.conCoord_eq (1, 0) .right her).trans
            (by simp [G, example36Compiled, example36TileCompiled])⟩
  have hsdiff : (G.connectingVertices \ S).card = 2 := by
    rw [hconG]
    have heq : ({globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} :
        Finset (ℤ × ℤ)) \ S =
        {globalCoord (0, 0) (pt 0 1), globalCoord (1, 0) (pt 3 1)} := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, S]
      constructor
      · exact And.left
      · intro hv
        refine ⟨hv, ?_⟩
        rcases hv with rfl | rfl <;> simp [globalCoord_eq_pair]
    rw [heq, Finset.card_pair (by simp [globalCoord_eq_pair])]
  have hcw : G.circuitWeight (w / 4) S = 6 * (w / 4) + 2 * w := by
    rw [CompiledCircuit.circuitWeight_eq, hsdiff, subsetWeight_eq_sum]
    have hne : globalCoord (0, 0) (pt 1 1) ≠ globalCoord (1, 0) (pt 1 1) := by
      simp [globalCoord_eq_pair]
    rw [Finset.sum_pair hne]
    simp only [G, CompiledCircuit.vertexWeight_globalCoord, example36Compiled,
      example36TileCompiled, ex36Bias, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq,
      false_and, or_false]
    ring
  have hle := ((isCorrectCompilationWith_iff.mp hcorr).2.2 (w / 4) (by linarith)).2 S hSsub hSind
  have hbound := hle.2 hinv
  rw [hcw] at hbound
  norm_num at hbound
  linarith

end Papers.arxiv_2505_00182

end
