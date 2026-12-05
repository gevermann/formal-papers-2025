module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09961.OneWayFlow

/-!
# Practical Considerations: Turn Restrictions for Two-Way and One-Way Lanes

This module formalizes the turn-restriction formulations from Appendix B
(`sec:practical_considerations`, *Practical considerations*, formerly Appendix A in `v1`) of Thomas
and Rambha (2026), *A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way
and Two-way Lanes* (`arXiv:2506.09961v3`; multiple entrances and exits live in
`Papers.arxiv_2506_09961.MultiTerminal`):

1. **Safe signed coordinate shifts**: `Papers.arxiv_2506_09961.shiftCell?` performs checked
   integer coordinate shifts on `Fin μ × Fin ν`, returning `some` iff the shifted coordinates lie
   in `[0, μ) × [0, ν)` without `ℕ`-truncation or `Fin` wraparound.
2. **Two-way turn restrictions**: `Papers.arxiv_2506_09961.TurnQuadrant`,
   `Papers.arxiv_2506_09961.GridLot.twoWayTurnCorner`, non-overlapping `δ`-hop digraph
   `Papers.arxiv_2506_09961.GridLot.twoWayDeltaHopDigraph`
   (`Papers.arxiv_2506_09961.GridLot.disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph`),
   `(\delta - 1) × (\delta - 1)` corner blocks
   (`Papers.arxiv_2506_09961.GridLot.TwoWayTurnCornerBlock`), diagonal specialization
   (`Papers.arxiv_2506_09961.GridLot.TwoWayTurnDiagonal`), sharp-turn exclusions
   (`Papers.arxiv_2506_09961.GridLot.TwoWayTurnSharp`), binary exclusions, and literal `SE`
   verifications.
3. **One-way turn restrictions**: literal `+k` and symmetric opposite-direction overlap constraints
   (`Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlapLit`,
   `Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlap`) with footprint-overlap justification
   (`Papers.arxiv_2506_09961.GridLot.driveCells_inter_nonempty_of_oppositeOverlap`),
   `Papers.arxiv_2506_09961.GridDir`, and sharp-turn constraints
   (`Papers.arxiv_2506_09961.GridLot.OneWaySharpTurn`).

## Main declarations

- `Papers.arxiv_2506_09961.shiftCell?`, `Papers.arxiv_2506_09961.shiftCell?_eq_some_iff`
- `Papers.arxiv_2506_09961.TurnQuadrant`, `Papers.arxiv_2506_09961.GridLot.twoWayTurnCorner`,
  `Papers.arxiv_2506_09961.GridLot.twoWayDeltaHopDigraph`,
  `Papers.arxiv_2506_09961.GridLot.disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph`,
  `Papers.arxiv_2506_09961.GridLot.TwoWayTurnCornerBlock`,
  `Papers.arxiv_2506_09961.GridLot.TwoWayTurnDiagonal`,
  `Papers.arxiv_2506_09961.GridLot.TwoWayTurnSharp`
- `Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlapLit`,
  `Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlap`,
  `Papers.arxiv_2506_09961.GridLot.driveCells_inter_nonempty_of_oppositeOverlap`,
  `Papers.arxiv_2506_09961.GridDir`, `Papers.arxiv_2506_09961.GridLot.OneWaySharpTurn`

## Source correspondence

- Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`, *Turn restrictions for
  two-ways*, `main_v3.tex:1531–1588`):
  `TurnQuadrant`, `GridLot.twoWayTurnCorner`, `GridLot.twoWayDeltaHopDigraph`,
  `GridLot.TwoWayTurnCornerBlock`, `GridLot.TwoWayTurnDiagonal`, `GridLot.TwoWayTurnSharp`, and
  `SE` verification lemmas.
- Appendix B (`sec:practical_considerations`, formerly Appendix A in `v1`, *Turn restrictions for
  one-ways*, `main_v3.tex:1590–1635`):
  `GridLot.OneWayOppositeOverlapLit`, `GridLot.OneWayOppositeOverlap`,
  `GridLot.driveCells_inter_nonempty_of_oppositeOverlap`, `GridDir`, `GridLot.OneWaySharpTurn`.

## Formalization Notes

None.
-/

public section

open Finset Relation

namespace Papers.arxiv_2506_09961

/-! ### 1. Safe signed coordinate shift helper -/

section ShiftCell

/-- Checked signed coordinate shift on a `μ × ν` grid: shifts `a` by `(dr, dc)` in `ℤ`,
returning `some` if and only if `(a.1 : ℤ) + dr ∈ [0, μ)` and `(a.2 : ℤ) + dc ∈ [0, ν)`. -/
@[expose] def shiftCell? (μ ν : ℕ) (a : Fin μ × Fin ν) (dr dc : ℤ) : Option (Fin μ × Fin ν) :=
  let r : ℤ := (a.1 : ℤ) + dr
  let c : ℤ := (a.2 : ℤ) + dc
  if hr : 0 ≤ r ∧ r < (μ : ℤ) then
    if hc : 0 ≤ c ∧ c < (ν : ℤ) then
      some (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩)
    else none
  else none

/-- Definitional unfolding of `Papers.arxiv_2506_09961.shiftCell?`. -/
lemma shiftCell?_def (μ ν : ℕ) (a : Fin μ × Fin ν) (dr dc : ℤ) :
    shiftCell? μ ν a dr dc =
      let r : ℤ := (a.1 : ℤ) + dr
      let c : ℤ := (a.2 : ℤ) + dc
      if hr : 0 ≤ r ∧ r < (μ : ℤ) then
        if hc : 0 ≤ c ∧ c < (ν : ℤ) then
          some (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩)
        else none
      else none := rfl

/-- Characterization of `Papers.arxiv_2506_09961.shiftCell?` returning `some b`. -/
@[simp] lemma shiftCell?_eq_some_iff {μ ν : ℕ} {a b : Fin μ × Fin ν} {dr dc : ℤ} :
    shiftCell? μ ν a dr dc = some b ↔
      (b.1 : ℤ) = (a.1 : ℤ) + dr ∧ (b.2 : ℤ) = (a.2 : ℤ) + dc := by
  rw [shiftCell?_def]
  dsimp only
  constructor
  · intro h; split_ifs at h with hr hc
    have hb := Option.some.inj h; subst hb; dsimp only; omega
  · rintro ⟨h1, h2⟩; split_ifs with hr hc
    · congr 1; ext <;> dsimp only <;> omega
    · exfalso; omega
    · exfalso; omega

/-- Row coordinate of a successful `Papers.arxiv_2506_09961.shiftCell?` in `ℤ`. -/
lemma fst_of_shiftCell?_eq_some {μ ν : ℕ} {a b : Fin μ × Fin ν} {dr dc : ℤ}
    (h : shiftCell? μ ν a dr dc = some b) : (b.1 : ℤ) = (a.1 : ℤ) + dr :=
  (shiftCell?_eq_some_iff.mp h).1

/-- Column coordinate of a successful `Papers.arxiv_2506_09961.shiftCell?` in `ℤ`. -/
lemma snd_of_shiftCell?_eq_some {μ ν : ℕ} {a b : Fin μ × Fin ν} {dr dc : ℤ}
    (h : shiftCell? μ ν a dr dc = some b) : (b.2 : ℤ) = (a.2 : ℤ) + dc :=
  (shiftCell?_eq_some_iff.mp h).2

/-- Shifting by `(0, 0)` always succeeds and fixes `a`. -/
@[simp] lemma shiftCell?_zero_zero (μ ν : ℕ) (a : Fin μ × Fin ν) :
    shiftCell? μ ν a 0 0 = some a :=
  shiftCell?_eq_some_iff.mpr ⟨by simp, by simp⟩

end ShiftCell

/-! ### 2. Two-way turn restrictions -/

/-- The four `2 × 2` corner turn orientations around an anchor cell. -/
inductive TurnQuadrant : Type
  /-- Southeast turn quadrant (`+1` row, `+1` column). -/
  | se
  /-- Southwest turn quadrant (`+1` row, `-1` column). -/
  | sw
  /-- Northeast turn quadrant (`-1` row, `+1` column). -/
  | ne
  /-- Northwest turn quadrant (`-1` row, `-1` column). -/
  | nw
  deriving DecidableEq, Repr

namespace TurnQuadrant

/-- Signed row offset `∈ {1, -1}` associated with a `TurnQuadrant`. -/
@[expose] def rowSign : TurnQuadrant → ℤ
  | se => 1
  | sw => 1
  | ne => -1
  | nw => -1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.TurnQuadrant.rowSign`. -/
lemma rowSign_def (q : TurnQuadrant) :
    q.rowSign = match q with | se => 1 | sw => 1 | ne => -1 | nw => -1 := rfl

@[simp] lemma rowSign_se : TurnQuadrant.se.rowSign = 1 := rfl
@[simp] lemma rowSign_sw : TurnQuadrant.sw.rowSign = 1 := rfl
@[simp] lemma rowSign_ne : TurnQuadrant.ne.rowSign = -1 := rfl
@[simp] lemma rowSign_nw : TurnQuadrant.nw.rowSign = -1 := rfl

/-- Signed column offset `∈ {1, -1}` associated with a `TurnQuadrant`. -/
@[expose] def colSign : TurnQuadrant → ℤ
  | se => 1
  | sw => -1
  | ne => 1
  | nw => -1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.TurnQuadrant.colSign`. -/
lemma colSign_def (q : TurnQuadrant) :
    q.colSign = match q with | se => 1 | sw => -1 | ne => 1 | nw => -1 := rfl

@[simp] lemma colSign_se : TurnQuadrant.se.colSign = 1 := rfl
@[simp] lemma colSign_sw : TurnQuadrant.sw.colSign = -1 := rfl
@[simp] lemma colSign_ne : TurnQuadrant.ne.colSign = 1 := rfl
@[simp] lemma colSign_nw : TurnQuadrant.nw.colSign = -1 := rfl

end TurnQuadrant

namespace GridLot

section TwoWayTurns

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Three-anchor corner triple `(a, a₁, a₂)` for turn quadrant `q` anchored at `a`, returning
`some (a, a₁, a₂)` when `a ∈ D`, `a₁ = shiftCell? μ ν a q.rowSign 0 ∈ D`, and
`a₂ = shiftCell? μ ν a 0 q.colSign ∈ D`. -/
@[expose] def twoWayTurnCorner (q : TurnQuadrant) (a : Fin μ × Fin ν) :
    Option ((Fin μ × Fin ν) × (Fin μ × Fin ν) × (Fin μ × Fin ν)) :=
  if a ∈ L.validDrive then
    match shiftCell? μ ν a q.rowSign 0, shiftCell? μ ν a 0 q.colSign with
    | some a₁, some a₂ =>
        if a₁ ∈ L.validDrive ∧ a₂ ∈ L.validDrive then some (a, a₁, a₂) else none
    | _, _ => none
  else none

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayTurnCorner`. -/
lemma twoWayTurnCorner_def (q : TurnQuadrant) (a : Fin μ × Fin ν) :
    L.twoWayTurnCorner q a =
      if a ∈ L.validDrive then
        match shiftCell? μ ν a q.rowSign 0, shiftCell? μ ν a 0 q.colSign with
        | some a₁, some a₂ =>
            if a₁ ∈ L.validDrive ∧ a₂ ∈ L.validDrive then some (a, a₁, a₂) else none
        | _, _ => none
      else none := rfl

/-- Characterization of `Papers.arxiv_2506_09961.GridLot.twoWayTurnCorner` returning
`some (a', a₁, a₂)`. -/
@[simp] lemma twoWayTurnCorner_eq_some_iff {L : GridLot μ ν} {q : TurnQuadrant}
    {a a' a₁ a₂ : Fin μ × Fin ν} :
    L.twoWayTurnCorner q a = some (a', a₁, a₂) ↔
      a' = a ∧ a ∈ L.validDrive ∧
        shiftCell? μ ν a q.rowSign 0 = some a₁ ∧ a₁ ∈ L.validDrive ∧
        shiftCell? μ ν a 0 q.colSign = some a₂ ∧ a₂ ∈ L.validDrive := by
  rw [twoWayTurnCorner_def]
  constructor
  · intro h; split_ifs at h with ha
    cases h1 : shiftCell? μ ν a q.rowSign 0 with
    | none => rw [h1] at h; simp at h
    | some b₁ => cases h2 : shiftCell? μ ν a 0 q.colSign with
      | none => rw [h1, h2] at h; simp at h
      | some b₂ =>
        rw [h1, h2] at h; dsimp only at h; split_ifs at h with hmem
        obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
        exact ⟨rfl, ha, rfl, hmem.1, rfl, hmem.2⟩
  · rintro ⟨rfl, ha, h1, ha1, h2, ha2⟩
    rw [ite_eq_left ha, h1, h2]; dsimp only; rw [ite_eq_left ⟨ha1, ha2⟩]

/-- Full `(\delta - 1) × (\delta - 1)` interior turn-block restriction for two-way layouts:
whenever a corner triple `(a, a₁, a₂)` for quadrant `q` lies in `D`, every valid driving anchor
`t ∈ D` at offset `(q.rowSign * k, q.colSign * l)` with `1 ≤ k, l ≤ \delta - 1` satisfies
`y t + y a + y a₁ + y a₂ ≤ 3`. -/
def TwoWayTurnCornerBlock (vars : LayoutAssignment μ ν) : Prop :=
  ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
    L.twoWayTurnCorner q a = some (a, a₁, a₂) →
    ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1), ∀ l ∈ Finset.Icc 1 (L.driveWidth - 1),
      ∀ t : Fin μ × Fin ν,
        shiftCell? μ ν a (q.rowSign * (k : ℤ)) (q.colSign * (l : ℤ)) = some t →
        t ∈ L.validDrive →
        vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayTurnCornerBlock`. -/
lemma twoWayTurnCornerBlock_def (vars : LayoutAssignment μ ν) :
    L.TwoWayTurnCornerBlock vars ↔
      ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
        L.twoWayTurnCorner q a = some (a, a₁, a₂) →
        ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1), ∀ l ∈ Finset.Icc 1 (L.driveWidth - 1),
          ∀ t : Fin μ × Fin ν,
            shiftCell? μ ν a (q.rowSign * (k : ℤ)) (q.colSign * (l : ℤ)) = some t →
            t ∈ L.validDrive →
            vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3 := Iff.rfl

/-- Diagonal turn-block specialization (`k = l`) for two-way layouts:
`y_{(i + sr * k, j + sc * k)} + y_{a} + y_{a₁} + y_{a₂} ≤ 3` for `1 ≤ k ≤ \delta - 1`. -/
def TwoWayTurnDiagonal (vars : LayoutAssignment μ ν) : Prop :=
  ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
    L.twoWayTurnCorner q a = some (a, a₁, a₂) →
    ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1), ∀ t : Fin μ × Fin ν,
      shiftCell? μ ν a (q.rowSign * (k : ℤ)) (q.colSign * (k : ℤ)) = some t →
      t ∈ L.validDrive →
      vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayTurnDiagonal`. -/
lemma twoWayTurnDiagonal_def (vars : LayoutAssignment μ ν) :
    L.TwoWayTurnDiagonal vars ↔
      ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
        L.twoWayTurnCorner q a = some (a, a₁, a₂) →
        ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1), ∀ t : Fin μ × Fin ν,
          shiftCell? μ ν a (q.rowSign * (k : ℤ)) (q.colSign * (k : ℤ)) = some t →
          t ∈ L.validDrive →
          vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3 := Iff.rfl

/-- Sharp-turn exclusion for two-way layouts: whenever a corner triple `(a, a₁, a₂)` for quadrant
`q` lies in `D`, any valid driving anchor `t ∈ D` at sharp-turn offset `(q.rowSign, -q.colSign)`
or `(-q.rowSign, q.colSign)` satisfies `y t + y a + y a₁ + y a₂ ≤ 3`. -/
def TwoWayTurnSharp (vars : LayoutAssignment μ ν) : Prop :=
  ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
    L.twoWayTurnCorner q a = some (a, a₁, a₂) →
    ∀ t : Fin μ × Fin ν,
      (shiftCell? μ ν a q.rowSign (-q.colSign) = some t ∨
        shiftCell? μ ν a (-q.rowSign) q.colSign = some t) →
      t ∈ L.validDrive →
      vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayTurnSharp`. -/
lemma twoWayTurnSharp_def (vars : LayoutAssignment μ ν) :
    L.TwoWayTurnSharp vars ↔
      ∀ q : TurnQuadrant, ∀ a a₁ a₂ : Fin μ × Fin ν,
        L.twoWayTurnCorner q a = some (a, a₁, a₂) →
        ∀ t : Fin μ × Fin ν,
          (shiftCell? μ ν a q.rowSign (-q.colSign) = some t ∨
            shiftCell? μ ν a (-q.rowSign) q.colSign = some t) →
          t ∈ L.validDrive →
          vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3 := Iff.rfl

/-- The full `(\delta - 1) × (\delta - 1)` corner block constraint implies the diagonal special
case (`k = l`). -/
theorem twoWayTurnDiagonal_of_cornerBlock {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (h : L.TwoWayTurnCornerBlock vars) : L.TwoWayTurnDiagonal vars :=
  fun q a a₁ a₂ hc k hk t ht htD ↦ h q a a₁ a₂ hc k hk k hk t ht htD

/-- Binary exclusion for `TwoWayTurnCornerBlock`: if the layout is binary and all three corner
anchors `(a, a₁, a₂)` are active (`y = 1`), every constrained interior anchor `t ∈ D` is forced
inactive (`y t = 0`). -/
theorem twoWayTurnCornerBlock_eq_zero_of_corner_active {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hb : L.BinaryLayout vars)
    (hturn : L.TwoWayTurnCornerBlock vars) {q : TurnQuadrant} {a a₁ a₂ t : Fin μ × Fin ν}
    (hc : L.twoWayTurnCorner q a = some (a, a₁, a₂))
    (ha : vars.y a = 1) (ha₁ : vars.y a₁ = 1) (ha₂ : vars.y a₂ = 1)
    {k l : ℕ} (hk : k ∈ Finset.Icc 1 (L.driveWidth - 1))
    (hl : l ∈ Finset.Icc 1 (L.driveWidth - 1))
    (ht : shiftCell? μ ν a (q.rowSign * (k : ℤ)) (q.colSign * (l : ℤ)) = some t)
    (htD : t ∈ L.validDrive) :
    vars.y t = 0 := by
  rcases ((L.binaryLayout_def vars).mp hb).2.2 t htD with h0 | h1
  · exact h0
  · linarith [hturn q a a₁ a₂ hc k hk l hl t ht htD]

/-- Binary exclusion for `TwoWayTurnSharp`: if the layout is binary and all three corner anchors
`(a, a₁, a₂)` are active (`y = 1`), every constrained sharp-turn anchor `t ∈ D` is forced inactive
(`y t = 0`). -/
theorem twoWayTurnSharp_eq_zero_of_corner_active {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hb : L.BinaryLayout vars)
    (hsharp : L.TwoWayTurnSharp vars) {q : TurnQuadrant} {a a₁ a₂ t : Fin μ × Fin ν}
    (hc : L.twoWayTurnCorner q a = some (a, a₁, a₂))
    (ha : vars.y a = 1) (ha₁ : vars.y a₁ = 1) (ha₂ : vars.y a₂ = 1)
    (ht : shiftCell? μ ν a q.rowSign (-q.colSign) = some t ∨
      shiftCell? μ ν a (-q.rowSign) q.colSign = some t)
    (htD : t ∈ L.validDrive) :
    vars.y t = 0 := by
  rcases ((L.binaryLayout_def vars).mp hb).2.2 t htD with h0 | h1
  · exact h0
  · linarith [hsharp q a a₁ a₂ hc t ht htD]

/-- Explicit `SE` quadrant verification recovering the literal Appendix B
(`sec:practical_considerations`, formerly Appendix A in `v1`, `main_v3.tex:1588`) constraints at
corner `((i, j), (i+1, j), (i, j+1))`: diagonal inequalities
`y_{(i+k, j+k)} + y_{(i, j)} + y_{(i+1, j)} + y_{(i, j+1)} ≤ 3` for `k ∈ {1, ..., \delta - 1}`
and sharp-turn inequalities at `(i+1, j-1)` and `(i-1, j+1)`. -/
theorem twoWayTurn_se_spec {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {a a₁ a₂ : Fin μ × Fin ν} (haD : a ∈ L.validDrive) (ha₁D : a₁ ∈ L.validDrive)
    (ha₂D : a₂ ∈ L.validDrive) (ha₁ : (a₁.1 : ℤ) = a.1 + 1 ∧ a₁.2 = a.2)
    (ha₂ : a₂.1 = a.1 ∧ (a₂.2 : ℤ) = a.2 + 1) :
    (L.TwoWayTurnDiagonal vars →
      ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1), ∀ t : Fin μ × Fin ν,
        (t.1 : ℤ) = a.1 + k → (t.2 : ℤ) = a.2 + k → t ∈ L.validDrive →
        vars.y t + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3) ∧
    (L.TwoWayTurnSharp vars →
      (∀ t₁ : Fin μ × Fin ν,
        (t₁.1 : ℤ) = a.1 + 1 → (t₁.2 : ℤ) = a.2 - 1 → t₁ ∈ L.validDrive →
        vars.y t₁ + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3) ∧
      (∀ t₂ : Fin μ × Fin ν,
        (t₂.1 : ℤ) = a.1 - 1 → (t₂.2 : ℤ) = a.2 + 1 → t₂ ∈ L.validDrive →
        vars.y t₂ + vars.y a + vars.y a₁ + vars.y a₂ ≤ 3)) := by
  have hc : L.twoWayTurnCorner .se a = some (a, a₁, a₂) := by
    refine twoWayTurnCorner_eq_some_iff.mpr ⟨rfl, haD, ?_, ha₁D, ?_, ha₂D⟩
    · exact shiftCell?_eq_some_iff.mpr ⟨by simpa using ha₁.1, by simp [ha₁.2]⟩
    · exact shiftCell?_eq_some_iff.mpr ⟨by simp [ha₂.1], by simpa using ha₂.2⟩
  refine ⟨fun hdiag k hk t ht1 ht2 htD ↦ ?_, fun hsharp ↦ ⟨fun t₁ h1 h2 htD ↦ ?_,
      fun t₂ h1 h2 htD ↦ ?_⟩⟩
  · refine hdiag .se a a₁ a₂ hc k hk t ?_ htD
    exact shiftCell?_eq_some_iff.mpr ⟨by simpa using ht1, by simpa using ht2⟩
  · refine hsharp .se a a₁ a₂ hc t₁ (Or.inl ?_) htD
    exact shiftCell?_eq_some_iff.mpr ⟨by simpa using h1, by simpa [sub_eq_add_neg] using h2⟩
  · refine hsharp .se a a₁ a₂ hc t₂ (Or.inr ?_) htD
    exact shiftCell?_eq_some_iff.mpr ⟨by simpa [sub_eq_add_neg] using h1, by simpa using h2⟩

/-- Non-overlapping `δ`-hop digraph on `L.validDrive` (Appendix B, `sec:practical_considerations`,
`main_v3.tex:1553`; formerly Appendix A in `v1`): connects valid driving anchors `u, v ∈ D`
separated by `δ = L.driveWidth` cells along either grid axis. -/
@[expose] def twoWayDeltaHopDigraph : Digraph (Fin μ × Fin ν) where
  Adj u v := u ∈ L.validDrive ∧ v ∈ L.validDrive ∧
    ((u.1 = v.1 ∧ ((u.2 : ℕ) + L.driveWidth = v.2 ∨ (v.2 : ℕ) + L.driveWidth = u.2)) ∨
     (u.2 = v.2 ∧ ((u.1 : ℕ) + L.driveWidth = v.1 ∨ (v.1 : ℕ) + L.driveWidth = u.1)))

/-- Adjacency characterization for `Papers.arxiv_2506_09961.GridLot.twoWayDeltaHopDigraph`. -/
@[simp] lemma twoWayDeltaHopDigraph_adj {L : GridLot μ ν} {u v : Fin μ × Fin ν} :
    L.twoWayDeltaHopDigraph.Adj u v ↔
      u ∈ L.validDrive ∧ v ∈ L.validDrive ∧
        ((u.1 = v.1 ∧ ((u.2 : ℕ) + L.driveWidth = v.2 ∨ (v.2 : ℕ) + L.driveWidth = u.2)) ∨
         (u.2 = v.2 ∧ ((u.1 : ℕ) + L.driveWidth = v.1 ∨ (v.1 : ℕ) + L.driveWidth = u.1))) :=
  Iff.rfl

/-- `L.twoWayDeltaHopDigraph` is symmetric. -/
lemma isSymmetric_twoWayDeltaHopDigraph (L : GridLot μ ν) :
    L.twoWayDeltaHopDigraph.IsSymmetric := by
  intro u v ⟨hu, hv, hor⟩
  refine ⟨hv, hu, ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- When `0 < L.driveWidth`, `L.twoWayDeltaHopDigraph` is loopless. -/
lemma isLoopless_twoWayDeltaHopDigraph {L : GridLot μ ν} (hw : 0 < L.driveWidth) :
    L.twoWayDeltaHopDigraph.IsLoopless := by
  intro u ⟨_, _, hor⟩
  rcases hor with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- For unit driving width `δ = 1`, `twoWayDeltaHopDigraph` coincides with `driveDigraph`. -/
theorem twoWayDeltaHopDigraph_eq_driveDigraph_of_driveWidth_eq_one {L : GridLot μ ν}
    (hw : L.driveWidth = 1) : L.twoWayDeltaHopDigraph = L.driveDigraph := by
  ext u v
  rw [twoWayDeltaHopDigraph_adj, driveDigraph_adj, Combinatorics.Grid.rectGridGraph_adj_iff, hw]

/-- Every arc of `twoWayDeltaHopDigraph` joins driving fields with disjoint `δ × δ` footprints. -/
theorem disjoint_driveCells_of_twoWayDeltaHopDigraph_adj {L : GridLot μ ν}
    {u v : Fin μ × Fin ν} (h : L.twoWayDeltaHopDigraph.Adj u v) :
    Disjoint (L.driveCells u) (L.driveCells v) := by
  rw [Finset.disjoint_left]
  intro c hcu hcv
  rw [mem_driveCells] at hcu hcv
  obtain ⟨_, _, hor⟩ := twoWayDeltaHopDigraph_adj.mp h
  rcases hor with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩ <;> omega

/-- Any anchor reachable from `s` in `twoWayDeltaHopDigraph` agrees with `s` modulo `δ` in both
coordinates (lanes advance in multiples of `δ`). -/
theorem mod_driveWidth_eq_of_reflTransGen_twoWayDeltaHopDigraph {L : GridLot μ ν}
    {s u : Fin μ × Fin ν} (hp : ReflTransGen L.twoWayDeltaHopDigraph.Adj s u) :
    (u.1 : ℕ) % L.driveWidth = (s.1 : ℕ) % L.driveWidth ∧
      (u.2 : ℕ) % L.driveWidth = (s.2 : ℕ) % L.driveWidth := by
  induction hp with
  | refl => exact ⟨rfl, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨_, _, hor⟩ := twoWayDeltaHopDigraph_adj.mp hab
    rcases hor with ⟨h1, h | h⟩ | ⟨h2, h | h⟩
    · exact ⟨h1 ▸ ih.1, by rw [← h, Nat.add_mod_right, ih.2]⟩
    · exact ⟨h1 ▸ ih.1, by rw [← h, Nat.add_mod_right] at ih; exact ih.2⟩
    · exact ⟨by rw [← h, Nat.add_mod_right, ih.1], h2 ▸ ih.2⟩
    · exact ⟨by rw [← h, Nat.add_mod_right] at ih; exact ih.1, h2 ▸ ih.2⟩

private lemma add_le_of_mod_eq_of_lt {a b d : ℕ} (hmod : a % d = b % d) (hlt : a < b) :
    a + d ≤ b := by
  have hqa := Nat.div_add_mod a d
  have hqb := Nat.div_add_mod b d
  have hq : a / d + 1 ≤ b / d := by
    by_contra hnot
    have hmul := Nat.mul_le_mul_left d (show b / d ≤ a / d by omega)
    omega
  have hmul := Nat.mul_le_mul_left d hq
  rw [Nat.mul_succ] at hmul; omega

/-- Any two distinct anchors reachable from a common anchor `s` in `twoWayDeltaHopDigraph` have
pairwise disjoint `δ × δ` driving footprints. -/
theorem disjoint_driveCells_of_reachable_twoWayDeltaHopDigraph {L : GridLot μ ν}
    {s u v : Fin μ × Fin ν} (hu : ReflTransGen L.twoWayDeltaHopDigraph.Adj s u)
    (hv : ReflTransGen L.twoWayDeltaHopDigraph.Adj s v) (hne : u ≠ v) :
    Disjoint (L.driveCells u) (L.driveCells v) := by
  have hmu := mod_driveWidth_eq_of_reflTransGen_twoWayDeltaHopDigraph hu
  have hmv := mod_driveWidth_eq_of_reflTransGen_twoWayDeltaHopDigraph hv
  rw [Finset.disjoint_left]; intro c hcu hcv; rw [mem_driveCells] at hcu hcv
  have hmod1 : (u.1 : ℕ) % L.driveWidth = (v.1 : ℕ) % L.driveWidth := hmu.1.trans hmv.1.symm
  have hmod2 : (u.2 : ℕ) % L.driveWidth = (v.2 : ℕ) % L.driveWidth := hmu.2.trans hmv.2.symm
  have hcoord : (u.1 : ℕ) ≠ v.1 ∨ (u.2 : ℕ) ≠ v.2 := by
    by_contra hcon; push Not at hcon; exact hne (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
  rcases hcoord with h1 | h2
  · rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
    · have := add_le_of_mod_eq_of_lt hmod1 hlt; omega
    · have := add_le_of_mod_eq_of_lt hmod1.symm hgt; omega
  · rcases Nat.lt_or_gt_of_ne h2 with hlt | hgt
    · have := add_le_of_mod_eq_of_lt hmod2 hlt; omega
    · have := add_le_of_mod_eq_of_lt hmod2.symm hgt; omega

end TwoWayTurns

end GridLot

/-! ### 3. One-way turn restrictions -/

/-- The four cardinal grid directions for one-way sharp-turn constraints. -/
inductive GridDir : Type
  /-- Northward step (`dRow = -1`, `dCol = 0`). -/
  | north
  /-- Southward step (`dRow = 1`, `dCol = 0`). -/
  | south
  /-- Eastward step (`dRow = 0`, `dCol = 1`). -/
  | east
  /-- Westward step (`dRow = 0`, `dCol = -1`). -/
  | west
  deriving DecidableEq, Repr

namespace GridDir

/-- Signed row increment `∈ {-1, 0, 1}` associated with a cardinal `GridDir`. -/
@[expose] def dRow : GridDir → ℤ
  | north => -1
  | south => 1
  | east => 0
  | west => 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridDir.dRow`. -/
lemma dRow_def (d : GridDir) :
    d.dRow = match d with | north => -1 | south => 1 | east => 0 | west => 0 := rfl

@[simp] lemma dRow_north : GridDir.north.dRow = -1 := rfl
@[simp] lemma dRow_south : GridDir.south.dRow = 1 := rfl
@[simp] lemma dRow_east : GridDir.east.dRow = 0 := rfl
@[simp] lemma dRow_west : GridDir.west.dRow = 0 := rfl

/-- Signed column increment `∈ {-1, 0, 1}` associated with a cardinal `GridDir`. -/
@[expose] def dCol : GridDir → ℤ
  | north => 0
  | south => 0
  | east => 1
  | west => -1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridDir.dCol`. -/
lemma dCol_def (d : GridDir) :
    d.dCol = match d with | north => 0 | south => 0 | east => 1 | west => -1 := rfl

@[simp] lemma dCol_north : GridDir.north.dCol = 0 := rfl
@[simp] lemma dCol_south : GridDir.south.dCol = 0 := rfl
@[simp] lemma dCol_east : GridDir.east.dCol = 1 := rfl
@[simp] lemma dCol_west : GridDir.west.dCol = -1 := rfl

/-- Orthogonality relation capturing the `8` orthogonal `90°` turn pairs `(d₁, d₂)` among
cardinal directions. -/
def IsPerp (d₁ d₂ : GridDir) : Prop :=
  match d₁, d₂ with
  | .north, .east | .north, .west | .south, .east | .south, .west => True
  | .east, .north | .east, .south | .west, .north | .west, .south => True
  | _, _ => False

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridDir.IsPerp`. -/
lemma isPerp_def (d₁ d₂ : GridDir) :
    d₁.IsPerp d₂ ↔
      match d₁, d₂ with
      | .north, .east | .north, .west | .south, .east | .south, .west => True
      | .east, .north | .east, .south | .west, .north | .west, .south => True
      | _, _ => False := Iff.rfl

/-- Characterization of `GridDir.IsPerp` via vanishing signed dot product. -/
lemma isPerp_iff_dot_eq_zero (d₁ d₂ : GridDir) :
    d₁.IsPerp d₂ ↔ d₁.dRow * d₂.dRow + d₁.dCol * d₂.dCol = 0 := by
  cases d₁ <;> cases d₂ <;> simp [isPerp_def]

end GridDir

namespace GridLot

section OneWayTurns

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Pair of grid arcs `e₁, e₂ ∈ A` traversing opposite directions across the same adjacent pair of
rows (or columns) while shifted by `±k` (`1 ≤ k ≤ \delta - 1`) along the orthogonal axis. -/
def OppositeOverlapArcs (e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : Prop :=
  e₁ ∈ L.gridArcs ∧ e₂ ∈ L.gridArcs ∧
    ∃ k ∈ Finset.Icc 1 (L.driveWidth - 1),
      (e₁.1.2 = e₁.2.2 ∧ e₂.1.2 = e₂.2.2 ∧ e₂.1.1 = e₁.2.1 ∧ e₂.2.1 = e₁.1.1 ∧
        ((e₂.1.2 : ℕ) = (e₁.1.2 : ℕ) + k ∨ (e₁.1.2 : ℕ) = (e₂.1.2 : ℕ) + k)) ∨
      (e₁.1.1 = e₁.2.1 ∧ e₂.1.1 = e₂.2.1 ∧ e₂.1.2 = e₁.2.2 ∧ e₂.2.2 = e₁.1.2 ∧
        ((e₂.1.1 : ℕ) = (e₁.1.1 : ℕ) + k ∨ (e₁.1.1 : ℕ) = (e₂.1.1 : ℕ) + k))

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OppositeOverlapArcs`. -/
lemma oppositeOverlapArcs_def (e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.OppositeOverlapArcs e₁ e₂ ↔
      e₁ ∈ L.gridArcs ∧ e₂ ∈ L.gridArcs ∧
        ∃ k ∈ Finset.Icc 1 (L.driveWidth - 1),
          (e₁.1.2 = e₁.2.2 ∧ e₂.1.2 = e₂.2.2 ∧ e₂.1.1 = e₁.2.1 ∧ e₂.2.1 = e₁.1.1 ∧
            ((e₂.1.2 : ℕ) = (e₁.1.2 : ℕ) + k ∨ (e₁.1.2 : ℕ) = (e₂.1.2 : ℕ) + k)) ∨
          (e₁.1.1 = e₁.2.1 ∧ e₂.1.1 = e₂.2.1 ∧ e₂.1.2 = e₁.2.2 ∧ e₂.2.2 = e₁.1.2 ∧
            ((e₂.1.1 : ℕ) = (e₁.1.1 : ℕ) + k ∨ (e₁.1.1 : ℕ) = (e₂.1.1 : ℕ) + k)) := Iff.rfl

/-- Literal `+k` opposite-direction overlapping driving field constraints from Appendix B
(`sec:practical_considerations`, `main_v3.tex:1591`; formerly Appendix A in `v1`):
`z_{(i, j), (i+1, j)} + z_{(i+1, j+k), (i, j+k)} ≤ 1` and
`z_{(i, j), (i, j+1)} + z_{(i+k, j+1), (i+k, j)} ≤ 1` for `k ∈ {1, ..., \delta - 1}`. -/
def OneWayOppositeOverlapLit (z : DirectionAssignment μ ν) : Prop :=
  ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1),
    (∀ u v u' v' : Fin μ × Fin ν,
      (u, v) ∈ L.gridArcs → (u', v') ∈ L.gridArcs →
      (v.1 : ℕ) = u.1 + 1 → v.2 = u.2 →
      u'.1 = v.1 → v'.1 = u.1 → u'.2 = v'.2 → (u'.2 : ℕ) = u.2 + k →
      z.dir (u, v) + z.dir (u', v') ≤ 1) ∧
    (∀ u v u' v' : Fin μ × Fin ν,
      (u, v) ∈ L.gridArcs → (u', v') ∈ L.gridArcs →
      v.1 = u.1 → (v.2 : ℕ) = u.2 + 1 →
      (u'.1 : ℕ) = u.1 + k → v'.1 = u'.1 → u'.2 = v.2 → v'.2 = u.2 →
      z.dir (u, v) + z.dir (u', v') ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlapLit`. -/
lemma oneWayOppositeOverlapLit_def (z : DirectionAssignment μ ν) :
    L.OneWayOppositeOverlapLit z ↔
      ∀ k ∈ Finset.Icc 1 (L.driveWidth - 1),
        (∀ u v u' v' : Fin μ × Fin ν,
          (u, v) ∈ L.gridArcs → (u', v') ∈ L.gridArcs →
          (v.1 : ℕ) = u.1 + 1 → v.2 = u.2 →
          u'.1 = v.1 → v'.1 = u.1 → u'.2 = v'.2 → (u'.2 : ℕ) = u.2 + k →
          z.dir (u, v) + z.dir (u', v') ≤ 1) ∧
        (∀ u v u' v' : Fin μ × Fin ν,
          (u, v) ∈ L.gridArcs → (u', v') ∈ L.gridArcs →
          v.1 = u.1 → (v.2 : ℕ) = u.2 + 1 →
          (u'.1 : ℕ) = u.1 + k → v'.1 = u'.1 → u'.2 = v.2 → v'.2 = u.2 →
          z.dir (u, v) + z.dir (u', v') ≤ 1) := Iff.rfl

/-- Full symmetric opposite-direction overlapping driving field constraint covering all 4 cardinal
arc orientations and both `+k` and `-k` shifts (`1 ≤ k ≤ \delta - 1`). -/
def OneWayOppositeOverlap (z : DirectionAssignment μ ν) : Prop :=
  ∀ e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν),
    L.OppositeOverlapArcs e₁ e₂ → z.dir e₁ + z.dir e₂ ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWayOppositeOverlap`. -/
lemma oneWayOppositeOverlap_def (z : DirectionAssignment μ ν) :
    L.OneWayOppositeOverlap z ↔
      ∀ e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν),
        L.OppositeOverlapArcs e₁ e₂ → z.dir e₁ + z.dir e₂ ≤ 1 := Iff.rfl

/-- The full symmetric opposite-overlap condition implies the literal `+k` constraints from
Appendix B (`sec:practical_considerations`, `main_v3.tex:1591`; formerly Appendix A in `v1`). -/
theorem oneWayOppositeOverlapLit_of_oppositeOverlap {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} (h : L.OneWayOppositeOverlap z) :
    L.OneWayOppositeOverlapLit z := by
  intro k hk
  refine ⟨fun u v u' v' huv hu'v' hv1 hv2 hu'1 hv'1 hu'2_eq hk2 ↦ ?_,
      fun u v u' v' huv hu'v' hv1 hv2 hk1 hv'1 hu'2 hv'2 ↦ ?_⟩
  · refine h (u, v) (u', v') ⟨huv, hu'v', k, hk, Or.inl ?_⟩
    exact ⟨hv2.symm, hu'2_eq, hu'1, hv'1, Or.inl hk2⟩
  · refine h (u, v) (u', v') ⟨huv, hu'v', k, hk, Or.inr ?_⟩
    exact ⟨hv1.symm, hv'1.symm, hu'2, hv'2, Or.inl hk1⟩

/-- Binary exclusion for `OneWayOppositeOverlap`: if `z` is binary and `z.dir e₁ = 1`, any
opposite-overlapping arc `e₂` satisfies `z.dir e₂ = 0`. -/
theorem oneWayOppositeOverlap_eq_zero_of_one {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} (hbz : L.BinaryDirection z)
    (hov : L.OneWayOppositeOverlap z)
    {e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν)}
    (h : L.OppositeOverlapArcs e₁ e₂) (hz1 : z.dir e₁ = 1) :
    z.dir e₂ = 0 := by
  rcases (L.binaryDirection_def z).mp hbz e₂ h.2.1 with h0 | h1
  · exact h0
  · linarith [hov e₁ e₂ h]

/-- Geometric justification for opposite-direction overlap exclusion: every opposite-overlapping
pair of grid arcs `(e₁, e₂)` shares at least one grid cell in the intersection of all four
`δ × δ` driving-field footprints. -/
theorem driveCells_inter_nonempty_of_oppositeOverlap {L : GridLot μ ν}
    {e₁ e₂ : (Fin μ × Fin ν) × (Fin μ × Fin ν)}
    (h : L.OppositeOverlapArcs e₁ e₂) :
    (L.driveCells e₁.1 ∩ L.driveCells e₁.2 ∩ L.driveCells e₂.1 ∩ L.driveCells e₂.2).Nonempty := by
  obtain ⟨he₁, he₂, k, hk, hvert | hhoriz⟩ := h
  · obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
    have hstep := Combinatorics.Grid.rectGridGraph_adj_iff.mp
      (driveDigraph_adj.mp (mem_gridArcs.mp he₁)).2.2
    obtain ⟨hc1, hc2, hr1, hr2, hshift⟩ := hvert
    have hrow : (e₁.1.1 : ℕ) + 1 = e₁.2.1 ∨ (e₁.2.1 : ℕ) + 1 = e₁.1.1 := by
      rcases hstep with ⟨_, hcol⟩ | ⟨_, hrow⟩
      · exfalso; rw [hc1] at hcol; omega
      · exact hrow
    let r : Fin μ := if (e₁.1.1 : ℕ) ≤ e₁.2.1 then e₁.2.1 else e₁.1.1
    let c : Fin ν := if (e₁.1.2 : ℕ) ≤ e₂.1.2 then e₂.1.2 else e₁.1.2
    refine ⟨(r, c), ?_⟩
    simp only [Finset.mem_inter, mem_driveCells]; dsimp only [r, c]
    split_ifs <;> refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega
  · obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
    have hstep := Combinatorics.Grid.rectGridGraph_adj_iff.mp
      (driveDigraph_adj.mp (mem_gridArcs.mp he₁)).2.2
    obtain ⟨hr1, hr2, hc1, hc2, hshift⟩ := hhoriz
    have hcol : (e₁.1.2 : ℕ) + 1 = e₁.2.2 ∨ (e₁.2.2 : ℕ) + 1 = e₁.1.2 := by
      rcases hstep with ⟨_, hcol⟩ | ⟨_, hrow⟩
      · exact hcol
      · exfalso; rw [hr1] at hrow; omega
    let r : Fin μ := if (e₁.1.1 : ℕ) ≤ e₂.1.1 then e₂.1.1 else e₁.1.1
    let c : Fin ν := if (e₁.1.2 : ℕ) ≤ e₁.2.2 then e₁.2.2 else e₁.1.2
    refine ⟨(r, c), ?_⟩
    simp only [Finset.mem_inter, mem_driveCells]; dsimp only [r, c]
    split_ifs <;> refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega

/-- Sharp-turn exclusion for one-way layouts (Appendix B, `sec:practical_considerations`,
`main_v3.tex:1613–1635`; formerly Appendix A in `v1`): for every vertex `v`, orthogonal turn pair
`(d₁, d₂)` (`d₁.IsPerp d₂`), and offset `k ∈ {1, ..., ℓ - 1}`, with entry arc `(u, v)`, exit arc
`(v, w)`, and transverse segment `(p, q±)` at `v + k · d₂`,
`z_{(u, v)} + z_{(v, w)} + z_{(p, q±)} ≤ 2`. -/
def OneWaySharpTurn (z : DirectionAssignment μ ν) : Prop :=
  ∀ v : Fin μ × Fin ν, ∀ d₁ d₂ : GridDir, d₁.IsPerp d₂ →
    ∀ k ∈ Finset.Icc 1 (L.parkLength - 1),
      ∀ u w p q : Fin μ × Fin ν,
        shiftCell? μ ν v (-d₁.dRow) (-d₁.dCol) = some u →
        shiftCell? μ ν v d₂.dRow d₂.dCol = some w →
        shiftCell? μ ν v ((k : ℤ) * d₂.dRow) ((k : ℤ) * d₂.dCol) = some p →
        (shiftCell? μ ν p d₁.dRow d₁.dCol = some q ∨
          shiftCell? μ ν p (-d₁.dRow) (-d₁.dCol) = some q) →
        (u, v) ∈ L.gridArcs → (v, w) ∈ L.gridArcs → (p, q) ∈ L.gridArcs →
        z.dir (u, v) + z.dir (v, w) + z.dir (p, q) ≤ 2

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.OneWaySharpTurn`. -/
lemma oneWaySharpTurn_def (z : DirectionAssignment μ ν) :
    L.OneWaySharpTurn z ↔
      ∀ v : Fin μ × Fin ν, ∀ d₁ d₂ : GridDir, d₁.IsPerp d₂ →
        ∀ k ∈ Finset.Icc 1 (L.parkLength - 1),
          ∀ u w p q : Fin μ × Fin ν,
            shiftCell? μ ν v (-d₁.dRow) (-d₁.dCol) = some u →
            shiftCell? μ ν v d₂.dRow d₂.dCol = some w →
            shiftCell? μ ν v ((k : ℤ) * d₂.dRow) ((k : ℤ) * d₂.dCol) = some p →
            (shiftCell? μ ν p d₁.dRow d₁.dCol = some q ∨
              shiftCell? μ ν p (-d₁.dRow) (-d₁.dCol) = some q) →
            (u, v) ∈ L.gridArcs → (v, w) ∈ L.gridArcs → (p, q) ∈ L.gridArcs →
            z.dir (u, v) + z.dir (v, w) + z.dir (p, q) ≤ 2 := Iff.rfl

/-- Binary exclusion for `OneWaySharpTurn`: when a one-way turn `(u, v) → (v, w)` is active
(`z = 1` on both arcs), every constrained transverse arc `(p, q)` within `ℓ - 1` steps along `d₂`
is forced inactive (`z.dir (p, q) = 0`). -/
theorem oneWaySharpTurn_eq_zero_of_turn_active {L : GridLot μ ν}
    {z : DirectionAssignment μ ν} (hbz : L.BinaryDirection z)
    (hturn : L.OneWaySharpTurn z) {v u w p q : Fin μ × Fin ν} {d₁ d₂ : GridDir}
    (hperp : d₁.IsPerp d₂) {k : ℕ} (hk : k ∈ Finset.Icc 1 (L.parkLength - 1))
    (hu : shiftCell? μ ν v (-d₁.dRow) (-d₁.dCol) = some u)
    (hw : shiftCell? μ ν v d₂.dRow d₂.dCol = some w)
    (hp : shiftCell? μ ν v ((k : ℤ) * d₂.dRow) ((k : ℤ) * d₂.dCol) = some p)
    (hq : shiftCell? μ ν p d₁.dRow d₁.dCol = some q ∨
      shiftCell? μ ν p (-d₁.dRow) (-d₁.dCol) = some q)
    (huv : (u, v) ∈ L.gridArcs) (hvw : (v, w) ∈ L.gridArcs) (hpq : (p, q) ∈ L.gridArcs)
    (hz1 : z.dir (u, v) = 1) (hz2 : z.dir (v, w) = 1) :
    z.dir (p, q) = 0 := by
  rcases (L.binaryDirection_def z).mp hbz (p, q) hpq with h0 | h1
  · exact h0
  · linarith [hturn v d₁ d₂ hperp k hk u w p q hu hw hp hq huv hvw hpq]

/-- Explicit `(east, north)` instance of `OneWaySharpTurn` matching Appendix B
(`sec:practical_considerations`, `main_v3.tex:1613`; formerly Appendix A in `v1`):
`z_{(i, j-1), (i, j)} + z_{(i, j), (i-1, j)} + z_{(i-k, j), (i-k, j±1)} ≤ 2` for
`k ∈ {1, ..., ℓ - 1}`. -/
theorem oneWaySharpTurn_east_north_spec {L : GridLot μ ν} {z : DirectionAssignment μ ν}
    (hturn : L.OneWaySharpTurn z) {v u w p q : Fin μ × Fin ν} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (L.parkLength - 1))
    (hu : u.1 = v.1 ∧ (u.2 : ℤ) = v.2 - 1)
    (hw : (w.1 : ℤ) = v.1 - 1 ∧ w.2 = v.2)
    (hp : (p.1 : ℤ) = v.1 - k ∧ p.2 = v.2)
    (hq : p.1 = q.1 ∧ ((q.2 : ℤ) = p.2 + 1 ∨ (q.2 : ℤ) = p.2 - 1))
    (huv : (u, v) ∈ L.gridArcs) (hvw : (v, w) ∈ L.gridArcs) (hpq : (p, q) ∈ L.gridArcs) :
    z.dir (u, v) + z.dir (v, w) + z.dir (p, q) ≤ 2 := by
  refine hturn v .east .north trivial k hk u w p q ?_ ?_ ?_ ?_ huv hvw hpq
  · exact shiftCell?_eq_some_iff.mpr ⟨by simp [hu.1], by simpa [sub_eq_add_neg] using hu.2⟩
  · exact shiftCell?_eq_some_iff.mpr ⟨by simpa [sub_eq_add_neg] using hw.1, by simp [hw.2]⟩
  · exact shiftCell?_eq_some_iff.mpr ⟨by simpa [sub_eq_add_neg] using hp.1, by simp [hp.2]⟩
  · rcases hq.2 with hplus | hminus
    · exact Or.inl (shiftCell?_eq_some_iff.mpr ⟨by simp [hq.1], by simpa using hplus⟩)
    · exact Or.inr (shiftCell?_eq_some_iff.mpr
        ⟨by simp [hq.1], by simpa [sub_eq_add_neg] using hminus⟩)

end OneWayTurns

end GridLot

end Papers.arxiv_2506_09961
