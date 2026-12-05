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

public import Papers.arxiv_2503_02715.HardnessTiling

import Mathlib.Tactic.FinCases

/-!
# Global Clause Blocks and Disjointness for Theorem 4.4

Instantiates all cell and top-clause records (`allGlobalClauses`) for a `PlanarGrid`, constructs
their disjoint marked-slot blocks (`toSlotBlock`, `toGoPermBlock`, `toSatPermBlock`), defines the
global orange chain map (`planarGridOrangeMap`), and proves global pairwise marked-slot
disjointness (`allGlobalClauses_pairwise_disjoint`).
-/

public section

namespace Papers.arxiv_2503_02715

section GlobalClauses

/-- Store slot index type `(v, r)` across all variable cycles of `G`. -/
abbrev GridSlot (G : PlanarGrid) := Σ v : GridVar G, Fin (gridVarLen G v)

/-- Build a `Fin (gridVarLen G v)` safely from `m : ℕ` (defaulting to `0` if out of range, though
all valid clauses satisfy `m < gridVarLen G v`). -/
@[expose]
def mkFinLen (G : PlanarGrid) (v : GridVar G) (m : ℕ) : Fin (gridVarLen G v) :=
  if h : m < gridVarLen G v then ⟨m, h⟩ else ⟨0, by have := gridVarLen_ge G v; omega⟩

/-- Value of `mkFinLen` when `m < gridVarLen G v`. -/
theorem mkFinLen_val {G : PlanarGrid} {v : GridVar G} {m : ℕ} (hm : m < gridVarLen G v) :
    (mkFinLen G v m).1 = m := by
  simp [mkFinLen, hm]

/-- Concrete global clause instance produced either by a cell `(col, row)` or a top clause `c`. -/
inductive GlobalClauseRec (G : PlanarGrid) where
  /-- A local clause inside cell `(col, row)`. -/
  | cell (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
      (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
  /-- A local clause inside top clause `c`. -/
  | top (c : Fin G.numClauses)
      (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)

/-- Canonical list of all global clause records of `G`. -/
@[expose]
def allGlobalClauses (G : PlanarGrid) : List (GlobalClauseRec G) :=
  let cellRecs :=
    (List.finRange (3 * G.numClauses)).flatMap fun col ↦
      (List.finRange G.numRows).flatMap fun row ↦
        (cellClauses (G.cell col row)).attach.map fun ⟨cl, hcl⟩ ↦ .cell col row cl hcl
  let topRecs :=
    (List.finRange G.numClauses).flatMap fun c ↦
      topClauses.attach.map fun ⟨cl, hcl⟩ ↦ .top c cl hcl
  cellRecs ++ topRecs

/-- Number of marked slots (`4` for a 2-arm clause, `6` for a 3-arm clause). -/
@[expose]
def LocalClauseData.arity {Slot : Type} : LocalClauseData Slot → ℕ
  | .two _ _ _ _ _ _ => 4
  | .three _ _ _ _ _ _ _ _ => 6

/-- Extract the local `checkLocalClause` proof for a `GlobalClauseRec`. -/
private lemma GlobalClauseRec.valid {G : PlanarGrid} (r : GlobalClauseRec G) :
    match r with
    | .cell col row cl _ =>
      checkLocalClause (cellEnv (G.cell col row)) allCellSlots cellO1Box cl = true
    | .top _ cl _ =>
      checkLocalClause topEnv allTopSlots topO1Box cl = true := by
  cases r with
  | cell col row cl hcl =>
    exact List.all_eq_true.mp (cellClauses_valid (G.cell col row)) cl hcl
  | top c cl hcl =>
    exact List.all_eq_true.mp topClauses_valid cl hcl

/-- Map a local `(slot, litIdx)` pair to its two marked `GridSlot`s. -/
@[expose]
def armSlots {G : PlanarGrid} (v : GridVar G) (litIdx : ℕ) :
    GridSlot G × GridSlot G :=
  (⟨v, mkFinLen G v (armMark1 litIdx)⟩,
   ⟨v, mkFinLen G v (armMark2 (gridVarLen G v) litIdx)⟩)

/-- `armMark1 lit < L` whenever `lit < 2 * L`. -/
theorem armMark1_lt {L lit : ℕ} (hlt : lit < 2 * L) : armMark1 lit < L := by
  rw [armMark1_eq]; omega

/-- `armMark2 L lit < L` whenever `0 < L`. -/
theorem armMark2_lt {L lit : ℕ} (hL : 0 < L) : armMark2 L lit < L := by
  rw [armMark2_eq]; split_ifs <;> exact Nat.mod_lt _ hL

/-- Build the `ArmPort` for `GadgetClause` from `(v, litIdx, wPt)` shifted by `(dx, dy)`. -/
@[expose]
def mkArmPort {G : PlanarGrid} (v : GridVar G) (litIdx : ℕ)
    (hlt : litIdx < 2 * gridVarLen G v) (wPt : ℕ × ℕ) (dx dy : ℕ) :
    ArmPort (GridVar G) (gridVarLen G) :=
  let L := gridVarLen G v
  let hL := gridVarLen_ge G v
  { var := v
    litIdx := ⟨litIdx, hlt⟩
    mark1 := ⟨armMark1 litIdx, armMark1_lt hlt⟩
    mark2 := ⟨armMark2 L litIdx, armMark2_lt (by omega)⟩
    mark_ne := fun h ↦ armMark1_ne_armMark2 hL hlt (congrArg Fin.val h)
    wPt := (((wPt.1 + dx : ℕ) : ℤ), ((wPt.2 + dy : ℕ) : ℤ)) }

/-- Explicit 4-element tuple map on `Fin 4` for fast definitional reduction. -/
@[expose]
def fin4Slot {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

/-- Explicit 6-element tuple map on `Fin 6` for fast definitional reduction. -/
@[expose]
def fin6Slot {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Convert a local clause (given a slot-to-`GridVar` embedding, shift `(dx, dy)`, and `valid`)
into a `GadgetClause`, `SlotBlock`, and `PermBlock` for `G-O`. -/
@[expose]
def localToSlotBlock {G : PlanarGrid} {Slot : Type}
    (toVar : Slot → GridVar G) (hinj : Function.Injective toVar)
    {envLen : Slot → ℕ} (hLen : ∀ s, gridVarLen G (toVar s) = (envLen s) / 2)
    (dx dy : ℕ) (cl : LocalClauseData Slot)
    (hdist : match cl with
      | .two s₁ l₁ s₂ l₂ _ _ => s₁ ≠ s₂ ∧ l₁ < envLen s₁ ∧ l₂ < envLen s₂
      | .three s₁ l₁ s₂ l₂ s₃ l₃ _ _ =>
        s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧ l₁ < envLen s₁ ∧ l₂ < envLen s₂ ∧ l₃ < envLen s₃)
    (heven : ∀ s, envLen s % 2 = 0) :
    SlotBlock (GridSlot G) (ℤ × ℤ) :=
  match cl with
  | .two s₁ l₁ s₂ l₂ oranges _ =>
    let v₁ := toVar s₁; let v₂ := toVar s₂
    let p₁ := armSlots v₁ l₁; let p₂ := armSlots v₂ l₂
    let slots : Fin 4 → GridSlot G := fin4Slot p₁.1 p₁.2 p₂.1 p₂.2
    { size := 4
      slots := slots
      slots_inj := fun i j hij ↦ by
        have hl1 : l₁ < 2 * gridVarLen G v₁ := by
          dsimp only [v₁]; rw [hLen s₁]; have := heven s₁; omega
        have hl2 : l₂ < 2 * gridVarLen G v₂ := by
          dsimp only [v₂]; rw [hLen s₂]; have := heven s₂; omega
        have hne12 : v₁ ≠ v₂ := fun h ↦ hdist.1 (hinj h)
        have hne1 : p₁.1 ≠ p₁.2 := fun h ↦ by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
          dsimp only [p₁, armSlots] at hv
          rw [mkFinLen_val (armMark1_lt hl1),
            mkFinLen_val (armMark2_lt (by have := gridVarLen_ge G v₁; omega))] at hv
          exact armMark1_ne_armMark2 (gridVarLen_ge G v₁) hl1 hv
        have hne2 : p₂.1 ≠ p₂.2 := fun h ↦ by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
          dsimp only [p₂, armSlots] at hv
          rw [mkFinLen_val (armMark1_lt hl2),
            mkFinLen_val (armMark2_lt (by have := gridVarLen_ge G v₂; omega))] at hv
          exact armMark1_ne_armMark2 (gridVarLen_ge G v₂) hl2 hv
        fin_cases i <;> fin_cases j <;> dsimp only [slots, fin4Slot] at hij <;> try rfl
        all_goals first
          | exact absurd hij hne1
          | exact absurd hij.symm hne1
          | exact absurd hij hne2
          | exact absurd hij.symm hne2
          | exact absurd (congrArg Sigma.fst hij) hne12
          | exact absurd (congrArg Sigma.fst hij).symm hne12
      vals := fun i ↦ let o := oranges i; (((o.1 + dx : ℕ) : ℤ), ((o.2 + dy : ℕ) : ℤ)) }
  | .three s₁ l₁ s₂ l₂ s₃ l₃ oranges _ =>
    let v₁ := toVar s₁; let v₂ := toVar s₂; let v₃ := toVar s₃
    let p₁ := armSlots v₁ l₁; let p₂ := armSlots v₂ l₂; let p₃ := armSlots v₃ l₃
    let slots : Fin 6 → GridSlot G := fin6Slot p₁.1 p₁.2 p₂.1 p₂.2 p₃.1 p₃.2
    { size := 6
      slots := slots
      slots_inj := fun i j hij ↦ by
        have hl1 : l₁ < 2 * gridVarLen G v₁ := by
          dsimp only [v₁]; rw [hLen s₁]; have := heven s₁; omega
        have hl2 : l₂ < 2 * gridVarLen G v₂ := by
          dsimp only [v₂]; rw [hLen s₂]; have := heven s₂; omega
        have hl3 : l₃ < 2 * gridVarLen G v₃ := by
          dsimp only [v₃]; rw [hLen s₃]; have := heven s₃; omega
        have hne12 : v₁ ≠ v₂ := fun h ↦ hdist.1 (hinj h)
        have hne13 : v₁ ≠ v₃ := fun h ↦ hdist.2.1 (hinj h)
        have hne23 : v₂ ≠ v₃ := fun h ↦ hdist.2.2.1 (hinj h)
        have hne1 : p₁.1 ≠ p₁.2 := fun h ↦ by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
          dsimp only [p₁, armSlots] at hv
          rw [mkFinLen_val (armMark1_lt hl1),
            mkFinLen_val (armMark2_lt (by have := gridVarLen_ge G v₁; omega))] at hv
          exact armMark1_ne_armMark2 (gridVarLen_ge G v₁) hl1 hv
        have hne2 : p₂.1 ≠ p₂.2 := fun h ↦ by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
          dsimp only [p₂, armSlots] at hv
          rw [mkFinLen_val (armMark1_lt hl2),
            mkFinLen_val (armMark2_lt (by have := gridVarLen_ge G v₂; omega))] at hv
          exact armMark1_ne_armMark2 (gridVarLen_ge G v₂) hl2 hv
        have hne3 : p₃.1 ≠ p₃.2 := fun h ↦ by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
          dsimp only [p₃, armSlots] at hv
          rw [mkFinLen_val (armMark1_lt hl3),
            mkFinLen_val (armMark2_lt (by have := gridVarLen_ge G v₃; omega))] at hv
          exact armMark1_ne_armMark2 (gridVarLen_ge G v₃) hl3 hv
        fin_cases i <;> fin_cases j <;> dsimp only [slots, fin6Slot] at hij <;> try rfl
        all_goals first
          | exact absurd hij hne1 | exact absurd hij.symm hne1
          | exact absurd hij hne2 | exact absurd hij.symm hne2
          | exact absurd hij hne3 | exact absurd hij.symm hne3
          | exact absurd (congrArg Sigma.fst hij) hne12
          | exact absurd (congrArg Sigma.fst hij).symm hne12
          | exact absurd (congrArg Sigma.fst hij) hne13
          | exact absurd (congrArg Sigma.fst hij).symm hne13
          | exact absurd (congrArg Sigma.fst hij) hne23
          | exact absurd (congrArg Sigma.fst hij).symm hne23
      vals := fun i ↦ let o := oranges i; (((o.1 + dx : ℕ) : ℤ), ((o.2 + dy : ℕ) : ℤ)) }

/-- Sum of piece lengths in `cellEnv k s`. -/
theorem cellEnv_sum_len (k : CellKind) (s : CellSlot) :
    ((cellEnv k s).map LoopPiece.len).sum = 2 * templateHalfLen (cellSlotTemplate k s) := by
  rw [← length_flattenPieces, cellEnv_length]

/-- Sum of piece lengths in `topEnv s`. -/
theorem topEnv_sum_len (s : TopSlot) :
    ((topEnv s).map LoopPiece.len).sum = 2 * templateHalfLen (topSlotTemplate s) := by
  rw [← length_flattenPieces, topEnv_length]

/-- Extract the `SlotBlock` for any `GlobalClauseRec G`. -/
@[expose]
def GlobalClauseRec.toSlotBlock {G : PlanarGrid} (r : GlobalClauseRec G) :
    SlotBlock (GridSlot G) (ℤ × ℤ) :=
  match r with
  | .cell col row cl hcl =>
    let hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) cl hcl
    localToSlotBlock (cellSlotVar G col row) (cellSlotVar_injective G col row)
      (envLen := fun s ↦ ((cellEnv (G.cell col row) s).map LoopPiece.len).sum)
      (fun s ↦ by rw [cellEnv_sum_len, gridVarLen_cellSlotVar]; omega)
      (3200 * col.1) (4000 * row.1) cl (by
        cases cl with
        | two s₁ l₁ s₂ l₂ oranges perms =>
          obtain ⟨h1, h2, h3, _⟩ := checkLocalClause_two_sound hv
          exact ⟨h1, h2, h3⟩
        | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
          obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, _⟩ := checkLocalClause_three_sound hv
          exact ⟨h1, h2, h3, h4, h5, h6⟩)
      (fun s ↦ by rw [cellEnv_sum_len]; omega)
  | .top c cl hcl =>
    let hv := List.all_eq_true.mp topClauses_valid cl hcl
    localToSlotBlock (topSlotVar G c) (topSlotVar_injective G c)
      (envLen := fun s ↦ ((topEnv s).map LoopPiece.len).sum)
      (fun s ↦ by rw [topEnv_sum_len, gridVarLen_topSlotVar]; omega)
      (9600 * c.1) (4000 * G.numRows) cl (by
        cases cl with
        | two s₁ l₁ s₂ l₂ oranges perms =>
          obtain ⟨h1, h2, h3, _⟩ := checkLocalClause_two_sound hv
          exact ⟨h1, h2, h3⟩
        | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
          obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, _⟩ := checkLocalClause_three_sound hv
          exact ⟨h1, h2, h3, h4, h5, h6⟩)
      (fun s ↦ by rw [topEnv_sum_len]; omega)

/-- Convert a `GlobalClauseRec G` into its `GadgetClause`. -/
@[expose]
def GlobalClauseRec.toGadget {G : PlanarGrid} (r : GlobalClauseRec G) :
    GadgetClause (GridVar G) (gridVarLen G) :=
  match r with
  | .cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
    let dx := 3200 * col.1; let dy := 4000 * row.1
    have hl : l₁ < 2 * gridVarLen G (cellSlotVar G col row s₁) ∧
        l₂ < 2 * gridVarLen G (cellSlotVar G col row s₂) := by
      obtain ⟨_, hl1, hl2, _⟩ := checkLocalClause_two_sound hv
      have h1 := cellEnv_sum_len (G.cell col row) s₁
      have h2 := cellEnv_sum_len (G.cell col row) s₂
      rw [gridVarLen_cellSlotVar, gridVarLen_cellSlotVar]; omega
    .two (mkArmPort _ l₁ hl.1 (oranges 1) dx dy) (mkArmPort _ l₂ hl.2 (oranges 3) dx dy)
      ((((oranges 0).1 + dx : ℕ) : ℤ), (((oranges 0).2 + dy : ℕ) : ℤ))
      ((((oranges 2).1 + dx : ℕ) : ℤ), (((oranges 2).2 + dy : ℕ) : ℤ))
  | .cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
    let dx := 3200 * col.1; let dy := 4000 * row.1
    have hl : l₁ < 2 * gridVarLen G (cellSlotVar G col row s₁) ∧
        l₂ < 2 * gridVarLen G (cellSlotVar G col row s₂) ∧
        l₃ < 2 * gridVarLen G (cellSlotVar G col row s₃) := by
      obtain ⟨_, hl1, hl2, hl3, _⟩ := checkLocalClause_three_sound hv
      have h1 := cellEnv_sum_len (G.cell col row) s₁
      have h2 := cellEnv_sum_len (G.cell col row) s₂
      have h3 := cellEnv_sum_len (G.cell col row) s₃
      rw [gridVarLen_cellSlotVar, gridVarLen_cellSlotVar, gridVarLen_cellSlotVar]; omega
    .three (mkArmPort _ l₁ hl.1 (oranges 1) dx dy) (mkArmPort _ l₂ hl.2.1 (oranges 3) dx dy)
      (mkArmPort _ l₃ hl.2.2 (oranges 5) dx dy)
      ((((oranges 0).1 + dx : ℕ) : ℤ), (((oranges 0).2 + dy : ℕ) : ℤ))
      ((((oranges 2).1 + dx : ℕ) : ℤ), (((oranges 2).2 + dy : ℕ) : ℤ))
      ((((oranges 4).1 + dx : ℕ) : ℤ), (((oranges 4).2 + dy : ℕ) : ℤ))
  | .top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let hv := List.all_eq_true.mp topClauses_valid _ hcl
    let dx := 9600 * c.1; let dy := 4000 * G.numRows
    have hl : l₁ < 2 * gridVarLen G (topSlotVar G c s₁) ∧
        l₂ < 2 * gridVarLen G (topSlotVar G c s₂) := by
      obtain ⟨_, hl1, hl2, _⟩ := checkLocalClause_two_sound hv
      have h1 := topEnv_sum_len s₁; have h2 := topEnv_sum_len s₂
      rw [gridVarLen_topSlotVar, gridVarLen_topSlotVar]; omega
    .two (mkArmPort _ l₁ hl.1 (oranges 1) dx dy) (mkArmPort _ l₂ hl.2 (oranges 3) dx dy)
      ((((oranges 0).1 + dx : ℕ) : ℤ), (((oranges 0).2 + dy : ℕ) : ℤ))
      ((((oranges 2).1 + dx : ℕ) : ℤ), (((oranges 2).2 + dy : ℕ) : ℤ))
  | .top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let hv := List.all_eq_true.mp topClauses_valid _ hcl
    let dx := 9600 * c.1; let dy := 4000 * G.numRows
    have hl : l₁ < 2 * gridVarLen G (topSlotVar G c s₁) ∧
        l₂ < 2 * gridVarLen G (topSlotVar G c s₂) ∧
        l₃ < 2 * gridVarLen G (topSlotVar G c s₃) := by
      obtain ⟨_, hl1, hl2, hl3, _⟩ := checkLocalClause_three_sound hv
      have h1 := topEnv_sum_len s₁; have h2 := topEnv_sum_len s₂; have h3 := topEnv_sum_len s₃
      rw [gridVarLen_topSlotVar, gridVarLen_topSlotVar, gridVarLen_topSlotVar]; omega
    .three (mkArmPort _ l₁ hl.1 (oranges 1) dx dy) (mkArmPort _ l₂ hl.2.1 (oranges 3) dx dy)
      (mkArmPort _ l₃ hl.2.2 (oranges 5) dx dy)
      ((((oranges 0).1 + dx : ℕ) : ℤ), (((oranges 0).2 + dy : ℕ) : ℤ))
      ((((oranges 2).1 + dx : ℕ) : ℤ), (((oranges 2).2 + dy : ℕ) : ℤ))
      ((((oranges 4).1 + dx : ℕ) : ℤ), (((oranges 4).2 + dy : ℕ) : ℤ))

/-- Helper linking a slot of `r.toSlotBlock` to membership in `markedPairs`. -/
theorem mem_markedPairs_of_cellSlotBlock {G : PlanarGrid}
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
    (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
    (i : Fin (GlobalClauseRec.cell col row cl hcl).toSlotBlock.size) :
    ∃ s m, (s, m) ∈ cl.markedPairs (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s'))
      ∧ (GlobalClauseRec.cell col row cl hcl).toSlotBlock.slots i =
        ⟨cellSlotVar G col row s, mkFinLen G (cellSlotVar G col row s) m⟩ := by
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    fin_cases i
    · exact ⟨s₁, armMark1 l₁, by simp [LocalClauseData.markedPairs_two], rfl⟩
    · refine ⟨s₁, armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s₁)) l₁,
        by simp [LocalClauseData.markedPairs_two], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_cellSlotVar]
    · exact ⟨s₂, armMark1 l₂, by simp [LocalClauseData.markedPairs_two], rfl⟩
    · refine ⟨s₂, armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s₂)) l₂,
        by simp [LocalClauseData.markedPairs_two], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_cellSlotVar]
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    fin_cases i
    · exact ⟨s₁, armMark1 l₁, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₁, armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s₁)) l₁,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_cellSlotVar]
    · exact ⟨s₂, armMark1 l₂, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₂, armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s₂)) l₂,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_cellSlotVar]
    · exact ⟨s₃, armMark1 l₃, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₃, armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s₃)) l₃,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_cellSlotVar]

/-- Link a slot of a top `SlotBlock` to membership in `markedPairs`. -/
theorem mem_markedPairs_of_topSlotBlock {G : PlanarGrid}
    (c : Fin G.numClauses) (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)
    (i : Fin (GlobalClauseRec.top c cl hcl).toSlotBlock.size) :
    ∃ s m, (s, m) ∈ cl.markedPairs (fun s' ↦ templateHalfLen (topSlotTemplate s'))
      ∧ (GlobalClauseRec.top c cl hcl).toSlotBlock.slots i =
        ⟨topSlotVar G c s, mkFinLen G (topSlotVar G c s) m⟩ := by
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    fin_cases i
    · exact ⟨s₁, armMark1 l₁, by simp [LocalClauseData.markedPairs_two], rfl⟩
    · refine ⟨s₁, armMark2 (templateHalfLen (topSlotTemplate s₁)) l₁,
        by simp [LocalClauseData.markedPairs_two], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_topSlotVar]
    · exact ⟨s₂, armMark1 l₂, by simp [LocalClauseData.markedPairs_two], rfl⟩
    · refine ⟨s₂, armMark2 (templateHalfLen (topSlotTemplate s₂)) l₂,
        by simp [LocalClauseData.markedPairs_two], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_topSlotVar]
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    fin_cases i
    · exact ⟨s₁, armMark1 l₁, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₁, armMark2 (templateHalfLen (topSlotTemplate s₁)) l₁,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_topSlotVar]
    · exact ⟨s₂, armMark1 l₂, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₂, armMark2 (templateHalfLen (topSlotTemplate s₂)) l₂,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_topSlotVar]
    · exact ⟨s₃, armMark1 l₃, by simp [LocalClauseData.markedPairs_three], rfl⟩
    · refine ⟨s₃, armMark2 (templateHalfLen (topSlotTemplate s₃)) l₃,
        by simp [LocalClauseData.markedPairs_three], ?_⟩
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_topSlotVar]

/-- Every marked blue index of a cell clause is `< gridVarLen`. -/
theorem cellSlotBlock_marks_lt {G : PlanarGrid} (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
    {s : CellSlot} {m : ℕ}
    (hm : (s, m) ∈ cl.markedPairs (fun s' ↦ templateHalfLen (cellSlotTemplate (G.cell col row) s')))
      :
    m < gridVarLen G (cellSlotVar G col row s) := by
  have hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) cl hcl
  have hL : ∀ s', 2 ≤ templateHalfLen (cellSlotTemplate (G.cell col row) s') := fun s' ↦ by
    have := gridVarLen_ge G (cellSlotVar G col row s')
    rwa [gridVarLen_cellSlotVar] at this
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    obtain ⟨_, hll1, hll2, _⟩ := checkLocalClause_two_sound hv
    have hl1 := cellEnv_sum_len (G.cell col row) s₁
    have hl2 := cellEnv_sum_len (G.cell col row) s₂
    rw [LocalClauseData.markedPairs_two] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rw [gridVarLen_cellSlotVar]
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    obtain ⟨_, hll1, hll2, hll3, _⟩ := checkLocalClause_three_sound hv
    have hl1 := cellEnv_sum_len (G.cell col row) s₁
    have hl2 := cellEnv_sum_len (G.cell col row) s₂
    have hl3 := cellEnv_sum_len (G.cell col row) s₃
    rw [LocalClauseData.markedPairs_three] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rw [gridVarLen_cellSlotVar]
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)

/-- Every marked blue index of a top clause is `< gridVarLen`. -/
theorem topSlotBlock_marks_lt {G : PlanarGrid} (c : Fin G.numClauses)
    (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)
    {s : TopSlot} {m : ℕ}
    (hm : (s, m) ∈ cl.markedPairs (fun s' ↦ templateHalfLen (topSlotTemplate s'))) :
    m < gridVarLen G (topSlotVar G c s) := by
  have hv := List.all_eq_true.mp topClauses_valid cl hcl
  have hL : ∀ s', 2 ≤ templateHalfLen (topSlotTemplate s') := fun s' ↦ by
    have := gridVarLen_ge G (topSlotVar G c s')
    rwa [gridVarLen_topSlotVar] at this
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    obtain ⟨_, hll1, hll2, _⟩ := checkLocalClause_two_sound hv
    have hl1 := topEnv_sum_len s₁; have hl2 := topEnv_sum_len s₂
    rw [LocalClauseData.markedPairs_two] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rw [gridVarLen_topSlotVar]
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    obtain ⟨_, hll1, hll2, hll3, _⟩ := checkLocalClause_three_sound hv
    have hl1 := topEnv_sum_len s₁; have hl2 := topEnv_sum_len s₂; have hl3 := topEnv_sum_len s₃
    rw [LocalClauseData.markedPairs_three] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rw [gridVarLen_topSlotVar]
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)
    · exact armMark1_lt (by omega)
    · exact armMark2_lt (by have := hL s; omega)

private lemma pairwise_flatMap_disjoint {α β : Type*} {L : List α} {f : α → List β}
    {R : β → β → Prop}
    (hself : ∀ a ∈ L, (f a).Pairwise R)
    (hcross : L.Pairwise fun a₁ a₂ ↦ ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂) :
    (L.flatMap f).Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨hself a List.mem_cons_self,
      ih (fun x hx ↦ hself x (List.mem_cons_of_mem a hx)) hcross.2, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a₂, ha₂, hb₂'⟩ := hb₂
    exact hcross.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

private lemma pairwise_of_flatMap_nodup {α β : Type*} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) :
    L.Pairwise fun a₁ a₂ ↦ ∀ x ∈ f a₁, ∀ y ∈ f a₂, x ≠ y := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.pairwise_cons]
    refine ⟨fun a₂ ha₂ x hx y hy hxy ↦ ?_, ih hnd.2.1⟩
    subst hxy
    exact hnd.2.2 x hx x (List.mem_flatMap.mpr ⟨a₂, ha₂, hy⟩) rfl

private lemma pairwise_attach_map {α β : Type*} {L : List α} {R : β → β → Prop}
    (g : {x // x ∈ L} → β)
    (hpw : L.Pairwise fun a b ↦ ∀ (ha : a ∈ L) (hb : b ∈ L), R (g ⟨a, ha⟩) (g ⟨b, hb⟩)) :
    (L.attach.map g).Pairwise R := by
  rw [List.pairwise_map]
  have hsub : ∀ {M : List α} (hM : ∀ x ∈ M, x ∈ L),
      M.Pairwise (fun a b ↦ ∀ (ha : a ∈ L) (hb : b ∈ L), R (g ⟨a, ha⟩) (g ⟨b, hb⟩)) →
      (M.pmap Subtype.mk hM).Pairwise fun a b ↦ R (g a) (g b) := by
    intro M hM hpwM
    induction M with
    | nil => exact List.Pairwise.nil
    | cons a t ih =>
      rw [List.pairwise_cons] at hpwM
      simp only [List.pmap, List.pairwise_cons, List.mem_pmap]
      refine ⟨?_, ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx)) hpwM.2⟩
      rintro _ ⟨b, hb, rfl⟩
      exact hpwM.1 b hb _ _
  simpa [List.attach, List.attachWith] using hsub (fun _ h ↦ h) hpw

/-- Cross-cell marked-slot disjointness between distinct cells `(c₁, r₁) ≠ (c₂, r₂)`. -/
private lemma diff_cell_slots_disjoint {G : PlanarGrid}
    {c₁ c₂ : Fin (3 * G.numClauses)} {r₁ r₂ : Fin G.numRows}
    (hne : c₁ ≠ c₂ ∨ r₁ ≠ r₂)
    {cl₁ : LocalClauseData CellSlot} (hcl₁ : cl₁ ∈ cellClauses (G.cell c₁ r₁))
    {cl₂ : LocalClauseData CellSlot} (hcl₂ : cl₂ ∈ cellClauses (G.cell c₂ r₂))
    (i : Fin (GlobalClauseRec.cell c₁ r₁ cl₁ hcl₁).toSlotBlock.size)
    (j : Fin (GlobalClauseRec.cell c₂ r₂ cl₂ hcl₂).toSlotBlock.size) :
    (GlobalClauseRec.cell c₁ r₁ cl₁ hcl₁).toSlotBlock.slots i ≠
      (GlobalClauseRec.cell c₂ r₂ cl₂ hcl₂).toSlotBlock.slots j := by
  obtain ⟨s₁, m₁, hm₁, heq₁⟩ := mem_markedPairs_of_cellSlotBlock c₁ r₁ cl₁ hcl₁ i
  obtain ⟨s₂, m₂, hm₂, heq₂⟩ := mem_markedPairs_of_cellSlotBlock c₂ r₂ cl₂ hcl₂ j
  rw [heq₁, heq₂]; intro h
  have hvar : cellSlotVar G c₁ r₁ s₁ = cellSlotVar G c₂ r₂ s₂ := congrArg Sigma.fst h
  have hmval : m₁ = m₂ := by
    have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
    dsimp only at hv
    rw [mkFinLen_val (cellSlotBlock_marks_lt c₁ r₁ cl₁ hcl₁ hm₁),
      mkFinLen_val (cellSlotBlock_marks_lt c₂ r₂ cl₂ hcl₂ hm₂)] at hv
    exact hv
  subst hmval
  have hs1 := cellClauses_marks_nodup_and_sided (G.cell c₁ r₁)
  have hs2 := cellClauses_marks_nodup_and_sided (G.cell c₂ r₂)
  have hm1_all := List.mem_flatMap.mpr ⟨cl₁, hcl₁, hm₁⟩
  have hm2_all := List.mem_flatMap.mpr ⟨cl₂, hcl₂, hm₂⟩
  cases s₁ <;> cases s₂ <;>
    simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
      cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4, cellSlotVar_mid] at hvar
  all_goals first
    | contradiction
    | (injection hvar with hc hr; rcases hne with h | h <;> exact h (by assumption))
    | (injection hvar with hc hr
       have hcEq : c₁ = c₂ := Fin.ext (by have := congrArg Fin.val hc; dsimp only at this; omega)
       rcases hne with h | h <;> exact h (by assumption))
    | (injection hvar with hc hr
       have hrEq : r₁ = r₂ := Fin.ext (by have := congrArg Fin.val hr; dsimp only at this; omega)
       rcases hne with h | h <;> exact h (by assumption))
    | (exact hEastMarks_disjoint_hWestMarks m₁ (hs1.2.1 m₁ hm1_all) (hs2.2.2.1 m₁ hm2_all))
    | (exact hEastMarks_disjoint_hWestMarks m₁ (hs2.2.1 m₁ hm2_all) (hs1.2.2.1 m₁ hm1_all))
    | (exact uNorthMarks_disjoint_uSouthMarks m₁ (hs1.2.2.2.1 m₁ hm1_all) (hs2.2.2.2.2 m₁ hm2_all))
    | (exact uNorthMarks_disjoint_uSouthMarks m₁ (hs2.2.2.2.1 m₁ hm2_all) (hs1.2.2.2.2 m₁ hm1_all))

/-- Cell-vs-top marked-slot disjointness. -/
private lemma cell_top_slots_disjoint {G : PlanarGrid}
    (c₁ : Fin (3 * G.numClauses)) (r₁ : Fin G.numRows)
    {cl₁ : LocalClauseData CellSlot} (hcl₁ : cl₁ ∈ cellClauses (G.cell c₁ r₁))
    (c₂ : Fin G.numClauses)
    {cl₂ : LocalClauseData TopSlot} (hcl₂ : cl₂ ∈ topClauses)
    (i : Fin (GlobalClauseRec.cell c₁ r₁ cl₁ hcl₁).toSlotBlock.size)
    (j : Fin (GlobalClauseRec.top c₂ cl₂ hcl₂).toSlotBlock.size) :
    (GlobalClauseRec.cell c₁ r₁ cl₁ hcl₁).toSlotBlock.slots i ≠
      (GlobalClauseRec.top c₂ cl₂ hcl₂).toSlotBlock.slots j := by
  obtain ⟨s₁, m₁, hm₁, heq₁⟩ := mem_markedPairs_of_cellSlotBlock c₁ r₁ cl₁ hcl₁ i
  obtain ⟨s₂, m₂, hm₂, heq₂⟩ := mem_markedPairs_of_topSlotBlock c₂ cl₂ hcl₂ j
  rw [heq₁, heq₂]; intro h
  have hvar : cellSlotVar G c₁ r₁ s₁ = topSlotVar G c₂ s₂ := congrArg Sigma.fst h
  have hmval : m₁ = m₂ := by
    have hv := congrArg (fun x : GridSlot G ↦ x.2.1) h
    dsimp only at hv
    rw [mkFinLen_val (cellSlotBlock_marks_lt c₁ r₁ cl₁ hcl₁ hm₁),
      mkFinLen_val (topSlotBlock_marks_lt c₂ cl₂ hcl₂ hm₂)] at hv
    exact hv
  subst hmval
  have hs1 := cellClauses_marks_nodup_and_sided (G.cell c₁ r₁)
  have hs2 := topClauses_marks_nodup_and_sided
  have hm1_all := List.mem_flatMap.mpr ⟨cl₁, hcl₁, hm₁⟩
  have hm2_all := List.mem_flatMap.mpr ⟨cl₂, hcl₂, hm₂⟩
  cases s₁ <;> cases s₂ <;>
    simp only [cellSlotVar_hL, cellSlotVar_hR, cellSlotVar_uB, cellSlotVar_uT,
      cellSlotVar_i1, cellSlotVar_i2, cellSlotVar_i3, cellSlotVar_i4, cellSlotVar_mid,
      topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot, topSlotVar_blTop,
      topSlotVar_bm, topSlotVar_brBot, topSlotVar_brTop] at hvar
  all_goals first
    | contradiction
    | (injection hvar with _ hr; have := congrArg Fin.val hr; dsimp only at this; have :=
      r₁.2; omega)
    | (exact uNorthMarks_disjoint_uSouthMarks m₁ (hs2.2.1 m₁ hm2_all) (hs1.2.2.2.2 m₁ hm1_all))
    | (exact uNorthMarks_disjoint_uSouthMarks m₁ (hs2.2.2.1 m₁ hm2_all) (hs1.2.2.2.2 m₁ hm1_all))
    | (exact uNorthMarks_disjoint_uSouthMarks m₁ (hs2.2.2.2 m₁ hm2_all) (hs1.2.2.2.2 m₁ hm1_all))

/-- Cross-top marked-slot disjointness between distinct top clauses `c₁ ≠ c₂`. -/
private lemma diff_top_slots_disjoint {G : PlanarGrid}
    {c₁ c₂ : Fin G.numClauses} (hne : c₁ ≠ c₂)
    {cl₁ : LocalClauseData TopSlot} (hcl₁ : cl₁ ∈ topClauses)
    {cl₂ : LocalClauseData TopSlot} (hcl₂ : cl₂ ∈ topClauses)
    (i : Fin (GlobalClauseRec.top c₁ cl₁ hcl₁).toSlotBlock.size)
    (j : Fin (GlobalClauseRec.top c₂ cl₂ hcl₂).toSlotBlock.size) :
    (GlobalClauseRec.top c₁ cl₁ hcl₁).toSlotBlock.slots i ≠
      (GlobalClauseRec.top c₂ cl₂ hcl₂).toSlotBlock.slots j := by
  obtain ⟨s₁, m₁, _, heq₁⟩ := mem_markedPairs_of_topSlotBlock c₁ cl₁ hcl₁ i
  obtain ⟨s₂, m₂, _, heq₂⟩ := mem_markedPairs_of_topSlotBlock c₂ cl₂ hcl₂ j
  rw [heq₁, heq₂]; intro h
  have hvar : topSlotVar G c₁ s₁ = topSlotVar G c₂ s₂ := congrArg Sigma.fst h
  cases s₁ <;> cases s₂ <;>
    simp only [topSlotVar_u0, topSlotVar_u1, topSlotVar_u2, topSlotVar_blBot, topSlotVar_blTop,
      topSlotVar_bm, topSlotVar_brBot, topSlotVar_brTop] at hvar
  all_goals first
    | contradiction
    | (injection hvar with hc; exact hne hc)
    | (injection hvar with hc _; have := congrArg Fin.val hc; dsimp only at this;
       exact hne (Fin.ext (by omega)))

/-- **Global pairwise marked-slot disjointness** across all clause records of `G`. -/
theorem allGlobalClauses_pairwise_disjoint (G : PlanarGrid) :
    (allGlobalClauses G).Pairwise fun r₁ r₂ ↦
      ∀ i j, r₁.toSlotBlock.slots i ≠ r₂.toSlotBlock.slots j := by
  dsimp only [allGlobalClauses]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · -- Cell records pairwise disjoint
    refine pairwise_flatMap_disjoint (fun col _ ↦ ?_) ?_
    · refine pairwise_flatMap_disjoint (fun row _ ↦ ?_) ?_
      · -- Same cell `(col, row)`, distinct clauses
        have hpw := pairwise_of_flatMap_nodup (cellClauses_marks_nodup_and_sided (G.cell col row)).1
        refine pairwise_attach_map _ (hpw.imp fun {cl₁ cl₂} h hcl₁ hcl₂ i j heq ↦ ?_)
        obtain ⟨s₁, m₁, hm₁, heq₁⟩ := mem_markedPairs_of_cellSlotBlock col row cl₁ hcl₁ i
        obtain ⟨s₂, m₂, hm₂, heq₂⟩ := mem_markedPairs_of_cellSlotBlock col row cl₂ hcl₂ j
        rw [heq₁, heq₂] at heq
        have hsEq : s₁ = s₂ := cellSlotVar_injective G col row (congrArg Sigma.fst heq)
        have hmEq : m₁ = m₂ := by
          have hv := congrArg (fun x : GridSlot G ↦ x.2.1) heq
          dsimp only at hv
          rw [mkFinLen_val (cellSlotBlock_marks_lt col row cl₁ hcl₁ hm₁),
            mkFinLen_val (cellSlotBlock_marks_lt col row cl₂ hcl₂ hm₂)] at hv
          exact hv
        exact h (s₁, m₁) hm₁ (s₂, m₂) hm₂ (Prod.ext hsEq hmEq)
      · -- Same col, distinct rows
        refine (List.nodup_finRange G.numRows).imp fun {r₁ r₂} hne b₁ hb₁ b₂ hb₂ i j ↦ ?_
        rw [List.mem_map] at hb₁ hb₂
        obtain ⟨⟨cl₁, hcl₁⟩, _, rfl⟩ := hb₁
        obtain ⟨⟨cl₂, hcl₂⟩, _, rfl⟩ := hb₂
        exact diff_cell_slots_disjoint (Or.inr hne) hcl₁ hcl₂ i j
    · -- Distinct cols
      refine (List.nodup_finRange (3 * G.numClauses)).imp fun {c₁ c₂} hne b₁ hb₁ b₂ hb₂ i j ↦ ?_
      rw [List.mem_flatMap] at hb₁ hb₂
      obtain ⟨r₁, _, hb₁'⟩ := hb₁; obtain ⟨r₂, _, hb₂'⟩ := hb₂
      rw [List.mem_map] at hb₁' hb₂'
      obtain ⟨⟨cl₁, hcl₁⟩, _, rfl⟩ := hb₁'; obtain ⟨⟨cl₂, hcl₂⟩, _, rfl⟩ := hb₂'
      exact diff_cell_slots_disjoint (Or.inl hne) hcl₁ hcl₂ i j
  · -- Top records pairwise disjoint
    refine pairwise_flatMap_disjoint (fun c _ ↦ ?_) ?_
    · have hpw := pairwise_of_flatMap_nodup topClauses_marks_nodup_and_sided.1
      refine pairwise_attach_map _ (hpw.imp fun {cl₁ cl₂} h hcl₁ hcl₂ i j heq ↦ ?_)
      obtain ⟨s₁, m₁, hm₁, heq₁⟩ := mem_markedPairs_of_topSlotBlock c cl₁ hcl₁ i
      obtain ⟨s₂, m₂, hm₂, heq₂⟩ := mem_markedPairs_of_topSlotBlock c cl₂ hcl₂ j
      rw [heq₁, heq₂] at heq
      have hsEq : s₁ = s₂ := topSlotVar_injective G c (congrArg Sigma.fst heq)
      have hmEq : m₁ = m₂ := by
        have hv := congrArg (fun x : GridSlot G ↦ x.2.1) heq
        dsimp only at hv
        rw [mkFinLen_val (topSlotBlock_marks_lt c cl₁ hcl₁ hm₁),
          mkFinLen_val (topSlotBlock_marks_lt c cl₂ hcl₂ hm₂)] at hv
        exact hv
      exact h (s₁, m₁) hm₁ (s₂, m₂) hm₂ (Prod.ext hsEq hmEq)
    · refine (List.nodup_finRange G.numClauses).imp fun {c₁ c₂} hne b₁ hb₁ b₂ hb₂ i j ↦ ?_
      rw [List.mem_map] at hb₁ hb₂
      obtain ⟨⟨cl₁, hcl₁⟩, _, rfl⟩ := hb₁; obtain ⟨⟨cl₂, hcl₂⟩, _, rfl⟩ := hb₂
      exact diff_top_slots_disjoint hne hcl₁ hcl₂ i j
  · -- Cell records vs top records
    intro b₁ hb₁ b₂ hb₂ i j
    rw [List.mem_flatMap] at hb₁ hb₂
    obtain ⟨c₁, _, hb₁'⟩ := hb₁; rw [List.mem_flatMap] at hb₁'
    obtain ⟨r₁, _, hb₁''⟩ := hb₁'; rw [List.mem_map] at hb₁''
    obtain ⟨⟨cl₁, hcl₁⟩, _, rfl⟩ := hb₁''
    obtain ⟨c₂, _, hb₂'⟩ := hb₂; rw [List.mem_map] at hb₂'
    obtain ⟨⟨cl₂, hcl₂⟩, _, rfl⟩ := hb₂'
    exact cell_top_slots_disjoint c₁ r₁ hcl₁ c₂ hcl₂ i j

/-- Local `G-O` `PermBlock` for a `GlobalClauseRec`. -/
@[expose]
def GlobalClauseRec.toGoPermBlock {G : PlanarGrid} (r : GlobalClauseRec G) :
    PermBlock (GridSlot G) :=
  match r with
  | .cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let sb := (GlobalClauseRec.cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl).toSlotBlock
    { size := 4, slots := sb.slots, slots_inj := sb.slots_inj,
      perm := goPerm2 (decide (l₁ % 2 = 0)) (decide (l₂ % 2 = 0)) }
  | .cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let sb :=
      (GlobalClauseRec.cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl).toSlotBlock
    { size := 6, slots := sb.slots, slots_inj := sb.slots_inj,
      perm := goPerm3 (decide (l₁ % 2 = 0)) (decide (l₂ % 2 = 0)) (decide (l₃ % 2 = 0)) }
  | .top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let sb := (GlobalClauseRec.top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl).toSlotBlock
    { size := 4, slots := sb.slots, slots_inj := sb.slots_inj,
      perm := goPerm2 (decide (l₁ % 2 = 0)) (decide (l₂ % 2 = 0)) }
  | .top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let sb := (GlobalClauseRec.top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl).toSlotBlock
    { size := 6, slots := sb.slots, slots_inj := sb.slots_inj,
      perm := goPerm3 (decide (l₁ % 2 = 0)) (decide (l₂ % 2 = 0)) (decide (l₃ % 2 = 0)) }

private noncomputable def satPerm2 {a1 a2 : ArmWindow} {oranges : Fin 4 → ℕ × ℕ}
    {perms : Bool → Bool → List ℕ} (hc2 : checkClause2 a1 a2 oranges perms = true)
    (v1 v2 : Bool)
    (hev : ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2)) = true) :
    Equiv.Perm (Fin 4) :=
  Classical.choose ((checkClause2_sound hc2).2.2 v1 v2 hev)

private lemma satPerm2_spec {a1 a2 : ArmWindow} {oranges : Fin 4 → ℕ × ℕ}
    {perms : Bool → Bool → List ℕ} (hc2 : checkClause2 a1 a2 oranges perms = true)
    (v1 v2 : Bool)
    (hev : ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2)) = true)
    (i : Fin 4) :
    nClose (fin4Slot (if v1 then a1.g1T else a1.g1F) (if v1 then a1.g2T else a1.g2F)
        (if v2 then a2.g1T else a2.g1F) (if v2 then a2.g2T else a2.g2F) i)
      (oranges (satPerm2 hc2 v1 v2 hev i)) = true ∧
    nClose (fin4Slot a1.b1 a1.b2 a2.b1 a2.b2 i)
      (oranges (satPerm2 hc2 v1 v2 hev i)) = true := by
  have h := Classical.choose_spec ((checkClause2_sound hc2).2.2 v1 v2 hev) i
  fin_cases i <;> exact h

private noncomputable def satPerm3 {a1 a2 a3 : ArmWindow} {oranges : Fin 6 → ℕ × ℕ}
    {perms : Bool → Bool → Bool → List ℕ} (hc3 : checkClause3 a1 a2 a3 oranges perms = true)
    (v1 v2 v3 : Bool)
    (hev : ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2) ||
      (if a3.pos then v3 else !v3)) = true) :
    Equiv.Perm (Fin 6) :=
  Classical.choose ((checkClause3_sound hc3).2.2 v1 v2 v3 hev)

private lemma satPerm3_spec {a1 a2 a3 : ArmWindow} {oranges : Fin 6 → ℕ × ℕ}
    {perms : Bool → Bool → Bool → List ℕ} (hc3 : checkClause3 a1 a2 a3 oranges perms = true)
    (v1 v2 v3 : Bool)
    (hev : ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2) ||
      (if a3.pos then v3 else !v3)) = true)
    (i : Fin 6) :
    nClose (fin6Slot (if v1 then a1.g1T else a1.g1F) (if v1 then a1.g2T else a1.g2F)
        (if v2 then a2.g1T else a2.g1F) (if v2 then a2.g2T else a2.g2F)
        (if v3 then a3.g1T else a3.g1F) (if v3 then a3.g2T else a3.g2F) i)
      (oranges (satPerm3 hc3 v1 v2 v3 hev i)) = true ∧
    nClose (fin6Slot a1.b1 a1.b2 a2.b1 a2.b2 a3.b1 a3.b2 i)
      (oranges (satPerm3 hc3 v1 v2 v3 hev i)) = true := by
  have h := Classical.choose_spec ((checkClause3_sound hc3).2.2 v1 v2 v3 hev) i
  fin_cases i <;> exact h

/-- Local 3-way SAT `PermBlock` for a `GlobalClauseRec` under assignment `α`. -/
noncomputable def GlobalClauseRec.toSatPermBlock {G : PlanarGrid} (α : GridVar G → Bool)
    (r : GlobalClauseRec G) : PermBlock (GridSlot G) :=
  match r with
  | .cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let r0 : GlobalClauseRec G := .cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl
    let sb := r0.toSlotBlock
    let _ := Classical.propDecidable (r0.toGadget.eval α = true)
    { size := 4, slots := sb.slots, slots_inj := sb.slots_inj,
      perm :=
        if hsat : r0.toGadget.eval α = true then
          let hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
          have hc2 : checkClause2 (extractArmWindow (cellEnv (G.cell col row) s₁) l₁)
              (extractArmWindow (cellEnv (G.cell col row) s₂) l₂) oranges perms = true :=
            (checkLocalClause_two_sound hv).2.2.2.1
          have hev : ((if (extractArmWindow (cellEnv (G.cell col row) s₁) l₁).pos
              then α (cellSlotVar G col row s₁) else !α (cellSlotVar G col row s₁)) ||
              (if (extractArmWindow (cellEnv (G.cell col row) s₂) l₂).pos
              then α (cellSlotVar G col row s₂) else !α (cellSlotVar G col row s₂))) = true := by
            simpa [r0, GlobalClauseRec.toGadget, GadgetClause.eval_two, ArmPort.eval_eq,
              mkArmPort, extractArmWindow_pos] using hsat
          satPerm2 hc2 (α (cellSlotVar G col row s₁)) (α (cellSlotVar G col row s₂)) hev
        else Equiv.refl _ }
  | .cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let r0 : GlobalClauseRec G := .cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl
    let sb := r0.toSlotBlock
    let _ := Classical.propDecidable (r0.toGadget.eval α = true)
    { size := 6, slots := sb.slots, slots_inj := sb.slots_inj,
      perm :=
        if hsat : r0.toGadget.eval α = true then
          let hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
          have hc3 : checkClause3 (extractArmWindow (cellEnv (G.cell col row) s₁) l₁)
              (extractArmWindow (cellEnv (G.cell col row) s₂) l₂)
              (extractArmWindow (cellEnv (G.cell col row) s₃) l₃) oranges perms = true :=
            (checkLocalClause_three_sound hv).2.2.2.2.1
          have hev : ((if (extractArmWindow (cellEnv (G.cell col row) s₁) l₁).pos
              then α (cellSlotVar G col row s₁) else !α (cellSlotVar G col row s₁)) ||
              (if (extractArmWindow (cellEnv (G.cell col row) s₂) l₂).pos
              then α (cellSlotVar G col row s₂) else !α (cellSlotVar G col row s₂)) ||
              (if (extractArmWindow (cellEnv (G.cell col row) s₃) l₃).pos
              then α (cellSlotVar G col row s₃) else !α (cellSlotVar G col row s₃))) = true := by
            simpa [r0, GlobalClauseRec.toGadget, GadgetClause.eval_three, ArmPort.eval_eq,
              mkArmPort, extractArmWindow_pos] using hsat
          satPerm3 hc3 (α (cellSlotVar G col row s₁)) (α (cellSlotVar G col row s₂))
            (α (cellSlotVar G col row s₃)) hev
        else Equiv.refl _ }
  | .top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl =>
    let r0 : GlobalClauseRec G := .top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl
    let sb := r0.toSlotBlock
    let _ := Classical.propDecidable (r0.toGadget.eval α = true)
    { size := 4, slots := sb.slots, slots_inj := sb.slots_inj,
      perm :=
        if hsat : r0.toGadget.eval α = true then
          let hv := List.all_eq_true.mp topClauses_valid _ hcl
          have hc2 : checkClause2 (extractArmWindow (topEnv s₁) l₁)
              (extractArmWindow (topEnv s₂) l₂) oranges perms = true :=
            (checkLocalClause_two_sound hv).2.2.2.1
          have hev : ((if (extractArmWindow (topEnv s₁) l₁).pos
              then α (topSlotVar G c s₁) else !α (topSlotVar G c s₁)) ||
              (if (extractArmWindow (topEnv s₂) l₂).pos
              then α (topSlotVar G c s₂) else !α (topSlotVar G c s₂))) = true := by
            simpa [r0, GlobalClauseRec.toGadget, GadgetClause.eval_two, ArmPort.eval_eq,
              mkArmPort, extractArmWindow_pos] using hsat
          satPerm2 hc2 (α (topSlotVar G c s₁)) (α (topSlotVar G c s₂)) hev
        else Equiv.refl _ }
  | .top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl =>
    let r0 : GlobalClauseRec G := .top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl
    let sb := r0.toSlotBlock
    let _ := Classical.propDecidable (r0.toGadget.eval α = true)
    { size := 6, slots := sb.slots, slots_inj := sb.slots_inj,
      perm :=
        if hsat : r0.toGadget.eval α = true then
          let hv := List.all_eq_true.mp topClauses_valid _ hcl
          have hc3 : checkClause3 (extractArmWindow (topEnv s₁) l₁)
              (extractArmWindow (topEnv s₂) l₂) (extractArmWindow (topEnv s₃) l₃)
              oranges perms = true :=
            (checkLocalClause_three_sound hv).2.2.2.2.1
          have hev : ((if (extractArmWindow (topEnv s₁) l₁).pos
              then α (topSlotVar G c s₁) else !α (topSlotVar G c s₁)) ||
              (if (extractArmWindow (topEnv s₂) l₂).pos
              then α (topSlotVar G c s₂) else !α (topSlotVar G c s₂)) ||
              (if (extractArmWindow (topEnv s₃) l₃).pos
              then α (topSlotVar G c s₃) else !α (topSlotVar G c s₃))) = true := by
            simpa [r0, GlobalClauseRec.toGadget, GadgetClause.eval_three, ArmPort.eval_eq,
              mkArmPort, extractArmWindow_pos] using hsat
          satPerm3 hc3 (α (topSlotVar G c s₁)) (α (topSlotVar G c s₂))
            (α (topSlotVar G c s₃)) hev
        else Equiv.refl _ }

/-- Global orange store map of `planarGridCycleSystem G`: equals `gridVarBlue` outside all clause
blocks and the shifted local clause orange squares on every marked block slot. -/
@[expose]
def planarGridOrangeMap (G : PlanarGrid) : GridSlot G → ℤ × ℤ :=
  overrideBlocks (fun x ↦ gridVarBlue G x.1 x.2)
    ((allGlobalClauses G).map GlobalClauseRec.toSlotBlock)

/-- Every cell clause record belongs to `allGlobalClauses G`. -/
theorem mem_cell_globalClauses (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (cl : LocalClauseData CellSlot)
    (hcl : cl ∈ cellClauses (G.cell col row)) :
    GlobalClauseRec.cell col row cl hcl ∈ allGlobalClauses G := by
  dsimp only [allGlobalClauses]
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨col, List.mem_finRange col,
    List.mem_flatMap.mpr ⟨row, List.mem_finRange row, ?_⟩⟩
  exact List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩

/-- Every top clause record belongs to `allGlobalClauses G`. -/
theorem mem_top_globalClauses (G : PlanarGrid) (c : Fin G.numClauses)
    (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses) :
    GlobalClauseRec.top c cl hcl ∈ allGlobalClauses G := by
  dsimp only [allGlobalClauses]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
  exact List.mem_map.mpr ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩

/-- Local slot-value bridge for `cell`: connects `gridVarGreen`/`gridVarBlue` at a clause's marked
slots with the `extractArmWindow` points shifted by `(3200 * col, 4000 * row)`. -/
theorem cellArm_green_blue_eq (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (s : CellSlot) (l : ℕ)
    (hl : l < ((cellEnv (G.cell col row) s).map LoopPiece.len).sum) :
    let v := cellSlotVar G col row s
    let w := extractArmWindow (cellEnv (G.cell col row) s) l
    let p := armSlots v l
    let dx := 3200 * col.1
    let dy := 4000 * row.1
    gridVarPtNat G v (2 * p.1.2.1 + 1) = (w.b1.1 + dx, w.b1.2 + dy) ∧
    gridVarPtNat G v (2 * p.2.2.1 + 1) = (w.b2.1 + dx, w.b2.2 + dy) ∧
    gridVarPtNat G v (2 * p.1.2.1) = (w.g1T.1 + dx, w.g1T.2 + dy) ∧
    gridVarPtNat G v (2 * p.2.2.1) = (w.g2T.1 + dx, w.g2T.2 + dy) ∧
    gridVarPtNat G v (2 * (nextMod (by have := gridVarLen_ge G p.1.1; omega) p.1.2).1) =
      (w.g1F.1 + dx, w.g1F.2 + dy) ∧
    gridVarPtNat G v (2 * (nextMod (by have := gridVarLen_ge G p.2.1; omega) p.2.2).1) =
      (w.g2F.1 + dx, w.g2F.2 + dy) := by
  have hsum := cellEnv_sum_len (G.cell col row) s
  have hL : gridVarLen G (cellSlotVar G col row s) =
      templateHalfLen (cellSlotTemplate (G.cell col row) s) := by
    rw [gridVarLen_cellSlotVar]
  have hL2 := gridVarLen_ge G (cellSlotVar G col row s)
  have hm1 : armMark1 l < gridVarLen G (cellSlotVar G col row s) := armMark1_lt (by omega)
  have hm2 : armMark2 (gridVarLen G (cellSlotVar G col row s)) l <
      gridVarLen G (cellSlotVar G col row s) := armMark2_lt (by omega)
  have h1 := mkFinLen_val hm1
  have h2 := mkFinLen_val hm2
  have hdiv : ((cellEnv (G.cell col row) s).map LoopPiece.len).sum / 2 =
      gridVarLen G (cellSlotVar G col row s) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [armSlots, extractArmWindow_b1, extractArmWindow_g1T, h1, hdiv] using
      cellSlotVar_ptNat G col row s (idx := 2 * armMark1 l + 1) (by omega)
  · simpa [armSlots, extractArmWindow_b2, extractArmWindow_g2T, h2, hdiv] using
      cellSlotVar_ptNat G col row s (idx := 2 * armMark2 (gridVarLen G _) l + 1) (by omega)
  · simpa [armSlots, extractArmWindow_b1, extractArmWindow_g1T, h1, hdiv] using
      cellSlotVar_ptNat G col row s (idx := 2 * armMark1 l) (by omega)
  · simpa [armSlots, extractArmWindow_b2, extractArmWindow_g2T, h2, hdiv] using
      cellSlotVar_ptNat G col row s (idx := 2 * armMark2 (gridVarLen G _) l) (by omega)
  · have hlt : 2 * ((armMark1 l + 1) % gridVarLen G (cellSlotVar G col row s)) <
        2 * templateHalfLen (cellSlotTemplate (G.cell col row) s) := by
      have := Nat.mod_lt (armMark1 l + 1) (by omega : 0 < gridVarLen G (cellSlotVar G col row s))
      omega
    rw [nextMod_val]
    simpa [armSlots, extractArmWindow_g1F, h1, hdiv] using
      cellSlotVar_ptNat G col row s hlt
  · have hlt : 2 * ((armMark2 (gridVarLen G (cellSlotVar G col row s)) l + 1) %
        gridVarLen G (cellSlotVar G col row s)) <
        2 * templateHalfLen (cellSlotTemplate (G.cell col row) s) := by
      have := Nat.mod_lt (armMark2 (gridVarLen G (cellSlotVar G col row s)) l + 1)
        (by omega : 0 < gridVarLen G (cellSlotVar G col row s))
      omega
    rw [nextMod_val]
    simpa [armSlots, extractArmWindow_g2F, h2, hdiv] using
      cellSlotVar_ptNat G col row s hlt

/-- Local slot-value bridge for `top`: connects `gridVarGreen`/`gridVarBlue` with `extractArmWindow`
shifted by `(9600 * c, 4000 * G.numRows)`. -/
theorem topArm_green_blue_eq (G : PlanarGrid) (c : Fin G.numClauses) (s : TopSlot) (l : ℕ)
    (hl : l < ((topEnv s).map LoopPiece.len).sum) :
    let v := topSlotVar G c s
    let w := extractArmWindow (topEnv s) l
    let p := armSlots v l
    let dx := 9600 * c.1
    let dy := 4000 * G.numRows
    gridVarPtNat G v (2 * p.1.2.1 + 1) = (w.b1.1 + dx, w.b1.2 + dy) ∧
    gridVarPtNat G v (2 * p.2.2.1 + 1) = (w.b2.1 + dx, w.b2.2 + dy) ∧
    gridVarPtNat G v (2 * p.1.2.1) = (w.g1T.1 + dx, w.g1T.2 + dy) ∧
    gridVarPtNat G v (2 * p.2.2.1) = (w.g2T.1 + dx, w.g2T.2 + dy) ∧
    gridVarPtNat G v (2 * (nextMod (by have := gridVarLen_ge G p.1.1; omega) p.1.2).1) =
      (w.g1F.1 + dx, w.g1F.2 + dy) ∧
    gridVarPtNat G v (2 * (nextMod (by have := gridVarLen_ge G p.2.1; omega) p.2.2).1) =
      (w.g2F.1 + dx, w.g2F.2 + dy) := by
  have hsum := topEnv_sum_len s
  have hL : gridVarLen G (topSlotVar G c s) = templateHalfLen (topSlotTemplate s) := by
    rw [gridVarLen_topSlotVar]
  have hL2 := gridVarLen_ge G (topSlotVar G c s)
  have hm1 : armMark1 l < gridVarLen G (topSlotVar G c s) := armMark1_lt (by omega)
  have hm2 : armMark2 (gridVarLen G (topSlotVar G c s)) l <
      gridVarLen G (topSlotVar G c s) := armMark2_lt (by omega)
  have h1 := mkFinLen_val hm1
  have h2 := mkFinLen_val hm2
  have hdiv : ((topEnv s).map LoopPiece.len).sum / 2 = gridVarLen G (topSlotVar G c s) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [armSlots, extractArmWindow_b1, extractArmWindow_g1T, h1, hdiv] using
      topSlotVar_ptNat G c s (idx := 2 * armMark1 l + 1) (by omega)
  · simpa [armSlots, extractArmWindow_b2, extractArmWindow_g2T, h2, hdiv] using
      topSlotVar_ptNat G c s (idx := 2 * armMark2 (gridVarLen G _) l + 1) (by omega)
  · simpa [armSlots, extractArmWindow_b1, extractArmWindow_g1T, h1, hdiv] using
      topSlotVar_ptNat G c s (idx := 2 * armMark1 l) (by omega)
  · simpa [armSlots, extractArmWindow_b2, extractArmWindow_g2T, h2, hdiv] using
      topSlotVar_ptNat G c s (idx := 2 * armMark2 (gridVarLen G _) l) (by omega)
  · have hlt : 2 * ((armMark1 l + 1) % gridVarLen G (topSlotVar G c s)) <
        2 * templateHalfLen (topSlotTemplate s) := by
      have := Nat.mod_lt (armMark1 l + 1) (by omega : 0 < gridVarLen G (topSlotVar G c s))
      omega
    rw [nextMod_val]
    simpa [armSlots, extractArmWindow_g1F, h1, hdiv] using topSlotVar_ptNat G c s hlt
  · have hlt : 2 * ((armMark2 (gridVarLen G (topSlotVar G c s)) l + 1) %
        gridVarLen G (topSlotVar G c s)) < 2 * templateHalfLen (topSlotTemplate s) := by
      have := Nat.mod_lt (armMark2 (gridVarLen G (topSlotVar G c s)) l + 1)
        (by omega : 0 < gridVarLen G (topSlotVar G c s))
      omega
    rw [nextMod_val]
    simpa [armSlots, extractArmWindow_g2F, h2, hdiv] using topSlotVar_ptNat G c s hlt

end GlobalClauses

section HardnessClausesAPI

/-- `planarGridOrangeMap` evaluates to `r.toSlotBlock.vals i` on every slot of every global clause
record `r ∈ allGlobalClauses G`. -/
theorem planarGridOrangeMap_apply_mem (G : PlanarGrid) {r : GlobalClauseRec G}
    (hr : r ∈ allGlobalClauses G) (i : Fin r.toSlotBlock.size) :
    planarGridOrangeMap G (r.toSlotBlock.slots i) = r.toSlotBlock.vals i :=
  overrideBlocks_apply_mem _ (List.pairwise_map.mpr (allGlobalClauses_pairwise_disjoint G))
    r.toSlotBlock (List.mem_map.mpr ⟨r, hr, rfl⟩) i

/-- `planarGridOrangeMap` evaluates to `gridVarBlue` outside all clause slot blocks. -/
theorem planarGridOrangeMap_apply_not_mem (G : PlanarGrid) {x : GridSlot G}
    (hnot : ∀ r ∈ allGlobalClauses G, ∀ i : Fin r.toSlotBlock.size, r.toSlotBlock.slots i ≠ x) :
    planarGridOrangeMap G x = gridVarBlue G x.1 x.2 :=
  overrideBlocks_apply_not_mem _ fun b hb i ↦ by
    rw [List.mem_map] at hb; obtain ⟨r, hr, rfl⟩ := hb; exact hnot r hr i

/-- Link `toGadget.eval` for a cell clause to `evalLocalClause`. -/
theorem GlobalClauseRec.cell_toGadget_eval_eq (G : PlanarGrid) (α : GridVar G → Bool)
    (col : Fin (3 * G.numClauses)) (row : Fin G.numRows)
    (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row)) :
    (GlobalClauseRec.cell col row cl hcl).toGadget.eval α =
      evalLocalClause (fun s ↦ α (cellSlotVar G col row s)) cl := by
  cases cl <;> rfl

/-- Link `toGadget.eval` for a top clause to `evalLocalClause`. -/
theorem GlobalClauseRec.top_toGadget_eval_eq (G : PlanarGrid) (α : GridVar G → Bool)
    (c : Fin G.numClauses) (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses) :
    (GlobalClauseRec.top c cl hcl).toGadget.eval α =
      evalLocalClause (fun s ↦ α (topSlotVar G c s)) cl := by
  cases cl <;> rfl

private lemma armSlots_fst_fst {G : PlanarGrid} (v : GridVar G) (l : ℕ) :
    (armSlots v l).1.1 = v := rfl

private lemma armSlots_snd_fst {G : PlanarGrid} (v : GridVar G) (l : ℕ) :
    (armSlots v l).2.1 = v := rfl

private lemma zLinf_of_nClose_shift {p q o : ℕ × ℕ} {dx dy : ℕ}
    (hp : p = (q.1 + dx, q.2 + dy)) (hcl : nClose q o = true) :
    zLinf ((p.1 : ℤ), (p.2 : ℤ)) (((o.1 + dx : ℕ) : ℤ), ((o.2 + dy : ℕ) : ℤ)) ≤ 40 :=
  (nClose_eq_true_iff p (o.1 + dx, o.2 + dy)).mp (by rw [hp, nClose_shift]; exact hcl)

private lemma cell_two_clause_sound {G : PlanarGrid} {col : Fin (3 * G.numClauses)}
    {row : Fin G.numRows} {s₁ s₂ : CellSlot} {l₁ l₂ : ℕ} {oranges : Fin 4 → ℕ × ℕ}
    {perms : Bool → Bool → List ℕ}
    (hcl : LocalClauseData.two s₁ l₁ s₂ l₂ oranges perms ∈ cellClauses (G.cell col row)) :
    let env := cellEnv (G.cell col row)
    l₁ < ((env s₁).map LoopPiece.len).sum ∧ l₂ < ((env s₂).map LoopPiece.len).sum ∧
    checkClause2 (extractArmWindow (env s₁) l₁) (extractArmWindow (env s₂) l₂)
      oranges perms = true := by
  obtain ⟨_, hl1, hl2, hc2, _⟩ :=
    checkLocalClause_two_sound (List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl)
  exact ⟨hl1, hl2, hc2⟩

/-- Direct `B-O` validity of any slot inside a `GlobalClauseRec` block. -/
theorem GlobalClauseRec.bo_slot_valid {G : PlanarGrid} (r : GlobalClauseRec G)
    (i : Fin r.toSlotBlock.size) :
    zLinf (gridVarBlue G (r.toSlotBlock.slots i).1 (r.toSlotBlock.slots i).2)
      (r.toSlotBlock.vals i) ≤ 40 := by
  cases r with
  | cell col row cl hcl =>
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨hl1, hl2, hc2⟩ := cell_two_clause_sound hcl
      have hbo := (checkClause2_sound hc2).1 i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst]
      · exact zLinf_of_nClose_shift ha1.1 hbo
      · exact zLinf_of_nClose_shift ha1.2.1 hbo
      · exact zLinf_of_nClose_shift ha2.1 hbo
      · exact zLinf_of_nClose_shift ha2.2.1 hbo
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      have hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hbo := (checkClause3_sound hc3).1 i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      have ha3 := cellArm_green_blue_eq G col row s₃ l₃ hl3
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst]
      · exact zLinf_of_nClose_shift ha1.1 hbo
      · exact zLinf_of_nClose_shift ha1.2.1 hbo
      · exact zLinf_of_nClose_shift ha2.1 hbo
      · exact zLinf_of_nClose_shift ha2.2.1 hbo
      · exact zLinf_of_nClose_shift ha3.1 hbo
      · exact zLinf_of_nClose_shift ha3.2.1 hbo
  | top c cl hcl =>
    have hv := List.all_eq_true.mp topClauses_valid cl hcl
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨_, hl1, hl2, hc2, _⟩ := checkLocalClause_two_sound hv
      have hbo := (checkClause2_sound hc2).1 i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst]
      · exact zLinf_of_nClose_shift ha1.1 hbo
      · exact zLinf_of_nClose_shift ha1.2.1 hbo
      · exact zLinf_of_nClose_shift ha2.1 hbo
      · exact zLinf_of_nClose_shift ha2.2.1 hbo
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hbo := (checkClause3_sound hc3).1 i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      have ha3 := topArm_green_blue_eq G c s₃ l₃ hl3
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst]
      · exact zLinf_of_nClose_shift ha1.1 hbo
      · exact zLinf_of_nClose_shift ha1.2.1 hbo
      · exact zLinf_of_nClose_shift ha2.1 hbo
      · exact zLinf_of_nClose_shift ha2.2.1 hbo
      · exact zLinf_of_nClose_shift ha3.1 hbo
      · exact zLinf_of_nClose_shift ha3.2.1 hbo

/-- Slot-block alignment for `toGoPermBlock`. -/
theorem GlobalClauseRec.toGoPermBlock_slots_eq {G : PlanarGrid} (r : GlobalClauseRec G) :
    ∃ hsz : r.toGoPermBlock.size = r.toSlotBlock.size,
      ∀ i : Fin r.toGoPermBlock.size,
        r.toGoPermBlock.slots i = r.toSlotBlock.slots (Fin.cast hsz i) := by
  cases r with
  | cell _ _ cl _ => cases cl <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | top _ cl _ => cases cl <;> exact ⟨rfl, fun _ ↦ rfl⟩

/-- Direct `G-O` validity of any slot inside a `GlobalClauseRec` block. -/
theorem GlobalClauseRec.go_slot_valid {G : PlanarGrid} (r : GlobalClauseRec G)
    (hr : r ∈ allGlobalClauses G) (i : Fin r.toGoPermBlock.size) :
    zLinf (gridVarGreen G (r.toGoPermBlock.slots i).1 (r.toGoPermBlock.slots i).2)
      (planarGridOrangeMap G (r.toGoPermBlock.slots (r.toGoPermBlock.perm i))) ≤ 40 := by
  obtain ⟨hsz, hslot⟩ := r.toGoPermBlock_slots_eq
  rw [hslot (r.toGoPermBlock.perm i), planarGridOrangeMap_apply_mem G hr]
  simp only [← Equiv.toFun_as_coe]
  cases r with
  | cell col row cl hcl =>
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨hl1, hl2, hc2⟩ := cell_two_clause_sound hcl
      have hgo := (checkClause2_sound hc2).2.1 i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toGoPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
          fin4Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst, Fin.cast_eq_self]
      · exact zLinf_of_nClose_shift ha1.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha1.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      have hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hgo := (checkClause3_sound hc3).2.1 i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      have ha3 := cellArm_green_blue_eq G col row s₃ l₃ hl3
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toGoPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
          fin6Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst, Fin.cast_eq_self]
      · exact zLinf_of_nClose_shift ha1.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha1.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha3.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha3.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
  | top c cl hcl =>
    have hv := List.all_eq_true.mp topClauses_valid cl hcl
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨_, hl1, hl2, hc2, _⟩ := checkLocalClause_two_sound hv
      have hgo := (checkClause2_sound hc2).2.1 i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toGoPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
          fin4Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst, Fin.cast_eq_self]
      · exact zLinf_of_nClose_shift ha1.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha1.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hgo := (checkClause3_sound hc3).2.1 i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      have ha3 := topArm_green_blue_eq G c s₃ l₃ hl3
      fin_cases i <;>
        dsimp only [GlobalClauseRec.toGoPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
          fin6Slot] <;>
        simp only [armSlots_fst_fst, armSlots_snd_fst, Fin.cast_eq_self]
      · exact zLinf_of_nClose_shift ha1.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha1.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha2.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha3.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)
      · exact zLinf_of_nClose_shift ha3.2.2.2.1
          (by simpa [extractArmWindow_pos, ← Equiv.toFun_as_coe] using hgo)

/-- Slot-block alignment for `toSatPermBlock`. -/
theorem GlobalClauseRec.toSatPermBlock_slots_eq {G : PlanarGrid} (α : GridVar G → Bool)
    (r : GlobalClauseRec G) :
    ∃ hsz : (r.toSatPermBlock α).size = r.toSlotBlock.size,
      ∀ i : Fin (r.toSatPermBlock α).size,
        (r.toSatPermBlock α).slots i = r.toSlotBlock.slots (Fin.cast hsz i) := by
  cases r with
  | cell _ _ cl _ => cases cl <;> exact ⟨rfl, fun _ ↦ rfl⟩
  | top _ cl _ => cases cl <;> exact ⟨rfl, fun _ ↦ rfl⟩

private lemma sat_branch {G : PlanarGrid} {v : GridVar G} {rT rF rB : Fin (gridVarLen G v)}
    {o wT wF wB : ℕ × ℕ} {dx dy : ℕ} {val : Bool}
    (hgT : gridVarPtNat G v (2 * rT.1) = (wT.1 + dx, wT.2 + dy))
    (hgF : gridVarPtNat G v (2 * rF.1) = (wF.1 + dx, wF.2 + dy))
    (hb : gridVarPtNat G v (2 * rB.1 + 1) = (wB.1 + dx, wB.2 + dy))
    (hsp : nClose (if val then wT else wF) o = true ∧ nClose wB o = true) :
    zLinf (gridVarGreen G v (if val then rT else rF))
        (((o.1 + dx : ℕ) : ℤ), ((o.2 + dy : ℕ) : ℤ)) ≤ 40 ∧
    zLinf (gridVarBlue G v rB) (((o.1 + dx : ℕ) : ℤ), ((o.2 + dy : ℕ) : ℤ)) ≤ 40 := by
  refine ⟨?_, zLinf_of_nClose_shift hb hsp.2⟩
  cases val <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢
  · exact zLinf_of_nClose_shift hgF hsp.1
  · exact zLinf_of_nClose_shift hgT hsp.1

/-- Direct 3-way SAT validity of any slot inside a satisfied `GlobalClauseRec` block. -/
theorem GlobalClauseRec.sat_slot_valid {G : PlanarGrid} (α : GridVar G → Bool)
    (r : GlobalClauseRec G) (hr : r ∈ allGlobalClauses G) (hsat : r.toGadget.eval α = true)
    (i : Fin (r.toSatPermBlock α).size) :
    let x := (r.toSatPermBlock α).slots i
    let gIdx : Fin (gridVarLen G x.1) :=
      if α x.1 then x.2 else nextMod (by have := gridVarLen_ge G x.1; omega) x.2
    zLinf (gridVarGreen G x.1 gIdx)
      (planarGridOrangeMap G ((r.toSatPermBlock α).slots ((r.toSatPermBlock α).perm i))) ≤ 40 ∧
    zLinf (gridVarBlue G x.1 x.2)
      (planarGridOrangeMap G ((r.toSatPermBlock α).slots ((r.toSatPermBlock α).perm i))) ≤ 40 := by
  obtain ⟨hsz, hslot⟩ := r.toSatPermBlock_slots_eq α
  dsimp only
  rw [hslot ((r.toSatPermBlock α).perm i), planarGridOrangeMap_apply_mem G hr]
  simp only [← Equiv.toFun_as_coe]
  cases r with
  | cell col row cl hcl =>
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨hl1, hl2, hc2⟩ := cell_two_clause_sound hcl
      have hev : ((if (extractArmWindow (cellEnv (G.cell col row) s₁) l₁).pos
          then α (cellSlotVar G col row s₁) else !α (cellSlotVar G col row s₁)) ||
          (if (extractArmWindow (cellEnv (G.cell col row) s₂) l₂).pos
          then α (cellSlotVar G col row s₂) else !α (cellSlotVar G col row s₂))) = true := by
        simpa [GlobalClauseRec.toGadget, GadgetClause.eval_two, ArmPort.eval_eq, mkArmPort,
          extractArmWindow_pos] using hsat
      have hsp := satPerm2_spec hc2 (α (cellSlotVar G col row s₁))
        (α (cellSlotVar G col row s₂)) hev i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      fin_cases i <;>
        (dsimp only [GlobalClauseRec.toSatPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
           fin4Slot] at hsp ⊢
         simp only [hsat, ↓reduceDIte, armSlots_fst_fst, armSlots_snd_fst,
           Fin.cast_eq_self, ← Equiv.toFun_as_coe] at hsp ⊢)
      · exact sat_branch ha1.2.2.1 ha1.2.2.2.2.1 ha1.1 hsp
      · exact sat_branch ha1.2.2.2.1 ha1.2.2.2.2.2 ha1.2.1 hsp
      · exact sat_branch ha2.2.2.1 ha2.2.2.2.2.1 ha2.1 hsp
      · exact sat_branch ha2.2.2.2.1 ha2.2.2.2.2.2 ha2.2.1 hsp
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      have hv := List.all_eq_true.mp (cellClauses_valid (G.cell col row)) _ hcl
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hev : ((if (extractArmWindow (cellEnv (G.cell col row) s₁) l₁).pos
          then α (cellSlotVar G col row s₁) else !α (cellSlotVar G col row s₁)) ||
          (if (extractArmWindow (cellEnv (G.cell col row) s₂) l₂).pos
          then α (cellSlotVar G col row s₂) else !α (cellSlotVar G col row s₂)) ||
          (if (extractArmWindow (cellEnv (G.cell col row) s₃) l₃).pos
          then α (cellSlotVar G col row s₃) else !α (cellSlotVar G col row s₃))) = true := by
        simpa [GlobalClauseRec.toGadget, GadgetClause.eval_three, ArmPort.eval_eq, mkArmPort,
          extractArmWindow_pos] using hsat
      have hsp := satPerm3_spec hc3 (α (cellSlotVar G col row s₁))
        (α (cellSlotVar G col row s₂)) (α (cellSlotVar G col row s₃)) hev i
      have ha1 := cellArm_green_blue_eq G col row s₁ l₁ hl1
      have ha2 := cellArm_green_blue_eq G col row s₂ l₂ hl2
      have ha3 := cellArm_green_blue_eq G col row s₃ l₃ hl3
      fin_cases i <;>
        (dsimp only [GlobalClauseRec.toSatPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
           fin6Slot] at hsp ⊢
         simp only [hsat, ↓reduceDIte, armSlots_fst_fst, armSlots_snd_fst,
           Fin.cast_eq_self, ← Equiv.toFun_as_coe] at hsp ⊢)
      · exact sat_branch ha1.2.2.1 ha1.2.2.2.2.1 ha1.1 hsp
      · exact sat_branch ha1.2.2.2.1 ha1.2.2.2.2.2 ha1.2.1 hsp
      · exact sat_branch ha2.2.2.1 ha2.2.2.2.2.1 ha2.1 hsp
      · exact sat_branch ha2.2.2.2.1 ha2.2.2.2.2.2 ha2.2.1 hsp
      · exact sat_branch ha3.2.2.1 ha3.2.2.2.2.1 ha3.1 hsp
      · exact sat_branch ha3.2.2.2.1 ha3.2.2.2.2.2 ha3.2.1 hsp
  | top c cl hcl =>
    have hv := List.all_eq_true.mp topClauses_valid cl hcl
    cases cl with
    | two s₁ l₁ s₂ l₂ oranges perms =>
      change Fin 4 at i
      obtain ⟨_, hl1, hl2, hc2, _⟩ := checkLocalClause_two_sound hv
      have hev : ((if (extractArmWindow (topEnv s₁) l₁).pos
          then α (topSlotVar G c s₁) else !α (topSlotVar G c s₁)) ||
          (if (extractArmWindow (topEnv s₂) l₂).pos
          then α (topSlotVar G c s₂) else !α (topSlotVar G c s₂))) = true := by
        simpa [GlobalClauseRec.toGadget, GadgetClause.eval_two, ArmPort.eval_eq, mkArmPort,
          extractArmWindow_pos] using hsat
      have hsp := satPerm2_spec hc2 (α (topSlotVar G c s₁)) (α (topSlotVar G c s₂)) hev i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      fin_cases i <;>
        (dsimp only [GlobalClauseRec.toSatPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
           fin4Slot] at hsp ⊢
         simp only [hsat, ↓reduceDIte, armSlots_fst_fst, armSlots_snd_fst,
           Fin.cast_eq_self, ← Equiv.toFun_as_coe] at hsp ⊢)
      · exact sat_branch ha1.2.2.1 ha1.2.2.2.2.1 ha1.1 hsp
      · exact sat_branch ha1.2.2.2.1 ha1.2.2.2.2.2 ha1.2.1 hsp
      · exact sat_branch ha2.2.2.1 ha2.2.2.2.2.1 ha2.1 hsp
      · exact sat_branch ha2.2.2.2.1 ha2.2.2.2.2.2 ha2.2.1 hsp
    | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
      change Fin 6 at i
      obtain ⟨_, hl1, hl2, hl3, hc3, _⟩ := checkLocalClause_three_sound hv
      have hev : ((if (extractArmWindow (topEnv s₁) l₁).pos
          then α (topSlotVar G c s₁) else !α (topSlotVar G c s₁)) ||
          (if (extractArmWindow (topEnv s₂) l₂).pos
          then α (topSlotVar G c s₂) else !α (topSlotVar G c s₂)) ||
          (if (extractArmWindow (topEnv s₃) l₃).pos
          then α (topSlotVar G c s₃) else !α (topSlotVar G c s₃))) = true := by
        simpa [GlobalClauseRec.toGadget, GadgetClause.eval_three, ArmPort.eval_eq, mkArmPort,
          extractArmWindow_pos] using hsat
      have hsp := satPerm3_spec hc3 (α (topSlotVar G c s₁)) (α (topSlotVar G c s₂))
        (α (topSlotVar G c s₃)) hev i
      have ha1 := topArm_green_blue_eq G c s₁ l₁ hl1
      have ha2 := topArm_green_blue_eq G c s₂ l₂ hl2
      have ha3 := topArm_green_blue_eq G c s₃ l₃ hl3
      fin_cases i <;>
        (dsimp only [GlobalClauseRec.toSatPermBlock, GlobalClauseRec.toSlotBlock, localToSlotBlock,
           fin6Slot] at hsp ⊢
         simp only [hsat, ↓reduceDIte, armSlots_fst_fst, armSlots_snd_fst,
           Fin.cast_eq_self, ← Equiv.toFun_as_coe] at hsp ⊢)
      · exact sat_branch ha1.2.2.1 ha1.2.2.2.2.1 ha1.1 hsp
      · exact sat_branch ha1.2.2.2.1 ha1.2.2.2.2.2 ha1.2.1 hsp
      · exact sat_branch ha2.2.2.1 ha2.2.2.2.2.1 ha2.1 hsp
      · exact sat_branch ha2.2.2.2.1 ha2.2.2.2.2.2 ha2.2.1 hsp
      · exact sat_branch ha3.2.2.1 ha3.2.2.2.2.1 ha3.1 hsp
      · exact sat_branch ha3.2.2.2.1 ha3.2.2.2.2.2 ha3.2.1 hsp

/-- Slot-0 (`o₁`) value equation for a cell clause record. -/
theorem GlobalClauseRec.cell_o1_val {G : PlanarGrid} (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (cl : LocalClauseData CellSlot) (hcl : cl ∈ cellClauses (G.cell col row))
    (hsz : 0 < (GlobalClauseRec.cell col row cl hcl).toSlotBlock.size) :
    (GlobalClauseRec.cell col row cl hcl).toSlotBlock.vals ⟨0, hsz⟩ =
      let o₁ := match cl with | .two _ _ _ _ os _ => os 0 | .three _ _ _ _ _ _ os _ => os 0
      (((o₁.1 + 3200 * col.1 : ℕ) : ℤ), ((o₁.2 + 4000 * row.1 : ℕ) : ℤ)) := by
  cases cl <;> rfl

/-- Slot-0 (`o₁`) value equation for a top clause record. -/
theorem GlobalClauseRec.top_o1_val {G : PlanarGrid} (c : Fin G.numClauses)
    (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses)
    (hsz : 0 < (GlobalClauseRec.top c cl hcl).toSlotBlock.size) :
    (GlobalClauseRec.top c cl hcl).toSlotBlock.vals ⟨0, hsz⟩ =
      let o₁ := match cl with | .two _ _ _ _ os _ => os 0 | .three _ _ _ _ _ _ os _ => os 0
      (((o₁.1 + 9600 * c.1 : ℕ) : ℤ), ((o₁.2 + 4000 * G.numRows : ℕ) : ℤ)) := by
  cases cl <;> rfl

/-- Direct slot-and-value lookup lemma for a 2-arm or 3-arm cell clause record. -/
theorem GlobalClauseRec.cell_slotBlock_at_mark {G : PlanarGrid} (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (cl : LocalClauseData CellSlot)
    (hcl : cl ∈ cellClauses (G.cell col row)) :
    let sh (p : ℕ × ℕ) : ℤ × ℤ :=
      (((p.1 + 3200 * col.1 : ℕ) : ℤ), ((p.2 + 4000 * row.1 : ℕ) : ℤ))
    let m2 (s : CellSlot) (l : ℕ) : ℕ :=
      armMark2 (templateHalfLen (cellSlotTemplate (G.cell col row) s)) l
    (match cl, hcl with
    | .two s₁ l₁ s₂ l₂ oranges perms, hcl =>
      let sb := (GlobalClauseRec.cell col row (.two s₁ l₁ s₂ l₂ oranges perms) hcl).toSlotBlock
      ∃ hsz : sb.size = 4,
        sb.slots ⟨0, by omega⟩ = ⟨cellSlotVar G col row s₁, mkFinLen G _ (armMark1 l₁)⟩ ∧
        sb.vals ⟨0, by omega⟩ = sh (oranges 0) ∧
        sb.slots ⟨1, by omega⟩ = ⟨cellSlotVar G col row s₁, mkFinLen G _ (m2 s₁ l₁)⟩ ∧
        sb.vals ⟨1, by omega⟩ = sh (oranges 1) ∧
        sb.slots ⟨2, by omega⟩ = ⟨cellSlotVar G col row s₂, mkFinLen G _ (armMark1 l₂)⟩ ∧
        sb.vals ⟨2, by omega⟩ = sh (oranges 2) ∧
        sb.slots ⟨3, by omega⟩ = ⟨cellSlotVar G col row s₂, mkFinLen G _ (m2 s₂ l₂)⟩ ∧
        sb.vals ⟨3, by omega⟩ = sh (oranges 3)
    | .three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms, hcl =>
      let sb :=
        (GlobalClauseRec.cell col row (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl).toSlotBlock
      ∃ hsz : sb.size = 6,
        sb.slots ⟨0, by omega⟩ = ⟨cellSlotVar G col row s₁, mkFinLen G _ (armMark1 l₁)⟩ ∧
        sb.vals ⟨0, by omega⟩ = sh (oranges 0) ∧
        sb.slots ⟨1, by omega⟩ = ⟨cellSlotVar G col row s₁, mkFinLen G _ (m2 s₁ l₁)⟩ ∧
        sb.vals ⟨1, by omega⟩ = sh (oranges 1) ∧
        sb.slots ⟨2, by omega⟩ = ⟨cellSlotVar G col row s₂, mkFinLen G _ (armMark1 l₂)⟩ ∧
        sb.vals ⟨2, by omega⟩ = sh (oranges 2) ∧
        sb.slots ⟨3, by omega⟩ = ⟨cellSlotVar G col row s₂, mkFinLen G _ (m2 s₂ l₂)⟩ ∧
        sb.vals ⟨3, by omega⟩ = sh (oranges 3) ∧
        sb.slots ⟨4, by omega⟩ = ⟨cellSlotVar G col row s₃, mkFinLen G _ (armMark1 l₃)⟩ ∧
        sb.vals ⟨4, by omega⟩ = sh (oranges 4) ∧
        sb.slots ⟨5, by omega⟩ = ⟨cellSlotVar G col row s₃, mkFinLen G _ (m2 s₃ l₃)⟩ ∧
        sb.vals ⟨5, by omega⟩ = sh (oranges 5)) := by
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_cellSlotVar]
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_cellSlotVar]

/-- Direct slot-and-value lookup lemma for a 2-arm or 3-arm top clause record. -/
theorem GlobalClauseRec.top_slotBlock_at_mark {G : PlanarGrid} (c : Fin G.numClauses)
    (cl : LocalClauseData TopSlot) (hcl : cl ∈ topClauses) :
    let sh (p : ℕ × ℕ) : ℤ × ℤ :=
      (((p.1 + 9600 * c.1 : ℕ) : ℤ), ((p.2 + 4000 * G.numRows : ℕ) : ℤ))
    let m2 (s : TopSlot) (l : ℕ) : ℕ := armMark2 (templateHalfLen (topSlotTemplate s)) l
    (match cl, hcl with
    | .two s₁ l₁ s₂ l₂ oranges perms, hcl =>
      let sb := (GlobalClauseRec.top c (.two s₁ l₁ s₂ l₂ oranges perms) hcl).toSlotBlock
      ∃ hsz : sb.size = 4,
        sb.slots ⟨0, by omega⟩ = ⟨topSlotVar G c s₁, mkFinLen G _ (armMark1 l₁)⟩ ∧
        sb.vals ⟨0, by omega⟩ = sh (oranges 0) ∧
        sb.slots ⟨1, by omega⟩ = ⟨topSlotVar G c s₁, mkFinLen G _ (m2 s₁ l₁)⟩ ∧
        sb.vals ⟨1, by omega⟩ = sh (oranges 1) ∧
        sb.slots ⟨2, by omega⟩ = ⟨topSlotVar G c s₂, mkFinLen G _ (armMark1 l₂)⟩ ∧
        sb.vals ⟨2, by omega⟩ = sh (oranges 2) ∧
        sb.slots ⟨3, by omega⟩ = ⟨topSlotVar G c s₂, mkFinLen G _ (m2 s₂ l₂)⟩ ∧
        sb.vals ⟨3, by omega⟩ = sh (oranges 3)
    | .three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms, hcl =>
      let sb := (GlobalClauseRec.top c (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) hcl).toSlotBlock
      ∃ hsz : sb.size = 6,
        sb.slots ⟨0, by omega⟩ = ⟨topSlotVar G c s₁, mkFinLen G _ (armMark1 l₁)⟩ ∧
        sb.vals ⟨0, by omega⟩ = sh (oranges 0) ∧
        sb.slots ⟨1, by omega⟩ = ⟨topSlotVar G c s₁, mkFinLen G _ (m2 s₁ l₁)⟩ ∧
        sb.vals ⟨1, by omega⟩ = sh (oranges 1) ∧
        sb.slots ⟨2, by omega⟩ = ⟨topSlotVar G c s₂, mkFinLen G _ (armMark1 l₂)⟩ ∧
        sb.vals ⟨2, by omega⟩ = sh (oranges 2) ∧
        sb.slots ⟨3, by omega⟩ = ⟨topSlotVar G c s₂, mkFinLen G _ (m2 s₂ l₂)⟩ ∧
        sb.vals ⟨3, by omega⟩ = sh (oranges 3) ∧
        sb.slots ⟨4, by omega⟩ = ⟨topSlotVar G c s₃, mkFinLen G _ (armMark1 l₃)⟩ ∧
        sb.vals ⟨4, by omega⟩ = sh (oranges 4) ∧
        sb.slots ⟨5, by omega⟩ = ⟨topSlotVar G c s₃, mkFinLen G _ (m2 s₃ l₃)⟩ ∧
        sb.vals ⟨5, by omega⟩ = sh (oranges 5)) := by
  cases cl with
  | two s₁ l₁ s₂ l₂ oranges perms =>
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin4Slot, armSlots,
        gridVarLen_topSlotVar]
  | three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
      simp [GlobalClauseRec.toSlotBlock, localToSlotBlock, fin6Slot, armSlots,
        gridVarLen_topSlotVar]

/-- Every global clause record produces a nonempty slot block (`size = 4` or `6`). -/
theorem GlobalClauseRec.toSlotBlock_size_pos {G : PlanarGrid} (r : GlobalClauseRec G) :
    0 < r.toSlotBlock.size := by
  cases r with
  | cell _ _ c _ => cases c <;> simp [GlobalClauseRec.toSlotBlock, localToSlotBlock]
  | top _ c _ => cases c <;> simp [GlobalClauseRec.toSlotBlock, localToSlotBlock]

end HardnessClausesAPI

end Papers.arxiv_2503_02715
