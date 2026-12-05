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

public import Papers.arxiv_2503_02715.HardnessTemplates

import Mathlib.Tactic.Basic

/-!
# Grid Tiling and Cross-Cycle Disjointness for Theorem 4.4

Maps every `GridVar G` of a `PlanarGrid` to its translated rectilinear cycle template in
`(ℕ × ℕ, L_∞)` (pitch `(3200, 4000)`), establishing `Fintype (GridVar G)`, global cross-cycle
disjointness (`gridVar_disjoint`), exact green-blue cycle adjacency (`gridVar_gb_adj_iff`), and
strict `o₁` separation outside local cell/top environments (`cellO1_far_outside`,
`topO1_far_outside`).
-/

public section

namespace Papers.arxiv_2503_02715

section GridVarGeometry

/-- Canonical enumeration of all variable cycles in `GridVar G`. -/
@[expose]
def gridVarList (G : PlanarGrid) : List (GridVar G) :=
  let cols := List.finRange (3 * G.numClauses)
  let colsP := List.finRange (3 * G.numClauses + 1)
  let rows := List.finRange G.numRows
  let rowsP := List.finRange (G.numRows + 1)
  let cs := List.finRange G.numClauses
  (colsP.flatMap fun col ↦ rows.map fun row ↦ .h col row) ++
  (cols.flatMap fun col ↦ rowsP.map fun row ↦ .u col row) ++
  (cols.flatMap fun col ↦ rows.map fun row ↦ .a1 col row) ++
  (cols.flatMap fun col ↦ rows.map fun row ↦ .a2 col row) ++
  (cols.flatMap fun col ↦ rows.map fun row ↦ .a3 col row) ++
  (cols.flatMap fun col ↦ rows.map fun row ↦ .a4 col row) ++
  (cols.flatMap fun col ↦ rows.map fun row ↦ .mid col row) ++
  (cs.map .topBLBot) ++ (cs.map .topBLTop) ++ (cs.map .topBM) ++
  (cs.map .topBRBot) ++ (cs.map .topBRTop)

/-- `Fintype` instance for `GridVar G`. -/
instance instFintypeGridVar (G : PlanarGrid) : Fintype (GridVar G) :=
  ⟨(gridVarList G).toFinset, fun v ↦ by
    rw [List.mem_toFinset]
    cases v <;> simp [gridVarList, List.mem_finRange]⟩

/-- Template identifier assigned to each variable cycle `v : GridVar G`. -/
@[expose]
def gridVarTemplate (G : PlanarGrid) : GridVar G → TemplateId
  | .h _ _ => .h
  | .u _ _ => .u
  | .a1 col row => match G.cell col row with | .cross => .a1 | _ => .d1
  | .a2 col row => match G.cell col row with | .cross => .a2 | _ => .d2
  | .a3 col row => match G.cell col row with | .cross => .a3 | _ => .d3
  | .a4 col row => match G.cell col row with | .cross => .a4 | _ => .d4
  | .mid col row =>
    match G.cell col row with | .cross => .uCross | .tapNeg => .uTapNeg | _ => .uTapPos
  | .topBLBot _ => .blBot
  | .topBLTop _ => .blTop
  | .topBM _ => .bm
  | .topBRBot _ => .brBot
  | .topBRTop _ => .brTop

/-- Global translation `(dx, dy)` in `ℕ × ℕ` of each variable cycle `v : GridVar G`. -/
@[expose]
def gridVarShift (G : PlanarGrid) : GridVar G → ℕ × ℕ
  | .h col row => (3200 * col.1, 4000 * row.1)
  | .u col row => (3200 * col.1, 4000 * row.1)
  | .a1 col row => (3200 * col.1, 4000 * row.1)
  | .a2 col row => (3200 * col.1, 4000 * row.1)
  | .a3 col row => (3200 * col.1, 4000 * row.1)
  | .a4 col row => (3200 * col.1, 4000 * row.1)
  | .mid col row => (3200 * col.1, 4000 * row.1)
  | .topBLBot c => (9600 * c.1, 4000 * G.numRows)
  | .topBLTop c => (9600 * c.1, 4000 * G.numRows)
  | .topBM c => (9600 * c.1, 4000 * G.numRows)
  | .topBRBot c => (9600 * c.1, 4000 * G.numRows)
  | .topBRTop c => (9600 * c.1, 4000 * G.numRows)

/-- Half-length (number of green/blue store pairs) of variable cycle `v : GridVar G`. -/
@[expose]
def gridVarLen (G : PlanarGrid) (v : GridVar G) : ℕ :=
  templateHalfLen (gridVarTemplate G v)

/-- Every variable cycle has half-length `≥ 2`. -/
theorem gridVarLen_ge (G : PlanarGrid) (v : GridVar G) : 2 ≤ gridVarLen G v := by
  dsimp only [gridVarLen]
  cases gridVarTemplate G v <;> decide

/-- Shifted point in `ℕ × ℕ` at cycle index `idx < 2 * gridVarLen G v`. -/
@[expose]
def gridVarPtNat (G : PlanarGrid) (v : GridVar G) (idx : ℕ) : ℕ × ℕ :=
  let p := getPtAt (templatePieces (gridVarTemplate G v)) idx
  let sh := gridVarShift G v
  (p.1 + sh.1, p.2 + sh.2)

/-- Green store `r` of variable cycle `v` in `ℤ × ℤ`. -/
@[expose]
def gridVarGreen (G : PlanarGrid) (v : GridVar G) (r : Fin (gridVarLen G v)) : ℤ × ℤ :=
  let p := gridVarPtNat G v (2 * r.1)
  ((p.1 : ℤ), (p.2 : ℤ))

/-- Blue store `r` of variable cycle `v` in `ℤ × ℤ`. -/
@[expose]
def gridVarBlue (G : PlanarGrid) (v : GridVar G) (r : Fin (gridVarLen G v)) : ℤ × ℤ :=
  let p := gridVarPtNat G v (2 * r.1 + 1)
  ((p.1 : ℤ), (p.2 : ℤ))

/-- Global bounding box of variable cycle `v : GridVar G`. -/
@[expose]
def gridVarBBox (G : PlanarGrid) (v : GridVar G) : NBox :=
  let sh := gridVarShift G v
  (templateBBox (gridVarTemplate G v)).shift sh.1 sh.2

/-- Every point `gridVarPtNat G v idx` (`idx < 2 * gridVarLen G v`) lies in `gridVarBBox G v`. -/
theorem gridVarPtNat_mem_bbox (G : PlanarGrid) (v : GridVar G) {idx : ℕ}
    (hidx : idx < 2 * gridVarLen G v) :
    (gridVarBBox G v).contains (gridVarPtNat G v idx) := by
  have hlen : (flattenPieces (templatePieces (gridVarTemplate G v))).length =
      2 * gridVarLen G v := templatePieces_length (gridVarTemplate G v)
  have hi : idx < (flattenPieces (templatePieces (gridVarTemplate G v))).length := by omega
  have hpt : getPtAt (templatePieces (gridVarTemplate G v)) idx =
      (flattenPieces (templatePieces (gridVarTemplate G v)))[idx]'hi :=
    getPtAt_eq_getElem _ idx hi
  have hbox := mem_loopBBox (templatePieces_valid (gridVarTemplate G v)) hi
  rw [templatePieces_bbox, ← hpt] at hbox
  exact NBox.contains_shift hbox (gridVarShift G v).1 (gridVarShift G v).2

/-- Map a local `CellSlot` of cell `(col, row)` to its global `GridVar G`. -/
@[expose]
def cellSlotVar (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    CellSlot → GridVar G
  | .hL => .h ⟨col.1, by omega⟩ row
  | .hR => .h ⟨col.1 + 1, by omega⟩ row
  | .uB => .u col ⟨row.1, by omega⟩
  | .uT => .u col ⟨row.1 + 1, by omega⟩
  | .i1 => .a1 col row
  | .i2 => .a2 col row
  | .i3 => .a3 col row
  | .i4 => .a4 col row
  | .mid => .mid col row

/-- Injectivity of `cellSlotVar G col row`. -/
theorem cellSlotVar_injective (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) : Function.Injective (cellSlotVar G col row) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp only [cellSlotVar] at h <;> try rfl
  all_goals first
    | cases h
    | (have hv := congrArg (fun x : GridVar G ↦ match x with | .h c _ => c.1 | _ => 0) h;
       dsimp only at hv; omega)
    | (have hv := congrArg (fun x : GridVar G ↦ match x with | .u _ r => r.1 | _ => 0) h;
       dsimp only at hv; omega)

/-- Map a local `TopSlot` of top clause `c` to its global `GridVar G`. -/
@[expose]
def topSlotVar (G : PlanarGrid) (c : Fin G.numClauses) : TopSlot → GridVar G
  | .u0 => .u ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
  | .u1 => .u ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
  | .u2 => .u ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩
  | .blBot => .topBLBot c
  | .blTop => .topBLTop c
  | .bm => .topBM c
  | .brBot => .topBRBot c
  | .brTop => .topBRTop c

/-- Injectivity of `topSlotVar G c`. -/
theorem topSlotVar_injective (G : PlanarGrid) (c : Fin G.numClauses) :
    Function.Injective (topSlotVar G c) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp only [topSlotVar] at h <;> try rfl
  all_goals first
    | cases h
    | (have hv := congrArg (fun x : GridVar G ↦ match x with | .u col _ => col.1 | _ => 0) h;
       dsimp only at hv; omega)

/-- Template ID of a cell slot matches `cellSlotTemplate`. -/
theorem cellSlotVar_template (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (s : CellSlot) :
    gridVarTemplate G (cellSlotVar G col row s) = cellSlotTemplate (G.cell col row) s := by
  cases s <;> rfl

/-- Template ID of a top slot matches `topSlotTemplate`. -/
theorem topSlotVar_template (G : PlanarGrid) (c : Fin G.numClauses) (s : TopSlot) :
    gridVarTemplate G (topSlotVar G c s) = topSlotTemplate s := by
  cases s <;> rfl

private lemma getPtAt_map_shift {ps : List LoopPiece} (hv : ps.all checkPieceValid = true)
    (dx dy idx : ℕ) (hidx : idx < (flattenPieces ps).length) :
    getPtAt (ps.map (LoopPiece.shift dx dy)) idx =
      ((getPtAt ps idx).1 + dx, (getPtAt ps idx).2 + dy) := by
  have hlen : (flattenPieces (ps.map (LoopPiece.shift dx dy))).length =
    (flattenPieces ps).length := by
    rw [length_flattenPieces, length_flattenPieces, List.map_map]
    congr 1; exact List.map_congr_left fun P _ ↦ LoopPiece.len_shift dx dy P
  rw [getPtAt_eq_getElem _ idx (by omega), getPtAt_eq_getElem _ idx hidx]
  exact getElem_flattenPieces_shift hv dx dy idx hidx

/-- Point coordinates of a cell slot match `cellEnv` shifted by `(3200*col, 4000*row)`. -/
theorem cellSlotVar_ptNat (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (s : CellSlot) {idx : ℕ}
    (hidx : idx < 2 * templateHalfLen (cellSlotTemplate (G.cell col row) s)) :
    gridVarPtNat G (cellSlotVar G col row s) idx =
      let p := getPtAt (cellEnv (G.cell col row) s) idx
      (p.1 + 3200 * col.1, p.2 + 4000 * row.1) := by
  have hlen : (flattenPieces (templatePieces (cellSlotTemplate (G.cell col row) s))).length =
      2 * templateHalfLen (cellSlotTemplate (G.cell col row) s) := templatePieces_length _
  have hsh := getPtAt_map_shift (templatePieces_valid (cellSlotTemplate (G.cell col row) s))
    (cellSlotShift s).1 (cellSlotShift s).2 idx (by omega)
  rw [cellEnv_eq, hsh, gridVarPtNat, cellSlotVar_template]
  cases s <;>
    simp only [cellSlotVar, gridVarShift, cellSlotShift_hL, cellSlotShift_hR, cellSlotShift_uB,
      cellSlotShift_uT, cellSlotShift_i1, cellSlotShift_i2, cellSlotShift_i3, cellSlotShift_i4,
      cellSlotShift_mid] <;>
    exact Prod.ext (by omega) (by omega)

/-- Point coordinates of a top slot match `topEnv` shifted by `(9600*c, 4000*numRows)`. -/
theorem topSlotVar_ptNat (G : PlanarGrid) (c : Fin G.numClauses) (s : TopSlot) {idx : ℕ}
    (hidx : idx < 2 * templateHalfLen (topSlotTemplate s)) :
    gridVarPtNat G (topSlotVar G c s) idx =
      let p := getPtAt (topEnv s) idx
      (p.1 + 9600 * c.1, p.2 + 4000 * G.numRows) := by
  have hlen : (flattenPieces (templatePieces (topSlotTemplate s))).length =
      2 * templateHalfLen (topSlotTemplate s) := templatePieces_length _
  have hsh := getPtAt_map_shift (templatePieces_valid (topSlotTemplate s))
    (topSlotShift s).1 (topSlotShift s).2 idx (by omega)
  rw [topEnv_eq, hsh, gridVarPtNat, topSlotVar_template]
  cases s <;>
    simp only [topSlotVar, gridVarShift, topSlotShift_u0, topSlotShift_u1, topSlotShift_u2,
      topSlotShift_blBot, topSlotShift_blTop, topSlotShift_bm, topSlotShift_brBot,
      topSlotShift_brTop] <;>
    exact Prod.ext (by omega) (by omega)

/-- Every piece of `cellEnv k s` satisfies `checkPieceValid`. -/
theorem cellEnv_valid (k : CellKind) (s : CellSlot) :
    (cellEnv k s).all checkPieceValid = true := by
  rw [cellEnv_eq]; simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨P, hP, rfl⟩
  exact checkPieceValid_shift _ _ (List.all_eq_true.mp (templatePieces_valid _) P hP)

/-- Every piece of `topEnv s` satisfies `checkPieceValid`. -/
theorem topEnv_valid (s : TopSlot) : (topEnv s).all checkPieceValid = true := by
  rw [topEnv_eq]; simp only [List.all_eq_true, List.mem_map]
  rintro _ ⟨P, hP, rfl⟩
  exact checkPieceValid_shift _ _ (List.all_eq_true.mp (templatePieces_valid _) P hP)

/-- Flattened length of `cellEnv k s` equals `2 * templateHalfLen`. -/
theorem cellEnv_length (k : CellKind) (s : CellSlot) :
    (flattenPieces (cellEnv k s)).length = 2 * templateHalfLen (cellSlotTemplate k s) := by
  rw [cellEnv_eq, length_flattenPieces, List.map_map]
  have heq : (LoopPiece.len ∘ LoopPiece.shift (cellSlotShift s).1 (cellSlotShift s).2) =
      LoopPiece.len := funext fun P ↦ LoopPiece.len_shift _ _ P
  rw [heq, ← length_flattenPieces, templatePieces_length]

/-- Flattened length of `topEnv s` equals `2 * templateHalfLen`. -/
theorem topEnv_length (s : TopSlot) :
    (flattenPieces (topEnv s)).length = 2 * templateHalfLen (topSlotTemplate s) := by
  rw [topEnv_eq, length_flattenPieces, List.map_map]
  have heq : (LoopPiece.len ∘ LoopPiece.shift (topSlotShift s).1 (topSlotShift s).2) =
      LoopPiece.len := funext fun P ↦ LoopPiece.len_shift _ _ P
  rw [heq, ← length_flattenPieces, templatePieces_length]

private lemma nClose_false_of_cellEnv (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) {s₁ s₂ : CellSlot} (hne : s₁ ≠ s₂)
    {i₁ i₂ : ℕ} (h1 : i₁ < 2 * gridVarLen G (cellSlotVar G col row s₁))
    (h2 : i₂ < 2 * gridVarLen G (cellSlotVar G col row s₂)) :
    nClose (gridVarPtNat G (cellSlotVar G col row s₁) i₁)
      (gridVarPtNat G (cellSlotVar G col row s₂) i₂) = false := by
  have h1' : i₁ < 2 * templateHalfLen (cellSlotTemplate (G.cell col row) s₁) := by
    simpa [gridVarLen, cellSlotVar_template] using h1
  have h2' : i₂ < 2 * templateHalfLen (cellSlotTemplate (G.cell col row) s₂) := by
    simpa [gridVarLen, cellSlotVar_template] using h2
  rw [cellSlotVar_ptNat G col row s₁ h1', cellSlotVar_ptNat G col row s₂ h2', nClose_shift]
  have hl1 : i₁ < (flattenPieces (cellEnv (G.cell col row) s₁)).length := by
    rw [cellEnv_length]; exact h1'
  have hl2 : i₂ < (flattenPieces (cellEnv (G.cell col row) s₂)).length := by
    rw [cellEnv_length]; exact h2'
  rw [getPtAt_eq_getElem _ i₁ hl1, getPtAt_eq_getElem _ i₂ hl2]
  exact checkTwoLoopsDisjoint_sound (cellEnv_valid _ s₁) (cellEnv_valid _ s₂)
    (cellEnv_disjoint _ s₁ s₂ hne) hl1 hl2

private lemma nClose_false_of_topEnv (G : PlanarGrid) (c : Fin G.numClauses)
    {s₁ s₂ : TopSlot} (hne : s₁ ≠ s₂)
    {i₁ i₂ : ℕ} (h1 : i₁ < 2 * gridVarLen G (topSlotVar G c s₁))
    (h2 : i₂ < 2 * gridVarLen G (topSlotVar G c s₂)) :
    nClose (gridVarPtNat G (topSlotVar G c s₁) i₁)
      (gridVarPtNat G (topSlotVar G c s₂) i₂) = false := by
  have h1' : i₁ < 2 * templateHalfLen (topSlotTemplate s₁) := by
    simpa [gridVarLen, topSlotVar_template] using h1
  have h2' : i₂ < 2 * templateHalfLen (topSlotTemplate s₂) := by
    simpa [gridVarLen, topSlotVar_template] using h2
  rw [topSlotVar_ptNat G c s₁ h1', topSlotVar_ptNat G c s₂ h2', nClose_shift]
  have hl1 : i₁ < (flattenPieces (topEnv s₁)).length := by rw [topEnv_length]; exact h1'
  have hl2 : i₂ < (flattenPieces (topEnv s₂)).length := by rw [topEnv_length]; exact h2'
  rw [getPtAt_eq_getElem _ i₁ hl1, getPtAt_eq_getElem _ i₂ hl2]
  exact checkTwoLoopsDisjoint_sound (topEnv_valid s₁) (topEnv_valid s₂)
    (topEnv_disjoint s₁ s₂ hne) hl1 hl2

private lemma nClose_false_H_U (G : PlanarGrid) (c₁ : Fin (3 * G.numClauses + 1))
    (r₁ : Fin G.numRows) (c₂ : Fin (3 * G.numClauses)) (r₂ : Fin (G.numRows + 1))
    {i₁ i₂ : ℕ} (h1 : i₁ < 2 * gridVarLen G (.h c₁ r₁))
    (h2 : i₂ < 2 * gridVarLen G (.u c₂ r₂)) :
    nClose (gridVarPtNat G (.h c₁ r₁) i₁) (gridVarPtNat G (.u c₂ r₂) i₂) = false := by
  by_cases hcc : (c₁.1 = c₂.1 ∨ c₁.1 = c₂.1 + 1) ∧ (r₂.1 = r₁.1 ∨ r₂.1 = r₁.1 + 1)
  · rcases hcc with ⟨hc | hc, hr | hr⟩
    · have hcEq : c₁ = ⟨c₂.1, Nat.lt_succ_of_lt c₂.2⟩ := Fin.ext hc
      have hrEq : r₂ = ⟨r₁.1, Nat.lt_succ_of_lt r₁.2⟩ := Fin.ext hr
      subst hcEq; subst hrEq
      exact nClose_false_of_cellEnv G c₂ r₁ (s₁ := .hL) (s₂ := .uB) (by decide) h1 h2
    · have hcEq : c₁ = ⟨c₂.1, Nat.lt_succ_of_lt c₂.2⟩ := Fin.ext hc
      have hrEq : r₂ = ⟨r₁.1 + 1, Nat.succ_lt_succ r₁.2⟩ := Fin.ext hr
      subst hcEq; subst hrEq
      exact nClose_false_of_cellEnv G c₂ r₁ (s₁ := .hL) (s₂ := .uT) (by decide) h1 h2
    · have hcEq : c₁ = ⟨c₂.1 + 1, Nat.succ_lt_succ c₂.2⟩ := Fin.ext hc
      have hrEq : r₂ = ⟨r₁.1, Nat.lt_succ_of_lt r₁.2⟩ := Fin.ext hr
      subst hcEq; subst hrEq
      exact nClose_false_of_cellEnv G c₂ r₁ (s₁ := .hR) (s₂ := .uB) (by decide) h1 h2
    · have hcEq : c₁ = ⟨c₂.1 + 1, Nat.succ_lt_succ c₂.2⟩ := Fin.ext hc
      have hrEq : r₂ = ⟨r₁.1 + 1, Nat.succ_lt_succ r₁.2⟩ := Fin.ext hr
      subst hcEq; subst hrEq
      exact nClose_false_of_cellEnv G c₂ r₁ (s₁ := .hR) (s₂ := .uT) (by decide) h1 h2
  · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ h1)
      (gridVarPtNat_mem_bbox G _ h2)
    simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h, templateBBox_u,
      NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax, boxesFar_eq_true_iff]
    omega

/-- Bounding-box containment helper for interior cell loops (`a1, a2, a3, a4, mid`). -/
private lemma cellInt_bbox_bounds (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (s : CellSlot) (hs : s = .i1 ∨ s = .i2 ∨ s = .i3 ∨ s = .i4 ∨ s = .mid) :
    let b := gridVarBBox G (cellSlotVar G col row s)
    1341 + 3200 * col.1 ≤ b.xmin ∧ b.xmax ≤ 3859 + 3200 * col.1 ∧
    1341 + 4000 * row.1 ≤ b.ymin ∧ b.ymax ≤ 4659 + 4000 * row.1 := by
  have hb := templateBBox_cellInt_bounds (G.cell col row) s hs
  have hsh : gridVarShift G (cellSlotVar G col row s) = (3200 * col.1, 4000 * row.1) := by
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  dsimp only [gridVarBBox]
  rw [cellSlotVar_template, hsh, NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax]
  omega

/-- Bounding-box containment helper for top-clause interior loops (`blBot..brTop`). -/
private lemma topInt_bbox_bounds (G : PlanarGrid) (c : Fin G.numClauses)
    (s : TopSlot) (hs : s = .blBot ∨ s = .blTop ∨ s = .bm ∨ s = .brBot ∨ s = .brTop) :
    let b := gridVarBBox G (topSlotVar G c s)
    1341 + 9600 * c.1 ≤ b.xmin ∧ b.xmax ≤ 10040 + 9600 * c.1 ∧
    1341 + 4000 * G.numRows ≤ b.ymin ∧ b.ymax ≤ 3040 + 4000 * G.numRows := by
  have hb := templateBBox_topInt_bounds s hs
  have hsh : gridVarShift G (topSlotVar G c s) = (9600 * c.1, 4000 * G.numRows) := by
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  dsimp only [gridVarBBox]
  rw [topSlotVar_template, hsh, NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax]
  omega

/-- Coarse classification of a `GridVar G` into boundary `H`, boundary `U`, cell interior, or top
interior. -/
private inductive CoarseVar (G : PlanarGrid) where
  | h (col : Fin (3 * G.numClauses + 1)) (row : Fin G.numRows)
  | u (col : Fin (3 * G.numClauses)) (row : Fin (G.numRows + 1))
  | cellInt (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) (s : CellSlot)
      (hs : s = .i1 ∨ s = .i2 ∨ s = .i3 ∨ s = .i4 ∨ s = .mid)
  | topInt (c : Fin G.numClauses) (s : TopSlot)
      (hs : s = .blBot ∨ s = .blTop ∨ s = .bm ∨ s = .brBot ∨ s = .brTop)

private def classifyVar (G : PlanarGrid) : GridVar G → CoarseVar G
  | .h c r => .h c r
  | .u c r => .u c r
  | .a1 c r => .cellInt c r .i1 (Or.inl rfl)
  | .a2 c r => .cellInt c r .i2 (Or.inr (Or.inl rfl))
  | .a3 c r => .cellInt c r .i3 (Or.inr (Or.inr (Or.inl rfl)))
  | .a4 c r => .cellInt c r .i4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | .mid c r => .cellInt c r .mid (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | .topBLBot c => .topInt c .blBot (Or.inl rfl)
  | .topBLTop c => .topInt c .blTop (Or.inr (Or.inl rfl))
  | .topBM c => .topInt c .bm (Or.inr (Or.inr (Or.inl rfl)))
  | .topBRBot c => .topInt c .brBot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | .topBRTop c => .topInt c .brTop (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private def coarseToVar {G : PlanarGrid} : CoarseVar G → GridVar G
  | .h c r => .h c r
  | .u c r => .u c r
  | .cellInt c r s _ => cellSlotVar G c r s
  | .topInt c s _ => topSlotVar G c s

private lemma coarseToVar_classify (G : PlanarGrid) (v : GridVar G) :
    coarseToVar (classifyVar G v) = v := by
  cases v <;> rfl

/-- Global cross-cycle disjointness: any two distinct variable cycles `v₁ ≠ v₂` have all points
strictly farther than `40` in $L_\infty$. -/
theorem gridVar_disjoint (G : PlanarGrid) {v₁ v₂ : GridVar G} (hne : v₁ ≠ v₂)
    {i₁ i₂ : ℕ} (h1 : i₁ < 2 * gridVarLen G v₁) (h2 : i₂ < 2 * gridVarLen G v₂) :
    nClose (gridVarPtNat G v₁ i₁) (gridVarPtNat G v₂ i₂) = false := by
  have hdisj : ∀ (w₁ w₂ : CoarseVar G), coarseToVar w₁ ≠ coarseToVar w₂ →
      ∀ (j₁ j₂ : ℕ) (hj1 : j₁ < 2 * gridVarLen G (coarseToVar w₁))
        (hj2 : j₂ < 2 * gridVarLen G (coarseToVar w₂)),
      nClose (gridVarPtNat G (coarseToVar w₁) j₁) (gridVarPtNat G (coarseToVar w₂) j₂) = false := by
    intro w₁ w₂
    -- Handle H vs cellInt, U vs cellInt, U vs topInt, H vs topInt, cellInt vs topInt symmetrically
    have hH_cell : ∀ c₁ r₁ c₂ r₂ (s : CellSlot)
        (_hs : s = .i1 ∨ s = .i2 ∨ s = .i3 ∨ s = .i4 ∨ s = .mid) (j₁ j₂ : ℕ)
        (_hj1 : j₁ < 2 * gridVarLen G (.h c₁ r₁))
        (_hj2 : j₂ < 2 * gridVarLen G (cellSlotVar G c₂ r₂ s)),
        nClose (gridVarPtNat G (.h c₁ r₁) j₁)
          (gridVarPtNat G (cellSlotVar G c₂ r₂ s) j₂) = false := by
      intro c₁ r₁ c₂ r₂ s hs j₁ j₂ hj1 hj2
      by_cases hcr : r₁ = r₂ ∧ (c₁.1 = c₂.1 ∨ c₁.1 = c₂.1 + 1)
      · rcases hcr with ⟨rfl, hc | hc⟩
        · have hcEq : c₁ = ⟨c₂.1, Nat.lt_succ_of_lt c₂.2⟩ := Fin.ext hc
          subst hcEq
          have hsne : CellSlot.hL ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_cellEnv G c₂ r₁ hsne hj1 hj2
        · have hcEq : c₁ = ⟨c₂.1 + 1, Nat.succ_lt_succ c₂.2⟩ := Fin.ext hc
          subst hcEq
          have hsne : CellSlot.hR ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_cellEnv G c₂ r₁ hsne hj1 hj2
      · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
          (gridVarPtNat_mem_bbox G _ hj2)
        have hb := cellInt_bbox_bounds G c₂ r₂ s hs
        simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h,
          NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
          boxesFar_eq_true_iff] at hb ⊢
        have hcr' : r₁.1 ≠ r₂.1 ∨ (c₁.1 ≠ c₂.1 ∧ c₁.1 ≠ c₂.1 + 1) := by
          by_cases hr : r₁ = r₂
          · exact Or.inr ⟨fun hc ↦ hcr ⟨hr, Or.inl hc⟩, fun hc ↦ hcr ⟨hr, Or.inr hc⟩⟩
          · exact Or.inl fun h ↦ hr (Fin.ext h)
        omega
    have hU_cell : ∀ c₁ r₁ c₂ r₂ (s : CellSlot)
        (_hs : s = .i1 ∨ s = .i2 ∨ s = .i3 ∨ s = .i4 ∨ s = .mid) (j₁ j₂ : ℕ)
        (_hj1 : j₁ < 2 * gridVarLen G (.u c₁ r₁))
        (_hj2 : j₂ < 2 * gridVarLen G (cellSlotVar G c₂ r₂ s)),
        nClose (gridVarPtNat G (.u c₁ r₁) j₁)
          (gridVarPtNat G (cellSlotVar G c₂ r₂ s) j₂) = false := by
      intro c₁ r₁ c₂ r₂ s hs j₁ j₂ hj1 hj2
      by_cases hcr : c₁ = c₂ ∧ (r₁.1 = r₂.1 ∨ r₁.1 = r₂.1 + 1)
      · rcases hcr with ⟨rfl, hr | hr⟩
        · have hrEq : r₁ = ⟨r₂.1, Nat.lt_succ_of_lt r₂.2⟩ := Fin.ext hr
          subst hrEq
          have hsne : CellSlot.uB ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_cellEnv G c₁ r₂ hsne hj1 hj2
        · have hrEq : r₁ = ⟨r₂.1 + 1, Nat.succ_lt_succ r₂.2⟩ := Fin.ext hr
          subst hrEq
          have hsne : CellSlot.uT ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_cellEnv G c₁ r₂ hsne hj1 hj2
      · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
          (gridVarPtNat_mem_bbox G _ hj2)
        have hb := cellInt_bbox_bounds G c₂ r₂ s hs
        simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_u,
          NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
          boxesFar_eq_true_iff] at hb ⊢
        have hcr' : c₁.1 ≠ c₂.1 ∨ (r₁.1 ≠ r₂.1 ∧ r₁.1 ≠ r₂.1 + 1) := by
          by_cases hc : c₁ = c₂
          · exact Or.inr ⟨fun hr ↦ hcr ⟨hc, Or.inl hr⟩, fun hr ↦ hcr ⟨hc, Or.inr hr⟩⟩
          · exact Or.inl fun h ↦ hc (Fin.ext h)
        omega
    have hU_top : ∀ c₁ r₁ c₂ (s : TopSlot)
        (_hs : s = .blBot ∨ s = .blTop ∨ s = .bm ∨ s = .brBot ∨ s = .brTop) (j₁ j₂ : ℕ)
        (_hj1 : j₁ < 2 * gridVarLen G (.u c₁ r₁))
        (_hj2 : j₂ < 2 * gridVarLen G (topSlotVar G c₂ s)),
        nClose (gridVarPtNat G (.u c₁ r₁) j₁)
          (gridVarPtNat G (topSlotVar G c₂ s) j₂) = false := by
      intro c₁ r₁ c₂ s hs j₁ j₂ hj1 hj2
      by_cases hcr : r₁.1 = G.numRows ∧
          (c₁.1 = 3 * c₂.1 ∨ c₁.1 = 3 * c₂.1 + 1 ∨ c₁.1 = 3 * c₂.1 + 2)
      · have hlt0 : 3 * c₂.1 < 3 * G.numClauses := by have := c₂.2; clear c₁ hcr hj1; omega
        have hlt1 : 3 * c₂.1 + 1 < 3 * G.numClauses := by omega
        have hlt2 : 3 * c₂.1 + 2 < 3 * G.numClauses := by omega
        rcases hcr with ⟨hr, hc | hc | hc⟩
        · have hrEq : r₁ = ⟨G.numRows, Nat.lt_succ_self _⟩ := Fin.ext hr
          have hcEq : c₁ = ⟨3 * c₂.1, hlt0⟩ := Fin.ext hc
          subst hrEq; subst hcEq
          have hsne : TopSlot.u0 ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_topEnv G c₂ hsne hj1 hj2
        · have hrEq : r₁ = ⟨G.numRows, Nat.lt_succ_self _⟩ := Fin.ext hr
          have hcEq : c₁ = ⟨3 * c₂.1 + 1, hlt1⟩ := Fin.ext hc
          subst hrEq; subst hcEq
          have hsne : TopSlot.u1 ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_topEnv G c₂ hsne hj1 hj2
        · have hrEq : r₁ = ⟨G.numRows, Nat.lt_succ_self _⟩ := Fin.ext hr
          have hcEq : c₁ = ⟨3 * c₂.1 + 2, hlt2⟩ := Fin.ext hc
          subst hrEq; subst hcEq
          have hsne : TopSlot.u2 ≠ s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
          exact nClose_false_of_topEnv G c₂ hsne hj1 hj2
      · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
          (gridVarPtNat_mem_bbox G _ hj2)
        have hb := topInt_bbox_bounds G c₂ s hs
        simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_u,
          NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
          boxesFar_eq_true_iff] at hb ⊢
        omega
    have hH_top : ∀ c₁ r₁ c₂ (s : TopSlot)
        (_hs : s = .blBot ∨ s = .blTop ∨ s = .bm ∨ s = .brBot ∨ s = .brTop) (j₁ j₂ : ℕ)
        (_hj1 : j₁ < 2 * gridVarLen G (.h c₁ r₁))
        (_hj2 : j₂ < 2 * gridVarLen G (topSlotVar G c₂ s)),
        nClose (gridVarPtNat G (.h c₁ r₁) j₁)
          (gridVarPtNat G (topSlotVar G c₂ s) j₂) = false := by
      intro c₁ r₁ c₂ s hs j₁ j₂ hj1 hj2
      refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
        (gridVarPtNat_mem_bbox G _ hj2)
      have hb := topInt_bbox_bounds G c₂ s hs
      simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h,
        NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
        boxesFar_eq_true_iff] at hb ⊢
      have hr1 := r₁.2
      omega
    have hCell_top : ∀ c₁ r₁ (s₁ : CellSlot)
        (_hs₁ : s₁ = .i1 ∨ s₁ = .i2 ∨ s₁ = .i3 ∨ s₁ = .i4 ∨ s₁ = .mid) c₂ (s₂ : TopSlot)
        (_hs₂ : s₂ = .blBot ∨ s₂ = .blTop ∨ s₂ = .bm ∨ s₂ = .brBot ∨ s₂ = .brTop) (j₁ j₂ : ℕ)
        (_hj1 : j₁ < 2 * gridVarLen G (cellSlotVar G c₁ r₁ s₁))
        (_hj2 : j₂ < 2 * gridVarLen G (topSlotVar G c₂ s₂)),
        nClose (gridVarPtNat G (cellSlotVar G c₁ r₁ s₁) j₁)
          (gridVarPtNat G (topSlotVar G c₂ s₂) j₂) = false := by
      intro c₁ r₁ s₁ hs₁ c₂ s₂ hs₂ j₁ j₂ hj1 hj2
      refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
        (gridVarPtNat_mem_bbox G _ hj2)
      have hb1 := cellInt_bbox_bounds G c₁ r₁ s₁ hs₁
      have hb2 := topInt_bbox_bounds G c₂ s₂ hs₂
      rw [boxesFar_eq_true_iff]
      have hr1 := r₁.2
      omega
    cases w₁ with
    | h c₁ r₁ =>
      cases w₂ with
      | h c₂ r₂ =>
        intro hne' j₁ j₂ hj1 hj2
        refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
          (gridVarPtNat_mem_bbox G _ hj2)
        have hcr : c₁.1 ≠ c₂.1 ∨ r₁.1 ≠ r₂.1 := by
          by_cases hc : c₁ = c₂
          · exact Or.inr fun hr ↦ hne' (by simp [coarseToVar, hc, Fin.ext hr])
          · exact Or.inl fun h ↦ hc (Fin.ext h)
        simp only [coarseToVar, gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h,
          NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
          boxesFar_eq_true_iff]
        omega
      | u c₂ r₂ => intro _ j₁ j₂ hj1 hj2; exact nClose_false_H_U G c₁ r₁ c₂ r₂ hj1 hj2
      | cellInt c₂ r₂ s hs => intro _ j₁ j₂ hj1 hj2; exact hH_cell c₁ r₁ c₂ r₂ s hs j₁ j₂ hj1 hj2
      | topInt c₂ s hs => intro _ j₁ j₂ hj1 hj2; exact hH_top c₁ r₁ c₂ s hs j₁ j₂ hj1 hj2
    | u c₁ r₁ =>
      cases w₂ with
      | h c₂ r₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact nClose_false_H_U G c₂ r₂ c₁ r₁ hj2 hj1
      | u c₂ r₂ =>
        intro hne' j₁ j₂ hj1 hj2
        refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
          (gridVarPtNat_mem_bbox G _ hj2)
        have hcr : c₁.1 ≠ c₂.1 ∨ r₁.1 ≠ r₂.1 := by
          by_cases hc : c₁ = c₂
          · exact Or.inr fun hr ↦ hne' (by simp [coarseToVar, hc, Fin.ext hr])
          · exact Or.inl fun h ↦ hc (Fin.ext h)
        simp only [coarseToVar, gridVarBBox, gridVarTemplate, gridVarShift,
          templateBBox_u, NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
          boxesFar_eq_true_iff]
        omega
      | cellInt c₂ r₂ s hs => intro _ j₁ j₂ hj1 hj2; exact hU_cell c₁ r₁ c₂ r₂ s hs j₁ j₂ hj1 hj2
      | topInt c₂ s hs => intro _ j₁ j₂ hj1 hj2; exact hU_top c₁ r₁ c₂ s hs j₁ j₂ hj1 hj2
    | cellInt c₁ r₁ s₁ hs₁ =>
      cases w₂ with
      | h c₂ r₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact hH_cell c₂ r₂ c₁ r₁ s₁ hs₁ j₂ j₁ hj2 hj1
      | u c₂ r₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact hU_cell c₂ r₂ c₁ r₁ s₁ hs₁ j₂ j₁ hj2 hj1
      | cellInt c₂ r₂ s₂ hs₂ =>
        intro hne' j₁ j₂ hj1 hj2
        by_cases hcr : c₁ = c₂ ∧ r₁ = r₂
        · rcases hcr with ⟨rfl, rfl⟩
          have hsne : s₁ ≠ s₂ := fun heq ↦ hne' (by simp [coarseToVar, heq])
          exact nClose_false_of_cellEnv G c₁ r₁ hsne hj1 hj2
        · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
            (gridVarPtNat_mem_bbox G _ hj2)
          have hb1 := cellInt_bbox_bounds G c₁ r₁ s₁ hs₁
          have hb2 := cellInt_bbox_bounds G c₂ r₂ s₂ hs₂
          have hcr' : c₁.1 ≠ c₂.1 ∨ r₁.1 ≠ r₂.1 := by
            by_cases hc : c₁ = c₂
            · exact Or.inr fun hr ↦ hcr ⟨hc, Fin.ext hr⟩
            · exact Or.inl fun h ↦ hc (Fin.ext h)
          dsimp only [coarseToVar]; rw [boxesFar_eq_true_iff]
          omega
      | topInt c₂ s₂ hs₂ =>
        intro _ j₁ j₂ hj1 hj2; exact hCell_top c₁ r₁ s₁ hs₁ c₂ s₂ hs₂ j₁ j₂ hj1 hj2
    | topInt c₁ s₁ hs₁ =>
      cases w₂ with
      | h c₂ r₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact hH_top c₂ r₂ c₁ s₁ hs₁ j₂ j₁ hj2 hj1
      | u c₂ r₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact hU_top c₂ r₂ c₁ s₁ hs₁ j₂ j₁ hj2 hj1
      | cellInt c₂ r₂ s₂ hs₂ =>
        intro _ j₁ j₂ hj1 hj2
        rw [nClose_symm]; exact hCell_top c₂ r₂ s₂ hs₂ c₁ s₁ hs₁ j₂ j₁ hj2 hj1
      | topInt c₂ s₂ hs₂ =>
        intro hne' j₁ j₂ hj1 hj2
        by_cases hc : c₁ = c₂
        · subst hc
          have hsne : s₁ ≠ s₂ := fun heq ↦ hne' (by simp [coarseToVar, heq])
          exact nClose_false_of_topEnv G c₁ hsne hj1 hj2
        · refine nClose_false_of_boxesFar ?_ (gridVarPtNat_mem_bbox G _ hj1)
            (gridVarPtNat_mem_bbox G _ hj2)
          have hb1 := topInt_bbox_bounds G c₁ s₁ hs₁
          have hb2 := topInt_bbox_bounds G c₂ s₂ hs₂
          have hc' : c₁.1 ≠ c₂.1 := fun h ↦ hc (Fin.ext h)
          dsimp only [coarseToVar]; rw [boxesFar_eq_true_iff]
          omega
  have hw := hdisj (classifyVar G v₁) (classifyVar G v₂)
    (by rwa [coarseToVar_classify, coarseToVar_classify])
    i₁ i₂ (by rwa [coarseToVar_classify]) (by rwa [coarseToVar_classify])
  simpa [coarseToVar_classify] using hw

/-- Exact global green-blue adjacency characterization for the tiled variable cycles. -/
theorem gridVar_gb_adj_iff (G : PlanarGrid) (v₁ : GridVar G) (r₁ : Fin (gridVarLen G v₁))
    (v₂ : GridVar G) (r₂ : Fin (gridVarLen G v₂)) :
    zLinf (gridVarGreen G v₁ r₁) (gridVarBlue G v₂ r₂) ≤ 40 ↔
      ∃ h : v₁ = v₂,
        let r₁' : Fin (gridVarLen G v₂) := h ▸ r₁
        r₁' = r₂ ∨ r₁' = nextMod (by have := gridVarLen_ge G v₂; omega) r₂ := by
  rw [gridVarGreen, gridVarBlue, ← nClose_eq_true_iff]
  by_cases hv : v₁ = v₂
  · subst hv
    dsimp only [gridVarPtNat]
    rw [nClose_shift]
    have hcyc := checkLoopCycle_sound (templatePieces_cycle_ok (gridVarTemplate G v₁))
    have hlen : (flattenPieces (templatePieces (gridVarTemplate G v₁))).length =
        2 * gridVarLen G v₁ := templatePieces_length _
    have h1 : 2 * r₁.1 < (flattenPieces (templatePieces (gridVarTemplate G v₁))).length := by omega
    have h2 : 2 * r₂.1 + 1 < (flattenPieces (templatePieces (gridVarTemplate G v₁))).length := by
      omega
    rw [getPtAt_eq_getElem _ (2 * r₁.1) h1, getPtAt_eq_getElem _ (2 * r₂.1 + 1) h2]
    rw [hcyc.2.2 r₁.1 r₂.1 h1 h2]
    have hhalf : (flattenPieces (templatePieces (gridVarTemplate G v₁))).length / 2 =
        gridVarLen G v₁ := by omega
    rw [hhalf]
    constructor
    · rintro (h | h)
      · exact ⟨rfl, Or.inl (Fin.ext h)⟩
      · exact ⟨rfl, Or.inr (Fin.ext h)⟩
    · rintro ⟨_, h | h⟩
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
  · have hf := gridVar_disjoint G hv (i₁ := 2 * r₁.1) (i₂ := 2 * r₂.1 + 1) (by omega) (by omega)
    rw [hf]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact absurd h hv


/-- Helper: `o₁` of a cell clause `(col, row)` is strictly farther than `40` from any variable
cycle `v` NOT in `{cellSlotVar G col row s | s : CellSlot}`. -/
theorem cellO1_far_outside (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) {o₁ : ℕ × ℕ} (ho : cellO1Box.contains o₁)
    {v : GridVar G} (hnot : ∀ s : CellSlot, cellSlotVar G col row s ≠ v)
    {idx : ℕ} (hidx : idx < 2 * gridVarLen G v) :
    nClose (gridVarPtNat G v idx) (o₁.1 + 3200 * col.1, o₁.2 + 4000 * row.1) = false := by
  refine nClose_false_of_pointFarFromBox ?_ (gridVarPtNat_mem_bbox G v hidx)
  rw [cellO1Box_contains_iff] at ho; rcases ho with ⟨hx1, hx2, hy1, hy2⟩
  cases hv : classifyVar G v with
  | h c' r' =>
    have hvEq : v = .h c' r' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hne : r'.1 ≠ row.1 ∨ (c'.1 ≠ col.1 ∧ c'.1 ≠ col.1 + 1) := by
      by_cases hr : r' = row
      · refine Or.inr ⟨fun hc ↦ hnot .hL ?_, fun hc ↦ hnot .hR ?_⟩
        · simp [cellSlotVar, Fin.ext_iff, hc, hr]
        · simp [cellSlotVar, Fin.ext_iff, hc, hr]
      · exact Or.inl fun h ↦ hr (Fin.ext h)
    simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h,
      NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
      pointFarFromBox_eq_true_iff]
    omega
  | u c' r' =>
    have hvEq : v = .u c' r' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hne : c'.1 ≠ col.1 ∨ (r'.1 ≠ row.1 ∧ r'.1 ≠ row.1 + 1) := by
      by_cases hc : c' = col
      · refine Or.inr ⟨fun hr ↦ hnot .uB ?_, fun hr ↦ hnot .uT ?_⟩
        · simp [cellSlotVar, hc, Fin.ext_iff, hr]
        · simp [cellSlotVar, hc, Fin.ext_iff, hr]
      · exact Or.inl fun h ↦ hc (Fin.ext h)
    simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_u,
      NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
      pointFarFromBox_eq_true_iff]
    omega
  | cellInt c' r' s' hs' =>
    have hvEq : v = cellSlotVar G c' r' s' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hne : c'.1 ≠ col.1 ∨ r'.1 ≠ row.1 := by
      by_cases hc : c' = col
      · exact Or.inr fun hr ↦ hnot s' (by rw [hc, Fin.ext hr])
      · exact Or.inl fun h ↦ hc (Fin.ext h)
    have hb := cellInt_bbox_bounds G c' r' s' hs'
    rw [pointFarFromBox_eq_true_iff]
    omega
  | topInt c' s' hs' =>
    have hvEq : v = topSlotVar G c' s' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hb := topInt_bbox_bounds G c' s' hs'
    have hrow := row.2
    rw [pointFarFromBox_eq_true_iff]
    omega

/-- Helper: `o₁` of a top clause `c` is strictly farther than `40` from any variable cycle `v`
NOT in `{topSlotVar G c s | s : TopSlot}`. -/
theorem topO1_far_outside (G : PlanarGrid) (c : Fin G.numClauses)
    {o₁ : ℕ × ℕ} (ho : topO1Box.contains o₁)
    {v : GridVar G} (hnot : ∀ s : TopSlot, topSlotVar G c s ≠ v)
    {idx : ℕ} (hidx : idx < 2 * gridVarLen G v) :
    nClose (gridVarPtNat G v idx) (o₁.1 + 9600 * c.1, o₁.2 + 4000 * G.numRows) = false := by
  refine nClose_false_of_pointFarFromBox ?_ (gridVarPtNat_mem_bbox G v hidx)
  rw [topO1Box_contains_iff] at ho; rcases ho with ⟨hx1, hx2, hy1, hy2⟩
  cases hv : classifyVar G v with
  | h c' r' =>
    have hvEq : v = .h c' r' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hr := r'.2
    simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_h,
      NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
      pointFarFromBox_eq_true_iff]
    omega
  | u c' r' =>
    have hvEq : v = .u c' r' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hne : r'.1 ≠ G.numRows ∨
        (c'.1 ≠ 3 * c.1 ∧ c'.1 ≠ 3 * c.1 + 1 ∧ c'.1 ≠ 3 * c.1 + 2) := by
      by_cases hr : r'.1 = G.numRows
      · refine Or.inr ⟨fun hc ↦ hnot .u0 ?_, fun hc ↦ hnot .u1 ?_, fun hc ↦ hnot .u2 ?_⟩
        · simp [topSlotVar, Fin.ext_iff, hc, hr]
        · simp [topSlotVar, Fin.ext_iff, hc, hr]
        · simp [topSlotVar, Fin.ext_iff, hc, hr]
      · exact Or.inl hr
    simp only [gridVarBBox, gridVarTemplate, gridVarShift, templateBBox_u,
      NBox.shift_xmin, NBox.shift_xmax, NBox.shift_ymin, NBox.shift_ymax,
      pointFarFromBox_eq_true_iff]
    omega
  | cellInt c' r' s' hs' =>
    have hvEq : v = cellSlotVar G c' r' s' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hb := cellInt_bbox_bounds G c' r' s' hs'
    have hr := r'.2
    rw [pointFarFromBox_eq_true_iff]
    omega
  | topInt c' s' hs' =>
    have hvEq : v = topSlotVar G c' s' := by rw [← coarseToVar_classify G v, hv]; rfl
    subst hvEq
    have hne : c'.1 ≠ c.1 := fun heq ↦ hnot s' (by rw [Fin.ext heq])
    have hb := topInt_bbox_bounds G c' s' hs'
    rw [pointFarFromBox_eq_true_iff]
    omega

end GridVarGeometry


section HardnessTilingAPI

/-- Half-length equation `gridVarLen G v = templateHalfLen (gridVarTemplate G v)`. -/
theorem gridVarLen_eq (G : PlanarGrid) (v : GridVar G) :
    gridVarLen G v = templateHalfLen (gridVarTemplate G v) := rfl

/-- Point-coordinate equation for `gridVarPtNat`. -/
theorem gridVarPtNat_eq (G : PlanarGrid) (v : GridVar G) (idx : ℕ) :
    gridVarPtNat G v idx =
      let p := getPtAt (templatePieces (gridVarTemplate G v)) idx
      let sh := gridVarShift G v
      (p.1 + sh.1, p.2 + sh.2) := rfl

/-- Green-store coordinate equation for `gridVarGreen`. -/
theorem gridVarGreen_eq (G : PlanarGrid) (v : GridVar G) (r : Fin (gridVarLen G v)) :
    gridVarGreen G v r =
      let p := gridVarPtNat G v (2 * r.1)
      ((p.1 : ℤ), (p.2 : ℤ)) := rfl

/-- Blue-store coordinate equation for `gridVarBlue`. -/
theorem gridVarBlue_eq (G : PlanarGrid) (v : GridVar G) (r : Fin (gridVarLen G v)) :
    gridVarBlue G v r =
      let p := gridVarPtNat G v (2 * r.1 + 1)
      ((p.1 : ℤ), (p.2 : ℤ)) := rfl

/-- Half-length of a `cellSlotVar`. -/
theorem gridVarLen_cellSlotVar (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) (s : CellSlot) :
    gridVarLen G (cellSlotVar G col row s) =
      templateHalfLen (cellSlotTemplate (G.cell col row) s) := by
  rw [gridVarLen_eq, cellSlotVar_template]

/-- Half-length of a `topSlotVar`. -/
theorem gridVarLen_topSlotVar (G : PlanarGrid) (c : Fin G.numClauses) (s : TopSlot) :
    gridVarLen G (topSlotVar G c s) = templateHalfLen (topSlotTemplate s) := by
  rw [gridVarLen_eq, topSlotVar_template]

/-- Constructor equations for `gridVarTemplate` on every `GridVar` variant. -/
theorem gridVarTemplate_h (G : PlanarGrid) (col : Fin (3 * G.numClauses + 1))
    (row : Fin G.numRows) : gridVarTemplate G (.h col row) = .h := rfl
/-- Template equation for `.u`. -/
theorem gridVarTemplate_u (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin (G.numRows + 1)) : gridVarTemplate G (.u col row) = .u := rfl
/-- Template equation for `.a1`. -/
theorem gridVarTemplate_a1 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) :
    gridVarTemplate G (.a1 col row) = match G.cell col row with | .cross => .a1 | _ => .d1 := rfl
/-- Template equation for `.a2`. -/
theorem gridVarTemplate_a2 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) :
    gridVarTemplate G (.a2 col row) = match G.cell col row with | .cross => .a2 | _ => .d2 := rfl
/-- Template equation for `.a3`. -/
theorem gridVarTemplate_a3 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) :
    gridVarTemplate G (.a3 col row) = match G.cell col row with | .cross => .a3 | _ => .d3 := rfl
/-- Template equation for `.a4`. -/
theorem gridVarTemplate_a4 (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) :
    gridVarTemplate G (.a4 col row) = match G.cell col row with | .cross => .a4 | _ => .d4 := rfl
/-- Template equation for `.mid`. -/
theorem gridVarTemplate_mid (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin G.numRows) :
    gridVarTemplate G (.mid col row) =
      match G.cell col row with | .cross => .uCross | .tapNeg => .uTapNeg | _ => .uTapPos := rfl
/-- Template equation for `.topBLBot`. -/
theorem gridVarTemplate_topBLBot (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarTemplate G (.topBLBot c) = .blBot := rfl
/-- Template equation for `.topBLTop`. -/
theorem gridVarTemplate_topBLTop (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarTemplate G (.topBLTop c) = .blTop := rfl
/-- Template equation for `.topBM`. -/
theorem gridVarTemplate_topBM (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarTemplate G (.topBM c) = .bm := rfl
/-- Template equation for `.topBRBot`. -/
theorem gridVarTemplate_topBRBot (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarTemplate G (.topBRBot c) = .brBot := rfl
/-- Template equation for `.topBRTop`. -/
theorem gridVarTemplate_topBRTop (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarTemplate G (.topBRTop c) = .brTop := rfl

/-- Shift equations for `gridVarShift`. -/
theorem gridVarShift_h (G : PlanarGrid) (col : Fin (3 * G.numClauses + 1))
    (row : Fin G.numRows) : gridVarShift G (.h col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.u`. -/
theorem gridVarShift_u (G : PlanarGrid) (col : Fin (3 * G.numClauses))
    (row : Fin (G.numRows + 1)) : gridVarShift G (.u col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.a1`. -/
theorem gridVarShift_a1 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    gridVarShift G (.a1 col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.a2`. -/
theorem gridVarShift_a2 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    gridVarShift G (.a2 col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.a3`. -/
theorem gridVarShift_a3 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    gridVarShift G (.a3 col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.a4`. -/
theorem gridVarShift_a4 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    gridVarShift G (.a4 col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.mid`. -/
theorem gridVarShift_mid (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    gridVarShift G (.mid col row) = (3200 * col.1, 4000 * row.1) := rfl
/-- Shift equation for `.topBLBot`. -/
theorem gridVarShift_topBLBot (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarShift G (.topBLBot c) = (9600 * c.1, 4000 * G.numRows) := rfl
/-- Shift equation for `.topBLTop`. -/
theorem gridVarShift_topBLTop (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarShift G (.topBLTop c) = (9600 * c.1, 4000 * G.numRows) := rfl
/-- Shift equation for `.topBM`. -/
theorem gridVarShift_topBM (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarShift G (.topBM c) = (9600 * c.1, 4000 * G.numRows) := rfl
/-- Shift equation for `.topBRBot`. -/
theorem gridVarShift_topBRBot (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarShift G (.topBRBot c) = (9600 * c.1, 4000 * G.numRows) := rfl
/-- Shift equation for `.topBRTop`. -/
theorem gridVarShift_topBRTop (G : PlanarGrid) (c : Fin G.numClauses) :
    gridVarShift G (.topBRTop c) = (9600 * c.1, 4000 * G.numRows) := rfl

/-- Constructor equations for `cellSlotVar`. -/
theorem cellSlotVar_hL (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .hL = .h ⟨col.1, by omega⟩ row := rfl
/-- Constructor equation for `.hR`. -/
theorem cellSlotVar_hR (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .hR = .h ⟨col.1 + 1, by omega⟩ row := rfl
/-- Constructor equation for `.uB`. -/
theorem cellSlotVar_uB (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .uB = .u col ⟨row.1, by omega⟩ := rfl
/-- Constructor equation for `.uT`. -/
theorem cellSlotVar_uT (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .uT = .u col ⟨row.1 + 1, by omega⟩ := rfl
/-- Constructor equation for `.i1`. -/
theorem cellSlotVar_i1 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .i1 = .a1 col row := rfl
/-- Constructor equation for `.i2`. -/
theorem cellSlotVar_i2 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .i2 = .a2 col row := rfl
/-- Constructor equation for `.i3`. -/
theorem cellSlotVar_i3 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .i3 = .a3 col row := rfl
/-- Constructor equation for `.i4`. -/
theorem cellSlotVar_i4 (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .i4 = .a4 col row := rfl
/-- Constructor equation for `.mid`. -/
theorem cellSlotVar_mid (G : PlanarGrid) (col : Fin (3 * G.numClauses)) (row : Fin G.numRows) :
    cellSlotVar G col row .mid = .mid col row := rfl

/-- Constructor equations for `topSlotVar`. -/
theorem topSlotVar_u0 (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .u0 = .u ⟨3 * c.1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ := rfl
/-- Constructor equation for `.u1`. -/
theorem topSlotVar_u1 (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .u1 = .u ⟨3 * c.1 + 1, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ := rfl
/-- Constructor equation for `.u2`. -/
theorem topSlotVar_u2 (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .u2 = .u ⟨3 * c.1 + 2, by omega⟩ ⟨G.numRows, Nat.lt_succ_self _⟩ := rfl
/-- Constructor equation for `.blBot`. -/
theorem topSlotVar_blBot (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .blBot = .topBLBot c := rfl
/-- Constructor equation for `.blTop`. -/
theorem topSlotVar_blTop (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .blTop = .topBLTop c := rfl
/-- Constructor equation for `.bm`. -/
theorem topSlotVar_bm (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .bm = .topBM c := rfl
/-- Constructor equation for `.brBot`. -/
theorem topSlotVar_brBot (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .brBot = .topBRBot c := rfl
/-- Constructor equation for `.brTop`. -/
theorem topSlotVar_brTop (G : PlanarGrid) (c : Fin G.numClauses) :
    topSlotVar G c .brTop = .topBRTop c := rfl

end HardnessTilingAPI

end Papers.arxiv_2503_02715
