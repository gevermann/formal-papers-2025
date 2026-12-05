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


public import Papers.arxiv_2503_02715.HardnessTemplatePieces

/-!
# Local Cell and Top-Clause Geometric Gadgets for Theorem 4.4

Defines the local cell (`CellSlot`, `cellEnv`) and top-clause (`TopSlot`, `topEnv`) environments
on top of the 18 verified rectilinear cycle templates in `HardnessTemplatePieces`, together with
kernel-verified (`by decide`) proofs of:

- Intra-cell and top-clause pairwise loop disjointness (`cellEnv_disjoint`, `topEnv_disjoint`).
- All 45 local clause gadgets (`18` `cross`, `6` `tapPos`, `6` `tapNeg`, `4` `pass`, `11` `top`),
  including `B-O`, `G-O`, all satisfying 3-way permutations, `o₁` unique-hit and disjointness
  checks, `o₁` bounding-box containment, and marked-slot disjointness.
- Semantic API lemmas connecting `cellClauses` and `topClauses` evaluation (`evalLocalClause`) to
  the Boolean cell and top-clause constraints.
-/

public section

namespace Papers.arxiv_2503_02715

section LocalEnvironments

/-- The 9 loop slots visible inside a single cell `(col, row)`. -/
inductive CellSlot where
  /-- Left boundary `H(col, row)`. -/
  | hL
  /-- Right boundary `H(col + 1, row)` (shifted by `(+3200, 0)`). -/
  | hR
  /-- Bottom boundary `U(col, row)`. -/
  | uB
  /-- Top boundary `U(col, row + 1)` (shifted by `(0, +4000)`). -/
  | uT
  /-- First interior loop (`a₁` in `cross`, `d₁` otherwise). -/
  | i1
  /-- Second interior loop (`a₂` in `cross`, `d₂` otherwise). -/
  | i2
  /-- Third interior loop (`a₃` in `cross`, `d₃` otherwise). -/
  | i3
  /-- Fourth interior loop (`a₄` in `cross`, `d₄` otherwise). -/
  | i4
  /-- Center interior loop (`uCross`, `uTapPos`, or `uTapNeg`). -/
  | mid
  deriving DecidableEq

/-- All 9 `CellSlot` values in canonical list order. -/
@[expose]
def allCellSlots : List CellSlot :=
  [.hL, .hR, .uB, .uT, .i1, .i2, .i3, .i4, .mid]

/-- Template identifier assigned to each `CellSlot` for cell kind `k`. -/
@[expose]
def cellSlotTemplate (k : CellKind) : CellSlot → TemplateId
  | .hL => .h
  | .hR => .h
  | .uB => .u
  | .uT => .u
  | .i1 => match k with | .cross => .a1 | _ => .d1
  | .i2 => match k with | .cross => .a2 | _ => .d2
  | .i3 => match k with | .cross => .a3 | _ => .d3
  | .i4 => match k with | .cross => .a4 | _ => .d4
  | .mid => match k with | .cross => .uCross | .tapNeg => .uTapNeg | _ => .uTapPos

/-- Relative shift `(dx, dy)` of each `CellSlot` within a cell's local frame. -/
@[expose]
def cellSlotShift : CellSlot → ℕ × ℕ
  | .hR => (3200, 0)
  | .uT => (0, 4000)
  | _ => (0, 0)

/-- Local shifted piece list of slot `s` inside a cell of kind `k`. -/
@[expose]
def cellEnv (k : CellKind) (s : CellSlot) : List LoopPiece :=
  let sh := cellSlotShift s
  (templatePieces (cellSlotTemplate k s)).map (LoopPiece.shift sh.1 sh.2)

/-- The 8 loop slots visible inside a single top-clause gadget `c`. -/
inductive TopSlot where
  /-- First column vertical wire `U(3c, V)`. -/
  | u0
  /-- Second column vertical wire `U(3c + 1, V)` (shifted by `(+3200, 0)`). -/
  | u1
  /-- Third column vertical wire `U(3c + 2, V)` (shifted by `(+6400, 0)`). -/
  | u2
  /-- Left lower copy loop `BL_bot`. -/
  | blBot
  /-- Left upper copy loop `BL_top`. -/
  | blTop
  /-- Middle copy loop `BM`. -/
  | bm
  /-- Right lower copy loop `BR_bot`. -/
  | brBot
  /-- Right upper copy loop `BR_top`. -/
  | brTop
  deriving DecidableEq

/-- All 8 `TopSlot` values in canonical list order. -/
@[expose]
def allTopSlots : List TopSlot :=
  [.u0, .u1, .u2, .blBot, .blTop, .bm, .brBot, .brTop]

/-- Template identifier assigned to each `TopSlot`. -/
@[expose]
def topSlotTemplate : TopSlot → TemplateId
  | .u0 => .u
  | .u1 => .u
  | .u2 => .u
  | .blBot => .blBot
  | .blTop => .blTop
  | .bm => .bm
  | .brBot => .brBot
  | .brTop => .brTop

/-- Relative shift `(dx, dy)` of each `TopSlot` within a top clause's local frame. -/
@[expose]
def topSlotShift : TopSlot → ℕ × ℕ
  | .u1 => (3200, 0)
  | .u2 => (6400, 0)
  | _ => (0, 0)

/-- Local shifted piece list of slot `s` inside a top-clause gadget. -/
@[expose]
def topEnv (s : TopSlot) : List LoopPiece :=
  let sh := topSlotShift s
  (templatePieces (topSlotTemplate s)).map (LoopPiece.shift sh.1 sh.2)

/-- Pairwise loop disjointness inside any cell of kind `k` (all 36 distinct slot pairs). -/
theorem cellEnv_disjoint (k : CellKind) (s₁ s₂ : CellSlot) (hne : s₁ ≠ s₂) :
    checkTwoLoopsDisjoint (cellEnv k s₁) (cellEnv k s₂) = true := by
  have h : (allCellSlots.all fun a ↦ allCellSlots.all fun b ↦
      if a = b then true else checkTwoLoopsDisjoint (cellEnv k a) (cellEnv k b)) = true := by
    cases k <;> decide
  simp only [List.all_eq_true] at h
  have hs1 : s₁ ∈ allCellSlots := by cases s₁ <;> decide
  have hs2 : s₂ ∈ allCellSlots := by cases s₂ <;> decide
  have hab := h s₁ hs1 s₂ hs2
  simpa [hne] using hab

/-- Pairwise loop disjointness inside any top-clause gadget (all 28 distinct slot pairs). -/
theorem topEnv_disjoint (s₁ s₂ : TopSlot) (hne : s₁ ≠ s₂) :
    checkTwoLoopsDisjoint (topEnv s₁) (topEnv s₂) = true := by
  have h : (allTopSlots.all fun a ↦ allTopSlots.all fun b ↦
      if a = b then true else checkTwoLoopsDisjoint (topEnv a) (topEnv b)) = true := by
    decide
  simp only [List.all_eq_true] at h
  have hs1 : s₁ ∈ allTopSlots := by cases s₁ <;> decide
  have hs2 : s₂ ∈ allTopSlots := by cases s₂ <;> decide
  have hab := h s₁ hs1 s₂ hs2
  simpa [hne] using hab

end LocalEnvironments

section LocalClauses

/-- Explicit 4-element tuple map `Fin 4 → ℕ × ℕ` for fast kernel reduction. -/
@[expose]
def fin4 (p0 p1 p2 p3 : ℕ × ℕ) : Fin 4 → ℕ × ℕ
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3

/-- Explicit 6-element tuple map `Fin 6 → ℕ × ℕ` for fast kernel reduction. -/
@[expose]
def fin6 (p0 p1 p2 p3 p4 p5 : ℕ × ℕ) : Fin 6 → ℕ × ℕ
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4
  | ⟨5, _⟩ => p5

/-- Computable `Bool` checker for `List.Nodup`. -/
@[expose]
def checkNoDup {α : Type*} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: t => !(decide (a ∈ t)) && checkNoDup t

/-- Soundness of `checkNoDup`. -/
theorem nodup_of_checkNoDup {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, checkNoDup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [checkNoDup, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_checkNoDup h.2⟩

/-- Data for a single local 2-arm or 3-arm clause gadget in a local slot environment `Slot`. -/
inductive LocalClauseData (Slot : Type) where
  /-- 2-arm clause on `(s₁, lit₁)` and `(s₂, lit₂)` with 4 orange points and SAT perm table. -/
  | two (s₁ : Slot) (lit₁ : ℕ) (s₂ : Slot) (lit₂ : ℕ) (oranges : Fin 4 → ℕ × ℕ)
      (perms : Bool → Bool → List ℕ)
  /-- 3-arm clause on `(s₁, lit₁), (s₂, lit₂), (s₃, lit₃)` with 6 orange points and SAT perms. -/
  | three (s₁ : Slot) (lit₁ : ℕ) (s₂ : Slot) (lit₂ : ℕ) (s₃ : Slot) (lit₃ : ℕ)
      (oranges : Fin 6 → ℕ × ℕ) (perms : Bool → Bool → Bool → List ℕ)

/-- Computable full verification predicate for a `LocalClauseData` inside environment `env`:
verifies distinct arms, literal bounds, `checkClause2`/`checkClause3`, `checkOrangeHitsUnique` on
arm loops, `checkOrangeDisjointLoop` on all other slots in `allSlots`, and `o₁` inside `oBox`. -/
@[expose]
def checkLocalClause {Slot : Type} [DecidableEq Slot] (env : Slot → List LoopPiece)
    (allSlots : List Slot) (oBox : NBox) : LocalClauseData Slot → Bool
  | .two s₁ l₁ s₂ l₂ oranges perms =>
    let ps₁ := env s₁
    let ps₂ := env s₂
    let o₁ := oranges 0
    decide (s₁ ≠ s₂) &&
    decide (l₁ < (ps₁.map LoopPiece.len).sum) &&
    decide (l₂ < (ps₂.map LoopPiece.len).sum) &&
    checkClause2 (extractArmWindow ps₁ l₁) (extractArmWindow ps₂ l₂) oranges perms &&
    checkOrangeHitsUnique o₁ ps₁ l₁ &&
    checkOrangeHitsUnique o₁ ps₂ l₂ &&
    allSlots.all (fun s ↦ if s = s₁ ∨ s = s₂ then true else checkOrangeDisjointLoop o₁ (env s)) &&
    decide (oBox.xmin ≤ o₁.1 ∧ o₁.1 ≤ oBox.xmax ∧ oBox.ymin ≤ o₁.2 ∧ o₁.2 ≤ oBox.ymax)
  | .three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms =>
    let ps₁ := env s₁
    let ps₂ := env s₂
    let ps₃ := env s₃
    let o₁ := oranges 0
    decide (s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃) &&
    decide (l₁ < (ps₁.map LoopPiece.len).sum) &&
    decide (l₂ < (ps₂.map LoopPiece.len).sum) &&
    decide (l₃ < (ps₃.map LoopPiece.len).sum) &&
    checkClause3 (extractArmWindow ps₁ l₁) (extractArmWindow ps₂ l₂) (extractArmWindow ps₃ l₃)
      oranges perms &&
    checkOrangeHitsUnique o₁ ps₁ l₁ &&
    checkOrangeHitsUnique o₁ ps₂ l₂ &&
    checkOrangeHitsUnique o₁ ps₃ l₃ &&
    allSlots.all (fun s ↦
      if s = s₁ ∨ s = s₂ ∨ s = s₃ then true else checkOrangeDisjointLoop o₁ (env s)) &&
    decide (oBox.xmin ≤ o₁.1 ∧ o₁.1 ≤ oBox.xmax ∧ oBox.ymin ≤ o₁.2 ∧ o₁.2 ≤ oBox.ymax)

/-- Marked `(slot, blueIdx)` pairs claimed by a single `LocalClauseData`. -/
@[expose]
def LocalClauseData.markedPairs {Slot : Type} (halfLen : Slot → ℕ) :
    LocalClauseData Slot → List (Slot × ℕ)
  | .two s₁ l₁ s₂ l₂ _ _ =>
    [(s₁, armMark1 l₁), (s₁, armMark2 (halfLen s₁) l₁),
     (s₂, armMark1 l₂), (s₂, armMark2 (halfLen s₂) l₂)]
  | .three s₁ l₁ s₂ l₂ s₃ l₃ _ _ =>
    [(s₁, armMark1 l₁), (s₁, armMark2 (halfLen s₁) l₁),
     (s₂, armMark1 l₂), (s₂, armMark2 (halfLen s₂) l₂),
     (s₃, armMark1 l₃), (s₃, armMark2 (halfLen s₃) l₃)]

/-- Interior bounding box guaranteed to contain every cell clause's primary orange square `o₁`. -/
@[expose]
def cellO1Box : NBox := ⟨1300, 3900, 1300, 4700⟩

/-- Interior bounding box guaranteed to contain every top clause's primary orange square `o₁`. -/
@[expose]
def topO1Box : NBox := ⟨1300, 9660, 1300, 2820⟩

/-- Raw local clause list `rawCrossClauses`. -/
@[expose]
def rawCrossClauses : List (LocalClauseData CellSlot) := [
  -- SW2_a
  .two .hL 224 .i1 39
    (fin4 (1320, 2320) (1278, 2321) (1320, 2336) (1362, 2321))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- SW2_b
  .two .uB 58 .i1 159
    (fin4 (1960, 1320) (1959, 1278) (1944, 1320) (1959, 1362))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- SW3
  .three .hL 253 .uB 21 .i1 10
    (fin6 (1320, 1680) (1278, 1748) (1298, 1672) (1320, 1630) (1342, 1672) (1362, 1748))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [0, 1, 2, 3, 5, 4] | false, false, true => [0, 1, 2, 3, 4, 5]
      | false, true, false => [0, 1, 2, 3, 5, 4] | false, true, true => [0, 1, 2, 3, 4, 5]
      | true, false, false => [1, 2, 0, 3, 5, 4] | true, false, true => [1, 2, 0, 3, 4, 5]
      | true, true, false => [0, 1, 2, 3, 4, 5] | true, true, true => [1, 2, 3, 4, 0, 5]),
  -- SE2_ap
  .two .i2 105 .hR 43
    (fin4 (3880, 2320) (3838, 2321) (3880, 2336) (3922, 2321))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- SE2_b
  .two .uB 102 .i2 159
    (fin4 (3240, 1320) (3239, 1278) (3224, 1320) (3239, 1362))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- SE3
  .three .i2 132 .uB 139 .hR 14
    (fin6 (3880, 1680) (3838, 1748) (3858, 1672) (3880, 1630) (3902, 1672) (3922, 1748))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [2, 1, 0, 3, 5, 4] | false, false, true => [2, 1, 0, 3, 4, 5]
      | false, true, false => [0, 1, 2, 3, 4, 5] | false, true, true => [2, 1, 3, 4, 0, 5]
      | true, false, false => [0, 1, 2, 3, 5, 4] | true, false, true => [0, 1, 2, 3, 4, 5]
      | true, true, false => [0, 1, 2, 3, 5, 4] | true, true, true => [0, 1, 2, 3, 4, 5]),
  -- NE2_ap
  .two .i3 127 .hR 89
    (fin4 (3880, 3680) (3838, 3681) (3880, 3696) (3922, 3681))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- NE2_bp
  .two .i3 71 .uT 217
    (fin4 (3240, 4680) (3239, 4638) (3224, 4680) (3239, 4722))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- NE3
  .three .hR 116 .uT 180 .i3 98
    (fin6 (3880, 4320) (3922, 4252) (3902, 4328) (3880, 4370) (3858, 4328) (3838, 4252))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [0, 1, 2, 3, 4, 5] | false, false, true => [2, 1, 4, 3, 0, 5]
      | false, true, false => [2, 1, 0, 3, 5, 4] | false, true, true => [2, 1, 0, 3, 4, 5]
      | true, false, false => [0, 1, 3, 2, 5, 4] | true, false, true => [0, 1, 3, 2, 4, 5]
      | true, true, false => [0, 1, 2, 3, 5, 4] | true, true, true => [0, 1, 2, 3, 4, 5]),
  -- NW2_a
  .two .hL 178 .i4 17
    (fin4 (1320, 3680) (1278, 3681) (1320, 3696) (1362, 3681))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- NW2_bp
  .two .i4 71 .uT 261
    (fin4 (1960, 4680) (1959, 4638) (1944, 4680) (1959, 4722))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- NW3
  .three .i4 44 .uT 298 .hL 151
    (fin6 (1320, 4320) (1362, 4252) (1342, 4328) (1320, 4370) (1298, 4328) (1278, 4252))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [2, 1, 4, 3, 0, 5] | false, false, true => [0, 1, 2, 3, 4, 5]
      | false, true, false => [2, 1, 0, 3, 4, 5] | false, true, true => [2, 1, 0, 3, 4, 5]
      | true, false, false => [0, 1, 3, 2, 4, 5] | true, false, true => [0, 1, 3, 2, 4, 5]
      | true, true, false => [0, 1, 2, 3, 4, 5] | true, true, true => [0, 1, 2, 3, 4, 5]),
  -- a1_a2
  .two .i1 127 .i2 17
    (fin4 (2600, 2000) (2558, 2001) (2600, 2016) (2642, 2001))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- a2_a3
  .two .i2 71 .i3 159
    (fin4 (3240, 3000) (3239, 2958) (3224, 3000) (3239, 3042))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- a3_a4
  .two .i4 105 .i3 39
    (fin4 (2600, 4000) (2558, 4001) (2600, 4016) (2642, 4001))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- a4_a1
  .two .i1 71 .i4 159
    (fin4 (1960, 3000) (1959, 2958) (1944, 3000) (1959, 3042))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- c_low
  .three .i2 44 .mid 42 .i1 100
    (fin6 (2600, 2600) (2642, 2532) (2622, 2608) (2600, 2650) (2578, 2608) (2558, 2532))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [0, 1, 2, 3, 4, 5] | false, false, true => [2, 1, 4, 3, 0, 5]
      | false, true, false => [2, 1, 0, 3, 5, 4] | false, true, true => [2, 1, 0, 3, 4, 5]
      | true, false, false => [0, 1, 3, 2, 5, 4] | true, false, true => [0, 1, 3, 2, 4, 5]
      | true, true, false => [0, 1, 2, 3, 5, 4] | true, true, true => [0, 1, 2, 3, 4, 5]),
  -- c_high
  .three .i4 132 .mid 17 .i3 12
    (fin6 (2600, 3400) (2558, 3468) (2578, 3392) (2600, 3350) (2622, 3392) (2642, 3468))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [2, 1, 0, 3, 5, 4] | false, false, true => [2, 1, 0, 3, 4, 5]
      | false, true, false => [0, 1, 2, 3, 4, 5] | false, true, true => [2, 1, 3, 4, 0, 5]
      | true, false, false => [0, 1, 2, 3, 5, 4] | true, false, true => [0, 1, 2, 3, 4, 5]
      | true, true, false => [0, 1, 2, 3, 5, 4] | true, true, true => [0, 1, 2, 3, 4, 5])
]

/-- Raw local clause list `rawTapPosClauses`. -/
@[expose]
def rawTapPosClauses : List (LocalClauseData CellSlot) := [
  -- a_pos
  .two .hL 224 .mid 25
    (fin4 (1320, 2320) (1278, 2321) (1320, 2336) (1362, 2321))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- a_neg
  .two .mid 86 .hL 151
    (fin4 (1320, 4310) (1362, 4252) (1320, 4270) (1278, 4252))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_neg
  .two .mid 200 .hR 89
    (fin4 (3880, 3680) (3838, 3681) (3880, 3696) (3922, 3681))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_pos
  .two .mid 263 .hR 14
    (fin4 (3880, 1690) (3838, 1748) (3880, 1730) (3922, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [2, 1, 0, 3]),
  -- bp_neg
  .two .mid 114 .uT 261
    (fin4 (1960, 4680) (1959, 4638) (1944, 4680) (1959, 4722))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- bp_pos
  .two .uT 180 .mid 173
    (fin4 (3860, 4320) (3880, 4370) (3858, 4328) (3838, 4252))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [2, 1, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 2, 3])
]

/-- Raw local clause list `rawTapNegClauses`. -/
@[expose]
def rawTapNegClauses : List (LocalClauseData CellSlot) := [
  -- a_pos
  .two .hL 224 .mid 25
    (fin4 (1320, 2320) (1278, 2321) (1320, 2336) (1362, 2321))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- a_neg
  .two .mid 86 .hL 151
    (fin4 (1320, 4310) (1362, 4252) (1320, 4270) (1278, 4252))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_neg
  .two .mid 200 .hR 89
    (fin4 (3880, 3680) (3838, 3681) (3880, 3696) (3922, 3681))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_pos
  .two .mid 263 .hR 14
    (fin4 (3880, 1690) (3838, 1748) (3880, 1730) (3922, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [2, 1, 0, 3]),
  -- bp_neg
  .two .mid 113 .uT 261
    (fin4 (1960, 4680) (1959, 4638) (1944, 4680) (1959, 4722))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 3, 2]
      | true, false => [2, 1, 0, 3] | true, true => [0, 1, 2, 3]),
  -- bp_pos
  .two .uT 180 .mid 172
    (fin4 (3860, 4320) (3880, 4370) (3858, 4328) (3838, 4252))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [2, 1, 0, 3]
      | true, false => [0, 1, 3, 2] | true, true => [0, 1, 2, 3])
]

/-- Raw local clause list `rawPassClauses`. -/
@[expose]
def rawPassClauses : List (LocalClauseData CellSlot) := [
  -- a_pos
  .two .hL 224 .mid 25
    (fin4 (1320, 2320) (1278, 2321) (1320, 2336) (1362, 2321))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- a_neg
  .two .mid 86 .hL 151
    (fin4 (1320, 4310) (1362, 4252) (1320, 4270) (1278, 4252))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_neg
  .two .mid 200 .hR 89
    (fin4 (3880, 3680) (3838, 3681) (3880, 3696) (3922, 3681))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- ap_pos
  .two .mid 263 .hR 14
    (fin4 (3880, 1690) (3838, 1748) (3880, 1730) (3922, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [2, 1, 0, 3])
]

/-- Raw local clause list `rawTopClauses`. -/
@[expose]
def rawTopClauses : List (LocalClauseData TopSlot) := [
  -- u0_pos
  .two .u0 58 .blBot 169
    (fin4 (1960, 1320) (1959, 1278) (1944, 1320) (1959, 1362))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- u0_neg
  .two .u0 21 .blBot 10
    (fin4 (1340, 1680) (1320, 1630) (1342, 1672) (1362, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 3, 2] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [1, 2, 0, 3]),
  -- bl1
  .two .blBot 46 .blTop 239
    (fin4 (1960, 2440) (1959, 2398) (1944, 2440) (1959, 2482))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- bl2
  .two .blBot 89 .blTop 196
    (fin4 (3240, 2440) (3239, 2398) (3224, 2440) (3239, 2482))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [2, 1, 0, 3]),
  -- u1_pos
  .two .u1 58 .bm 175
    (fin4 (5160, 1320) (5159, 1278) (5144, 1320) (5159, 1362))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- u1_neg
  .two .u1 21 .bm 10
    (fin4 (4540, 1680) (4520, 1630) (4542, 1672) (4562, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 3, 2] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [1, 2, 0, 3]),
  -- u2_pos
  .two .u2 58 .brBot 169
    (fin4 (8360, 1320) (8359, 1278) (8344, 1320) (8359, 1362))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- u2_neg
  .two .u2 21 .brBot 10
    (fin4 (7740, 1680) (7720, 1630) (7742, 1672) (7762, 1748))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 3, 2] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [1, 2, 0, 3]),
  -- br1
  .two .brBot 46 .brTop 191
    (fin4 (8360, 2440) (8359, 2398) (8344, 2440) (8359, 2482))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [1, 2, 0, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [0, 1, 3, 2]),
  -- br2
  .two .brBot 89 .brTop 148
    (fin4 (9640, 2440) (9639, 2398) (9624, 2440) (9639, 2482))
    (fun v1 v2 ↦ match v1, v2 with
      | false, false => [0, 1, 2, 3] | false, true => [0, 1, 2, 3]
      | true, false => [0, 1, 2, 3] | true, true => [2, 1, 0, 3]),
  -- top3
  .three .blTop 120 .bm 70 .brTop 10
    (fin6 (5800, 2800) (5758, 2868) (5778, 2792) (5800, 2750) (5822, 2792) (5842, 2868))
    (fun v1 v2 v3 ↦ match v1, v2, v3 with
      | false, false, false => [0, 1, 2, 3, 4, 5] | false, false, true => [2, 1, 4, 3, 0, 5]
      | false, true, false => [2, 1, 0, 3, 5, 4] | false, true, true => [2, 1, 0, 3, 4, 5]
      | true, false, false => [0, 1, 3, 2, 5, 4] | true, false, true => [0, 1, 3, 2, 4, 5]
      | true, true, false => [0, 1, 2, 3, 5, 4] | true, true, true => [0, 1, 2, 3, 4, 5])
]

/-- Local clause list for each `CellKind`. -/
@[expose]
def cellClauses : CellKind → List (LocalClauseData CellSlot)
  | .cross => rawCrossClauses
  | .tapPos => rawTapPosClauses
  | .tapNeg => rawTapNegClauses
  | .pass => rawPassClauses

/-- Local clause list for a top-clause gadget. -/
@[expose]
def topClauses : List (LocalClauseData TopSlot) := rawTopClauses

/-- Every clause in `cellClauses k` passes `checkLocalClause`. -/
theorem cellClauses_valid (k : CellKind) :
    (cellClauses k).all (checkLocalClause (cellEnv k) allCellSlots cellO1Box) = true := by
  cases k <;> decide

/-- Every clause in `topClauses` passes `checkLocalClause`. -/
theorem topClauses_valid :
    topClauses.all (checkLocalClause topEnv allTopSlots topO1Box) = true := by
  decide

/-- Marked blue indices reserved on the East wall of `H` (used by `.hL` of cell `(col, row)`). -/
@[expose]
def hEastMarks : List ℕ := [75, 76, 88, 89, 111, 112, 126, 127]

/-- Marked blue indices reserved on the West wall of `H` (used by `.hR` of cell `(col - 1, row)`).
-/
@[expose]
def hWestMarks : List ℕ := [6, 7, 21, 22, 44, 45, 57, 58]

/-- Marked blue indices reserved on the North wall of `U` (used by `.uB` or `top`). -/
@[expose]
def uNorthMarks : List ℕ := [10, 11, 28, 29, 50, 51, 69, 70]

/-- Marked blue indices reserved on the South wall of `U` (used by `.uT` of cell `(col, row - 1)`).
-/
@[expose]
def uSouthMarks : List ℕ := [89, 90, 108, 109, 130, 131, 148, 149]

/-- All marked `(slot, blueIdx)` pairs across `cellClauses k` are pairwise distinct, and boundary
slots stay strictly inside their side-specific mark sets (`hEastMarks`, `hWestMarks`, `uNorthMarks`,
`uSouthMarks`). -/
theorem cellClauses_marks_nodup_and_sided (k : CellKind) :
    let ps := (cellClauses k).flatMap
      (LocalClauseData.markedPairs fun s ↦ templateHalfLen (cellSlotTemplate k s))
    ps.Nodup ∧
    (∀ m, (.hL, m) ∈ ps → m ∈ hEastMarks) ∧
    (∀ m, (.hR, m) ∈ ps → m ∈ hWestMarks) ∧
    (∀ m, (.uB, m) ∈ ps → m ∈ uNorthMarks) ∧
    (∀ m, (.uT, m) ∈ ps → m ∈ uSouthMarks) := by
  let ps := (cellClauses k).flatMap
    (LocalClauseData.markedPairs fun s ↦ templateHalfLen (cellSlotTemplate k s))
  have hnd : checkNoDup ps = true := by cases k <;> decide
  have hside : ps.all (fun x ↦
      match x.1 with
      | .hL => decide (x.2 ∈ hEastMarks)
      | .hR => decide (x.2 ∈ hWestMarks)
      | .uB => decide (x.2 ∈ uNorthMarks)
      | .uT => decide (x.2 ∈ uSouthMarks)
      | _ => true) = true := by
    cases k <;> decide
  rw [List.all_eq_true] at hside
  refine ⟨nodup_of_checkNoDup hnd, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · simpa using hside (.hL, m) hm
  · simpa using hside (.hR, m) hm
  · simpa using hside (.uB, m) hm
  · simpa using hside (.uT, m) hm

/-- All marked `(slot, blueIdx)` pairs across `topClauses` are pairwise distinct, and bottom `U`
slots (`u0, u1, u2`) stay strictly inside `uNorthMarks`. -/
theorem topClauses_marks_nodup_and_sided :
    let ps := topClauses.flatMap
      (LocalClauseData.markedPairs fun s ↦ templateHalfLen (topSlotTemplate s))
    ps.Nodup ∧
    (∀ m, (.u0, m) ∈ ps → m ∈ uNorthMarks) ∧
    (∀ m, (.u1, m) ∈ ps → m ∈ uNorthMarks) ∧
    (∀ m, (.u2, m) ∈ ps → m ∈ uNorthMarks) := by
  let ps := topClauses.flatMap
    (LocalClauseData.markedPairs fun s ↦ templateHalfLen (topSlotTemplate s))
  have hnd : checkNoDup ps = true := by decide
  have hside : ps.all (fun x ↦
      match x.1 with
      | .u0 => decide (x.2 ∈ uNorthMarks)
      | .u1 => decide (x.2 ∈ uNorthMarks)
      | .u2 => decide (x.2 ∈ uNorthMarks)
      | _ => true) = true := by
    decide
  rw [List.all_eq_true] at hside
  refine ⟨nodup_of_checkNoDup hnd, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · simpa using hside (.u0, m) hm
  · simpa using hside (.u1, m) hm
  · simpa using hside (.u2, m) hm

/-- East and West marked slots on `H` are disjoint. -/
theorem hEastMarks_disjoint_hWestMarks :
    ∀ m, m ∈ hEastMarks → m ∉ hWestMarks := by
  have h : hEastMarks.all (fun m ↦ !(decide (m ∈ hWestMarks))) = true := by decide
  rw [List.all_eq_true] at h
  intro m hm
  simpa using h m hm

/-- North and South marked slots on `U` are disjoint. -/
theorem uNorthMarks_disjoint_uSouthMarks :
    ∀ m, m ∈ uNorthMarks → m ∉ uSouthMarks := by
  have h : uNorthMarks.all (fun m ↦ !(decide (m ∈ uSouthMarks))) = true := by decide
  rw [List.all_eq_true] at h
  intro m hm
  simpa using h m hm

end LocalClauses

section HardnessTemplatesAPI

/-- Unpack `checkLocalClause` for a 2-arm clause into its semantic components. -/
theorem checkLocalClause_two_sound {Slot : Type} [DecidableEq Slot]
    {env : Slot → List LoopPiece} {allSlots : List Slot} {oBox : NBox}
    {s₁ s₂ : Slot} {l₁ l₂ : ℕ} {oranges : Fin 4 → ℕ × ℕ} {perms : Bool → Bool → List ℕ}
    (h : checkLocalClause env allSlots oBox (.two s₁ l₁ s₂ l₂ oranges perms) = true) :
    s₁ ≠ s₂ ∧
    l₁ < ((env s₁).map LoopPiece.len).sum ∧
    l₂ < ((env s₂).map LoopPiece.len).sum ∧
    checkClause2 (extractArmWindow (env s₁) l₁) (extractArmWindow (env s₂) l₂) oranges perms =
      true ∧
    checkOrangeHitsUnique (oranges 0) (env s₁) l₁ = true ∧
    checkOrangeHitsUnique (oranges 0) (env s₂) l₂ = true ∧
    (∀ s ∈ allSlots, s ≠ s₁ → s ≠ s₂ → checkOrangeDisjointLoop (oranges 0) (env s) = true) ∧
    oBox.contains (oranges 0) := by
  simp only [checkLocalClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hne, hl1⟩, hl2⟩, hc2⟩, hu1⟩, hu2⟩, hdisj⟩, hbox⟩
  refine ⟨hne, hl1, hl2, hc2, hu1, hu2, fun s hs h1 h2 ↦ ?_, hbox⟩
  have hds := hdisj s hs
  simpa [h1, h2] using hds

/-- Unpack `checkLocalClause` for a 3-arm clause into its semantic components. -/
theorem checkLocalClause_three_sound {Slot : Type} [DecidableEq Slot]
    {env : Slot → List LoopPiece} {allSlots : List Slot} {oBox : NBox}
    {s₁ s₂ s₃ : Slot} {l₁ l₂ l₃ : ℕ} {oranges : Fin 6 → ℕ × ℕ}
    {perms : Bool → Bool → Bool → List ℕ}
    (h : checkLocalClause env allSlots oBox (.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms) = true) :
    (s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃) ∧
    l₁ < ((env s₁).map LoopPiece.len).sum ∧
    l₂ < ((env s₂).map LoopPiece.len).sum ∧
    l₃ < ((env s₃).map LoopPiece.len).sum ∧
    checkClause3 (extractArmWindow (env s₁) l₁) (extractArmWindow (env s₂) l₂)
      (extractArmWindow (env s₃) l₃) oranges perms = true ∧
    checkOrangeHitsUnique (oranges 0) (env s₁) l₁ = true ∧
    checkOrangeHitsUnique (oranges 0) (env s₂) l₂ = true ∧
    checkOrangeHitsUnique (oranges 0) (env s₃) l₃ = true ∧
    (∀ s ∈ allSlots, s ≠ s₁ → s ≠ s₂ → s ≠ s₃ →
      checkOrangeDisjointLoop (oranges 0) (env s) = true) ∧
    oBox.contains (oranges 0) := by
  simp only [checkLocalClause, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hl1⟩, hl2⟩, hl3⟩, hc3⟩, hu1⟩, hu2⟩, hu3⟩, hdisj⟩, hbox⟩
  refine ⟨hne, hl1, hl2, hl3, hc3, hu1, hu2, hu3, fun s hs h1 h2 h3 ↦ ?_, hbox⟩
  have hds := hdisj s hs
  simpa [h1, h2, h3] using hds

/-- Marked-pair list equation for a 2-arm `LocalClauseData`. -/
theorem LocalClauseData.markedPairs_two {Slot : Type} (halfLen : Slot → ℕ)
    (s₁ : Slot) (l₁ : ℕ) (s₂ : Slot) (l₂ : ℕ) (oranges : Fin 4 → ℕ × ℕ)
    (perms : Bool → Bool → List ℕ) :
    (LocalClauseData.two s₁ l₁ s₂ l₂ oranges perms).markedPairs halfLen =
      [(s₁, armMark1 l₁), (s₁, armMark2 (halfLen s₁) l₁),
       (s₂, armMark1 l₂), (s₂, armMark2 (halfLen s₂) l₂)] := rfl

/-- Marked-pair list equation for a 3-arm `LocalClauseData`. -/
theorem LocalClauseData.markedPairs_three {Slot : Type} (halfLen : Slot → ℕ)
    (s₁ : Slot) (l₁ : ℕ) (s₂ : Slot) (l₂ : ℕ) (s₃ : Slot) (l₃ : ℕ)
    (oranges : Fin 6 → ℕ × ℕ) (perms : Bool → Bool → Bool → List ℕ) :
    (LocalClauseData.three s₁ l₁ s₂ l₂ s₃ l₃ oranges perms).markedPairs halfLen =
      [(s₁, armMark1 l₁), (s₁, armMark2 (halfLen s₁) l₁),
       (s₂, armMark1 l₂), (s₂, armMark2 (halfLen s₂) l₂),
       (s₃, armMark1 l₃), (s₃, armMark2 (halfLen s₃) l₃)] := rfl

/-- Bounding-box coordinate characterization for `cellO1Box`. -/
theorem cellO1Box_contains_iff (p : ℕ × ℕ) :
    cellO1Box.contains p ↔ 1300 ≤ p.1 ∧ p.1 ≤ 3900 ∧ 1300 ≤ p.2 ∧ p.2 ≤ 4700 := Iff.rfl

/-- Bounding-box coordinate characterization for `topO1Box`. -/
theorem topO1Box_contains_iff (p : ℕ × ℕ) :
    topO1Box.contains p ↔ 1300 ≤ p.1 ∧ p.1 ≤ 9660 ∧ 1300 ≤ p.2 ∧ p.2 ≤ 2820 := Iff.rfl

/-- `cellEnv` piece-list characterization. -/
theorem cellEnv_eq (k : CellKind) (s : CellSlot) :
    cellEnv k s =
      (templatePieces (cellSlotTemplate k s)).map
        (LoopPiece.shift (cellSlotShift s).1 (cellSlotShift s).2) := rfl

/-- `topEnv` piece-list characterization. -/
theorem topEnv_eq (s : TopSlot) :
    topEnv s =
      (templatePieces (topSlotTemplate s)).map
        (LoopPiece.shift (topSlotShift s).1 (topSlotShift s).2) := rfl

/-- Uniform interior bounding box for all cell-interior templates (`a1..a4, uCross, uTap*, d1..d4`).
-/
theorem templateBBox_cellInt_bounds (k : CellKind) (s : CellSlot)
    (hs : s = .i1 ∨ s = .i2 ∨ s = .i3 ∨ s = .i4 ∨ s = .mid) :
    let b := templateBBox (cellSlotTemplate k s)
    1341 ≤ b.xmin ∧ b.xmax ≤ 3859 ∧ 1341 ≤ b.ymin ∧ b.ymax ≤ 4659 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> cases k <;> decide

/-- Uniform interior bounding box for all top-interior templates (`blBot..brTop`). -/
theorem templateBBox_topInt_bounds (s : TopSlot)
    (hs : s = .blBot ∨ s = .blTop ∨ s = .bm ∨ s = .brBot ∨ s = .brTop) :
    let b := templateBBox (topSlotTemplate s)
    1341 ≤ b.xmin ∧ b.xmax ≤ 10040 ∧ 1341 ≤ b.ymin ∧ b.ymax ≤ 3040 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide


/-- Local Boolean evaluation of a `LocalClauseData` under slot assignment `f : Slot → Bool`. -/
@[expose]
def evalLocalClause {Slot : Type} (f : Slot → Bool) : LocalClauseData Slot → Bool
  | .two s₁ l₁ s₂ l₂ _ _ =>
    (if l₁ % 2 = 0 then f s₁ else !f s₁) || (if l₂ % 2 = 0 then f s₂ else !f s₂)
  | .three s₁ l₁ s₂ l₂ s₃ l₃ _ _ =>
    (if l₁ % 2 = 0 then f s₁ else !f s₁) || (if l₂ % 2 = 0 then f s₂ else !f s₂) ||
      (if l₃ % 2 = 0 then f s₃ else !f s₃)

/-- Equivalence between `cellClauses k` evaluation and the Boolean clauses of `CellKind`. -/
theorem cellClauses_eval_local_iff (k : CellKind) (f : CellSlot → Bool) :
    (∀ cl ∈ cellClauses k, evalLocalClause f cl = true) ↔
      let a := f .hL; let b := f .uB; let ap := f .hR; let bp := f .uT; let m := f .mid
      match k with
      | .cross =>
        (!f .i1 || a) = true ∧ (!f .i1 || b) = true ∧ (!a || !b || f .i1) = true ∧
        (!f .i2 || !ap) = true ∧ (!f .i2 || b) = true ∧ (ap || !b || f .i2) = true ∧
        (!f .i3 || !ap) = true ∧ (!f .i3 || !bp) = true ∧ (ap || bp || f .i3) = true ∧
        (!f .i4 || a) = true ∧ (!f .i4 || !bp) = true ∧ (!a || bp || f .i4) = true ∧
        (!f .i1 || !f .i2) = true ∧ (!f .i2 || !f .i3) = true ∧
        (!f .i3 || !f .i4) = true ∧ (!f .i4 || !f .i1) = true ∧
        (f .i1 || f .i2 || m) = true ∧ (!m || f .i3 || f .i4) = true
      | .tapPos =>
        (a || !m) = true ∧ (!a || m) = true ∧ (!ap || m) = true ∧ (ap || !m) = true ∧
        (!bp || m) = true ∧ (bp || !m) = true
      | .tapNeg =>
        (a || !m) = true ∧ (!a || m) = true ∧ (!ap || m) = true ∧ (ap || !m) = true ∧
        (!bp || !m) = true ∧ (bp || m) = true
      | .pass =>
        (a || !m) = true ∧ (!a || m) = true ∧ (!ap || m) = true ∧ (ap || !m) = true := by
  have h2 : ∀ a b : Bool, (a || b) = true ↔ (b || a) = true := by
    intro a b; cases a <;> cases b <;> decide
  have h3a : ∀ a b c : Bool, (a || b || c) = true ↔ (c || b || a) = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have h3b : ∀ a b c : Bool, (a || b || c) = true ↔ (c || a || b) = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  have h3c : ∀ a b c : Bool, (a || b || c) = true ↔ (b || c || a) = true := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  cases k
  · simp only [cellClauses, rawPassClauses, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalLocalClause, ↓reduceIte]
    constructor <;> rintro ⟨h1, h2', h3, h4⟩ <;>
      exact ⟨h1, (h2 _ _).mp h2', (h2 _ _).mp h3, (h2 _ _).mp h4⟩
  · simp only [cellClauses, rawTapPosClauses, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalLocalClause, ↓reduceIte]
    constructor <;> rintro ⟨h1, h2', h3, h4, h5, h6⟩ <;>
      exact ⟨h1, (h2 _ _).mp h2', (h2 _ _).mp h3, (h2 _ _).mp h4, (h2 _ _).mp h5, h6⟩
  · simp only [cellClauses, rawTapNegClauses, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalLocalClause, ↓reduceIte]
    constructor <;> rintro ⟨h1, h2', h3, h4, h5, h6⟩ <;>
      exact ⟨h1, (h2 _ _).mp h2', (h2 _ _).mp h3, (h2 _ _).mp h4, (h2 _ _).mp h5, h6⟩
  · simp only [cellClauses, rawCrossClauses, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, evalLocalClause, ↓reduceIte]
    constructor
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩
      exact ⟨(h2 _ _).mp c1, (h2 _ _).mp c2, c3, c4, (h2 _ _).mp c5, (h3a _ _ _).mp c6,
        c7, c8, c9, (h2 _ _).mp c10, c11, (h3a _ _ _).mp c12, c13, c14, (h2 _ _).mp c15,
        (h2 _ _).mp c16, (h3b _ _ _).mp c17, (h3c _ _ _).mp c18⟩
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩
      exact ⟨(h2 _ _).mpr c1, (h2 _ _).mpr c2, c3, c4, (h2 _ _).mpr c5, (h3a _ _ _).mpr c6,
        c7, c8, c9, (h2 _ _).mpr c10, c11, (h3a _ _ _).mpr c12, c13, c14, (h2 _ _).mpr c15,
        (h2 _ _).mpr c16, (h3b _ _ _).mpr c17, (h3c _ _ _).mpr c18⟩

/-- Equivalence between `topClauses` evaluation and the 11 top-clause Boolean constraints. -/
theorem topClauses_eval_local_iff (f : TopSlot → Bool) :
    (∀ cl ∈ topClauses, evalLocalClause f cl = true) ↔
      (f .u0 || !f .blBot) = true ∧ (!f .u0 || f .blBot) = true ∧
      (f .blBot || !f .blTop) = true ∧ (!f .blBot || f .blTop) = true ∧
      (f .u1 || !f .bm) = true ∧ (!f .u1 || f .bm) = true ∧
      (f .u2 || !f .brBot) = true ∧ (!f .u2 || f .brBot) = true ∧
      (f .brBot || !f .brTop) = true ∧ (!f .brBot || f .brTop) = true ∧
      (f .blTop || f .bm || f .brTop) = true := by
  simp only [topClauses, rawTopClauses, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, evalLocalClause, ↓reduceIte]
  exact Iff.rfl


/-- Evaluation equation for a 2-arm `LocalClauseData`. -/
theorem evalLocalClause_two {Slot : Type} (f : Slot → Bool) (s₁ : Slot) (l₁ : ℕ)
    (s₂ : Slot) (l₂ : ℕ) (os : Fin 4 → ℕ × ℕ) (ps : Bool → Bool → List ℕ) :
    evalLocalClause f (.two s₁ l₁ s₂ l₂ os ps) =
      ((if l₁ % 2 = 0 then f s₁ else !f s₁) || (if l₂ % 2 = 0 then f s₂ else !f s₂)) := rfl

/-- Evaluation equation for a 3-arm `LocalClauseData`. -/
theorem evalLocalClause_three {Slot : Type} (f : Slot → Bool) (s₁ : Slot) (l₁ : ℕ)
    (s₂ : Slot) (l₂ : ℕ) (s₃ : Slot) (l₃ : ℕ) (os : Fin 6 → ℕ × ℕ)
    (ps : Bool → Bool → Bool → List ℕ) :
    evalLocalClause f (.three s₁ l₁ s₂ l₂ s₃ l₃ os ps) =
      ((if l₁ % 2 = 0 then f s₁ else !f s₁) || (if l₂ % 2 = 0 then f s₂ else !f s₂) ||
        (if l₃ % 2 = 0 then f s₃ else !f s₃)) := rfl

/-- Template equation for `cellSlotTemplate` on `.i1`. -/
theorem cellSlotTemplate_i1 (k : CellKind) :
    cellSlotTemplate k .i1 = match k with | .cross => .a1 | _ => .d1 := rfl
/-- Template equation for `cellSlotTemplate` on `.i2`. -/
theorem cellSlotTemplate_i2 (k : CellKind) :
    cellSlotTemplate k .i2 = match k with | .cross => .a2 | _ => .d2 := rfl
/-- Template equation for `cellSlotTemplate` on `.i3`. -/
theorem cellSlotTemplate_i3 (k : CellKind) :
    cellSlotTemplate k .i3 = match k with | .cross => .a3 | _ => .d3 := rfl
/-- Template equation for `cellSlotTemplate` on `.i4`. -/
theorem cellSlotTemplate_i4 (k : CellKind) :
    cellSlotTemplate k .i4 = match k with | .cross => .a4 | _ => .d4 := rfl
/-- Template equation for `cellSlotTemplate` on `.mid`. -/
theorem cellSlotTemplate_mid (k : CellKind) :
    cellSlotTemplate k .mid =
      match k with | .cross => .uCross | .tapNeg => .uTapNeg | _ => .uTapPos := rfl

/-- Template equation for `topSlotTemplate` on `.blBot`. -/
theorem topSlotTemplate_blBot : topSlotTemplate .blBot = .blBot := rfl
/-- Template equation for `topSlotTemplate` on `.blTop`. -/
theorem topSlotTemplate_blTop : topSlotTemplate .blTop = .blTop := rfl
/-- Template equation for `topSlotTemplate` on `.bm`. -/
theorem topSlotTemplate_bm : topSlotTemplate .bm = .bm := rfl
/-- Template equation for `topSlotTemplate` on `.brBot`. -/
theorem topSlotTemplate_brBot : topSlotTemplate .brBot = .brBot := rfl
/-- Template equation for `topSlotTemplate` on `.brTop`. -/
theorem topSlotTemplate_brTop : topSlotTemplate .brTop = .brTop := rfl

/-- Shift equation for `cellSlotShift` on `.hL`. -/
theorem cellSlotShift_hL : cellSlotShift .hL = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.hR`. -/
theorem cellSlotShift_hR : cellSlotShift .hR = (3200, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.uB`. -/
theorem cellSlotShift_uB : cellSlotShift .uB = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.uT`. -/
theorem cellSlotShift_uT : cellSlotShift .uT = (0, 4000) := rfl
/-- Shift equation for `cellSlotShift` on `.i1`. -/
theorem cellSlotShift_i1 : cellSlotShift .i1 = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.i2`. -/
theorem cellSlotShift_i2 : cellSlotShift .i2 = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.i3`. -/
theorem cellSlotShift_i3 : cellSlotShift .i3 = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.i4`. -/
theorem cellSlotShift_i4 : cellSlotShift .i4 = (0, 0) := rfl
/-- Shift equation for `cellSlotShift` on `.mid`. -/
theorem cellSlotShift_mid : cellSlotShift .mid = (0, 0) := rfl

/-- Shift equation for `topSlotShift` on `.u0`. -/
theorem topSlotShift_u0 : topSlotShift .u0 = (0, 0) := rfl
/-- Shift equation for `topSlotShift` on `.u1`. -/
theorem topSlotShift_u1 : topSlotShift .u1 = (3200, 0) := rfl
/-- Shift equation for `topSlotShift` on `.u2`. -/
theorem topSlotShift_u2 : topSlotShift .u2 = (6400, 0) := rfl
/-- Shift equation for `topSlotShift` on `.blBot`. -/
theorem topSlotShift_blBot : topSlotShift .blBot = (0, 0) := rfl
/-- Shift equation for `topSlotShift` on `.blTop`. -/
theorem topSlotShift_blTop : topSlotShift .blTop = (0, 0) := rfl
/-- Shift equation for `topSlotShift` on `.bm`. -/
theorem topSlotShift_bm : topSlotShift .bm = (0, 0) := rfl
/-- Shift equation for `topSlotShift` on `.brBot`. -/
theorem topSlotShift_brBot : topSlotShift .brBot = (0, 0) := rfl
/-- Shift equation for `topSlotShift` on `.brTop`. -/
theorem topSlotShift_brTop : topSlotShift .brTop = (0, 0) := rfl

end HardnessTemplatesAPI

end Papers.arxiv_2503_02715
