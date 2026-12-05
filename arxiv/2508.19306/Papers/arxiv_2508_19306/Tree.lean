module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeroen Gardeyn, Tony Wauters, "A
   goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
   guillotine constraints", arXiv:2508.19306, https://arxiv.org/abs/2508.19306, DOI:
   https://doi.org/10.1016/j.ejor.2021.11.031. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19306.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rooted Guillotine Tree Solution Representation

Formalization of Section 3 (`main.tex:167-193`) and Section 5.4 (`main.tex:841-844`) of
`arXiv:2508.19306`: the coordinate-free rooted cutting-pattern tree with alternating vertical
and horizontal structure levels, its geometric coordinate realization, $k$-stage guillotine
correspondence, incomplete solutions `S = (C, E)`, and bin utilization bounds.

## Main definitions

* `PatternNode`: Rooted cutting-pattern tree with `item`, `leftover`, and `cut` (structure) nodes.
* `PatternNode.Valid`: Structural validity enforcing alternating vertical/horizontal cut
  orientations at each level and exact geometric tiling of each sub-rectangle.
* `PatternNode.realize`: Coordinate-free tree-to-coordinate realization in `ℝ × ℝ`.
* `IsKStageGuillotine`: $k$-stage guillotine cuttability (`main.tex:185-190`, Gilmore–Gomory 1965).
* `CuttingPattern`, `Solution`, `Solution.IsFeasible`, `Solution.ValidFor`,
  `Solution.utilization`: Cutting patterns, incomplete solutions, feasibility, and utilization.

## Main results

* `PatternNode.Valid.realize_guillotine` and `PatternNode.Valid.realize_pairwise_disjoint`:
  Every valid cutting-pattern tree satisfies the guillotine constraint and never allows overlapping
  items (`main.tex:180`, citing Fleszar 2013).
* `PatternNode.Valid.area_conservation`: Exact partition of sub-rectangle area into packed items
  and leftover nodes.
* `PatternNode.Valid.realize_kStage_of_depth_le`: Limiting tree structure depth to `k` enforces
  `k`-stage guillotine patterns (`main.tex:185-190`).
* `Solution.ValidFor.realize_feasible`: Every feasible valid solution realizes a feasible
  guillotine multi-bin packing.
* `Solution.ValidFor.utilization_bounds`: Bin utilization satisfies `0 ≤ γ ≤ 100`, achieving
  `100` if and only if no leftover nodes remain (`main.tex:841-844`).
-/

public section

namespace Papers.arxiv_2508_19306

private lemma list_sum_map_mul_left (a : ℝ) :
    ∀ l : List ℝ, (l.map fun x ↦ a * x).sum = a * l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_mul_left a xs]
    ring

/-- Rooted tree representation of a 2D guillotine cutting pattern (`main.tex:175-177`).
Leaves are either packed `item` nodes or `leftover` nodes; internal `cut` (structure) nodes
partition a sub-rectangle along `orientation` into child subtrees. -/
public inductive PatternNode where
  /-- Leaf node occupied by a packed rectangular item and its 90-degree rotation flag. -/
  | item (rect : Rect) (rotated : Bool)
  /-- Leaf node representing unused rectangular leftover space. -/
  | leftover (rect : Rect)
  /-- Internal structure node cutting `rect` along `orientation` into `children`. -/
  | cut (orientation : CutOrientation) (rect : Rect) (children : List PatternNode)

namespace PatternNode

/-- Dimensions `(width, height)` of the rectangular region represented by a node. -/
@[expose] public def rect : PatternNode → Rect
  | .item r rot => r.orient rot
  | .leftover r => r
  | .cut _ r _ => r

/-- Width of the rectangular region represented by a node. -/
@[expose] public def width (n : PatternNode) : ℝ := n.rect.width

/-- Height of the rectangular region represented by a node. -/
@[expose] public def height (n : PatternNode) : ℝ := n.rect.height

/-- Area of the rectangular region represented by a node. -/
@[expose] public def area (n : PatternNode) : ℝ := n.rect.area

@[simp] public theorem rect_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).rect = r.orient rot := rfl

@[simp] public theorem rect_leftover (r : Rect) :
    (PatternNode.leftover r).rect = r := rfl

@[simp] public theorem rect_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).rect = r := rfl

public theorem width_pos (n : PatternNode) : 0 < n.width := n.rect.width_pos

public theorem height_pos (n : PatternNode) : 0 < n.height := n.rect.height_pos

public theorem area_pos (n : PatternNode) : 0 < n.area := n.rect.area_pos

public theorem area_nonneg (n : PatternNode) : 0 ≤ n.area := n.rect.area_nonneg

@[simp] public theorem width_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).width = (r.orient rot).width := rfl

@[simp] public theorem width_leftover (r : Rect) :
    (PatternNode.leftover r).width = r.width := rfl

@[simp] public theorem width_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).width = r.width := rfl

@[simp] public theorem height_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).height = (r.orient rot).height := rfl

@[simp] public theorem height_leftover (r : Rect) :
    (PatternNode.leftover r).height = r.height := rfl

@[simp] public theorem height_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).height = r.height := rfl

public theorem width_eq_of_rect_eq {n₁ n₂ : PatternNode} (h : n₁.rect = n₂.rect) :
    n₁.width = n₂.width := by simp [width, h]

public theorem height_eq_of_rect_eq {n₁ n₂ : PatternNode} (h : n₁.rect = n₂.rect) :
    n₁.height = n₂.height := by simp [height, h]

public theorem area_eq_of_rect_eq {n₁ n₂ : PatternNode} (h : n₁.rect = n₂.rect) :
    n₁.area = n₂.area := by simp [area, h]

public theorem area_of_rect_eq {n : PatternNode} {r : Rect} (h : n.rect = r) :
    n.area = r.area := by simp [area, h]

mutual
  /-- List of all packed items (in original orientation) occurring in a cutting-pattern tree. -/
  @[expose] public def items : PatternNode → List Rect
    | .item r _ => [r]
    | .leftover _ => []
    | .cut _ _ cs => itemsList cs

  /-- Helper collecting items across a list of child nodes. -/
  @[expose] public def itemsList : List PatternNode → List Rect
    | [] => []
    | c :: cs => items c ++ itemsList cs
end

@[simp] public theorem items_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).items = [r] := rfl

@[simp] public theorem items_leftover (r : Rect) :
    (PatternNode.leftover r).items = [] := rfl

public theorem itemsList_eq_flatMap :
    ∀ cs : List PatternNode, itemsList cs = cs.flatMap items
  | [] => rfl
  | c :: cs => by simp [itemsList, itemsList_eq_flatMap cs]

@[simp] public theorem items_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).items = cs.flatMap items :=
  itemsList_eq_flatMap cs

mutual
  /-- List of all leftover rectangles occurring as leaves of a cutting-pattern tree. -/
  @[expose] public def leftovers : PatternNode → List Rect
    | .item _ _ => []
    | .leftover r => [r]
    | .cut _ _ cs => leftoversList cs

  /-- Helper collecting leftover rectangles across a list of child nodes. -/
  @[expose] public def leftoversList : List PatternNode → List Rect
    | [] => []
    | c :: cs => leftovers c ++ leftoversList cs
end

@[simp] public theorem leftovers_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).leftovers = [] := rfl

@[simp] public theorem leftovers_leftover (r : Rect) :
    (PatternNode.leftover r).leftovers = [r] := rfl

public theorem leftoversList_eq_flatMap :
    ∀ cs : List PatternNode, leftoversList cs = cs.flatMap leftovers
  | [] => rfl
  | c :: cs => by simp [leftoversList, leftoversList_eq_flatMap cs]

@[simp] public theorem leftovers_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).leftovers = cs.flatMap leftovers :=
  leftoversList_eq_flatMap cs

/-- A cutting-pattern tree is empty if it contains no packed items (`main.tex:292`). -/
@[expose] public def isEmpty (n : PatternNode) : Bool := n.items.isEmpty

public theorem isEmpty_eq_true_iff (n : PatternNode) : n.isEmpty = true ↔ n.items = [] :=
  List.isEmpty_iff

@[simp] public theorem isEmpty_leftover (r : Rect) :
    (PatternNode.leftover r).isEmpty = true := rfl

@[simp] public theorem isEmpty_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).isEmpty = false := rfl

mutual
  /-- Maximum number of nested cutting stages (structure levels) in a tree (`main.tex:189-190`). -/
  @[expose] public def structureDepth : PatternNode → ℕ
    | .item _ _ => 0
    | .leftover _ => 0
    | .cut _ _ cs => 1 + maxDepthList cs

  /-- Helper computing the maximum structure depth of a list of child nodes. -/
  @[expose] public def maxDepthList : List PatternNode → ℕ
    | [] => 0
    | c :: cs => max (structureDepth c) (maxDepthList cs)
end

@[simp] public theorem structureDepth_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).structureDepth = 0 := rfl

@[simp] public theorem structureDepth_leftover (r : Rect) :
    (PatternNode.leftover r).structureDepth = 0 := rfl

public theorem le_maxDepthList_of_mem :
    ∀ {cs : List PatternNode} {c : PatternNode}, c ∈ cs → c.structureDepth ≤ maxDepthList cs
  | [], _, hc => by simp at hc
  | a :: rest, c, hc => by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_maxDepthList_of_mem hmem) (le_max_right _ _)

mutual
  /-- Number of item and structure nodes eligible for ruin removal (`main.tex:250, 288`). -/
  @[expose] public def removableCount : PatternNode → ℕ
    | .item _ _ => 1
    | .leftover _ => 0
    | .cut _ _ cs => 1 + removableCountList cs

  /-- Helper summing `removableCount` across a list of child nodes. -/
  @[expose] public def removableCountList : List PatternNode → ℕ
    | [] => 0
    | c :: cs => removableCount c + removableCountList cs
end

@[simp] public theorem removableCount_item (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).removableCount = 1 := rfl

@[simp] public theorem removableCount_leftover (r : Rect) :
    (PatternNode.leftover r).removableCount = 0 := rfl

public theorem removableCountList_eq_sum :
    ∀ cs : List PatternNode, removableCountList cs = (cs.map removableCount).sum
  | [] => rfl
  | c :: cs => by simp [removableCountList, removableCountList_eq_sum cs]

@[simp] public theorem removableCount_cut (o : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut o r cs).removableCount = 1 + (cs.map removableCount).sum := by
  simp [removableCount, removableCountList_eq_sum]

mutual
  /-- Uniformly scale all rectangles in a cutting-pattern tree by `c > 0`. -/
  @[expose] public def scale (c : ℝ) (hc : 0 < c) : PatternNode → PatternNode
    | .item r rot => .item (r.scale c hc) rot
    | .leftover r => .leftover (r.scale c hc)
    | .cut o r cs => .cut o (r.scale c hc) (scaleList c hc cs)

  /-- Helper scaling a list of child nodes. -/
  @[expose] public def scaleList (c : ℝ) (hc : 0 < c) : List PatternNode → List PatternNode
    | [] => []
    | n :: ns => scale c hc n :: scaleList c hc ns
end

public theorem scaleList_eq_map (c : ℝ) (hc : 0 < c) :
    ∀ cs : List PatternNode, scaleList c hc cs = cs.map (scale c hc)
  | [] => rfl
  | n :: ns => by simp [scaleList, scaleList_eq_map c hc ns]

@[simp] public theorem rect_scale (c : ℝ) (hc : 0 < c) (n : PatternNode) :
    (n.scale c hc).rect = n.rect.scale c hc := by
  cases n with
  | item r rot => exact r.scale_orient c hc rot
  | leftover r => rfl
  | cut o r cs => rfl

@[simp] public theorem width_scale (c : ℝ) (hc : 0 < c) (n : PatternNode) :
    (n.scale c hc).width = c * n.width := by
  simp [width, rect_scale]

@[simp] public theorem height_scale (c : ℝ) (hc : 0 < c) (n : PatternNode) :
    (n.scale c hc).height = c * n.height := by
  simp [height, rect_scale]

public theorem items_scale (c : ℝ) (hc : 0 < c) (n : PatternNode) :
    (n.scale c hc).items = n.items.map (Rect.scale c hc) := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ (t.scale c hc).items = t.items.map (Rect.scale c hc))
    (motive_2 := fun cs ↦ itemsList (scaleList c hc cs) = (itemsList cs).map (Rect.scale c hc))
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ _ ih ↦ ih)
    rfl
    (fun a as iha ihas ↦ by simp [scaleList, itemsList, iha, ihas])
    n

public theorem leftovers_scale (c : ℝ) (hc : 0 < c) (n : PatternNode) :
    (n.scale c hc).leftovers = n.leftovers.map (Rect.scale c hc) := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ (t.scale c hc).leftovers = t.leftovers.map (Rect.scale c hc))
    (motive_2 := fun cs ↦
      leftoversList (scaleList c hc cs) = (leftoversList cs).map (Rect.scale c hc))
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ _ ih ↦ ih)
    rfl
    (fun a as iha ihas ↦ by simp [scaleList, leftoversList, iha, ihas])
    n

/-- Exact geometric tiling condition for the children of an internal cut node. -/
@[expose] public def DimsMatch (ori : CutOrientation) (r : Rect) (cs : List PatternNode) : Prop :=
  match ori with
  | .vertical =>
      (cs.map PatternNode.width).sum = r.width ∧ ∀ c ∈ cs, c.height = r.height
  | .horizontal =>
      (cs.map PatternNode.height).sum = r.height ∧ ∀ c ∈ cs, c.width = r.width

mutual
  /-- Structural validity of a cutting-pattern tree (`main.tex:175-180`):
  rotation flags respect `rotMode`, cut orientations alternate strictly across levels,
  and child sub-rectangles tile their parent rectangle exactly along `ori`. -/
  @[expose] public def Valid (rotMode : RotationMode) (eo : Option CutOrientation) :
      PatternNode → Prop
    | .item _ rot => rotMode = .fixed → rot = false
    | .leftover _ => True
    | .cut ori r cs =>
        (∀ o, eo = some o → ori = o) ∧
        cs ≠ [] ∧
        ValidList rotMode (some ori.flip) cs ∧
        DimsMatch ori r cs

  /-- Helper asserting `Valid` on every node in a child list. -/
  @[expose] public def ValidList (rotMode : RotationMode) (eo : Option CutOrientation) :
      List PatternNode → Prop
    | [] => True
    | c :: cs => Valid rotMode eo c ∧ ValidList rotMode eo cs
end

public theorem validList_iff (rotMode : RotationMode) (eo : Option CutOrientation) :
    ∀ cs : List PatternNode, ValidList rotMode eo cs ↔ ∀ c ∈ cs, c.Valid rotMode eo
  | [] => by simp [ValidList]
  | c :: cs => by
    simp only [ValidList, List.mem_cons, forall_eq_or_imp, validList_iff rotMode eo cs]

public theorem valid_item_iff (rotMode : RotationMode) (eo : Option CutOrientation)
    (r : Rect) (rot : Bool) :
    (PatternNode.item r rot).Valid rotMode eo ↔ (rotMode = .fixed → rot = false) := Iff.rfl

@[simp] public theorem valid_leftover (rotMode : RotationMode) (eo : Option CutOrientation)
    (r : Rect) : (PatternNode.leftover r).Valid rotMode eo := trivial

public theorem valid_cut_iff (rotMode : RotationMode) (eo : Option CutOrientation)
    (ori : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (PatternNode.cut ori r cs).Valid rotMode eo ↔
      (∀ o, eo = some o → ori = o) ∧ cs ≠ [] ∧
      (∀ c ∈ cs, c.Valid rotMode (some ori.flip)) ∧ DimsMatch ori r cs := by
  simp only [Valid, validList_iff]

/-- Induction principle for `PatternNode.Valid`. -/
public theorem Valid.recOn {rotMode : RotationMode}
    {motive : Option CutOrientation → PatternNode → Prop}
    (hitem : ∀ eo r rot, (rotMode = .fixed → rot = false) → motive eo (.item r rot))
    (hleft : ∀ eo r, motive eo (.leftover r))
    (hcut : ∀ eo ori r cs,
      (∀ o, eo = some o → ori = o) →
      cs ≠ [] →
      (∀ c ∈ cs, c.Valid rotMode (some ori.flip)) →
      DimsMatch ori r cs →
      (∀ c ∈ cs, motive (some ori.flip) c) →
      motive eo (.cut ori r cs)) :
    ∀ {eo : Option CutOrientation} {n : PatternNode}, n.Valid rotMode eo → motive eo n := by
  intro eo n hn
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ e, t.Valid rotMode e → motive e t)
    (motive_2 := fun ls ↦ ∀ e, ValidList rotMode e ls → ∀ c ∈ ls, motive e c)
    (fun r rot e h ↦ hitem e r rot h)
    (fun r e _ ↦ hleft e r)
    (fun ori r cs ih e h ↦ by
      rcases h with ⟨hori, hne, hch, hdims⟩
      exact hcut e ori r cs hori hne ((validList_iff ..).mp hch) hdims
        (ih (some ori.flip) hch))
    (fun _ _ _ hc ↦ by simp at hc)
    (fun c cs ihc ihcs e h a ha ↦ by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact ihc e h.1
      · exact ihcs e h.2 a hmem)
    n eo hn

public theorem Valid.weaken_expected {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) : n.Valid rotMode none := by
  cases n with
  | item r rot => exact h
  | leftover r => trivial
  | cut ori r cs =>
    rcases h with ⟨_, hne, hch, hdims⟩
    exact ⟨fun _ ho ↦ by simp at ho, hne, hch, hdims⟩

public theorem Valid.scale {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (c : ℝ) (hc : 0 < c) (h : n.Valid rotMode eo) :
    (n.scale c hc).Valid rotMode eo := by
  refine h.recOn (motive := fun e t ↦ (t.scale c hc).Valid rotMode e) ?_ ?_ ?_
  · intro _ _ _ hrot; exact hrot
  · intro _ _; trivial
  · intro e ori r cs hori hne _ hdims ih
    rw [PatternNode.scale, valid_cut_iff]
    refine ⟨hori, ?_, ?_, ?_⟩
    · rw [scaleList_eq_map]
      simpa using hne
    · intro x hx
      rw [scaleList_eq_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ih y hy
    · cases ori with
      | vertical =>
        refine ⟨?_, ?_⟩
        · rw [scaleList_eq_map, List.map_map]
          have hmap : cs.map (PatternNode.width ∘ PatternNode.scale c hc) =
              (cs.map PatternNode.width).map (fun w ↦ c * w) := by
            rw [List.map_map]
            exact List.map_congr_left fun x _ ↦ width_scale c hc x
          rw [hmap, list_sum_map_mul_left, hdims.1, Rect.scale_width]
        · intro x hx
          rw [scaleList_eq_map, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [height_scale, hdims.2 y hy, Rect.scale_height]
      | horizontal =>
        refine ⟨?_, ?_⟩
        · rw [scaleList_eq_map, List.map_map]
          have hmap : cs.map (PatternNode.height ∘ PatternNode.scale c hc) =
              (cs.map PatternNode.height).map (fun h ↦ c * h) := by
            rw [List.map_map]
            exact List.map_congr_left fun x _ ↦ height_scale c hc x
          rw [hmap, list_sum_map_mul_left, hdims.1, Rect.scale_height]
        · intro x hx
          rw [scaleList_eq_map, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [width_scale, hdims.2 y hy, Rect.scale_width]

/-! ### Coordinate realization and guillotine soundness (`main.tex:180`) -/

mutual
  /-- Compute concrete 2D lower-left placements of all item leaves inside `[x₀, x₀ + W] ×
  [y₀, y₀ + H]` from a coordinate-free cutting-pattern tree (`main.tex:180-183`). -/
  @[expose] public def realize (x₀ y₀ : ℝ) : PatternNode → List Placement
    | .item r rot => [⟨x₀, y₀, r, rot⟩]
    | .leftover _ => []
    | .cut .vertical _ cs => realizeV x₀ y₀ cs
    | .cut .horizontal _ cs => realizeH x₀ y₀ cs

  /-- Realize children laid out side-by-side along the horizontal axis (vertical cuts). -/
  @[expose] public def realizeV (x₀ y₀ : ℝ) : List PatternNode → List Placement
    | [] => []
    | c :: cs => realize x₀ y₀ c ++ realizeV (x₀ + c.width) y₀ cs

  /-- Realize children stacked bottom-to-top along the vertical axis (horizontal cuts). -/
  @[expose] public def realizeH (x₀ y₀ : ℝ) : List PatternNode → List Placement
    | [] => []
    | c :: cs => realize x₀ y₀ c ++ realizeH x₀ (y₀ + c.height) cs
end

/-- Realizing a cutting-pattern tree places exactly the items listed by `PatternNode.items`. -/
public theorem realize_items_eq (n : PatternNode) (x₀ y₀ : ℝ) :
    (n.realize x₀ y₀).map Placement.item = n.items := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ x y, (t.realize x y).map Placement.item = t.items)
    (motive_2 := fun cs ↦
      (∀ x y, (realizeV x y cs).map Placement.item = itemsList cs) ∧
      (∀ x y, (realizeH x y cs).map Placement.item = itemsList cs))
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun o _ _ ih x y ↦ by
      cases o with
      | vertical => exact ih.1 x y
      | horizontal => exact ih.2 x y)
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    (fun c cs ihc ihcs ↦
      ⟨fun x y ↦ by simp [realizeV, itemsList, ihc, ihcs.1],
       fun x y ↦ by simp [realizeH, itemsList, ihc, ihcs.2]⟩)
    n x₀ y₀

private lemma sum_widths_pos :
    ∀ {cs : List PatternNode}, cs ≠ [] → 0 < (cs.map PatternNode.width).sum
  | [], h => absurd rfl h
  | [c], _ => by simpa using c.width_pos
  | c :: d :: rest, _ => by
    have h1 := c.width_pos
    have h2 := sum_widths_pos (cs := d :: rest) (List.cons_ne_nil _ _)
    simp only [List.map_cons, List.sum_cons] at h2 ⊢
    linarith

private lemma sum_heights_pos :
    ∀ {cs : List PatternNode}, cs ≠ [] → 0 < (cs.map PatternNode.height).sum
  | [], h => absurd rfl h
  | [c], _ => by simpa using c.height_pos
  | c :: d :: rest, _ => by
    have h1 := c.height_pos
    have h2 := sum_heights_pos (cs := d :: rest) (List.cons_ne_nil _ _)
    simp only [List.map_cons, List.sum_cons] at h2 ⊢
    linarith

private lemma realizeV_guillotine :
    ∀ (cs : List PatternNode) (x₀ y₀ H : ℝ),
      cs ≠ [] →
      (∀ c ∈ cs, c.height = H) →
      (∀ c ∈ cs, ∀ x y : ℝ, IsGuillotineCuttable x y c.width c.height (c.realize x y)) →
      IsGuillotineCuttable x₀ y₀ (cs.map PatternNode.width).sum H (realizeV x₀ y₀ cs)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [c], x₀, y₀, H, _, hh, hguil => by
    have hcH : c.height = H := hh c (List.mem_singleton_self c)
    have h1 := hguil c (List.mem_singleton_self c) x₀ y₀
    rw [hcH] at h1
    simpa [realizeV] using h1
  | c :: d :: rest, x₀, y₀, H, _, hh, hguil => by
    have hcH : c.height = H := hh c (List.mem_cons_self ..)
    have hrest_pos : 0 < ((d :: rest).map PatternNode.width).sum :=
      sum_widths_pos (List.cons_ne_nil _ _)
    have hx₁ : x₀ < x₀ + c.width := by linarith [c.width_pos]
    have hx₂ : x₀ + c.width < x₀ + ((c :: d :: rest).map PatternNode.width).sum := by
      simp only [List.map_cons, List.sum_cons] at hrest_pos ⊢
      linarith
    have h1 : IsGuillotineCuttable x₀ y₀ (x₀ + c.width - x₀) H (c.realize x₀ y₀) := by
      have hg := hguil c (List.mem_cons_self ..) x₀ y₀
      rw [hcH] at hg
      simpa only [add_sub_cancel_left] using hg
    have h2 : IsGuillotineCuttable (x₀ + c.width) y₀
        (x₀ + ((c :: d :: rest).map PatternNode.width).sum - (x₀ + c.width)) H
        (realizeV (x₀ + c.width) y₀ (d :: rest)) := by
      have ih := realizeV_guillotine (d :: rest) (x₀ + c.width) y₀ H (List.cons_ne_nil _ _)
        (fun x hx ↦ hh x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hguil x (List.mem_cons_of_mem _ hx))
      have hw : x₀ + ((c :: d :: rest).map PatternNode.width).sum - (x₀ + c.width) =
          ((d :: rest).map PatternNode.width).sum := by
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hw]
      exact ih
    exact .vcut (xCut := x₀ + c.width) hx₁ hx₂ (List.Perm.refl _) h1 h2

private lemma realizeH_guillotine :
    ∀ (cs : List PatternNode) (x₀ y₀ W : ℝ),
      cs ≠ [] →
      (∀ c ∈ cs, c.width = W) →
      (∀ c ∈ cs, ∀ x y : ℝ, IsGuillotineCuttable x y c.width c.height (c.realize x y)) →
      IsGuillotineCuttable x₀ y₀ W (cs.map PatternNode.height).sum (realizeH x₀ y₀ cs)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [c], x₀, y₀, W, _, hw, hguil => by
    have hcW : c.width = W := hw c (List.mem_singleton_self c)
    have h1 := hguil c (List.mem_singleton_self c) x₀ y₀
    rw [hcW] at h1
    simpa [realizeH] using h1
  | c :: d :: rest, x₀, y₀, W, _, hw, hguil => by
    have hcW : c.width = W := hw c (List.mem_cons_self ..)
    have hrest_pos : 0 < ((d :: rest).map PatternNode.height).sum :=
      sum_heights_pos (List.cons_ne_nil _ _)
    have hy₁ : y₀ < y₀ + c.height := by linarith [c.height_pos]
    have hy₂ : y₀ + c.height < y₀ + ((c :: d :: rest).map PatternNode.height).sum := by
      simp only [List.map_cons, List.sum_cons] at hrest_pos ⊢
      linarith
    have h1 : IsGuillotineCuttable x₀ y₀ W (y₀ + c.height - y₀) (c.realize x₀ y₀) := by
      have hg := hguil c (List.mem_cons_self ..) x₀ y₀
      rw [hcW] at hg
      simpa only [add_sub_cancel_left] using hg
    have h2 : IsGuillotineCuttable x₀ (y₀ + c.height) W
        (y₀ + ((c :: d :: rest).map PatternNode.height).sum - (y₀ + c.height))
        (realizeH x₀ (y₀ + c.height) (d :: rest)) := by
      have ih := realizeH_guillotine (d :: rest) x₀ (y₀ + c.height) W (List.cons_ne_nil _ _)
        (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hguil x (List.mem_cons_of_mem _ hx))
      have hh : y₀ + ((c :: d :: rest).map PatternNode.height).sum - (y₀ + c.height) =
          ((d :: rest).map PatternNode.height).sum := by
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hh]
      exact ih
    exact .hcut (yCut := y₀ + c.height) hy₁ hy₂ (List.Perm.refl _) h1 h2

/-- Soundness of the rooted cutting-pattern tree (`main.tex:180`, citing Fleszar 2013):
every valid cutting-pattern tree realizes a guillotine-cuttable layout. -/
public theorem Valid.realize_guillotine {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) (x₀ y₀ : ℝ) :
    IsGuillotineCuttable x₀ y₀ n.width n.height (n.realize x₀ y₀) := by
  refine h.recOn (motive := fun _ t ↦
    ∀ x y : ℝ, IsGuillotineCuttable x y t.width t.height (t.realize x y)) ?_ ?_ ?_ x₀ y₀
  · intro _ r rot _ x y
    exact .single x y (r.orient rot).width (r.orient rot).height ⟨x, y, r, rot⟩
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro _ r x y
    exact .empty x y r.width r.height r.width_pos r.height_pos
  · intro _ ori r cs _ hne _ hdims ih x y
    cases ori with
    | vertical =>
      change IsGuillotineCuttable x y r.width r.height (realizeV x y cs)
      rw [← hdims.1]
      exact realizeV_guillotine cs x y r.height hne hdims.2 ih
    | horizontal =>
      change IsGuillotineCuttable x y r.width r.height (realizeH x y cs)
      rw [← hdims.1]
      exact realizeH_guillotine cs x y r.width hne hdims.2 ih

/-- Every valid cutting-pattern tree never allows overlapping items (`main.tex:180`). -/
public theorem Valid.realize_pairwise_disjoint {rotMode : RotationMode}
    {eo : Option CutOrientation} {n : PatternNode} (h : n.Valid rotMode eo) (x₀ y₀ : ℝ) :
    (n.realize x₀ y₀).Pairwise fun p q ↦ Disjoint p.openBox q.openBox :=
  (h.realize_guillotine x₀ y₀).pairwise_disjoint

/-- Every item placed by realizing a valid cutting-pattern tree lies inside its enclosing region. -/
public theorem Valid.realize_insideRegion {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) (x₀ y₀ : ℝ) :
    ∀ p ∈ n.realize x₀ y₀, p.InsideRegion x₀ y₀ n.width n.height :=
  (h.realize_guillotine x₀ y₀).insideRegion

private lemma realizeV_respects_mode (rotMode : RotationMode) :
    ∀ (cs : List PatternNode) (x₀ y₀ : ℝ),
      (∀ c ∈ cs, ∀ x y : ℝ, ∀ p ∈ c.realize x y, rotMode = .fixed → p.rotated = false) →
      ∀ p ∈ realizeV x₀ y₀ cs, rotMode = .fixed → p.rotated = false
  | [], _, _, _, p, hp => by simp [realizeV] at hp
  | c :: rest, x₀, y₀, hch, p, hp => by
    simp only [realizeV, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hch c (List.mem_cons_self ..) x₀ y₀ p h1
    · exact realizeV_respects_mode rotMode rest (x₀ + c.width) y₀
        (fun x hx ↦ hch x (List.mem_cons_of_mem _ hx)) p h2

private lemma realizeH_respects_mode (rotMode : RotationMode) :
    ∀ (cs : List PatternNode) (x₀ y₀ : ℝ),
      (∀ c ∈ cs, ∀ x y : ℝ, ∀ p ∈ c.realize x y, rotMode = .fixed → p.rotated = false) →
      ∀ p ∈ realizeH x₀ y₀ cs, rotMode = .fixed → p.rotated = false
  | [], _, _, _, p, hp => by simp [realizeH] at hp
  | c :: rest, x₀, y₀, hch, p, hp => by
    simp only [realizeH, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hch c (List.mem_cons_self ..) x₀ y₀ p h1
    · exact realizeH_respects_mode rotMode rest x₀ (y₀ + c.height)
        (fun x hx ↦ hch x (List.mem_cons_of_mem _ hx)) p h2

/-- Realizing a valid cutting-pattern tree respects the rotation mode `rotMode`. -/
public theorem Valid.realize_respects_mode {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) (x₀ y₀ : ℝ) :
    ∀ p ∈ n.realize x₀ y₀, rotMode = .fixed → p.rotated = false := by
  refine h.recOn (motive := fun _ t ↦
    ∀ x y : ℝ, ∀ p ∈ t.realize x y, rotMode = .fixed → p.rotated = false) ?_ ?_ ?_ x₀ y₀
  · intro _ r rot hrot x y p hp hfix
    rw [List.mem_singleton.mp hp]
    exact hrot hfix
  · intro _ _ _ _ p hp
    simp [realize] at hp
  · intro _ ori _ cs _ _ _ _ ih x y
    cases ori with
    | vertical => exact realizeV_respects_mode rotMode cs x y ih
    | horizontal => exact realizeH_respects_mode rotMode cs x y ih

private lemma sum_area_children_vertical (H : ℝ) :
    ∀ (cs : List PatternNode), (∀ c ∈ cs, c.height = H) →
      (cs.map PatternNode.area).sum = (cs.map PatternNode.width).sum * H
  | [], _ => by simp
  | c :: rest, hh => by
    have hc : c.height = H := hh c (List.mem_cons_self ..)
    have ih := sum_area_children_vertical H rest (fun x hx ↦ hh x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    have hca : c.area = c.width * H := by
      change c.rect.width * c.rect.height = c.rect.width * H
      rw [← hc]
      rfl
    rw [hca, ih]
    ring

private lemma sum_area_children_horizontal (W : ℝ) :
    ∀ (cs : List PatternNode), (∀ c ∈ cs, c.width = W) →
      (cs.map PatternNode.area).sum = W * (cs.map PatternNode.height).sum
  | [], _ => by simp
  | c :: rest, hw => by
    have hc : c.width = W := hw c (List.mem_cons_self ..)
    have ih := sum_area_children_horizontal W rest (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    have hca : c.area = W * c.height := by
      change c.rect.width * c.rect.height = W * c.rect.height
      rw [← hc]
      rfl
    rw [hca, ih]
    ring

private lemma sum_map_flatMap {α β : Type*} (f : α → List β) (g : β → ℝ) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum
  | [] => by simp
  | a :: as => by simp [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap f g as]

/-- Exact area conservation for any valid cutting-pattern tree:
the sum of item areas plus the sum of leftover areas equals the total region area. -/
public theorem Valid.area_conservation {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) :
    (n.items.map Rect.area).sum + (n.leftovers.map Rect.area).sum = n.area := by
  refine h.recOn (motive := fun _ t ↦
    (t.items.map Rect.area).sum + (t.leftovers.map Rect.area).sum = t.area) ?_ ?_ ?_
  · intro _ r rot _
    simp [area, Rect.area_orient]
  · intro _ r
    simp [area]
  · intro _ ori r cs _ _ _ hdims ih
    simp only [items_cut, leftovers_cut, sum_map_flatMap, area, rect_cut]
    have hcombine : ∀ (l : List PatternNode),
        (∀ c ∈ l, (c.items.map Rect.area).sum + (c.leftovers.map Rect.area).sum = c.area) →
        (l.map fun c ↦ (c.items.map Rect.area).sum).sum +
          (l.map fun c ↦ (c.leftovers.map Rect.area).sum).sum =
        (l.map PatternNode.area).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ihas =>
        have ha := hl a (List.mem_cons_self ..)
        have has := ihas (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]
        linarith
    rw [hcombine cs ih]
    cases ori with
    | vertical =>
      rw [sum_area_children_vertical r.height cs hdims.2, hdims.1]
      rfl
    | horizontal =>
      rw [sum_area_children_horizontal r.width cs hdims.2, hdims.1]
      rfl

/-! ### Multi-stage guillotine correspondence (`main.tex:185-190`) -/

/-- Recursive predicate expressing that a list of vertical strips `(w_i, ps_i)` starting at `x₀`
with height `H` each satisfy a predicate `P` on `[x_i, x_i + w_i] × [y₀, y₀ + H]`. -/
@[expose] public def VerticalStrips (P : ℝ → ℝ → ℝ → ℝ → List Placement → Prop) :
    ℝ → ℝ → ℝ → List (ℝ × List Placement) → Prop
  | _, _, _, [] => True
  | x₀, y₀, H, (w, ps) :: rest =>
      0 < w ∧ P x₀ y₀ w H ps ∧ VerticalStrips P (x₀ + w) y₀ H rest

/-- Recursive predicate expressing that a list of horizontal strips `(h_i, ps_i)` starting at `y₀`
with width `W` each satisfy a predicate `P` on `[x₀, x₀ + W] × [y_i, y_i + h_i]`. -/
@[expose] public def HorizontalStrips (P : ℝ → ℝ → ℝ → ℝ → List Placement → Prop) :
    ℝ → ℝ → ℝ → List (ℝ × List Placement) → Prop
  | _, _, _, [] => True
  | x₀, y₀, W, (h, ps) :: rest =>
      0 < h ∧ P x₀ y₀ W h ps ∧ HorizontalStrips P x₀ (y₀ + h) W rest

/-- $k$-stage guillotine cuttability (`main.tex:185-190`, Gilmore–Gomory 1965):
at stage `0`, the rectangle is either empty or holds a single item; at stage `k + 1`, the
rectangle either already uses `≤ k` stages or is partitioned by parallel vertical (resp.
horizontal) cuts into strips each cuttable in `≤ k` stages starting in the perpendicular
orientation. -/
@[expose] public def IsKStageGuillotine :
    ℕ → Option CutOrientation → ℝ → ℝ → ℝ → ℝ → List Placement → Prop
  | 0, _, x₀, y₀, W, H, ps =>
      (ps = [] ∧ 0 < W ∧ 0 < H) ∨ (∃ p, ps = [p] ∧ p.InsideRegion x₀ y₀ W H)
  | k + 1, eo, x₀, y₀, W, H, ps =>
      IsKStageGuillotine k eo x₀ y₀ W H ps ∨
      ((∀ o, eo = some o → o = .vertical) ∧
        ∃ slices : List (ℝ × List Placement),
          slices ≠ [] ∧ (slices.map Prod.fst).sum = W ∧ ps.Perm (slices.flatMap Prod.snd) ∧
          VerticalStrips (IsKStageGuillotine k (some .horizontal)) x₀ y₀ H slices) ∨
      ((∀ o, eo = some o → o = .horizontal) ∧
        ∃ slices : List (ℝ × List Placement),
          slices ≠ [] ∧ (slices.map Prod.fst).sum = H ∧ ps.Perm (slices.flatMap Prod.snd) ∧
          HorizontalStrips (IsKStageGuillotine k (some .vertical)) x₀ y₀ W slices)

private lemma verticalStrips_mono {P Q : ℝ → ℝ → ℝ → ℝ → List Placement → Prop}
    (hPQ : ∀ x y w h ps, P x y w h ps → Q x y w h ps) :
    ∀ {x₀ y₀ H : ℝ} {slices : List (ℝ × List Placement)},
      VerticalStrips P x₀ y₀ H slices → VerticalStrips Q x₀ y₀ H slices
  | _, _, _, [], _ => trivial
  | _, _, _, (_, _) :: _, ⟨hw, hp, hrest⟩ => ⟨hw, hPQ _ _ _ _ _ hp, verticalStrips_mono hPQ hrest⟩

private lemma horizontalStrips_mono {P Q : ℝ → ℝ → ℝ → ℝ → List Placement → Prop}
    (hPQ : ∀ x y w h ps, P x y w h ps → Q x y w h ps) :
    ∀ {x₀ y₀ W : ℝ} {slices : List (ℝ × List Placement)},
      HorizontalStrips P x₀ y₀ W slices → HorizontalStrips Q x₀ y₀ W slices
  | _, _, _, [], _ => trivial
  | _, _, _, (_, _) :: _, ⟨hh, hp, hrest⟩ => ⟨hh, hPQ _ _ _ _ _ hp, horizontalStrips_mono hPQ hrest⟩

/-- Increasing the stage budget preserves `k`-stage guillotine cuttability. -/
public theorem IsKStageGuillotine.mono {k₁ k₂ : ℕ} {eo : Option CutOrientation}
    {x₀ y₀ W H : ℝ} {ps : List Placement}
    (hk : k₁ ≤ k₂) (h : IsKStageGuillotine k₁ eo x₀ y₀ W H ps) :
    IsKStageGuillotine k₂ eo x₀ y₀ W H ps := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => exact h
  | succ m ih =>
    have hsucc : k₁ + (m + 1) = (k₁ + m) + 1 := by omega
    rw [hsucc]
    exact Or.inl ih

private lemma verticalStrips_sum_pos :
    ∀ {x₀ y₀ H : ℝ} {slices : List (ℝ × List Placement)},
      slices ≠ [] →
      VerticalStrips IsGuillotineCuttable x₀ y₀ H slices →
      0 < (slices.map Prod.fst).sum
  | _, _, _, [], hne, _ => absurd rfl hne
  | _, _, _, [(w, _)], _, ⟨hw, _, _⟩ => by simpa using hw
  | x₀, y₀, H, (w, _) :: b :: rest, _, ⟨hw, _, hrest⟩ => by
    have h2 := verticalStrips_sum_pos (slices := b :: rest) (List.cons_ne_nil _ _) hrest
    simp only [List.map_cons, List.sum_cons] at h2 ⊢
    linarith

private lemma horizontalStrips_sum_pos :
    ∀ {x₀ y₀ W : ℝ} {slices : List (ℝ × List Placement)},
      slices ≠ [] →
      HorizontalStrips IsGuillotineCuttable x₀ y₀ W slices →
      0 < (slices.map Prod.fst).sum
  | _, _, _, [], hne, _ => absurd rfl hne
  | _, _, _, [(h, _)], _, ⟨hh, _, _⟩ => by simpa using hh
  | x₀, y₀, W, (h, _) :: b :: rest, _, ⟨hh, _, hrest⟩ => by
    have h2 := horizontalStrips_sum_pos (slices := b :: rest) (List.cons_ne_nil _ _) hrest
    simp only [List.map_cons, List.sum_cons] at h2 ⊢
    linarith

private lemma verticalStrips_toGuillotine :
    ∀ {x₀ y₀ H : ℝ} {slices : List (ℝ × List Placement)},
      slices ≠ [] →
      VerticalStrips IsGuillotineCuttable x₀ y₀ H slices →
      IsGuillotineCuttable x₀ y₀ (slices.map Prod.fst).sum H (slices.flatMap Prod.snd)
  | _, _, _, [], hne, _ => absurd rfl hne
  | x₀, y₀, H, [(w, ps)], _, ⟨_, hps, _⟩ => by
    simpa using hps
  | x₀, y₀, H, (w, ps) :: b :: rest, _, ⟨hw, hps, hrest⟩ => by
    have hrest_pos := verticalStrips_sum_pos (List.cons_ne_nil _ _) hrest
    have hx₁ : x₀ < x₀ + w := by linarith
    have hx₂ : x₀ + w < x₀ + (((w, ps) :: b :: rest).map Prod.fst).sum := by
      simp only [List.map_cons, List.sum_cons] at hrest_pos ⊢
      linarith
    have h1 : IsGuillotineCuttable x₀ y₀ (x₀ + w - x₀) H ps := by
      simpa only [add_sub_cancel_left] using hps
    have h2 : IsGuillotineCuttable (x₀ + w) y₀
        (x₀ + (((w, ps) :: b :: rest).map Prod.fst).sum - (x₀ + w)) H
        ((b :: rest).flatMap Prod.snd) := by
      have ih := verticalStrips_toGuillotine (List.cons_ne_nil _ _) hrest
      have hw' : x₀ + (((w, ps) :: b :: rest).map Prod.fst).sum - (x₀ + w) =
          ((b :: rest).map Prod.fst).sum := by
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hw']
      exact ih
    exact .vcut (xCut := x₀ + w) hx₁ hx₂ (List.Perm.refl _) h1 h2

private lemma horizontalStrips_toGuillotine :
    ∀ {x₀ y₀ W : ℝ} {slices : List (ℝ × List Placement)},
      slices ≠ [] →
      HorizontalStrips IsGuillotineCuttable x₀ y₀ W slices →
      IsGuillotineCuttable x₀ y₀ W (slices.map Prod.fst).sum (slices.flatMap Prod.snd)
  | _, _, _, [], hne, _ => absurd rfl hne
  | x₀, y₀, W, [(h, ps)], _, ⟨_, hps, _⟩ => by
    simpa using hps
  | x₀, y₀, W, (h, ps) :: b :: rest, _, ⟨hh, hps, hrest⟩ => by
    have hrest_pos := horizontalStrips_sum_pos (List.cons_ne_nil _ _) hrest
    have hy₁ : y₀ < y₀ + h := by linarith
    have hy₂ : y₀ + h < y₀ + (((h, ps) :: b :: rest).map Prod.fst).sum := by
      simp only [List.map_cons, List.sum_cons] at hrest_pos ⊢
      linarith
    have h1 : IsGuillotineCuttable x₀ y₀ W (y₀ + h - y₀) ps := by
      simpa only [add_sub_cancel_left] using hps
    have h2 : IsGuillotineCuttable x₀ (y₀ + h) W
        (y₀ + (((h, ps) :: b :: rest).map Prod.fst).sum - (y₀ + h))
        ((b :: rest).flatMap Prod.snd) := by
      have ih := horizontalStrips_toGuillotine (List.cons_ne_nil _ _) hrest
      have hh' : y₀ + (((h, ps) :: b :: rest).map Prod.fst).sum - (y₀ + h) =
          ((b :: rest).map Prod.fst).sum := by
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hh']
      exact ih
    exact .hcut (yCut := y₀ + h) hy₁ hy₂ (List.Perm.refl _) h1 h2

/-- Every `k`-stage guillotine layout is guillotine-cuttable. -/
public theorem IsKStageGuillotine.toGuillotine :
    ∀ {k : ℕ} {eo : Option CutOrientation} {x₀ y₀ W H : ℝ} {ps : List Placement},
      IsKStageGuillotine k eo x₀ y₀ W H ps → IsGuillotineCuttable x₀ y₀ W H ps
  | 0, _, x₀, y₀, W, H, ps, h => by
    rcases h with ⟨rfl, hW, hH⟩ | ⟨p, rfl, hp⟩
    · exact .empty x₀ y₀ W H hW hH
    · exact .single x₀ y₀ W H p hp
  | k + 1, _, x₀, y₀, W, H, ps, h => by
    rcases h with hk | ⟨_, slices, hne, hsum, hperm, hstrips⟩ |
        ⟨_, slices, hne, hsum, hperm, hstrips⟩
    · exact IsKStageGuillotine.toGuillotine hk
    · rw [← hsum]
      exact (verticalStrips_toGuillotine hne
        (verticalStrips_mono (fun _ _ _ _ _ hs ↦ IsKStageGuillotine.toGuillotine hs)
          hstrips)).perm hperm
    · rw [← hsum]
      exact (horizontalStrips_toGuillotine hne
        (horizontalStrips_mono (fun _ _ _ _ _ hs ↦ IsKStageGuillotine.toGuillotine hs)
          hstrips)).perm hperm

private def vSlicesOf (x₀ y₀ : ℝ) : List PatternNode → List (ℝ × List Placement)
  | [] => []
  | c :: cs => (c.width, c.realize x₀ y₀) :: vSlicesOf (x₀ + c.width) y₀ cs

private def hSlicesOf (x₀ y₀ : ℝ) : List PatternNode → List (ℝ × List Placement)
  | [] => []
  | c :: cs => (c.height, c.realize x₀ y₀) :: hSlicesOf x₀ (y₀ + c.height) cs

private lemma vSlicesOf_fst_sum :
    ∀ (x₀ y₀ : ℝ) (cs : List PatternNode),
      ((vSlicesOf x₀ y₀ cs).map Prod.fst).sum = (cs.map PatternNode.width).sum
  | _, _, [] => rfl
  | x₀, y₀, c :: cs => by simp [vSlicesOf, vSlicesOf_fst_sum (x₀ + c.width) y₀ cs]

private lemma hSlicesOf_fst_sum :
    ∀ (x₀ y₀ : ℝ) (cs : List PatternNode),
      ((hSlicesOf x₀ y₀ cs).map Prod.fst).sum = (cs.map PatternNode.height).sum
  | _, _, [] => rfl
  | x₀, y₀, c :: cs => by simp [hSlicesOf, hSlicesOf_fst_sum x₀ (y₀ + c.height) cs]

private lemma vSlicesOf_snd_flatMap :
    ∀ (x₀ y₀ : ℝ) (cs : List PatternNode),
      (vSlicesOf x₀ y₀ cs).flatMap Prod.snd = realizeV x₀ y₀ cs
  | _, _, [] => rfl
  | x₀, y₀, c :: cs => by simp [vSlicesOf, realizeV, vSlicesOf_snd_flatMap (x₀ + c.width) y₀ cs]

private lemma hSlicesOf_snd_flatMap :
    ∀ (x₀ y₀ : ℝ) (cs : List PatternNode),
      (hSlicesOf x₀ y₀ cs).flatMap Prod.snd = realizeH x₀ y₀ cs
  | _, _, [] => rfl
  | x₀, y₀, c :: cs => by simp [hSlicesOf, realizeH, hSlicesOf_snd_flatMap x₀ (y₀ + c.height) cs]

private lemma vSlicesOf_ne_nil {x₀ y₀ : ℝ} :
    ∀ {cs : List PatternNode}, cs ≠ [] → vSlicesOf x₀ y₀ cs ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => List.cons_ne_nil _ _

private lemma hSlicesOf_ne_nil {x₀ y₀ : ℝ} :
    ∀ {cs : List PatternNode}, cs ≠ [] → hSlicesOf x₀ y₀ cs ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => List.cons_ne_nil _ _

private lemma vSlicesOf_strips (k : ℕ) :
    ∀ (x₀ y₀ H : ℝ) (cs : List PatternNode),
      (∀ c ∈ cs, c.height = H) →
      (∀ c ∈ cs, ∀ x y : ℝ, IsKStageGuillotine k (some .horizontal) x y c.width c.height
        (c.realize x y)) →
      VerticalStrips (IsKStageGuillotine k (some .horizontal)) x₀ y₀ H (vSlicesOf x₀ y₀ cs)
  | _, _, _, [], _, _ => trivial
  | x₀, y₀, H, c :: cs, hh, hk => by
    refine ⟨c.width_pos, ?_, ?_⟩
    · have hc := hk c (List.mem_cons_self ..) x₀ y₀
      rwa [hh c (List.mem_cons_self ..)] at hc
    · exact vSlicesOf_strips k (x₀ + c.width) y₀ H cs
        (fun x hx ↦ hh x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hk x (List.mem_cons_of_mem _ hx))

private lemma hSlicesOf_strips (k : ℕ) :
    ∀ (x₀ y₀ W : ℝ) (cs : List PatternNode),
      (∀ c ∈ cs, c.width = W) →
      (∀ c ∈ cs, ∀ x y : ℝ, IsKStageGuillotine k (some .vertical) x y c.width c.height
        (c.realize x y)) →
      HorizontalStrips (IsKStageGuillotine k (some .vertical)) x₀ y₀ W (hSlicesOf x₀ y₀ cs)
  | _, _, _, [], _, _ => trivial
  | x₀, y₀, W, c :: cs, hw, hk => by
    refine ⟨c.height_pos, ?_, ?_⟩
    · have hc := hk c (List.mem_cons_self ..) x₀ y₀
      rwa [hw c (List.mem_cons_self ..)] at hc
    · exact hSlicesOf_strips k x₀ (y₀ + c.height) W cs
        (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hk x (List.mem_cons_of_mem _ hx))

/-- Stage-depth correspondence (`main.tex:185-190`):
every valid cutting-pattern tree realizes a guillotine pattern using at most `n.structureDepth`
cutting stages (each alternating tree level corresponds to one cutting stage). -/
public theorem Valid.realize_kStage {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (h : n.Valid rotMode eo) (x₀ y₀ : ℝ) :
    IsKStageGuillotine n.structureDepth eo x₀ y₀ n.width n.height (n.realize x₀ y₀) := by
  refine h.recOn (motive := fun e t ↦
    ∀ x y : ℝ, IsKStageGuillotine t.structureDepth e x y t.width t.height (t.realize x y))
    ?_ ?_ ?_ x₀ y₀
  · intro _ r rot _ x y
    exact Or.inr ⟨⟨x, y, r, rot⟩, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro _ r x y
    exact Or.inl ⟨rfl, r.width_pos, r.height_pos⟩
  · intro _ ori r cs hori hne _ hdims ih x y
    have hdepth : (PatternNode.cut ori r cs).structureDepth = maxDepthList cs + 1 := by
      simp [structureDepth, Nat.add_comm]
    rw [hdepth]
    cases ori with
    | vertical =>
      refine Or.inr (Or.inl ⟨fun o ho ↦ (hori o ho).symm, vSlicesOf x y cs,
        vSlicesOf_ne_nil hne, ?_, ?_, ?_⟩)
      · rw [vSlicesOf_fst_sum, hdims.1]; rfl
      · rw [vSlicesOf_snd_flatMap]; exact List.Perm.refl _
      · exact vSlicesOf_strips (maxDepthList cs) x y r.height cs hdims.2
          (fun c hc x' y' ↦ (ih c hc x' y').mono (le_maxDepthList_of_mem hc))
    | horizontal =>
      refine Or.inr (Or.inr ⟨fun o ho ↦ (hori o ho).symm, hSlicesOf x y cs,
        hSlicesOf_ne_nil hne, ?_, ?_, ?_⟩)
      · rw [hSlicesOf_fst_sum, hdims.1]; rfl
      · rw [hSlicesOf_snd_flatMap]; exact List.Perm.refl _
      · exact hSlicesOf_strips (maxDepthList cs) x y r.width cs hdims.2
          (fun c hc x' y' ↦ (ih c hc x' y').mono (le_maxDepthList_of_mem hc))

/-- Limiting the tree's maximum structure depth to `k` enforces a `k`-stage guillotine pattern
(`main.tex:189-190`). -/
public theorem Valid.realize_kStage_of_depth_le {rotMode : RotationMode}
    {eo : Option CutOrientation} {n : PatternNode} {k : ℕ}
    (h : n.Valid rotMode eo) (hdepth : n.structureDepth ≤ k) (x₀ y₀ : ℝ) :
    IsKStageGuillotine k eo x₀ y₀ n.width n.height (n.realize x₀ y₀) :=
  (h.realize_kStage x₀ y₀).mono hdepth

end PatternNode

/-! ### Cutting patterns, incomplete solutions, and utilization (`main.tex:192, 841-844`) -/

/-- A single bin paired with its rooted guillotine cutting-pattern tree (`main.tex:175, 192`). -/
@[ext]
public structure CuttingPattern where
  /-- The rectangular bin from which items are cut. -/
  bin : Rect
  /-- Root node of the cutting-pattern tree. -/
  root : PatternNode

namespace CuttingPattern

/-- Empty cutting pattern for a bin (a single leftover leaf filling the bin, `main.tex:335`). -/
@[expose] public def empty (bin : Rect) : CuttingPattern := ⟨bin, .leftover bin⟩

/-- Validity of a cutting pattern: the root rectangle equals `bin` and is structurally valid. -/
@[expose] public def Valid (rotMode : RotationMode) (c : CuttingPattern) : Prop :=
  c.root.rect = c.bin ∧ c.root.Valid rotMode none

/-- Items packed in a cutting pattern. -/
@[expose] public def items (c : CuttingPattern) : List Rect := c.root.items

/-- Leftover rectangles in a cutting pattern. -/
@[expose] public def leftovers (c : CuttingPattern) : List Rect := c.root.leftovers

@[simp] public theorem items_mk (bin : Rect) (root : PatternNode) :
    (⟨bin, root⟩ : CuttingPattern).items = root.items := rfl

@[simp] public theorem leftovers_mk (bin : Rect) (root : PatternNode) :
    (⟨bin, root⟩ : CuttingPattern).leftovers = root.leftovers := rfl

/-- Concrete 2D placements realized by a cutting pattern inside `[0, W] × [0, H]`. -/
@[expose] public def realize (c : CuttingPattern) : List Placement := c.root.realize 0 0

/-- Uniformly scale a cutting pattern by `s > 0`. -/
@[expose] public def scale (s : ℝ) (hs : 0 < s) (c : CuttingPattern) : CuttingPattern :=
  ⟨c.bin.scale s hs, c.root.scale s hs⟩

public theorem empty_valid (rotMode : RotationMode) (bin : Rect) :
    (CuttingPattern.empty bin).Valid rotMode :=
  ⟨rfl, trivial⟩

public theorem Valid.scale {rotMode : RotationMode} {c : CuttingPattern} (s : ℝ) (hs : 0 < s)
    (h : c.Valid rotMode) : (c.scale s hs).Valid rotMode :=
  ⟨by simp [CuttingPattern.scale, PatternNode.rect_scale, h.1], h.2.scale s hs⟩

public theorem Valid.guillotine {rotMode : RotationMode} {c : CuttingPattern}
    (h : c.Valid rotMode) :
    IsGuillotineCuttable 0 0 c.bin.width c.bin.height c.realize := by
  have hg := h.2.realize_guillotine 0 0
  simpa only [CuttingPattern.realize, PatternNode.width, PatternNode.height, h.1] using hg

public theorem Valid.isFeasibleBinPacking {rotMode : RotationMode} {c : CuttingPattern}
    (h : c.Valid rotMode) :
    IsFeasibleBinPacking rotMode c.bin c.realize :=
  h.guillotine.isFeasibleBinPacking (h.2.realize_respects_mode 0 0)

public theorem Valid.area_conservation {rotMode : RotationMode} {c : CuttingPattern}
    (h : c.Valid rotMode) :
    (c.items.map Rect.area).sum + (c.leftovers.map Rect.area).sum = c.bin.area := by
  have ha := h.2.area_conservation
  simpa only [CuttingPattern.items, CuttingPattern.leftovers, PatternNode.area, h.1] using ha

end CuttingPattern

/-- An incomplete solution `S = {C, E}` consisting of cutting patterns `patterns` (`C`) and
excluded items `excluded` (`E`) (`main.tex:192`). -/
@[ext]
public structure Solution where
  /-- List of active cutting patterns (`C`). -/
  patterns : List CuttingPattern
  /-- List of currently excluded items (`E`). -/
  excluded : List Rect

namespace Solution

/-- A solution is feasible iff all items are included (`E = ∅`, `main.tex:192`). -/
@[expose] public def IsFeasible (s : Solution) : Prop := s.excluded = []

/-- Total bin area `∑_{c ∈ C} A_c` used by a solution (`main.tex:286, 333, 534`). -/
@[expose] public def totalBinArea (s : Solution) : ℝ :=
  (s.patterns.map fun c ↦ c.bin.area).sum

/-- Total area of items currently packed across all cutting patterns in `C`. -/
@[expose] public def packedItemArea (s : Solution) : ℝ :=
  ((s.patterns.flatMap CuttingPattern.items).map Rect.area).sum

/-- Total area `a_e(S) = ∑_{e ∈ E_S} width_e · height_e` of excluded items (`main.tex:466`). -/
@[expose] public def excludedArea (s : Solution) : ℝ :=
  (s.excluded.map Rect.area).sum

/-- Total area of all leftover nodes across all cutting patterns in `C`. -/
@[expose] public def leftoverArea (s : Solution) : ℝ :=
  ((s.patterns.flatMap CuttingPattern.leftovers).map Rect.area).sum

/-- Percentage bin utilization `γ = (total item area / total bin area) · 100`
(`main.tex:843`). -/
@[expose] public noncomputable def utilization (s : Solution) : ℝ :=
  s.packedItemArea / s.totalBinArea * 100

/-- Initial empty solution containing no cutting patterns and all instance items excluded
(`main.tex:568`). -/
@[expose] public def emptySolution (inst : Instance) : Solution :=
  ⟨[], inst.items⟩

/-- Uniformly scale all cutting patterns and excluded items in a solution by `c > 0`. -/
@[expose] public def scale (c : ℝ) (hc : 0 < c) (s : Solution) : Solution :=
  ⟨s.patterns.map (CuttingPattern.scale c hc), s.excluded.map (Rect.scale c hc)⟩

/-- Validity of an incomplete solution for an instance `inst`:
every pattern uses an allowed bin type and is structurally valid, and the multiset of packed items
together with excluded items equals `inst.items`. -/
public structure ValidFor (inst : Instance) (s : Solution) : Prop where
  /-- Every used bin belongs to the instance's available bin types. -/
  bins_allowed : ∀ c ∈ s.patterns, c.bin ∈ inst.binTypes
  /-- Every cutting pattern is structurally valid under the instance's rotation mode. -/
  patterns_valid : ∀ c ∈ s.patterns, c.Valid inst.variant.rotMode
  /-- Total items across patterns and excluded list form a permutation of `inst.items`. -/
  items_perm : (s.patterns.flatMap CuttingPattern.items ++ s.excluded).Perm inst.items

public theorem emptySolution_validFor (inst : Instance) :
    (emptySolution inst).ValidFor inst :=
  ⟨fun _ h ↦ by simp [emptySolution] at h,
   fun _ h ↦ by simp [emptySolution] at h,
   List.Perm.refl _⟩

@[simp] public theorem emptySolution_totalBinArea (inst : Instance) :
    (emptySolution inst).totalBinArea = 0 := rfl

@[simp] public theorem emptySolution_patterns (inst : Instance) :
    (emptySolution inst).patterns = [] := rfl

@[simp] public theorem emptySolution_excluded (inst : Instance) :
    (emptySolution inst).excluded = inst.items := rfl

@[simp] public theorem totalBinArea_mk (ps : List CuttingPattern) (ex : List Rect) :
    (⟨ps, ex⟩ : Solution).totalBinArea = (ps.map fun c ↦ c.bin.area).sum := rfl

public theorem totalBinArea_cons (c : CuttingPattern) (ps : List CuttingPattern) (ex : List Rect) :
    (⟨c :: ps, ex⟩ : Solution).totalBinArea =
      c.bin.area + (⟨ps, ex⟩ : Solution).totalBinArea := rfl

public theorem totalBinArea_eq_zero_of_patterns_nil {s : Solution} (h : s.patterns = []) :
    s.totalBinArea = 0 := by simp [totalBinArea, h]

public theorem totalBinArea_eq_map_bin_area (s : Solution) :
    s.totalBinArea = ((s.patterns.map CuttingPattern.bin).map Rect.area).sum := by
  simp only [totalBinArea, List.map_map]
  rfl

public theorem not_isFeasible_of_excluded_ne_nil {s : Solution} (h : s.excluded ≠ []) :
    ¬ s.IsFeasible := h

public theorem totalBinArea_nonneg (s : Solution) : 0 ≤ s.totalBinArea :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    exact c.bin.area_nonneg

public theorem totalBinArea_pos_of_ne_nil {s : Solution} (hne : s.patterns ≠ []) :
    0 < s.totalBinArea := by
  cases hp : s.patterns with
  | nil => exact absurd hp hne
  | cons c rest =>
    simp only [totalBinArea, hp, List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (rest.map fun x ↦ x.bin.area).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
        exact d.bin.area_nonneg
    linarith [c.bin.area_pos]

public theorem packedItemArea_nonneg (s : Solution) : 0 ≤ s.packedItemArea :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact r.area_nonneg

public theorem excludedArea_nonneg (s : Solution) : 0 ≤ s.excludedArea :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact r.area_nonneg

public theorem leftoverArea_nonneg (s : Solution) : 0 ≤ s.leftoverArea :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact r.area_nonneg

public theorem excludedArea_eq_zero_iff (s : Solution) :
    s.excludedArea = 0 ↔ s.IsFeasible := by
  constructor
  · intro h
    cases he : s.excluded with
    | nil => exact he
    | cons r rest =>
      simp only [excludedArea, he, List.map_cons, List.sum_cons] at h
      have hrest : 0 ≤ (rest.map Rect.area).sum :=
        List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
          exact y.area_nonneg
      linarith [r.area_pos]
  · intro h
    rw [IsFeasible] at h
    simp [excludedArea, h]

public theorem excludedArea_pos_of_not_feasible {s : Solution} (h : ¬ s.IsFeasible) :
    0 < s.excludedArea :=
  lt_of_le_of_ne s.excludedArea_nonneg (Ne.symm fun h0 ↦ h ((excludedArea_eq_zero_iff s).mp h0))

public theorem totalBinArea_scale (c : ℝ) (hc : 0 < c) (s : Solution) :
    (s.scale c hc).totalBinArea = c ^ 2 * s.totalBinArea := by
  simp only [totalBinArea, scale, List.map_map]
  have hmap : (s.patterns.map ((fun x : CuttingPattern ↦ x.bin.area) ∘ CuttingPattern.scale c hc)) =
      (s.patterns.map fun x ↦ x.bin.area).map (fun a ↦ c ^ 2 * a) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ ↦ Rect.area_scale c hc x.bin
  rw [hmap, list_sum_map_mul_left]

public theorem excludedArea_scale (c : ℝ) (hc : 0 < c) (s : Solution) :
    (s.scale c hc).excludedArea = c ^ 2 * s.excludedArea := by
  simp only [excludedArea, scale, List.map_map]
  have hmap : (s.excluded.map (Rect.area ∘ Rect.scale c hc)) =
      (s.excluded.map Rect.area).map (fun a ↦ c ^ 2 * a) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ ↦ Rect.area_scale c hc x
  rw [hmap, list_sum_map_mul_left]

/-- Exact area balance across all bins of a valid solution:
`packedItemArea + leftoverArea = totalBinArea`. -/
public theorem ValidFor.area_balance {inst : Instance} {s : Solution} (h : s.ValidFor inst) :
    s.packedItemArea + s.leftoverArea = s.totalBinArea := by
  have haux : ∀ (cs : List CuttingPattern),
      (∀ c ∈ cs, c.Valid inst.variant.rotMode) →
      ((cs.flatMap CuttingPattern.items).map Rect.area).sum +
        ((cs.flatMap CuttingPattern.leftovers).map Rect.area).sum =
      (cs.map fun c ↦ c.bin.area).sum := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      have hc := (hcs c (List.mem_cons_self ..)).area_conservation
      have hrest := ih (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      linarith
  exact haux s.patterns h.patterns_valid

/-- Exact item area conservation: packed item area plus excluded item area equals total instance
item area. -/
public theorem ValidFor.item_area_conservation {inst : Instance} {s : Solution}
    (h : s.ValidFor inst) :
    s.packedItemArea + s.excludedArea = (inst.items.map Rect.area).sum := by
  have hp := (h.items_perm.map Rect.area).sum_eq
  simpa only [packedItemArea, excludedArea, List.map_append, List.sum_append] using hp

/-- Every valid feasible solution realizes a geometrically feasible multi-bin guillotine packing
of all instance items (`main.tex:180, 192`). -/
public theorem ValidFor.realize_feasible {inst : Instance} {s : Solution}
    (hv : s.ValidFor inst) (hf : s.IsFeasible) :
    let packings := s.patterns.map fun c ↦ (c.bin, c.realize)
    IsFeasibleMultiBinPacking inst.variant.rotMode (s.patterns.map CuttingPattern.bin)
      inst.items packings ∧
    ∀ bp ∈ packings, IsGuillotineCuttable 0 0 bp.1.width bp.1.height bp.2 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [List.map_map]
  · intro bp hbp
    rcases List.mem_map.mp hbp with ⟨c, hc, rfl⟩
    exact (hv.patterns_valid c hc).isFeasibleBinPacking
  · have hflat : ((s.patterns.map fun c ↦ (c.bin, c.realize)).flatMap
        fun bp ↦ bp.2.map Placement.item) = s.patterns.flatMap CuttingPattern.items := by
      rw [List.flatMap_map]
      congr 1
      funext c
      exact c.root.realize_items_eq 0 0
    rw [hflat]
    have hp := hv.items_perm
    rw [IsFeasible] at hf
    rw [hf, List.append_nil] at hp
    exact hp
  · intro bp hbp
    rcases List.mem_map.mp hbp with ⟨c, hc, rfl⟩
    exact (hv.patterns_valid c hc).guillotine

/-- Utilization bounds (`main.tex:841-844`):
for any valid solution with at least one open bin, `0 ≤ utilization ≤ 100`, and
`utilization = 100` if and only if no cutting pattern contains any leftover node. -/
public theorem ValidFor.utilization_bounds {inst : Instance} {s : Solution}
    (hv : s.ValidFor inst) (hne : s.patterns ≠ []) :
    0 ≤ s.utilization ∧ s.utilization ≤ 100 ∧
      (s.utilization = 100 ↔ ∀ c ∈ s.patterns, c.leftovers = []) := by
  have htot : 0 < s.totalBinArea := totalBinArea_pos_of_ne_nil hne
  have hbal := hv.area_balance
  have hpack_le : s.packedItemArea ≤ s.totalBinArea := by linarith [s.leftoverArea_nonneg]
  refine ⟨?_, ?_, ?_⟩
  · unfold utilization
    have hdiv : 0 ≤ s.packedItemArea / s.totalBinArea :=
      div_nonneg s.packedItemArea_nonneg (le_of_lt htot)
    linarith
  · unfold utilization
    have hdiv : s.packedItemArea / s.totalBinArea ≤ 1 := (div_le_one htot).mpr hpack_le
    linarith
  · constructor
    · intro hu c hc
      have hdiv : s.packedItemArea / s.totalBinArea = 1 := by
        unfold utilization at hu
        linarith
      have hpeq : s.packedItemArea = s.totalBinArea := (div_eq_one_iff_eq (ne_of_gt htot)).mp hdiv
      have hleft0 : s.leftoverArea = 0 := by linarith
      by_contra hne_left
      cases hl : c.leftovers with
      | nil => exact hne_left hl
      | cons r rest =>
        have hmem : r ∈ s.patterns.flatMap CuttingPattern.leftovers :=
          List.mem_flatMap.mpr ⟨c, hc, by rw [hl]; exact List.mem_cons_self ..⟩
        have hpos : 0 < s.leftoverArea := by
          have hle : r.area ≤ s.leftoverArea := by
            exact List.single_le_sum (fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
              exact y.area_nonneg) r.area (List.mem_map.mpr ⟨r, hmem, rfl⟩)
          linarith [r.area_pos]
        linarith
    · intro hno
      have hflat : s.patterns.flatMap CuttingPattern.leftovers = [] := by
        rw [List.flatMap_eq_nil_iff]
        exact hno
      have hleft0 : s.leftoverArea = 0 := by simp [leftoverArea, hflat]
      have hpeq : s.packedItemArea = s.totalBinArea := by linarith
      unfold utilization
      rw [hpeq, div_self (ne_of_gt htot)]
      ring

end Solution

end Papers.arxiv_2508_19306
