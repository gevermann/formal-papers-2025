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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Variable-Sized Bin Packing Problem with Guillotine Constraints: Core Geometry

Core definitions and geometric theorems for `arXiv:2508.19306` ("A Goal-Driven Ruin and Recreate
Heuristic for the 2D Variable-Sized Bin Packing Problem with Guillotine Constraints", Section 1
and Section 4.1).

## Main definitions

* `Rect`: Strictly positive 2D axis-aligned rectangle `(width, height)`.
* `CutOrientation`, `RotationMode`, `BinSetMode`, `PackingVariant`: Problem variants
  `2BP|O|G`, `2BP|R|G`, `2VSBP|O|G`, and `2VSBP|R|G`.
* `Placement`, `IsFeasibleBinPacking`: Axis-aligned 2D geometric placement inside a bin with
  pairwise disjoint open interiors.
* `IsGuillotineCuttable`: Inductive characterization of edge-to-edge guillotine-cuttable layouts.
* `Instance`, `IsFeasibleMultiBinPacking`: Variable-sized 2D bin packing instances and solutions.

## Main results

* `IsFeasibleBinPacking.sum_area_le`: Measure-theoretic area bound showing the total item area in
  any feasible 2D bin packing does not exceed the bin area.
* `IsGuillotineCuttable.isFeasibleBinPacking`: Every guillotine-cuttable layout is non-overlapping
  and feasible.
* `pinwheel_feasible` and `pinwheel_not_guillotine`: Concrete five-item pinwheel witness
  (Figure 1(a), `main.tex:101, 111`) that is a feasible 2D bin packing yet not guillotine-cuttable.
* `guillotineExample_cuttable`: Concrete horizontal-then-vertical guillotine witness
  (Figure 1(b), `main.tex:101, 117`).
* `exists_smaller_area_feasible_larger_infeasible`: Proof of the bin-combination non-monotonicity
  phenomenon (Section 4.1, `main.tex:235`).
-/

public section

namespace Papers.arxiv_2508_19306

/-- Direction of an edge-to-edge guillotine cut (`main.tex:177`). -/
public inductive CutOrientation where
  /-- A vertical cut dividing a rectangle side-by-side along the horizontal axis. -/
  | vertical
  /-- A horizontal cut dividing a rectangle bottom-to-top along the vertical axis. -/
  | horizontal
  deriving DecidableEq, Repr

namespace CutOrientation

/-- Switches cut orientation between vertical and horizontal (`main.tex:177`). -/
@[expose] public def flip : CutOrientation → CutOrientation
  | .vertical => .horizontal
  | .horizontal => .vertical

@[simp] public theorem flip_vertical : CutOrientation.vertical.flip = .horizontal := rfl

@[simp] public theorem flip_horizontal : CutOrientation.horizontal.flip = .vertical := rfl

@[simp] public theorem flip_flip (o : CutOrientation) : o.flip.flip = o := by
  cases o <;> rfl

public theorem flip_ne_self (o : CutOrientation) : o.flip ≠ o := by
  cases o <;> decide

end CutOrientation

/-- Whether 90-degree item rotation is permitted (`O` vs. `R`, `main.tex:97-98`). -/
public inductive RotationMode where
  /-- Fixed item orientation (`O`). -/
  | fixed
  /-- 90-degree item rotation allowed (`R`). -/
  | rotatable
  deriving DecidableEq, Repr

/-- Whether available bins are identical (`2BP`) or variable-sized (`2VSBP`, `main.tex:132`). -/
public inductive BinSetMode where
  /-- All bins have identical dimensions (`2BP`). -/
  | identical
  /-- Heterogeneous set of available bin dimensions (`2VSBP`). -/
  | variableSized
  deriving DecidableEq, Repr

/-- One of the four 2D guillotine bin packing variants studied in `main.tex:134-140`. -/
@[ext]
public structure PackingVariant where
  /-- Whether bins are identical or variable-sized. -/
  binMode : BinSetMode
  /-- Whether 90-degree item rotation is permitted. -/
  rotMode : RotationMode
  deriving DecidableEq, Repr

/-- Variant `2BP|O|G`: identical bins, fixed orientation, guillotine cuts (`main.tex:136`). -/
@[expose] public def twoBP_O_G : PackingVariant := ⟨.identical, .fixed⟩

/-- Variant `2BP|R|G`: identical bins, 90-degree rotation, guillotine cuts (`main.tex:137`). -/
@[expose] public def twoBP_R_G : PackingVariant := ⟨.identical, .rotatable⟩

/-- Variant `2VSBP|O|G`: variable-sized bins, fixed orientation, guillotine cuts
(`main.tex:138`). -/
@[expose] public def twoVSBP_O_G : PackingVariant := ⟨.variableSized, .fixed⟩

/-- Variant `2VSBP|R|G`: variable-sized bins, 90-degree rotation, guillotine cuts
(`main.tex:139`). -/
@[expose] public def twoVSBP_R_G : PackingVariant := ⟨.variableSized, .rotatable⟩

/-- A 2D rectangle with strictly positive width and height. -/
@[ext]
public structure Rect where
  /-- Rectangle width. -/
  width : ℝ
  /-- Rectangle height. -/
  height : ℝ
  /-- Width is strictly positive. -/
  width_pos : 0 < width
  /-- Height is strictly positive. -/
  height_pos : 0 < height

namespace Rect

/-- Area `width * height` of a rectangle (`main.tex:393, 466`). -/
@[expose] public def area (r : Rect) : ℝ := r.width * r.height

@[simp] public theorem area_mk (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    (Rect.mk w h hw hh).area = w * h := rfl

public theorem area_pos (r : Rect) : 0 < r.area :=
  mul_pos r.width_pos r.height_pos

public theorem area_nonneg (r : Rect) : 0 ≤ r.area :=
  le_of_lt r.area_pos

public theorem area_ne_zero (r : Rect) : r.area ≠ 0 :=
  ne_of_gt r.area_pos

/-- Rotate a rectangle by 90 degrees, swapping width and height (`main.tex:98`). -/
@[simps, expose] public def rotate (r : Rect) : Rect where
  width := r.height
  height := r.width
  width_pos := r.height_pos
  height_pos := r.width_pos

@[simp] public theorem rotate_rotate (r : Rect) : r.rotate.rotate = r := by
  ext <;> rfl

@[simp] public theorem area_rotate (r : Rect) : r.rotate.area = r.area :=
  mul_comm r.height r.width

/-- Rectangle dimensions under a rotation flag (`false` = unrotated, `true` = 90-degree rotated). -/
@[expose] public def orient (r : Rect) (rotated : Bool) : Rect :=
  if rotated then r.rotate else r

@[simp] public theorem orient_false (r : Rect) : r.orient false = r := rfl

@[simp] public theorem orient_true (r : Rect) : r.orient true = r.rotate := rfl

@[simp] public theorem area_orient (r : Rect) (rotated : Bool) :
    (r.orient rotated).area = r.area := by
  cases rotated <;> simp

/-- Anisotropic positive scaling `(cx * width, cy * height)`. -/
@[simps, expose] public def scaleXY (cx cy : ℝ) (hcx : 0 < cx) (hcy : 0 < cy) (r : Rect) : Rect
    where
  width := cx * r.width
  height := cy * r.height
  width_pos := mul_pos hcx r.width_pos
  height_pos := mul_pos hcy r.height_pos

public theorem area_scaleXY (cx cy : ℝ) (hcx : 0 < cx) (hcy : 0 < cy) (r : Rect) :
    (r.scaleXY cx cy hcx hcy).area = (cx * cy) * r.area := by
  change (cx * r.width) * (cy * r.height) = (cx * cy) * (r.width * r.height)
  ring

/-- Uniform positive scaling `(c * width, c * height)`. -/
@[expose] public def scale (c : ℝ) (hc : 0 < c) (r : Rect) : Rect :=
  r.scaleXY c c hc hc

@[simp] public theorem scale_width (c : ℝ) (hc : 0 < c) (r : Rect) :
    (r.scale c hc).width = c * r.width := rfl

@[simp] public theorem scale_height (c : ℝ) (hc : 0 < c) (r : Rect) :
    (r.scale c hc).height = c * r.height := rfl

public theorem area_scale (c : ℝ) (hc : 0 < c) (r : Rect) :
    (r.scale c hc).area = c ^ 2 * r.area := by
  change (c * r.width) * (c * r.height) = c ^ 2 * (r.width * r.height)
  ring

public theorem scale_rotate (c : ℝ) (hc : 0 < c) (r : Rect) :
    (r.scale c hc).rotate = r.rotate.scale c hc := by
  ext <;> rfl

public theorem scale_orient (c : ℝ) (hc : 0 < c) (r : Rect) (rot : Bool) :
    (r.scale c hc).orient rot = (r.orient rot).scale c hc := by
  cases rot <;> simp [scale_rotate]

/-- Whether `item` fits inside `container` without rotating. -/
@[expose] public def FitsOriented (item container : Rect) : Prop :=
  item.width ≤ container.width ∧ item.height ≤ container.height

/-- Whether `item` fits inside `container` under rotation mode `mode`. -/
@[expose] public def Fits (mode : RotationMode) (item container : Rect) : Prop :=
  match mode with
  | .fixed => item.FitsOriented container
  | .rotatable => item.FitsOriented container ∨ item.rotate.FitsOriented container

public theorem FitsOriented.area_le {item container : Rect} (h : item.FitsOriented container) :
    item.area ≤ container.area :=
  mul_le_mul h.1 h.2 (le_of_lt item.height_pos) (le_of_lt container.width_pos)

public theorem Fits.area_le {mode : RotationMode} {item container : Rect}
    (h : item.Fits mode container) : item.area ≤ container.area := by
  cases mode with
  | fixed => exact FitsOriented.area_le h
  | rotatable =>
    rcases h with h1 | h2
    · exact FitsOriented.area_le h1
    · simpa only [area_rotate] using FitsOriented.area_le h2

public theorem FitsOriented.scale {item container : Rect} {c : ℝ} (hc : 0 < c)
    (h : item.FitsOriented container) :
    (item.scale c hc).FitsOriented (container.scale c hc) :=
  ⟨mul_le_mul_of_nonneg_left h.1 (le_of_lt hc), mul_le_mul_of_nonneg_left h.2 (le_of_lt hc)⟩

end Rect

/-- Axis-aligned placement of a rectangular item at lower-left coordinates `(x, y)`
(`main.tex:95`). -/
@[ext]
public structure Placement where
  /-- Lower-left horizontal coordinate. -/
  x : ℝ
  /-- Lower-left vertical coordinate. -/
  y : ℝ
  /-- The placed item rectangle (in its original orientation). -/
  item : Rect
  /-- Whether the item is rotated by 90 degrees. -/
  rotated : Bool

namespace Placement

/-- Effective axis-aligned rectangle occupied by the placement. -/
@[expose] public def placedRect (p : Placement) : Rect := p.item.orient p.rotated

/-- Open interior `(x, x + w) × (y, y + h)` in `ℝ × ℝ`. -/
@[expose] public def openBox (p : Placement) : Set (ℝ × ℝ) :=
  Set.Ioo p.x (p.x + p.placedRect.width) ×ˢ Set.Ioo p.y (p.y + p.placedRect.height)

/-- Closed region `[x, x + w] × [y, y + h]` in `ℝ × ℝ`. -/
@[expose] public def closedBox (p : Placement) : Set (ℝ × ℝ) :=
  Set.Icc p.x (p.x + p.placedRect.width) ×ˢ Set.Icc p.y (p.y + p.placedRect.height)

/-- Closed rectangular region `[x₀, x₀ + W] × [y₀, y₀ + H]` in `ℝ × ℝ`. -/
@[expose] public def regionBox (x₀ y₀ W H : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x₀ (x₀ + W) ×ˢ Set.Icc y₀ (y₀ + H)

/-- Closed bin region `[0, bin.width] × [0, bin.height]` in `ℝ × ℝ`. -/
@[expose] public def binBox (bin : Rect) : Set (ℝ × ℝ) :=
  regionBox 0 0 bin.width bin.height

/-- Condition that a placement lies fully inside `[x₀, x₀ + W] × [y₀, y₀ + H]`. -/
@[expose] public def InsideRegion (x₀ y₀ W H : ℝ) (p : Placement) : Prop :=
  x₀ ≤ p.x ∧ y₀ ≤ p.y ∧ p.x + p.placedRect.width ≤ x₀ + W ∧ p.y + p.placedRect.height ≤ y₀ + H

public theorem openBox_subset_closedBox (p : Placement) : p.openBox ⊆ p.closedBox := by
  intro pt hpt
  exact ⟨⟨le_of_lt hpt.1.1, le_of_lt hpt.1.2⟩, ⟨le_of_lt hpt.2.1, le_of_lt hpt.2.2⟩⟩

public theorem openBox_nonempty (p : Placement) : p.openBox.Nonempty := by
  refine ⟨(p.x + p.placedRect.width / 2, p.y + p.placedRect.height / 2), ?_, ?_⟩
  · constructor <;> linarith [p.placedRect.width_pos]
  · constructor <;> linarith [p.placedRect.height_pos]

public theorem insideRegion_iff_closedBox_subset (x₀ y₀ W H : ℝ) (p : Placement) :
    p.InsideRegion x₀ y₀ W H ↔ p.closedBox ⊆ regionBox x₀ y₀ W H := by
  constructor
  · intro h pt hpt
    exact ⟨⟨le_trans h.1 hpt.1.1, le_trans hpt.1.2 h.2.2.1⟩,
      ⟨le_trans h.2.1 hpt.2.1, le_trans hpt.2.2 h.2.2.2⟩⟩
  · intro hsub
    have hlo : (p.x, p.y) ∈ p.closedBox := by
      refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩
      · linarith [p.placedRect.width_pos]
      · linarith [p.placedRect.height_pos]
    have hhi : (p.x + p.placedRect.width, p.y + p.placedRect.height) ∈ p.closedBox := by
      refine ⟨⟨?_, le_rfl⟩, ⟨?_, le_rfl⟩⟩
      · linarith [p.placedRect.width_pos]
      · linarith [p.placedRect.height_pos]
    have h1 := hsub hlo
    have h2 := hsub hhi
    exact ⟨h1.1.1, h1.2.1, h2.1.2, h2.2.2⟩

public theorem openBox_subset_openRegion {x₀ y₀ W H : ℝ} {p : Placement}
    (hp : p.InsideRegion x₀ y₀ W H) :
    p.openBox ⊆ Set.Ioo x₀ (x₀ + W) ×ˢ Set.Ioo y₀ (y₀ + H) := by
  intro pt hpt
  exact ⟨⟨lt_of_le_of_lt hp.1 hpt.1.1, lt_of_lt_of_le hpt.1.2 hp.2.2.1⟩,
    ⟨lt_of_le_of_lt hp.2.1 hpt.2.1, lt_of_lt_of_le hpt.2.2 hp.2.2.2⟩⟩

public theorem InsideRegion.mono {x₀ y₀ W H x₁ y₁ W₁ H₁ : ℝ} {p : Placement}
    (hp : p.InsideRegion x₀ y₀ W H)
    (hx₀ : x₁ ≤ x₀) (hy₀ : y₁ ≤ y₀) (hx₁ : x₀ + W ≤ x₁ + W₁) (hy₁ : y₀ + H ≤ y₁ + H₁) :
    p.InsideRegion x₁ y₁ W₁ H₁ :=
  ⟨le_trans hx₀ hp.1, le_trans hy₀ hp.2.1, le_trans hp.2.2.1 hx₁, le_trans hp.2.2.2 hy₁⟩

public theorem disjoint_openBox_of_x_sep {p q : Placement} (h : p.x + p.placedRect.width ≤ q.x) :
    Disjoint p.openBox q.openBox := by
  rw [Set.disjoint_left]
  intro pt hp hq
  linarith [hp.1.2, hq.1.1]

public theorem disjoint_openBox_of_y_sep {p q : Placement} (h : p.y + p.placedRect.height ≤ q.y) :
    Disjoint p.openBox q.openBox := by
  rw [Set.disjoint_left]
  intro pt hp hq
  linarith [hp.2.2, hq.2.1]

end Placement

/-- Feasibility of a single-bin 2D packing (`main.tex:95`):
(1) every item lies fully inside the bin, (2) open interiors are pairwise disjoint, and
(3) item orientations respect `mode`. -/
public structure IsFeasibleBinPacking (mode : RotationMode) (bin : Rect)
    (ps : List Placement) : Prop where
  /-- Every placed item lies fully inside `[0, bin.width] × [0, bin.height]`. -/
  inside_bin : ∀ p ∈ ps, p.InsideRegion 0 0 bin.width bin.height
  /-- Rotation flags respect the rotation mode. -/
  respects_mode : ∀ p ∈ ps, mode = .fixed → p.rotated = false
  /-- No two placed items overlap on their open interiors. -/
  pairwise_disjoint : ps.Pairwise fun p q ↦ Disjoint p.openBox q.openBox

private lemma volume_openBox (p : Placement) :
    MeasureTheory.volume p.openBox = ENNReal.ofReal p.item.area := by
  change (MeasureTheory.volume.prod MeasureTheory.volume)
    (Set.Ioo p.x (p.x + p.placedRect.width) ×ˢ Set.Ioo p.y (p.y + p.placedRect.height)) =
    ENNReal.ofReal p.item.area
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have hw : p.x + p.placedRect.width - p.x = p.placedRect.width := by ring
  have hh : p.y + p.placedRect.height - p.y = p.placedRect.height := by ring
  rw [hw, hh, ← ENNReal.ofReal_mul (le_of_lt p.placedRect.width_pos)]
  have harea : p.placedRect.width * p.placedRect.height = p.item.area := by
    simpa only [Placement.placedRect, Rect.area] using p.item.area_orient p.rotated
  rw [harea]

private lemma measurableSet_iUnion_openBox :
    ∀ (ps : List Placement), MeasurableSet (⋃ p ∈ ps, p.openBox)
  | [] => by simp
  | p :: rest => by
    have hunion : (⋃ q ∈ p :: rest, q.openBox) = p.openBox ∪ ⋃ q ∈ rest, q.openBox := by
      ext x
      simp
    rw [hunion]
    exact (measurableSet_Ioo.prod measurableSet_Ioo).union (measurableSet_iUnion_openBox rest)

private lemma volume_list_openBox_sum :
    ∀ (ps : List Placement),
      ps.Pairwise (fun p q ↦ Disjoint p.openBox q.openBox) →
      MeasureTheory.volume (⋃ p ∈ ps, p.openBox) =
        ENNReal.ofReal (ps.map fun p ↦ p.item.area).sum
  | [], _ => by simp
  | p :: rest, hpair => by
    rw [List.pairwise_cons] at hpair
    have hdisj : Disjoint p.openBox (⋃ q ∈ rest, q.openBox) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun q hq ↦ hpair.1 q hq
    have hm : MeasurableSet (⋃ q ∈ rest, q.openBox) := measurableSet_iUnion_openBox rest
    have hunion : (⋃ q ∈ p :: rest, q.openBox) = p.openBox ∪ ⋃ q ∈ rest, q.openBox := by
      ext x
      simp
    rw [hunion, MeasureTheory.measure_union hdisj hm, volume_openBox,
      volume_list_openBox_sum rest hpair.2]
    have hnonneg : 0 ≤ (rest.map fun q ↦ q.item.area).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        exact q.item.area_nonneg
    rw [← ENNReal.ofReal_add p.item.area_nonneg hnonneg, List.map_cons, List.sum_cons]

/-- In any feasible 2D bin packing, the sum of packed item areas does not exceed the bin area
(`main.tex:95, 843`). -/
public theorem IsFeasibleBinPacking.sum_area_le {mode : RotationMode} {bin : Rect}
    {ps : List Placement} (h : IsFeasibleBinPacking mode bin ps) :
    (ps.map fun p ↦ p.item.area).sum ≤ bin.area := by
  have hsub : (⋃ p ∈ ps, p.openBox) ⊆ Set.Ioo 0 bin.width ×ˢ Set.Ioo 0 bin.height := by
    intro pt hpt
    rcases Set.mem_iUnion₂.mp hpt with ⟨p, hp, hptp⟩
    have hin := Placement.openBox_subset_openRegion (h.inside_bin p hp) hptp
    simpa only [zero_add] using hin
  have hle : MeasureTheory.volume (⋃ p ∈ ps, p.openBox) ≤
      MeasureTheory.volume (Set.Ioo (0 : ℝ) bin.width ×ˢ Set.Ioo (0 : ℝ) bin.height) :=
    MeasureTheory.measure_mono hsub
  rw [volume_list_openBox_sum ps h.pairwise_disjoint] at hle
  have hbin : MeasureTheory.volume (Set.Ioo (0 : ℝ) bin.width ×ˢ Set.Ioo (0 : ℝ) bin.height) =
      ENNReal.ofReal bin.area := by
    change (MeasureTheory.volume.prod MeasureTheory.volume)
      (Set.Ioo (0 : ℝ) bin.width ×ˢ Set.Ioo (0 : ℝ) bin.height) = ENNReal.ofReal bin.area
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul (le_of_lt bin.width_pos)]
    rfl
  rw [hbin] at hle
  exact (ENNReal.ofReal_le_ofReal_iff bin.area_nonneg).mp hle

/-- Inductive definition of a guillotine-cuttable 2D rectangular layout (`main.tex:100-101`).
Each cut splits the current sub-rectangle edge-to-edge along a vertical line `x = xCut` or a
horizontal line `y = yCut` without slicing the interior of any item. -/
public inductive IsGuillotineCuttable : ℝ → ℝ → ℝ → ℝ → List Placement → Prop where
  /-- An empty rectangle requires no cuts. -/
  | empty (x₀ y₀ W H : ℝ) (hW : 0 < W) (hH : 0 < H) :
      IsGuillotineCuttable x₀ y₀ W H []
  /-- A single item lying inside the rectangle requires no further cuts. -/
  | single (x₀ y₀ W H : ℝ) (p : Placement) (hp : p.InsideRegion x₀ y₀ W H) :
      IsGuillotineCuttable x₀ y₀ W H [p]
  /-- A vertical edge-to-edge cut at `xCut ∈ (x₀, x₀ + W)`. -/
  | vcut {x₀ y₀ W H xCut : ℝ} {ps ps₁ ps₂ : List Placement}
      (hx₁ : x₀ < xCut) (hx₂ : xCut < x₀ + W)
      (hperm : ps.Perm (ps₁ ++ ps₂))
      (h₁ : IsGuillotineCuttable x₀ y₀ (xCut - x₀) H ps₁)
      (h₂ : IsGuillotineCuttable xCut y₀ (x₀ + W - xCut) H ps₂) :
      IsGuillotineCuttable x₀ y₀ W H ps
  /-- A horizontal edge-to-edge cut at `yCut ∈ (y₀, y₀ + H)`. -/
  | hcut {x₀ y₀ W H yCut : ℝ} {ps ps₁ ps₂ : List Placement}
      (hy₁ : y₀ < yCut) (hy₂ : yCut < y₀ + H)
      (hperm : ps.Perm (ps₁ ++ ps₂))
      (h₁ : IsGuillotineCuttable x₀ y₀ W (yCut - y₀) ps₁)
      (h₂ : IsGuillotineCuttable x₀ yCut W (y₀ + H - yCut) ps₂) :
      IsGuillotineCuttable x₀ y₀ W H ps

namespace IsGuillotineCuttable

public theorem perm {x₀ y₀ W H : ℝ} {ps qs : List Placement}
    (h : IsGuillotineCuttable x₀ y₀ W H ps) (hp : qs.Perm ps) :
    IsGuillotineCuttable x₀ y₀ W H qs := by
  cases h with
  | empty _ _ _ _ hW hH =>
    rw [List.perm_nil.mp hp]
    exact .empty x₀ y₀ W H hW hH
  | single _ _ _ _ p hpin =>
    rw [List.perm_singleton.mp hp]
    exact .single x₀ y₀ W H p hpin
  | vcut hx₁ hx₂ hperm h₁ h₂ =>
    exact .vcut hx₁ hx₂ (hp.trans hperm) h₁ h₂
  | hcut hy₁ hy₂ hperm h₁ h₂ =>
    exact .hcut hy₁ hy₂ (hp.trans hperm) h₁ h₂

/-- Every placement in a guillotine-cuttable layout lies inside the enclosing rectangle. -/
public theorem insideRegion {x₀ y₀ W H : ℝ} {ps : List Placement}
    (h : IsGuillotineCuttable x₀ y₀ W H ps) :
    ∀ p ∈ ps, p.InsideRegion x₀ y₀ W H := by
  induction h with
  | empty => intro p hp; simp at hp
  | single _ _ _ _ p hp =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hp
  | vcut hx₁ hx₂ hperm _ _ ih₁ ih₂ =>
    intro p hp
    rcases List.mem_append.mp (hperm.subset hp) with h1 | h2
    · exact (ih₁ p h1).mono le_rfl le_rfl (by linarith) le_rfl
    · exact (ih₂ p h2).mono (le_of_lt hx₁) le_rfl (by linarith) le_rfl
  | hcut hy₁ hy₂ hperm _ _ ih₁ ih₂ =>
    intro p hp
    rcases List.mem_append.mp (hperm.subset hp) with h1 | h2
    · exact (ih₁ p h1).mono le_rfl le_rfl le_rfl (by linarith)
    · exact (ih₂ p h2).mono le_rfl (le_of_lt hy₁) le_rfl (by linarith)

/-- Every guillotine-cuttable layout has pairwise non-overlapping items. -/
public theorem pairwise_disjoint {x₀ y₀ W H : ℝ} {ps : List Placement}
    (h : IsGuillotineCuttable x₀ y₀ W H ps) :
    ps.Pairwise fun p q ↦ Disjoint p.openBox q.openBox := by
  induction h with
  | empty => simp
  | single => simp
  | @vcut _ _ _ _ _ _ ps₁ ps₂ hx₁ hx₂ hperm h₁ h₂ ih₁ ih₂ =>
    have hdisj : ∀ p ∈ ps₁, ∀ q ∈ ps₂, Disjoint p.openBox q.openBox := by
      intro p hp q hq
      have hp' := h₁.insideRegion p hp
      have hq' := h₂.insideRegion q hq
      exact Placement.disjoint_openBox_of_x_sep (by linarith [hp'.2.2.1, hq'.1])
    have happ : (ps₁ ++ ps₂).Pairwise fun p q ↦ Disjoint p.openBox q.openBox :=
      List.pairwise_append.mpr ⟨ih₁, ih₂, hdisj⟩
    exact (List.Perm.pairwise_iff (fun {_ _} h ↦ h.symm) hperm).mpr happ
  | @hcut _ _ _ _ _ _ ps₁ ps₂ hy₁ hy₂ hperm h₁ h₂ ih₁ ih₂ =>
    have hdisj : ∀ p ∈ ps₁, ∀ q ∈ ps₂, Disjoint p.openBox q.openBox := by
      intro p hp q hq
      have hp' := h₁.insideRegion p hp
      have hq' := h₂.insideRegion q hq
      exact Placement.disjoint_openBox_of_y_sep (by linarith [hp'.2.2.2, hq'.2.1])
    have happ : (ps₁ ++ ps₂).Pairwise fun p q ↦ Disjoint p.openBox q.openBox :=
      List.pairwise_append.mpr ⟨ih₁, ih₂, hdisj⟩
    exact (List.Perm.pairwise_iff (fun {_ _} h ↦ h.symm) hperm).mpr happ

/-- Any guillotine-cuttable layout respecting `mode` is a feasible 2D bin packing. -/
public theorem isFeasibleBinPacking {mode : RotationMode} {bin : Rect} {ps : List Placement}
    (h : IsGuillotineCuttable 0 0 bin.width bin.height ps)
    (hmode : ∀ p ∈ ps, mode = .fixed → p.rotated = false) :
    IsFeasibleBinPacking mode bin ps :=
  ⟨h.insideRegion, hmode, h.pairwise_disjoint⟩

end IsGuillotineCuttable

/-! ### Non-guillotine and guillotine concrete patterns (Figure 1, `main.tex:100-122`) -/

/-- A `3 × 3` bin for the classic five-item non-guillotine pinwheel pattern (`fig:guillotine1`). -/
@[expose] public def pinwheelBin : Rect := ⟨3, 3, by norm_num, by norm_num⟩

/-- Horizontal `2 × 1` rectangle used in the pinwheel pattern. -/
@[expose] public def rect2x1 : Rect := ⟨2, 1, by norm_num, by norm_num⟩

/-- Vertical `1 × 2` rectangle used in the pinwheel pattern. -/
@[expose] public def rect1x2 : Rect := ⟨1, 2, by norm_num, by norm_num⟩

/-- Unit `1 × 1` square used in the center of the pinwheel pattern. -/
@[expose] public def rect1x1 : Rect := ⟨1, 1, by norm_num, by norm_num⟩

/-- The classic five-item pinwheel placement inside `pinwheelBin` (`fig:guillotine1`,
`main.tex:101, 111`). -/
@[expose] public def pinwheelPlacements : List Placement :=
  [ ⟨0, 0, rect2x1, false⟩,
    ⟨2, 0, rect1x2, false⟩,
    ⟨1, 2, rect2x1, false⟩,
    ⟨0, 1, rect1x2, false⟩,
    ⟨1, 1, rect1x1, false⟩ ]

/-- The five-item pinwheel layout is a feasible 2D bin packing (even with fixed orientation). -/
public theorem pinwheel_feasible :
    IsFeasibleBinPacking .fixed pinwheelBin pinwheelPlacements := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [pinwheelPlacements, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
      · simp only [Placement.placedRect, Rect.orient_false, pinwheelBin, rect2x1, rect1x2, rect1x1]
        norm_num
  · intro p hp _
    simp only [pinwheelPlacements, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [pinwheelPlacements, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Placement.disjoint_openBox_of_x_sep (by simp [Placement.placedRect, rect2x1])
      · exact Placement.disjoint_openBox_of_y_sep (by simp [Placement.placedRect, rect2x1])
      · exact Placement.disjoint_openBox_of_y_sep (by simp [Placement.placedRect, rect2x1])
      · exact Placement.disjoint_openBox_of_y_sep (by simp [Placement.placedRect, rect2x1])
    · intro q hq
      rcases hq with rfl | rfl | rfl
      · exact Placement.disjoint_openBox_of_y_sep (by simp [Placement.placedRect, rect1x2])
      · exact (Placement.disjoint_openBox_of_x_sep
          (by simp [Placement.placedRect, rect1x2])).symm
      · exact (Placement.disjoint_openBox_of_x_sep
          (by simp [Placement.placedRect, rect1x1]; norm_num)).symm
    · intro q hq
      rcases hq with rfl | rfl
      · exact (Placement.disjoint_openBox_of_x_sep
          (by simp [Placement.placedRect, rect1x2])).symm
      · exact (Placement.disjoint_openBox_of_y_sep
          (by simp [Placement.placedRect, rect1x1]; norm_num)).symm
    · intro q hq
      rcases hq with rfl
      exact Placement.disjoint_openBox_of_x_sep (by simp [Placement.placedRect, rect1x2])
    · intro q hq
      exact False.elim hq

/-- No edge-to-edge cut can partition the five-item pinwheel pattern without slicing an item
(`fig:guillotine1`, `main.tex:101, 111`). -/
public theorem pinwheel_not_guillotine :
    ¬ IsGuillotineCuttable 0 0 pinwheelBin.width pinwheelBin.height pinwheelPlacements := by
  intro h
  match h with
  | .vcut (xCut := xCut) hx₁ hx₂ hperm h₁ h₂ =>
    have hxRange : (0 : ℝ) < xCut ∧ xCut < (3 : ℝ) := by
      simpa [pinwheelBin] using And.intro hx₁ hx₂
    have hp1 : (⟨0, 0, rect2x1, false⟩ : Placement) ∈ pinwheelPlacements := by
      simp [pinwheelPlacements]
    have hp3 : (⟨1, 2, rect2x1, false⟩ : Placement) ∈ pinwheelPlacements := by
      simp [pinwheelPlacements]
    rcases List.mem_append.mp (hperm.subset hp1) with h11 | h12
    · have hin := h₁.insideRegion _ h11
      have hcut_ge2 : (2 : ℝ) ≤ xCut := by
        simpa [Placement.InsideRegion, Placement.placedRect, rect2x1] using hin.2.2.1
      rcases List.mem_append.mp (hperm.subset hp3) with h31 | h32
      · have hin3 := h₁.insideRegion _ h31
        have hcut_ge3 : (1 : ℝ) + 2 ≤ xCut := by
          simpa [Placement.InsideRegion, Placement.placedRect, rect2x1] using hin3.2.2.1
        linarith [hxRange.2]
      · have hin3 := h₂.insideRegion _ h32
        have hcut_le1 : xCut ≤ (1 : ℝ) := by
          simpa [Placement.InsideRegion] using hin3.1
        linarith
    · have hin := h₂.insideRegion _ h12
      have hcut_le0 : xCut ≤ (0 : ℝ) := by
        simpa [Placement.InsideRegion] using hin.1
      linarith [hxRange.1]
  | .hcut (yCut := yCut) hy₁ hy₂ hperm h₁ h₂ =>
    have hyRange : (0 : ℝ) < yCut ∧ yCut < (3 : ℝ) := by
      simpa [pinwheelBin] using And.intro hy₁ hy₂
    have hp2 : (⟨2, 0, rect1x2, false⟩ : Placement) ∈ pinwheelPlacements := by
      simp [pinwheelPlacements]
    have hp4 : (⟨0, 1, rect1x2, false⟩ : Placement) ∈ pinwheelPlacements := by
      simp [pinwheelPlacements]
    rcases List.mem_append.mp (hperm.subset hp2) with h21 | h22
    · have hin := h₁.insideRegion _ h21
      have hcut_ge2 : (2 : ℝ) ≤ yCut := by
        simpa [Placement.InsideRegion, Placement.placedRect, rect1x2] using hin.2.2.2
      rcases List.mem_append.mp (hperm.subset hp4) with h41 | h42
      · have hin4 := h₁.insideRegion _ h41
        have hcut_ge3 : (1 : ℝ) + 2 ≤ yCut := by
          simpa [Placement.InsideRegion, Placement.placedRect, rect1x2] using hin4.2.2.2
        linarith [hyRange.2]
      · have hin4 := h₂.insideRegion _ h42
        have hcut_le1 : yCut ≤ (1 : ℝ) := by
          simpa [Placement.InsideRegion] using hin4.2.1
        linarith
    · have hin := h₂.insideRegion _ h22
      have hcut_le0 : yCut ≤ (0 : ℝ) := by
        simpa [Placement.InsideRegion] using hin.2.1
      linarith [hyRange.1]

/-- A guillotine pattern obtained by a horizontal cut followed by vertical cuts
(`fig:guillotine2`, `main.tex:101, 117`). -/
@[expose] public def guillotineExamplePlacements : List Placement :=
  [ ⟨0, 0, rect2x1, false⟩,
    ⟨2, 0, rect1x1, false⟩,
    ⟨0, 1, rect1x2, false⟩,
    ⟨1, 1, rect1x2, false⟩,
    ⟨2, 1, rect1x2, false⟩ ]

/-- The horizontal-then-vertical example pattern satisfies the guillotine constraint
(`fig:guillotine2`, `main.tex:101, 117`). -/
public theorem guillotineExample_cuttable :
    IsGuillotineCuttable 0 0 pinwheelBin.width pinwheelBin.height guillotineExamplePlacements := by
  have hbot : IsGuillotineCuttable 0 0 3 (1 - 0)
      [⟨0, 0, rect2x1, false⟩, ⟨2, 0, rect1x1, false⟩] := by
    refine .vcut (xCut := 2)
      (ps₁ := [⟨0, 0, rect2x1, false⟩]) (ps₂ := [⟨2, 0, rect1x1, false⟩])
      (by norm_num) (by norm_num) (List.Perm.refl _) ?_ ?_
    · exact .single 0 0 (2 - 0) (1 - 0) ⟨0, 0, rect2x1, false⟩
        ⟨by norm_num, by norm_num, by simp [Placement.placedRect, rect2x1],
          by simp [Placement.placedRect, rect2x1]⟩
    · exact .single 2 0 (0 + 3 - 2) (1 - 0) ⟨2, 0, rect1x1, false⟩
        ⟨by norm_num, by norm_num, by simp [Placement.placedRect, rect1x1]; norm_num,
          by simp [Placement.placedRect, rect1x1]⟩
  have htopR : IsGuillotineCuttable 1 1 (0 + 3 - 1) (0 + 3 - 1)
      [⟨1, 1, rect1x2, false⟩, ⟨2, 1, rect1x2, false⟩] := by
    refine .vcut (xCut := 2)
      (ps₁ := [⟨1, 1, rect1x2, false⟩]) (ps₂ := [⟨2, 1, rect1x2, false⟩])
      (by norm_num) (by norm_num) (List.Perm.refl _) ?_ ?_
    · exact .single 1 1 (2 - 1) (0 + 3 - 1) ⟨1, 1, rect1x2, false⟩
        ⟨by norm_num, by norm_num, by simp [Placement.placedRect, rect1x2]; norm_num,
          by simp [Placement.placedRect, rect1x2]; norm_num⟩
    · exact .single 2 1 (1 + (0 + 3 - 1) - 2) (0 + 3 - 1) ⟨2, 1, rect1x2, false⟩
        ⟨by norm_num, by norm_num, by simp [Placement.placedRect, rect1x2]; norm_num,
          by simp [Placement.placedRect, rect1x2]; norm_num⟩
  have htop : IsGuillotineCuttable 0 1 3 (0 + 3 - 1)
      [⟨0, 1, rect1x2, false⟩, ⟨1, 1, rect1x2, false⟩, ⟨2, 1, rect1x2, false⟩] := by
    refine .vcut (xCut := 1)
      (ps₁ := [⟨0, 1, rect1x2, false⟩])
      (ps₂ := [⟨1, 1, rect1x2, false⟩, ⟨2, 1, rect1x2, false⟩])
      (by norm_num) (by norm_num) (List.Perm.refl _) ?_ htopR
    exact .single 0 1 (1 - 0) (0 + 3 - 1) ⟨0, 1, rect1x2, false⟩
      ⟨by norm_num, by norm_num, by simp [Placement.placedRect, rect1x2],
        by simp [Placement.placedRect, rect1x2]; norm_num⟩
  exact .hcut (yCut := 1)
    (ps₁ := [⟨0, 0, rect2x1, false⟩, ⟨2, 0, rect1x1, false⟩])
    (ps₂ := [⟨0, 1, rect1x2, false⟩, ⟨1, 1, rect1x2, false⟩, ⟨2, 1, rect1x2, false⟩])
    (by norm_num) (by simp only [pinwheelBin]; norm_num) (List.Perm.refl _) hbot htop

/-! ### 2VSBP instances and non-monotonicity of bin combinations (Section 4.1, `main.tex:235`) -/

/-- A 2D (variable-sized) bin packing problem instance (`main.tex:94-140`). -/
@[ext]
public structure Instance where
  /-- Multiset (represented as a list) of rectangular items to pack. -/
  items : List Rect
  /-- Available bin types. -/
  binTypes : List Rect
  /-- Problem variant (`2BP|O|G`, `2BP|R|G`, `2VSBP|O|G`, or `2VSBP|R|G`). -/
  variant : PackingVariant
  /-- At least one bin type is available. -/
  binTypes_nonempty : binTypes ≠ []
  /-- Identical-bin (`2BP`) variants have exactly one bin type. -/
  identical_card : variant.binMode = .identical → binTypes.length = 1

/-- Feasibility of packing `items` across a specified list of bins `bins`. -/
public structure IsFeasibleMultiBinPacking (mode : RotationMode) (bins items : List Rect)
    (packings : List (Rect × List Placement)) : Prop where
  /-- The used bins match the specified bin combination. -/
  bins_eq : packings.map Prod.fst = bins
  /-- Every individual bin packing is geometrically feasible. -/
  bin_feasible : ∀ bp ∈ packings, IsFeasibleBinPacking mode bp.1 bp.2
  /-- The packed items across all bins form a permutation of `items`. -/
  items_perm : (packings.flatMap fun bp ↦ bp.2.map Placement.item).Perm items

/-- Non-monotonicity of bin combinations (Section 4.1, `main.tex:235`):
there exists an item set and two bin combinations `binsA`, `binsB` such that
`totalArea binsA < totalArea binsB`, yet `binsA` admits a feasible guillotine packing while
`binsB` admits no feasible packing at all (under either fixed or rotatable mode). -/
public theorem exists_smaller_area_feasible_larger_infeasible (mode : RotationMode) :
    ∃ (items binsA binsB : List Rect),
      (binsA.map Rect.area).sum < (binsB.map Rect.area).sum ∧
      (∃ packA, IsFeasibleMultiBinPacking mode binsA items packA ∧
        ∀ bp ∈ packA, IsGuillotineCuttable 0 0 bp.1.width bp.1.height bp.2) ∧
      ¬ ∃ packB, IsFeasibleMultiBinPacking mode binsB items packB := by
  let item3x1 : Rect := ⟨3, 1, by norm_num, by norm_num⟩
  let bin2x2 : Rect := ⟨2, 2, by norm_num, by norm_num⟩
  refine ⟨[item3x1], [item3x1], [bin2x2], ?_, ?_, ?_⟩
  · simp [item3x1, bin2x2, Rect.area]
    norm_num
  · let p0 : Placement := ⟨0, 0, item3x1, false⟩
    have hp0 : p0.InsideRegion 0 0 item3x1.width item3x1.height :=
      ⟨by simp [p0], by simp [p0], by simp [p0, Placement.placedRect],
        by simp [p0, Placement.placedRect]⟩
    have hguil : IsGuillotineCuttable 0 0 item3x1.width item3x1.height [p0] :=
      .single 0 0 item3x1.width item3x1.height p0 hp0
    refine ⟨[(item3x1, [p0])], ⟨rfl, ?_, List.Perm.refl _⟩, ?_⟩
    · intro bp hbp
      rw [List.mem_singleton.mp hbp]
      exact hguil.isFeasibleBinPacking (by intro p hp _; rw [List.mem_singleton.mp hp])
    · intro bp hbp
      rw [List.mem_singleton.mp hbp]
      exact hguil
  · rintro ⟨packB, hfeas⟩
    have hmem : item3x1 ∈ packB.flatMap fun bp ↦ bp.2.map Placement.item :=
      hfeas.items_perm.symm.subset (List.mem_singleton_self _)
    rcases List.mem_flatMap.mp hmem with ⟨bp, hbp, hitem⟩
    rcases List.mem_map.mp hitem with ⟨p, hp, hpitem⟩
    have hbin_eq : bp.1 = bin2x2 := by
      have h1 : bp.1 ∈ packB.map Prod.fst := List.mem_map.mpr ⟨bp, hbp, rfl⟩
      rw [hfeas.bins_eq] at h1
      exact List.mem_singleton.mp h1
    have hin := (hfeas.bin_feasible bp hbp).inside_bin p hp
    rw [hbin_eq] at hin
    rcases hin with ⟨hx0, hy0, hxw, hyh⟩
    cases hrot : p.rotated
    · have hw : p.placedRect.width = 3 := by
        simp [Placement.placedRect, hpitem, hrot, item3x1]
      have hbw : bin2x2.width = 2 := rfl
      linarith
    · have hh : p.placedRect.height = 3 := by
        simp [Placement.placedRect, hpitem, hrot, item3x1]
      have hbh : bin2x2.height = 2 := rfl
      linarith

end Papers.arxiv_2508_19306
