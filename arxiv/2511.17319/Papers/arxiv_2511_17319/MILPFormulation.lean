module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2511_17319.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MILP Formulations for Chiplet Placement Initialization and Legalization

Mixed-integer linear programming (MILP) formulations, exactness characterizations, and
statement-discrepancy counterexamples for the initialization and legalization stages of the
`ATMPlace` 2.5D-IC chiplet placement framework (`arXiv:2511.17319v1`).

## Main declarations

- **Binary clump rotation and initialization wirelength proxy**:
  `ChipletPlacement.clumpAbsX`, `ChipletPlacement.clumpAbsY`,
  `ChipletPlacement.clumpAbsX_eq_rotatedBumpX`, `ChipletPlacement.clumpAbsY_eq_rotatedBumpY`,
  `ChipletPlacement.clumpAbs_dist_sq`, `ChipletPlacement.initWirelength`,
  `ChipletPlacement.initWirelength_nonneg`, `ChipletPlacement.initWirelength_translate`.
- **Boundary containment**:
  `ChipletPlacement.rotatedWidth_add_const`, `ChipletPlacement.rotatedHeight_add_const`,
  `ChipletPlacement.IsBoundaryContained`, `ChipletPlacement.isBoundaryContained_iff_box`,
  `ChipletPlacement.isBoundaryContained_iff_footprint_subset`,
  `ChipletPlacement.exists_isBoundaryContained_iff`, `ChipletPlacement.IsAllBoundaryContained`.
- **Disjunctive Big-M non-overlap and exactness**:
  `ChipletPlacement.boolIndicator`, `ChipletPlacement.sum_boolIndicator_le_three_iff`,
  `ChipletPlacement.IsDisjunctiveNonOverlap`, `ChipletPlacement.IsDisjunctiveNonOverlap.separation`,
  `ChipletPlacement.exists_isDisjunctiveNonOverlap_iff_of_bounds`,
  `ChipletPlacement.IsExactNonOverlap`,
  `ChipletPlacement.isExactNonOverlap_iff_disjoint_openFootprints`,
  `ChipletPlacement.IsGapSeparated`, `ChipletPlacement.exists_disjunctiveNonOverlap_half_iff`,
  `ChipletPlacement.exists_disjunctiveNonOverlap_gap_iff`,
  `ChipletPlacement.exists_disjunctiveNonOverlap_of_le_half`.
- **Initialization and legalization MILPs and objectives**:
  `ChipletPlacement.IsInitialMILPFeasible`, `ChipletPlacement.isInitialMILPFeasible_half_iff`,
  `ChipletPlacement.IsLiteralLegalizeMILPFeasible`,
  `ChipletPlacement.IsLiteralLegalizeMILPFeasible.double_separation`,
  `ChipletPlacement.IsExactLegalizeMILPFeasible`,
  `ChipletPlacement.isExactLegalizeMILPFeasible_iff_gapSeparated`,
  `ChipletPlacement.Microbump.rotatedOffsetX`, `ChipletPlacement.Microbump.rotatedOffsetY`,
  `ChipletPlacement.legalizeWL`, `ChipletPlacement.legalizeWL_eq_totalWirelength`,
  `ChipletPlacement.legalizeWL_nonneg`, `ChipletPlacement.legalizeDSP`,
  `ChipletPlacement.legalizeDSP_nonneg`, `ChipletPlacement.legalizeDSP_eq_zero_iff`,
  `ChipletPlacement.legalizeObj`, `ChipletPlacement.legalizeObjFallback`,
  `ChipletPlacement.legalizeObj_ge_dsp`, `ChipletPlacement.legalizeObj_zero_weight_eq_dsp`,
  `ChipletPlacement.legalizeWL_le_of_isMin_legalizeObj`.
- **Intended-domain benchmark inhabitation and statement-discrepancy witnesses**:
  `ChipletPlacement.exactLegalizeMILPFeasible_nonempty_on_twoChipletBenchmark`,
  `ChipletPlacement.twoChipletBenchmark_initWirelength_eq_totalWirelength`,
  `ChipletPlacement.twoChipletBenchmark_exists_overlapping_init_milp_feasible`,
  `ChipletPlacement.exists_overlapping_init_milp_feasible`,
  `ChipletPlacement.twoSquareChipletProblem`,
  `ChipletPlacement.exists_wellPosed_infeasible_literalLegalizeMILP`,
  `ChipletPlacement.exists_twoChipletBenchmark_exact_not_literal_legalize`,
  `ChipletPlacement.exists_bigM_width_insufficient_for_pos_minGap`.

## Source correspondence

Anchored to `arXiv:2511.17319v1`:

- `Doc/algo.tex`, Section 3.4 (`\label{sec:initial}`, lines 115–133):
  `clumpAbsX`, `clumpAbsY`, `clumpAbsX_eq_rotatedBumpX`, `clumpAbsY_eq_rotatedBumpY`,
  `initWirelength`, `initWirelength_nonneg`, `initWirelength_translate`.
- `Doc/algo.tex`, Section 3.4 (`\label{eq:bound}`, lines 137–142):
  `IsBoundaryContained`, `isBoundaryContained_iff_box`, `isBoundaryContained_iff_footprint_subset`,
  `IsAllBoundaryContained`.
- `Doc/algo.tex`, Section 3.4 (`\label{eq:overlap}`, lines 143–162):
  `boolIndicator`, `IsDisjunctiveNonOverlap`, `IsExactNonOverlap`,
  `exists_disjunctiveNonOverlap_half_iff`, `exists_disjunctiveNonOverlap_of_le_half`,
  `IsInitialMILPFeasible`, `isInitialMILPFeasible_half_iff`,
  `exists_overlapping_init_milp_feasible`.
- `Doc/algo.tex`, Section 3.6 (`\label{sec:legalize}`, lines 237–260):
  `Microbump.rotatedOffsetX`, `Microbump.rotatedOffsetY`, `legalizeWL`,
  `legalizeWL_eq_totalWirelength`, `legalizeDSP`, `legalizeObj`, `legalizeObjFallback`,
  `IsLiteralLegalizeMILPFeasible`, `IsExactLegalizeMILPFeasible`,
  `isExactLegalizeMILPFeasible_iff_gapSeparated`,
  `exactLegalizeMILPFeasible_nonempty_on_twoChipletBenchmark`.

## Formalization Notes

Three statement discrepancies in `Doc/algo.tex`
(`arXiv:2511.17319v1`) are formalized with concrete witnesses on well-posed placement problems and
repaired formulations:

1. **Initialization separation factor (`Doc/algo.tex`, lines 9 & 145–152)**:
   Because `(x_i, y_i)` parameterize chiplet centers, non-overlapping
   axis-aligned rectangles require center separation `(w'_i + w'_j) / 2` along `x` or
   `(h'_i + h'_j) / 2` along `y`, corresponding to `\varepsilon = 0.5` in `\label{eq:overlap}`.
   Every parameter choice `\varepsilon \in [0, 0.5)` reduces the required center distance below
   `(w'_i + w'_j) / 2` and therefore admits placements with strictly overlapping chiplet interiors
   (`twoChipletBenchmark_exists_overlapping_init_milp_feasible`,
   `exists_overlapping_init_milp_feasible`). Setting `\varepsilon = 0.5` restores exact geometric
   non-overlap (`exists_disjunctiveNonOverlap_half_iff`, `isInitialMILPFeasible_half_iff`).
2. **Legalization separation factor (`Doc/algo.tex`, line 255)**:
   Invoking `\label{eq:overlap}` with `\varepsilon = 1` on spacing-inflated dimensions requires
   center separation at least `w'_i + w'_j + 2 w_gap` along `x` or `h'_i + h'_j + 2 w_gap` along
   `y` (`IsLiteralLegalizeMILPFeasible.double_separation`), double the physical center-to-center
   threshold `(w'_i + w'_j) / 2 + w_gap`. Consequently, well-posed 2-chiplet instances that fit
   side-by-side with ample clearance — such as two `16 × 16` chiplets on a `39 × 39` interposer —
   have empty feasible set under `\varepsilon = 1` across all orientations
   (`exists_wellPosed_infeasible_literalLegalizeMILP`), and valid `w_gap`-separated layouts on
   `twoChipletBenchmark` are excluded (`exists_twoChipletBenchmark_exact_not_literal_legalize`).
3. **Big-M constant under positive inter-chiplet spacing (`Doc/algo.tex`, lines 146–149 & 255)**:
   When `\label{eq:overlap}` uses `\varepsilon = 0.5` on `w_gap`-inflated chiplet dimensions while
   `\label{eq:bound}` retains physical chiplet dimensions inside `[0, W] × [0, H]`, chiplets placed
   against opposite `x`-boundaries and separated along `y` satisfy
   `x_i - x_j + (w'_i + w'_j) / 2 + w_gap = W + w_gap > W`, violating the relaxed Big-M inequality
   with constant `W` whenever `w_gap > 0` (`exists_bigM_width_insufficient_for_pos_minGap`). Using
   Big-M constants `(W + w_gap, H + w_gap)` yields unconditional exactness
   (`exists_disjunctiveNonOverlap_gap_iff`, `isExactLegalizeMILPFeasible_iff_gapSeparated`).
-/

@[expose] public section

namespace ChipletPlacement

/-! ### 1. Binary clump rotation and initialization wirelength proxy -/

section ClumpRotationAndInitWL

@[simp]
theorem DiscretePlacement.translate_x {ι : Type*} (dx dy : ℝ) (P : DiscretePlacement ι) (i : ι) :
    (P.translate dx dy).x i = P.x i + dx := rfl

@[simp]
theorem DiscretePlacement.translate_y {ι : Type*} (dx dy : ℝ) (P : DiscretePlacement ι) (i : ι) :
    (P.translate dx dy).y i = P.y i + dy := rfl

@[simp]
theorem DiscretePlacement.translate_orient {ι : Type*} (dx dy : ℝ) (P : DiscretePlacement ι) :
    (P.translate dx dy).orient = P.orient := rfl

/-- Absolute x-coordinate of a microbump clump with local centroid offset `(ox, oy)` on a chiplet
centered at `xi` under discrete orientation `o`, expressed linearly in `(o.uVal, o.vVal)`. -/
def clumpAbsX (xi : ℝ) (o : Orientation) (ox oy : ℝ) : ℝ :=
  xi + (1 - o.uVal - o.vVal) * ox - (o.vVal - o.uVal) * oy

/-- Definitional expansion of `clumpAbsX`. -/
theorem clumpAbsX_def (xi : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsX xi o ox oy = xi + (1 - o.uVal - o.vVal) * ox - (o.vVal - o.uVal) * oy := rfl

@[simp] theorem clumpAbsX_deg0 (xi ox oy : ℝ) : clumpAbsX xi .deg0 ox oy = xi + ox := by
  simp [clumpAbsX_def]

@[simp] theorem clumpAbsX_deg90 (xi ox oy : ℝ) : clumpAbsX xi .deg90 ox oy = xi - oy := by
  simp [clumpAbsX_def]

@[simp] theorem clumpAbsX_deg180 (xi ox oy : ℝ) : clumpAbsX xi .deg180 ox oy = xi - ox := by
  rw [clumpAbsX_def, Orientation.uVal_deg180, Orientation.vVal_deg180]; ring

@[simp] theorem clumpAbsX_deg270 (xi ox oy : ℝ) : clumpAbsX xi .deg270 ox oy = xi + oy := by
  rw [clumpAbsX_def, Orientation.uVal_deg270, Orientation.vVal_deg270]; ring

@[simp] theorem clumpAbsX_zero_offset (xi : ℝ) (o : Orientation) : clumpAbsX xi o 0 0 = xi := by
  simp [clumpAbsX_def]

@[simp]
theorem clumpAbsX_add_center (xi dx : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsX (xi + dx) o ox oy = clumpAbsX xi o ox oy + dx := by
  rw [clumpAbsX_def, clumpAbsX_def]; ring

/-- The binary-linear clump x-coordinate `clumpAbsX` agrees identically with trigonometric
counterclockwise rotation `rotatedBumpX`. -/
theorem clumpAbsX_eq_rotatedBumpX (xi : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsX xi o ox oy = rotatedBumpX xi ox oy o.angleRad :=
  (rotatedBump_eq_binaryLinear xi 0 ox oy o).1.symm

/-- Absolute y-coordinate of a microbump clump with local centroid offset `(ox, oy)` on a chiplet
centered at `yi` under discrete orientation `o`, expressed linearly in `(o.uVal, o.vVal)`. -/
def clumpAbsY (yi : ℝ) (o : Orientation) (ox oy : ℝ) : ℝ :=
  yi + (o.vVal - o.uVal) * ox + (1 - o.uVal - o.vVal) * oy

/-- Definitional expansion of `clumpAbsY`. -/
theorem clumpAbsY_def (yi : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsY yi o ox oy = yi + (o.vVal - o.uVal) * ox + (1 - o.uVal - o.vVal) * oy := rfl

@[simp] theorem clumpAbsY_deg0 (yi ox oy : ℝ) : clumpAbsY yi .deg0 ox oy = yi + oy := by
  simp [clumpAbsY_def]

@[simp] theorem clumpAbsY_deg90 (yi ox oy : ℝ) : clumpAbsY yi .deg90 ox oy = yi + ox := by
  simp [clumpAbsY_def]

@[simp] theorem clumpAbsY_deg180 (yi ox oy : ℝ) : clumpAbsY yi .deg180 ox oy = yi - oy := by
  rw [clumpAbsY_def, Orientation.uVal_deg180, Orientation.vVal_deg180]; ring

@[simp] theorem clumpAbsY_deg270 (yi ox oy : ℝ) : clumpAbsY yi .deg270 ox oy = yi - ox := by
  rw [clumpAbsY_def, Orientation.uVal_deg270, Orientation.vVal_deg270]; ring

@[simp] theorem clumpAbsY_zero_offset (yi : ℝ) (o : Orientation) : clumpAbsY yi o 0 0 = yi := by
  simp [clumpAbsY_def]

@[simp]
theorem clumpAbsY_add_center (yi dy : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsY (yi + dy) o ox oy = clumpAbsY yi o ox oy + dy := by
  rw [clumpAbsY_def, clumpAbsY_def]; ring

/-- The binary-linear clump y-coordinate `clumpAbsY` agrees identically with trigonometric
counterclockwise rotation `rotatedBumpY`. -/
theorem clumpAbsY_eq_rotatedBumpY (yi : ℝ) (o : Orientation) (ox oy : ℝ) :
    clumpAbsY yi o ox oy = rotatedBumpY yi ox oy o.angleRad :=
  (rotatedBump_eq_binaryLinear 0 yi ox oy o).2.symm

/-- Binary clump rotation preserves squared Euclidean offset distance from the chiplet center. -/
theorem clumpAbs_dist_sq (xi yi : ℝ) (o : Orientation) (ox oy : ℝ) :
    (clumpAbsX xi o ox oy - xi) ^ 2 + (clumpAbsY yi o ox oy - yi) ^ 2 = ox ^ 2 + oy ^ 2 := by
  rw [clumpAbsX_eq_rotatedBumpX, clumpAbsY_eq_rotatedBumpY]
  exact rotatedBump_dist_sq xi yi ox oy o.angleRad

/-- Under a discrete placement `P`, `clumpAbsX` at microbump `b` equals `b.absX P.pose`. -/
theorem clumpAbsX_eq_microbump_absX {ι : Type*} (P : DiscretePlacement ι) (b : Microbump ι) :
    clumpAbsX (P.x b.chiplet) (P.orient b.chiplet) b.offsetX b.offsetY = b.absX P.pose := by
  rw [Microbump.absX_def, DiscretePlacement.pose_x, DiscretePlacement.pose_θ,
    clumpAbsX_eq_rotatedBumpX]

/-- Under a discrete placement `P`, `clumpAbsY` at microbump `b` equals `b.absY P.pose`. -/
theorem clumpAbsY_eq_microbump_absY {ι : Type*} (P : DiscretePlacement ι) (b : Microbump ι) :
    clumpAbsY (P.y b.chiplet) (P.orient b.chiplet) b.offsetX b.offsetY = b.absY P.pose := by
  rw [Microbump.absY_def, DiscretePlacement.pose_y, DiscretePlacement.pose_θ,
    clumpAbsY_eq_rotatedBumpY]

/-- Bump-clump-aware initialization wirelength proxy summing net multiplicity `A p` times the
planar Manhattan distance between the rotated clump centroids `(offsetX i j, offsetY i j)` on
chiplet `i` and `(offsetX j i, offsetY j i)` on chiplet `j` across connected pairs `p ∈ pairs`. -/
def initWirelength {ι : Type*} (pairs : Finset (ι × ι)) (A : ι × ι → ℝ)
    (offsetX offsetY : ι → ι → ℝ) (P : DiscretePlacement ι) : ℝ :=
  ∑ p ∈ pairs, A p * manhattanDist
    (clumpAbsX (P.x p.1) (P.orient p.1) (offsetX p.1 p.2) (offsetY p.1 p.2))
    (clumpAbsY (P.y p.1) (P.orient p.1) (offsetX p.1 p.2) (offsetY p.1 p.2))
    (clumpAbsX (P.x p.2) (P.orient p.2) (offsetX p.2 p.1) (offsetY p.2 p.1))
    (clumpAbsY (P.y p.2) (P.orient p.2) (offsetX p.2 p.1) (offsetY p.2 p.1))

/-- Definitional expansion of `initWirelength`. -/
theorem initWirelength_def {ι : Type*} (pairs : Finset (ι × ι)) (A : ι × ι → ℝ)
    (offsetX offsetY : ι → ι → ℝ) (P : DiscretePlacement ι) :
    initWirelength pairs A offsetX offsetY P =
      ∑ p ∈ pairs, A p * manhattanDist
        (clumpAbsX (P.x p.1) (P.orient p.1) (offsetX p.1 p.2) (offsetY p.1 p.2))
        (clumpAbsY (P.y p.1) (P.orient p.1) (offsetX p.1 p.2) (offsetY p.1 p.2))
        (clumpAbsX (P.x p.2) (P.orient p.2) (offsetX p.2 p.1) (offsetY p.2 p.1))
        (clumpAbsY (P.y p.2) (P.orient p.2) (offsetX p.2 p.1) (offsetY p.2 p.1)) := rfl

@[simp]
theorem initWirelength_empty {ι : Type*} (A : ι × ι → ℝ) (offsetX offsetY : ι → ι → ℝ)
    (P : DiscretePlacement ι) :
    initWirelength (∅ : Finset (ι × ι)) A offsetX offsetY P = 0 := by
  simp [initWirelength_def]

/-- The initialization wirelength proxy is nonnegative whenever all pair weights `A p` on
`pairs` are nonnegative. -/
theorem initWirelength_nonneg {ι : Type*} {pairs : Finset (ι × ι)} {A : ι × ι → ℝ}
    (hA : ∀ p ∈ pairs, 0 ≤ A p) (offsetX offsetY : ι → ι → ℝ) (P : DiscretePlacement ι) :
    0 ≤ initWirelength pairs A offsetX offsetY P :=
  Finset.sum_nonneg fun p hp ↦ mul_nonneg (hA p hp) (manhattanDist_nonneg _ _ _ _)

/-- Rigid translation of all chiplet centers preserves `initWirelength`. -/
@[simp]
theorem initWirelength_translate {ι : Type*} (pairs : Finset (ι × ι)) (A : ι × ι → ℝ)
    (offsetX offsetY : ι → ι → ℝ) (P : DiscretePlacement ι) (dx dy : ℝ) :
    initWirelength pairs A offsetX offsetY (P.translate dx dy) =
      initWirelength pairs A offsetX offsetY P := by
  simp [initWirelength_def]

end ClumpRotationAndInitWL

/-! ### 2. Boundary containment -/

section BoundaryContainment

/-- Uniformly inflating nominal width and height by `c` increases `rotatedWidth` by `c` across
all legal orientations. -/
@[simp]
theorem rotatedWidth_add_const (w h c : ℝ) (o : Orientation) :
    rotatedWidth (w + c) (h + c) o = rotatedWidth w h o + c := by
  rw [rotatedWidth_def, rotatedWidth_def]
  linear_combination c * o.abs_one_sub_uVal_sub_vVal_add_abs_vVal_sub_uVal

/-- Uniformly inflating nominal width and height by `c` increases `rotatedHeight` by `c` across
all legal orientations. -/
@[simp]
theorem rotatedHeight_add_const (w h c : ℝ) (o : Orientation) :
    rotatedHeight (w + c) (h + c) o = rotatedHeight w h o + c := by
  rw [rotatedHeight_def, rotatedHeight_def]
  linear_combination c * o.abs_one_sub_uVal_sub_vVal_add_abs_vVal_sub_uVal

/-- Interposer boundary containment constraint for a chiplet of nominal size `(w, h)` centered at
`(x, y)` with orientation `o` inside `[0, W] × [0, H]`. -/
def IsBoundaryContained (W H w h x y : ℝ) (o : Orientation) : Prop :=
  rotatedWidth w h o / 2 ≤ x ∧ x ≤ W - rotatedWidth w h o / 2 ∧
    rotatedHeight w h o / 2 ≤ y ∧ y ≤ H - rotatedHeight w h o / 2

/-- Definitional expansion of `IsBoundaryContained`. -/
theorem isBoundaryContained_def (W H w h x y : ℝ) (o : Orientation) :
    IsBoundaryContained W H w h x y o =
      (rotatedWidth w h o / 2 ≤ x ∧ x ≤ W - rotatedWidth w h o / 2 ∧
        rotatedHeight w h o / 2 ≤ y ∧ y ≤ H - rotatedHeight w h o / 2) := rfl

@[simp, grind =]
theorem isBoundaryContained_iff (W H w h x y : ℝ) (o : Orientation) :
    IsBoundaryContained W H w h x y o ↔
      rotatedWidth w h o / 2 ≤ x ∧ x ≤ W - rotatedWidth w h o / 2 ∧
        rotatedHeight w h o / 2 ≤ y ∧ y ≤ H - rotatedHeight w h o / 2 := Iff.rfl

/-- Equivalence between `IsBoundaryContained` and axis-aligned edge bounds
`0 ≤ x - w' / 2`, `x + w' / 2 ≤ W`, `0 ≤ y - h' / 2`, `y + h' / 2 ≤ H`. -/
theorem isBoundaryContained_iff_box (W H w h x y : ℝ) (o : Orientation) :
    IsBoundaryContained W H w h x y o ↔
      0 ≤ x - rotatedWidth w h o / 2 ∧ x + rotatedWidth w h o / 2 ≤ W ∧
        0 ≤ y - rotatedHeight w h o / 2 ∧ y + rotatedHeight w h o / 2 ≤ H := by
  rw [isBoundaryContained_iff]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- For nonnegative chiplet dimensions `(w, h)`, `IsBoundaryContained` holds if and only if the
closed rotated chiplet footprint is contained in `[0, W] × [0, H]`. -/
theorem isBoundaryContained_iff_footprint_subset (W H : ℝ) {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (x y : ℝ) (o : Orientation) :
    IsBoundaryContained W H w h x y o ↔
      Set.Icc (x - rotatedWidth w h o / 2) (x + rotatedWidth w h o / 2) ×ˢ
          Set.Icc (y - rotatedHeight w h o / 2) (y + rotatedHeight w h o / 2) ⊆
        Set.Icc 0 W ×ˢ Set.Icc 0 H := by
  rw [isBoundaryContained_iff_box]
  have hw' : 0 ≤ rotatedWidth w h o := rotatedWidth_nonneg hw hh o
  have hh' : 0 ≤ rotatedHeight w h o := rotatedHeight_nonneg hw hh o
  constructor
  · rintro ⟨hx0, hxW, hy0, hyH⟩ ⟨p, q⟩ ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hsub
    have hlo : (x - rotatedWidth w h o / 2, y - rotatedHeight w h o / 2) ∈
        Set.Icc (x - rotatedWidth w h o / 2) (x + rotatedWidth w h o / 2) ×ˢ
          Set.Icc (y - rotatedHeight w h o / 2) (y + rotatedHeight w h o / 2) :=
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hhi : (x + rotatedWidth w h o / 2, y + rotatedHeight w h o / 2) ∈
        Set.Icc (x - rotatedWidth w h o / 2) (x + rotatedWidth w h o / 2) ×ˢ
          Set.Icc (y - rotatedHeight w h o / 2) (y + rotatedHeight w h o / 2) :=
      ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
    obtain ⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩ := hsub hlo
    obtain ⟨⟨_, hxW⟩, ⟨_, hyH⟩⟩ := hsub hhi
    exact ⟨hx0, hxW, hy0, hyH⟩

/-- Boundary containment implies that the rotated chiplet width does not exceed `W`. -/
theorem IsBoundaryContained.rotatedWidth_le {W H w h x y : ℝ} {o : Orientation}
    (hb : IsBoundaryContained W H w h x y o) : rotatedWidth w h o ≤ W := by
  rw [isBoundaryContained_iff] at hb; linarith

/-- Boundary containment implies that the rotated chiplet height does not exceed `H`. -/
theorem IsBoundaryContained.rotatedHeight_le {W H w h x y : ℝ} {o : Orientation}
    (hb : IsBoundaryContained W H w h x y o) : rotatedHeight w h o ≤ H := by
  rw [isBoundaryContained_iff] at hb; linarith

/-- A boundary-contained center `(x, y)` exists for orientation `o` if and only if the rotated
chiplet dimensions fit within `(W, H)`. -/
theorem exists_isBoundaryContained_iff (W H w h : ℝ) (o : Orientation) :
    (∃ x y : ℝ, IsBoundaryContained W H w h x y o) ↔
      rotatedWidth w h o ≤ W ∧ rotatedHeight w h o ≤ H := by
  refine ⟨fun ⟨_, _, hb⟩ ↦ ⟨hb.rotatedWidth_le, hb.rotatedHeight_le⟩, fun ⟨hw, hh⟩ ↦ ?_⟩
  refine ⟨W / 2, H / 2, ?_⟩
  rw [isBoundaryContained_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Placement-wide boundary containment requiring every chiplet `i : ι` to lie inside the
interposer `[0, ip.width] × [0, ip.height]` under its assigned orientation. -/
def IsAllBoundaryContained {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (P : DiscretePlacement ι) : Prop :=
  ∀ i : ι, IsBoundaryContained ip.width ip.height
    (chiplets i).width (chiplets i).height (P.x i) (P.y i) (P.orient i)

/-- Definitional expansion of `IsAllBoundaryContained`. -/
theorem isAllBoundaryContained_def {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (P : DiscretePlacement ι) :
    IsAllBoundaryContained ip chiplets P =
      ∀ i : ι, IsBoundaryContained ip.width ip.height
        (chiplets i).width (chiplets i).height (P.x i) (P.y i) (P.orient i) := rfl

@[simp, grind =]
theorem isAllBoundaryContained_iff {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (P : DiscretePlacement ι) :
    IsAllBoundaryContained ip chiplets P ↔
      ∀ i : ι, IsBoundaryContained ip.width ip.height
        (chiplets i).width (chiplets i).height (P.x i) (P.y i) (P.orient i) := Iff.rfl

end BoundaryContainment

/-! ### 3. Disjunctive Big-M non-overlap constraints and exactness -/

section DisjunctiveNonOverlap

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma fin2_ne_cases {i j : Fin 2} (hij : i ≠ j) :
    i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

/-- Real `{0, 1}` indicator value associated with a Boolean MILP binary variable. -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional expansion of `boolIndicator`. -/
theorem boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl

@[simp] theorem boolIndicator_false : boolIndicator false = 0 := rfl
@[simp] theorem boolIndicator_true : boolIndicator true = 1 := rfl

/-- Boolean indicator values lie in `{0, 1}`. -/
theorem boolIndicator_mem_zero_one (b : Bool) : boolIndicator b = 0 ∨ boolIndicator b = 1 := by
  cases b <;> simp

/-- Boolean indicator values are nonnegative. -/
theorem boolIndicator_nonneg (b : Bool) : 0 ≤ boolIndicator b := by
  cases b <;> norm_num

/-- Boolean indicator values are bounded above by `1`. -/
theorem boolIndicator_le_one (b : Bool) : boolIndicator b ≤ 1 := by
  cases b <;> norm_num

/-- The four-binary Big-M cardinality bound `∑_{k=0}^3 δ_k ≤ 3` holds if and only if at least one
of the four Boolean variables is `false` (`0`). -/
theorem sum_boolIndicator_le_three_iff (δ : Fin 4 → Bool) :
    ∑ k : Fin 4, boolIndicator (δ k) ≤ 3 ↔ ∃ k : Fin 4, δ k = false := by
  rw [Fin.sum_univ_four]
  constructor
  · intro hsum
    by_contra! hall
    have h0 : δ 0 = true := Bool.eq_true_of_not_eq_false (hall 0)
    have h1 : δ 1 = true := Bool.eq_true_of_not_eq_false (hall 1)
    have h2 : δ 2 = true := Bool.eq_true_of_not_eq_false (hall 2)
    have h3 : δ 3 = true := Bool.eq_true_of_not_eq_false (hall 3)
    rw [h0, h1, h2, h3] at hsum
    norm_num at hsum
  · rintro ⟨k, hk⟩
    have hb0 := boolIndicator_le_one (δ 0)
    have hb1 := boolIndicator_le_one (δ 1)
    have hb2 := boolIndicator_le_one (δ 2)
    have hb3 := boolIndicator_le_one (δ 3)
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      [rw [hk, boolIndicator_false]; rw [hk, boolIndicator_false];
        rw [hk, boolIndicator_false]; rw [hk, boolIndicator_false]] <;> linarith

/-- Four-inequality disjunctive Big-M separation system for two chiplets centered at `(x₁, y₁)`
and `(x₂, y₂)` with effective rotated dimensions `(w₁, h₁)` and `(w₂, h₂)`, Big-M constants
`(Mx, My)`, separation factor `ε`, and auxiliary binary vector `δ : Fin 4 → Bool`. -/
def IsDisjunctiveNonOverlap (Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ) (δ : Fin 4 → Bool) : Prop :=
  x₁ + (w₁ + w₂) * ε ≤ x₂ + Mx * boolIndicator (δ 0) ∧
    x₂ + (w₁ + w₂) * ε ≤ x₁ + Mx * boolIndicator (δ 1) ∧
    y₁ + (h₁ + h₂) * ε ≤ y₂ + My * boolIndicator (δ 2) ∧
    y₂ + (h₁ + h₂) * ε ≤ y₁ + My * boolIndicator (δ 3) ∧
    ∑ k : Fin 4, boolIndicator (δ k) ≤ 3

/-- Definitional expansion of `IsDisjunctiveNonOverlap`. -/
theorem isDisjunctiveNonOverlap_def (Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ) (δ : Fin 4 → Bool) :
    IsDisjunctiveNonOverlap Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε δ =
      (x₁ + (w₁ + w₂) * ε ≤ x₂ + Mx * boolIndicator (δ 0) ∧
        x₂ + (w₁ + w₂) * ε ≤ x₁ + Mx * boolIndicator (δ 1) ∧
        y₁ + (h₁ + h₂) * ε ≤ y₂ + My * boolIndicator (δ 2) ∧
        y₂ + (h₁ + h₂) * ε ≤ y₁ + My * boolIndicator (δ 3) ∧
        ∑ k : Fin 4, boolIndicator (δ k) ≤ 3) := rfl

@[simp, grind =]
theorem isDisjunctiveNonOverlap_iff (Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ) (δ : Fin 4 → Bool) :
    IsDisjunctiveNonOverlap Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε δ ↔
      x₁ + (w₁ + w₂) * ε ≤ x₂ + Mx * boolIndicator (δ 0) ∧
        x₂ + (w₁ + w₂) * ε ≤ x₁ + Mx * boolIndicator (δ 1) ∧
        y₁ + (h₁ + h₂) * ε ≤ y₂ + My * boolIndicator (δ 2) ∧
        y₂ + (h₁ + h₂) * ε ≤ y₁ + My * boolIndicator (δ 3) ∧
        ∑ k : Fin 4, boolIndicator (δ k) ≤ 3 := Iff.rfl

/-- Symmetry of `IsDisjunctiveNonOverlap` under swapping chiplet indices `(1, 2) ↦ (2, 1)` and
permuting `δ ↦ ![δ 1, δ 0, δ 3, δ 2]`. -/
theorem IsDisjunctiveNonOverlap.symm {Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ} {δ : Fin 4 → Bool}
    (h : IsDisjunctiveNonOverlap Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε δ) :
    IsDisjunctiveNonOverlap Mx My w₂ h₂ w₁ h₁ x₂ y₂ x₁ y₁ ε ![δ 1, δ 0, δ 3, δ 2] := by
  rcases h with ⟨h0, h1, h2, h3, hsum⟩
  rw [Fin.sum_univ_four] at hsum
  rw [isDisjunctiveNonOverlap_iff, Fin.sum_univ_four]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Unconditional soundness of `IsDisjunctiveNonOverlap`: regardless of `(Mx, My)`, at least one
active disjunction enforces `(w₁ + w₂) * ε ≤ |x₁ - x₂|` or `(h₁ + h₂) * ε ≤ |y₁ - y₂|`. -/
theorem IsDisjunctiveNonOverlap.separation {Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ}
    {δ : Fin 4 → Bool} (h : IsDisjunctiveNonOverlap Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε δ) :
    (w₁ + w₂) * ε ≤ |x₁ - x₂| ∨ (h₁ + h₂) * ε ≤ |y₁ - y₂| := by
  rcases h with ⟨h0, h1, h2, h3, hsum⟩
  obtain ⟨k, hk⟩ := (sum_boolIndicator_le_three_iff δ).mp hsum
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · rw [hk, boolIndicator_false, mul_zero, add_zero] at h0
    exact Or.inl (le_abs.mpr (Or.inr (by linarith)))
  · rw [hk, boolIndicator_false, mul_zero, add_zero] at h1
    exact Or.inl (le_abs.mpr (Or.inl (by linarith)))
  · rw [hk, boolIndicator_false, mul_zero, add_zero] at h2
    exact Or.inr (le_abs.mpr (Or.inr (by linarith)))
  · rw [hk, boolIndicator_false, mul_zero, add_zero] at h3
    exact Or.inr (le_abs.mpr (Or.inl (by linarith)))

/-- Exact Big-M characterization under valid upper-bound constants `(Mx, My)`: when all four
relaxed inequalities hold at `δ_k = 1`, `IsDisjunctiveNonOverlap` is satisfiable if and only if
`(w₁ + w₂) * ε ≤ |x₁ - x₂| ∨ (h₁ + h₂) * ε ≤ |y₁ - y₂|`. -/
theorem exists_isDisjunctiveNonOverlap_iff_of_bounds {Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ}
    (hx₁₂ : x₁ + (w₁ + w₂) * ε ≤ x₂ + Mx) (hx₂₁ : x₂ + (w₁ + w₂) * ε ≤ x₁ + Mx)
    (hy₁₂ : y₁ + (h₁ + h₂) * ε ≤ y₂ + My) (hy₂₁ : y₂ + (h₁ + h₂) * ε ≤ y₁ + My) :
    (∃ δ : Fin 4 → Bool, IsDisjunctiveNonOverlap Mx My w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε δ) ↔
      (w₁ + w₂) * ε ≤ |x₁ - x₂| ∨ (h₁ + h₂) * ε ≤ |y₁ - y₂| := by
  refine ⟨fun ⟨_, hδ⟩ ↦ hδ.separation, ?_⟩
  rintro (hx | hy)
  · rcases le_abs.mp hx with hx' | hx'
    · refine ⟨![true, false, true, true], ?_⟩
      rw [isDisjunctiveNonOverlap_iff, Fin.sum_univ_four]
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, boolIndicator_true, boolIndicator_false,
        mul_one, mul_zero, add_zero]
      exact ⟨hx₁₂, by linarith, hy₁₂, hy₂₁, by norm_num⟩
    · refine ⟨![false, true, true, true], ?_⟩
      rw [isDisjunctiveNonOverlap_iff, Fin.sum_univ_four]
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, boolIndicator_true, boolIndicator_false,
        mul_one, mul_zero, add_zero]
      exact ⟨by linarith, hx₂₁, hy₁₂, hy₂₁, by norm_num⟩
  · rcases le_abs.mp hy with hy' | hy'
    · refine ⟨![true, true, true, false], ?_⟩
      rw [isDisjunctiveNonOverlap_iff, Fin.sum_univ_four]
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, boolIndicator_true, boolIndicator_false,
        mul_one, mul_zero, add_zero]
      exact ⟨hx₁₂, hx₂₁, hy₁₂, by linarith, by norm_num⟩
    · refine ⟨![true, true, false, true], ?_⟩
      rw [isDisjunctiveNonOverlap_iff, Fin.sum_univ_four]
      simp only [vec4_0, vec4_1, vec4_2, vec4_3, boolIndicator_true, boolIndicator_false,
        mul_one, mul_zero, add_zero]
      exact ⟨hx₁₂, hx₂₁, by linarith, hy₂₁, by norm_num⟩

/-- Exact geometric non-overlap (disjoint open interiors, boundary touching permitted) of two
axis-aligned rectangles centered at `(x₁, y₁)` and `(x₂, y₂)` with dimensions `(w₁, h₁)` and
`(w₂, h₂)`. -/
def IsExactNonOverlap (w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ) : Prop :=
  (w₁ + w₂) / 2 ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 ≤ |y₁ - y₂|

/-- Definitional expansion of `IsExactNonOverlap`. -/
theorem isExactNonOverlap_def (w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ) :
    IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ =
      ((w₁ + w₂) / 2 ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 ≤ |y₁ - y₂|) := rfl

@[simp, grind =]
theorem isExactNonOverlap_iff (w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ) :
    IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ↔
      (w₁ + w₂) / 2 ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 ≤ |y₁ - y₂| := Iff.rfl

/-- Symmetry of `IsExactNonOverlap` under exchanging the two rectangles. -/
theorem IsExactNonOverlap.symm {w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ}
    (h : IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂) :
    IsExactNonOverlap w₂ h₂ w₁ h₁ x₂ y₂ x₁ y₁ := by
  rw [isExactNonOverlap_iff] at h ⊢
  rwa [add_comm w₂ w₁, abs_sub_comm x₂ x₁, add_comm h₂ h₁, abs_sub_comm y₂ y₁]

/-- For strictly positive dimensions `(w₁, h₁)` and `(w₂, h₂)`, `IsExactNonOverlap` holds if and
only if the open rectangular interiors of the two chiplets are disjoint. -/
theorem isExactNonOverlap_iff_disjoint_openFootprints {w₁ h₁ w₂ h₂ : ℝ}
    (hw₁ : 0 < w₁) (hh₁ : 0 < h₁) (hw₂ : 0 < w₂) (hh₂ : 0 < h₂) (x₁ y₁ x₂ y₂ : ℝ) :
    IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ↔
      Disjoint
        (Set.Ioo (x₁ - w₁ / 2) (x₁ + w₁ / 2) ×ˢ Set.Ioo (y₁ - h₁ / 2) (y₁ + h₁ / 2))
        (Set.Ioo (x₂ - w₂ / 2) (x₂ + w₂ / 2) ×ˢ Set.Ioo (y₂ - h₂ / 2) (y₂ + h₂ / 2)) := by
  rw [isExactNonOverlap_iff]
  constructor
  · rw [Set.disjoint_left]
    rintro (hx | hy) ⟨p, q⟩ ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ ⟨⟨hp3, hp4⟩, ⟨hq3, hq4⟩⟩
    · rcases le_abs.mp hx with hx' | hx' <;> linarith
    · rcases le_abs.mp hy with hy' | hy' <;> linarith
  · intro hdisj
    by_contra! hov
    obtain ⟨hx1, hx2⟩ := abs_lt.mp hov.1
    obtain ⟨hy1, hy2⟩ := abs_lt.mp hov.2
    have hlux : max (x₁ - w₁ / 2) (x₂ - w₂ / 2) < min (x₁ + w₁ / 2) (x₂ + w₂ / 2) :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have hluy : max (y₁ - h₁ / 2) (y₂ - h₂ / 2) < min (y₁ + h₁ / 2) (y₂ + h₂ / 2) :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have hmx_lo : max (x₁ - w₁ / 2) (x₂ - w₂ / 2) <
        (max (x₁ - w₁ / 2) (x₂ - w₂ / 2) + min (x₁ + w₁ / 2) (x₂ + w₂ / 2)) / 2 := by linarith
    have hmx_hi : (max (x₁ - w₁ / 2) (x₂ - w₂ / 2) + min (x₁ + w₁ / 2) (x₂ + w₂ / 2)) / 2 <
        min (x₁ + w₁ / 2) (x₂ + w₂ / 2) := by linarith
    have hmy_lo : max (y₁ - h₁ / 2) (y₂ - h₂ / 2) <
        (max (y₁ - h₁ / 2) (y₂ - h₂ / 2) + min (y₁ + h₁ / 2) (y₂ + h₂ / 2)) / 2 := by linarith
    have hmy_hi : (max (y₁ - h₁ / 2) (y₂ - h₂ / 2) + min (y₁ + h₁ / 2) (y₂ + h₂ / 2)) / 2 <
        min (y₁ + h₁ / 2) (y₂ + h₂ / 2) := by linarith
    have hmem1 :
        ((max (x₁ - w₁ / 2) (x₂ - w₂ / 2) + min (x₁ + w₁ / 2) (x₂ + w₂ / 2)) / 2,
          (max (y₁ - h₁ / 2) (y₂ - h₂ / 2) + min (y₁ + h₁ / 2) (y₂ + h₂ / 2)) / 2) ∈
          Set.Ioo (x₁ - w₁ / 2) (x₁ + w₁ / 2) ×ˢ Set.Ioo (y₁ - h₁ / 2) (y₁ + h₁ / 2) :=
      ⟨⟨(le_max_left _ _).trans_lt hmx_lo, hmx_hi.trans_le (min_le_left _ _)⟩,
        ⟨(le_max_left _ _).trans_lt hmy_lo, hmy_hi.trans_le (min_le_left _ _)⟩⟩
    have hmem2 :
        ((max (x₁ - w₁ / 2) (x₂ - w₂ / 2) + min (x₁ + w₁ / 2) (x₂ + w₂ / 2)) / 2,
          (max (y₁ - h₁ / 2) (y₂ - h₂ / 2) + min (y₁ + h₁ / 2) (y₂ + h₂ / 2)) / 2) ∈
          Set.Ioo (x₂ - w₂ / 2) (x₂ + w₂ / 2) ×ˢ Set.Ioo (y₂ - h₂ / 2) (y₂ + h₂ / 2) :=
      ⟨⟨(le_max_right _ _).trans_lt hmx_lo, hmx_hi.trans_le (min_le_right _ _)⟩,
        ⟨(le_max_right _ _).trans_lt hmy_lo, hmy_hi.trans_le (min_le_right _ _)⟩⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-- Geometric separation with minimum edge-to-edge spacing `gap` between two axis-aligned
rectangles centered at `(x₁, y₁)` and `(x₂, y₂)` with dimensions `(w₁, h₁)` and `(w₂, h₂)`. -/
def IsGapSeparated (w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ) : Prop :=
  (w₁ + w₂) / 2 + gap ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 + gap ≤ |y₁ - y₂|

/-- Definitional expansion of `IsGapSeparated`. -/
theorem isGapSeparated_def (w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ) :
    IsGapSeparated w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ =
      ((w₁ + w₂) / 2 + gap ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 + gap ≤ |y₁ - y₂|) := rfl

@[simp, grind =]
theorem isGapSeparated_iff (w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ) :
    IsGapSeparated w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ ↔
      (w₁ + w₂) / 2 + gap ≤ |x₁ - x₂| ∨ (h₁ + h₂) / 2 + gap ≤ |y₁ - y₂| := Iff.rfl

theorem isGapSeparated_zero_iff (w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ) :
    IsGapSeparated w₁ h₁ w₂ h₂ 0 x₁ y₁ x₂ y₂ ↔ IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ := by
  simp [isGapSeparated_iff, isExactNonOverlap_iff]

/-- Symmetry of `IsGapSeparated` under exchanging the two rectangles. -/
theorem IsGapSeparated.symm {w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ}
    (h : IsGapSeparated w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂) :
    IsGapSeparated w₂ h₂ w₁ h₁ gap x₂ y₂ x₁ y₁ := by
  rw [isGapSeparated_iff] at h ⊢
  rwa [add_comm w₂ w₁, abs_sub_comm x₂ x₁, add_comm h₂ h₁, abs_sub_comm y₂ y₁]

/-- Nonnegative minimum spacing implies exact non-overlap. -/
theorem IsGapSeparated.isExactNonOverlap {w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ} (hgap : 0 ≤ gap)
    (h : IsGapSeparated w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂) :
    IsExactNonOverlap w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ := by
  rw [isGapSeparated_iff] at h
  rw [isExactNonOverlap_iff]
  rcases h with hx | hy <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Exactness of the disjunctive Big-M formulation at `ε = 1 / 2`: under interposer boundary
containment `(W, H)` for both chiplets, `IsDisjunctiveNonOverlap W H ... (1 / 2) δ` is satisfiable
if and only if `IsExactNonOverlap` holds. -/
theorem exists_disjunctiveNonOverlap_half_iff {W H w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ : ℝ}
    {o₁ o₂ : Orientation} (hb₁ : IsBoundaryContained W H w₁ h₁ x₁ y₁ o₁)
    (hb₂ : IsBoundaryContained W H w₂ h₂ x₂ y₂ o₂) :
    (∃ δ : Fin 4 → Bool, IsDisjunctiveNonOverlap W H
        (rotatedWidth w₁ h₁ o₁) (rotatedHeight w₁ h₁ o₁)
        (rotatedWidth w₂ h₂ o₂) (rotatedHeight w₂ h₂ o₂) x₁ y₁ x₂ y₂ (1 / 2) δ) ↔
      IsExactNonOverlap (rotatedWidth w₁ h₁ o₁) (rotatedHeight w₁ h₁ o₁)
        (rotatedWidth w₂ h₂ o₂) (rotatedHeight w₂ h₂ o₂) x₁ y₁ x₂ y₂ := by
  rw [isBoundaryContained_iff] at hb₁ hb₂
  rw [exists_isDisjunctiveNonOverlap_iff_of_bounds (by linarith) (by linarith)
    (by linarith) (by linarith), isExactNonOverlap_iff]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Exactness of the gap-inflated disjunctive Big-M formulation at `ε = 1 / 2`: under interposer
boundary containment `(W, H)` for both chiplets, inflating dimensions by `gap` with Big-M
constants `(W + gap, H + gap)` is satisfiable if and only if `IsGapSeparated` holds. -/
theorem exists_disjunctiveNonOverlap_gap_iff {W H w₁ h₁ w₂ h₂ gap x₁ y₁ x₂ y₂ : ℝ}
    {o₁ o₂ : Orientation} (hb₁ : IsBoundaryContained W H w₁ h₁ x₁ y₁ o₁)
    (hb₂ : IsBoundaryContained W H w₂ h₂ x₂ y₂ o₂) :
    (∃ δ : Fin 4 → Bool, IsDisjunctiveNonOverlap (W + gap) (H + gap)
        (rotatedWidth (w₁ + gap) (h₁ + gap) o₁) (rotatedHeight (w₁ + gap) (h₁ + gap) o₁)
        (rotatedWidth (w₂ + gap) (h₂ + gap) o₂) (rotatedHeight (w₂ + gap) (h₂ + gap) o₂)
        x₁ y₁ x₂ y₂ (1 / 2) δ) ↔
      IsGapSeparated (rotatedWidth w₁ h₁ o₁) (rotatedHeight w₁ h₁ o₁)
        (rotatedWidth w₂ h₂ o₂) (rotatedHeight w₂ h₂ o₂) gap x₁ y₁ x₂ y₂ := by
  simp only [rotatedWidth_add_const, rotatedHeight_add_const]
  rw [isBoundaryContained_iff] at hb₁ hb₂
  rw [exists_isDisjunctiveNonOverlap_iff_of_bounds (by linarith) (by linarith)
    (by linarith) (by linarith), isGapSeparated_iff]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Exact characterization of the initialization Big-M system for any separation factor
`ε ≤ 1 / 2` on chiplets of nonnegative dimensions satisfying boundary containment. -/
theorem exists_disjunctiveNonOverlap_of_le_half {W H w₁ h₁ w₂ h₂ x₁ y₁ x₂ y₂ ε : ℝ}
    {o₁ o₂ : Orientation} (hb₁ : IsBoundaryContained W H w₁ h₁ x₁ y₁ o₁)
    (hb₂ : IsBoundaryContained W H w₂ h₂ x₂ y₂ o₂)
    (hw₁ : 0 ≤ w₁) (hh₁ : 0 ≤ h₁) (hw₂ : 0 ≤ w₂) (hh₂ : 0 ≤ h₂) (hε : ε ≤ 1 / 2) :
    (∃ δ : Fin 4 → Bool, IsDisjunctiveNonOverlap W H
        (rotatedWidth w₁ h₁ o₁) (rotatedHeight w₁ h₁ o₁)
        (rotatedWidth w₂ h₂ o₂) (rotatedHeight w₂ h₂ o₂) x₁ y₁ x₂ y₂ ε δ) ↔
      (rotatedWidth w₁ h₁ o₁ + rotatedWidth w₂ h₂ o₂) * ε ≤ |x₁ - x₂| ∨
        (rotatedHeight w₁ h₁ o₁ + rotatedHeight w₂ h₂ o₂) * ε ≤ |y₁ - y₂| := by
  have hwε := mul_le_mul_of_nonneg_left hε
    (add_nonneg (rotatedWidth_nonneg hw₁ hh₁ o₁) (rotatedWidth_nonneg hw₂ hh₂ o₂))
  have hhε := mul_le_mul_of_nonneg_left hε
    (add_nonneg (rotatedHeight_nonneg hw₁ hh₁ o₁) (rotatedHeight_nonneg hw₂ hh₂ o₂))
  rw [isBoundaryContained_iff] at hb₁ hb₂
  exact exists_isDisjunctiveNonOverlap_iff_of_bounds
    (by linarith) (by linarith) (by linarith) (by linarith)

end DisjunctiveNonOverlap

/-! ### 4. Initialization and legalization MILP feasibility and objectives -/

section MILPPrograms

/-- Feasibility predicate for the initialization MILP with separation factor `ε`, requiring
boundary containment for every chiplet and satisfiable disjunctive Big-M constraints with
constants `(ip.width, ip.height)` for every distinct chiplet pair. -/
def IsInitialMILPFeasible {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (ε : ℝ) (P : DiscretePlacement ι) : Prop :=
  IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
    IsDisjunctiveNonOverlap ip.width ip.height
      (rotatedWidth (chiplets i).width (chiplets i).height (P.orient i))
      (rotatedHeight (chiplets i).width (chiplets i).height (P.orient i))
      (rotatedWidth (chiplets j).width (chiplets j).height (P.orient j))
      (rotatedHeight (chiplets j).width (chiplets j).height (P.orient j))
      (P.x i) (P.y i) (P.x j) (P.y j) ε δ

/-- Definitional expansion of `IsInitialMILPFeasible`. -/
theorem isInitialMILPFeasible_def {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (ε : ℝ) (P : DiscretePlacement ι) :
    IsInitialMILPFeasible ip chiplets ε P =
      (IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap ip.width ip.height
          (rotatedWidth (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedHeight (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedWidth (chiplets j).width (chiplets j).height (P.orient j))
          (rotatedHeight (chiplets j).width (chiplets j).height (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) ε δ) := rfl

@[simp, grind =]
theorem isInitialMILPFeasible_iff {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (ε : ℝ) (P : DiscretePlacement ι) :
    IsInitialMILPFeasible ip chiplets ε P ↔
      IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap ip.width ip.height
          (rotatedWidth (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedHeight (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedWidth (chiplets j).width (chiplets j).height (P.orient j))
          (rotatedHeight (chiplets j).width (chiplets j).height (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) ε δ := Iff.rfl

/-- At `ε = 1 / 2`, `IsInitialMILPFeasible` is unconditionally equivalent to interposer boundary
containment together with pairwise geometric non-overlap (`IsExactNonOverlap`). -/
theorem isInitialMILPFeasible_half_iff {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsInitialMILPFeasible ip chiplets (1 / 2) P ↔
      IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j →
        IsExactNonOverlap
          (rotatedWidth (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedHeight (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedWidth (chiplets j).width (chiplets j).height (P.orient j))
          (rotatedHeight (chiplets j).width (chiplets j).height (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) := by
  rw [isInitialMILPFeasible_iff]
  exact and_congr_right fun hbound ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ exists_disjunctiveNonOverlap_half_iff (hbound i) (hbound j)

/-- Feasibility predicate for the literal legalization MILP setting `ε = 1` on `ip.minGap`-inflated
chiplet dimensions with Big-M constants `(ip.width, ip.height)`. -/
def IsLiteralLegalizeMILPFeasible {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (P : DiscretePlacement ι) : Prop :=
  IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
    IsDisjunctiveNonOverlap ip.width ip.height
      (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap) (P.orient i))
      (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
        (P.orient i))
      (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap) (P.orient j))
      (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
        (P.orient j))
      (P.x i) (P.y i) (P.x j) (P.y j) 1 δ

/-- Definitional expansion of `IsLiteralLegalizeMILPFeasible`. -/
theorem isLiteralLegalizeMILPFeasible_def {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsLiteralLegalizeMILPFeasible ip chiplets P =
      (IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap ip.width ip.height
          (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) 1 δ) := rfl

@[simp, grind =]
theorem isLiteralLegalizeMILPFeasible_iff {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsLiteralLegalizeMILPFeasible ip chiplets P ↔
      IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap ip.width ip.height
          (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) 1 δ := Iff.rfl

/-- Every placement satisfying `IsLiteralLegalizeMILPFeasible` (`ε = 1`) must maintain center
separation at least `w'_i + w'_j + 2 * ip.minGap` in `x` or `h'_i + h'_j + 2 * ip.minGap` in `y`,
twice the physical non-overlap threshold. -/
theorem IsLiteralLegalizeMILPFeasible.double_separation {ι : Type*} {ip : InterposerSpec}
    {chiplets : ι → ChipletSpec} {P : DiscretePlacement ι}
    (h : IsLiteralLegalizeMILPFeasible ip chiplets P) {i j : ι} (hij : i ≠ j) :
    rotatedWidth (chiplets i).width (chiplets i).height (P.orient i) +
        rotatedWidth (chiplets j).width (chiplets j).height (P.orient j) + 2 * ip.minGap ≤
      |P.x i - P.x j| ∨
    rotatedHeight (chiplets i).width (chiplets i).height (P.orient i) +
        rotatedHeight (chiplets j).width (chiplets j).height (P.orient j) + 2 * ip.minGap ≤
      |P.y i - P.y j| := by
  obtain ⟨δ, hδ⟩ := h.2 i j hij
  have hsep := hδ.separation
  simp only [rotatedWidth_add_const, rotatedHeight_add_const, mul_one] at hsep
  rcases hsep with hx | hy <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Repaired exact legalization MILP feasibility predicate using `ε = 1 / 2` on `ip.minGap`-inflated
chiplet dimensions and valid Big-M constants `(ip.width + ip.minGap, ip.height + ip.minGap)`. -/
def IsExactLegalizeMILPFeasible {ι : Type*} (ip : InterposerSpec) (chiplets : ι → ChipletSpec)
    (P : DiscretePlacement ι) : Prop :=
  IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
    IsDisjunctiveNonOverlap (ip.width + ip.minGap) (ip.height + ip.minGap)
      (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap) (P.orient i))
      (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
        (P.orient i))
      (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap) (P.orient j))
      (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
        (P.orient j))
      (P.x i) (P.y i) (P.x j) (P.y j) (1 / 2) δ

/-- Definitional expansion of `IsExactLegalizeMILPFeasible`. -/
theorem isExactLegalizeMILPFeasible_def {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsExactLegalizeMILPFeasible ip chiplets P =
      (IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap (ip.width + ip.minGap) (ip.height + ip.minGap)
          (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) (1 / 2) δ) := rfl

@[simp, grind =]
theorem isExactLegalizeMILPFeasible_iff {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsExactLegalizeMILPFeasible ip chiplets P ↔
      IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j → ∃ δ : Fin 4 → Bool,
        IsDisjunctiveNonOverlap (ip.width + ip.minGap) (ip.height + ip.minGap)
          (rotatedWidth ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedHeight ((chiplets i).width + ip.minGap) ((chiplets i).height + ip.minGap)
            (P.orient i))
          (rotatedWidth ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (rotatedHeight ((chiplets j).width + ip.minGap) ((chiplets j).height + ip.minGap)
            (P.orient j))
          (P.x i) (P.y i) (P.x j) (P.y j) (1 / 2) δ := Iff.rfl

/-- Exactness of `IsExactLegalizeMILPFeasible`: a placement satisfies the repaired legalization
MILP if and only if every chiplet is contained in `[0, ip.width] × [0, ip.height]` and every
distinct pair is separated by at least `ip.minGap`. -/
theorem isExactLegalizeMILPFeasible_iff_gapSeparated {ι : Type*} (ip : InterposerSpec)
    (chiplets : ι → ChipletSpec) (P : DiscretePlacement ι) :
    IsExactLegalizeMILPFeasible ip chiplets P ↔
      IsAllBoundaryContained ip chiplets P ∧ ∀ i j : ι, i ≠ j →
        IsGapSeparated
          (rotatedWidth (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedHeight (chiplets i).width (chiplets i).height (P.orient i))
          (rotatedWidth (chiplets j).width (chiplets j).height (P.orient j))
          (rotatedHeight (chiplets j).width (chiplets j).height (P.orient j))
          ip.minGap (P.x i) (P.y i) (P.x j) (P.y j) := by
  rw [isExactLegalizeMILPFeasible_iff]
  exact and_congr_right fun hbound ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ exists_disjunctiveNonOverlap_gap_iff (hbound i) (hbound j)

/-- On well-posed chiplets and interposer (`0 ≤ ip.minGap`), every placement feasible for the
literal `ε = 1` legalization MILP is also feasible for `IsExactLegalizeMILPFeasible`. -/
theorem IsLiteralLegalizeMILPFeasible.isExactLegalizeMILPFeasible {ι : Type*}
    {ip : InterposerSpec} (hip : 0 ≤ ip.minGap) {chiplets : ι → ChipletSpec}
    (hc : ∀ i, (chiplets i).IsWellPosed) {P : DiscretePlacement ι}
    (h : IsLiteralLegalizeMILPFeasible ip chiplets P) :
    IsExactLegalizeMILPFeasible ip chiplets P := by
  rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
  refine ⟨h.1, fun i j hij ↦ ?_⟩
  rw [isGapSeparated_iff]
  have hwi := rotatedWidth_pos (hc i).1 (hc i).2.1 (P.orient i)
  have hhi := rotatedHeight_pos (hc i).1 (hc i).2.1 (P.orient i)
  have hwj := rotatedWidth_pos (hc j).1 (hc j).2.1 (P.orient j)
  have hhj := rotatedHeight_pos (hc j).1 (hc j).2.1 (P.orient j)
  rcases h.double_separation hij with hx | hy <;>
    [exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Rotated local x-offset of microbump `b` under fixed discrete orientation `o`. -/
def Microbump.rotatedOffsetX {ι : Type*} (b : Microbump ι) (o : Orientation) : ℝ :=
  (1 - o.uVal - o.vVal) * b.offsetX - (o.vVal - o.uVal) * b.offsetY

/-- Definitional expansion of `Microbump.rotatedOffsetX`. -/
theorem Microbump.rotatedOffsetX_def {ι : Type*} (b : Microbump ι) (o : Orientation) :
    b.rotatedOffsetX o =
      (1 - o.uVal - o.vVal) * b.offsetX - (o.vVal - o.uVal) * b.offsetY := rfl

/-- Rotated local y-offset of microbump `b` under fixed discrete orientation `o`. -/
def Microbump.rotatedOffsetY {ι : Type*} (b : Microbump ι) (o : Orientation) : ℝ :=
  (o.vVal - o.uVal) * b.offsetX + (1 - o.uVal - o.vVal) * b.offsetY

/-- Definitional expansion of `Microbump.rotatedOffsetY`. -/
theorem Microbump.rotatedOffsetY_def {ι : Type*} (b : Microbump ι) (o : Orientation) :
    b.rotatedOffsetY o =
      (o.vVal - o.uVal) * b.offsetX + (1 - o.uVal - o.vVal) * b.offsetY := rfl

@[simp]
theorem Microbump.add_rotatedOffsetX_eq_clumpAbsX {ι : Type*} (xi : ℝ) (b : Microbump ι)
    (o : Orientation) :
    xi + b.rotatedOffsetX o = clumpAbsX xi o b.offsetX b.offsetY := by
  rw [Microbump.rotatedOffsetX_def, clumpAbsX_def]; ring

@[simp]
theorem Microbump.add_rotatedOffsetY_eq_clumpAbsY {ι : Type*} (yi : ℝ) (b : Microbump ι)
    (o : Orientation) :
    yi + b.rotatedOffsetY o = clumpAbsY yi o b.offsetX b.offsetY := by
  rw [Microbump.rotatedOffsetY_def, clumpAbsY_def]; ring

/-- Legalization wirelength objective `WL^(legal)` over two-pin signal nets `nets` for candidate
chiplet centers `(x, y)` under fixed discrete orientations `orient`. -/
def legalizeWL {ι : Type*} (nets : Finset (SignalNet ι)) (orient : ι → Orientation)
    (x y : ι → ℝ) : ℝ :=
  ∑ e ∈ nets, manhattanDist
    (x e.src.chiplet + e.src.rotatedOffsetX (orient e.src.chiplet))
    (y e.src.chiplet + e.src.rotatedOffsetY (orient e.src.chiplet))
    (x e.dst.chiplet + e.dst.rotatedOffsetX (orient e.dst.chiplet))
    (y e.dst.chiplet + e.dst.rotatedOffsetY (orient e.dst.chiplet))

/-- Definitional expansion of `legalizeWL`. -/
theorem legalizeWL_def {ι : Type*} (nets : Finset (SignalNet ι)) (orient : ι → Orientation)
    (x y : ι → ℝ) :
    legalizeWL nets orient x y = ∑ e ∈ nets, manhattanDist
      (x e.src.chiplet + e.src.rotatedOffsetX (orient e.src.chiplet))
      (y e.src.chiplet + e.src.rotatedOffsetY (orient e.src.chiplet))
      (x e.dst.chiplet + e.dst.rotatedOffsetX (orient e.dst.chiplet))
      (y e.dst.chiplet + e.dst.rotatedOffsetY (orient e.dst.chiplet)) := rfl

@[simp]
theorem legalizeWL_empty {ι : Type*} (orient : ι → Orientation) (x y : ι → ℝ) :
    legalizeWL (∅ : Finset (SignalNet ι)) orient x y = 0 := by
  simp [legalizeWL_def]

/-- Legalization wirelength `legalizeWL` is always nonnegative. -/
theorem legalizeWL_nonneg {ι : Type*} (nets : Finset (SignalNet ι)) (orient : ι → Orientation)
    (x y : ι → ℝ) : 0 ≤ legalizeWL nets orient x y :=
  Finset.sum_nonneg fun _ _ ↦ manhattanDist_nonneg _ _ _ _

/-- Rigid translation of all chiplet centers preserves `legalizeWL`. -/
@[simp]
theorem legalizeWL_translate {ι : Type*} (nets : Finset (SignalNet ι)) (orient : ι → Orientation)
    (x y : ι → ℝ) (dx dy : ℝ) :
    legalizeWL nets orient (fun i ↦ x i + dx) (fun i ↦ y i + dy) = legalizeWL nets orient x y := by
  rw [legalizeWL_def, legalizeWL_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsx : x e.src.chiplet + dx + e.src.rotatedOffsetX (orient e.src.chiplet) =
      (x e.src.chiplet + e.src.rotatedOffsetX (orient e.src.chiplet)) + dx := by ring
  have hsy : y e.src.chiplet + dy + e.src.rotatedOffsetY (orient e.src.chiplet) =
      (y e.src.chiplet + e.src.rotatedOffsetY (orient e.src.chiplet)) + dy := by ring
  have hdx : x e.dst.chiplet + dx + e.dst.rotatedOffsetX (orient e.dst.chiplet) =
      (x e.dst.chiplet + e.dst.rotatedOffsetX (orient e.dst.chiplet)) + dx := by ring
  have hdy : y e.dst.chiplet + dy + e.dst.rotatedOffsetY (orient e.dst.chiplet) =
      (y e.dst.chiplet + e.dst.rotatedOffsetY (orient e.dst.chiplet)) + dy := by ring
  rw [hsx, hsy, hdx, hdy, manhattanDist_translate]

/-- Under any discrete placement `P`, `legalizeWL` matches the exact routed `totalWirelength` of
`P.pose`. -/
theorem legalizeWL_eq_totalWirelength {ι : Type*} (nets : Finset (SignalNet ι))
    (P : DiscretePlacement ι) :
    legalizeWL nets P.orient P.x P.y = totalWirelength nets P.pose := by
  rw [legalizeWL_def, totalWirelength_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [netWirelength_def, Microbump.add_rotatedOffsetX_eq_clumpAbsX,
    Microbump.add_rotatedOffsetY_eq_clumpAbsY, Microbump.add_rotatedOffsetX_eq_clumpAbsX,
    Microbump.add_rotatedOffsetY_eq_clumpAbsY, clumpAbsX_eq_microbump_absX,
    clumpAbsY_eq_microbump_absY, clumpAbsX_eq_microbump_absX, clumpAbsY_eq_microbump_absY]

/-- Total Manhattan displacement `DSP` of legalized chiplet centers `(x, y)` from optimized
centers `(xOpt, yOpt)` summed over `s`. -/
def legalizeDSP {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) : ℝ :=
  ∑ i ∈ s, manhattanDist (x i) (y i) (xOpt i) (yOpt i)

/-- Definitional expansion of `legalizeDSP`. -/
theorem legalizeDSP_def {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) :
    legalizeDSP s x y xOpt yOpt = ∑ i ∈ s, manhattanDist (x i) (y i) (xOpt i) (yOpt i) := rfl

@[simp]
theorem legalizeDSP_empty {ι : Type*} (x y xOpt yOpt : ι → ℝ) :
    legalizeDSP (∅ : Finset ι) x y xOpt yOpt = 0 := by simp [legalizeDSP_def]

@[simp]
theorem legalizeDSP_self {ι : Type*} (s : Finset ι) (xOpt yOpt : ι → ℝ) :
    legalizeDSP s xOpt yOpt xOpt yOpt = 0 := by simp [legalizeDSP_def]

/-- Total Manhattan displacement `legalizeDSP` is symmetric in `(x, y)` and `(xOpt, yOpt)`. -/
theorem legalizeDSP_symm {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) :
    legalizeDSP s x y xOpt yOpt = legalizeDSP s xOpt yOpt x y := by
  rw [legalizeDSP_def, legalizeDSP_def]
  exact Finset.sum_congr rfl fun _ _ ↦ manhattanDist_symm _ _ _ _

/-- Total Manhattan displacement `legalizeDSP` is always nonnegative. -/
theorem legalizeDSP_nonneg {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) :
    0 ≤ legalizeDSP s x y xOpt yOpt :=
  Finset.sum_nonneg fun _ _ ↦ manhattanDist_nonneg _ _ _ _

/-- Total Manhattan displacement vanishes on `s` if and only if `(x, y)` coincides with
`(xOpt, yOpt)` at every chiplet in `s`. -/
theorem legalizeDSP_eq_zero_iff {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) :
    legalizeDSP s x y xOpt yOpt = 0 ↔ ∀ i ∈ s, x i = xOpt i ∧ y i = yOpt i := by
  rw [legalizeDSP_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ manhattanDist_nonneg _ _ _ _]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [manhattanDist_def]
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
  have ha := abs_nonneg (x i - xOpt i)
  have hb := abs_nonneg (y i - yOpt i)
  have hx0 : |x i - xOpt i| = 0 := by linarith
  have hy0 : |y i - yOpt i| = 0 := by linarith
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hx0), sub_eq_zero.mp (abs_eq_zero.mp hy0)⟩

/-- Triangle inequality for `legalizeDSP`. -/
theorem legalizeDSP_triangle {ι : Type*} (s : Finset ι) (x₁ y₁ x₂ y₂ x₃ y₃ : ι → ℝ) :
    legalizeDSP s x₁ y₁ x₃ y₃ ≤ legalizeDSP s x₁ y₁ x₂ y₂ + legalizeDSP s x₂ y₂ x₃ y₃ := by
  rw [legalizeDSP_def, legalizeDSP_def, legalizeDSP_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [manhattanDist_def]
  have hx := abs_sub_le (x₁ i) (x₂ i) (x₃ i)
  have hy := abs_sub_le (y₁ i) (y₂ i) (y₃ i)
  linarith

/-- Simultaneous rigid translation of `(x, y)` and `(xOpt, yOpt)` preserves `legalizeDSP`. -/
@[simp]
theorem legalizeDSP_translate {ι : Type*} (s : Finset ι) (x y xOpt yOpt : ι → ℝ) (dx dy : ℝ) :
    legalizeDSP s (fun i ↦ x i + dx) (fun i ↦ y i + dy)
        (fun i ↦ xOpt i + dx) (fun i ↦ yOpt i + dy) =
      legalizeDSP s x y xOpt yOpt := by
  simp [legalizeDSP_def]

/-- Combined legalization MILP objective `DSP + lamW * WL^(legal)` weighting Manhattan
displacement from `(xOpt, yOpt)` against routed wirelength under fixed orientations `orient`. -/
def legalizeObj {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt : ι → ℝ) (lamW : ℝ) (x y : ι → ℝ) : ℝ :=
  legalizeDSP s x y xOpt yOpt + lamW * legalizeWL nets orient x y

/-- Definitional expansion of `legalizeObj`. -/
theorem legalizeObj_def {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt : ι → ℝ) (lamW : ℝ) (x y : ι → ℝ) :
    legalizeObj s nets orient xOpt yOpt lamW x y =
      legalizeDSP s x y xOpt yOpt + lamW * legalizeWL nets orient x y := rfl

/-- Time-limit fallback legalization objective (`lamW = 0`), purely minimizing chiplet center
displacement `DSP` from `(xOpt, yOpt)`. -/
def legalizeObjFallback {ι : Type*} (s : Finset ι) (xOpt yOpt x y : ι → ℝ) : ℝ :=
  legalizeDSP s x y xOpt yOpt

/-- Definitional expansion of `legalizeObjFallback`. -/
theorem legalizeObjFallback_def {ι : Type*} (s : Finset ι) (xOpt yOpt x y : ι → ℝ) :
    legalizeObjFallback s xOpt yOpt x y = legalizeDSP s x y xOpt yOpt := rfl

/-- For nonnegative wirelength weight `lamW`, `legalizeObj` is nonnegative. -/
theorem legalizeObj_nonneg {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt : ι → ℝ) {lamW : ℝ} (hlam : 0 ≤ lamW) (x y : ι → ℝ) :
    0 ≤ legalizeObj s nets orient xOpt yOpt lamW x y :=
  add_nonneg (legalizeDSP_nonneg s x y xOpt yOpt)
    (mul_nonneg hlam (legalizeWL_nonneg nets orient x y))

/-- For nonnegative wirelength weight `lamW`, `legalizeObj` dominates displacement `legalizeDSP`. -/
theorem legalizeObj_ge_dsp {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt : ι → ℝ) {lamW : ℝ} (hlam : 0 ≤ lamW) (x y : ι → ℝ) :
    legalizeDSP s x y xOpt yOpt ≤ legalizeObj s nets orient xOpt yOpt lamW x y := by
  rw [legalizeObj_def]
  have hwl := mul_nonneg hlam (legalizeWL_nonneg nets orient x y)
  linarith

@[simp]
theorem legalizeObj_zero_weight_eq_dsp {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt x y : ι → ℝ) :
    legalizeObj s nets orient xOpt yOpt 0 x y = legalizeDSP s x y xOpt yOpt := by
  simp [legalizeObj_def]

/-- Setting `lamW = 0` in `legalizeObj` recovers `legalizeObjFallback`. -/
theorem legalizeObj_zero_weight_eq_fallback {ι : Type*} (s : Finset ι)
    (nets : Finset (SignalNet ι)) (orient : ι → Orientation) (xOpt yOpt x y : ι → ℝ) :
    legalizeObj s nets orient xOpt yOpt 0 x y = legalizeObjFallback s xOpt yOpt x y := by
  rw [legalizeObj_zero_weight_eq_dsp, legalizeObjFallback_def]

/-- Monotonicity of `legalizeObj` in the wirelength weight `lamW`. -/
theorem legalizeObj_mono_weight {ι : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (orient : ι → Orientation) (xOpt yOpt : ι → ℝ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (x y : ι → ℝ) :
    legalizeObj s nets orient xOpt yOpt lam₁ x y ≤
      legalizeObj s nets orient xOpt yOpt lam₂ x y := by
  rw [legalizeObj_def, legalizeObj_def]
  have hmul := mul_le_mul_of_nonneg_right hlam (legalizeWL_nonneg nets orient x y)
  linarith

/-- Scalarization trade-off between `legalizeObj` (`lamW > 0`) and `legalizeObjFallback`
(`lamW = 0`): if `(x₀, y₀)` minimizes `legalizeObjFallback` over `F` and `(x₁, y₁)` minimizes
`legalizeObj` with `lamW > 0` over `F`, then `(x₁, y₁)` achieves weakly smaller wirelength while
`(x₀, y₀)` achieves weakly smaller displacement. -/
theorem legalizeWL_le_of_isMin_legalizeObj {ι : Type*} {F : Set ((ι → ℝ) × (ι → ℝ))}
    (s : Finset ι) (nets : Finset (SignalNet ι)) (orient : ι → Orientation) (xOpt yOpt : ι → ℝ)
    {lamW : ℝ} (hlam : 0 < lamW) {x₀ y₀ x₁ y₁ : ι → ℝ}
    (hmem₀ : (x₀, y₀) ∈ F) (hmem₁ : (x₁, y₁) ∈ F)
    (hmin₀ : ∀ p ∈ F, legalizeObjFallback s xOpt yOpt x₀ y₀ ≤
      legalizeObjFallback s xOpt yOpt p.1 p.2)
    (hmin₁ : ∀ p ∈ F, legalizeObj s nets orient xOpt yOpt lamW x₁ y₁ ≤
      legalizeObj s nets orient xOpt yOpt lamW p.1 p.2) :
    legalizeDSP s x₀ y₀ xOpt yOpt ≤ legalizeDSP s x₁ y₁ xOpt yOpt ∧
      legalizeWL nets orient x₁ y₁ ≤ legalizeWL nets orient x₀ y₀ := by
  have hdsp : legalizeDSP s x₀ y₀ xOpt yOpt ≤ legalizeDSP s x₁ y₁ xOpt yOpt := by
    simpa only [legalizeObjFallback_def] using hmin₀ (x₁, y₁) hmem₁
  refine ⟨hdsp, ?_⟩
  have hobj := hmin₁ (x₀, y₀) hmem₀
  rw [legalizeObj_def, legalizeObj_def] at hobj
  exact le_of_mul_le_mul_left (by linarith) hlam

end MILPPrograms

/-! ### 5. Intended-domain benchmark inhabitation and statement-discrepancy witnesses -/

section BenchmarkAndErrata

private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl

/-- `twoChipletPlacement` satisfies interposer boundary containment on `twoChipletBenchmark`. -/
theorem twoChipletPlacement_isAllBoundaryContained :
    IsAllBoundaryContained twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      twoChipletPlacement := by
  rw [isAllBoundaryContained_iff]
  intro i
  rw [isBoundaryContained_iff]
  exact twoChipletBenchmark_boundary_and_gap.1 i

/-- `twoChipletPlacement` is feasible for the initialization MILP on `twoChipletBenchmark` for
every separation factor `ε ≤ 1 / 2` (including all `ε ∈ [0, 1 / 2)` and `ε = 1 / 2`). -/
theorem twoChipletPlacement_isInitialMILPFeasible {ε : ℝ} (hε : ε ≤ 1 / 2) :
    IsInitialMILPFeasible twoChipletBenchmark.interposer twoChipletBenchmark.chiplets ε
      twoChipletPlacement := by
  have hbound := twoChipletPlacement_isAllBoundaryContained
  refine ⟨hbound, fun i j hij ↦ ?_⟩
  have hci := twoChipletBenchmark_chiplets_isWellPosed i
  have hcj := twoChipletBenchmark_chiplets_isWellPosed j
  rw [exists_disjunctiveNonOverlap_of_le_half (hbound i) (hbound j)
    (le_of_lt hci.1) (le_of_lt hci.2.1) (le_of_lt hcj.1) (le_of_lt hcj.2.1) hε]
  left
  have hw0 : rotatedWidth (twoChipletBenchmark.chiplets 0).width
      (twoChipletBenchmark.chiplets 0).height (twoChipletPlacement.orient 0) = 9 := by
    change rotatedWidth 9 8 .deg0 = 9; simp
  have hw1 : rotatedWidth (twoChipletBenchmark.chiplets 1).width
      (twoChipletBenchmark.chiplets 1).height (twoChipletPlacement.orient 1) = 9 := by
    change rotatedWidth 9 9 .deg90 = 9; simp
  have hx0 : twoChipletPlacement.x 0 = 10 := rfl
  have hx1 : twoChipletPlacement.x 1 = 29 := rfl
  rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hw0, hw1, hx0, hx1]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [hw1, hw0, hx1, hx0]
    exact le_abs.mpr (Or.inl (by linarith))

/-- `twoChipletPlacement` is feasible for the exact legalization MILP on `twoChipletBenchmark`. -/
theorem twoChipletPlacement_isExactLegalizeMILPFeasible :
    IsExactLegalizeMILPFeasible twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      twoChipletPlacement := by
  rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
  refine ⟨twoChipletPlacement_isAllBoundaryContained, fun i j hij ↦ ?_⟩
  have hgap := twoChipletBenchmark_boundary_and_gap.2
  rw [isGapSeparated_iff]
  left
  rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact le_abs.mpr (Or.inl (by linarith))

/-- Joint intended-domain non-vacuity on `twoChipletBenchmark`: the problem is well-posed and
`twoChipletPlacement` simultaneously inhabits `IsExactLegalizeMILPFeasible` and
`IsInitialMILPFeasible` (`ε = 1 / 2`), with exact legalization objective value `19` at zero
displacement from itself. -/
theorem exactLegalizeMILPFeasible_nonempty_on_twoChipletBenchmark :
    twoChipletBenchmark.IsWellPosed ∧
      ∃ P : DiscretePlacement (Fin 2),
        P.orient = twoChipletPlacement.orient ∧
        IsExactLegalizeMILPFeasible twoChipletBenchmark.interposer
          twoChipletBenchmark.chiplets P ∧
        IsInitialMILPFeasible twoChipletBenchmark.interposer
          twoChipletBenchmark.chiplets (1 / 2) P ∧
        legalizeObj Finset.univ twoChipletBenchmark.nets twoChipletPlacement.orient
          twoChipletPlacement.x twoChipletPlacement.y 1 P.x P.y = 19 := by
  refine ⟨twoChipletBenchmark_isWellPosed, twoChipletPlacement, rfl,
    twoChipletPlacement_isExactLegalizeMILPFeasible,
    twoChipletPlacement_isInitialMILPFeasible le_rfl, ?_⟩
  rw [legalizeObj_def, legalizeDSP_self, zero_add, one_mul, legalizeWL_eq_totalWirelength,
    twoChipletBenchmark_wirelength_eq]

/-- On `twoChipletBenchmark`, the single-clump `initWirelength` proxy agrees identically with
`totalWirelength` (`= 19`). -/
theorem twoChipletBenchmark_initWirelength_eq_totalWirelength :
    initWirelength {(0, 1)} (fun _ ↦ 1)
        (fun i _ ↦ if i = 0 then 4.5 else -4.5) (fun _ _ ↦ 0) twoChipletPlacement =
      totalWirelength twoChipletBenchmark.nets twoChipletPlacement.pose := by
  rw [twoChipletBenchmark_wirelength_eq, initWirelength_def, Finset.sum_singleton, one_mul]
  have hx0 : twoChipletPlacement.x 0 = 10 := rfl
  have hy0 : twoChipletPlacement.y 0 = 10 := rfl
  have ho0 : twoChipletPlacement.orient 0 = .deg0 := rfl
  have hx1 : twoChipletPlacement.x 1 = 29 := rfl
  have hy1 : twoChipletPlacement.y 1 = 10 := rfl
  have ho1 : twoChipletPlacement.orient 1 = .deg90 := rfl
  have hi0 : (if (0 : Fin 2) = 0 then (4.5 : ℝ) else -4.5) = 4.5 := rfl
  have hi1 : (if (1 : Fin 2) = 0 then (4.5 : ℝ) else -4.5) = -4.5 := rfl
  rw [hx0, hy0, ho0, hx1, hy1, ho1, hi0, hi1,
    clumpAbsX_deg0, clumpAbsY_deg0, clumpAbsX_deg90, clumpAbsY_deg90, manhattanDist_def]
  norm_num

/-- For every parameter `ε ∈ [0, 1 / 2)` on `twoChipletBenchmark`, there exists an
initialization-MILP feasible placement whose two open chiplet interiors strictly overlap. -/
theorem twoChipletBenchmark_exists_overlapping_init_milp_feasible {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ∃ P : DiscretePlacement (Fin 2),
      IsInitialMILPFeasible twoChipletBenchmark.interposer twoChipletBenchmark.chiplets ε P ∧
        ¬ Disjoint
          (Set.Ioo (P.x 0 - rotatedWidth (twoChipletBenchmark.chiplets 0).width
              (twoChipletBenchmark.chiplets 0).height (P.orient 0) / 2)
            (P.x 0 + rotatedWidth (twoChipletBenchmark.chiplets 0).width
              (twoChipletBenchmark.chiplets 0).height (P.orient 0) / 2) ×ˢ
            Set.Ioo (P.y 0 - rotatedHeight (twoChipletBenchmark.chiplets 0).width
              (twoChipletBenchmark.chiplets 0).height (P.orient 0) / 2)
            (P.y 0 + rotatedHeight (twoChipletBenchmark.chiplets 0).width
              (twoChipletBenchmark.chiplets 0).height (P.orient 0) / 2))
          (Set.Ioo (P.x 1 - rotatedWidth (twoChipletBenchmark.chiplets 1).width
              (twoChipletBenchmark.chiplets 1).height (P.orient 1) / 2)
            (P.x 1 + rotatedWidth (twoChipletBenchmark.chiplets 1).width
              (twoChipletBenchmark.chiplets 1).height (P.orient 1) / 2) ×ˢ
            Set.Ioo (P.y 1 - rotatedHeight (twoChipletBenchmark.chiplets 1).width
              (twoChipletBenchmark.chiplets 1).height (P.orient 1) / 2)
            (P.y 1 + rotatedHeight (twoChipletBenchmark.chiplets 1).width
              (twoChipletBenchmark.chiplets 1).height (P.orient 1) / 2)) := by
  rcases hε with ⟨hε0, hε_half⟩
  let P : DiscretePlacement (Fin 2) := ⟨![10, 10 + 18 * ε], ![10, 10], ![.deg0, .deg90]⟩
  have hiW : twoChipletBenchmark.interposer.width = 39 := rfl
  have hiH : twoChipletBenchmark.interposer.height = 39 := rfl
  have hc0w : (twoChipletBenchmark.chiplets 0).width = 9 := rfl
  have hc0h : (twoChipletBenchmark.chiplets 0).height = 8 := rfl
  have hc1w : (twoChipletBenchmark.chiplets 1).width = 9 := rfl
  have hc1h : (twoChipletBenchmark.chiplets 1).height = 9 := rfl
  refine ⟨P, ?_, ?_⟩
  · have hbound : IsAllBoundaryContained twoChipletBenchmark.interposer
        twoChipletBenchmark.chiplets P := by
      rw [isAllBoundaryContained_iff, Fin.forall_fin_two]
      constructor
      · rw [isBoundaryContained_iff, hiW, hiH, hc0w, hc0h]
        simp only [P, vec2_0, rotatedWidth_deg0, rotatedHeight_deg0]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      · rw [isBoundaryContained_iff, hiW, hiH, hc1w, hc1h]
        simp only [P, vec2_1, rotatedWidth_deg90, rotatedHeight_deg90]
        exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
    refine ⟨hbound, fun i j hij ↦ ?_⟩
    have hci := twoChipletBenchmark_chiplets_isWellPosed i
    have hcj := twoChipletBenchmark_chiplets_isWellPosed j
    rw [exists_disjunctiveNonOverlap_of_le_half (hbound i) (hbound j)
      (le_of_lt hci.1) (le_of_lt hci.2.1) (le_of_lt hcj.1) (le_of_lt hcj.2.1) (le_of_lt hε_half)]
    left
    rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [P, hc0w, hc0h, hc1w, hc1h, vec2_0, vec2_1, rotatedWidth_deg0, rotatedWidth_deg90]
      exact le_abs.mpr (Or.inr (by linarith))
    · simp only [P, hc0w, hc0h, hc1w, hc1h, vec2_0, vec2_1, rotatedWidth_deg0, rotatedWidth_deg90]
      exact le_abs.mpr (Or.inl (by linarith))
  · have hc0 := twoChipletBenchmark_chiplets_isWellPosed 0
    have hc1 := twoChipletBenchmark_chiplets_isWellPosed 1
    rw [← isExactNonOverlap_iff_disjoint_openFootprints
      (rotatedWidth_pos hc0.1 hc0.2.1 (P.orient 0))
      (rotatedHeight_pos hc0.1 hc0.2.1 (P.orient 0))
      (rotatedWidth_pos hc1.1 hc1.2.1 (P.orient 1))
      (rotatedHeight_pos hc1.1 hc1.2.1 (P.orient 1)), isExactNonOverlap_iff]
    simp only [P, hc0w, hc0h, hc1w, hc1h, vec2_0, vec2_1, rotatedWidth_deg0, rotatedHeight_deg0,
      rotatedWidth_deg90, rotatedHeight_deg90, sub_self, abs_zero]
    push Not
    have hsub : |(10 : ℝ) - (10 + 18 * ε)| = 18 * ε := by
      have heq : (10 : ℝ) - (10 + 18 * ε) = -(18 * ε) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by linarith)]
    rw [hsub]
    exact ⟨by linarith, by norm_num⟩

/-- Concrete witness at `ε = 1 / 10` (`0.1 ∈ [0, 1 / 2)`) showing that the initialization MILP on
a well-posed 2-chiplet benchmark admits strictly overlapping chiplet interiors. -/
theorem exists_overlapping_init_milp_feasible :
    ∃ (prob : PlacementProblem (Fin 2) (Fin 4)) (ε : ℝ) (P : DiscretePlacement (Fin 2)),
      prob.IsWellPosed ∧ ε = 1 / 10 ∧ ε ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      IsInitialMILPFeasible prob.interposer prob.chiplets ε P ∧
      ¬ IsExactNonOverlap
        (rotatedWidth (prob.chiplets 0).width (prob.chiplets 0).height (P.orient 0))
        (rotatedHeight (prob.chiplets 0).width (prob.chiplets 0).height (P.orient 0))
        (rotatedWidth (prob.chiplets 1).width (prob.chiplets 1).height (P.orient 1))
        (rotatedHeight (prob.chiplets 1).width (prob.chiplets 1).height (P.orient 1))
        (P.x 0) (P.y 0) (P.x 1) (P.y 1) := by
  have hmem : (1 / 10 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨P, hfeas, hndisj⟩ := twoChipletBenchmark_exists_overlapping_init_milp_feasible hmem
  have hc0 := twoChipletBenchmark_chiplets_isWellPosed 0
  have hc1 := twoChipletBenchmark_chiplets_isWellPosed 1
  rw [← isExactNonOverlap_iff_disjoint_openFootprints
    (rotatedWidth_pos hc0.1 hc0.2.1 (P.orient 0))
    (rotatedHeight_pos hc0.1 hc0.2.1 (P.orient 0))
    (rotatedWidth_pos hc1.1 hc1.2.1 (P.orient 1))
    (rotatedHeight_pos hc1.1 hc1.2.1 (P.orient 1))] at hndisj
  exact ⟨twoChipletBenchmark, 1 / 10, P, twoChipletBenchmark_isWellPosed, rfl, hmem,
    hfeas, hndisj⟩

/-- Well-posed 2-chiplet placement instance with two `16 × 16` chiplets on a `39 × 39` interposer
(`minGap = 0.1`, `< 34%` total silicon area utilization). -/
noncomputable def twoSquareChipletProblem : PlacementProblem (Fin 2) (Fin 4) where
  interposer := ⟨39, 39, 0.1⟩
  chiplets := fun _ ↦ ⟨16, 16, 0.5, 500000⟩
  nets := {⟨⟨0, 8, 0⟩, ⟨1, -8, 0⟩⟩}
  binGrid := ⟨fun _ ↦ 19.5, fun _ ↦ 19.5, 0.4⟩

/-- `twoSquareChipletProblem` satisfies `PlacementProblem.IsWellPosed`. -/
theorem twoSquareChipletProblem_isWellPosed : twoSquareChipletProblem.IsWellPosed := by
  rw [PlacementProblem.isWellPosed_iff, InterposerSpec.isWellPosed_iff, BinGrid.isWellPosed_iff]
  refine ⟨by norm_num [twoSquareChipletProblem], fun _ ↦ ?_,
    fun _ ↦ by norm_num [twoSquareChipletProblem], by norm_num [twoSquareChipletProblem]⟩
  rw [ChipletSpec.isWellPosed_iff]
  norm_num [twoSquareChipletProblem]

/-- `twoSquareChipletProblem` is well-posed and admits a valid minimum-gap-separated placement
satisfying `IsExactLegalizeMILPFeasible`, yet no placement (under any orientations) satisfies
`IsLiteralLegalizeMILPFeasible` (`ε = 1`). -/
theorem exists_wellPosed_infeasible_literalLegalizeMILP :
    ∃ prob : PlacementProblem (Fin 2) (Fin 4),
      prob.IsWellPosed ∧
      (∃ P : DiscretePlacement (Fin 2),
        IsExactLegalizeMILPFeasible prob.interposer prob.chiplets P) ∧
      (∀ P : DiscretePlacement (Fin 2),
        ¬ IsLiteralLegalizeMILPFeasible prob.interposer prob.chiplets P) := by
  refine ⟨twoSquareChipletProblem, twoSquareChipletProblem_isWellPosed, ?_, ?_⟩
  · refine ⟨⟨![10, 29], ![19.5, 19.5], fun _ ↦ .deg0⟩, ?_⟩
    rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · rw [isAllBoundaryContained_iff, Fin.forall_fin_two]
      simp only [twoSquareChipletProblem, isBoundaryContained_iff, vec2_0, vec2_1,
        rotatedWidth_deg0, rotatedHeight_deg0]
      constructor <;> norm_num
    · rw [isGapSeparated_iff]
      left
      rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [twoSquareChipletProblem, vec2_0, vec2_1, rotatedWidth_deg0] <;> norm_num
  · intro P hlit
    have hw_rot : ∀ o : Orientation, rotatedWidth 16 16 o = 16 := fun o ↦ by cases o <;> simp
    have hh_rot : ∀ o : Orientation, rotatedHeight 16 16 o = 16 := fun o ↦ by cases o <;> simp
    have hb0 := hlit.1 0
    have hb1 := hlit.1 1
    rw [isBoundaryContained_iff] at hb0 hb1
    simp only [twoSquareChipletProblem, hw_rot, hh_rot] at hb0 hb1
    have hsep := hlit.double_separation (by decide : (0 : Fin 2) ≠ 1)
    simp only [twoSquareChipletProblem, hw_rot, hh_rot] at hsep
    have hx_abs : |P.x 0 - P.x 1| ≤ 23 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy_abs : |P.y 0 - P.y 1| ≤ 23 := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases hsep with h | h <;> linarith

/-- On `twoChipletBenchmark` itself, placing the two chiplets with exact minimum clearance
`minGap = 0.1` (`x = ![10, 19.1]`, `y = ![10, 10]`) satisfies `IsExactLegalizeMILPFeasible` yet
is rejected by `IsLiteralLegalizeMILPFeasible` (`ε = 1`). -/
theorem exists_twoChipletBenchmark_exact_not_literal_legalize :
    ∃ P : DiscretePlacement (Fin 2),
      P.orient = twoChipletPlacement.orient ∧
      IsExactLegalizeMILPFeasible twoChipletBenchmark.interposer
        twoChipletBenchmark.chiplets P ∧
      ¬ IsLiteralLegalizeMILPFeasible twoChipletBenchmark.interposer
        twoChipletBenchmark.chiplets P := by
  let P : DiscretePlacement (Fin 2) := ⟨![10, 19.1], ![10, 10], twoChipletPlacement.orient⟩
  have hiW : twoChipletBenchmark.interposer.width = 39 := rfl
  have hiH : twoChipletBenchmark.interposer.height = 39 := rfl
  have hig : twoChipletBenchmark.interposer.minGap = 0.1 := rfl
  have hc0w : (twoChipletBenchmark.chiplets 0).width = 9 := rfl
  have hc0h : (twoChipletBenchmark.chiplets 0).height = 8 := rfl
  have hc1w : (twoChipletBenchmark.chiplets 1).width = 9 := rfl
  have hc1h : (twoChipletBenchmark.chiplets 1).height = 9 := rfl
  have ho0 : twoChipletPlacement.orient 0 = .deg0 := rfl
  have ho1 : twoChipletPlacement.orient 1 = .deg90 := rfl
  refine ⟨P, rfl, ?_, ?_⟩
  · rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · rw [isAllBoundaryContained_iff, Fin.forall_fin_two]
      simp only [P, isBoundaryContained_iff, hiW, hiH, hc0w, hc0h, hc1w, hc1h, ho0, ho1,
        vec2_0, vec2_1, rotatedWidth_deg0, rotatedHeight_deg0, rotatedWidth_deg90,
        rotatedHeight_deg90]
      constructor <;> norm_num
    · rw [isGapSeparated_iff]
      left
      rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [P, hig, hc0w, hc0h, hc1w, hc1h, ho0, ho1, vec2_0, vec2_1,
          rotatedWidth_deg0, rotatedWidth_deg90] <;> norm_num
  · intro hlit
    have hsep := hlit.double_separation (by decide : (0 : Fin 2) ≠ 1)
    simp only [P, hig, hc0w, hc0h, hc1w, hc1h, ho0, ho1, vec2_0, vec2_1, rotatedWidth_deg0,
      rotatedHeight_deg0, rotatedWidth_deg90, rotatedHeight_deg90] at hsep
    rcases hsep with h | h <;> norm_num at h

/-- Big-M sharpness witness for `minGap > 0`: on a well-posed `39 × 39` interposer with
`minGap = 0.1` and two `25 × 10` chiplets stacked vertically against opposite `x`-boundaries,
both chiplets are boundary-contained and separated vertically by `5 ≥ 0.1`
(`IsExactLegalizeMILPFeasible` holds with Big-M `W + minGap = 39.1`), yet no binary vector
`δ : Fin 4 → Bool` satisfies `IsDisjunctiveNonOverlap` at `ε = 1 / 2` with unadjusted Big-M
`(W, H) = (39, 39)`. -/
theorem exists_bigM_width_insufficient_for_pos_minGap :
    ∃ (ip : InterposerSpec) (chiplets : Fin 2 → ChipletSpec) (P : DiscretePlacement (Fin 2)),
      ip.IsWellPosed ∧ (∀ i, (chiplets i).IsWellPosed) ∧
      IsExactLegalizeMILPFeasible ip chiplets P ∧
      ∀ δ : Fin 4 → Bool,
        ¬ IsDisjunctiveNonOverlap ip.width ip.height
          (rotatedWidth ((chiplets 0).width + ip.minGap) ((chiplets 0).height + ip.minGap)
            (P.orient 0))
          (rotatedHeight ((chiplets 0).width + ip.minGap) ((chiplets 0).height + ip.minGap)
            (P.orient 0))
          (rotatedWidth ((chiplets 1).width + ip.minGap) ((chiplets 1).height + ip.minGap)
            (P.orient 1))
          (rotatedHeight ((chiplets 1).width + ip.minGap) ((chiplets 1).height + ip.minGap)
            (P.orient 1))
          (P.x 0) (P.y 0) (P.x 1) (P.y 1) (1 / 2) δ := by
  let ip : InterposerSpec := ⟨39, 39, 0.1⟩
  let chiplets : Fin 2 → ChipletSpec := fun _ ↦ ⟨25, 10, 0.5, 500000⟩
  let P : DiscretePlacement (Fin 2) := ⟨![26.5, 12.5], ![10, 25], fun _ ↦ .deg0⟩
  refine ⟨ip, chiplets, P, ?_, ?_, ?_, ?_⟩
  · rw [InterposerSpec.isWellPosed_iff]; norm_num [ip]
  · intro _; rw [ChipletSpec.isWellPosed_iff]; norm_num [chiplets]
  · rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · rw [isAllBoundaryContained_iff, Fin.forall_fin_two]
      simp only [ip, chiplets, P, isBoundaryContained_iff, vec2_0, vec2_1,
        rotatedWidth_deg0, rotatedHeight_deg0]
      constructor <;> norm_num
    · rw [isGapSeparated_iff]
      right
      rcases fin2_ne_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [ip, chiplets, P, vec2_0, vec2_1, rotatedHeight_deg0] <;> norm_num
  · intro δ hδ
    have h0 := hδ.1
    have hb := boolIndicator_le_one (δ 0)
    simp only [ip, chiplets, P, vec2_0, vec2_1, rotatedWidth_deg0] at h0
    linarith

end BenchmarkAndErrata

end ChipletPlacement
