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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thermo-Mechanical-Aware 2.5D-IC Chiplet Placement Foundations

Foundational types, geometric transformations, wirelength and warpage metrics, penalty
objectives, and concrete benchmark instantiations for the `ATMPlace` 2.5D-IC chiplet placement
framework (`arXiv:2511.17319v1`).

## Main declarations

- **Discrete orientations and Gray-code binary encoding**:
  `ChipletPlacement.Orientation`, `ChipletPlacement.Orientation.angleRad`,
  `ChipletPlacement.Orientation.angleDeg`, `ChipletPlacement.Orientation.cosVal`,
  `ChipletPlacement.Orientation.sinVal`, `ChipletPlacement.Orientation.cosVal_eq_cos`,
  `ChipletPlacement.Orientation.sinVal_eq_sin`, `ChipletPlacement.Orientation.toBinary`,
  `ChipletPlacement.Orientation.ofBinary`, `ChipletPlacement.Orientation.binaryEquiv`,
  `ChipletPlacement.Orientation.uVal`, `ChipletPlacement.Orientation.vVal`,
  `ChipletPlacement.Orientation.one_sub_uVal_sub_vVal_eq_cosVal`,
  `ChipletPlacement.Orientation.vVal_sub_uVal_eq_sinVal`,
  `ChipletPlacement.Orientation.abs_one_sub_uVal_sub_vVal_add_abs_vVal_sub_uVal`.
- **Microbump rotation and rotated chiplet dimensions**:
  `ChipletPlacement.rotatedBumpX`, `ChipletPlacement.rotatedBumpY`,
  `ChipletPlacement.literalRotatedBumpY`, `ChipletPlacement.rotatedBump_dist_sq`,
  `ChipletPlacement.rotatedBumpX_zero`, `ChipletPlacement.rotatedBumpY_zero`,
  `ChipletPlacement.rotatedBump_eq_binaryLinear`, `ChipletPlacement.literalRotatedBumpY_zero`,
  `ChipletPlacement.exists_literalRotatedBumpY_ne_identity_at_zero`,
  `ChipletPlacement.rotatedWidth`, `ChipletPlacement.rotatedHeight`,
  `ChipletPlacement.rotatedWidth_mul_rotatedHeight`, `ChipletPlacement.rotatedWidth_pos`,
  `ChipletPlacement.rotatedHeight_pos`.
- **Core placement structures and well-posedness**:
  `ChipletPlacement.ChipletSpec`, `ChipletPlacement.ChipletSpec.IsWellPosed`,
  `ChipletPlacement.Microbump`, `ChipletPlacement.SignalNet`,
  `ChipletPlacement.InterposerSpec`, `ChipletPlacement.InterposerSpec.IsWellPosed`,
  `ChipletPlacement.ChipletPose`, `ChipletPlacement.DiscretePlacement`,
  `ChipletPlacement.BinGrid`, `ChipletPlacement.BinGrid.maxBinArea`,
  `ChipletPlacement.BinGrid.IsWellPosed`, `ChipletPlacement.PlacementProblem`,
  `ChipletPlacement.PlacementProblem.IsWellPosed`.
- **Wirelength and warpage metrics**:
  `ChipletPlacement.manhattanDist`, `ChipletPlacement.netWirelength`,
  `ChipletPlacement.totalWirelength`, `ChipletPlacement.totalWirelength_nonneg`,
  `ChipletPlacement.totalWirelength_translate`, `ChipletPlacement.warpageMetric`,
  `ChipletPlacement.warpageMetric_nonneg`, `ChipletPlacement.warpageMetric_const_add`,
  `ChipletPlacement.warpageMetric_const_mul`, `ChipletPlacement.warpageMetric_eq_zero_iff`,
  `ChipletPlacement.warpageMetricContinuous`,
  `ChipletPlacement.warpageMetricContinuous_nonneg`,
  `ChipletPlacement.warpageMetricContinuous_const_add`.
- **Constrained optimization, penalty objectives, and superlinearity**:
  `ChipletPlacement.IsThermoMechFeasible`, `ChipletPlacement.literalPenaltyObj`,
  `ChipletPlacement.oneSidedPenaltyObj`, `ChipletPlacement.literalPenaltyObj_ge_wirelength`,
  `ChipletPlacement.oneSidedPenaltyObj_ge_wirelength`,
  `ChipletPlacement.oneSidedPenaltyObj_eq_wirelength_of_feasible`,
  `ChipletPlacement.exists_literalPenaltyObj_gt_wirelength_of_feasible`,
  `ChipletPlacement.pow_strict_superadditive`, `ChipletPlacement.rpow_strict_superadditive`,
  `ChipletPlacement.penaltyViolation_strict_superadditive`.
- **Intended-domain 2-chiplet benchmark**:
  `ChipletPlacement.twoChipletBenchmark`, `ChipletPlacement.twoChipletPlacement`,
  `ChipletPlacement.twoChipletBenchmark_isWellPosed`,
  `ChipletPlacement.twoChipletBenchmark_wirelength_eq`,
  `ChipletPlacement.twoChipletBenchmark_literalPenaltyObj_gt_wirelength`.

## Source correspondence

Anchored to `arXiv:2511.17319v1`:

- `Doc/prelim.tex`, Section II-C (`\label{sec:warpage-sim}`, line 57): `warpageMetric`,
  `warpageMetricContinuous`.
- `Doc/prelim.tex`, Table II (`\label{tab:notat}`, lines 62–88): `ChipletSpec`, `Microbump`,
  `SignalNet`, `InterposerSpec`, `ChipletPose`, `DiscretePlacement`.
- `Doc/prelim.tex`, Section II-D (`\label{sec:metric}`, lines 91–107):
  `Orientation`, `rotatedBumpX`, `rotatedBumpY`, `literalRotatedBumpY`, `manhattanDist`,
  `netWirelength`, `totalWirelength`.
- `Doc/prelim.tex`, Section II-D (`\label{equ:constraint}`, lines 121–147):
  `BinGrid`, `BinGrid.maxBinArea`, `IsThermoMechFeasible`, `literalPenaltyObj`,
  `oneSidedPenaltyObj`, `pow_strict_superadditive`, `rpow_strict_superadditive`.
- `Doc/algo.tex`, Section III-D (`\label{sec:initial}`, lines 116–127 & 142):
  `Orientation.toBinary`, `Orientation.ofBinary`, `Orientation.binaryEquiv`, `Orientation.uVal`,
  `Orientation.vVal`, `rotatedBump_eq_binaryLinear`, `rotatedWidth`, `rotatedHeight`.
- `Doc/result.tex`, Table III (`\label{tab:cases}`, line 39) & `\label{fig:layouts}` (line 326):
  `twoChipletBenchmark`, `twoChipletPlacement`.

## Formalization Notes

Two statement discrepancies in `Doc/prelim.tex`
(`arXiv:2511.17319v1`) are formalized with explicit Lean counterexamples and repaired formulations:

1. **Microbump rotation sign (`Doc/prelim.tex`, line 104)**: the printed equation states
   `Y = y + x_p sin θ - y_p cos θ`, whereas counterclockwise rotation (`Doc/prelim.tex` line 91
   and `Doc/algo.tex` line 125) requires `+ y_p cos θ`. At `θ = 0`, the printed formula gives
   `y - y_p` (`literalRotatedBumpY_zero`), reflecting the y-offset whenever `y_p ≠ 0`
   (`exists_literalRotatedBumpY_ne_identity_at_zero`).
2. **Symmetric density penalty on underfilled bins (`Doc/prelim.tex`, lines 139 & 146)**:
`\label{eq:objective}` uses the symmetric quadratic term
   `λ_dens ∑ (D_b - M_b)^2`, while line 146 states that all penalty terms vanish whenever
   `D_b ≤ M_b`, `T ≤ T_th`, and `Warpage ≤ W_th`. Under strict bin underfill `D_b < M_b` on a
   well-posed feasible placement, the literal objective strictly exceeds wirelength
   (`exists_literalPenaltyObj_gt_wirelength_of_feasible`). Replacing `(D_b - M_b)^2` by
   `(max 0 (D_b - M_b))^2` (`oneSidedPenaltyObj`) ensures exact vanishing on all feasible
   placements for `1 ≤ γ` (`oneSidedPenaltyObj_eq_wirelength_of_feasible`).
-/

@[expose] public section

namespace ChipletPlacement

/-! ### 1. Discrete orientations and trigonometry -/

section Orientation

/-- The four legal counterclockwise chiplet orientations (`0°`, `90°`, `180°`, `270°`). -/
inductive Orientation : Type
  | deg0
  | deg90
  | deg180
  | deg270
  deriving DecidableEq, Repr

/-- Finite enumeration of the four legal chiplet orientations. -/
instance : Fintype Orientation where
  elems := {.deg0, .deg90, .deg180, .deg270}
  complete o := by cases o <;> simp

/-- Cardinality of the four legal orientations. -/
@[simp]
theorem card_orientation : Fintype.card Orientation = 4 := rfl

namespace Orientation

/-- Counterclockwise rotation angle in radians corresponding to an orientation. -/
noncomputable def angleRad : Orientation → ℝ
  | .deg0 => 0
  | .deg90 => Real.pi / 2
  | .deg180 => Real.pi
  | .deg270 => 3 * Real.pi / 2

/-- Definitional expansion of `Orientation.angleRad`. -/
theorem angleRad_def (o : Orientation) :
    o.angleRad = match o with
      | .deg0 => 0
      | .deg90 => Real.pi / 2
      | .deg180 => Real.pi
      | .deg270 => 3 * Real.pi / 2 := rfl

@[simp] theorem angleRad_deg0 : Orientation.deg0.angleRad = 0 := rfl
@[simp] theorem angleRad_deg90 : Orientation.deg90.angleRad = Real.pi / 2 := rfl
@[simp] theorem angleRad_deg180 : Orientation.deg180.angleRad = Real.pi := rfl
@[simp] theorem angleRad_deg270 : Orientation.deg270.angleRad = 3 * Real.pi / 2 := rfl

/-- Counterclockwise rotation angle in degrees corresponding to an orientation. -/
def angleDeg : Orientation → ℝ
  | .deg0 => 0
  | .deg90 => 90
  | .deg180 => 180
  | .deg270 => 270

/-- Definitional expansion of `Orientation.angleDeg`. -/
theorem angleDeg_def (o : Orientation) :
    o.angleDeg = match o with
      | .deg0 => 0
      | .deg90 => 90
      | .deg180 => 180
      | .deg270 => 270 := rfl

@[simp] theorem angleDeg_deg0 : Orientation.deg0.angleDeg = 0 := rfl
@[simp] theorem angleDeg_deg90 : Orientation.deg90.angleDeg = 90 := rfl
@[simp] theorem angleDeg_deg180 : Orientation.deg180.angleDeg = 180 := rfl
@[simp] theorem angleDeg_deg270 : Orientation.deg270.angleDeg = 270 := rfl

/-- Conversion identity between degree and radian representations of a discrete orientation. -/
theorem angleRad_eq_angleDeg_mul (o : Orientation) :
    o.angleRad = o.angleDeg * (Real.pi / 180) := by
  cases o <;>
    simp only [angleRad_deg0, angleRad_deg90, angleRad_deg180, angleRad_deg270,
      angleDeg_deg0, angleDeg_deg90, angleDeg_deg180, angleDeg_deg270] <;>
    ring

/-- Exact cosine value associated with each discrete orthogonal orientation. -/
def cosVal : Orientation → ℝ
  | .deg0 => 1
  | .deg90 => 0
  | .deg180 => -1
  | .deg270 => 0

/-- Definitional expansion of `Orientation.cosVal`. -/
theorem cosVal_def (o : Orientation) :
    o.cosVal = match o with
      | .deg0 => 1
      | .deg90 => 0
      | .deg180 => -1
      | .deg270 => 0 := rfl

@[simp] theorem cosVal_deg0 : Orientation.deg0.cosVal = 1 := rfl
@[simp] theorem cosVal_deg90 : Orientation.deg90.cosVal = 0 := rfl
@[simp] theorem cosVal_deg180 : Orientation.deg180.cosVal = -1 := rfl
@[simp] theorem cosVal_deg270 : Orientation.deg270.cosVal = 0 := rfl

/-- Exact sine value associated with each discrete orthogonal orientation. -/
def sinVal : Orientation → ℝ
  | .deg0 => 0
  | .deg90 => 1
  | .deg180 => 0
  | .deg270 => -1

/-- Definitional expansion of `Orientation.sinVal`. -/
theorem sinVal_def (o : Orientation) :
    o.sinVal = match o with
      | .deg0 => 0
      | .deg90 => 1
      | .deg180 => 0
      | .deg270 => -1 := rfl

@[simp] theorem sinVal_deg0 : Orientation.deg0.sinVal = 0 := rfl
@[simp] theorem sinVal_deg90 : Orientation.deg90.sinVal = 1 := rfl
@[simp] theorem sinVal_deg180 : Orientation.deg180.sinVal = 0 := rfl
@[simp] theorem sinVal_deg270 : Orientation.deg270.sinVal = -1 := rfl

/-- The algebraic cosine table `cosVal` matches `Real.cos o.angleRad`. -/
theorem cosVal_eq_cos (o : Orientation) : o.cosVal = Real.cos o.angleRad := by
  cases o
  · simp
  · simp [Real.cos_pi_div_two]
  · simp
  · have h : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    simp [h, Real.cos_add_pi, Real.cos_pi_div_two]

/-- The algebraic sine table `sinVal` matches `Real.sin o.angleRad`. -/
theorem sinVal_eq_sin (o : Orientation) : o.sinVal = Real.sin o.angleRad := by
  cases o
  · simp
  · simp [Real.sin_pi_div_two]
  · simp
  · have h : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    simp [h, Real.sin_add_pi, Real.sin_pi_div_two]

@[simp]
theorem cos_angleRad (o : Orientation) : Real.cos o.angleRad = o.cosVal :=
  (cosVal_eq_cos o).symm

@[simp]
theorem sin_angleRad (o : Orientation) : Real.sin o.angleRad = o.sinVal :=
  (sinVal_eq_sin o).symm

/-- Trigonometric Pythagorean identity for discrete orientations. -/
theorem cosVal_sq_add_sinVal_sq (o : Orientation) : o.cosVal ^ 2 + o.sinVal ^ 2 = 1 := by
  cases o <;> norm_num

/-- L1 unit norm identity for `(o.cosVal, o.sinVal)`. -/
theorem abs_cosVal_add_abs_sinVal (o : Orientation) : |o.cosVal| + |o.sinVal| = 1 := by
  cases o <;> norm_num

/-! ### 2. Gray-code binary encoding and real indicator values -/

/-- Two-bit Gray-code encoding of legal chiplet orientations:
`deg0 ↦ (false, false)`, `deg90 ↦ (false, true)`, `deg180 ↦ (true, true)`,
`deg270 ↦ (true, false)`. -/
def toBinary : Orientation → Bool × Bool
  | .deg0 => (false, false)
  | .deg90 => (false, true)
  | .deg180 => (true, true)
  | .deg270 => (true, false)

/-- Definitional expansion of `Orientation.toBinary`. -/
theorem toBinary_def (o : Orientation) :
    o.toBinary = match o with
      | .deg0 => (false, false)
      | .deg90 => (false, true)
      | .deg180 => (true, true)
      | .deg270 => (true, false) := rfl

@[simp] theorem toBinary_deg0 : Orientation.deg0.toBinary = (false, false) := rfl
@[simp] theorem toBinary_deg90 : Orientation.deg90.toBinary = (false, true) := rfl
@[simp] theorem toBinary_deg180 : Orientation.deg180.toBinary = (true, true) := rfl
@[simp] theorem toBinary_deg270 : Orientation.deg270.toBinary = (true, false) := rfl

/-- Decoding map inverse to `Orientation.toBinary`. -/
def ofBinary : Bool × Bool → Orientation
  | (false, false) => .deg0
  | (false, true) => .deg90
  | (true, true) => .deg180
  | (true, false) => .deg270

/-- Definitional expansion of `Orientation.ofBinary`. -/
theorem ofBinary_def (b : Bool × Bool) :
    ofBinary b = match b with
      | (false, false) => .deg0
      | (false, true) => .deg90
      | (true, true) => .deg180
      | (true, false) => .deg270 := rfl

@[simp] theorem ofBinary_false_false : ofBinary (false, false) = Orientation.deg0 := rfl
@[simp] theorem ofBinary_false_true : ofBinary (false, true) = Orientation.deg90 := rfl
@[simp] theorem ofBinary_true_true : ofBinary (true, true) = Orientation.deg180 := rfl
@[simp] theorem ofBinary_true_false : ofBinary (true, false) = Orientation.deg270 := rfl

@[simp]
theorem ofBinary_toBinary (o : Orientation) : ofBinary o.toBinary = o := by
  cases o <;> rfl

@[simp]
theorem toBinary_ofBinary (b : Bool × Bool) : (ofBinary b).toBinary = b := by
  rcases b with ⟨_ | _, _ | _⟩ <;> rfl

/-- Explicit bijection between `Orientation` and `Bool × Bool`. -/
def binaryEquiv : Orientation ≃ Bool × Bool where
  toFun := toBinary
  invFun := ofBinary
  left_inv := ofBinary_toBinary
  right_inv := toBinary_ofBinary

@[simp] theorem binaryEquiv_apply (o : Orientation) : binaryEquiv o = o.toBinary := rfl
@[simp] theorem binaryEquiv_symm_apply (b : Bool × Bool) : binaryEquiv.symm b = ofBinary b := rfl

/-- First binary indicator `u ∈ {0, 1}` of an orientation in `ℝ`. -/
def uVal (o : Orientation) : ℝ :=
  if o.toBinary.1 then 1 else 0

/-- Second binary indicator `v ∈ {0, 1}` of an orientation in `ℝ`. -/
def vVal (o : Orientation) : ℝ :=
  if o.toBinary.2 then 1 else 0

/-- Definitional expansion of `Orientation.uVal`. -/
theorem uVal_def (o : Orientation) : uVal o = if o.toBinary.1 then 1 else 0 := rfl

/-- Definitional expansion of `Orientation.vVal`. -/
theorem vVal_def (o : Orientation) : vVal o = if o.toBinary.2 then 1 else 0 := rfl

@[simp] theorem uVal_deg0 : Orientation.deg0.uVal = 0 := rfl
@[simp] theorem uVal_deg90 : Orientation.deg90.uVal = 0 := rfl
@[simp] theorem uVal_deg180 : Orientation.deg180.uVal = 1 := rfl
@[simp] theorem uVal_deg270 : Orientation.deg270.uVal = 1 := rfl

@[simp] theorem vVal_deg0 : Orientation.deg0.vVal = 0 := rfl
@[simp] theorem vVal_deg90 : Orientation.deg90.vVal = 1 := rfl
@[simp] theorem vVal_deg180 : Orientation.deg180.vVal = 1 := rfl
@[simp] theorem vVal_deg270 : Orientation.deg270.vVal = 0 := rfl

/-- The first orientation indicator takes values strictly in `{0, 1}`. -/
theorem uVal_mem_zero_one (o : Orientation) : o.uVal = 0 ∨ o.uVal = 1 := by
  cases o <;> simp

/-- The second orientation indicator takes values strictly in `{0, 1}`. -/
theorem vVal_mem_zero_one (o : Orientation) : o.vVal = 0 ∨ o.vVal = 1 := by
  cases o <;> simp

/-- Linear binary-variable representation `1 - u - v = cos θ` across all legal orientations. -/
theorem one_sub_uVal_sub_vVal_eq_cosVal (o : Orientation) :
    1 - o.uVal - o.vVal = o.cosVal := by
  cases o <;> norm_num

/-- Linear binary-variable representation `v - u = sin θ` across all legal orientations. -/
theorem vVal_sub_uVal_eq_sinVal (o : Orientation) :
    o.vVal - o.uVal = o.sinVal := by
  cases o <;> norm_num

/-- L1 normalization `|1 - u - v| + |v - u| = 1` across all legal orientations. -/
theorem abs_one_sub_uVal_sub_vVal_add_abs_vVal_sub_uVal (o : Orientation) :
    |1 - o.uVal - o.vVal| + |o.vVal - o.uVal| = 1 := by
  cases o <;> norm_num

end Orientation

end Orientation

/-! ### 3. Microbump rotation and Eq. (4) sign discrepancy -/

section MicrobumpRotation

/-- X-coordinate of a microbump with local offset `(ox, oy)` on a chiplet centered at
`cx` rotated counterclockwise by angle `θ` (radians). -/
noncomputable def rotatedBumpX (cx ox oy θ : ℝ) : ℝ :=
  cx + ox * Real.cos θ - oy * Real.sin θ

/-- Definitional expansion of `rotatedBumpX`. -/
theorem rotatedBumpX_def (cx ox oy θ : ℝ) :
    rotatedBumpX cx ox oy θ = cx + ox * Real.cos θ - oy * Real.sin θ := rfl

/-- Counterclockwise Y-coordinate of a microbump with local offset `(ox, oy)` on a chiplet
centered at `cy` rotated counterclockwise by angle `θ` (radians). -/
noncomputable def rotatedBumpY (cy ox oy θ : ℝ) : ℝ :=
  cy + ox * Real.sin θ + oy * Real.cos θ

/-- Definitional expansion of `rotatedBumpY`. -/
theorem rotatedBumpY_def (cy ox oy θ : ℝ) :
    rotatedBumpY cy ox oy θ = cy + ox * Real.sin θ + oy * Real.cos θ := rfl

/-- Literal Y-coordinate formula with a negated cosine offset `- oy * cos θ`. -/
noncomputable def literalRotatedBumpY (cy ox oy θ : ℝ) : ℝ :=
  cy + ox * Real.sin θ - oy * Real.cos θ

/-- Definitional expansion of `literalRotatedBumpY`. -/
theorem literalRotatedBumpY_def (cy ox oy θ : ℝ) :
    literalRotatedBumpY cy ox oy θ = cy + ox * Real.sin θ - oy * Real.cos θ := rfl

/-- Counterclockwise rotation preserves squared Euclidean distance from the chiplet center. -/
theorem rotatedBump_dist_sq (cx cy ox oy θ : ℝ) :
    (rotatedBumpX cx ox oy θ - cx) ^ 2 + (rotatedBumpY cy ox oy θ - cy) ^ 2 =
      ox ^ 2 + oy ^ 2 := by
  rw [rotatedBumpX_def, rotatedBumpY_def]
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination (ox ^ 2 + oy ^ 2) * hsc

@[simp]
theorem rotatedBumpX_zero (cx ox oy : ℝ) : rotatedBumpX cx ox oy 0 = cx + ox := by
  simp [rotatedBumpX_def]

@[simp]
theorem rotatedBumpY_zero (cy ox oy : ℝ) : rotatedBumpY cy ox oy 0 = cy + oy := by
  simp [rotatedBumpY_def]

/-- Exact binary-linear representation of rotated microbump coordinates over discrete
orientations using indicator variables `uVal` and `vVal`. -/
theorem rotatedBump_eq_binaryLinear (cx cy ox oy : ℝ) (o : Orientation) :
    rotatedBumpX cx ox oy o.angleRad =
        cx + (1 - o.uVal - o.vVal) * ox - (o.vVal - o.uVal) * oy ∧
      rotatedBumpY cy ox oy o.angleRad =
        cy + (o.vVal - o.uVal) * ox + (1 - o.uVal - o.vVal) * oy := by
  rw [rotatedBumpX_def, rotatedBumpY_def, o.one_sub_uVal_sub_vVal_eq_cosVal,
    o.vVal_sub_uVal_eq_sinVal, Orientation.cos_angleRad, Orientation.sin_angleRad]
  constructor <;> ring

@[simp]
theorem literalRotatedBumpY_zero (cy ox oy : ℝ) :
    literalRotatedBumpY cy ox oy 0 = cy - oy := by
  simp [literalRotatedBumpY_def]

/-- At `θ = 0`, `literalRotatedBumpY` reflects `oy` whenever `oy ≠ 0`, failing to equal the
unrotated position `cy + oy`. -/
theorem literalRotatedBumpY_zero_ne_add (cy ox : ℝ) {oy : ℝ} (hoy : oy ≠ 0) :
    literalRotatedBumpY cy ox oy 0 ≠ cy + oy := by
  rw [literalRotatedBumpY_zero]
  intro heq
  apply hoy
  linarith

/-- Witness showing that there exist chiplet coordinates and a nonzero microbump y-offset where
`literalRotatedBumpY` at `0°` disagrees with the identity placement `cy + oy`. -/
theorem exists_literalRotatedBumpY_ne_identity_at_zero :
    ∃ cy ox oy : ℝ, oy ≠ 0 ∧ literalRotatedBumpY cy ox oy 0 ≠ cy + oy :=
  ⟨0, 0, 1, one_ne_zero, literalRotatedBumpY_zero_ne_add 0 0 one_ne_zero⟩

end MicrobumpRotation

/-! ### 4. Rotated chiplet dimensions -/

section RotatedDimensions

/-- Width of a chiplet with nominal dimensions `(w, h)` under discrete orientation `o`. -/
def rotatedWidth (w h : ℝ) (o : Orientation) : ℝ :=
  |1 - o.uVal - o.vVal| * w + |o.vVal - o.uVal| * h

/-- Definitional expansion of `rotatedWidth`. -/
theorem rotatedWidth_def (w h : ℝ) (o : Orientation) :
    rotatedWidth w h o = |1 - o.uVal - o.vVal| * w + |o.vVal - o.uVal| * h := rfl

/-- Height of a chiplet with nominal dimensions `(w, h)` under discrete orientation `o`. -/
def rotatedHeight (w h : ℝ) (o : Orientation) : ℝ :=
  |o.vVal - o.uVal| * w + |1 - o.uVal - o.vVal| * h

/-- Definitional expansion of `rotatedHeight`. -/
theorem rotatedHeight_def (w h : ℝ) (o : Orientation) :
    rotatedHeight w h o = |o.vVal - o.uVal| * w + |1 - o.uVal - o.vVal| * h := rfl

@[simp] theorem rotatedWidth_deg0 (w h : ℝ) : rotatedWidth w h .deg0 = w := by
  simp [rotatedWidth_def]
@[simp] theorem rotatedWidth_deg90 (w h : ℝ) : rotatedWidth w h .deg90 = h := by
  simp [rotatedWidth_def]
@[simp] theorem rotatedWidth_deg180 (w h : ℝ) : rotatedWidth w h .deg180 = w := by
  simp [rotatedWidth_def]
@[simp] theorem rotatedWidth_deg270 (w h : ℝ) : rotatedWidth w h .deg270 = h := by
  simp [rotatedWidth_def]

@[simp] theorem rotatedHeight_deg0 (w h : ℝ) : rotatedHeight w h .deg0 = h := by
  simp [rotatedHeight_def]
@[simp] theorem rotatedHeight_deg90 (w h : ℝ) : rotatedHeight w h .deg90 = w := by
  simp [rotatedHeight_def]
@[simp] theorem rotatedHeight_deg180 (w h : ℝ) : rotatedHeight w h .deg180 = h := by
  simp [rotatedHeight_def]
@[simp] theorem rotatedHeight_deg270 (w h : ℝ) : rotatedHeight w h .deg270 = w := by
  simp [rotatedHeight_def]

/-- Orthogonal rotation preserves chiplet footprint area. -/
theorem rotatedWidth_mul_rotatedHeight (w h : ℝ) (o : Orientation) :
    rotatedWidth w h o * rotatedHeight w h o = w * h := by
  cases o <;> simp [mul_comm]

/-- Rotated width is strictly positive whenever nominal width and height are positive. -/
theorem rotatedWidth_pos {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (o : Orientation) :
    0 < rotatedWidth w h o := by
  cases o <;> simp [hw, hh]

/-- Rotated height is strictly positive whenever nominal width and height are positive. -/
theorem rotatedHeight_pos {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (o : Orientation) :
    0 < rotatedHeight w h o := by
  cases o <;> simp [hw, hh]

/-- Rotated width is nonnegative whenever nominal width and height are nonnegative. -/
theorem rotatedWidth_nonneg {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (o : Orientation) :
    0 ≤ rotatedWidth w h o := by
  cases o <;> simp [hw, hh]

/-- Rotated height is nonnegative whenever nominal width and height are nonnegative. -/
theorem rotatedHeight_nonneg {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (o : Orientation) :
    0 ≤ rotatedHeight w h o := by
  cases o <;> simp [hw, hh]

end RotatedDimensions

/-! ### 5. Core placement structures -/

section CoreStructures

/-- Physical and thermal specification of a rectangular chiplet. -/
@[ext]
structure ChipletSpec where
  /-- Unrotated chiplet width. -/
  width : ℝ
  /-- Unrotated chiplet height. -/
  height : ℝ
  /-- Uniform silicon thickness. -/
  thickness : ℝ
  /-- Uniform power density. -/
  powerDensity : ℝ

/-- Well-posedness predicate for a chiplet specification: strictly positive dimensions and
thickness, and nonnegative power density. -/
def ChipletSpec.IsWellPosed (c : ChipletSpec) : Prop :=
  0 < c.width ∧ 0 < c.height ∧ 0 < c.thickness ∧ 0 ≤ c.powerDensity

/-- Definitional expansion of `ChipletSpec.IsWellPosed`. -/
theorem ChipletSpec.isWellPosed_def (c : ChipletSpec) :
    c.IsWellPosed = (0 < c.width ∧ 0 < c.height ∧ 0 < c.thickness ∧ 0 ≤ c.powerDensity) := rfl

@[simp, grind =]
theorem ChipletSpec.isWellPosed_iff (c : ChipletSpec) :
    c.IsWellPosed ↔ 0 < c.width ∧ 0 < c.height ∧ 0 < c.thickness ∧ 0 ≤ c.powerDensity :=
  Iff.rfl

/-- Nominal footprint area of a chiplet. -/
def ChipletSpec.area (c : ChipletSpec) : ℝ :=
  c.width * c.height

/-- Definitional expansion of `ChipletSpec.area`. -/
theorem ChipletSpec.area_def (c : ChipletSpec) : c.area = c.width * c.height := rfl

/-- A well-posed chiplet has strictly positive footprint area. -/
theorem ChipletSpec.IsWellPosed.area_pos {c : ChipletSpec} (hc : c.IsWellPosed) :
    0 < c.area :=
  mul_pos hc.1 hc.2.1

/-- A microbump located on chiplet `chiplet` with local unrotated center offsets
`(offsetX, offsetY)`. -/
@[ext]
structure Microbump (ι : Type*) where
  /-- Owning chiplet index. -/
  chiplet : ι
  /-- Unrotated local x-offset from the owning chiplet center. -/
  offsetX : ℝ
  /-- Unrotated local y-offset from the owning chiplet center. -/
  offsetY : ℝ

/-- A two-pin die-to-die signal net connecting source and destination microbumps. -/
@[ext]
structure SignalNet (ι : Type*) where
  /-- Source microbump of the two-pin signal net. -/
  src : Microbump ι
  /-- Destination microbump of the two-pin signal net. -/
  dst : Microbump ι

/-- Geometric specification of the passive interposer placement region. -/
@[ext]
structure InterposerSpec where
  /-- Interposer placement-region width. -/
  width : ℝ
  /-- Interposer placement-region height. -/
  height : ℝ
  /-- Minimum required inter-chiplet spacing `w_gap`. -/
  minGap : ℝ

/-- Well-posedness predicate for an interposer specification: strictly positive dimensions and
nonnegative minimum spacing. -/
def InterposerSpec.IsWellPosed (ip : InterposerSpec) : Prop :=
  0 < ip.width ∧ 0 < ip.height ∧ 0 ≤ ip.minGap

/-- Definitional expansion of `InterposerSpec.IsWellPosed`. -/
theorem InterposerSpec.isWellPosed_def (ip : InterposerSpec) :
    ip.IsWellPosed = (0 < ip.width ∧ 0 < ip.height ∧ 0 ≤ ip.minGap) := rfl

@[simp, grind =]
theorem InterposerSpec.isWellPosed_iff (ip : InterposerSpec) :
    ip.IsWellPosed ↔ 0 < ip.width ∧ 0 < ip.height ∧ 0 ≤ ip.minGap := Iff.rfl

/-- Total area of the interposer placement region. -/
def InterposerSpec.area (ip : InterposerSpec) : ℝ :=
  ip.width * ip.height

/-- Definitional expansion of `InterposerSpec.area`. -/
theorem InterposerSpec.area_def (ip : InterposerSpec) : ip.area = ip.width * ip.height := rfl

/-- A well-posed interposer has strictly positive total area. -/
theorem InterposerSpec.IsWellPosed.area_pos {ip : InterposerSpec} (hip : ip.IsWellPosed) :
    0 < ip.area :=
  mul_pos hip.1 hip.2.1

/-- Continuous pose `(x, y, θ)` of a single chiplet: center position and counterclockwise
rotation angle in radians. -/
@[ext]
structure ChipletPose where
  /-- Chiplet center x-coordinate. -/
  x : ℝ
  /-- Chiplet center y-coordinate. -/
  y : ℝ
  /-- Counterclockwise rotation angle in radians. -/
  θ : ℝ

/-- Rigid coordinate translation of a chiplet pose by `(dx, dy)` preserving orientation. -/
def ChipletPose.translate (dx dy : ℝ) (p : ChipletPose) : ChipletPose :=
  ⟨p.x + dx, p.y + dy, p.θ⟩

/-- Definitional expansion of `ChipletPose.translate`. -/
theorem ChipletPose.translate_def (dx dy : ℝ) (p : ChipletPose) :
    p.translate dx dy = ⟨p.x + dx, p.y + dy, p.θ⟩ := rfl

@[simp]
theorem ChipletPose.translate_x (dx dy : ℝ) (p : ChipletPose) :
    (p.translate dx dy).x = p.x + dx := rfl

@[simp]
theorem ChipletPose.translate_y (dx dy : ℝ) (p : ChipletPose) :
    (p.translate dx dy).y = p.y + dy := rfl

@[simp]
theorem ChipletPose.translate_θ (dx dy : ℝ) (p : ChipletPose) :
    (p.translate dx dy).θ = p.θ := rfl

/-- Placement assigning center coordinates and one of the four legal discrete orientations to
each chiplet in `ι`. -/
@[ext]
structure DiscretePlacement (ι : Type*) where
  /-- Center x-coordinates indexed by chiplet. -/
  x : ι → ℝ
  /-- Center y-coordinates indexed by chiplet. -/
  y : ι → ℝ
  /-- Discrete legal orientations indexed by chiplet. -/
  orient : ι → Orientation

/-- Continuous pose induced by a discrete placement via `Orientation.angleRad`. -/
noncomputable def DiscretePlacement.pose {ι : Type*} (P : DiscretePlacement ι) (i : ι) :
    ChipletPose :=
  ⟨P.x i, P.y i, (P.orient i).angleRad⟩

/-- Definitional expansion of `DiscretePlacement.pose`. -/
theorem DiscretePlacement.pose_def {ι : Type*} (P : DiscretePlacement ι) (i : ι) :
    P.pose i = ⟨P.x i, P.y i, (P.orient i).angleRad⟩ := rfl

@[simp]
theorem DiscretePlacement.pose_x {ι : Type*} (P : DiscretePlacement ι) (i : ι) :
    (P.pose i).x = P.x i := rfl

@[simp]
theorem DiscretePlacement.pose_y {ι : Type*} (P : DiscretePlacement ι) (i : ι) :
    (P.pose i).y = P.y i := rfl

@[simp]
theorem DiscretePlacement.pose_θ {ι : Type*} (P : DiscretePlacement ι) (i : ι) :
    (P.pose i).θ = (P.orient i).angleRad := rfl

/-- Rigid translation of a discrete placement by `(dx, dy)` preserving orientations. -/
def DiscretePlacement.translate {ι : Type*} (dx dy : ℝ) (P : DiscretePlacement ι) :
    DiscretePlacement ι :=
  ⟨fun i ↦ P.x i + dx, fun i ↦ P.y i + dy, P.orient⟩

@[simp]
theorem DiscretePlacement.translate_pose {ι : Type*} (dx dy : ℝ) (P : DiscretePlacement ι)
    (i : ι) :
    (P.translate dx dy).pose i = (P.pose i).translate dx dy := rfl

/-- Uniform or variable bin grid over bin index type `β` with target density `t_max`. -/
@[ext]
structure BinGrid (β : Type*) where
  /-- Width `w_b` of each bin `b`. -/
  binWidth : β → ℝ
  /-- Height `h_b` of each bin `b`. -/
  binHeight : β → ℝ
  /-- Target density parameter `t_max` for bin capacity. -/
  targetDensity : ℝ

/-- Maximum allowable chiplet area inside bin `b`, defined by `M_b = t_max * (w_b * h_b)`. -/
def BinGrid.maxBinArea {β : Type*} (G : BinGrid β) (b : β) : ℝ :=
  G.targetDensity * (G.binWidth b * G.binHeight b)

/-- Definitional expansion of `BinGrid.maxBinArea`. -/
theorem BinGrid.maxBinArea_def {β : Type*} (G : BinGrid β) (b : β) :
    G.maxBinArea b = G.targetDensity * (G.binWidth b * G.binHeight b) := rfl

/-- Well-posedness predicate for a bin grid: positive bin dimensions and positive target
density. -/
def BinGrid.IsWellPosed {β : Type*} (G : BinGrid β) : Prop :=
  (∀ b, 0 < G.binWidth b ∧ 0 < G.binHeight b) ∧ 0 < G.targetDensity

/-- Definitional expansion of `BinGrid.IsWellPosed`. -/
theorem BinGrid.isWellPosed_def {β : Type*} (G : BinGrid β) :
    G.IsWellPosed =
      ((∀ b, 0 < G.binWidth b ∧ 0 < G.binHeight b) ∧ 0 < G.targetDensity) := rfl

@[simp, grind =]
theorem BinGrid.isWellPosed_iff {β : Type*} (G : BinGrid β) :
    G.IsWellPosed ↔ (∀ b, 0 < G.binWidth b ∧ 0 < G.binHeight b) ∧ 0 < G.targetDensity :=
  Iff.rfl

/-- In a well-posed bin grid, every bin has strictly positive maximum allowable area. -/
theorem BinGrid.IsWellPosed.maxBinArea_pos {β : Type*} {G : BinGrid β} (hG : G.IsWellPosed)
    (b : β) : 0 < G.maxBinArea b :=
  mul_pos hG.2 (mul_pos (hG.1 b).1 (hG.1 b).2)

/-- Complete 2.5D-IC chiplet placement problem specification bundling the interposer, chiplet
library, signal nets, and density bin grid. -/
@[ext]
structure PlacementProblem (ι β : Type*) where
  /-- Passive interposer specification. -/
  interposer : InterposerSpec
  /-- Library specification for each chiplet `i : ι`. -/
  chiplets : ι → ChipletSpec
  /-- Set of two-pin signal nets. -/
  nets : Finset (SignalNet ι)
  /-- Density bin grid over the interposer. -/
  binGrid : BinGrid β

/-- Well-posedness predicate for a placement problem requiring well-posed interposer, chiplets,
and bin grid. -/
def PlacementProblem.IsWellPosed {ι β : Type*} (prob : PlacementProblem ι β) : Prop :=
  prob.interposer.IsWellPosed ∧ (∀ i, (prob.chiplets i).IsWellPosed) ∧ prob.binGrid.IsWellPosed

/-- Definitional expansion of `PlacementProblem.IsWellPosed`. -/
theorem PlacementProblem.isWellPosed_def {ι β : Type*} (prob : PlacementProblem ι β) :
    prob.IsWellPosed =
      (prob.interposer.IsWellPosed ∧ (∀ i, (prob.chiplets i).IsWellPosed) ∧
        prob.binGrid.IsWellPosed) := rfl

@[simp, grind =]
theorem PlacementProblem.isWellPosed_iff {ι β : Type*} (prob : PlacementProblem ι β) :
    prob.IsWellPosed ↔
      prob.interposer.IsWellPosed ∧ (∀ i, (prob.chiplets i).IsWellPosed) ∧
        prob.binGrid.IsWellPosed :=
  Iff.rfl

end CoreStructures

/-! ### 6. Wirelength -/

section Wirelength

/-- Absolute x-coordinate of a microbump under chiplet poses `pose`. -/
noncomputable def Microbump.absX {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι) : ℝ :=
  rotatedBumpX (pose b.chiplet).x b.offsetX b.offsetY (pose b.chiplet).θ

/-- Definitional expansion of `Microbump.absX`. -/
theorem Microbump.absX_def {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι) :
    b.absX pose = rotatedBumpX (pose b.chiplet).x b.offsetX b.offsetY (pose b.chiplet).θ := rfl

/-- Absolute y-coordinate of a microbump under chiplet poses `pose`. -/
noncomputable def Microbump.absY {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι) : ℝ :=
  rotatedBumpY (pose b.chiplet).y b.offsetX b.offsetY (pose b.chiplet).θ

/-- Definitional expansion of `Microbump.absY`. -/
theorem Microbump.absY_def {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι) :
    b.absY pose = rotatedBumpY (pose b.chiplet).y b.offsetX b.offsetY (pose b.chiplet).θ := rfl

@[simp]
theorem Microbump.absX_translate {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι)
    (dx dy : ℝ) :
    b.absX (fun i ↦ (pose i).translate dx dy) = b.absX pose + dx := by
  simp only [Microbump.absX_def, rotatedBumpX_def, ChipletPose.translate_x,
    ChipletPose.translate_θ]
  ring

@[simp]
theorem Microbump.absY_translate {ι : Type*} (pose : ι → ChipletPose) (b : Microbump ι)
    (dx dy : ℝ) :
    b.absY (fun i ↦ (pose i).translate dx dy) = b.absY pose + dy := by
  simp only [Microbump.absY_def, rotatedBumpY_def, ChipletPose.translate_y,
    ChipletPose.translate_θ]
  ring

/-- Planar Manhattan (`L¹`) distance between `(x₁, y₁)` and `(x₂, y₂)`. -/
def manhattanDist (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  |x₁ - x₂| + |y₁ - y₂|

/-- Definitional expansion of `manhattanDist`. -/
theorem manhattanDist_def (x₁ y₁ x₂ y₂ : ℝ) :
    manhattanDist x₁ y₁ x₂ y₂ = |x₁ - x₂| + |y₁ - y₂| := rfl

/-- Manhattan distance is always nonnegative. -/
theorem manhattanDist_nonneg (x₁ y₁ x₂ y₂ : ℝ) : 0 ≤ manhattanDist x₁ y₁ x₂ y₂ :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Manhattan distance is symmetric in its two planar endpoints. -/
theorem manhattanDist_symm (x₁ y₁ x₂ y₂ : ℝ) :
    manhattanDist x₁ y₁ x₂ y₂ = manhattanDist x₂ y₂ x₁ y₁ := by
  simp only [manhattanDist_def, abs_sub_comm]

@[simp]
theorem manhattanDist_self (x y : ℝ) : manhattanDist x y x y = 0 := by
  simp [manhattanDist_def]

@[simp]
theorem manhattanDist_translate (x₁ y₁ x₂ y₂ dx dy : ℝ) :
    manhattanDist (x₁ + dx) (y₁ + dy) (x₂ + dx) (y₂ + dy) = manhattanDist x₁ y₁ x₂ y₂ := by
  simp [manhattanDist_def]

/-- Exact routed Manhattan wirelength of a two-pin signal net `e` under chiplet poses `pose`. -/
noncomputable def netWirelength {ι : Type*} (pose : ι → ChipletPose) (e : SignalNet ι) : ℝ :=
  manhattanDist (e.src.absX pose) (e.src.absY pose) (e.dst.absX pose) (e.dst.absY pose)

/-- Definitional expansion of `netWirelength`. -/
theorem netWirelength_def {ι : Type*} (pose : ι → ChipletPose) (e : SignalNet ι) :
    netWirelength pose e =
      manhattanDist (e.src.absX pose) (e.src.absY pose) (e.dst.absX pose) (e.dst.absY pose) :=
  rfl

/-- Wirelength of every signal net is nonnegative. -/
theorem netWirelength_nonneg {ι : Type*} (pose : ι → ChipletPose) (e : SignalNet ι) :
    0 ≤ netWirelength pose e :=
  manhattanDist_nonneg _ _ _ _

@[simp]
theorem netWirelength_translate {ι : Type*} (pose : ι → ChipletPose) (e : SignalNet ι)
    (dx dy : ℝ) :
    netWirelength (fun i ↦ (pose i).translate dx dy) e = netWirelength pose e := by
  simp [netWirelength_def]

/-- Total wirelength across a finite set of signal nets `nets` under chiplet poses `pose`. -/
noncomputable def totalWirelength {ι : Type*} (nets : Finset (SignalNet ι))
    (pose : ι → ChipletPose) : ℝ :=
  ∑ e ∈ nets, netWirelength pose e

/-- Definitional expansion of `totalWirelength`. -/
theorem totalWirelength_def {ι : Type*} (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose) :
    totalWirelength nets pose = ∑ e ∈ nets, netWirelength pose e := rfl

@[simp]
theorem totalWirelength_empty {ι : Type*} (pose : ι → ChipletPose) :
    totalWirelength (∅ : Finset (SignalNet ι)) pose = 0 := by
  simp [totalWirelength_def]

/-- Total wirelength is nonnegative for every netlist and placement pose. -/
theorem totalWirelength_nonneg {ι : Type*} (nets : Finset (SignalNet ι))
    (pose : ι → ChipletPose) : 0 ≤ totalWirelength nets pose :=
  Finset.sum_nonneg fun e _ ↦ netWirelength_nonneg pose e

/-- Total wirelength is invariant under rigid translation of all chiplet centers. -/
@[simp]
theorem totalWirelength_translate {ι : Type*} (nets : Finset (SignalNet ι))
    (pose : ι → ChipletPose) (dx dy : ℝ) :
    totalWirelength nets (fun i ↦ (pose i).translate dx dy) = totalWirelength nets pose := by
  simp [totalWirelength_def]

/-- Total wirelength is invariant under rigid translation of a discrete placement. -/
theorem totalWirelength_discrete_translate {ι : Type*} (nets : Finset (SignalNet ι))
    (P : DiscretePlacement ι) (dx dy : ℝ) :
    totalWirelength nets (P.translate dx dy).pose = totalWirelength nets P.pose := by
  have h : (P.translate dx dy).pose = fun i ↦ (P.pose i).translate dx dy := rfl
  rw [h, totalWirelength_translate]

end Wirelength

/-! ### 7. Warpage peak-to-valley metric -/

section WarpageMetric

/-- Discrete peak-to-valley warpage metric `max_{r ∈ s} w(r) - min_{r ∈ s} w(r)` over a
nonempty finite grid `s`. -/
def warpageMetric {α : Type*} (s : Finset α) (hs : s.Nonempty) (w : α → ℝ) : ℝ :=
  s.sup' hs w - s.inf' hs w

/-- Definitional expansion of `warpageMetric`. -/
theorem warpageMetric_def {α : Type*} (s : Finset α) (hs : s.Nonempty) (w : α → ℝ) :
    warpageMetric s hs w = s.sup' hs w - s.inf' hs w := rfl

/-- Discrete peak-to-valley warpage is always nonnegative. -/
theorem warpageMetric_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty) (w : α → ℝ) :
    0 ≤ warpageMetric s hs w := by
  obtain ⟨a, ha⟩ := hs
  exact sub_nonneg.mpr ((Finset.inf'_le w ha).trans (Finset.le_sup' w ha))

private lemma sup'_const_add {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ) (w : α → ℝ) :
    s.sup' hs (fun x ↦ c + w x) = c + s.sup' hs w := by
  apply le_antisymm
  · exact Finset.sup'_le hs _ fun a ha ↦ add_le_add_right (Finset.le_sup' w ha) c
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hs w
    rw [hmax]
    exact Finset.le_sup' (fun x ↦ c + w x) ha

private lemma inf'_const_add {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ) (w : α → ℝ) :
    s.inf' hs (fun x ↦ c + w x) = c + s.inf' hs w := by
  apply le_antisymm
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs w
    rw [hmin]
    exact Finset.inf'_le (fun x ↦ c + w x) ha
  · exact Finset.le_inf' hs _ fun a ha ↦ add_le_add_right (Finset.inf'_le w ha) c

/-- Peak-to-valley warpage is invariant under adding a uniform constant offset. -/
theorem warpageMetric_const_add {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ)
    (w : α → ℝ) :
    warpageMetric s hs (fun x ↦ c + w x) = warpageMetric s hs w := by
  rw [warpageMetric_def, sup'_const_add, inf'_const_add, warpageMetric_def]
  ring

/-- Peak-to-valley warpage scales by `|c|` under multiplication by a scalar `c`. -/
theorem warpageMetric_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty) (c : ℝ)
    (w : α → ℝ) :
    warpageMetric s hs (fun x ↦ c * w x) = |c| * warpageMetric s hs w := by
  rcases le_total 0 c with hc | hc
  · have hsup : s.sup' hs (fun x ↦ c * w x) = c * s.sup' hs w := by
      apply le_antisymm
      · exact Finset.sup'_le hs _ fun a ha ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' w ha) hc
      · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hs w
        rw [hmax]
        exact Finset.le_sup' (fun x ↦ c * w x) ha
    have hinf : s.inf' hs (fun x ↦ c * w x) = c * s.inf' hs w := by
      apply le_antisymm
      · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs w
        rw [hmin]
        exact Finset.inf'_le (fun x ↦ c * w x) ha
      · exact Finset.le_inf' hs _ fun a ha ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le w ha) hc
    rw [warpageMetric_def, hsup, hinf, warpageMetric_def, abs_of_nonneg hc]
    ring
  · have hsup : s.sup' hs (fun x ↦ c * w x) = c * s.inf' hs w := by
      apply le_antisymm
      · exact Finset.sup'_le hs _ fun a ha ↦ mul_le_mul_of_nonpos_left (Finset.inf'_le w ha) hc
      · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hs w
        rw [hmin]
        exact Finset.le_sup' (fun x ↦ c * w x) ha
    have hinf : s.inf' hs (fun x ↦ c * w x) = c * s.sup' hs w := by
      apply le_antisymm
      · obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hs w
        rw [hmax]
        exact Finset.inf'_le (fun x ↦ c * w x) ha
      · exact Finset.le_inf' hs _ fun a ha ↦ mul_le_mul_of_nonpos_left (Finset.le_sup' w ha) hc
    rw [warpageMetric_def, hsup, hinf, warpageMetric_def, abs_of_nonpos hc]
    ring

/-- Peak-to-valley warpage scales linearly under multiplication by a nonnegative scalar. -/
theorem warpageMetric_const_mul_of_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (w : α → ℝ) :
    warpageMetric s hs (fun x ↦ c * w x) = c * warpageMetric s hs w := by
  rw [warpageMetric_const_mul, abs_of_nonneg hc]

/-- Discrete peak-to-valley warpage vanishes if and only if the displacement field is constant
on `s`. -/
theorem warpageMetric_eq_zero_iff {α : Type*} (s : Finset α) (hs : s.Nonempty) (w : α → ℝ) :
    warpageMetric s hs w = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, w x = w y := by
  constructor
  · intro hw x hx y hy
    have heq : s.sup' hs w = s.inf' hs w := sub_eq_zero.mp hw
    have hx_le : w x ≤ s.inf' hs w := heq ▸ Finset.le_sup' w hx
    have hx_ge : s.inf' hs w ≤ w x := Finset.inf'_le w hx
    have hy_le : w y ≤ s.inf' hs w := heq ▸ Finset.le_sup' w hy
    have hy_ge : s.inf' hs w ≤ w y := Finset.inf'_le w hy
    linarith
  · intro hconst
    rw [warpageMetric_def]
    obtain ⟨a, ha⟩ := id hs
    have hsup : s.sup' hs w = w a := by
      apply le_antisymm
      · exact Finset.sup'_le hs w fun x hx ↦ le_of_eq (hconst x hx a ha)
      · exact Finset.le_sup' w ha
    have hinf : s.inf' hs w = w a := by
      apply le_antisymm
      · exact Finset.inf'_le w ha
      · exact Finset.le_inf' hs w fun x hx ↦ le_of_eq (hconst a ha x hx)
    rw [hsup, hinf, sub_self]

/-- Discrete peak-to-valley warpage vanishes if and only if there is a uniform constant value on
`s`. -/
theorem warpageMetric_eq_zero_iff_exists_const {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (w : α → ℝ) :
    warpageMetric s hs w = 0 ↔ ∃ c : ℝ, ∀ x ∈ s, w x = c := by
  rw [warpageMetric_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hs
    exact ⟨w a, fun x hx ↦ h x hx a ha⟩
  · rintro ⟨c, hc⟩ x hx y hy
    rw [hc x hx, hc y hy]

/-- Continuous peak-to-valley warpage metric `sup_{r ∈ Ω} w(r) - inf_{r ∈ Ω} w(r)` over a
planar domain `Ω ⊆ ℝ²`. -/
noncomputable def warpageMetricContinuous (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sSup (w '' Ω) - sInf (w '' Ω)

/-- Definitional expansion of `warpageMetricContinuous`. -/
theorem warpageMetricContinuous_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    warpageMetricContinuous Ω w = sSup (w '' Ω) - sInf (w '' Ω) := rfl

/-- Continuous peak-to-valley warpage is nonnegative on every nonempty domain on which `w` is
bounded above and below. -/
theorem warpageMetricContinuous_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω.Nonempty)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hup : BddAbove (w '' Ω)) (hlo : BddBelow (w '' Ω)) :
    0 ≤ warpageMetricContinuous Ω w := by
  obtain ⟨x, hx⟩ := hΩ
  exact sub_nonneg.mpr ((csInf_le hlo ⟨x, hx, rfl⟩).trans (le_csSup hup ⟨x, hx, rfl⟩))

/-- Continuous peak-to-valley warpage is invariant under adding a uniform constant offset on any
nonempty bounded-image domain. -/
theorem warpageMetricContinuous_const_add {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω.Nonempty)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hup : BddAbove (w '' Ω)) (hlo : BddBelow (w '' Ω))
    (c : ℝ) :
    warpageMetricContinuous Ω (fun x ↦ c + w x) = warpageMetricContinuous Ω w := by
  have himg_ne : ((fun x ↦ c + w x) '' Ω).Nonempty := hΩ.image _
  have himg_up : BddAbove ((fun x ↦ c + w x) '' Ω) := by
    obtain ⟨M, hM⟩ := hup
    refine ⟨c + M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_right (hM ⟨x, hx, rfl⟩) c
  have himg_lo : BddBelow ((fun x ↦ c + w x) '' Ω) := by
    obtain ⟨m, hm⟩ := hlo
    refine ⟨c + m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_right (hm ⟨x, hx, rfl⟩) c
  have hsup : sSup ((fun x ↦ c + w x) '' Ω) = c + sSup (w '' Ω) := by
    apply le_antisymm
    · refine csSup_le himg_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact add_le_add_right (le_csSup hup ⟨x, hx, rfl⟩) c
    · rw [← le_sub_iff_add_le']
      refine csSup_le (hΩ.image w) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_sub_iff_add_le'.mpr (le_csSup himg_up ⟨x, hx, rfl⟩)
  have hinf : sInf ((fun x ↦ c + w x) '' Ω) = c + sInf (w '' Ω) := by
    apply le_antisymm
    · rw [← sub_le_iff_le_add']
      refine le_csInf (hΩ.image w) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact sub_le_iff_le_add'.mpr (csInf_le himg_lo ⟨x, hx, rfl⟩)
    · refine le_csInf himg_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact add_le_add_right (csInf_le hlo ⟨x, hx, rfl⟩) c
  rw [warpageMetricContinuous_def, hsup, hinf, warpageMetricContinuous_def]
  ring

end WarpageMetric

/-! ### 8. Constrained placement, penalty objectives, and superlinear penalty growth -/

section ConstrainedPenalty

/-- Feasibility predicate for the thermo-mechanical chiplet placement problem: every bin density
respects `maxBinArea`, every temperature grid point respects `tempThresh`, and package warpage
respects `warpageThresh`. -/
def IsThermoMechFeasible {β κ : Type*}
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) : Prop :=
  (∀ b ∈ bins, binDensity b ≤ binGrid.maxBinArea b) ∧
    (∀ r ∈ grid, temp r ≤ tempThresh) ∧
    warpage ≤ warpageThresh

/-- Definitional expansion of `IsThermoMechFeasible`. -/
theorem isThermoMechFeasible_def {β κ : Type*}
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) :
    IsThermoMechFeasible bins binGrid binDensity grid temp tempThresh warpage warpageThresh =
      ((∀ b ∈ bins, binDensity b ≤ binGrid.maxBinArea b) ∧
        (∀ r ∈ grid, temp r ≤ tempThresh) ∧
        warpage ≤ warpageThresh) := rfl

@[simp, grind =]
theorem isThermoMechFeasible_iff {β κ : Type*}
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) :
    IsThermoMechFeasible bins binGrid binDensity grid temp tempThresh warpage warpageThresh ↔
      (∀ b ∈ bins, binDensity b ≤ binGrid.maxBinArea b) ∧
        (∀ r ∈ grid, temp r ≤ tempThresh) ∧
        warpage ≤ warpageThresh :=
  Iff.rfl

/-- Penalty objective with symmetric quadratic density deviation `lamDens ∑ (D_b - M_b)^2` and
one-sided hinge thermal/warpage penalties. -/
noncomputable def literalPenaltyObj {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh lamDens lamT lamW : ℝ) (γ : ℕ) : ℝ :=
  totalWirelength nets pose +
    lamDens * ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 +
    lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ +
    lamW * (max 0 (warpage - warpageThresh)) ^ γ

/-- Definitional expansion of `literalPenaltyObj`. -/
theorem literalPenaltyObj_def {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh lamDens lamT lamW : ℝ) (γ : ℕ) :
    literalPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ =
      totalWirelength nets pose +
        lamDens * ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 +
        lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ +
        lamW * (max 0 (warpage - warpageThresh)) ^ γ := rfl

/-- One-sided penalty objective replacing the symmetric density term `(D_b - M_b)^2` by the
hinge `(max 0 (D_b - M_b))^2`, so all penalty terms vanish when `IsThermoMechFeasible`
holds. -/
noncomputable def oneSidedPenaltyObj {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh lamDens lamT lamW : ℝ) (γ : ℕ) : ℝ :=
  totalWirelength nets pose +
    lamDens * ∑ b ∈ bins, (max 0 (binDensity b - binGrid.maxBinArea b)) ^ 2 +
    lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ +
    lamW * (max 0 (warpage - warpageThresh)) ^ γ

/-- Definitional expansion of `oneSidedPenaltyObj`. -/
theorem oneSidedPenaltyObj_def {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh lamDens lamT lamW : ℝ) (γ : ℕ) :
    oneSidedPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ =
      totalWirelength nets pose +
        lamDens * ∑ b ∈ bins, (max 0 (binDensity b - binGrid.maxBinArea b)) ^ 2 +
        lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ +
        lamW * (max 0 (warpage - warpageThresh)) ^ γ := rfl

/-- The literal penalty objective always dominates total wirelength when penalty weights are
nonnegative. -/
theorem literalPenaltyObj_ge_wirelength {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) {lamDens lamT lamW : ℝ}
    (hlamDens : 0 ≤ lamDens) (hlamT : 0 ≤ lamT) (hlamW : 0 ≤ lamW) (γ : ℕ) :
    totalWirelength nets pose ≤
      literalPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ := by
  rw [literalPenaltyObj_def]
  have hd : 0 ≤ lamDens * ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 :=
    mul_nonneg hlamDens (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ht : 0 ≤ lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ :=
    mul_nonneg hlamT (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_max_left 0 _) γ)
  have hw : 0 ≤ lamW * (max 0 (warpage - warpageThresh)) ^ γ :=
    mul_nonneg hlamW (pow_nonneg (le_max_left 0 _) γ)
  linarith

/-- The one-sided penalty objective always dominates total wirelength when penalty weights are
nonnegative. -/
theorem oneSidedPenaltyObj_ge_wirelength {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) {lamDens lamT lamW : ℝ}
    (hlamDens : 0 ≤ lamDens) (hlamT : 0 ≤ lamT) (hlamW : 0 ≤ lamW) (γ : ℕ) :
    totalWirelength nets pose ≤
      oneSidedPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ := by
  rw [oneSidedPenaltyObj_def]
  have hd : 0 ≤ lamDens * ∑ b ∈ bins, (max 0 (binDensity b - binGrid.maxBinArea b)) ^ 2 :=
    mul_nonneg hlamDens (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have ht : 0 ≤ lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ :=
    mul_nonneg hlamT (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_max_left 0 _) γ)
  have hw : 0 ≤ lamW * (max 0 (warpage - warpageThresh)) ^ γ :=
    mul_nonneg hlamW (pow_nonneg (le_max_left 0 _) γ)
  linarith

/-- The one-sided penalty objective never exceeds the literal symmetric penalty objective when
`0 ≤ lamDens`. -/
theorem oneSidedPenaltyObj_le_literalPenaltyObj {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
    (warpage warpageThresh : ℝ) {lamDens : ℝ} (hlamDens : 0 ≤ lamDens) (lamT lamW : ℝ) (γ : ℕ) :
    oneSidedPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ ≤
      literalPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ := by
  rw [oneSidedPenaltyObj_def, literalPenaltyObj_def]
  have hsum :
      ∑ b ∈ bins, (max 0 (binDensity b - binGrid.maxBinArea b)) ^ 2 ≤
        ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rcases le_total (binDensity b - binGrid.maxBinArea b) 0 with hle | hge
    · rw [max_eq_left hle, zero_pow (by norm_num)]
      exact sq_nonneg _
    · rw [max_eq_right hge]
  have hmul := mul_le_mul_of_nonneg_left hsum hlamDens
  linarith

/-- Under all constraints in `IsThermoMechFeasible`, every penalty term in `oneSidedPenaltyObj`
vanishes for `1 ≤ γ`, so the objective equals `totalWirelength`. -/
theorem oneSidedPenaltyObj_eq_wirelength_of_feasible {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    {bins : Finset β} {binGrid : BinGrid β} {binDensity : β → ℝ}
    {grid : Finset κ} {temp : κ → ℝ} {tempThresh warpage warpageThresh : ℝ}
    (hfeas : IsThermoMechFeasible bins binGrid binDensity grid temp tempThresh
      warpage warpageThresh)
    (lamDens lamT lamW : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) :
    oneSidedPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ =
      totalWirelength nets pose := by
  rcases hfeas with ⟨hd, ht, hw⟩
  have hγ_ne : γ ≠ 0 := by omega
  have hdens_sum : ∑ b ∈ bins, (max 0 (binDensity b - binGrid.maxBinArea b)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hsub : binDensity b - binGrid.maxBinArea b ≤ 0 := sub_nonpos.mpr (hd b hb)
    simp [max_eq_left hsub]
  have htemp_sum : ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hsub : temp r - tempThresh ≤ 0 := sub_nonpos.mpr (ht r hr)
    rw [max_eq_left hsub, zero_pow hγ_ne]
  have hwarp_zero : (max 0 (warpage - warpageThresh)) ^ γ = 0 := by
    have hsub : warpage - warpageThresh ≤ 0 := sub_nonpos.mpr hw
    rw [max_eq_left hsub, zero_pow hγ_ne]
  rw [oneSidedPenaltyObj_def, hdens_sum, htemp_sum, hwarp_zero]
  ring

/-- Whenever any bin `b₀ ∈ bins` is strictly underfilled (`binDensity b₀ < binGrid.maxBinArea b₀`)
and `0 < lamDens, 0 ≤ lamT, 0 ≤ lamW`, the literal symmetric density penalty forces
`literalPenaltyObj > totalWirelength`. -/
theorem literalPenaltyObj_gt_wirelength_of_strict_underfill {ι β κ : Type*}
    (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
    {bins : Finset β} {binGrid : BinGrid β} {binDensity : β → ℝ}
    {b₀ : β} (hb₀ : b₀ ∈ bins) (hunder : binDensity b₀ < binGrid.maxBinArea b₀)
    (grid : Finset κ) (temp : κ → ℝ) (tempThresh warpage warpageThresh : ℝ)
    {lamDens lamT lamW : ℝ} (hlamDens : 0 < lamDens) (hlamT : 0 ≤ lamT) (hlamW : 0 ≤ lamW)
    (γ : ℕ) :
    totalWirelength nets pose <
      literalPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
        warpage warpageThresh lamDens lamT lamW γ := by
  rw [literalPenaltyObj_def]
  have hsq_pos : 0 < (binDensity b₀ - binGrid.maxBinArea b₀) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hunder))
  have hsum_pos : 0 < ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 :=
    Finset.sum_pos' (fun b _ ↦ sq_nonneg _) ⟨b₀, hb₀, hsq_pos⟩
  have hdens_pos : 0 < lamDens * ∑ b ∈ bins, (binDensity b - binGrid.maxBinArea b) ^ 2 :=
    mul_pos hlamDens hsum_pos
  have ht : 0 ≤ lamT * ∑ r ∈ grid, (max 0 (temp r - tempThresh)) ^ γ :=
    mul_nonneg hlamT (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_max_left 0 _) γ)
  have hw : 0 ≤ lamW * (max 0 (warpage - warpageThresh)) ^ γ :=
    mul_nonneg hlamW (pow_nonneg (le_max_left 0 _) γ)
  linarith

/-- Superlinear penalty growth for real exponents `γ > 1`: for `a, b > 0`,
`a ^ γ + b ^ γ < (a + b) ^ γ`. -/
theorem rpow_strict_superadditive {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 1 < γ) :
    a ^ γ + b ^ γ < (a + b) ^ γ := by
  have hs : 0 < a + b := add_pos ha hb
  have ha1 : a / (a + b) < 1 := (div_lt_one hs).mpr (lt_add_of_pos_right a hb)
  have hb1 : b / (a + b) < 1 := (div_lt_one hs).mpr (lt_add_of_pos_left b ha)
  have hpow_a : (a / (a + b)) ^ γ < (a / (a + b)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hs) ha1 hγ
  have hpow_b : (b / (a + b)) ^ γ < (b / (a + b)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (div_pos hb hs) hb1 hγ
  rw [Real.rpow_one, Real.div_rpow (le_of_lt ha) (le_of_lt hs)] at hpow_a
  rw [Real.rpow_one, Real.div_rpow (le_of_lt hb) (le_of_lt hs)] at hpow_b
  have hsum : a ^ γ / (a + b) ^ γ + b ^ γ / (a + b) ^ γ < 1 := by
    have hsplit : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self (ne_of_gt hs)]
    linarith
  have hsγ : 0 < (a + b) ^ γ := Real.rpow_pos_of_pos hs γ
  calc
    a ^ γ + b ^ γ = (a ^ γ / (a + b) ^ γ + b ^ γ / (a + b) ^ γ) * (a + b) ^ γ := by
      field_simp [ne_of_gt hsγ]
    _ < 1 * (a + b) ^ γ := mul_lt_mul_of_pos_right hsum hsγ
    _ = (a + b) ^ γ := one_mul _

/-- Superlinear penalty growth for natural-number exponents `γ ≥ 2`: for `a, b > 0`,
`a ^ γ + b ^ γ < (a + b) ^ γ`. -/
theorem pow_strict_superadditive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {γ : ℕ} (hγ : 2 ≤ γ) :
    a ^ γ + b ^ γ < (a + b) ^ γ := by
  have hγ_real : (1 : ℝ) < (γ : ℝ) := by exact_mod_cast (by omega : 1 < γ)
  simpa only [← Real.rpow_natCast] using rpow_strict_superadditive ha hb hγ_real

/-- Strict superadditivity of the hinge penalty `v ↦ (max 0 v) ^ γ` on strictly positive
constraint violations `v₁, v₂ > 0` for `2 ≤ γ`. -/
theorem penaltyViolation_strict_superadditive {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {γ : ℕ} (hγ : 2 ≤ γ) :
    (max 0 v₁) ^ γ + (max 0 v₂) ^ γ < (max 0 (v₁ + v₂)) ^ γ := by
  have hv₁₂ : 0 < v₁ + v₂ := add_pos hv₁ hv₂
  rw [max_eq_right (le_of_lt hv₁), max_eq_right (le_of_lt hv₂), max_eq_right (le_of_lt hv₁₂)]
  exact pow_strict_superadditive hv₁ hv₂ hγ

end ConstrainedPenalty

/-! ### 9. Concrete intended-domain 2-chiplet benchmark and erratum witness -/

section Benchmark

/-- Concrete 2-chiplet placement benchmark: CPU (`9 × 8`) and DRAM (`9 × 9`) on a `39 × 39`
interposer with `0.1` minimum spacing, a `2 × 2` bin grid with target density `0.4`, and a
two-pin D2D signal net. -/
noncomputable def twoChipletBenchmark : PlacementProblem (Fin 2) (Fin 4) where
  interposer := ⟨39, 39, 0.1⟩
  chiplets := ![⟨9, 8, 0.5, 1000000⟩, ⟨9, 9, 0.5, 500000⟩]
  nets := {⟨⟨0, 4.5, 0⟩, ⟨1, -4.5, 0⟩⟩}
  binGrid := ⟨fun _ ↦ 19.5, fun _ ↦ 19.5, 0.4⟩

/-- Non-overlapping discrete placement of the two chiplets in `twoChipletBenchmark` inside the
`39 × 39` interposer, with chiplet `0` at `(10, 10)` (`0°`) and chiplet `1` at `(29, 10)`
(`90°`). -/
noncomputable def twoChipletPlacement : DiscretePlacement (Fin 2) where
  x := ![10, 29]
  y := ![10, 10]
  orient := ![.deg0, .deg90]

/-- The interposer specification of `twoChipletBenchmark` is well-posed. -/
theorem twoChipletBenchmark_interposer_isWellPosed :
    twoChipletBenchmark.interposer.IsWellPosed := by
  rw [InterposerSpec.isWellPosed_iff, twoChipletBenchmark]
  norm_num

/-- Every chiplet specification in `twoChipletBenchmark` is well-posed. -/
theorem twoChipletBenchmark_chiplets_isWellPosed (i : Fin 2) :
    (twoChipletBenchmark.chiplets i).IsWellPosed := by
  rw [ChipletSpec.isWellPosed_iff, twoChipletBenchmark]
  fin_cases i <;> norm_num

/-- The bin grid of `twoChipletBenchmark` is well-posed. -/
theorem twoChipletBenchmark_binGrid_isWellPosed :
    twoChipletBenchmark.binGrid.IsWellPosed := by
  rw [BinGrid.isWellPosed_iff, twoChipletBenchmark]
  constructor
  · intro _
    norm_num
  · norm_num

/-- The entire `twoChipletBenchmark` placement problem is well-posed. -/
theorem twoChipletBenchmark_isWellPosed : twoChipletBenchmark.IsWellPosed :=
  ⟨twoChipletBenchmark_interposer_isWellPosed,
    twoChipletBenchmark_chiplets_isWellPosed,
    twoChipletBenchmark_binGrid_isWellPosed⟩

/-- Exact total wirelength of `twoChipletPlacement` on `twoChipletBenchmark`: `14.5 + 4.5 = 19`. -/
theorem twoChipletBenchmark_wirelength_eq :
    totalWirelength twoChipletBenchmark.nets twoChipletPlacement.pose = 19 := by
  have hnet :
      twoChipletBenchmark.nets = {⟨⟨0, 4.5, 0⟩, ⟨1, -4.5, 0⟩⟩} := rfl
  rw [totalWirelength_def, hnet, Finset.sum_singleton, netWirelength_def,
    Microbump.absX_def, Microbump.absY_def, Microbump.absX_def, Microbump.absY_def]
  simp only [DiscretePlacement.pose_def, twoChipletPlacement, Matrix.cons_val_zero,
    Matrix.cons_val_one, Orientation.angleRad_deg0, Orientation.angleRad_deg90]
  rw [rotatedBumpX_def, rotatedBumpY_def, rotatedBumpX_def, rotatedBumpY_def]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [manhattanDist_def]
  norm_num

/-- Both chiplets in `twoChipletPlacement` fit strictly inside the `39 × 39` interposer and
maintain at least `minGap = 0.1` separation. -/
theorem twoChipletBenchmark_boundary_and_gap :
    (∀ i : Fin 2,
      let w := rotatedWidth (twoChipletBenchmark.chiplets i).width
        (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
      let h := rotatedHeight (twoChipletBenchmark.chiplets i).width
        (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
      w / 2 ≤ twoChipletPlacement.x i ∧
        twoChipletPlacement.x i ≤ twoChipletBenchmark.interposer.width - w / 2 ∧
      h / 2 ≤ twoChipletPlacement.y i ∧
        twoChipletPlacement.y i ≤ twoChipletBenchmark.interposer.height - h / 2) ∧
    (rotatedWidth (twoChipletBenchmark.chiplets 0).width
        (twoChipletBenchmark.chiplets 0).height (twoChipletPlacement.orient 0) / 2 +
      rotatedWidth (twoChipletBenchmark.chiplets 1).width
        (twoChipletBenchmark.chiplets 1).height (twoChipletPlacement.orient 1) / 2 +
      twoChipletBenchmark.interposer.minGap ≤
        twoChipletPlacement.x 1 - twoChipletPlacement.x 0) := by
  constructor
  · rw [Fin.forall_fin_two]
    constructor
    · simp only [twoChipletBenchmark, twoChipletPlacement, Matrix.cons_val_zero,
        rotatedWidth_deg0, rotatedHeight_deg0]
      norm_num
    · simp only [twoChipletBenchmark, twoChipletPlacement, Matrix.cons_val_one,
        Matrix.cons_val_zero, rotatedWidth_deg90, rotatedHeight_deg90]
      norm_num
  · simp only [twoChipletBenchmark, twoChipletPlacement, Matrix.cons_val_zero,
      Matrix.cons_val_one, rotatedWidth_deg0, rotatedWidth_deg90]
    norm_num

/-- On `twoChipletBenchmark` with feasible bin densities `(72, 81, 0, 0)` (all `< 152.1`),
temperature `350 ≤ 360`, and warpage `30 ≤ 50`, the unclamped symmetric objective
`literalPenaltyObj` strictly exceeds `totalWirelength` (`19`). -/
theorem twoChipletBenchmark_literalPenaltyObj_gt_wirelength :
    let binDensity : Fin 4 → ℝ := ![72, 81, 0, 0]
    let temp : Fin 4 → ℝ := fun _ ↦ 350
    IsThermoMechFeasible Finset.univ twoChipletBenchmark.binGrid binDensity
      Finset.univ temp 360 30 50 ∧
    totalWirelength twoChipletBenchmark.nets twoChipletPlacement.pose <
      literalPenaltyObj twoChipletBenchmark.nets twoChipletPlacement.pose
        Finset.univ twoChipletBenchmark.binGrid binDensity
        Finset.univ temp 360 30 50 1 1 1 2 := by
  dsimp only
  have hmax : ∀ b : Fin 4, twoChipletBenchmark.binGrid.maxBinArea b = 152.1 := by
    intro b
    rw [BinGrid.maxBinArea_def, twoChipletBenchmark]
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro b _
    rw [hmax b]
    fin_cases b <;> norm_num
  · intro _ _
    norm_num
  · norm_num
  · refine literalPenaltyObj_gt_wirelength_of_strict_underfill
      twoChipletBenchmark.nets twoChipletPlacement.pose
      (b₀ := 0) (Finset.mem_univ 0) ?_ Finset.univ (fun _ ↦ 350) 360 30 50
      one_pos zero_le_one zero_le_one 2
    rw [hmax 0]
    norm_num

/-- Witness showing that there exists a well-posed feasible placement instance with positive
penalty weights `lamDens, lamT, lamW` and `γ ≥ 1` where the symmetric density penalty makes
`literalPenaltyObj` strictly greater than `totalWirelength`. -/
theorem exists_literalPenaltyObj_gt_wirelength_of_feasible :
    ∃ (ι β κ : Type) (nets : Finset (SignalNet ι)) (pose : ι → ChipletPose)
      (bins : Finset β) (binGrid : BinGrid β) (binDensity : β → ℝ)
      (grid : Finset κ) (temp : κ → ℝ) (tempThresh : ℝ)
      (warpage warpageThresh lamDens lamT lamW : ℝ) (γ : ℕ),
      bins.Nonempty ∧ grid.Nonempty ∧ binGrid.IsWellPosed ∧
      (∀ b ∈ bins, 0 ≤ binDensity b) ∧
      0 < lamDens ∧ 0 < lamT ∧ 0 < lamW ∧ 1 ≤ γ ∧
      IsThermoMechFeasible bins binGrid binDensity grid temp tempThresh warpage warpageThresh ∧
      totalWirelength nets pose <
        literalPenaltyObj nets pose bins binGrid binDensity grid temp tempThresh
          warpage warpageThresh lamDens lamT lamW γ := by
  refine ⟨Fin 2, Fin 4, Fin 4, twoChipletBenchmark.nets, twoChipletPlacement.pose,
    Finset.univ, twoChipletBenchmark.binGrid, ![72, 81, 0, 0],
    Finset.univ, (fun _ ↦ 350), 360, 30, 50, 1, 1, 1, 2, ?_⟩
  have hbm := twoChipletBenchmark_literalPenaltyObj_gt_wirelength
  refine ⟨Finset.univ_nonempty, Finset.univ_nonempty, twoChipletBenchmark_binGrid_isWellPosed,
    ?_, one_pos, one_pos, one_pos, by omega, hbm.1, hbm.2⟩
  intro b _
  fin_cases b <;> norm_num

end Benchmark

end ChipletPlacement
