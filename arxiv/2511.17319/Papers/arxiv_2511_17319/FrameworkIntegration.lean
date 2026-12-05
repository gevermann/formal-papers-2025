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

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2511_17319.CompactThermal
public import Papers.arxiv_2511_17319.CompactWarpage
public import Papers.arxiv_2511_17319.Defs
public import Papers.arxiv_2511_17319.DensityModel
public import Papers.arxiv_2511_17319.MILPFormulation
public import Papers.arxiv_2511_17319.OptimizationAlgorithm
public import Papers.arxiv_2511_17319.OrientationProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Integration of the ATMPlace Framework (`arXiv:2511.17319`)

This module integrates all component modules of the `ATMPlace` 2.5D-IC thermo-mechanical-aware
placement formalization (`arXiv:2511.17319v1`):

1. **Coupled thermo-mechanical surrogate, concrete bin overlaps & objectives**:
`coupledWarpageField`, `coupledWarpageMetric`, `plainRotatedBinArea`,
   `bellRotatedBinArea`, `projectedTotalWL`, `atmPlaceContinuousObj`,
   `atmPlaceOneSidedContinuousObj`, `atmPlaceLiteralObj` (wired to `discreteNetWLAt xi yi`), the
   safe-layout penalty comparison (`atmPlaceLiteralObj_gt_hinge_of_cool`,
   `exists_cool_placement_literalObj_penalizes` with `A = 1`, `a = 1`, `α = 1`, and
   `plainRotatedBinArea`), and `η → 0⁺` discrete sharpness limits.
2. **End-to-end differentiability in `(x_j, y_j, θ_j)` (`Doc/algo.tex` lines 106, 173)**:
   differentiability of `coupledWarpageField` and `projectedBinDensity` (under
   `bellRotatedBinArea`) in chiplet coordinates, and of `projectedTotalWL` and
   `projectedBinDensity` in orientation variables `θ_j`.
3. **Closed-form L2 model fitting (`Problem I`, `Doc/algo.tex` lines 74–75 & 108)**:
   completion-of-squares and exact `argmin` characterizations for `(A, B)` in
   `compactThermalField` and `(α, b)` in `compactWarpageField`.
4. **Wirelength-driven vs. thermo-mechanical-aware Pareto trade-off on `twoChipletBenchmark`
   (`Problem II`, `Doc/result.tex` Section IV-B)**: feasible `clusteredPlacement` (`19`) vs.
   `dispersedPlacement` (`29`), strict thermal improvement, and simultaneous Pareto efficiency
   (`Multiobjective.IsEfficient`).

## Main declarations

- **Coupled thermo-mechanical field, concrete overlaps & objectives**:
  `ChipletPlacement.coupledWarpageField`, `ChipletPlacement.coupledWarpageMetric`,
  `ChipletPlacement.orientEquivFin4`, `ChipletPlacement.plainRotatedBinArea`,
  `ChipletPlacement.bellRotatedBinArea`, `ChipletPlacement.sum_bellRotatedBinArea_eq_binDensity`,
  `ChipletPlacement.projectedTotalWL`, `ChipletPlacement.atmPlaceContinuousObj`,
  `ChipletPlacement.atmPlaceOneSidedContinuousObj`, `ChipletPlacement.atmPlaceLiteralObj`,
  `ChipletPlacement.atmPlaceLiteralObj_gt_hinge_of_cool`,
  `ChipletPlacement.exists_cool_placement_literalObj_penalizes`,
  `ChipletPlacement.atmPlaceOneSidedContinuousObj_eq_wl_of_zero_overflow_safe`,
  `ChipletPlacement.tendsto_atmPlaceOneSidedContinuousObj_nhdsGT_zero_of_feasible`,
  `ChipletPlacement.tendsto_atmPlaceOneSidedContinuousObj_plainRotatedBinArea_nhdsGT_zero`,
  `ChipletPlacement.tendsto_atmPlaceOneSidedContinuousObj_bellRotatedBinArea_nhdsGT_zero`.
- **End-to-end differentiability**:
  `ChipletPlacement.differentiable_coupledWarpageField_xi`,
  `ChipletPlacement.differentiable_coupledWarpageField_yi`,
  `ChipletPlacement.differentiable_projectedBinDensity_bell_xi`,
  `ChipletPlacement.differentiable_projectedBinDensity_bell_yi`,
  `ChipletPlacement.differentiable_projectedDensityPenalty_bell_xi`,
  `ChipletPlacement.differentiable_projectedDensityPenalty_bell_yi`,
  `ChipletPlacement.differentiable_projectedTotalWL_theta`,
  `ChipletPlacement.differentiable_projectedBinDensity_theta`,
  `ChipletPlacement.differentiable_projectedObjective_theta`.
- **Closed-form L2 model fitting**:
  `ChipletPlacement.l2FittingLoss`, `ChipletPlacement.l2OptimalBias`,
  `ChipletPlacement.l2OptimalScale`, `ChipletPlacement.l2FittingLoss_bias_eq_complete_square`,
  `ChipletPlacement.isMin_l2FittingLoss_bias_iff`,
  `ChipletPlacement.l2FittingLoss_scale_bias_eq_complete_square`,
  `ChipletPlacement.isMin_l2FittingLoss_scale_bias_iff`,
  `ChipletPlacement.isMin_compactThermal_amplitude_bias_iff`,
  `ChipletPlacement.isMin_compactWarpage_amplitude_bias_iff`.
- **Two-chiplet end-to-end instantiation & Pareto efficiency**:
  `ChipletPlacement.clusteredPlacement`, `ChipletPlacement.dispersedPlacement`,
  `ChipletPlacement.clusteredPlacement_isExactLegalizeMILPFeasible`,
  `ChipletPlacement.dispersedPlacement_isExactLegalizeMILPFeasible`,
  `ChipletPlacement.clusteredPlacement_binDensity_le_maxBinArea`,
  `ChipletPlacement.dispersedPlacement_binDensity_le_maxBinArea`,
  `ChipletPlacement.clusteredPlacement_wirelength_lt_dispersed`,
  `ChipletPlacement.dispersedPlacement_thermal_lt_clustered`,
  `ChipletPlacement.clustered_and_dispersed_pareto_efficient`.

## Source correspondence

Anchored to `arXiv:2511.17319v1`:

- `Doc/prelim.tex`, Section II-D (`\label{eq:objective}`, lines 133–155) & `Doc/algo.tex`,
  Section III-E (`\label{sec:thermalflow}`, lines 167–217):
  `coupledWarpageField`, `coupledWarpageMetric`, `plainRotatedBinArea`, `bellRotatedBinArea`,
  `projectedTotalWL`, `atmPlaceContinuousObj`, `atmPlaceOneSidedContinuousObj`,
  `atmPlaceLiteralObj`, `atmPlaceLiteralObj_gt_hinge_of_cool`,
  `exists_cool_placement_literalObj_penalizes`,
  `atmPlaceOneSidedContinuousObj_eq_wl_of_zero_overflow_safe`,
  `tendsto_atmPlaceOneSidedContinuousObj_nhdsGT_zero_of_feasible`,
  `tendsto_atmPlaceOneSidedContinuousObj_plainRotatedBinArea_nhdsGT_zero`,
  `tendsto_atmPlaceOneSidedContinuousObj_bellRotatedBinArea_nhdsGT_zero`.
- `Doc/algo.tex`, Sections III-B–E (`\label{eq:compact_thermal}`,
  lines 64–75, 100–108, 173–202):
  `differentiable_coupledWarpageField_xi`, `differentiable_coupledWarpageField_yi`,
  `differentiable_projectedBinDensity_bell_xi`, `differentiable_projectedBinDensity_bell_yi`,
  `differentiable_projectedDensityPenalty_bell_xi`,
  `differentiable_projectedDensityPenalty_bell_yi`,
  `differentiable_projectedObjective_theta`, `l2FittingLoss`,
  `isMin_l2FittingLoss_scale_bias_iff`, `isMin_compactThermal_amplitude_bias_iff`,
  `isMin_compactWarpage_amplitude_bias_iff`.
- `Doc/result.tex`, Section IV-C (`\label{fig:layouts}`, lines 325–356):
  `clusteredPlacement`, `dispersedPlacement`, `dispersedPlacement_thermal_lt_clustered`,
  `clustered_and_dispersed_pareto_efficient`.

## Formalization Notes

One statement discrepancy in `Doc/algo.tex` (`arXiv:2511.17319v1`)
is formalized with explicit witnesses:

- **Two-sided vs. one-sided thermo-mechanical penalty (`Doc/algo.tex`, lines 169–171 vs.
  `Doc/prelim.tex`, lines 140–141)**: `Doc/algo.tex` omits the one-sided
  clamping `max(0, ·)` present in `\label{eq:objective}`, writing
  `λ_T ‖T_c - T_th‖_2^γ + λ_W ‖W_c - W_th‖_2^γ`. Whenever a thermally safe layout has
  `T_c(r) < T_th` at any grid point (and `λ_T > 0`), the two-sided penalty in `Doc/algo.tex`
  line 170 is strictly positive and penalizes cooler placements, whereas the one-sided hinge
  penalty in `\label{eq:objective}` vanishes identically
  (`atmPlaceLiteralObj_gt_hinge_of_cool`, `exists_cool_placement_literalObj_penalizes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ChipletPlacement

/-! ### 1. Coupled Thermo-Mechanical Field, Concrete Overlaps, and End-to-End Objectives -/

section CoupledSurrogateAndObjective

/-- Coupled thermo-mechanical warpage field obtained by feeding `compactThermalField` `T_c`
directly into `compactWarpageField` `W_c`. -/
def coupledWarpageField {ι : Type*} (s : Finset ι) (A a B : ℝ) (P lx ly w h : ι → ℝ)
    (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) : ℝ :=
  compactWarpageField s α Tref b (compactThermalField s A a B P lx ly xi yi w h)
    kx ky lam c xi yi x y

/-- Definitional expansion of `ChipletPlacement.coupledWarpageField`. -/
theorem coupledWarpageField_def {ι : Type*} (s : Finset ι) (A a B : ℝ) (P lx ly w h : ι → ℝ)
    (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ) (x y : ℝ) :
    coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c xi yi x y =
      compactWarpageField s α Tref b (compactThermalField s A a B P lx ly xi yi w h)
        kx ky lam c xi yi x y := rfl

/-- Peak-to-valley coupled warpage metric over a nonempty finite grid `G ⊆ ℝ × ℝ`. -/
def coupledWarpageMetric {ι : Type*} (s : Finset ι) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ) : ℝ :=
  warpageMetric G hG fun p ↦
    coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c xi yi p.1 p.2

/-- Definitional expansion of `ChipletPlacement.coupledWarpageMetric`. -/
theorem coupledWarpageMetric_def {ι : Type*} (s : Finset ι) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ) :
    coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi =
      warpageMetric G hG fun p ↦
        coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c xi yi p.1 p.2 := rfl

/-- The coupled peak-to-valley warpage metric is always nonnegative. -/
theorem coupledWarpageMetric_nonneg {ι : Type*} (s : Finset ι) (G : Finset (ℝ × ℝ))
    (hG : G.Nonempty) (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ)
    (kx ky lam c xi yi : ι → ℝ) :
    0 ≤ coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi :=
  warpageMetric_nonneg G hG _

/-- The coupled peak-to-valley warpage metric is independent of the global warpage bias `b`. -/
theorem coupledWarpageMetric_indep_bias {ι : Type*} (s : Finset ι) (G : Finset (ℝ × ℝ))
    (hG : G.Nonempty) (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b₁ b₂ : ℝ)
    (kx ky lam c xi yi : ι → ℝ) :
    coupledWarpageMetric s G hG A a B P lx ly w h α Tref b₁ kx ky lam c xi yi =
      coupledWarpageMetric s G hG A a B P lx ly w h α Tref b₂ kx ky lam c xi yi := by
  rw [coupledWarpageMetric_def, coupledWarpageMetric_def, warpageMetric_def, warpageMetric_def]
  exact warpage_peakToValley_indep_bias s hG α Tref b₁ b₂
    (compactThermalField s A a B P lx ly xi yi w h) kx ky lam c xi yi

/-- The coupled peak-to-valley warpage metric scales by `|α|` in the coupling amplitude `α`. -/
theorem coupledWarpageMetric_scale {ι : Type*} (s : Finset ι) (G : Finset (ℝ × ℝ))
    (hG : G.Nonempty) (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ)
    (kx ky lam c xi yi : ι → ℝ) :
    coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi =
      |α| * coupledWarpageMetric s G hG A a B P lx ly w h 1 Tref 0 kx ky lam c xi yi := by
  rw [coupledWarpageMetric_def, coupledWarpageMetric_def, warpageMetric_def, warpageMetric_def]
  exact warpage_peakToValley_scale s hG α Tref b
    (compactThermalField s A a B P lx ly xi yi w h) kx ky lam c xi yi

/-- Equivalence between the discrete `Orientation` inductive type (`0°, 90°, 180°, 270°`) and
`Fin 4` indexing `orientDeg`. -/
def orientEquivFin4 : Orientation ≃ Fin 4 where
  toFun | .deg0 => 0 | .deg90 => 1 | .deg180 => 2 | .deg270 => 3
  invFun k := match k.1 with | 0 => .deg0 | 1 => .deg90 | 2 => .deg180 | _ => .deg270
  left_inv o := by cases o <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp] theorem orientEquivFin4_deg0 : orientEquivFin4 .deg0 = 0 := rfl
@[simp] theorem orientEquivFin4_deg90 : orientEquivFin4 .deg90 = 1 := rfl
@[simp] theorem orientEquivFin4_deg180 : orientEquivFin4 .deg180 = 2 := rfl
@[simp] theorem orientEquivFin4_deg270 : orientEquivFin4 .deg270 = 3 := rfl
@[simp] theorem orientEquivFin4_symm_0 : orientEquivFin4.symm 0 = .deg0 := rfl
@[simp] theorem orientEquivFin4_symm_1 : orientEquivFin4.symm 1 = .deg90 := rfl
@[simp] theorem orientEquivFin4_symm_2 : orientEquivFin4.symm 2 = .deg180 := rfl
@[simp] theorem orientEquivFin4_symm_3 : orientEquivFin4.symm 3 = .deg270 := rfl

/-- `orientDeg (orientEquivFin4 o)` agrees identically with `o.angleDeg`. -/
@[simp]
theorem orientDeg_orientEquivFin4 (o : Orientation) :
    orientDeg (orientEquivFin4 o) = o.angleDeg := by
  cases o <;> simp [Orientation.angleDeg_def]

/-- Exact geometric rectangle overlap area `Area(C_i^(k) ∩ bin)` of chiplet `i` under discrete
orientation index `k : Fin 4` at center `(xi i, yi i)` with bin `bin` centered at
`(bx bin, by_ bin)`. -/
def plainRotatedBinArea {ι β : Type*} (prob : PlacementProblem ι β)
    (bx by_ : β → ℝ) (xi yi : ι → ℝ) (bin : β) (i : ι) (k : Fin 4) : ℝ :=
  plainOverlapArea (bx bin) (prob.binGrid.binWidth bin) (by_ bin) (prob.binGrid.binHeight bin)
    (xi i) (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (orientEquivFin4.symm k))
    (yi i) (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (orientEquivFin4.symm k))

/-- Definitional expansion of `ChipletPlacement.plainRotatedBinArea`. -/
theorem plainRotatedBinArea_def {ι β : Type*} (prob : PlacementProblem ι β)
    (bx by_ : β → ℝ) (xi yi : ι → ℝ) (bin : β) (i : ι) (k : Fin 4) :
    plainRotatedBinArea prob bx by_ xi yi bin i k =
      plainOverlapArea (bx bin) (prob.binGrid.binWidth bin) (by_ bin) (prob.binGrid.binHeight bin)
        (xi i)
        (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (orientEquivFin4.symm k))
        (yi i)
        (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height
          (orientEquivFin4.symm k)) := rfl

/-- Smooth bell-potential bin overlap `D i * P_x(bin, C_i^(k)) * P_y(bin, C_i^(k))` of chiplet `i`
under discrete orientation index `k : Fin 4` at center `(xi i, yi i)` with bin `bin` centered at
`(bx bin, by_ bin)`. -/
def bellRotatedBinArea {ι β : Type*} (prob : PlacementProblem ι β)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) (bin : β) (i : ι) (k : Fin 4) : ℝ :=
  D i *
    bellOverlapX (bx bin) (prob.binGrid.binWidth bin) (xi i)
      (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (orientEquivFin4.symm k)) *
    bellOverlapY (by_ bin) (prob.binGrid.binHeight bin) (yi i)
      (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (orientEquivFin4.symm k))

/-- Definitional expansion of `ChipletPlacement.bellRotatedBinArea`. -/
theorem bellRotatedBinArea_def {ι β : Type*} (prob : PlacementProblem ι β)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) (bin : β) (i : ι) (k : Fin 4) :
    bellRotatedBinArea prob D bx by_ xi yi bin i k =
      D i *
        bellOverlapX (bx bin) (prob.binGrid.binWidth bin) (xi i)
          (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height
            (orientEquivFin4.symm k)) *
        bellOverlapY (by_ bin) (prob.binGrid.binHeight bin) (yi i)
          (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height
            (orientEquivFin4.symm k)) := rfl

/-- Summing `bellRotatedBinArea` at discrete orientations `orientEquivFin4 (P.orient i)` across all
chiplets `i : ι` recovers `binDensity` identically. -/
theorem sum_bellRotatedBinArea_eq_binDensity {ι β : Type*} [Fintype ι]
    (prob : PlacementProblem ι β) (D : ι → ℝ) (bx by_ : β → ℝ)
    (P : DiscretePlacement ι) (bin : β) :
    (∑ i : ι, bellRotatedBinArea prob D bx by_ P.x P.y bin i (orientEquivFin4 (P.orient i))) =
      binDensity prob D P.x P.y P.orient bx by_ bin := by
  rw [binDensity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bellRotatedBinArea_def, Equiv.symm_apply_apply]

/-- Total smooth orientation-projected wirelength `WL'` summed across all signal nets `e ∈ nets`,
where `netWL e k ℓ` is the discrete wirelength of net `e` under legal orientations `k, ℓ : Fin 4`
for its source and destination chiplets. -/
def projectedTotalWL {ι : Type*} (nets : Finset (SignalNet ι)) (η : ℝ) (θ : ι → ℝ)
    (netWL : SignalNet ι → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ e ∈ nets, projectedNetWL η (θ e.src.chiplet) (θ e.dst.chiplet) (netWL e)

/-- Definitional expansion of `ChipletPlacement.projectedTotalWL`. -/
theorem projectedTotalWL_def {ι : Type*} (nets : Finset (SignalNet ι)) (η : ℝ) (θ : ι → ℝ)
    (netWL : SignalNet ι → Fin 4 → Fin 4 → ℝ) :
    projectedTotalWL nets η θ netWL =
      ∑ e ∈ nets, projectedNetWL η (θ e.src.chiplet) (θ e.dst.chiplet) (netWL e) := rfl

@[simp]
theorem projectedTotalWL_empty {ι : Type*} (η : ℝ) (θ : ι → ℝ)
    (netWL : SignalNet ι → Fin 4 → Fin 4 → ℝ) :
    projectedTotalWL (∅ : Finset (SignalNet ι)) η θ netWL = 0 := by
  simp [projectedTotalWL_def]

/-- Discrete two-pin net wirelength evaluated at chiplet positions `(px, py)` and discrete
orientations `k, ℓ : Fin 4` for the source and destination chiplets. -/
def discreteNetWLAt {ι : Type*} (px py : ι → ℝ) (e : SignalNet ι) (k ℓ : Fin 4) : ℝ :=
  manhattanDist
    (clumpAbsX (px e.src.chiplet) (orientEquivFin4.symm k) e.src.offsetX e.src.offsetY)
    (clumpAbsY (py e.src.chiplet) (orientEquivFin4.symm k) e.src.offsetX e.src.offsetY)
    (clumpAbsX (px e.dst.chiplet) (orientEquivFin4.symm ℓ) e.dst.offsetX e.dst.offsetY)
    (clumpAbsY (py e.dst.chiplet) (orientEquivFin4.symm ℓ) e.dst.offsetX e.dst.offsetY)

/-- Definitional expansion of `ChipletPlacement.discreteNetWLAt`. -/
theorem discreteNetWLAt_def {ι : Type*} (px py : ι → ℝ) (e : SignalNet ι) (k ℓ : Fin 4) :
    discreteNetWLAt px py e k ℓ =
      manhattanDist
        (clumpAbsX (px e.src.chiplet) (orientEquivFin4.symm k) e.src.offsetX e.src.offsetY)
        (clumpAbsY (py e.src.chiplet) (orientEquivFin4.symm k) e.src.offsetX e.src.offsetY)
        (clumpAbsX (px e.dst.chiplet) (orientEquivFin4.symm ℓ) e.dst.offsetX e.dst.offsetY)
        (clumpAbsY (py e.dst.chiplet) (orientEquivFin4.symm ℓ) e.dst.offsetX e.dst.offsetY) := rfl

/-- Evaluating `discreteNetWLAt` at the discrete orientations of a `DiscretePlacement P` equals
the exact routed `netWirelength P.pose e`. -/
theorem discreteNetWLAt_eq_netWirelength {ι : Type*} (P : DiscretePlacement ι)
    (e : SignalNet ι) :
    discreteNetWLAt P.x P.y e
      (orientEquivFin4 (P.orient e.src.chiplet))
      (orientEquivFin4 (P.orient e.dst.chiplet)) =
      netWirelength P.pose e := by
  rw [discreteNetWLAt_def, netWirelength_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    clumpAbsX_eq_microbump_absX, clumpAbsY_eq_microbump_absY,
    clumpAbsX_eq_microbump_absX, clumpAbsY_eq_microbump_absY]

/-- Continuous `ATMPlace` placement objective combining orientation-projected wirelength
`projectedTotalWL nets η θ (discreteNetWLAt xi yi)`, symmetric quadratic bin-density penalty
`lamDens * ∑ b, (D_b' - M_b)^2`, and one-sided hinge thermal and warpage penalties. -/
def atmPlaceContinuousObj {ι β : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) : ℝ :=
  projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
    lamDens * ∑ bin ∈ bins, (projectedBinDensity s η θ (binArea bin) - M bin) ^ 2 +
    lamT * ∑ r ∈ G,
      (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ +
    lamW * (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi -
      Wth)) ^ γ

/-- Definitional expansion of `ChipletPlacement.atmPlaceContinuousObj`. -/
theorem atmPlaceContinuousObj_def {ι β : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) :
    atmPlaceContinuousObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ =
      projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
        lamDens * ∑ bin ∈ bins, (projectedBinDensity s η θ (binArea bin) - M bin) ^ 2 +
        lamT * ∑ r ∈ G,
          (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ +
        lamW * (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi -
          Wth)) ^ γ := rfl

/-- Fully one-sided hinge `ATMPlace` continuous objective replacing `(D_b' - M_b)^2` by
`(max 0 (D_b' - M_b))^2`, so that zero overflow together with thermal and warpage feasibility
makes all three penalty terms vanish identically. -/
def atmPlaceOneSidedContinuousObj {ι β : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) : ℝ :=
  projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
    lamDens * ∑ bin ∈ bins, (max 0 (projectedBinDensity s η θ (binArea bin) - M bin)) ^ 2 +
    lamT * ∑ r ∈ G,
      (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ +
    lamW * (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi -
      Wth)) ^ γ

/-- Definitional expansion of `ChipletPlacement.atmPlaceOneSidedContinuousObj`. -/
theorem atmPlaceOneSidedContinuousObj_def {ι β : Type*} (s : Finset ι)
    (nets : Finset (SignalNet ι)) (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    (η : ℝ) (θ : ι → ℝ) (binArea : β → ι → Fin 4 → ℝ)
    (M : β → ℝ) (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) :
    atmPlaceOneSidedContinuousObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ =
      projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
        lamDens * ∑ bin ∈ bins, (max 0 (projectedBinDensity s η θ (binArea bin) - M bin)) ^ 2 +
        lamT * ∑ r ∈ G,
          (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ +
        lamW * (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi -
          Wth)) ^ γ := rfl

/-- Unclamped continuous objective `F(X)` using two-sided L2-norm powers
`(√(∑ r ∈ G, (T_c(r) - T_th)^2))^γ` and `|W_c - W_th|^γ` without `max(0, ·)` clamping. -/
def atmPlaceLiteralObj {ι β : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) : ℝ :=
  projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
    lamDens * ∑ bin ∈ bins, (projectedBinDensity s η θ (binArea bin) - M bin) ^ 2 +
    lamT * (Real.sqrt (∑ r ∈ G,
      (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth) ^ 2)) ^ γ +
    lamW * |coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi - Wth| ^ γ

/-- Definitional expansion of `ChipletPlacement.atmPlaceLiteralObj`. -/
theorem atmPlaceLiteralObj_def {ι β : Type*} (s : Finset ι) (nets : Finset (SignalNet ι))
    (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) (γ : ℕ) :
    atmPlaceLiteralObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ =
      projectedTotalWL nets η θ (discreteNetWLAt xi yi) +
        lamDens * ∑ bin ∈ bins, (projectedBinDensity s η θ (binArea bin) - M bin) ^ 2 +
        lamT * (Real.sqrt (∑ r ∈ G,
          (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth) ^ 2)) ^ γ +
        lamW * |coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi - Wth| ^
          γ := rfl

/-- Whenever a thermally and mechanically safe layout (`T_c(r) ≤ T_th` for all `r ∈ G` and
`W_c ≤ W_th`) is strictly cooler than `T_th` at some grid point `r₀ ∈ G`, the one-sided
thermal/warpage hinge penalties in `atmPlaceContinuousObj` vanish identically (for `1 ≤ γ`), while
the unclamped two-sided L2 penalty in `atmPlaceLiteralObj` is strictly larger whenever `0 < lamT`
and `0 ≤ lamW`. -/
theorem atmPlaceLiteralObj_gt_hinge_of_cool {ι β : Type*} (s : Finset ι)
    (nets : Finset (SignalNet ι)) (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    (η : ℝ) (θ : ι → ℝ) (binArea : β → ι → Fin 4 → ℝ)
    (M : β → ℝ) (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    {Tth Wth lamDens lamT lamW : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hlamT : 0 < lamT) (hlamW : 0 ≤ lamW)
    (hsafeT : ∀ r ∈ G, compactThermalField s A a B P lx ly xi yi w h r.1 r.2 ≤ Tth)
    (hsafeW : coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi ≤ Wth)
    {r₀ : ℝ × ℝ} (hr₀ : r₀ ∈ G)
    (hcool : compactThermalField s A a B P lx ly xi yi w h r₀.1 r₀.2 < Tth) :
    atmPlaceContinuousObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ <
      atmPlaceLiteralObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ := by
  have hγ_ne : γ ≠ 0 := by omega
  have hhingeT :
      ∑ r ∈ G, (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (hsafeT r hr)), zero_pow hγ_ne]
  have hhingeW :
      (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi - Wth)) ^
        γ = 0 := by
    rw [max_eq_left (sub_nonpos.mpr hsafeW), zero_pow hγ_ne]
  have hsq_pos : 0 < (compactThermalField s A a B P lx ly xi yi w h r₀.1 r₀.2 - Tth) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hcool.ne)
  have hsum_pos :
      0 < ∑ r ∈ G, (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, hr₀, hsq_pos⟩
  have htermT_pos :
      0 < lamT * (Real.sqrt (∑ r ∈ G,
        (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth) ^ 2)) ^ γ :=
    mul_pos hlamT (pow_pos (Real.sqrt_pos.mpr hsum_pos) γ)
  have htermW_nonneg :
      0 ≤ lamW * |coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi -
        Wth| ^ γ :=
    mul_nonneg hlamW (pow_nonneg (abs_nonneg _) γ)
  rw [atmPlaceContinuousObj_def, atmPlaceLiteralObj_def, hhingeT, hhingeW]
  linarith

private lemma twoChipletThermal_bounds (x y : ℝ) :
    let rw := fun i : Fin 2 ↦ rotatedWidth (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
    let rh := fun i : Fin 2 ↦ rotatedHeight (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
    let P := fun i : Fin 2 ↦ (twoChipletBenchmark.chiplets i).powerDensity
    300 < compactThermalField (Finset.univ : Finset (Fin 2)) 1 1 300 P
        (fun _ ↦ 1) (fun _ ↦ 1) twoChipletPlacement.x twoChipletPlacement.y rw rh x y ∧
      compactThermalField (Finset.univ : Finset (Fin 2)) 1 1 300 P
        (fun _ ↦ 1) (fun _ ↦ 1) twoChipletPlacement.x twoChipletPlacement.y rw rh x y <
        (3 * 10 ^ 8 : ℝ) := by
  intro rw rh P
  have hw0 : rw 0 = 9 := by dsimp [rw]; change rotatedWidth 9 8 .deg0 = 9; simp
  have hh0 : rh 0 = 8 := by dsimp [rh]; change rotatedHeight 9 8 .deg0 = 8; simp
  have hw1 : rw 1 = 9 := by dsimp [rw]; change rotatedWidth 9 9 .deg90 = 9; simp
  have hh1 : rh 1 = 9 := by dsimp [rh]; change rotatedHeight 9 9 .deg90 = 9; simp
  have hp0 : P 0 = 1000000 := rfl
  have hp1 : P 1 = 500000 := rfl
  have hpos0 : 0 < compactChipletThermal 1 1 1 (twoChipletPlacement.x 0)
      (twoChipletPlacement.y 0) (rw 0) (rh 0) x y := by
    rw [hw0, hh0]; exact compactChipletThermal_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num)
  have hpos1 : 0 < compactChipletThermal 1 1 1 (twoChipletPlacement.x 1)
      (twoChipletPlacement.y 1) (rw 1) (rh 1) x y := by
    rw [hw1, hh1]; exact compactChipletThermal_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num)
  have hpi_gt : (1 : ℝ) < √Real.pi := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi)
  have h2_div : 2 / (√Real.pi * 1) < 2 := by
    rw [mul_one, div_lt_iff₀ (by positivity)]; linarith
  have hub0 : compactChipletThermal 1 1 1 (twoChipletPlacement.x 0)
      (twoChipletPlacement.y 0) (rw 0) (rh 0) x y ≤ 144 := by
    rw [hw0, hh0]
    have hb := compactChipletThermal_le_bound (xi := twoChipletPlacement.x 0)
      (yi := twoChipletPlacement.y 0) (w := 9) (h := 8) (x := x) (y := y)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    nlinarith
  have hub1 : compactChipletThermal 1 1 1 (twoChipletPlacement.x 1)
      (twoChipletPlacement.y 1) (rw 1) (rh 1) x y ≤ 162 := by
    rw [hw1, hh1]
    have hb := compactChipletThermal_le_bound (xi := twoChipletPlacement.x 1)
      (yi := twoChipletPlacement.y 1) (w := 9) (h := 9) (x := x) (y := y)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    nlinarith
  rw [compactThermalField_def, Fin.sum_univ_two, hp0, hp1]
  constructor <;> linarith

/-- Non-degenerate witness on `twoChipletBenchmark` with strictly positive physical parameters
(`A = 1`, `a = 1`, `lx = ly = 1`, `α = 1`, `kx = ky = 1`) and genuine geometric chiplet–bin
overlaps `plainRotatedBinArea`: at a thermally and mechanically safe layout (`300 < T_c(r) < T_th`
and `W_c ≤ W_th`), the one-sided hinge thermal/warpage penalties in `atmPlaceContinuousObj` vanish
while `atmPlaceLiteralObj` strictly penalizes the cooler placement. -/
theorem exists_cool_placement_literalObj_penalizes :
    let G : Finset (ℝ × ℝ) := {(10, 10), (29, 10)}
    have hG : G.Nonempty := ⟨(10, 10), Finset.mem_insert_self _ _⟩
    let rw := fun i : Fin 2 ↦ rotatedWidth (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
    let rh := fun i : Fin 2 ↦ rotatedHeight (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (twoChipletPlacement.orient i)
    let P := fun i : Fin 2 ↦ (twoChipletBenchmark.chiplets i).powerDensity
    let binArea := plainRotatedBinArea twoChipletBenchmark twoChipletBinX twoChipletBinY
      twoChipletPlacement.x twoChipletPlacement.y
    let T := compactThermalField (Finset.univ : Finset (Fin 2)) 1 1 300 P
      (fun _ ↦ 1) (fun _ ↦ 1) twoChipletPlacement.x twoChipletPlacement.y rw rh
    let Tth : ℝ := 3 * 10 ^ 8
    let Wth : ℝ := 10 ^ 12
    (∀ r ∈ G, 300 < T r.1 r.2 ∧ T r.1 r.2 < Tth) ∧
    (atmPlaceContinuousObj (Finset.univ : Finset (Fin 2)) twoChipletBenchmark.nets
        (Finset.univ : Finset (Fin 4)) G hG 1 (fun i ↦ (twoChipletPlacement.orient i).angleDeg)
        binArea twoChipletBenchmark.binGrid.maxBinArea
        1 1 300 P (fun _ ↦ 1) (fun _ ↦ 1) rw rh 1 300 0 (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ ↦ 0) twoChipletPlacement.x twoChipletPlacement.y Tth Wth 1 1 1 2 <
      atmPlaceLiteralObj (Finset.univ : Finset (Fin 2)) twoChipletBenchmark.nets
        (Finset.univ : Finset (Fin 4)) G hG 1 (fun i ↦ (twoChipletPlacement.orient i).angleDeg)
        binArea twoChipletBenchmark.binGrid.maxBinArea
        1 1 300 P (fun _ ↦ 1) (fun _ ↦ 1) rw rh 1 300 0 (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ ↦ 0) twoChipletPlacement.x twoChipletPlacement.y Tth Wth 1 1 1 2) := by
  intro G hG rw rh P binArea T Tth Wth
  have hTb : ∀ r : ℝ × ℝ, 300 < T r.1 r.2 ∧ T r.1 r.2 < Tth :=
    fun r ↦ twoChipletThermal_bounds r.1 r.2
  have hW_safe :
      coupledWarpageMetric (Finset.univ : Finset (Fin 2)) G hG 1 1 300 P (fun _ ↦ 1) (fun _ ↦ 1)
        rw rh 1 300 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        twoChipletPlacement.x twoChipletPlacement.y ≤ Wth := by
    let f : ℝ × ℝ → ℝ := fun p ↦
      coupledWarpageField (Finset.univ : Finset (Fin 2)) 1 1 300 P (fun _ ↦ 1) (fun _ ↦ 1)
        rw rh 1 300 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        twoChipletPlacement.x twoChipletPlacement.y p.1 p.2
    have hf_bounds : ∀ p ∈ G, 0 ≤ f p ∧ f p ≤ Wth := by
      intro p hp
      have hTp := hTb p
      have hx0 : twoChipletPlacement.x 0 = 10 := rfl
      have hx1 : twoChipletPlacement.x 1 = 29 := rfl
      have hy0 : twoChipletPlacement.y 0 = 10 := rfl
      have hy1 : twoChipletPlacement.y 1 = 10 := rfl
      have hloc_le : ∑ i : Fin 2, localWarpage 1 1 0 0
          (twoChipletPlacement.x i) (twoChipletPlacement.y i) p.1 p.2 ≤ 361 := by
        rw [Fin.sum_univ_two, localWarpage_def, localWarpage_def, hx0, hx1, hy0, hy1]
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · norm_num
        · rw [Finset.mem_singleton] at hp2; subst hp2; norm_num
      have hloc_nn : 0 ≤ ∑ i : Fin 2, localWarpage 1 1 0 0
          (twoChipletPlacement.x i) (twoChipletPlacement.y i) p.1 p.2 := by
        rw [Fin.sum_univ_two, localWarpage_def, localWarpage_def]
        nlinarith [sq_nonneg (p.1 - twoChipletPlacement.x 0),
          sq_nonneg (p.2 - twoChipletPlacement.y 0),
          sq_nonneg (p.1 - twoChipletPlacement.x 1),
          sq_nonneg (p.2 - twoChipletPlacement.y 1)]
      have hfeq : f p = (T p.1 p.2 - 300) * ∑ i : Fin 2, localWarpage 1 1 0 0
          (twoChipletPlacement.x i) (twoChipletPlacement.y i) p.1 p.2 := by
        dsimp [f, T]
        rw [coupledWarpageField_def, compactWarpageField_eq_factorized]
        ring
      rw [hfeq]
      dsimp [Tth, Wth] at hTp ⊢
      exact ⟨mul_nonneg (by linarith [hTp.1]) hloc_nn, by nlinarith [hTp.1, hTp.2]⟩
    rw [coupledWarpageMetric_def, warpageMetric_def]
    have hsup : G.sup' hG f ≤ Wth := Finset.sup'_le hG f fun p hp ↦ (hf_bounds p hp).2
    have hinf : 0 ≤ G.inf' hG f := (Finset.le_inf'_iff hG f).mpr fun p hp ↦ (hf_bounds p hp).1
    linarith
  exact ⟨fun r _ ↦ hTb r, atmPlaceLiteralObj_gt_hinge_of_cool
    (Finset.univ : Finset (Fin 2)) twoChipletBenchmark.nets (Finset.univ : Finset (Fin 4)) G hG 1
    (fun i ↦ (twoChipletPlacement.orient i).angleDeg) binArea
    twoChipletBenchmark.binGrid.maxBinArea 1 1 300 P (fun _ ↦ 1) (fun _ ↦ 1) rw rh 1 300 0
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) twoChipletPlacement.x twoChipletPlacement.y
    (by omega) one_pos zero_le_one (fun r _ ↦ (hTb r).2.le) hW_safe
    (r₀ := (10, 10)) (Finset.mem_insert_self _ _) (hTb (10, 10)).2⟩

/-- At a feasible zero-overflow (`placementOverflow = 0`), thermally safe (`T_c ≤ T_th`), and
warpage-safe (`W_c ≤ W_th`) layout with `1 ≤ γ` and `0 < S`, the fully one-sided continuous
objective `atmPlaceOneSidedContinuousObj` reduces purely to projected wirelength `WL'`. -/
theorem atmPlaceOneSidedContinuousObj_eq_wl_of_zero_overflow_safe {ι β : Type*} (s : Finset ι)
    (nets : Finset (SignalNet ι)) (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    {S : ℝ} (hS : 0 < S) (η : ℝ) (θ : ι → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ) (A a B : ℝ) (P lx ly w h : ι → ℝ)
    (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ) (Tth Wth lamDens lamT lamW : ℝ)
    {γ : ℕ} (hγ : 1 ≤ γ)
    (hovfl : placementOverflow bins S (fun bin ↦ projectedBinDensity s η θ (binArea bin)) M = 0)
    (hsafeT : ∀ r ∈ G, compactThermalField s A a B P lx ly xi yi w h r.1 r.2 ≤ Tth)
    (hsafeW : coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi ≤ Wth) :
    atmPlaceOneSidedContinuousObj s nets bins G hG η θ binArea M A a B P lx ly w h
        α Tref b kx ky lam c xi yi Tth Wth lamDens lamT lamW γ =
      projectedTotalWL nets η θ (discreteNetWLAt xi yi) := by
  have hdens : ∀ bin ∈ bins, projectedBinDensity s η θ (binArea bin) ≤ M bin :=
    (placementOverflow_eq_zero_iff bins hS _ M).mp hovfl
  have hγ_ne : γ ≠ 0 := by omega
  have hD0 : ∑ bin ∈ bins, (max 0 (projectedBinDensity s η θ (binArea bin) - M bin)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun bin hbin ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (hdens bin hbin)), zero_pow (by decide)]
  have hT0 :
      ∑ r ∈ G, (max 0 (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tth)) ^ γ = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (hsafeT r hr)), zero_pow hγ_ne]
  have hW0 :
      (max 0 (coupledWarpageMetric s G hG A a B P lx ly w h α Tref b kx ky lam c xi yi - Wth)) ^
        γ = 0 := by
    rw [max_eq_left (sub_nonpos.mpr hsafeW), zero_pow hγ_ne]
  rw [atmPlaceOneSidedContinuousObj_def, hD0, hT0, hW0]
  ring

/-- Sharpness limit (`η → 0⁺`): at a discrete placement `P` feasible for density, thermal
(`T_c ≤ T_th`), and warpage (`W_c ≤ W_th`) constraints with `1 ≤ γ`, `atmPlaceOneSidedContinuousObj`
evaluated at `θ i = (P.orient i).angleDeg` converges to `totalWirelength nets P.pose` as
`η → 0⁺`. -/
theorem tendsto_atmPlaceOneSidedContinuousObj_nhdsGT_zero_of_feasible {ι β : Type*} (s : Finset ι)
    (nets : Finset (SignalNet ι)) (bins : Finset β) (G : Finset (ℝ × ℝ)) (hG : G.Nonempty)
    (P : DiscretePlacement ι) (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ)
    (A a B : ℝ) (pow lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) {γ : ℕ} (hγ : 1 ≤ γ)
    (hsafeD : ∀ bin ∈ bins,
      ∑ i ∈ s, binArea bin i (orientEquivFin4 (P.orient i)) ≤ M bin)
    (hsafeT : ∀ r ∈ G, compactThermalField s A a B pow lx ly P.x P.y w h r.1 r.2 ≤ Tth)
    (hsafeW : coupledWarpageMetric s G hG A a B pow lx ly w h α Tref b kx ky lam c P.x P.y ≤ Wth) :
    Tendsto
      (fun η ↦ atmPlaceOneSidedContinuousObj s nets bins G hG η
        (fun i ↦ (P.orient i).angleDeg) binArea M
        A a B pow lx ly w h α Tref b kx ky lam c P.x P.y
        Tth Wth lamDens lamT lamW γ)
      (𝓝[>] 0) (𝓝 (totalWirelength nets P.pose)) := by
  have hγ_ne : γ ≠ 0 := by omega
  have hθ : (fun i ↦ (P.orient i).angleDeg) = fun i ↦ orientDeg (orientEquivFin4 (P.orient i)) :=
    funext fun i ↦ (orientDeg_orientEquivFin4 (P.orient i)).symm
  have hWL : Tendsto (fun η ↦ projectedTotalWL nets η (fun i ↦ (P.orient i).angleDeg)
      (discreteNetWLAt P.x P.y)) (𝓝[>] 0) (𝓝 (totalWirelength nets P.pose)) := by
    rw [hθ, totalWirelength_def]
    simp_rw [projectedTotalWL_def]
    refine tendsto_finsetSum nets fun e _ ↦ ?_
    simpa only [discreteNetWLAt_eq_netWirelength P e] using
      tendsto_projectedNetWL_nhdsGT_zero
        (orientEquivFin4 (P.orient e.src.chiplet))
        (orientEquivFin4 (P.orient e.dst.chiplet))
        (discreteNetWLAt P.x P.y e)
  have hDens : Tendsto
      (fun η ↦ lamDens * ∑ bin ∈ bins,
        (max 0 (projectedBinDensity s η (fun i ↦ (P.orient i).angleDeg) (binArea bin) - M bin)) ^
          2)
      (𝓝[>] 0) (𝓝 0) := by
    rw [hθ]
    have hbin : ∀ bin ∈ bins,
        Tendsto (fun η ↦ (max 0 (projectedBinDensity s η
          (fun i ↦ orientDeg (orientEquivFin4 (P.orient i))) (binArea bin) - M bin)) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
      intro bin hbin
      have hbd := tendsto_projectedBinDensity_nhdsGT_zero s
        (fun i ↦ orientEquivFin4 (P.orient i)) (binArea bin)
      have hmax := ((tendsto_const_nhds (x := (0 : ℝ))).max (hbd.sub_const (M bin))).pow 2
      have hzero : (max 0 (∑ i ∈ s, binArea bin i (orientEquivFin4 (P.orient i)) - M bin)) ^ 2 =
          0 := by
        rw [max_eq_left (sub_nonpos.mpr (hsafeD bin hbin)), zero_pow (by decide)]
      simpa only [hzero] using hmax
    have hsum := tendsto_finsetSum bins hbin
    simpa only [Finset.sum_const_zero, mul_zero] using hsum.const_mul lamDens
  have hT0 :
      ∑ r ∈ G, (max 0 (compactThermalField s A a B pow lx ly P.x P.y w h r.1 r.2 - Tth)) ^ γ =
        0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (hsafeT r hr)), zero_pow hγ_ne]
  have hW0 :
      (max 0 (coupledWarpageMetric s G hG A a B pow lx ly w h α Tref b kx ky lam c P.x P.y -
        Wth)) ^ γ = 0 := by
    rw [max_eq_left (sub_nonpos.mpr hsafeW), zero_pow hγ_ne]
  have hfun :
      (fun η ↦ atmPlaceOneSidedContinuousObj s nets bins G hG η
        (fun i ↦ (P.orient i).angleDeg) binArea M
        A a B pow lx ly w h α Tref b kx ky lam c P.x P.y
        Tth Wth lamDens lamT lamW γ) =
      fun η ↦ projectedTotalWL nets η (fun i ↦ (P.orient i).angleDeg) (discreteNetWLAt P.x P.y) +
        lamDens * ∑ bin ∈ bins,
          (max 0 (projectedBinDensity s η (fun i ↦ (P.orient i).angleDeg) (binArea bin) - M bin)) ^
            2 := by
    ext η; rw [atmPlaceOneSidedContinuousObj_def, hT0, hW0]; ring
  rw [hfun]
  simpa only [add_zero] using hWL.add hDens

/-- Sharpness limit (`η → 0⁺`) specialized to exact geometric overlaps `plainRotatedBinArea`:
when a discrete placement `P` satisfies exact rectangle-overlap bin-capacity bounds, thermal
bounds, and warpage bounds (`1 ≤ γ`), `atmPlaceOneSidedContinuousObj` converges to
`totalWirelength prob.nets P.pose`. -/
theorem tendsto_atmPlaceOneSidedContinuousObj_plainRotatedBinArea_nhdsGT_zero {ι β : Type*}
    [Fintype ι] (prob : PlacementProblem ι β) (bins : Finset β) (bx by_ : β → ℝ)
    (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (P : DiscretePlacement ι)
    (A a B : ℝ) (lx ly : ι → ℝ) (α Tref b : ℝ) (kx ky lam c : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) {γ : ℕ} (hγ : 1 ≤ γ)
    (hsafeD : ∀ bin ∈ bins,
      ∑ i : ι, plainOverlapArea (bx bin) (prob.binGrid.binWidth bin)
        (by_ bin) (prob.binGrid.binHeight bin) (P.x i)
        (rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i)) (P.y i)
        (rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i)) ≤
        prob.binGrid.maxBinArea bin)
    (hsafeT : ∀ r ∈ G, compactThermalField Finset.univ A a B
      (fun i ↦ (prob.chiplets i).powerDensity) lx ly P.x P.y
      (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      r.1 r.2 ≤ Tth)
    (hsafeW : coupledWarpageMetric Finset.univ G hG A a B
      (fun i ↦ (prob.chiplets i).powerDensity) lx ly
      (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      α Tref b kx ky lam c P.x P.y ≤ Wth) :
    Tendsto
      (fun η ↦ atmPlaceOneSidedContinuousObj Finset.univ prob.nets bins G hG η
        (fun i ↦ (P.orient i).angleDeg) (plainRotatedBinArea prob bx by_ P.x P.y)
        prob.binGrid.maxBinArea A a B (fun i ↦ (prob.chiplets i).powerDensity) lx ly
        (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
        (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
        α Tref b kx ky lam c P.x P.y Tth Wth lamDens lamT lamW γ)
      (𝓝[>] 0) (𝓝 (totalWirelength prob.nets P.pose)) := by
  refine tendsto_atmPlaceOneSidedContinuousObj_nhdsGT_zero_of_feasible Finset.univ prob.nets bins
    G hG P (plainRotatedBinArea prob bx by_ P.x P.y) prob.binGrid.maxBinArea A a B _ lx ly _ _
    α Tref b kx ky lam c Tth Wth lamDens lamT lamW hγ (fun bin hbin ↦ ?_) hsafeT hsafeW
  simpa only [plainRotatedBinArea_def, Equiv.symm_apply_apply] using hsafeD bin hbin

/-- Sharpness limit (`η → 0⁺`) specialized to smooth bell-potential overlaps `bellRotatedBinArea`:
when a discrete placement `P` satisfies `binDensity ≤ maxBinArea`, thermal bounds, and warpage
bounds (`1 ≤ γ`), `atmPlaceOneSidedContinuousObj` converges to
`totalWirelength prob.nets P.pose`. -/
theorem tendsto_atmPlaceOneSidedContinuousObj_bellRotatedBinArea_nhdsGT_zero {ι β : Type*}
    [Fintype ι] (prob : PlacementProblem ι β) (D : ι → ℝ) (bins : Finset β) (bx by_ : β → ℝ)
    (G : Finset (ℝ × ℝ)) (hG : G.Nonempty) (P : DiscretePlacement ι)
    (A a B : ℝ) (lx ly : ι → ℝ) (α Tref b : ℝ) (kx ky lam c : ι → ℝ)
    (Tth Wth lamDens lamT lamW : ℝ) {γ : ℕ} (hγ : 1 ≤ γ)
    (hsafeD : ∀ bin ∈ bins,
      binDensity prob D P.x P.y P.orient bx by_ bin ≤ prob.binGrid.maxBinArea bin)
    (hsafeT : ∀ r ∈ G, compactThermalField Finset.univ A a B
      (fun i ↦ (prob.chiplets i).powerDensity) lx ly P.x P.y
      (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      r.1 r.2 ≤ Tth)
    (hsafeW : coupledWarpageMetric Finset.univ G hG A a B
      (fun i ↦ (prob.chiplets i).powerDensity) lx ly
      (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
      α Tref b kx ky lam c P.x P.y ≤ Wth) :
    Tendsto
      (fun η ↦ atmPlaceOneSidedContinuousObj Finset.univ prob.nets bins G hG η
        (fun i ↦ (P.orient i).angleDeg) (bellRotatedBinArea prob D bx by_ P.x P.y)
        prob.binGrid.maxBinArea A a B (fun i ↦ (prob.chiplets i).powerDensity) lx ly
        (fun i ↦ rotatedWidth (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
        (fun i ↦ rotatedHeight (prob.chiplets i).width (prob.chiplets i).height (P.orient i))
        α Tref b kx ky lam c P.x P.y Tth Wth lamDens lamT lamW γ)
      (𝓝[>] 0) (𝓝 (totalWirelength prob.nets P.pose)) := by
  refine tendsto_atmPlaceOneSidedContinuousObj_nhdsGT_zero_of_feasible Finset.univ prob.nets bins
    G hG P (bellRotatedBinArea prob D bx by_ P.x P.y) prob.binGrid.maxBinArea A a B _ lx ly _ _
    α Tref b kx ky lam c Tth Wth lamDens lamT lamW hγ (fun bin hbin ↦ ?_) hsafeT hsafeW
  rw [sum_bellRotatedBinArea_eq_binDensity]
  exact hsafeD bin hbin

end CoupledSurrogateAndObjective

/-! ### 2. End-to-End Differentiability in Positions `(x_j, y_j)` and Orientations `θ_j` -/

section EndToEndDifferentiability

/-- End-to-end differentiability of `coupledWarpageField` with respect to chiplet `j`'s
`x`-coordinate `xi j` for `0 < a`, combining `differentiable_compactThermalField_xi` with
`hasDerivAt_compactWarpageField_xi`. -/
theorem differentiable_coupledWarpageField_xi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (x y : ℝ) (j : ι) (ha : 0 < a) :
    Differentiable ℝ (fun u : ℝ ↦
      coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c
        (Function.update xi j u) yi x y) := by
  intro u₀
  have hT_diff : DifferentiableAt ℝ (fun u : ℝ ↦
      compactThermalField s A a B P lx ly (Function.update xi j u) yi w h x y) u₀ :=
    differentiable_compactThermalField_xi s A a B P lx ly xi yi w h x y j ha u₀
  by_cases hj : j ∈ s
  · have hT_upd : HasDerivAt (fun u : ℝ ↦
        compactThermalField s A a B P lx ly
          (Function.update (Function.update xi j u₀) j u) yi w h x y)
        (deriv (fun u : ℝ ↦
          compactThermalField s A a B P lx ly (Function.update xi j u) yi w h x y) u₀)
        ((Function.update xi j u₀) j) := by
      simpa only [Function.update_idem, Function.update_self] using hT_diff.hasDerivAt
    have hW := hasDerivAt_compactWarpageField_xi s α Tref b
      (fun px py rx ry ↦ compactThermalField s A a B P lx ly px py w h rx ry)
      kx ky lam c (Function.update xi j u₀) yi x y hj hT_upd
    simpa only [coupledWarpageField_def, Function.update_idem, Function.update_self] using
      hW.differentiableAt
  · have hfn : (fun u : ℝ ↦
        coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c
          (Function.update xi j u) yi x y) =
        fun u ↦ α * ((compactThermalField s A a B P lx ly (Function.update xi j u) yi w h x y -
          Tref) * ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b := by
      ext u
      rw [coupledWarpageField_def, compactWarpageField_eq_factorized, mul_assoc]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Function.update_of_ne hij]
    rw [hfn]
    exact (((hT_diff.sub_const Tref).mul_const _).const_mul α).add_const b

/-- End-to-end differentiability of `coupledWarpageField` with respect to chiplet `j`'s
`y`-coordinate `yi j` for `0 < a`, combining `differentiable_compactThermalField_yi` with
`hasDerivAt_compactWarpageField_yi`. -/
theorem differentiable_coupledWarpageField_yi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A a B : ℝ) (P lx ly w h : ι → ℝ) (α Tref b : ℝ) (kx ky lam c xi yi : ι → ℝ)
    (x y : ℝ) (j : ι) (ha : 0 < a) :
    Differentiable ℝ (fun u : ℝ ↦
      coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c
        xi (Function.update yi j u) x y) := by
  intro u₀
  have hT_diff : DifferentiableAt ℝ (fun u : ℝ ↦
      compactThermalField s A a B P lx ly xi (Function.update yi j u) w h x y) u₀ :=
    differentiable_compactThermalField_yi s A a B P lx ly xi yi w h x y j ha u₀
  by_cases hj : j ∈ s
  · have hT_upd : HasDerivAt (fun u : ℝ ↦
        compactThermalField s A a B P lx ly xi
          (Function.update (Function.update yi j u₀) j u) w h x y)
        (deriv (fun u : ℝ ↦
          compactThermalField s A a B P lx ly xi (Function.update yi j u) w h x y) u₀)
        ((Function.update yi j u₀) j) := by
      simpa only [Function.update_idem, Function.update_self] using hT_diff.hasDerivAt
    have hW := hasDerivAt_compactWarpageField_yi s α Tref b
      (fun px py rx ry ↦ compactThermalField s A a B P lx ly px py w h rx ry)
      kx ky lam c xi (Function.update yi j u₀) x y hj hT_upd
    simpa only [coupledWarpageField_def, Function.update_idem, Function.update_self] using
      hW.differentiableAt
  · have hfn : (fun u : ℝ ↦
        coupledWarpageField s A a B P lx ly w h α Tref b kx ky lam c
          xi (Function.update yi j u) x y) =
        fun u ↦ α * ((compactThermalField s A a B P lx ly xi (Function.update yi j u) w h x y -
          Tref) * ∑ i ∈ s, localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) x y) + b := by
      ext u
      rw [coupledWarpageField_def, compactWarpageField_eq_factorized, mul_assoc]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Function.update_of_ne hij]
    rw [hfn]
    exact (((hT_diff.sub_const Tref).mul_const _).const_mul α).add_const b

/-- Global spatial differentiability of `projectedBinDensity` under smooth bell-potential overlaps
`bellRotatedBinArea` with respect to chiplet `j`'s `x`-coordinate `xi j` whenever chiplet `j` has
nonnegative dimensions and bin `bin` has positive width. -/
theorem differentiable_projectedBinDensity_bell_xi {ι β : Type*} [DecidableEq ι]
    (prob : PlacementProblem ι β) (s : Finset ι) (η : ℝ) (θ : ι → ℝ)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) {bin : β}
    (hwb : 0 < prob.binGrid.binWidth bin) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun u : ℝ ↦
      projectedBinDensity s η θ
        (bellRotatedBinArea prob D bx by_ (Function.update xi j u) yi bin)) := by
  simp only [projectedBinDensity_def, bellRotatedBinArea_def]
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun k _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have hdiff := differentiable_bellOverlapX_cx (bx bin) hwb
      (rotatedWidth_nonneg hwj hhj (orientEquivFin4.symm k))
    exact ((hdiff.const_mul (D i)).mul_const _).const_mul (orientProb η k (θ i))
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

/-- Global spatial differentiability of `projectedBinDensity` under smooth bell-potential overlaps
`bellRotatedBinArea` with respect to chiplet `j`'s `y`-coordinate `yi j` whenever chiplet `j` has
nonnegative dimensions and bin `bin` has positive height. -/
theorem differentiable_projectedBinDensity_bell_yi {ι β : Type*} [DecidableEq ι]
    (prob : PlacementProblem ι β) (s : Finset ι) (η : ℝ) (θ : ι → ℝ)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) {bin : β}
    (hhb : 0 < prob.binGrid.binHeight bin) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun u : ℝ ↦
      projectedBinDensity s η θ
        (bellRotatedBinArea prob D bx by_ xi (Function.update yi j u) bin)) := by
  simp only [projectedBinDensity_def, bellRotatedBinArea_def]
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun k _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self]
    have hdiff := differentiable_bellOverlapY_cy (by_ bin) hhb
      (rotatedHeight_nonneg hwj hhj (orientEquivFin4.symm k))
    exact ((differentiable_const _).mul hdiff).const_mul (orientProb η k (θ i))
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

/-- Global spatial differentiability of the bell-projected quadratic density penalty
`lamDens * ∑ bin ∈ bins, (D'_bin - M_bin)^2` in chiplet `j`'s `x`-coordinate `xi j`. -/
theorem differentiable_projectedDensityPenalty_bell_xi {ι β : Type*} [DecidableEq ι]
    (prob : PlacementProblem ι β) (s : Finset ι) (bins : Finset β) (η : ℝ) (θ : ι → ℝ)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) (M : β → ℝ) (lamDens : ℝ)
    (hwb : ∀ bin ∈ bins, 0 < prob.binGrid.binWidth bin) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun u : ℝ ↦
      lamDens * ∑ bin ∈ bins,
        (projectedBinDensity s η θ
          (bellRotatedBinArea prob D bx by_ (Function.update xi j u) yi bin) - M bin) ^ 2) := by
  refine (Differentiable.fun_sum fun bin hbin ↦ ?_).const_mul lamDens
  exact ((differentiable_projectedBinDensity_bell_xi prob s η θ D bx by_ xi yi
    (hwb bin hbin) hwj hhj).sub_const (M bin)).pow 2

/-- Global spatial differentiability of the bell-projected quadratic density penalty
`lamDens * ∑ bin ∈ bins, (D'_bin - M_bin)^2` in chiplet `j`'s `y`-coordinate `yi j`. -/
theorem differentiable_projectedDensityPenalty_bell_yi {ι β : Type*} [DecidableEq ι]
    (prob : PlacementProblem ι β) (s : Finset ι) (bins : Finset β) (η : ℝ) (θ : ι → ℝ)
    (D : ι → ℝ) (bx by_ : β → ℝ) (xi yi : ι → ℝ) (M : β → ℝ) (lamDens : ℝ)
    (hhb : ∀ bin ∈ bins, 0 < prob.binGrid.binHeight bin) {j : ι}
    (hwj : 0 ≤ (prob.chiplets j).width) (hhj : 0 ≤ (prob.chiplets j).height) :
    Differentiable ℝ (fun u : ℝ ↦
      lamDens * ∑ bin ∈ bins,
        (projectedBinDensity s η θ
          (bellRotatedBinArea prob D bx by_ xi (Function.update yi j u) bin) - M bin) ^ 2) := by
  refine (Differentiable.fun_sum fun bin hbin ↦ ?_).const_mul lamDens
  exact ((differentiable_projectedBinDensity_bell_yi prob s η θ D bx by_ xi yi
    (hhb bin hbin) hwj hhj).sub_const (M bin)).pow 2

/-- Global differentiability of `projectedTotalWL` with respect to any continuous chiplet
orientation variable `θ j`. -/
theorem differentiable_projectedTotalWL_theta {ι : Type*} [DecidableEq ι]
    (nets : Finset (SignalNet ι)) (η : ℝ) (θ : ι → ℝ)
    (netWL : SignalNet ι → Fin 4 → Fin 4 → ℝ) (j : ι) :
    Differentiable ℝ (fun t : ℝ ↦ projectedTotalWL nets η (Function.update θ j t) netWL) := by
  simp only [projectedTotalWL_def, projectedNetWL_def]
  refine Differentiable.fun_sum fun e _ ↦ Differentiable.fun_sum fun k _ ↦
    Differentiable.fun_sum fun ℓ _ ↦ ?_
  have h1 : Differentiable ℝ (fun t : ℝ ↦
      orientProb η k (Function.update θ j t e.src.chiplet)) := by
    by_cases hsrc : e.src.chiplet = j
    · subst hsrc; simpa only [Function.update_self] using differentiable_orientProb η k
    · simp only [Function.update_of_ne hsrc]; exact differentiable_const _
  have h2 : Differentiable ℝ (fun t : ℝ ↦
      orientProb η ℓ (Function.update θ j t e.dst.chiplet)) := by
    by_cases hdst : e.dst.chiplet = j
    · subst hdst; simpa only [Function.update_self] using differentiable_orientProb η ℓ
    · simp only [Function.update_of_ne hdst]; exact differentiable_const _
  exact (h1.fun_mul h2).mul_const (netWL e k ℓ)

/-- Global differentiability of `projectedBinDensity` with respect to any continuous chiplet
orientation variable `θ j`. -/
theorem differentiable_projectedBinDensity_theta {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (η : ℝ) (θ : ι → ℝ) (area : ι → Fin 4 → ℝ) (j : ι) :
    Differentiable ℝ (fun t : ℝ ↦ projectedBinDensity s η (Function.update θ j t) area) := by
  simp only [projectedBinDensity_def]
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun k _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [Function.update_self] using (differentiable_orientProb η k).mul_const _
  · simp only [Function.update_of_ne hij]; exact differentiable_const _

/-- Global differentiability of the projected wirelength-plus-density objective
`WL' + lamDens * ∑ bin ∈ bins, (D'_bin - M_bin)^2` with respect to every continuous orientation
variable `θ j`. -/
theorem differentiable_projectedObjective_theta {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (nets : Finset (SignalNet ι)) (bins : Finset β)
    (η : ℝ) (θ : ι → ℝ) (netWL : SignalNet ι → Fin 4 → Fin 4 → ℝ)
    (binArea : β → ι → Fin 4 → ℝ) (M : β → ℝ) (lamDens : ℝ) (j : ι) :
    Differentiable ℝ (fun t : ℝ ↦
      projectedTotalWL nets η (Function.update θ j t) netWL +
        lamDens * ∑ bin ∈ bins,
          (projectedBinDensity s η (Function.update θ j t) (binArea bin) - M bin) ^ 2) := by
  refine (differentiable_projectedTotalWL_theta nets η θ netWL j).fun_add ?_
  refine (Differentiable.fun_sum fun bin _ ↦ ?_).const_mul lamDens
  exact ((differentiable_projectedBinDensity_theta s η θ (binArea bin) j).sub_const (M bin)).pow 2

end EndToEndDifferentiability

/-! ### 3. Closed-Form L2 Model Fitting (`Problem I`, `Doc/algo.tex` lines 74–75 & 108) -/

section L2ModelFitting

/-- Squared L2 fitting loss `∑ p ∈ samples, (scale * basis p + bias - target p) ^ 2` for an
affine-in-(amplitude, bias) surrogate model evaluated on a finite training sample set `samples`. -/
def l2FittingLoss {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ)
    (scale bias : ℝ) : ℝ :=
  ∑ p ∈ samples, (scale * basis p + bias - target p) ^ 2

/-- Definitional expansion of `ChipletPlacement.l2FittingLoss`. -/
theorem l2FittingLoss_def {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ)
    (scale bias : ℝ) :
    l2FittingLoss samples basis target scale bias =
      ∑ p ∈ samples, (scale * basis p + bias - target p) ^ 2 := rfl

/-- Nonnegativity of `l2FittingLoss`. -/
theorem l2FittingLoss_nonneg {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ)
    (scale bias : ℝ) : 0 ≤ l2FittingLoss samples basis target scale bias :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Sample mean `(1 / |samples|) * ∑ p ∈ samples, f p` over a finite sample set. -/
def sampleMean {κ : Type*} (samples : Finset κ) (f : κ → ℝ) : ℝ :=
  (∑ p ∈ samples, f p) / (samples.card : ℝ)

/-- Definitional expansion of `ChipletPlacement.sampleMean`. -/
theorem sampleMean_def {κ : Type*} (samples : Finset κ) (f : κ → ℝ) :
    sampleMean samples f = (∑ p ∈ samples, f p) / (samples.card : ℝ) := rfl

/-- Sample variance numerator `∑ p ∈ samples, (f p - sampleMean samples f) ^ 2`. -/
def centeredSumSq {κ : Type*} (samples : Finset κ) (f : κ → ℝ) : ℝ :=
  ∑ p ∈ samples, (f p - sampleMean samples f) ^ 2

/-- Definitional expansion of `ChipletPlacement.centeredSumSq`. -/
theorem centeredSumSq_def {κ : Type*} (samples : Finset κ) (f : κ → ℝ) :
    centeredSumSq samples f = ∑ p ∈ samples, (f p - sampleMean samples f) ^ 2 := rfl

/-- Sample covariance numerator
`∑ p ∈ samples, (f p - sampleMean samples f) * (g p - sampleMean samples g)`. -/
def centeredSumProd {κ : Type*} (samples : Finset κ) (f g : κ → ℝ) : ℝ :=
  ∑ p ∈ samples, (f p - sampleMean samples f) * (g p - sampleMean samples g)

/-- Definitional expansion of `ChipletPlacement.centeredSumProd`. -/
theorem centeredSumProd_def {κ : Type*} (samples : Finset κ) (f g : κ → ℝ) :
    centeredSumProd samples f g =
      ∑ p ∈ samples, (f p - sampleMean samples f) * (g p - sampleMean samples g) := rfl

/-- Closed-form L2-optimal bias for a given amplitude `scale`:
`sampleMean samples target - scale * sampleMean samples basis`. -/
def l2OptimalBias {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ) (scale : ℝ) : ℝ :=
  sampleMean samples target - scale * sampleMean samples basis

/-- Definitional expansion of `ChipletPlacement.l2OptimalBias`. -/
theorem l2OptimalBias_def {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ) (scale : ℝ) :
    l2OptimalBias samples basis target scale =
      sampleMean samples target - scale * sampleMean samples basis := rfl

/-- Closed-form L2-optimal amplitude
`centeredSumProd samples basis target / centeredSumSq samples basis`. -/
def l2OptimalScale {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ) : ℝ :=
  centeredSumProd samples basis target / centeredSumSq samples basis

/-- Definitional expansion of `ChipletPlacement.l2OptimalScale`. -/
theorem l2OptimalScale_def {κ : Type*} (samples : Finset κ) (basis target : κ → ℝ) :
    l2OptimalScale samples basis target =
      centeredSumProd samples basis target / centeredSumSq samples basis := rfl

private lemma sum_sub_sampleMean {κ : Type*} {samples : Finset κ} (hs : samples.Nonempty)
    (f : κ → ℝ) : ∑ p ∈ samples, (f p - sampleMean samples f) = 0 := by
  have hcard : (samples.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sampleMean_def]
  field_simp [hcard]; ring

/-- Quadratic completion-of-squares decomposition of `l2FittingLoss` in the bias parameter `bias`
for fixed amplitude `scale` on any nonempty sample set `samples`. -/
theorem l2FittingLoss_bias_eq_complete_square {κ : Type*} {samples : Finset κ}
    (hs : samples.Nonempty) (basis target : κ → ℝ) (scale bias : ℝ) :
    l2FittingLoss samples basis target scale bias =
      l2FittingLoss samples basis target scale (l2OptimalBias samples basis target scale) +
        (samples.card : ℝ) * (bias - l2OptimalBias samples basis target scale) ^ 2 := by
  set bStar := l2OptimalBias samples basis target scale
  have hcross : ∑ p ∈ samples, (scale * basis p + bStar - target p) = 0 := by
    have hrew : ∀ p : κ, scale * basis p + bStar - target p =
        scale * (basis p - sampleMean samples basis) - (target p - sampleMean samples target) :=
      fun p ↦ by dsimp [bStar]; rw [l2OptimalBias_def]; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_sampleMean hs basis,
      sum_sub_sampleMean hs target]
    ring
  rw [l2FittingLoss_def, l2FittingLoss_def]
  have hsq : ∀ p : κ, (scale * basis p + bias - target p) ^ 2 =
      (scale * basis p + bStar - target p) ^ 2 +
        2 * (bias - bStar) * (scale * basis p + bStar - target p) + (bias - bStar) ^ 2 :=
    fun p ↦ by ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Exact `argmin` characterization for the bias parameter `bias` at fixed amplitude `scale`:
`bias` globally minimizes `l2FittingLoss samples basis target scale` if and only if
`bias = l2OptimalBias samples basis target scale`. -/
theorem isMin_l2FittingLoss_bias_iff {κ : Type*} {samples : Finset κ} (hs : samples.Nonempty)
    (basis target : κ → ℝ) (scale bias : ℝ) :
    (∀ b' : ℝ, l2FittingLoss samples basis target scale bias ≤
        l2FittingLoss samples basis target scale b') ↔
      bias = l2OptimalBias samples basis target scale := by
  have hcard : (0 : ℝ) < (samples.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  constructor
  · intro hmin
    have hle := hmin (l2OptimalBias samples basis target scale)
    rw [l2FittingLoss_bias_eq_complete_square hs basis target scale bias] at hle
    have hsq_nonpos : (samples.card : ℝ) * (bias - l2OptimalBias samples basis target scale) ^ 2 ≤
        0 := by linarith
    have hsq_zero : (bias - l2OptimalBias samples basis target scale) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hcard) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl b'
    rw [l2FittingLoss_bias_eq_complete_square hs basis target scale b']
    nlinarith [sq_nonneg (b' - l2OptimalBias samples basis target scale)]

/-- Joint completion-of-squares identity for linear least-squares fitting of `(scale, bias)`
simultaneously whenever `centeredSumSq samples basis ≠ 0`. -/
theorem l2FittingLoss_scale_bias_eq_complete_square {κ : Type*} {samples : Finset κ}
    (hs : samples.Nonempty) (basis target : κ → ℝ)
    (hvar : centeredSumSq samples basis ≠ 0) (scale bias : ℝ) :
    let aStar := l2OptimalScale samples basis target
    let bStar := l2OptimalBias samples basis target aStar
    l2FittingLoss samples basis target scale bias =
      l2FittingLoss samples basis target aStar bStar +
        centeredSumSq samples basis * (scale - aStar) ^ 2 +
        (samples.card : ℝ) * (bias - l2OptimalBias samples basis target scale) ^ 2 := by
  dsimp only
  set aStar := l2OptimalScale samples basis target
  set bStar := l2OptimalBias samples basis target aStar
  rw [l2FittingLoss_bias_eq_complete_square hs basis target scale bias]
  suffices h :
      l2FittingLoss samples basis target scale (l2OptimalBias samples basis target scale) =
        l2FittingLoss samples basis target aStar bStar +
          centeredSumSq samples basis * (scale - aStar) ^ 2 by
    linarith
  have hnormal :
      ∑ p ∈ samples,
        (aStar * (basis p - sampleMean samples basis) - (target p - sampleMean samples target)) *
          (basis p - sampleMean samples basis) = 0 := by
    have hexp : ∀ p : κ,
        (aStar * (basis p - sampleMean samples basis) - (target p - sampleMean samples target)) *
            (basis p - sampleMean samples basis) =
          aStar * (basis p - sampleMean samples basis) ^ 2 -
            (basis p - sampleMean samples basis) * (target p - sampleMean samples target) :=
      fun p ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change aStar * centeredSumSq samples basis - centeredSumProd samples basis target = 0
    dsimp [aStar]
    rw [l2OptimalScale_def, div_mul_cancel₀ _ hvar, sub_self]
  have hterm : ∀ p : κ,
      (scale * basis p + l2OptimalBias samples basis target scale - target p) ^ 2 =
        (aStar * basis p + bStar - target p) ^ 2 +
          2 * (scale - aStar) *
            ((aStar * (basis p - sampleMean samples basis) -
              (target p - sampleMean samples target)) *
              (basis p - sampleMean samples basis)) +
          (scale - aStar) ^ 2 * (basis p - sampleMean samples basis) ^ 2 := by
    intro p; dsimp [bStar]; rw [l2OptimalBias_def, l2OptimalBias_def]; ring
  rw [l2FittingLoss_def, l2FittingLoss_def]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hnormal,
    ← Finset.mul_sum, ← centeredSumSq_def]
  ring

/-- Joint `argmin` characterization for `(scale, bias)` in linear least-squares model fitting:
whenever `0 < centeredSumSq samples basis` on a nonempty sample set, `(scale, bias)` is the unique
global minimizer of `l2FittingLoss` if and only if `scale = l2OptimalScale` and
`bias = l2OptimalBias ... scale`. -/
theorem isMin_l2FittingLoss_scale_bias_iff {κ : Type*} {samples : Finset κ}
    (hs : samples.Nonempty) (basis target : κ → ℝ)
    (hvar : 0 < centeredSumSq samples basis) (scale bias : ℝ) :
    (∀ s' b' : ℝ, l2FittingLoss samples basis target scale bias ≤
        l2FittingLoss samples basis target s' b') ↔
      scale = l2OptimalScale samples basis target ∧
        bias = l2OptimalBias samples basis target (l2OptimalScale samples basis target) := by
  have hcard : (0 : ℝ) < (samples.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set aStar := l2OptimalScale samples basis target
  set bStar := l2OptimalBias samples basis target aStar
  constructor
  · intro hmin
    have hle := hmin aStar bStar
    rw [l2FittingLoss_scale_bias_eq_complete_square hs basis target hvar.ne' scale bias] at hle
    have h1 : 0 ≤ centeredSumSq samples basis * (scale - aStar) ^ 2 :=
      mul_nonneg hvar.le (sq_nonneg _)
    have h2 : 0 ≤ (samples.card : ℝ) * (bias - l2OptimalBias samples basis target scale) ^ 2 :=
      mul_nonneg hcard.le (sq_nonneg _)
    have h1z : centeredSumSq samples basis * (scale - aStar) ^ 2 = 0 := by linarith
    have h2z : (samples.card : ℝ) * (bias - l2OptimalBias samples basis target scale) ^ 2 = 0 := by
      linarith
    have ha : scale = aStar := by
      rcases mul_eq_zero.mp h1z with hv | hsq
      · exact absurd hv hvar.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hb : bias = bStar := by
      rcases mul_eq_zero.mp h2z with hc | hsq
      · exact absurd hc hcard.ne'
      · have hbi : bias = l2OptimalBias samples basis target scale :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hbi, ha]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩ s' b'
    rw [l2FittingLoss_scale_bias_eq_complete_square hs basis target hvar.ne' s' b']
    nlinarith [sq_nonneg (s' - aStar), sq_nonneg (b' - l2OptimalBias samples basis target s')]

/-- Exact closed-form optimality of global amplitude `A` and bias `B` in `compactThermalField`
for fixed nonlinear parameters `(a, lx, ly)`. -/
theorem isMin_compactThermal_amplitude_bias_iff {ι : Type*} (s : Finset ι)
    {G : Finset (ℝ × ℝ)} (hG : G.Nonempty)
    (a : ℝ) (P lx ly xi yi w h : ι → ℝ) (Tlabel : ℝ × ℝ → ℝ)
    (hvar : 0 < centeredSumSq G (fun r ↦ ∑ i ∈ s,
      P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) r.1 r.2))
    (A B : ℝ) :
    let basis : ℝ × ℝ → ℝ := fun r ↦ ∑ i ∈ s,
      P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) r.1 r.2
    (∀ A' B' : ℝ,
      ∑ r ∈ G, (compactThermalField s A a B P lx ly xi yi w h r.1 r.2 - Tlabel r) ^ 2 ≤
        ∑ r ∈ G, (compactThermalField s A' a B' P lx ly xi yi w h r.1 r.2 - Tlabel r) ^ 2) ↔
      A = l2OptimalScale G basis Tlabel ∧
      B = l2OptimalBias G basis Tlabel (l2OptimalScale G basis Tlabel) := by
  intro basis
  have hrew : ∀ A' B' : ℝ,
      ∑ r ∈ G, (compactThermalField s A' a B' P lx ly xi yi w h r.1 r.2 - Tlabel r) ^ 2 =
        l2FittingLoss G basis Tlabel A' B' := fun A' B' ↦ by
    rw [l2FittingLoss_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [compactThermalField_def]; dsimp [basis]; rw [Finset.mul_sum]
    have hinner : ∀ i ∈ s, A' * P i *
        compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) r.1 r.2 =
        A' * (P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) r.1 r.2) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hinner]
  simp_rw [hrew]
  exact isMin_l2FittingLoss_scale_bias_iff hG basis Tlabel hvar A B

/-- Exact closed-form optimality of global coupling amplitude `α` and bias `b` in
`compactWarpageField` for fixed local warpage parameters and `Tref`. -/
theorem isMin_compactWarpage_amplitude_bias_iff {ι : Type*} (s : Finset ι)
    {G : Finset (ℝ × ℝ)} (hG : G.Nonempty)
    (Tref : ℝ) (T : ℝ → ℝ → ℝ) (kx ky lam c xi yi : ι → ℝ) (Wlabel : ℝ × ℝ → ℝ)
    (hvar : 0 < centeredSumSq G (fun r ↦ ∑ i ∈ s,
      (T r.1 r.2 - Tref) * localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) r.1 r.2))
    (α b : ℝ) :
    let basis : ℝ × ℝ → ℝ := fun r ↦ ∑ i ∈ s,
      (T r.1 r.2 - Tref) * localWarpage (kx i) (ky i) (lam i) (c i) (xi i) (yi i) r.1 r.2
    (∀ α' b' : ℝ,
      ∑ r ∈ G, (compactWarpageField s α Tref b T kx ky lam c xi yi r.1 r.2 - Wlabel r) ^ 2 ≤
        ∑ r ∈ G, (compactWarpageField s α' Tref b' T kx ky lam c xi yi r.1 r.2 - Wlabel r) ^ 2) ↔
      α = l2OptimalScale G basis Wlabel ∧
      b = l2OptimalBias G basis Wlabel (l2OptimalScale G basis Wlabel) := by
  intro basis
  have hrew : ∀ α' b' : ℝ,
      ∑ r ∈ G, (compactWarpageField s α' Tref b' T kx ky lam c xi yi r.1 r.2 - Wlabel r) ^ 2 =
        l2FittingLoss G basis Wlabel α' b' := fun α' b' ↦ by
    rw [l2FittingLoss_def]; refine Finset.sum_congr rfl fun r _ ↦ by rw [compactWarpageField_def]
  simp_rw [hrew]; exact isMin_l2FittingLoss_scale_bias_iff hG basis Wlabel hvar α b

end L2ModelFitting

/-! ### 4. End-to-End Two-Chiplet Trade-Off and Pareto Efficiency (`Problem II`) -/

section TwoChipletParetoTradeOff

/-- Compact clustered placement on `twoChipletBenchmark`: CPU (`9 × 8`) at `(10, 10)` (`0°`) and
DRAM (`9 × 9`) at `(29, 10)` (`90°`), achieving `totalWirelength = 19`. -/
def clusteredPlacement : DiscretePlacement (Fin 2) := twoChipletPlacement

/-- Definitional expansion of `ChipletPlacement.clusteredPlacement`. -/
theorem clusteredPlacement_def : clusteredPlacement = twoChipletPlacement := rfl

/-- Dispersed placement on `twoChipletBenchmark`: CPU (`9 × 8`) at `(5, 10)` (`0°`) and DRAM
(`9 × 9`) at `(34, 10)` (`90°`), increasing horizontal separation from `19` to `29` inside the
`39 × 39` interposer. -/
def dispersedPlacement : DiscretePlacement (Fin 2) := ⟨![5, 34], ![10, 10], ![.deg0, .deg90]⟩

/-- Definitional expansion of `ChipletPlacement.dispersedPlacement`. -/
theorem dispersedPlacement_def :
    dispersedPlacement = ⟨![5, 34], ![10, 10], ![.deg0, .deg90]⟩ := rfl

private lemma fin2_ne_cases' {i j : Fin 2} (hij : i ≠ j) :
    i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma bm_maxBin (b : Fin 4) : twoChipletBenchmark.binGrid.maxBinArea b = 152.1 := by
  rw [BinGrid.maxBinArea_def]
  change 0.4 * (19.5 * 19.5) = 152.1
  norm_num

/-- `clusteredPlacement` satisfies interposer boundary containment on `twoChipletBenchmark`. -/
theorem clusteredPlacement_isAllBoundaryContained :
    IsAllBoundaryContained twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      clusteredPlacement :=
  twoChipletPlacement_isAllBoundaryContained

/-- `clusteredPlacement` is feasible for the exact legalization MILP on `twoChipletBenchmark`. -/
theorem clusteredPlacement_isExactLegalizeMILPFeasible :
    IsExactLegalizeMILPFeasible twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      clusteredPlacement :=
  twoChipletPlacement_isExactLegalizeMILPFeasible

/-- `dispersedPlacement` satisfies interposer boundary containment on `twoChipletBenchmark`. -/
theorem dispersedPlacement_isAllBoundaryContained :
    IsAllBoundaryContained twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      dispersedPlacement := by
  rw [isAllBoundaryContained_iff, Fin.forall_fin_two]
  constructor
  · rw [isBoundaryContained_iff]
    change rotatedWidth 9 8 .deg0 / 2 ≤ (5 : ℝ) ∧
      (5 : ℝ) ≤ 39 - rotatedWidth 9 8 .deg0 / 2 ∧
      rotatedHeight 9 8 .deg0 / 2 ≤ (10 : ℝ) ∧
      (10 : ℝ) ≤ 39 - rotatedHeight 9 8 .deg0 / 2
    rw [rotatedWidth_deg0, rotatedHeight_deg0]; norm_num
  · rw [isBoundaryContained_iff]
    change rotatedWidth 9 9 .deg90 / 2 ≤ (34 : ℝ) ∧
      (34 : ℝ) ≤ 39 - rotatedWidth 9 9 .deg90 / 2 ∧
      rotatedHeight 9 9 .deg90 / 2 ≤ (10 : ℝ) ∧
      (10 : ℝ) ≤ 39 - rotatedHeight 9 9 .deg90 / 2
    rw [rotatedWidth_deg90, rotatedHeight_deg90]; norm_num

/-- `dispersedPlacement` is feasible for the exact legalization MILP on `twoChipletBenchmark`. -/
theorem dispersedPlacement_isExactLegalizeMILPFeasible :
    IsExactLegalizeMILPFeasible twoChipletBenchmark.interposer twoChipletBenchmark.chiplets
      dispersedPlacement := by
  rw [isExactLegalizeMILPFeasible_iff_gapSeparated]
  refine ⟨dispersedPlacement_isAllBoundaryContained, fun i j hij ↦ ?_⟩
  rw [isGapSeparated_iff]; left
  rcases fin2_ne_cases' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (rotatedWidth 9 8 .deg0 + rotatedWidth 9 9 .deg90) / 2 + 0.1 ≤ |(5 : ℝ) - 34|
    rw [rotatedWidth_deg0, rotatedWidth_deg90]; norm_num
  · change (rotatedWidth 9 9 .deg90 + rotatedWidth 9 8 .deg0) / 2 + 0.1 ≤ |(34 : ℝ) - 5|
    rw [rotatedWidth_deg0, rotatedWidth_deg90]; norm_num

/-- Under area weights `D i = (chiplets i).area`, `clusteredPlacement` satisfies
`binDensity ≤ maxBinArea` in every bin (`placementOverflow = 0`). -/
theorem clusteredPlacement_binDensity_le_maxBinArea (b : Fin 4) :
    binDensity twoChipletBenchmark (fun i ↦ (twoChipletBenchmark.chiplets i).area)
      clusteredPlacement.x clusteredPlacement.y clusteredPlacement.orient
      twoChipletBinX twoChipletBinY b ≤
      twoChipletBenchmark.binGrid.maxBinArea b :=
  (binDensity_twoChipletBenchmark b).2

/-- Under area weights `D i = (chiplets i).area`, `dispersedPlacement` satisfies
`binDensity ≤ maxBinArea` in every bin (`placementOverflow = 0`). -/
theorem dispersedPlacement_binDensity_le_maxBinArea (b : Fin 4) :
    binDensity twoChipletBenchmark (fun i ↦ (twoChipletBenchmark.chiplets i).area)
      dispersedPlacement.x dispersedPlacement.y dispersedPlacement.orient
      twoChipletBinX twoChipletBinY b ≤
      twoChipletBenchmark.binGrid.maxBinArea b := by
  rw [binDensity_def, Fin.sum_univ_two, bm_maxBin b]
  change (9 * 8 : ℝ) * bellOverlapX (twoChipletBinX b) 19.5 5 (rotatedWidth 9 8 .deg0) *
      bellOverlapY (twoChipletBinY b) 19.5 10 (rotatedHeight 9 8 .deg0) +
    (9 * 9 : ℝ) * bellOverlapX (twoChipletBinX b) 19.5 34 (rotatedWidth 9 9 .deg90) *
      bellOverlapY (twoChipletBinY b) 19.5 10 (rotatedHeight 9 9 .deg90) ≤ 152.1
  simp only [bellOverlapX_def, bellOverlapY_def, rotatedWidth_deg0, rotatedHeight_deg0,
    rotatedWidth_deg90, rotatedHeight_deg90, bellPotential1D_def]
  fin_cases b <;> norm_num

/-- Both `clusteredPlacement` and `dispersedPlacement` have zero `placementOverflow` on
`twoChipletBenchmark`. -/
theorem clustered_and_dispersed_zero_overflow :
    let S := ∑ i : Fin 2, (twoChipletBenchmark.chiplets i).area
    let D : Fin 2 → ℝ := fun i ↦ (twoChipletBenchmark.chiplets i).area
    placementOverflow (Finset.univ : Finset (Fin 4)) S
        (binDensity twoChipletBenchmark D clusteredPlacement.x clusteredPlacement.y
          clusteredPlacement.orient twoChipletBinX twoChipletBinY)
        twoChipletBenchmark.binGrid.maxBinArea = 0 ∧
      placementOverflow (Finset.univ : Finset (Fin 4)) S
        (binDensity twoChipletBenchmark D dispersedPlacement.x dispersedPlacement.y
          dispersedPlacement.orient twoChipletBinX twoChipletBinY)
        twoChipletBenchmark.binGrid.maxBinArea = 0 := by
  dsimp only
  have hS : 0 < ∑ i : Fin 2, (twoChipletBenchmark.chiplets i).area :=
    Finset.sum_pos (fun i _ ↦ (twoChipletBenchmark_chiplets_isWellPosed i).area_pos)
      Finset.univ_nonempty
  rw [placementOverflow_eq_zero_iff _ hS, placementOverflow_eq_zero_iff _ hS]
  exact ⟨fun b _ ↦ clusteredPlacement_binDensity_le_maxBinArea b,
    fun b _ ↦ dispersedPlacement_binDensity_le_maxBinArea b⟩

/-- Exact total wirelength of `clusteredPlacement` on `twoChipletBenchmark` equals `19`. -/
theorem clusteredPlacement_wirelength_eq :
    totalWirelength twoChipletBenchmark.nets clusteredPlacement.pose = 19 :=
  twoChipletBenchmark_wirelength_eq

/-- Exact total wirelength of `dispersedPlacement` on `twoChipletBenchmark` equals `29`. -/
theorem dispersedPlacement_wirelength_eq :
    totalWirelength twoChipletBenchmark.nets dispersedPlacement.pose = 29 := by
  have hnet : twoChipletBenchmark.nets = {⟨⟨0, 4.5, 0⟩, ⟨1, -4.5, 0⟩⟩} := rfl
  rw [totalWirelength_def, hnet, Finset.sum_singleton, netWirelength_def,
    Microbump.absX_def, Microbump.absY_def, Microbump.absX_def, Microbump.absY_def]
  simp only [DiscretePlacement.pose_def, dispersedPlacement, Matrix.cons_val_zero,
    Matrix.cons_val_one, Orientation.angleRad_deg0, Orientation.angleRad_deg90]
  rw [rotatedBumpX_def, rotatedBumpY_def, rotatedBumpX_def, rotatedBumpY_def]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [manhattanDist_def]; norm_num

/-- `clusteredPlacement` achieves strictly shorter wirelength than `dispersedPlacement`
(`19 < 29`). -/
theorem clusteredPlacement_wirelength_lt_dispersed :
    totalWirelength twoChipletBenchmark.nets clusteredPlacement.pose <
      totalWirelength twoChipletBenchmark.nets dispersedPlacement.pose := by
  rw [clusteredPlacement_wirelength_eq, dispersedPlacement_wirelength_eq]; norm_num

/-- Peak temperature evaluation at the hot CPU center `(P.x 0, P.y 0)` on `twoChipletBenchmark`
under the compact thermal model `compactThermalField`. -/
def twoChipletCpuCenterTemp (A a B : ℝ) (lx ly : Fin 2 → ℝ) (P : DiscretePlacement (Fin 2)) : ℝ :=
  compactThermalField (Finset.univ : Finset (Fin 2)) A a B
    (fun i ↦ (twoChipletBenchmark.chiplets i).powerDensity) lx ly P.x P.y
    (fun i ↦ rotatedWidth (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (P.orient i))
    (fun i ↦ rotatedHeight (twoChipletBenchmark.chiplets i).width
      (twoChipletBenchmark.chiplets i).height (P.orient i))
    (P.x 0) (P.y 0)

/-- Definitional expansion of `ChipletPlacement.twoChipletCpuCenterTemp`. -/
theorem twoChipletCpuCenterTemp_def (A a B : ℝ) (lx ly : Fin 2 → ℝ)
    (P : DiscretePlacement (Fin 2)) :
    twoChipletCpuCenterTemp A a B lx ly P =
      compactThermalField (Finset.univ : Finset (Fin 2)) A a B
        (fun i ↦ (twoChipletBenchmark.chiplets i).powerDensity) lx ly P.x P.y
        (fun i ↦ rotatedWidth (twoChipletBenchmark.chiplets i).width
          (twoChipletBenchmark.chiplets i).height (P.orient i))
        (fun i ↦ rotatedHeight (twoChipletBenchmark.chiplets i).width
          (twoChipletBenchmark.chiplets i).height (P.orient i))
        (P.x 0) (P.y 0) := rfl

/-- Physical wirelength–thermal trade-off on `twoChipletBenchmark`: for every positive thermal
amplitude `A > 0`, decay depth `a > 0`, and length normalizations `lx, ly > 0`, dispersing the CPU
and DRAM strictly reduces the coupled temperature at the CPU center compared to
`clusteredPlacement`. -/
theorem dispersedPlacement_thermal_lt_clustered {A a : ℝ} (B : ℝ) {lx ly : Fin 2 → ℝ}
    (hA : 0 < A) (ha : 0 < a) (hlx : ∀ i, 0 < lx i) (hly : ∀ i, 0 < ly i) :
    twoChipletCpuCenterTemp A a B lx ly dispersedPlacement <
      twoChipletCpuCenterTemp A a B lx ly clusteredPlacement := by
  rw [twoChipletCpuCenterTemp_def, twoChipletCpuCenterTemp_def,
    compactThermalField_def, compactThermalField_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hself : compactChipletThermal a (lx 0) (ly 0) (dispersedPlacement.x 0)
      (dispersedPlacement.y 0)
      (rotatedWidth (twoChipletBenchmark.chiplets 0).width (twoChipletBenchmark.chiplets 0).height
        (dispersedPlacement.orient 0))
      (rotatedHeight (twoChipletBenchmark.chiplets 0).width (twoChipletBenchmark.chiplets 0).height
        (dispersedPlacement.orient 0)) (dispersedPlacement.x 0) (dispersedPlacement.y 0) =
      compactChipletThermal a (lx 0) (ly 0) (clusteredPlacement.x 0) (clusteredPlacement.y 0)
      (rotatedWidth (twoChipletBenchmark.chiplets 0).width (twoChipletBenchmark.chiplets 0).height
        (clusteredPlacement.orient 0))
      (rotatedHeight (twoChipletBenchmark.chiplets 0).width (twoChipletBenchmark.chiplets 0).height
        (clusteredPlacement.orient 0)) (clusteredPlacement.x 0) (clusteredPlacement.y 0) := by
    change compactChipletThermal a (lx 0) (ly 0) 5 10
        (rotatedWidth 9 8 .deg0) (rotatedHeight 9 8 .deg0) 5 10 =
      compactChipletThermal a (lx 0) (ly 0) 10 10
        (rotatedWidth 9 8 .deg0) (rotatedHeight 9 8 .deg0) 10 10
    simp only [compactChipletThermal_def, sub_self]
  have hcross_d : compactChipletThermal a (lx 1) (ly 1) (dispersedPlacement.x 1)
      (dispersedPlacement.y 1)
      (rotatedWidth (twoChipletBenchmark.chiplets 1).width (twoChipletBenchmark.chiplets 1).height
        (dispersedPlacement.orient 1))
      (rotatedHeight (twoChipletBenchmark.chiplets 1).width (twoChipletBenchmark.chiplets 1).height
        (dispersedPlacement.orient 1)) (dispersedPlacement.x 0) (dispersedPlacement.y 0) =
      compactChipletThermal a (lx 1) (ly 1) 29 10 9 9 0 10 := by
    change compactChipletThermal a (lx 1) (ly 1) 34 10
        (rotatedWidth 9 9 .deg90) (rotatedHeight 9 9 .deg90) 5 10 = _
    simp only [compactChipletThermal_def, rotatedWidth_deg90, rotatedHeight_deg90]; norm_num
  have hcross_c : compactChipletThermal a (lx 1) (ly 1) (clusteredPlacement.x 1)
      (clusteredPlacement.y 1)
      (rotatedWidth (twoChipletBenchmark.chiplets 1).width (twoChipletBenchmark.chiplets 1).height
        (clusteredPlacement.orient 1))
      (rotatedHeight (twoChipletBenchmark.chiplets 1).width (twoChipletBenchmark.chiplets 1).height
        (clusteredPlacement.orient 1)) (clusteredPlacement.x 0) (clusteredPlacement.y 0) =
      compactChipletThermal a (lx 1) (ly 1) 29 10 9 9 10 10 := by
    change compactChipletThermal a (lx 1) (ly 1) 29 10
        (rotatedWidth 9 9 .deg90) (rotatedHeight 9 9 .deg90) 10 10 = _
    simp only [rotatedWidth_deg90, rotatedHeight_deg90]
  have hlt_cross := compactChipletThermal_strictAnti_x ha (hlx 1) (hly 1)
    (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 9)
    (x₁ := 10) (x₂ := 0) (xi := 29) (yi := 10) (y := 10) (by norm_num)
  have hp1 : (twoChipletBenchmark.chiplets 1).powerDensity = 500000 := rfl
  rw [hself, hcross_d, hcross_c, hp1]
  linarith [mul_lt_mul_of_pos_left hlt_cross (mul_pos hA (by norm_num : (0 : ℝ) < 500000))]

/-- End-to-end bi-objective Pareto efficiency on `twoChipletBenchmark`: on
`{clusteredPlacement, dispersedPlacement}` evaluated by the coupled
`(totalWirelength, twoChipletCpuCenterTemp)` objective vector, both `clusteredPlacement` (shorter
wirelength `19 < 29`) and `dispersedPlacement` (cooler CPU peak temperature) are Pareto-efficient
(`Multiobjective.IsEfficient`). -/
theorem clustered_and_dispersed_pareto_efficient {A a : ℝ} (B : ℝ) {lx ly : Fin 2 → ℝ}
    (hA : 0 < A) (ha : 0 < a) (hlx : ∀ i, 0 < lx i) (hly : ∀ i, 0 < ly i) :
    let S : Set (DiscretePlacement (Fin 2)) := {clusteredPlacement, dispersedPlacement}
    let J : DiscretePlacement (Fin 2) → Fin 2 → ℝ := fun P ↦
      ![totalWirelength twoChipletBenchmark.nets P.pose, twoChipletCpuCenterTemp A a B lx ly P]
    Multiobjective.IsEfficient S J clusteredPlacement ∧
      Multiobjective.IsEfficient S J dispersedPlacement := by
  dsimp only
  have hWL := clusteredPlacement_wirelength_lt_dispersed
  have hT := dispersedPlacement_thermal_lt_clustered B hA ha hlx hly
  refine ⟨Multiobjective.isEfficient_iff_forall_lt.mpr ⟨by simp, fun P hP hle _ hlt ↦ ?_⟩,
    Multiobjective.isEfficient_iff_forall_lt.mpr ⟨by simp, fun P hP hle _ hlt ↦ ?_⟩⟩
  · rcases hP with rfl | rfl
    · exact lt_irrefl _ hlt
    · exact not_lt_of_ge (hle 0) hWL
  · rcases hP with rfl | rfl
    · exact not_lt_of_ge (hle 1) hT
    · exact lt_irrefl _ hlt

end TwoChipletParetoTradeOff

end ChipletPlacement

end
