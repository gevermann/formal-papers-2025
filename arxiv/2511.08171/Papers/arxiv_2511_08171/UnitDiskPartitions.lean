module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangti Jin, Fengru Wang, Jun Zou, "A Stable
   Iterative Direct Sampling Method for Elliptic Inverse Problems with Partial Cauchy Data",
   arXiv:2511.08171, https://arxiv.org/abs/2511.08171. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08171.CoarseStabilizer
public import Papers.arxiv_2511_08171.MultiDatasetAdjoint

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Unit-Disk Coarse Partitions, Stabilizer Erratum, Laplace Weight Witness, and DOT Gramian Witness

Constructs concrete coarse partitions on the 2D unit disk `Ω = B(0, 1) ⊆ ℝ²`, establishes the
counterexamples and sharp repairs for the stabilizer `L^∞` estimate (`eqn20`), instantiates the
heterogeneous diagonal weight `hrDiagonalWeight` (`eqn16`) with the genuine 2D Laplace fundamental
solution `Φ_x(y) = -(2π)⁻¹ log ‖y - x‖` and gradient norm `|∇Φ_x(y)| = (2π ‖y - x‖)⁻¹` on
`L²(∂B(0, 1), σ_∂)`, and proves nonvanishing of the HR-DtN Gramian functional for a concrete
diffuse optical tomography (DOT) potential inclusion on `unitDisk`.

## Main declarations

* `Papers.«arxiv-2511.08171».unitDisk`,
  `Papers.«arxiv-2511.08171».unitDiskOneCellPartition`,
  `Papers.«arxiv-2511.08171».unitDiskHalfPartition`: the 2D open unit disk and its 1-cell and
  2-half-disk coarse partitions.
* `Papers.«arxiv-2511.08171».erratum1_eqn20_counterexample`,
  `Papers.«arxiv-2511.08171».erratum1_eqn20_twoCell_counterexample`,
  `Papers.«arxiv-2511.08171».eqn20_stabilizer_repaired`: counterexamples on 1-cell and 2-cell unit
  disk partitions refuting `‖𝒮 ζ‖_{L^∞} ≤ h⁻¹ ‖ζ‖_{L^∞}`, paired with the sharp repaired bounds.
* `Papers.«arxiv-2511.08171».laplace2DFundSol`,
  `Papers.«arxiv-2511.08171».laplace2DGradNorm`,
  `Papers.«arxiv-2511.08171».unitDisk_hrFundSolCombo_laplace2D_lower_bound`,
  `Papers.«arxiv-2511.08171».unitDisk_laplace2D_hrDiagonalWeight`: genuine 2D Laplace fundamental
  solution witness for `eqn16` on `interiorMarginSet unitDisk ε`.
* `Papers.«arxiv-2511.08171».unitDisk_dotPotential_hrGramian_ne_zero`: concrete DOT potential
  forward-solution witness on `unitDisk` with strictly positive HR-DtN Gramian self-pairing.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3
(`eqn16`, `eqn20`) and Section 6 (`sec:NUM`, unit disk geometry and DOT parameters), and documents
and repairs the `L^∞` bound in the second line of `eqn20` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Unit Disk Geometry, Coarse Partitions, and Erratum 1 (`eqn20`) -/

section UnitDiskAndErratum1

/-- Open unit disk `Ω = B(0, 1) ⊆ ℝ²`. -/
def unitDisk : Opens (Euclid 2) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitDisk`. -/
theorem unitDisk_coe : (unitDisk : Set (Euclid 2)) = Metric.ball 0 1 := by rfl

/-- The unit disk is nonempty (`0 ∈ B(0, 1)`). -/
theorem unitDisk_nonempty : (unitDisk : Set (Euclid 2)).Nonempty :=
  ⟨0, by simp [unitDisk_coe]⟩

/-- The topological frontier of `unitDisk` is the unit circle `S¹ = sphere 0 1`. -/
theorem frontier_unitDisk :
    frontier (unitDisk : Set (Euclid 2)) = Metric.sphere (0 : Euclid 2) 1 := by
  rw [unitDisk_coe, frontier_ball (0 : Euclid 2) one_ne_zero]

/-- The unit disk is a bounded Lipschitz domain in `ℝ²`. -/
theorem unitDisk_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (unitDisk : Set (Euclid 2)) :=
  (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl
    zero_le_one one_pos 0).isBoundedLipschitzDomain

/-- The unit disk has finite Lebesgue volume. -/
theorem unitDisk_volume_lt_top : volume (unitDisk : Set (Euclid 2)) < ⊤ :=
  measure_ball_lt_top

/-- Volume of the 2D unit disk equals `π`. -/
theorem unitDisk_volume_eq : (VolMeasure unitDisk Set.univ).toReal = Real.pi := by
  rw [volMeasure_univ, unitDisk_coe,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The restricted Lebesgue measure on `unitDisk` is nonzero. -/
theorem unitDisk_volMeasure_ne_zero : VolMeasure unitDisk ≠ 0 := by
  intro h0
  have h1 : (VolMeasure unitDisk Set.univ).toReal = 0 := by rw [h0]; simp
  rw [unitDisk_volume_eq] at h1
  exact Real.pi_ne_zero h1

/-- Strictly positive Euclidean boundary surface measure of `unitDisk`. -/
theorem unitDisk_surfaceMeasure_pos : 0 < SurfaceMeasure unitDisk Set.univ := by
  have h := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    unitDisk_isBoundedLipschitzDomain unitDisk_nonempty
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
    ← TauCeti.PDE.euclideanSurfaceMeasure_univ] at h

/-- Finite Euclidean boundary surface measure of `unitDisk`. -/
theorem unitDisk_surfaceMeasure_lt_top : SurfaceMeasure unitDisk Set.univ < ⊤ := by
  have h := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    unitDisk_isBoundedLipschitzDomain
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
    ← TauCeti.PDE.euclideanSurfaceMeasure_univ] at h

/-- Single-cell coarse partition `{B(0, 1)}` of `unitDisk` with `meshFloor = π`. -/
def unitDiskOneCellPartition : CoarsePartition unitDisk where
  numCells := 1
  numCells_pos := one_pos
  cells := fun _ ↦ (unitDisk : Set (Euclid 2))
  measurableSet_cells := fun _ ↦ unitDisk.isOpen.measurableSet
  cells_subset := fun _ ↦ Subset.rfl
  pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  ae_mem_union := by
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with x hx
    exact ⟨0, hx⟩
  vol_pos := fun _ ↦ by
    rw [volMeasure_apply unitDisk unitDisk.isOpen.measurableSet, inter_self]
    exact unitDisk.isOpen.measure_pos volume unitDisk_nonempty
  vol_lt_top := fun _ ↦ by
    rw [volMeasure_apply unitDisk unitDisk.isOpen.measurableSet, inter_self]
    exact unitDisk_volume_lt_top

/-- Cell volume of `unitDiskOneCellPartition` equals `π`. -/
theorem unitDiskOneCellPartition_cellVol (j : Fin unitDiskOneCellPartition.numCells) :
    unitDiskOneCellPartition.cellVol j = Real.pi := by
  rw [CoarsePartition.cellVol_def]
  change (VolMeasure unitDisk (unitDisk : Set (Euclid 2))).toReal = Real.pi
  rw [volMeasure_apply unitDisk unitDisk.isOpen.measurableSet, inter_self,
    ← volMeasure_univ unitDisk]
  exact unitDisk_volume_eq

/-- Minimum cell volume of `unitDiskOneCellPartition` equals `π`. -/
theorem unitDiskOneCellPartition_meshFloor :
    unitDiskOneCellPartition.meshFloor = Real.pi := by
  refine le_antisymm ?_ ?_
  · rw [← unitDiskOneCellPartition_cellVol ⟨0, unitDiskOneCellPartition.numCells_pos⟩]
    exact unitDiskOneCellPartition.meshFloor_le _
  · rw [CoarsePartition.meshFloor_def]
    refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
    rw [unitDiskOneCellPartition_cellVol j]

private lemma volume_firstCoord_eq_zero : volume {x : Euclid 2 | x 0 = 0} = 0 := by
  let L : Euclid 2 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    let e0 : Euclid 2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have hmem : e0 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (1 : ℝ) = 0 at hmem
    exact one_ne_zero hmem
  have hker : (LinearMap.ker L : Set (Euclid 2)) = {x : Euclid 2 | x 0 = 0} := rfl
  rw [← hker]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hne

private lemma measurableSet_firstCoord_pos : MeasurableSet {x : Euclid 2 | 0 < x 0} :=
  measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable

private lemma measurableSet_firstCoord_nonpos : MeasurableSet {x : Euclid 2 | x 0 ≤ 0} :=
  measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const

private lemma volume_unitDisk_halves :
    volume ({x : Euclid 2 | 0 < x 0} ∩ (unitDisk : Set (Euclid 2))) =
        ENNReal.ofReal (Real.pi / 2) ∧
      volume ({x : Euclid 2 | x 0 ≤ 0} ∩ (unitDisk : Set (Euclid 2))) =
        ENNReal.ofReal (Real.pi / 2) := by
  let Spos := {x : Euclid 2 | 0 < x 0} ∩ (unitDisk : Set (Euclid 2))
  let Sneg := {x : Euclid 2 | x 0 ≤ 0} ∩ (unitDisk : Set (Euclid 2))
  let Sneg' := {x : Euclid 2 | x 0 < 0} ∩ (unitDisk : Set (Euclid 2))
  let Szero := {x : Euclid 2 | x 0 = 0} ∩ (unitDisk : Set (Euclid 2))
  have hSpos_m : MeasurableSet Spos :=
    measurableSet_firstCoord_pos.inter unitDisk.isOpen.measurableSet
  have hSneg_m : MeasurableSet Sneg :=
    measurableSet_firstCoord_nonpos.inter unitDisk.isOpen.measurableSet
  have hneg_pre : (- ·) ⁻¹' Spos = Sneg' := by
    ext x
    simp only [Spos, Sneg', mem_preimage, mem_inter_iff, mem_ofPred_eq, PiLp.neg_apply,
      Left.neg_pos_iff, unitDisk_coe, Metric.mem_ball, dist_zero_right, norm_neg]
  have hmp := (Measure.measurePreserving_neg (volume : Measure (Euclid 2))).measure_preimage
    hSpos_m.nullMeasurableSet
  have hpos_eq_neg' : volume Spos = volume Sneg' := by rw [← hmp, hneg_pre]
  have hSzero : volume Szero = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq volume_firstCoord_eq_zero) zero_le
  have hSneg_eq : Sneg = Sneg' ∪ Szero := by
    ext x
    simp only [Sneg, Sneg', Szero, mem_inter_iff, mem_ofPred_eq, mem_union]
    exact ⟨fun ⟨h, hx⟩ ↦ (lt_or_eq_of_le h).elim (fun h1 ↦ Or.inl ⟨h1, hx⟩)
        (fun h2 ↦ Or.inr ⟨h2, hx⟩),
      fun h ↦ h.elim (fun ⟨h1, hx⟩ ↦ ⟨h1.le, hx⟩) (fun ⟨h2, hx⟩ ↦ ⟨h2.le, hx⟩)⟩
  have hdisj_neg : Disjoint Sneg' Szero :=
    Set.disjoint_left.mpr fun x ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact h1.ne h2
  have hSzero_m : MeasurableSet Szero :=
    (measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      measurable_const).inter unitDisk.isOpen.measurableSet
  have hpos_eq_neg : volume Spos = volume Sneg := by
    rw [hpos_eq_neg', hSneg_eq, measure_union hdisj_neg hSzero_m, hSzero, add_zero]
  have hunion : Spos ∪ Sneg = (unitDisk : Set (Euclid 2)) := by
    ext x
    simp only [Spos, Sneg, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun hx ↦ (lt_or_ge 0 (x 0)).elim (fun h ↦ Or.inl ⟨h, hx⟩) (fun h ↦ Or.inr ⟨h, hx⟩)⟩
  have hdisj : Disjoint Spos Sneg :=
    Set.disjoint_left.mpr fun x ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact not_lt_of_ge h2 h1
  have hsum : volume Spos + volume Sneg = ENNReal.ofReal Real.pi := by
    rw [← measure_union hdisj hSneg_m, hunion, unitDisk_coe,
      EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]
  have htwo : volume Spos * 2 = ENNReal.ofReal Real.pi :=
    calc volume Spos * 2 = volume Spos + volume Spos := mul_two _
      _ = volume Spos + volume Sneg := by rw [hpos_eq_neg]
      _ = ENNReal.ofReal Real.pi := hsum
  have hvol : volume Spos = ENNReal.ofReal (Real.pi / 2) := by
    have hpi : ENNReal.ofReal Real.pi = ENNReal.ofReal (Real.pi / 2) * 2 := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (half_pos Real.pi_pos).le]
      ring_nf
    rw [hpi] at htwo
    exact (ENNReal.mul_left_strictMono (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).injective
      htwo
  exact ⟨hvol, hpos_eq_neg.symm.trans hvol⟩

/-- Two-half-disk coarse partition `{x₀ > 0} ∩ B(0, 1)`, `{x₀ ≤ 0} ∩ B(0, 1)` of `unitDisk`. -/
def unitDiskHalfPartition : CoarsePartition unitDisk where
  numCells := 2
  numCells_pos := by norm_num
  cells := fun j ↦
    if j = 0 then {x : Euclid 2 | 0 < x 0} ∩ (unitDisk : Set (Euclid 2))
    else {x : Euclid 2 | x 0 ≤ 0} ∩ (unitDisk : Set (Euclid 2))
  measurableSet_cells := fun j ↦ by
    fin_cases j
    · exact measurableSet_firstCoord_pos.inter unitDisk.isOpen.measurableSet
    · exact measurableSet_firstCoord_nonpos.inter unitDisk.isOpen.measurableSet
  cells_subset := fun j ↦ by fin_cases j <;> exact inter_subset_right
  pairwise_disjoint := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
        simp only [mem_ofPred_eq] at h1 h2; exact not_lt_of_ge h2 h1
    · exact Set.disjoint_left.mpr fun x ⟨h1, _⟩ ⟨h2, _⟩ ↦ by
        simp only [mem_ofPred_eq] at h1 h2; exact not_lt_of_ge h1 h2
    · exact absurd rfl hij
  ae_mem_union := by
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with x hx
    rcases lt_or_ge 0 (x 0) with hlt | hle
    · exact ⟨0, by simp [hlt, hx]⟩
    · exact ⟨1, by simp [hle, hx]⟩
  vol_pos := fun j ↦ by
    fin_cases j
    · change 0 < VolMeasure unitDisk ({x : Euclid 2 | 0 < x 0} ∩ (unitDisk : Set (Euclid 2)))
      rw [volMeasure_apply unitDisk
        (measurableSet_firstCoord_pos.inter unitDisk.isOpen.measurableSet),
        inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.1]
      exact ENNReal.ofReal_pos.mpr (half_pos Real.pi_pos)
    · change 0 < VolMeasure unitDisk ({x : Euclid 2 | x 0 ≤ 0} ∩ (unitDisk : Set (Euclid 2)))
      rw [volMeasure_apply unitDisk
        (measurableSet_firstCoord_nonpos.inter unitDisk.isOpen.measurableSet),
        inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.2]
      exact ENNReal.ofReal_pos.mpr (half_pos Real.pi_pos)
  vol_lt_top := fun j ↦ by
    fin_cases j
    · change VolMeasure unitDisk ({x : Euclid 2 | 0 < x 0} ∩ (unitDisk : Set (Euclid 2))) < ⊤
      rw [volMeasure_apply unitDisk
        (measurableSet_firstCoord_pos.inter unitDisk.isOpen.measurableSet),
        inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.1]
      exact ENNReal.ofReal_lt_top
    · change VolMeasure unitDisk ({x : Euclid 2 | x 0 ≤ 0} ∩ (unitDisk : Set (Euclid 2))) < ⊤
      rw [volMeasure_apply unitDisk
        (measurableSet_firstCoord_nonpos.inter unitDisk.isOpen.measurableSet),
        inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.2]
      exact ENNReal.ofReal_lt_top

/-- Each cell of `unitDiskHalfPartition` has volume `π / 2`. -/
theorem unitDiskHalfPartition_cellVol (j : Fin unitDiskHalfPartition.numCells) :
    unitDiskHalfPartition.cellVol j = Real.pi / 2 := by
  rw [CoarsePartition.cellVol_def]
  fin_cases j
  · change (VolMeasure unitDisk ({x : Euclid 2 | 0 < x 0} ∩
      (unitDisk : Set (Euclid 2)))).toReal = Real.pi / 2
    rw [volMeasure_apply unitDisk
      (measurableSet_firstCoord_pos.inter unitDisk.isOpen.measurableSet),
      inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.1,
      ENNReal.toReal_ofReal (half_pos Real.pi_pos).le]
  · change (VolMeasure unitDisk ({x : Euclid 2 | x 0 ≤ 0} ∩
      (unitDisk : Set (Euclid 2)))).toReal = Real.pi / 2
    rw [volMeasure_apply unitDisk
      (measurableSet_firstCoord_nonpos.inter unitDisk.isOpen.measurableSet),
      inter_eq_left.mpr inter_subset_right, volume_unitDisk_halves.2,
      ENNReal.toReal_ofReal (half_pos Real.pi_pos).le]

/-- Minimum cell volume of `unitDiskHalfPartition` equals `π / 2`. -/
theorem unitDiskHalfPartition_meshFloor :
    unitDiskHalfPartition.meshFloor = Real.pi / 2 := by
  refine le_antisymm ?_ ?_
  · rw [← unitDiskHalfPartition_cellVol ⟨0, unitDiskHalfPartition.numCells_pos⟩]
    exact unitDiskHalfPartition.meshFloor_le _
  · rw [CoarsePartition.meshFloor_def]
    refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
    rw [unitDiskHalfPartition_cellVol j]

/-- **Erratum 1 counterexample (1-cell partition)**: on `unitDisk` with `unitDiskOneCellPartition`
(`h = π`) and `ζ = 1 ∈ L^∞(unitDisk) ↪ L¹(unitDisk)`, `‖𝒮 ζ‖_{L^∞} = 1` whereas
`h⁻¹ ‖ζ‖_{L^∞} = π⁻¹ < 1`, refuting `‖𝒮 ζ‖_{L^∞} ≤ h⁻¹ ‖ζ‖_{L^∞}` on `L^∞`. -/
theorem erratum1_eqn20_counterexample :
    let P := unitDiskOneCellPartition
    let ζ : LinftySpace unitDisk := 1
    ‖stabilizer P (linftyToDual unitDisk_volume_lt_top ζ)‖ = 1 ∧
      P.meshFloor⁻¹ * ‖ζ‖ = Real.pi⁻¹ ∧
      ‖linftyToL1 unitDisk_volume_lt_top ζ‖ = Real.pi ∧
      ¬ (∀ z : LinftySpace unitDisk,
        ‖stabilizer P (linftyToDual unitDisk_volume_lt_top z)‖ ≤ P.meshFloor⁻¹ * ‖z‖) := by
  intro P ζ
  have h1_norm : ‖ζ‖ = 1 := by
    have _inst : NeZero (VolMeasure unitDisk) := ⟨unitDisk_volMeasure_ne_zero⟩
    simp [ζ]
  have hstab_eq_one : stabilizer P (linftyToDual unitDisk_volume_lt_top ζ) = 1 := by
    rw [stabilizer_apply, ← sum_cellInd_eq_one P]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linftyToDual_one_cellInd P unitDisk_volume_lt_top j,
      inv_mul_cancel₀ (P.cellVol_pos j).ne', one_smul]
  have hstab_norm : ‖stabilizer P (linftyToDual unitDisk_volume_lt_top ζ)‖ = 1 := by
    rw [hstab_eq_one]; exact h1_norm
  have hrhs : P.meshFloor⁻¹ * ‖ζ‖ = Real.pi⁻¹ := by
    rw [unitDiskOneCellPartition_meshFloor, h1_norm, mul_one]
  have hl1 : ‖linftyToL1 unitDisk_volume_lt_top ζ‖ = Real.pi :=
    (linftyToL1_one_norm unitDisk_volume_lt_top).trans unitDisk_volume_eq
  refine ⟨hstab_norm, hrhs, hl1, fun hforall ↦ ?_⟩
  have hbad := hforall ζ
  rw [hstab_norm, hrhs] at hbad
  have hlt : Real.pi⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi])
  linarith

/-- **Erratum 1 counterexample (multi-cell partition)**: on `unitDisk` with the 2-cell partition
`unitDiskHalfPartition` (`h = π / 2 > 1`) and `ζ = 1`, `‖𝒮 ζ‖_{L^∞} = 1` whereas
`h⁻¹ ‖ζ‖_{L^∞} = 2 / π < 1`. -/
theorem erratum1_eqn20_twoCell_counterexample :
    let P := unitDiskHalfPartition
    let ζ : LinftySpace unitDisk := 1
    ‖stabilizer P (linftyToDual unitDisk_volume_lt_top ζ)‖ = 1 ∧
      P.meshFloor⁻¹ * ‖ζ‖ = 2 / Real.pi ∧
      ¬ (∀ z : LinftySpace unitDisk,
        ‖stabilizer P (linftyToDual unitDisk_volume_lt_top z)‖ ≤ P.meshFloor⁻¹ * ‖z‖) := by
  intro P ζ
  have h1_norm : ‖ζ‖ = 1 := by
    have _inst : NeZero (VolMeasure unitDisk) := ⟨unitDisk_volMeasure_ne_zero⟩
    simp [ζ]
  have hstab_eq_one : stabilizer P (linftyToDual unitDisk_volume_lt_top ζ) = 1 := by
    rw [stabilizer_apply, ← sum_cellInd_eq_one P]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linftyToDual_one_cellInd P unitDisk_volume_lt_top j,
      inv_mul_cancel₀ (P.cellVol_pos j).ne', one_smul]
  have hstab_norm : ‖stabilizer P (linftyToDual unitDisk_volume_lt_top ζ)‖ = 1 := by
    rw [hstab_eq_one]; exact h1_norm
  have hrhs : P.meshFloor⁻¹ * ‖ζ‖ = 2 / Real.pi := by
    rw [unitDiskHalfPartition_meshFloor, h1_norm, mul_one, inv_div]
  refine ⟨hstab_norm, hrhs, fun hforall ↦ ?_⟩
  have hbad := hforall ζ
  rw [hstab_norm, hrhs] at hbad
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hlt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  linarith

/-- Sharp repaired stabilizer estimates replacing the erroneous `L^∞` bound in `eqn20`: `(L^∞)'`
bound `h⁻¹ ‖ξ‖_{(L^∞)'}`, `L¹` bound `h⁻¹ ‖ζ‖_{L¹}`, `L^∞` bound `‖ζ‖_{L^∞}`, and scaled `L^∞`
bound `h⁻¹ |Ω| ‖ζ‖_{L^∞}`. -/
theorem eqn20_stabilizer_repaired {d : ℕ} {Ω : Opens (Euclid d)} (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    (∀ ξ : StrongDual ℝ (LinftySpace Ω), ‖stabilizer P ξ‖ ≤ P.meshFloor⁻¹ * ‖ξ‖) ∧
      (∀ ζ : L1Space Ω, ‖stabilizer P (l1ToDual ζ)‖ ≤ P.meshFloor⁻¹ * ‖ζ‖) ∧
      (∀ ζ : LinftySpace Ω, ‖stabilizer P (linftyToDual hfin ζ)‖ ≤ ‖ζ‖ ∧
        ‖stabilizer P (linftyToDual hfin ζ)‖ ≤
          P.meshFloor⁻¹ * (VolMeasure Ω Set.univ).toReal * ‖ζ‖) :=
  ⟨norm_stabilizer_le P, norm_stabilizer_l1_le P,
    fun ζ ↦ ⟨norm_stabilizer_linfty_le P hfin ζ, norm_stabilizer_linfty_le_meshFloor P hfin ζ⟩⟩

end UnitDiskAndErratum1

/-! ### Section 2: 2D Laplace Fundamental Solution Witness for `hrDiagonalWeight` (`eqn16`) -/

section Laplace2DDiagonalWeight

private lemma norm_sub_ne_zero_of_ball_sphere {r : ℝ} (hr : r < 1) {x y : Euclid 2}
    (hx : x ∈ Metric.closedBall (0 : Euclid 2) r) (hy : y ∈ Metric.sphere (0 : Euclid 2) 1) :
    ‖y - x‖ ≠ 0 := by
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hxr : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hpos : 0 < 1 - ‖x‖ := by linarith
  have hle : 1 - ‖x‖ ≤ ‖y - x‖ := by
    have := norm_sub_norm_le y x
    rwa [hy1] at this
  exact (hpos.trans_le hle).ne'

private lemma memLp_boundary_of_continuousOn_sphere {g : Euclid 2 → ℝ}
    (hg : ContinuousOn g (Metric.sphere (0 : Euclid 2) 1)) :
    MemLp g 2 (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) := by
  have _inst : IsFiniteMeasure
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) :=
    ⟨unitDisk_surfaceMeasure_lt_top⟩
  have hcomp : IsCompact (Metric.sphere (0 : Euclid 2) 1) := isCompact_sphere 0 1
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg
  have haesm : AEStronglyMeasurable g
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_unitDisk]
    exact hg.aestronglyMeasurable Metric.isClosed_sphere.measurableSet
  refine memLp_of_bounded (a := -|C|) (b := |C|) ?_ haesm 2
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_unitDisk]
  filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with y hy
  have hyC : |g y| ≤ |C| := (Real.norm_eq_abs (g y) ▸ hC y hy).trans (le_abs_self C)
  exact abs_le.mp hyC

private lemma continuousOn_slice_sphere {K : Euclid 2 → Euclid 2 → ℝ}
    (hcont : ∀ r < (1 : ℝ),
      ContinuousOn (fun p : Euclid 2 × Euclid 2 ↦ K p.1 p.2)
        (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1))
    {x : Euclid 2} (hx : ‖x‖ < 1) :
    ContinuousOn (K x) (Metric.sphere (0 : Euclid 2) 1) :=
  (hcont ‖x‖ hx).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy ↦ ⟨Metric.mem_closedBall.mpr (by simp), hy⟩)

private def kernelToBoundaryL2 (K : Euclid 2 → Euclid 2 → ℝ)
    (hcont : ∀ r < (1 : ℝ),
      ContinuousOn (fun p : Euclid 2 × Euclid 2 ↦ K p.1 p.2)
        (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1))
    (x : Euclid 2) : BoundaryL2 unitDisk :=
  if hx : ‖x‖ < 1 then
    (memLp_boundary_of_continuousOn_sphere (continuousOn_slice_sphere hcont hx)).toLp (K x)
  else 0

private lemma continuousOn_kernelToBoundaryL2 (K : Euclid 2 → Euclid 2 → ℝ)
    (hcont : ∀ r < (1 : ℝ),
      ContinuousOn (fun p : Euclid 2 × Euclid 2 ↦ K p.1 p.2)
        (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1)) :
    ContinuousOn (kernelToBoundaryL2 K hcont) (unitDisk : Set (Euclid 2)) := by
  intro x hx
  have hx1 : ‖x‖ < 1 := by simpa [unitDisk_coe, Metric.mem_ball, dist_zero_right] using hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r : ℝ := (1 + ‖x‖) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hcomp : IsCompact (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1) :=
    (isCompact_closedBall 0 r).prod (isCompact_sphere 0 1)
  have huc := hcomp.uniformContinuousOn_of_continuous (hcont r hr_lt)
  rw [Metric.uniformContinuousOn_iff] at huc
  let μ := TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))
  let S := (μ Set.univ).toReal
  have hSpos : 0 < S :=
    ENNReal.toReal_pos unitDisk_surfaceMeasure_pos.ne' unitDisk_surfaceMeasure_lt_top.ne
  let η : ℝ := ε / (2 * Real.sqrt S + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀, hclose⟩ := huc η hη
  refine ⟨min δ₀ (r - ‖x‖), lt_min hδ₀ (sub_pos.mpr hxr), fun {x'} hx' ↦ ?_⟩
  have hx'r : ‖x'‖ ≤ r := by
    have hd : ‖x' - x‖ < r - ‖x‖ := lt_of_lt_of_le hx' (min_le_right _ _)
    linarith [norm_sub_norm_le x' x]
  have hx'1 : ‖x'‖ < 1 := hx'r.trans_lt hr_lt
  rw [dist_eq_norm]
  have hae_x' : (kernelToBoundaryL2 K hcont x' : Euclid 2 → ℝ) =ᵐ[μ] K x' := by
    simp only [kernelToBoundaryL2, hx'1, ↓reduceDIte]; exact MemLp.coeFn_toLp _
  have hae_x : (kernelToBoundaryL2 K hcont x : Euclid 2 → ℝ) =ᵐ[μ] K x := by
    simp only [kernelToBoundaryL2, hx1, ↓reduceDIte]; exact MemLp.coeFn_toLp _
  have hdiff_ae : ∀ᵐ y ∂μ,
      ‖(kernelToBoundaryL2 K hcont x' - kernelToBoundaryL2 K hcont x) y‖ ≤ η := by
    have hmem_sph : ∀ᵐ y ∂μ, y ∈ Metric.sphere (0 : Euclid 2) 1 := by
      dsimp [μ]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_unitDisk]
      exact ae_restrict_mem Metric.isClosed_sphere.measurableSet
    filter_upwards [Lp.coeFn_sub (kernelToBoundaryL2 K hcont x') (kernelToBoundaryL2 K hcont x),
      hae_x', hae_x, hmem_sph] with y hsub hx'y hxy hys
    rw [hsub, Pi.sub_apply, hx'y, hxy, ← dist_eq_norm]
    refine (hclose (x', y) ⟨Metric.mem_closedBall.mpr (by simpa using hx'r), hys⟩
      (x, y) ⟨Metric.mem_closedBall.mpr (by simpa using hxr.le), hys⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le hx' (min_le_left _ _)
  have _inst : IsFiniteMeasure μ := ⟨unitDisk_surfaceMeasure_lt_top⟩
  have heLp := eLpNorm_le_of_ae_bound (p := 2)
    (Lp.aestronglyMeasurable (kernelToBoundaryL2 K hcont x' - kernelToBoundaryL2 K hcont x))
    hdiff_ae
  rw [Lp.norm_def]
  have hfin : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top _ _)).ne
      ENNReal.ofReal_ne_top
  have hle_real := ENNReal.toReal_mono hfin heLp
  have hpow : (μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η).toReal =
      Real.sqrt S * η := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  rw [hpow] at hle_real
  have hlt_eps : Real.sqrt S * η < ε := by
    dsimp [η]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg S, hε]
  exact hle_real.trans_lt hlt_eps

private lemma measurable_of_continuousOn_isOpen_zero_compl {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {F : X → ℝ}
    (hcont : ContinuousOn F U) (hzero : ∀ x ∉ U, F x = 0) :
    Measurable F := by
  refine measurable_of_Ioi fun a ↦ ?_
  have heq : F ⁻¹' Ioi a = (U ∩ F ⁻¹' Ioi a) ∪ (if (0 : ℝ) ∈ Ioi a then Uᶜ else ∅) := by
    ext x
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp [hxU, hzero x hxU]
  rw [heq]
  refine (hcont.isOpen_inter_preimage hU isOpen_Ioi).measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private lemma continuousOn_laplace2DFundSol_kernel (r : ℝ) (hr : r < 1) :
    ContinuousOn (fun p : Euclid 2 × Euclid 2 ↦ -(2 * Real.pi)⁻¹ * Real.log ‖p.2 - p.1‖)
      (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1) := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
  · exact (continuous_snd.sub continuous_fst).norm.continuousOn
  · intro _p hp
    exact norm_sub_ne_zero_of_ball_sphere hr hp.1 hp.2

private lemma continuousOn_laplace2DGradNorm_kernel (r : ℝ) (hr : r < 1) :
    ContinuousOn (fun p : Euclid 2 × Euclid 2 ↦ (2 * Real.pi * ‖p.2 - p.1‖)⁻¹)
      (Metric.closedBall (0 : Euclid 2) r ×ˢ Metric.sphere (0 : Euclid 2) 1) :=
  ContinuousOn.inv₀
    (continuousOn_const.mul (continuous_snd.sub continuous_fst).norm.continuousOn)
    fun _p hp ↦ mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (norm_sub_ne_zero_of_ball_sphere hr hp.1 hp.2)

/-- Boundary trace `Φ_x(y) = -(2π)⁻¹ log ‖y - x‖` in `L²(∂B(0, 1), σ_∂)` of the 2D Laplace
fundamental solution for `x ∈ unitDisk` (extended by `0` outside `unitDisk`). -/
def laplace2DFundSol (x : Euclid 2) : BoundaryL2 unitDisk :=
  kernelToBoundaryL2 (fun x y ↦ -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖)
    continuousOn_laplace2DFundSol_kernel x

/-- Almost-everywhere formula `laplace2DFundSol x y = -(2π)⁻¹ log ‖y - x‖` on `∂B(0, 1)` for
`x ∈ unitDisk`. -/
theorem coeFn_laplace2DFundSol {x : Euclid 2} (hx : x ∈ (unitDisk : Set (Euclid 2))) :
    (laplace2DFundSol x : Euclid 2 → ℝ) =ᵐ[SurfaceMeasure unitDisk]
      fun y ↦ -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖ := by
  have hx1 : ‖x‖ < 1 := by simpa [unitDisk_coe, Metric.mem_ball, dist_zero_right] using hx
  simp only [laplace2DFundSol, kernelToBoundaryL2, hx1, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- Boundary trace `|∇Φ_x(y)| = (2π ‖y - x‖)⁻¹` in `L²(∂B(0, 1), σ_∂)` of the gradient norm of the
2D Laplace fundamental solution for `x ∈ unitDisk` (extended by `0` outside `unitDisk`). -/
def laplace2DGradNorm (x : Euclid 2) : BoundaryL2 unitDisk :=
  kernelToBoundaryL2 (fun x y ↦ (2 * Real.pi * ‖y - x‖)⁻¹)
    continuousOn_laplace2DGradNorm_kernel x

/-- Almost-everywhere formula `laplace2DGradNorm x y = (2π ‖y - x‖)⁻¹` on `∂B(0, 1)` for
`x ∈ unitDisk`. -/
theorem coeFn_laplace2DGradNorm {x : Euclid 2} (hx : x ∈ (unitDisk : Set (Euclid 2))) :
    (laplace2DGradNorm x : Euclid 2 → ℝ) =ᵐ[SurfaceMeasure unitDisk]
      fun y ↦ (2 * Real.pi * ‖y - x‖)⁻¹ := by
  have hx1 : ‖x‖ < 1 := by simpa [unitDisk_coe, Metric.mem_ball, dist_zero_right] using hx
  simp only [laplace2DGradNorm, kernelToBoundaryL2, hx1, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- Measurability of
`x ↦ ‖hrFundSolCombo unitDisk ΓD hΓD αd αn laplace2DFundSol laplace2DGradNorm x‖`
across all of `ℝ²`. -/
theorem measurable_norm_hrFundSolCombo_laplace2D (ΓD : Set (Euclid 2)) (hΓD : MeasurableSet ΓD)
    (αd αn : ℝ) :
    Measurable (fun x ↦
      ‖hrFundSolCombo unitDisk ΓD hΓD αd αn laplace2DFundSol laplace2DGradNorm x‖) := by
  refine measurable_of_continuousOn_isOpen_zero_compl unitDisk.isOpen ?_ ?_
  · have hc1 : ContinuousOn laplace2DFundSol (unitDisk : Set (Euclid 2)) :=
      continuousOn_kernelToBoundaryL2 _ continuousOn_laplace2DFundSol_kernel
    have hc2 : ContinuousOn laplace2DGradNorm (unitDisk : Set (Euclid 2)) :=
      continuousOn_kernelToBoundaryL2 _ continuousOn_laplace2DGradNorm_kernel
    let w1 := hrWeightMul unitDisk ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn))
    let w2 := hrWeightMul unitDisk ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn))
    have hsum : ContinuousOn (fun x ↦ w1 (laplace2DFundSol x) + w2 (laplace2DGradNorm x))
        (unitDisk : Set (Euclid 2)) :=
      (w1.continuous.comp_continuousOn hc1).add (w2.continuous.comp_continuousOn hc2)
    exact hsum.norm.congr fun x _ ↦ congrArg norm (hrFundSolCombo_apply _ _ _ _ _ _ _ x)
  · intro x hx
    have hx1 : ¬ ‖x‖ < 1 := by simpa [unitDisk_coe, Metric.mem_ball, dist_zero_right] using hx
    have h1 : laplace2DFundSol x = 0 := by simp [laplace2DFundSol, kernelToBoundaryL2, hx1]
    have h2 : laplace2DGradNorm x = 0 := by simp [laplace2DGradNorm, kernelToBoundaryL2, hx1]
    rw [hrFundSolCombo_apply, h1, h2, map_zero, map_zero, add_zero, norm_zero]

private def rot90Fun (y : Euclid 2) : Euclid 2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -y 1 else y 0)

private lemma rot90Fun_norm (y : Euclid 2) : ‖rot90Fun y‖ = ‖y‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖-y 1‖ ^ 2 + ‖y 0‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2
  rw [norm_neg]
  ring

private def rot90Euclid2 : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2 where
  toFun := rot90Fun
  map_add' y z := by
    ext i
    fin_cases i
    · simp [rot90Fun]; ring
    · simp [rot90Fun]
  map_smul' c y := by ext i; fin_cases i <;> simp [rot90Fun]
  invFun y := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 1 else -y 0)
  left_inv y := by ext i; fin_cases i <;> simp [rot90Fun]
  right_inv y := by ext i; fin_cases i <;> simp [rot90Fun]
  norm_map' := rot90Fun_norm

private lemma measurePreserving_surfaceMeasure_unitDisk (e : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2) :
    MeasurePreserving e
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)))
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) := by
  have hemp : MeasurePreserving e μHE[1] μHE[1] :=
    e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 1
  have hpre : e ⁻¹' Metric.sphere (0 : Euclid 2) 1 = Metric.sphere (0 : Euclid 2) 1 := by
    ext y
    simp only [mem_preimage, Metric.mem_sphere, dist_zero_right, e.norm_map]
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_unitDisk]
  have h1 := hemp.restrict_preimage (s := Metric.sphere (0 : Euclid 2) 1)
    Metric.isClosed_sphere.measurableSet
  rwa [hpre] at h1

private lemma unitDisk_cap_surfaceMeasure_ge (x : Euclid 2)
    (hx : x ∈ (unitDisk : Set (Euclid 2))) :
    SurfaceMeasure unitDisk Set.univ ≤
      4 * SurfaceMeasure unitDisk {z : Euclid 2 | ‖z - x‖ ≤ 1} := by
  have hx1 : ‖x‖ < 1 := by simpa [unitDisk_coe, Metric.mem_ball, dist_zero_right] using hx
  let A : Set (Euclid 2) := {z : Euclid 2 | ‖z - x‖ ≤ 1}
  have hAm : MeasurableSet A :=
    measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  let g0 : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2 := LinearIsometryEquiv.refl ℝ (Euclid 2)
  let g1 : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2 := LinearIsometryEquiv.neg ℝ
  let g2 : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2 := rot90Euclid2
  let g3 : Euclid 2 ≃ₗᵢ[ℝ] Euclid 2 := rot90Euclid2.trans (LinearIsometryEquiv.neg ℝ)
  have hcov : Metric.sphere (0 : Euclid 2) 1 ⊆
      (g0 ⁻¹' A) ∪ (g1 ⁻¹' A) ∪ (g2 ⁻¹' A) ∪ (g3 ⁻¹' A) := by
    intro y hy
    have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    have hnorm_le : ∀ z : Euclid 2, ‖z‖ = 1 → ‖x‖ ^ 2 ≤ 2 * ⟪z, x⟫_ℝ → ‖z - x‖ ≤ 1 := by
      intro z hz hzx
      have hsq : ‖z - x‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sub_sq_real, hz]
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    by_contra hnot
    simp only [mem_union, mem_preimage, not_or] at hnot
    obtain ⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩ := hnot
    have hi0 : 2 * ⟪y, x⟫_ℝ < ‖x‖ ^ 2 := by
      by_contra! hge; exact hn0 (hnorm_le y hy1 hge)
    have hi1 : 2 * ⟪-y, x⟫_ℝ < ‖x‖ ^ 2 := by
      by_contra! hge; exact hn1 (hnorm_le (-y) (by rw [norm_neg, hy1]) hge)
    have hi2 : 2 * ⟪g2 y, x⟫_ℝ < ‖x‖ ^ 2 := by
      by_contra! hge; exact hn2 (hnorm_le (g2 y) (by rw [g2.norm_map, hy1]) hge)
    have hi3 : 2 * ⟪-g2 y, x⟫_ℝ < ‖x‖ ^ 2 := by
      by_contra! hge; exact hn3 (hnorm_le (-g2 y) (by rw [norm_neg, g2.norm_map, hy1]) hge)
    rw [inner_neg_left] at hi1 hi3
    have habs1 : |2 * ⟪y, x⟫_ℝ| < ‖x‖ ^ 2 := abs_lt.mpr ⟨by linarith, hi0⟩
    have habs2 : |2 * ⟪g2 y, x⟫_ℝ| < ‖x‖ ^ 2 := abs_lt.mpr ⟨by linarith, hi2⟩
    have hsq1 : (2 * ⟪y, x⟫_ℝ) ^ 2 < (‖x‖ ^ 2) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (sq_nonneg ‖x‖)])
    have hsq2 : (2 * ⟪g2 y, x⟫_ℝ) ^ 2 < (‖x‖ ^ 2) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (sq_nonneg ‖x‖)])
    have hpyth : ⟪y, x⟫_ℝ ^ 2 + ⟪g2 y, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      have hy_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hy1
        rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, one_pow] at h
      have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      have hg2_0 : (g2 y) 0 = -y 1 := rfl
      have hg2_1 : (g2 y) 1 = y 0 := rfl
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        hg2_0, hg2_1, hx_sq]
      simp only [RCLike.inner_apply, conj_trivial]
      calc (x 0 * y 0 + x 1 * y 1) ^ 2 + (x 0 * -y 1 + x 1 * y 0) ^ 2
          = (y 0 ^ 2 + y 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hy_sq, one_mul]
    have hlt_sum : 4 * (⟪y, x⟫_ℝ ^ 2 + ⟪g2 y, x⟫_ℝ ^ 2) < 2 * (‖x‖ ^ 2) ^ 2 := by
      linarith [hsq1, hsq2]
    rw [hpyth] at hlt_sum
    have hx2_lt1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg ⟪y, x⟫_ℝ, sq_nonneg ⟪g2 y, x⟫_ℝ]
  let μ := TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))
  have huniv_eq : μ Set.univ = μ (Metric.sphere (0 : Euclid 2) 1) := by
    dsimp [μ]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ,
      TauCeti.PDE.euclideanSurfaceMeasure_apply _ Metric.isClosed_sphere.measurableSet,
      frontier_unitDisk, inter_self]
  have hm0 : μ (g0 ⁻¹' A) = μ A :=
    (measurePreserving_surfaceMeasure_unitDisk g0).measure_preimage hAm.nullMeasurableSet
  have hm1 : μ (g1 ⁻¹' A) = μ A :=
    (measurePreserving_surfaceMeasure_unitDisk g1).measure_preimage hAm.nullMeasurableSet
  have hm2 : μ (g2 ⁻¹' A) = μ A :=
    (measurePreserving_surfaceMeasure_unitDisk g2).measure_preimage hAm.nullMeasurableSet
  have hm3 : μ (g3 ⁻¹' A) = μ A :=
    (measurePreserving_surfaceMeasure_unitDisk g3).measure_preimage hAm.nullMeasurableSet
  change μ Set.univ ≤ 4 * μ A
  calc μ Set.univ
      = μ (Metric.sphere (0 : Euclid 2) 1) := huniv_eq
    _ ≤ μ ((g0 ⁻¹' A) ∪ (g1 ⁻¹' A) ∪ (g2 ⁻¹' A) ∪ (g3 ⁻¹' A)) := measure_mono hcov
    _ ≤ μ (g0 ⁻¹' A) + μ (g1 ⁻¹' A) + μ (g2 ⁻¹' A) + μ (g3 ⁻¹' A) :=
        (measure_union_le _ _).trans <| add_le_add_left
          ((measure_union_le _ _).trans <| add_le_add_left (measure_union_le _ _) _) _
    _ = 4 * μ A := by rw [hm0, hm1, hm2, hm3]; ring

/-- Nonemptiness of the interior margin `interiorMarginSet unitDisk ε` for every `ε ≤ 1` (`0` lies
at distance `1` from `∂B(0, 1)`). -/
theorem unitDisk_zero_mem_interiorMarginSet {ε : ℝ} (hε : ε ≤ 1) :
    (0 : Euclid 2) ∈ interiorMarginSet unitDisk ε := by
  rw [mem_interiorMarginSet_iff, unitDisk_coe, frontier_ball (0 : Euclid 2) one_ne_zero]
  refine ⟨by simp, ?_⟩
  have hne : (Metric.sphere (0 : Euclid 2) 1).Nonempty :=
    ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0), by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp⟩
  refine hε.trans ((Metric.le_infDist hne).mpr fun y hy ↦ ?_)
  simpa [Metric.mem_sphere, dist_zero_left] using hy.ge

/-- Explicit positive lower-bound constant for `hrFundSolCombo` with the 2D Laplace fundamental
solution on `unitDisk`. -/
def unitDiskLaplace2DLowerBound (αd αn : ℝ) : ℝ :=
  min ((1 + αd)⁻¹) ((1 + αn)⁻¹) * (2 * Real.pi)⁻¹ *
    Real.sqrt ((SurfaceMeasure unitDisk Set.univ).toReal / 4)

/-- Definitional unfolding of `unitDiskLaplace2DLowerBound`. -/
theorem unitDiskLaplace2DLowerBound_def (αd αn : ℝ) :
    unitDiskLaplace2DLowerBound αd αn =
      min ((1 + αd)⁻¹) ((1 + αn)⁻¹) * (2 * Real.pi)⁻¹ *
        Real.sqrt ((SurfaceMeasure unitDisk Set.univ).toReal / 4) := by rfl

/-- Strict positivity of `unitDiskLaplace2DLowerBound αd αn` for `0 < αd` and `0 < αn`. -/
theorem unitDiskLaplace2DLowerBound_pos {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) :
    0 < unitDiskLaplace2DLowerBound αd αn := by
  rw [unitDiskLaplace2DLowerBound_def]
  have hcα : 0 < min ((1 + αd)⁻¹) ((1 + αn)⁻¹) * (2 * Real.pi)⁻¹ :=
    mul_pos (lt_min (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
      (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
  have hSpos : 0 < (SurfaceMeasure unitDisk Set.univ).toReal :=
    ENNReal.toReal_pos unitDisk_surfaceMeasure_pos.ne' unitDisk_surfaceMeasure_lt_top.ne
  exact mul_pos hcα (Real.sqrt_pos.mpr (by positivity))

/-- Uniform lower bound on `‖hrFundSolCombo ... laplace2DFundSol laplace2DGradNorm x‖` over
`x ∈ interiorMarginSet unitDisk ε` (`0 < ε`, `0 < αd`, `0 < αn`), discharging the lower-bound
hypothesis of `hrDiagonalWeight` (`eqn16`) on a genuine 2D fundamental solution. -/
theorem unitDisk_hrFundSolCombo_laplace2D_lower_bound (ΓD : Set (Euclid 2))
    (hΓD : MeasurableSet ΓD) {αd αn ε : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (hε : 0 < ε)
    {x : Euclid 2} (hx : x ∈ interiorMarginSet unitDisk ε) :
    unitDiskLaplace2DLowerBound αd αn ≤
      ‖hrFundSolCombo unitDisk ΓD hΓD αd αn laplace2DFundSol laplace2DGradNorm x‖ := by
  let cα := min ((1 + αd)⁻¹) ((1 + αn)⁻¹) * (2 * Real.pi)⁻¹
  have hcα : 0 < cα :=
    mul_pos (lt_min (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
      (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
  have hcLow : 0 < unitDiskLaplace2DLowerBound αd αn :=
    unitDiskLaplace2DLowerBound_pos hαd hαn
  have hxU : x ∈ (unitDisk : Set (Euclid 2)) :=
    ((mem_interiorMarginSet_iff unitDisk ε x).mp hx).1
  let A : Set (Euclid 2) := {y : Euclid 2 | ‖y - x‖ ≤ 1}
  have hAm : MeasurableSet A :=
    measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  let F := hrFundSolCombo unitDisk ΓD hΓD αd αn laplace2DFundSol laplace2DGradNorm x
  have hF_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)),
      y ∈ A → cα ≤ ‖F y‖ := by
    have hfr : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)),
        y ∈ frontier (unitDisk : Set (Euclid 2)) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [hfr,
      Lp.coeFn_add
        (hrWeightMul unitDisk ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn)) (laplace2DFundSol x))
        (hrWeightMul unitDisk ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn)) (laplace2DGradNorm x)),
      coeFn_hrWeightMul unitDisk ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn)) (laplace2DFundSol x),
      coeFn_hrWeightMul unitDisk ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn)) (laplace2DGradNorm x),
      coeFn_laplace2DFundSol hxU, coeFn_laplace2DGradNorm hxU] with
      y hyfr hadd hw1 hw2 hΦ hG hyA
    have hdist_ge : ε ≤ ‖y - x‖ := by
      have hd := le_dist_frontier_of_mem_interiorMarginSet hx hyfr
      rwa [dist_comm, dist_eq_norm] at hd
    have hpos_yx : 0 < ‖y - x‖ := hε.trans_le hdist_ge
    have hle1 : ‖y - x‖ ≤ 1 := hyA
    have hΦ_nonneg : 0 ≤ -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖ := by
      have hlog : Real.log ‖y - x‖ ≤ 0 := Real.log_nonpos hpos_yx.le hle1
      have hpi_inv : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le
      nlinarith
    have hG_ge : (2 * Real.pi)⁻¹ ≤ (2 * Real.pi * ‖y - x‖)⁻¹ := by
      refine inv_anti₀ (mul_pos (mul_pos two_pos Real.pi_pos) hpos_yx) ?_
      nlinarith [Real.pi_pos]
    let coef1 := ΓD.indicator (fun _ ↦ αd / (1 + αd)) y +
      ΓDᶜ.indicator (fun _ ↦ αn / (1 + αn)) y
    let coef2 := ΓD.indicator (fun _ ↦ 1 / (1 + αd)) y +
      ΓDᶜ.indicator (fun _ ↦ 1 / (1 + αn)) y
    have hw1_nonneg : 0 ≤ coef1 := by
      dsimp [coef1]
      by_cases hyΓ : y ∈ ΓD
      · rw [indicator_of_mem hyΓ, indicator_of_notMem (notMem_compl_iff.mpr hyΓ), add_zero]
        positivity
      · rw [indicator_of_notMem hyΓ, indicator_of_mem (mem_compl hyΓ), zero_add]
        positivity
    have hw2_ge : min ((1 + αd)⁻¹) ((1 + αn)⁻¹) ≤ coef2 := by
      dsimp [coef2]
      by_cases hyΓ : y ∈ ΓD
      · rw [indicator_of_mem hyΓ, indicator_of_notMem (notMem_compl_iff.mpr hyΓ), add_zero,
          one_div]
        exact min_le_left _ _
      · rw [indicator_of_notMem hyΓ, indicator_of_mem (mem_compl hyΓ), zero_add, one_div]
        exact min_le_right _ _
    have hFy : cα ≤ F y := by
      change cα ≤ (hrFundSolCombo unitDisk ΓD hΓD αd αn laplace2DFundSol laplace2DGradNorm x) y
      rw [hrFundSolCombo_apply, hadd, Pi.add_apply, hw1, hw2, hΦ, hG]
      have h1 : 0 ≤ coef1 * (-(2 * Real.pi)⁻¹ * Real.log ‖y - x‖) :=
        mul_nonneg hw1_nonneg hΦ_nonneg
      have h2 : cα ≤ coef2 * (2 * Real.pi * ‖y - x‖)⁻¹ :=
        mul_le_mul hw2_ge hG_ge (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
          (le_trans (by positivity) hw2_ge)
      linarith
    exact hFy.trans (le_abs_self (F y) |>.trans_eq (Real.norm_eq_abs _).symm)
  have hintF : Integrable (fun y ↦ ‖F y‖ ^ 2)
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have _inst : IsFiniteMeasure
      (TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2))) :=
    ⟨unitDisk_surfaceMeasure_lt_top⟩
  have hsq_bound : (unitDiskLaplace2DLowerBound αd αn) ^ 2 ≤ ‖F‖ ^ 2 := by
    have hcap_enn := unitDisk_cap_surfaceMeasure_ge x hxU
    have hcap_real : (SurfaceMeasure unitDisk Set.univ).toReal / 4 ≤
        (SurfaceMeasure unitDisk A).toReal := by
      have h4 : (SurfaceMeasure unitDisk Set.univ).toReal ≤
          4 * (SurfaceMeasure unitDisk A).toReal := by
        have hfin : 4 * SurfaceMeasure unitDisk A ≠ ⊤ :=
          ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
        simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hcap_enn
      linarith
    calc (unitDiskLaplace2DLowerBound αd αn) ^ 2
        = cα ^ 2 * ((SurfaceMeasure unitDisk Set.univ).toReal / 4) := by
          rw [unitDiskLaplace2DLowerBound_def, mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ cα ^ 2 * (SurfaceMeasure unitDisk A).toReal :=
          mul_le_mul_of_nonneg_left hcap_real (sq_nonneg _)
      _ = ∫ _ in A, cα ^ 2 ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ y in A, ‖F y‖ ^ 2 ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)) := by
          refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _))
            hintF.integrableOn ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' hAm]
          filter_upwards [hF_ae] with y hy hyA
          exact (sq_le_sq₀ hcα.le (norm_nonneg _)).mpr (hy hyA)
      _ ≤ ∫ y, ‖F y‖ ^ 2 ∂TauCeti.PDE.euclideanSurfaceMeasure (unitDisk : Set (Euclid 2)) :=
          setIntegral_le_integral hintF (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = ‖F‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq F
  exact (sq_le_sq₀ hcLow.le (norm_nonneg F)).mp hsq_bound

/-- Concrete instantiation of `hrDiagonalWeight` (`eqn16`) on `unitDisk` using the genuine 2D
Laplace fundamental solution `laplace2DFundSol` and `laplace2DGradNorm`. -/
def unitDisk_laplace2D_hrDiagonalWeight (ΓD : Set (Euclid 2)) (hΓD : MeasurableSet ΓD)
    {αd αn ε : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) (hε : 0 < ε) (cD : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    LinftySpace unitDisk :=
  hrDiagonalWeight (d := 2) unitDisk ΓD hΓD αd αn ε cD γ laplace2DFundSol laplace2DGradNorm
    (measurable_norm_hrFundSolCombo_laplace2D ΓD hΓD αd αn)
    (cLow := unitDiskLaplace2DLowerBound αd αn) hγ
    (unitDiskLaplace2DLowerBound_pos hαd hαn)
    (fun _ hx ↦ unitDisk_hrFundSolCombo_laplace2D_lower_bound ΓD hΓD hαd hαn hε hx)

end Laplace2DDiagonalWeight

/-! ### Section 3: Nonvanishing DOT Potential HR-DtN Gramian Witness on `unitDisk` -/

section UnitDiskDOTGramianWitness

private lemma unitDisk_traceOp_constW1p_one_ne_zero :
    traceOp zero_lt_two unitDisk_isBoundedLipschitzDomain
      (TauCeti.PDE.constW1p unitDisk_volume_lt_top 1) ≠ 0 := by
  set y : H1Space unitDisk := TauCeti.PDE.constW1p unitDisk_volume_lt_top 1
  intro h0
  have hae0 : (traceOp zero_lt_two unitDisk_isBoundedLipschitzDomain y : Euclid 2 → ℝ) =ᵐ[
      SurfaceMeasure unitDisk] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℝ 2 (SurfaceMeasure unitDisk)
  have hae1 : (traceOp zero_lt_two unitDisk_isBoundedLipschitzDomain y : Euclid 2 → ℝ) =ᵐ[
      SurfaceMeasure unitDisk] fun _ ↦ (1 : ℝ) :=
    TauCeti.PDE.frontierTraceEuclidL_constW1p_ae zero_lt_two unitDisk_isBoundedLipschitzDomain
      unitDisk_volume_lt_top 1
  have _inst : (ae (SurfaceMeasure unitDisk)).NeBot :=
    ae_neBot.mpr (by intro hm; exact unitDisk_surfaceMeasure_pos.ne' (by simp [hm]))
  have hconst : ∀ᵐ _z ∂SurfaceMeasure unitDisk, (0 : ℝ) = 1 := by
    filter_upwards [hae0, hae1] with z hz0 hz1
    exact hz0.symm.trans hz1
  exact zero_ne_one hconst.exists.choose_spec

private lemma hrGramian_pos_of_eq {d : ℕ} (hd : 0 < d) {Ω : Opens (Euclid d)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (Euclid d)))
    (ΓD : Set (Euclid d)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn)
    {𝒜 : H1Space Ω →L[ℝ] StrongDual ℝ (H1Space Ω)} (hA : IsCoercive 𝒜)
    (Bτ_y : LinftySpace Ω →L[ℝ] StrongDual ℝ (H1Space Ω))
    (u : LinftySpace Ω) {y : H1Space Ω} (hy : ∀ v, 𝒜 y v = Bτ_y u v)
    (htr : traceOp hd hΩ y ≠ 0) :
    0 < hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u u ∧
      hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u ≠ 0 := by
  have hsol : hA.solutionOfFunctional (Bτ_y u) = y :=
    (hA.eq_solutionOfFunctional hy).symm
  have hfwd : forwardOp hd hΩ hA Bτ_y u = traceOp hd hΩ y :=
    (forwardOp_apply hd hΩ hA Bτ_y u).trans (congrArg (traceOp hd hΩ) hsol)
  have hp_ne : hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (forwardOp hd hΩ hA Bτ_y u) ≠ 0 := by
    intro hp0
    have hp0' : hrdtnMap hd hΩ ΓD hΓD hαd hαn hA (traceOp hd hΩ y) = 0 :=
      (congrArg (hrdtnMap hd hΩ ΓD hΓD hαd hαn hA) hfwd.symm).trans hp0
    exact htr (hrdtnMap_injective hd hΩ ΓD hΓD hαd hαn hA (hp0'.trans (map_zero _).symm))
  have hpos : 0 < hrGramian hd hΩ ΓD hΓD hαd hαn hA Bτ_y u u :=
    lt_of_lt_of_eq (sq_pos_of_pos (norm_pos_iff.mpr hp_ne))
      (hrGramian_self_eq_norm_sq hd hΩ ΓD hΓD hαd hαn hA Bτ_y u).symm
  refine ⟨hpos, fun hzero ↦ hpos.ne' ?_⟩
  exact (congrArg (fun φ : StrongDual ℝ (LinftySpace Ω) ↦ φ u) hzero).trans (zero_apply u)

/-- On `unitDisk` with DOT background `c₀ = p₀ = 1`, potential perturbation `u_p = 1 ∈ [0, 19]`,
constant state `y ≡ 1`, and source `f = domainSourceFunctional (2 y)`, the background operator
`dotBackgroundOp unitDisk 1 1` is coercive, `y` solves the DOT forward equation, and for every
coercivity witness `hA` the HR-DtN Gramian functional `𝒢_D[u_p] u_p` satisfies
`0 < ⟨𝒢_D[u_p] u_p, u_p⟩` and `𝒢_D[u_p] u_p ≠ 0`. -/
theorem unitDisk_dotPotential_hrGramian_ne_zero (ΓD : Set (Euclid 2)) (hΓD : MeasurableSet ΓD)
    {αd αn : ℝ} (hαd : 0 < αd) (hαn : 0 < αn) :
    let up : LinftySpace unitDisk := 1
    let y : H1Space unitDisk := TauCeti.PDE.constW1p unitDisk_volume_lt_top 1
    let f : StrongDual ℝ (H1Space unitDisk) :=
      domainSourceFunctional ((2 : ℝ) • TauCeti.W1p.value y)
    IsCoercive (dotBackgroundOp unitDisk 1 1) ∧
      up ∈ admissibleSet unitDisk 0 19 ∧
      IsForwardSolution (fun _ ↦ dotBackgroundOp unitDisk 1 1)
        (fun w ↦ dotPotentialTransposeOp unitDisk w) f up y ∧
      ∀ hA : IsCoercive (dotBackgroundOp unitDisk 1 1),
        0 < hrGramian zero_lt_two unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA
          (dotPotentialTransposeOp unitDisk y) up up ∧
        hrGramian zero_lt_two unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA
          (dotPotentialTransposeOp unitDisk y) up ≠ 0 := by
  intro up y f
  have hup_mem : up ∈ admissibleSet unitDisk 0 19 := by
    rw [mem_admissibleSet_iff_ae]
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure unitDisk)] with x h1
    rw [h1, Pi.one_apply]
    norm_num
  have hgrad0 : TauCeti.W1p.gradient y = 0 :=
    TauCeti.PDE.gradient_constW1p unitDisk_volume_lt_top 1
  have hbg_eq : ∀ v : H1Space unitDisk,
      dotBackgroundOp unitDisk 1 1 y v = ⟪TauCeti.W1p.value y, TauCeti.W1p.value v⟫_ℝ := by
    intro v
    rw [dotBackgroundOp_apply, hgrad0, inner_zero_left, mul_zero, zero_add, one_mul]
  have hpot_eq : ∀ v : H1Space unitDisk,
      dotPotentialTransposeOp unitDisk y up v =
        ⟪TauCeti.W1p.value y, TauCeti.W1p.value v⟫_ℝ := by
    intro v
    rw [dotPotentialTransposeOp_apply, dotPotentialOp_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure unitDisk)] with x h1
    rw [h1, Pi.one_apply, one_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  have hsol : IsForwardSolution (fun _ ↦ dotBackgroundOp unitDisk 1 1)
      (fun w ↦ dotPotentialTransposeOp unitDisk w) f up y := by
    rw [isForwardSolution_iff_forall]
    intro v
    rw [hbg_eq v, hpot_eq v]
    change _ = domainSourceFunctional ((2 : ℝ) • TauCeti.W1p.value y) v
    rw [domainSourceFunctional_apply, real_inner_smul_left]
    ring
  refine ⟨isCoercive_dotBackgroundOp unitDisk one_pos one_pos, hup_mem, hsol, fun hA ↦ ?_⟩
  exact hrGramian_pos_of_eq zero_lt_two unitDisk_isBoundedLipschitzDomain ΓD hΓD hαd hαn hA
    (dotPotentialTransposeOp unitDisk y) up (fun v ↦ (hbg_eq v).trans (hpot_eq v).symm)
    unitDisk_traceOp_constW1p_one_ne_zero

end UnitDiskDOTGramianWitness

end Papers.arxiv_2511_08171
