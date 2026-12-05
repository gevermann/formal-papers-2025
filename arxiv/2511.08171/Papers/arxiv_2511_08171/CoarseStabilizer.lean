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

public import Papers.arxiv_2511_08171.HRDtN
public import TauCeti.MeasureTheory.Function.Lp.Duality

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Coarse-Partition Stabilizer, Initial Resolver, and Heterogeneous Diagonal Weight

Formalizes the coarse-partition stabilizer `𝒮`, the initial diagonal-stabilized resolver `ℛ⁰`,
their local-neighborhood integral representations over `Q_x`, and the heterogeneous diagonal weight
`D(x)` on interior margin subdomains `Ω^ε` from Section 4.3 of Jin, Wang, and Zou
(`arXiv:2511.08171v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.08171».UpdateScheme`, `Papers.«arxiv-2511.08171».CoarsePartition`:
  quasi-Newton update selector and measurable finite coarse domain partitions, together with
  `CoarsePartition.localCell` and `CoarsePartition.localCellVol`.
* `Papers.«arxiv-2511.08171».linftyToL1`, `Papers.«arxiv-2511.08171».l1ToDual`,
  `Papers.«arxiv-2511.08171».linftyToDual`, `Papers.«arxiv-2511.08171».diagSqrt`,
  `Papers.«arxiv-2511.08171».linftyMulL1`, `Papers.«arxiv-2511.08171».diagonalScalingConst`:
  `L^∞`–`L¹`–`(L^∞)'` embeddings, nonnegative diagonal square root, and diagonal scaling constant.
* `Papers.«arxiv-2511.08171».stabilizer`, `Papers.«arxiv-2511.08171».initialResolver`,
  `Papers.«arxiv-2511.08171».coeFn_stabilizer_l1_eq_localCell`,
  `Papers.«arxiv-2511.08171».coeFn_initialResolver_l1_eq_localCell`: coarse stabilizer and initial
  resolver, symmetry, positive semidefiniteness, idempotence, operator-norm bounds, and local-cell
  integral representations on `L¹(Ω)`.
* `Papers.«arxiv-2511.08171».interiorMarginSet`, `Papers.«arxiv-2511.08171».hrFundSolCombo`,
  `Papers.«arxiv-2511.08171».hrDiagonalWeight`: interior boundary-margin set `Ω^ε`, heterogeneously
  weighted fundamental-solution boundary trace combination, and bounded diagonal weight `D ∈ L^∞`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.08171v1`) Section 4.3
(`subsec:sroc`, equations `eqn16`, `eqn18`, and `eqn20`). See `UnitDiskPartitions` for the
counterexample and sharp repair for the unscaled `L^∞` bound in `eqn20`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_08171

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Coarse Partitions, Duality Embeddings, and Diagonal Square Root -/

section CoarsePartitionAndDuality

/-- Low-rank quasi-Newton update scheme for the stabilization-correction resolver:
Davidon--Fletcher--Powell (`dfp`) or Broyden--Fletcher--Goldfarb (`bfg`). -/
inductive UpdateScheme
  | dfp
  | bfg
  deriving DecidableEq, Repr

/-- Finite measurable partition of an open domain `Ω ⊆ ℝ^d` into pairwise disjoint positive-finite
volume cells covering `Ω` almost everywhere. -/
structure CoarsePartition {d : ℕ} (Ω : Opens (Euclid d)) where
  /-- Number of cells in the coarse partition. -/
  numCells : ℕ
  /-- Positivity of the cell count. -/
  numCells_pos : 0 < numCells
  /-- Measurable partition cells indexed by `Fin numCells`. -/
  cells : Fin numCells → Set (Euclid d)
  /-- Measurability of each partition cell. -/
  measurableSet_cells : ∀ j, MeasurableSet (cells j)
  /-- Containment of each cell inside `Ω`. -/
  cells_subset : ∀ j, cells j ⊆ (Ω : Set (Euclid d))
  /-- Pairwise disjointness of distinct cells. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint cells)
  /-- Almost-everywhere covering of `Ω` by the partition cells. -/
  ae_mem_union : ∀ᵐ x ∂VolMeasure Ω, ∃ j, x ∈ cells j
  /-- Strictly positive volume of every cell. -/
  vol_pos : ∀ j, 0 < VolMeasure Ω (cells j)
  /-- Finite volume of every cell. -/
  vol_lt_top : ∀ j, VolMeasure Ω (cells j) < ⊤

variable {d : ℕ} {Ω : Opens (Euclid d)}

/-- Characteristic `L^∞(Ω)` indicator of the `j`-th cell of a coarse partition `P`. -/
def CoarsePartition.cellInd (P : CoarsePartition Ω) (j : Fin P.numCells) : LinftySpace Ω :=
  TauCeti.linftyIndicator (VolMeasure Ω) (P.cells j) (P.measurableSet_cells j)

/-- Definitional unfolding of `CoarsePartition.cellInd`. -/
theorem CoarsePartition.cellInd_def (P : CoarsePartition Ω) (j : Fin P.numCells) :
    P.cellInd j = TauCeti.linftyIndicator (VolMeasure Ω) (P.cells j) (P.measurableSet_cells j) := by
  rfl

/-- Real volume `|E_j|` of the `j`-th cell of a coarse partition `P`. -/
def CoarsePartition.cellVol (P : CoarsePartition Ω) (j : Fin P.numCells) : ℝ :=
  (VolMeasure Ω (P.cells j)).toReal

/-- Definitional unfolding of `CoarsePartition.cellVol`. -/
theorem CoarsePartition.cellVol_def (P : CoarsePartition Ω) (j : Fin P.numCells) :
    P.cellVol j = (VolMeasure Ω (P.cells j)).toReal := by rfl

/-- Each partition cell has strictly positive real volume. -/
theorem CoarsePartition.cellVol_pos (P : CoarsePartition Ω) (j : Fin P.numCells) :
    0 < P.cellVol j :=
  ENNReal.toReal_pos (P.vol_pos j).ne' (P.vol_lt_top j).ne

/-- Minimum cell volume `h = min_j |E_j|` of a coarse partition `P`. -/
def CoarsePartition.meshFloor (P : CoarsePartition Ω) : ℝ :=
  Finset.univ.inf' ⟨⟨0, P.numCells_pos⟩, Finset.mem_univ _⟩ P.cellVol

/-- Definitional unfolding of `CoarsePartition.meshFloor`. -/
theorem CoarsePartition.meshFloor_def (P : CoarsePartition Ω) :
    P.meshFloor = Finset.univ.inf' ⟨⟨0, P.numCells_pos⟩, Finset.mem_univ _⟩ P.cellVol := by rfl

/-- The minimum cell volume `h` is strictly positive. -/
theorem CoarsePartition.meshFloor_pos (P : CoarsePartition Ω) : 0 < P.meshFloor :=
  (Finset.lt_inf'_iff _).mpr fun j _ ↦ P.cellVol_pos j

/-- Every cell volume dominates `P.meshFloor`. -/
theorem CoarsePartition.meshFloor_le (P : CoarsePartition Ω) (j : Fin P.numCells) :
    P.meshFloor ≤ P.cellVol j :=
  Finset.inf'_le P.cellVol (Finset.mem_univ j)

/-- Local partition cell `Q_x = ⋃_{j : x ∈ E_j} E_j` containing `x` if one exists, and `∅`
otherwise. -/
def CoarsePartition.localCell (P : CoarsePartition Ω) (x : Euclid d) : Set (Euclid d) :=
  ⋃ (j : Fin P.numCells) (_ : x ∈ P.cells j), P.cells j

/-- Definitional unfolding of `CoarsePartition.localCell`. -/
theorem CoarsePartition.localCell_def (P : CoarsePartition Ω) (x : Euclid d) :
    P.localCell x = ⋃ (j : Fin P.numCells) (_ : x ∈ P.cells j), P.cells j := by rfl

/-- If `x ∈ P.cells j`, then `P.localCell x = P.cells j` by pairwise disjointness of cells. -/
theorem CoarsePartition.localCell_eq_of_mem (P : CoarsePartition Ω) {x : Euclid d}
    {j : Fin P.numCells} (hx : x ∈ P.cells j) :
    P.localCell x = P.cells j := by
  ext y
  simp only [CoarsePartition.localCell_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, hxi, hyi⟩ ↦ by
      by_cases hij : i = j
      · rwa [← hij]
      · exact False.elim (Set.disjoint_left.mp (P.pairwise_disjoint hij) hxi hx),
    fun hyj ↦ ⟨j, hx, hyj⟩⟩

/-- Real volume `|Q_x|` of the local partition cell `P.localCell x`. -/
def CoarsePartition.localCellVol (P : CoarsePartition Ω) (x : Euclid d) : ℝ :=
  (VolMeasure Ω (P.localCell x)).toReal

/-- Definitional unfolding of `CoarsePartition.localCellVol`. -/
theorem CoarsePartition.localCellVol_def (P : CoarsePartition Ω) (x : Euclid d) :
    P.localCellVol x = (VolMeasure Ω (P.localCell x)).toReal := by rfl

/-- If `x ∈ P.cells j`, then `P.localCellVol x = P.cellVol j`. -/
theorem CoarsePartition.localCellVol_eq_of_mem (P : CoarsePartition Ω) {x : Euclid d}
    {j : Fin P.numCells} (hx : x ∈ P.cells j) :
    P.localCellVol x = P.cellVol j := by
  rw [CoarsePartition.localCellVol_def, P.localCell_eq_of_mem hx, CoarsePartition.cellVol_def]

/-- Almost everywhere on `Ω`, `x` belongs to `P.localCell x ⊆ Ω` and `P.meshFloor ≤ |Q_x|`. -/
theorem CoarsePartition.ae_mem_localCell (P : CoarsePartition Ω) :
    ∀ᵐ x ∂VolMeasure Ω,
      x ∈ P.localCell x ∧ P.localCell x ⊆ (Ω : Set (Euclid d)) ∧
        P.meshFloor ≤ P.localCellVol x := by
  filter_upwards [P.ae_mem_union] with x ⟨j, hj⟩
  rw [P.localCell_eq_of_mem hj, P.localCellVol_eq_of_mem hj]
  exact ⟨hj, P.cells_subset j, P.meshFloor_le j⟩

private lemma norm_cellInd_le_one (P : CoarsePartition Ω) (j : Fin P.numCells) :
    ‖P.cellInd j‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)]
    with x hx
  rw [CoarsePartition.cellInd_def, hx]
  by_cases hmem : x ∈ P.cells j <;> simp [hmem]

private lemma sum_disjoint_indicator_eq {α : Type*} {n : ℕ} {s : Fin n → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint s)) (f : Fin n → α → ℝ)
    {x : α} {j : Fin n} (hj : x ∈ s j) :
    (∑ i : Fin n, (s i).indicator (f i) x) = f j x := by
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hj _
  · intro i _ hij
    exact indicator_of_notMem (Set.disjoint_left.mp (hdisj hij.symm) hj) _
  · simp

/-- Restricted Lebesgue volume of a measurable set `s` inside `Ω`. -/
theorem volMeasure_apply {d : ℕ} (Ω : Opens (Euclid d)) {s : Set (Euclid d)}
    (hs : MeasurableSet s) :
    VolMeasure Ω s = volume (s ∩ (Ω : Set (Euclid d))) :=
  Measure.restrict_apply hs

/-- Total mass of `VolMeasure Ω` equals the Lebesgue volume of `Ω`. -/
theorem volMeasure_univ {d : ℕ} (Ω : Opens (Euclid d)) :
    VolMeasure Ω Set.univ = volume (Ω : Set (Euclid d)) :=
  Measure.restrict_apply_univ (Ω : Set (Euclid d))

/-- A bounded-volume open domain induces a finite `VolMeasure Ω`. -/
theorem finiteMeasure_volMeasure (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    IsFiniteMeasure (VolMeasure Ω) :=
  ⟨by rw [volMeasure_univ]; exact hfin⟩

/-- On a nonempty finite-volume open domain `Ω`, `(VolMeasure Ω Set.univ).toReal` is strictly
positive. -/
theorem volMeasure_univ_toReal_pos (hne : (Ω : Set (Euclid d)).Nonempty)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    0 < (VolMeasure Ω Set.univ).toReal := by
  rw [volMeasure_univ]
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne

/-- Every `f ∈ L^∞(Ω)` lies in `L^p(Ω)` on a finite-volume domain `Ω`, for all `p : ℝ≥0∞`. -/
theorem memLp_linftySpace (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (f : LinftySpace Ω) (p : ℝ≥0∞) :
    MemLp (f : Euclid d → ℝ) p (VolMeasure Ω) := by
  have _inst : IsFiniteMeasure (VolMeasure Ω) := finiteMeasure_volMeasure hfin
  exact (Lp.memLp f).mono_exponent le_top

/-- Finite `eLpNorm` bound for any `f ∈ L^∞(Ω)` and any exponent `p : ℝ≥0∞` on a finite-volume
domain `Ω`. -/
theorem eLpNorm_lt_top_of_mem_linftySpace (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (f : LinftySpace Ω) (p : ℝ≥0∞) :
    eLpNorm (f : Euclid d → ℝ) p (VolMeasure Ω) < ⊤ :=
  (memLp_linftySpace hfin f p).eLpNorm_lt_top

/-- Continuous embedding `L^∞(Ω) →L[ℝ] L¹(Ω)` on a finite-volume domain `Ω`. -/
def linftyToL1 (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    LinftySpace Ω →L[ℝ] L1Space Ω :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_linftySpace hfin f 1).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_linftySpace hfin (f + g) 1).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_linftySpace hfin f 1).toLp f)
            ((memLp_linftySpace hfin g 1).toLp g),
          (memLp_linftySpace hfin f 1).coeFn_toLp,
          (memLp_linftySpace hfin g 1).coeFn_toLp] with x hfg hadd1 hadd2 hf hg
        rw [hfg, hadd1, hadd2, Pi.add_apply, Pi.add_apply, hf, hg]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_linftySpace hfin (c • f) 1).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_linftySpace hfin f 1).toLp f),
          (memLp_linftySpace hfin f 1).coeFn_toLp] with x hcf hsm1 hsm2 hf
        rw [hcf, hsm1, RingHom.id_apply, hsm2, Pi.smul_apply, Pi.smul_apply, hf] }
    (VolMeasure Ω Set.univ).toReal fun f ↦ by
      have _inst : IsFiniteMeasure (VolMeasure Ω) := finiteMeasure_volMeasure hfin
      change ‖(memLp_linftySpace hfin f 1).toLp f‖ ≤ _
      rw [Lp.norm_toLp]
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ∞) le_top
        (Lp.aestronglyMeasurable f)
      simp only [ENNReal.toReal_one, ENNReal.toReal_top, div_zero, sub_zero, div_one,
        ENNReal.rpow_one] at hcomp
      have hne : eLpNorm (f : Euclid d → ℝ) ∞ (VolMeasure Ω) * VolMeasure Ω Set.univ ≠ ⊤ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (measure_ne_top _ _)
      calc (eLpNorm (f : Euclid d → ℝ) 1 (VolMeasure Ω)).toReal
          ≤ (eLpNorm (f : Euclid d → ℝ) ∞ (VolMeasure Ω) * VolMeasure Ω Set.univ).toReal :=
            ENNReal.toReal_mono hne hcomp
        _ = (VolMeasure Ω Set.univ).toReal * ‖f‖ := by
            rw [ENNReal.toReal_mul, ← Lp.norm_def, mul_comm]

/-- Definitional unfolding of `linftyToL1`. -/
theorem linftyToL1_def (hfin : volume (Ω : Set (Euclid d)) < ⊤) (f : LinftySpace Ω) :
    linftyToL1 hfin f = (memLp_linftySpace hfin f 1).toLp f := by rfl

/-- Almost-everywhere equality `(linftyToL1 hfin f : Euclid d → ℝ) =ᵐ[VolMeasure Ω] f`. -/
theorem coeFn_linftyToL1 (hfin : volume (Ω : Set (Euclid d)) < ⊤) (f : LinftySpace Ω) :
    (linftyToL1 hfin f : Euclid d → ℝ) =ᵐ[VolMeasure Ω] f :=
  MemLp.coeFn_toLp (memLp_linftySpace hfin f 1)

/-- Norm bound `‖linftyToL1 hfin f‖ ≤ (VolMeasure Ω Set.univ).toReal * ‖f‖`. -/
theorem norm_linftyToL1_le (hfin : volume (Ω : Set (Euclid d)) < ⊤) (f : LinftySpace Ω) :
    ‖linftyToL1 hfin f‖ ≤ (VolMeasure Ω Set.univ).toReal * ‖f‖ :=
  (linftyToL1 hfin).le_opNorm f |>.trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)
      (norm_nonneg f)

/-- The `L¹(Ω)` norm of the constant-one class equals `(VolMeasure Ω Set.univ).toReal`. -/
theorem linftyToL1_one_norm (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    ‖linftyToL1 hfin 1‖ = (VolMeasure Ω Set.univ).toReal := by
  have hnonneg : 0 ≤ linftyToL1 hfin 1 := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [coeFn_linftyToL1 hfin 1, Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with
      x hx h1
    rw [Pi.zero_apply, hx, h1, Pi.one_apply]
    exact zero_le_one
  rw [L1.norm_eq_integral_of_nonneg hnonneg]
  have hae : (fun x ↦ (linftyToL1 hfin 1) x) =ᵐ[VolMeasure Ω] fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_linftyToL1 hfin 1, Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with
      x hx h1
    rw [hx, h1, Pi.one_apply]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]

/-- Isometric canonical embedding `L¹(Ω) →L[ℝ] (L^∞(Ω))'` via `MeasureTheory.Lp.toDual`. -/
def l1ToDual : L1Space Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  (MeasureTheory.Lp.toDual ℝ (VolMeasure Ω) 1 ∞).toContinuousLinearMap

/-- Definitional unfolding of `l1ToDual`. -/
theorem l1ToDual_def :
    (l1ToDual (Ω := Ω) : L1Space Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω)) =
      (MeasureTheory.Lp.toDual ℝ (VolMeasure Ω) 1 ∞).toContinuousLinearMap := by rfl

/-- `l1ToDual` preserves norms isometrically. -/
@[simp, grind =]
theorem norm_l1ToDual (ζ : L1Space Ω) : ‖l1ToDual ζ‖ = ‖ζ‖ :=
  (MeasureTheory.Lp.toDual ℝ (VolMeasure Ω) 1 ∞).norm_map ζ

/-- Integral pairing representation of `l1ToDual`. -/
@[simp, grind =]
theorem l1ToDual_apply (ζ : L1Space Ω) (f : LinftySpace Ω) :
    l1ToDual ζ f = ∫ x, ζ x * f x ∂VolMeasure Ω :=
  MeasureTheory.Lp.toDual_apply (𝕜 := ℝ) (μ := VolMeasure Ω) (q := 1) (q' := ∞) ζ f

/-- Continuous embedding `L^∞(Ω) →L[ℝ] (L^∞(Ω))'` via `l1ToDual ∘ linftyToL1`. -/
def linftyToDual (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    LinftySpace Ω →L[ℝ] StrongDual ℝ (LinftySpace Ω) :=
  l1ToDual.comp (linftyToL1 hfin)

/-- Definitional unfolding of `linftyToDual`. -/
theorem linftyToDual_def (hfin : volume (Ω : Set (Euclid d)) < ⊤) :
    linftyToDual hfin = l1ToDual.comp (linftyToL1 hfin) := by rfl

/-- Integral pairing representation of `linftyToDual`. -/
@[simp, grind =]
theorem linftyToDual_apply (hfin : volume (Ω : Set (Euclid d)) < ⊤) (g f : LinftySpace Ω) :
    linftyToDual hfin g f = ∫ x, g x * f x ∂VolMeasure Ω := by
  rw [linftyToDual_def, ContinuousLinearMap.comp_apply, l1ToDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyToL1 hfin g] with x hx
  rw [hx]

/-- Dual-norm bound `‖linftyToDual hfin g‖ ≤ (VolMeasure Ω Set.univ).toReal * ‖g‖`. -/
theorem norm_linftyToDual_le (hfin : volume (Ω : Set (Euclid d)) < ⊤) (g : LinftySpace Ω) :
    ‖linftyToDual hfin g‖ ≤ (VolMeasure Ω Set.univ).toReal * ‖g‖ := by
  rw [linftyToDual_def, ContinuousLinearMap.comp_apply, norm_l1ToDual]
  exact norm_linftyToL1_le hfin g

/-- Symmetry of the `linftyToDual` pairing. -/
theorem linftyToDual_symm (hfin : volume (Ω : Set (Euclid d)) < ⊤) (g f : LinftySpace Ω) :
    linftyToDual hfin g f = linftyToDual hfin f g := by
  rw [linftyToDual_apply, linftyToDual_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Nonnegativity of `⟨linftyToDual hfin g, g⟩`. -/
theorem linftyToDual_self_nonneg (hfin : volume (Ω : Set (Euclid d)) < ⊤) (g : LinftySpace Ω) :
    0 ≤ linftyToDual hfin g g := by
  rw [linftyToDual_apply]
  exact integral_nonneg fun x ↦ mul_self_nonneg (g x)

/-- The cell indicators of a coarse partition sum to `1` in `L^∞(Ω)`. -/
theorem sum_cellInd_eq_one (P : CoarsePartition Ω) :
    (∑ j : Fin P.numCells, P.cellInd j) = (1 : LinftySpace Ω) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ P.cellInd,
    Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω), P.ae_mem_union,
    ae_all_iff.mpr fun j : Fin P.numCells ↦
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
    x hxs h1 ⟨j, hj⟩ hi
  rw [hxs, h1, Pi.one_apply, Finset.sum_eq_single j]
  · rw [CoarsePartition.cellInd_def, hi j, indicator_of_mem hj, Pi.one_apply]
  · intro i _ hij
    rw [CoarsePartition.cellInd_def, hi i,
      indicator_of_notMem (Set.disjoint_left.mp (P.pairwise_disjoint hij.symm) hj)]
  · simp

/-- Pairing the constant-one functional `linftyToDual hfin 1` with `P.cellInd j` yields
`P.cellVol j`. -/
theorem linftyToDual_one_cellInd (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (j : Fin P.numCells) :
    linftyToDual hfin 1 (P.cellInd j) = P.cellVol j := by
  rw [linftyToDual_apply]
  have hae : (fun x ↦ (1 : LinftySpace Ω) x * (P.cellInd j) x) =ᵐ[VolMeasure Ω]
      (P.cells j).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with x h1 hi
    rw [h1, Pi.one_apply, one_mul, CoarsePartition.cellInd_def, hi]
    rfl
  rw [integral_congr_ae hae, integral_indicator_const _ (P.measurableSet_cells j),
    smul_eq_mul, mul_one, Measure.real_def, CoarsePartition.cellVol_def]

/-- `L^∞` membership of `x ↦ √(max (D x) 0)` for any `D ∈ L^∞(Ω)`. -/
theorem memLp_diagSqrt (D : LinftySpace Ω) :
    MemLp (fun x ↦ Real.sqrt (max (D x) 0)) ∞ (VolMeasure Ω) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (max (D x) 0)) (VolMeasure Ω) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable D)
  refine memLp_top_of_bound hmeas (Real.sqrt ‖D‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top D] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (max_le ((le_abs_self (D x)).trans ?_) (norm_nonneg D))
  simpa [Real.norm_eq_abs] using hx

/-- Pointwise square root `x ↦ √(max (D x) 0)` of a weight `D ∈ L^∞(Ω)` in `L^∞(Ω)`. -/
def diagSqrt (D : LinftySpace Ω) : LinftySpace Ω :=
  (memLp_diagSqrt D).toLp _

/-- Definitional unfolding of `diagSqrt`. -/
theorem diagSqrt_def (D : LinftySpace Ω) :
    diagSqrt D = (memLp_diagSqrt D).toLp _ := by rfl

/-- Almost-everywhere evaluation of `diagSqrt`. -/
theorem coeFn_diagSqrt (D : LinftySpace Ω) :
    (diagSqrt D : Euclid d → ℝ) =ᵐ[VolMeasure Ω] fun x ↦ Real.sqrt (max (D x) 0) :=
  MemLp.coeFn_toLp (memLp_diagSqrt D)

/-- `diagSqrt D` is nonnegative in `L^∞(Ω)`. -/
theorem diagSqrt_nonneg (D : LinftySpace Ω) : 0 ≤ diagSqrt D := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_diagSqrt D] with x hx
  rw [Pi.zero_apply, hx]
  exact Real.sqrt_nonneg _

/-- Norm bound `‖diagSqrt D‖ ≤ Real.sqrt ‖D‖`. -/
theorem norm_diagSqrt_le (D : LinftySpace Ω) : ‖diagSqrt D‖ ≤ Real.sqrt ‖D‖ := by
  refine Lp.norm_top_le_of_ae_bound (Real.sqrt_nonneg _) ?_
  filter_upwards [coeFn_diagSqrt D, Lp.ae_norm_le_norm_top D] with x hsq hx
  rw [hsq, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (max_le ((le_abs_self (D x)).trans
    (by simpa [Real.norm_eq_abs] using hx)) (norm_nonneg D))

/-- Squaring `diagSqrt D` recovers `D` whenever `0 ≤ D`. -/
theorem diagSqrt_mul_self_eq {D : LinftySpace Ω} (hD : 0 ≤ D) : diagSqrt D * diagSqrt D = D := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_mul (diagSqrt D) (diagSqrt D), coeFn_diagSqrt D,
    (Lp.coeFn_nonneg D).2 hD] with x hmul hsq hDx
  rw [hmul, Pi.mul_apply, hsq, Pi.zero_apply] at *
  rw [max_eq_left hDx, Real.mul_self_sqrt hDx]

/-- Pointwise `L^∞(Ω) × L¹(Ω) → L¹(Ω)` multiplication operator. -/
def linftyMulL1 (D : LinftySpace Ω) : L1Space Ω →L[ℝ] L1Space Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (VolMeasure Ω) ∞ 1 1 D

/-- Definitional unfolding of `linftyMulL1`. -/
theorem linftyMulL1_def (D : LinftySpace Ω) :
    linftyMulL1 D = (ContinuousLinearMap.mul ℝ ℝ).holderL (VolMeasure Ω) ∞ 1 1 D := by rfl

/-- Almost-everywhere evaluation `(linftyMulL1 D ζ) x = D x * ζ x`. -/
theorem coeFn_linftyMulL1 (D : LinftySpace Ω) (ζ : L1Space Ω) :
    (linftyMulL1 D ζ : Euclid d → ℝ) =ᵐ[VolMeasure Ω] fun x ↦ D x * ζ x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder D ζ

/-- Norm bound `‖linftyMulL1 D ζ‖ ≤ ‖D‖ * ‖ζ‖`. -/
theorem norm_linftyMulL1_le (D : LinftySpace Ω) (ζ : L1Space Ω) :
    ‖linftyMulL1 D ζ‖ ≤ ‖D‖ * ‖ζ‖ := by
  have hmul : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  calc ‖linftyMulL1 D ζ‖
      ≤ ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖D‖ * ‖ζ‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ D ζ
    _ ≤ 1 * ‖D‖ * ‖ζ‖ := by gcongr
    _ = ‖D‖ * ‖ζ‖ := by ring

/-- Consistency scaling constant `C_D = ‖η̂‖_{L¹} / ‖D ζ̂‖_{L¹}` for the diagonal weight `D`. -/
def diagonalScalingConst (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (ηhat : LinftySpace Ω) (ζhat : L1Space Ω) : ℝ :=
  ‖linftyToL1 hfin ηhat‖ / ‖linftyMulL1 D ζhat‖

/-- Definitional unfolding of `diagonalScalingConst`. -/
theorem diagonalScalingConst_def (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (ηhat : LinftySpace Ω) (ζhat : L1Space Ω) :
    diagonalScalingConst hfin D ηhat ζhat =
      ‖linftyToL1 hfin ηhat‖ / ‖linftyMulL1 D ζhat‖ := by rfl

/-- Nonnegativity of `diagonalScalingConst`. -/
theorem diagonalScalingConst_nonneg (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (ηhat : LinftySpace Ω) (ζhat : L1Space Ω) :
    0 ≤ diagonalScalingConst hfin D ηhat ζhat := by
  rw [diagonalScalingConst_def]
  positivity

/-- Consistency identity `C_D * ‖D ζ̂‖_{L¹} = ‖η̂‖_{L¹}` whenever `‖D ζ̂‖_{L¹} ≠ 0`. -/
theorem diagonalScalingConst_mul_norm_eq (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (D : LinftySpace Ω) (ηhat : LinftySpace Ω) {ζhat : L1Space Ω}
    (hne : ‖linftyMulL1 D ζhat‖ ≠ 0) :
    diagonalScalingConst hfin D ηhat ζhat * ‖linftyMulL1 D ζhat‖ = ‖linftyToL1 hfin ηhat‖ :=
  div_mul_cancel₀ _ hne

end CoarsePartitionAndDuality

/-! ### Section 2: Stabilizer, Initial Resolver, and Local-Cell Integral Representations -/

section StabilizerAndInitialResolver

variable {d : ℕ} {Ω : Opens (Euclid d)}

private lemma stabilizer_ae_formula (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ((∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j : LinftySpace Ω) :
        Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ ∑ j : Fin P.numCells, (P.cells j).indicator
        (fun _ ↦ (P.cellVol j)⁻¹ * ξ (P.cellInd j)) x := by
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin P.numCells ↦ ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j)
  have hterm : ∀ j : Fin P.numCells, ∀ᵐ x ∂VolMeasure Ω,
      (((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j) x =
        (P.cells j).indicator (fun _ ↦ (P.cellVol j)⁻¹ * ξ (P.cellInd j)) x := fun j ↦ by
    filter_upwards [Lp.coeFn_smul ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) (P.cellInd j),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with x hs hi
    rw [hs, Pi.smul_apply, CoarsePartition.cellInd_def, hi, smul_eq_mul]
    by_cases hx : x ∈ P.cells j <;> simp [hx]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun j _ ↦ hx2 j

/-- Coarse-partition stabilizer operator `𝒮 : (L^∞(Ω))' →L[ℝ] L^∞(Ω)` given by cellwise
averaging against `|E_j|⁻¹ χ_{E_j}`. -/
def stabilizer (P : CoarsePartition Ω) : StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp only [add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring_nf }
    P.meshFloor⁻¹ fun ξ ↦ by
      refine Lp.norm_top_le_of_ae_bound
        (mul_nonneg (inv_nonneg.mpr P.meshFloor_pos.le) (norm_nonneg ξ)) ?_
      filter_upwards [stabilizer_ae_formula P ξ] with x hx
      change ‖((∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j : LinftySpace Ω) :
        Euclid d → ℝ) x‖ ≤ _
      rw [hx]
      by_cases hmem : ∃ j : Fin P.numCells, x ∈ P.cells j
      · obtain ⟨j, hj⟩ := hmem
        rw [sum_disjoint_indicator_eq P.pairwise_disjoint _ hj, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr (P.cellVol_pos j))]
        have hξ : |ξ (P.cellInd j)| ≤ ‖ξ‖ :=
          (ξ.le_opNorm (P.cellInd j)).trans
            (mul_le_of_le_one_right (norm_nonneg ξ) (norm_cellInd_le_one P j))
        exact mul_le_mul (inv_anti₀ P.meshFloor_pos (P.meshFloor_le j)) hξ
          (abs_nonneg _) (inv_nonneg.mpr P.meshFloor_pos.le)
      · push Not at hmem
        rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hmem i) _, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr P.meshFloor_pos.le) (norm_nonneg ξ)

/-- Definitional unfolding of `stabilizer`. -/
theorem stabilizer_def (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    stabilizer P ξ =
      ∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j := by rfl

/-- Evaluation of `stabilizer`. -/
@[simp, grind =]
theorem stabilizer_apply (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    stabilizer P ξ =
      ∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) • P.cellInd j := by rfl

/-- Almost-everywhere evaluation of `stabilizer`. -/
theorem coeFn_stabilizer (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    (stabilizer P ξ : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ ∑ j : Fin P.numCells, (P.cells j).indicator
        (fun _ ↦ (P.cellVol j)⁻¹ * ξ (P.cellInd j)) x :=
  stabilizer_ae_formula P ξ

/-- Symmetry of the `stabilizer` duality pairing. -/
theorem stabilizer_pairing_symm (P : CoarsePartition Ω)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (stabilizer P η) = η (stabilizer P ξ) := by
  rw [stabilizer_apply, stabilizer_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul]
  ring

/-- Positive semidefiniteness `0 ≤ ⟨ξ, 𝒮 ξ⟩` of the stabilizer. -/
theorem stabilizer_self_nonneg (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    0 ≤ ξ (stabilizer P ξ) := by
  rw [stabilizer_apply, map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_assoc, ← sq]
  exact mul_nonneg (inv_nonneg.mpr (P.cellVol_pos j).le) (sq_nonneg _)

/-- `stabilizer P` fixes every cell indicator `P.cellInd i` via `linftyToDual`. -/
theorem stabilizer_cellInd (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (i : Fin P.numCells) :
    stabilizer P (linftyToDual hfin (P.cellInd i)) = P.cellInd i := by
  rw [stabilizer_apply, Finset.sum_eq_single i]
  · have hpair : linftyToDual hfin (P.cellInd i) (P.cellInd i) = P.cellVol i := by
      rw [linftyToDual_apply]
      have hae : (fun x ↦ (P.cellInd i) x * (P.cellInd i) x) =ᵐ[VolMeasure Ω]
          (P.cells i).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω)
          (P.measurableSet_cells i)] with x hx
        rw [CoarsePartition.cellInd_def, hx]
        by_cases hmem : x ∈ P.cells i <;> simp [hmem]
      rw [integral_congr_ae hae, integral_indicator_const _ (P.measurableSet_cells i), smul_eq_mul,
        mul_one, Measure.real_def, CoarsePartition.cellVol_def]
    rw [hpair, inv_mul_cancel₀ (P.cellVol_pos i).ne', one_smul]
  · intro j _ hji
    have hpair : linftyToDual hfin (P.cellInd i) (P.cellInd j) = 0 := by
      rw [linftyToDual_apply]
      have hae : (fun x ↦ (P.cellInd i) x * (P.cellInd j) x) =ᵐ[VolMeasure Ω] fun _ ↦ 0 := by
        filter_upwards [TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω)
            (P.measurableSet_cells i),
          TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
          x hi hj
        rw [CoarsePartition.cellInd_def P i, CoarsePartition.cellInd_def P j, hi, hj]
        by_cases hx : x ∈ P.cells i
        · have hnx : x ∉ P.cells j := Set.disjoint_left.mp (P.pairwise_disjoint hji.symm) hx
          simp [hx, hnx]
        · simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    rw [hpair, mul_zero, zero_smul]
  · simp

/-- Idempotence `𝒮 (linftyToDual hfin (𝒮 ξ)) = 𝒮 ξ`. -/
theorem stabilizer_idempotent (P : CoarsePartition Ω) (hfin : volume (Ω : Set (Euclid d)) < ⊤)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    stabilizer P (linftyToDual hfin (stabilizer P ξ)) = stabilizer P ξ := by
  have hinner : linftyToDual hfin (stabilizer P ξ) =
      ∑ j : Fin P.numCells, ((P.cellVol j)⁻¹ * ξ (P.cellInd j)) •
        linftyToDual hfin (P.cellInd j) := by
    rw [stabilizer_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  rw [hinner, map_sum]
  conv_rhs => rw [stabilizer_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, stabilizer_cellInd P hfin j]

/-- Operator-norm bound `‖𝒮 ξ‖_{L^∞} ≤ h⁻¹ ‖ξ‖_{(L^∞)'}`. -/
theorem norm_stabilizer_le (P : CoarsePartition Ω) (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ‖stabilizer P ξ‖ ≤ P.meshFloor⁻¹ * ‖ξ‖ :=
  (stabilizer P).le_opNorm ξ |>.trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
      (inv_nonneg.mpr P.meshFloor_pos.le) _) (norm_nonneg ξ)

/-- `L¹`-input bound `‖𝒮 (l1ToDual ζ)‖_{L^∞} ≤ h⁻¹ ‖ζ‖_{L¹}`. -/
theorem norm_stabilizer_l1_le (P : CoarsePartition Ω) (ζ : L1Space Ω) :
    ‖stabilizer P (l1ToDual ζ)‖ ≤ P.meshFloor⁻¹ * ‖ζ‖ :=
  (norm_stabilizer_le P (l1ToDual ζ)).trans_eq (by rw [norm_l1ToDual])

/-- Sharp `L^∞`-input bound `‖𝒮 (linftyToDual hfin ζ)‖_{L^∞} ≤ ‖ζ‖_{L^∞}`. -/
theorem norm_stabilizer_linfty_le (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ζ : LinftySpace Ω) :
    ‖stabilizer P (linftyToDual hfin ζ)‖ ≤ ‖ζ‖ := by
  have _inst : IsFiniteMeasure (VolMeasure Ω) := finiteMeasure_volMeasure hfin
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg ζ) ?_
  filter_upwards [coeFn_stabilizer P (linftyToDual hfin ζ)] with x hx
  rw [hx]
  by_cases hmem : ∃ j : Fin P.numCells, x ∈ P.cells j
  · obtain ⟨j, hj⟩ := hmem
    have hpair : |linftyToDual hfin ζ (P.cellInd j)| ≤ P.cellVol j * ‖ζ‖ := by
      rw [linftyToDual_apply]
      have hae : (fun y ↦ ζ y * (P.cellInd j) y) =ᵐ[VolMeasure Ω]
          (P.cells j).indicator (fun y ↦ ζ y) := by
        filter_upwards [TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω)
          (P.measurableSet_cells j)] with y hy
        rw [CoarsePartition.cellInd_def, hy]
        by_cases hyj : y ∈ P.cells j <;> simp [hyj]
      rw [integral_congr_ae hae, integral_indicator (P.measurableSet_cells j)]
      have hint : IntegrableOn (fun _ : Euclid d ↦ ‖ζ‖) (P.cells j) (VolMeasure Ω) :=
        integrableOn_const (P.vol_lt_top j).ne
      have hintζ : IntegrableOn (fun y ↦ ζ y) (P.cells j) (VolMeasure Ω) :=
        (integrableOn_univ.mpr (memLp_one_iff_integrable.mp (memLp_linftySpace hfin ζ 1))).mono_set
          (subset_univ _)
      have hnorm_ae : (fun y ↦ ‖ζ y‖) ≤ᵐ[VolMeasure Ω] fun _ ↦ ‖ζ‖ := by
        filter_upwards [Lp.ae_norm_le_norm_top ζ] with y hy; exact hy
      calc |∫ y in P.cells j, ζ y ∂VolMeasure Ω|
          = ‖∫ y in P.cells j, ζ y ∂VolMeasure Ω‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in P.cells j, ‖ζ y‖ ∂VolMeasure Ω := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in P.cells j, ‖ζ‖ ∂VolMeasure Ω :=
            setIntegral_mono_ae hintζ.norm hint hnorm_ae
        _ = P.cellVol j * ‖ζ‖ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, CoarsePartition.cellVol_def]
    rw [sum_disjoint_indicator_eq P.pairwise_disjoint _ hj, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (P.cellVol_pos j))]
    calc (P.cellVol j)⁻¹ * |linftyToDual hfin ζ (P.cellInd j)|
        ≤ (P.cellVol j)⁻¹ * (P.cellVol j * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr (P.cellVol_pos j).le)
      _ = ‖ζ‖ := inv_mul_cancel_left₀ (P.cellVol_pos j).ne' _
  · push Not at hmem
    rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hmem i) _, norm_zero]
    exact norm_nonneg ζ

/-- Coarse `L^∞`-input bound `‖𝒮 (linftyToDual hfin ζ)‖_{L^∞} ≤ h⁻¹ |Ω| ‖ζ‖_{L^∞}`. -/
theorem norm_stabilizer_linfty_le_meshFloor (P : CoarsePartition Ω)
    (hfin : volume (Ω : Set (Euclid d)) < ⊤) (ζ : LinftySpace Ω) :
    ‖stabilizer P (linftyToDual hfin ζ)‖ ≤
      P.meshFloor⁻¹ * (VolMeasure Ω Set.univ).toReal * ‖ζ‖ :=
  (norm_stabilizer_le P _).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_linftyToDual_le hfin ζ)
      (inv_nonneg.mpr P.meshFloor_pos.le)

private lemma initialResolver_ae_formula (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ((∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j) :
        LinftySpace Ω) : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ ∑ j : Fin P.numCells, (P.cells j).indicator
        (fun x ↦ (P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j) * diagSqrt D x) x := by
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin P.numCells ↦
      ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j))
  have hterm : ∀ j : Fin P.numCells, ∀ᵐ x ∂VolMeasure Ω,
      (((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j)) x =
        (P.cells j).indicator
          (fun x ↦ (P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j) * diagSqrt D x) x :=
    fun j ↦ by
      filter_upwards [Lp.coeFn_smul ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j))
          (diagSqrt D * P.cellInd j),
        Lp.coeFn_mul (diagSqrt D) (P.cellInd j),
        TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
        x hs hm hi
      rw [hs, Pi.smul_apply, hm, Pi.mul_apply, CoarsePartition.cellInd_def, hi, smul_eq_mul]
      by_cases hx : x ∈ P.cells j <;> simp [hx, mul_assoc]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun j _ ↦ hx2 j

/-- Initial diagonal-stabilized resolver `ℛ⁰ : (L^∞(Ω))' →L[ℝ] L^∞(Ω)` constructed from a
coarse partition `P` and a weight `D ∈ L^∞(Ω)`. -/
def initialResolver (P : CoarsePartition Ω) (D : LinftySpace Ω) :
    StrongDual ℝ (LinftySpace Ω) →L[ℝ] LinftySpace Ω :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j)
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp only [add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring_nf }
    (P.meshFloor⁻¹ * ‖D‖) fun ξ ↦ by
      have hbound_nonneg : 0 ≤ P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖ :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr P.meshFloor_pos.le) (norm_nonneg D)) (norm_nonneg ξ)
      refine Lp.norm_top_le_of_ae_bound hbound_nonneg ?_
      filter_upwards [initialResolver_ae_formula P D ξ,
        Lp.ae_norm_le_norm_top (diagSqrt D)] with x hx hd
      change ‖((∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j) :
        LinftySpace Ω) : Euclid d → ℝ) x‖ ≤ _
      rw [hx]
      by_cases hmem : ∃ j : Fin P.numCells, x ∈ P.cells j
      · obtain ⟨j, hj⟩ := hmem
        have hDj : ‖diagSqrt D * P.cellInd j‖ ≤ Real.sqrt ‖D‖ :=
          (norm_mul_le _ _).trans <| by
            simpa only [mul_one] using mul_le_mul (norm_diagSqrt_le D)
              (norm_cellInd_le_one P j) (norm_nonneg _) (Real.sqrt_nonneg _)
        have hξ : |ξ (diagSqrt D * P.cellInd j)| ≤ Real.sqrt ‖D‖ * ‖ξ‖ :=
          (ξ.le_opNorm _).trans <| by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hDj (norm_nonneg ξ)
        have hdx : |diagSqrt D x| ≤ Real.sqrt ‖D‖ := by
          have hd' : |diagSqrt D x| ≤ ‖diagSqrt D‖ := by simpa [Real.norm_eq_abs] using hd
          exact hd'.trans (norm_diagSqrt_le D)
        rw [sum_disjoint_indicator_eq P.pairwise_disjoint _ hj, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_pos (inv_pos.mpr (P.cellVol_pos j))]
        calc (P.cellVol j)⁻¹ * |ξ (diagSqrt D * P.cellInd j)| * |diagSqrt D x|
            ≤ P.meshFloor⁻¹ * (Real.sqrt ‖D‖ * ‖ξ‖) * Real.sqrt ‖D‖ :=
              mul_le_mul (mul_le_mul (inv_anti₀ P.meshFloor_pos (P.meshFloor_le j)) hξ
                (abs_nonneg _) (inv_nonneg.mpr P.meshFloor_pos.le)) hdx (abs_nonneg _)
                (mul_nonneg (inv_nonneg.mpr P.meshFloor_pos.le)
                  (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
          _ = P.meshFloor⁻¹ * (Real.sqrt ‖D‖ * Real.sqrt ‖D‖) * ‖ξ‖ := by ring
          _ = P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖ := by rw [Real.mul_self_sqrt (norm_nonneg D)]
      · push Not at hmem
        rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hmem i) _, norm_zero]
        exact hbound_nonneg

/-- Definitional unfolding of `initialResolver`. -/
theorem initialResolver_def (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    initialResolver P D ξ =
      ∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j) := by rfl

/-- Evaluation of `initialResolver`. -/
@[simp, grind =]
theorem initialResolver_apply (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    initialResolver P D ξ =
      ∑ j : Fin P.numCells,
        ((P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j)) • (diagSqrt D * P.cellInd j) := by rfl

/-- Almost-everywhere evaluation of `initialResolver`. -/
theorem coeFn_initialResolver (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    (initialResolver P D ξ : Euclid d → ℝ) =ᵐ[VolMeasure Ω]
      fun x ↦ ∑ j : Fin P.numCells, (P.cells j).indicator
        (fun x ↦ (P.cellVol j)⁻¹ * ξ (diagSqrt D * P.cellInd j) * diagSqrt D x) x :=
  initialResolver_ae_formula P D ξ

/-- Symmetry of the `initialResolver` duality pairing. -/
theorem initialResolver_pairing_symm (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ η : StrongDual ℝ (LinftySpace Ω)) :
    ξ (initialResolver P D η) = η (initialResolver P D ξ) := by
  rw [initialResolver_apply, initialResolver_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul]
  ring

/-- Positive semidefiniteness `0 ≤ ⟨ξ, ℛ⁰ ξ⟩` of the initial resolver. -/
theorem initialResolver_self_nonneg (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    0 ≤ ξ (initialResolver P D ξ) := by
  rw [initialResolver_apply, map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_assoc, ← sq]
  exact mul_nonneg (inv_nonneg.mpr (P.cellVol_pos j).le) (sq_nonneg _)

/-- When `D = 1`, `diagSqrt 1 = 1` and `initialResolver P 1 = stabilizer P`. -/
theorem initialResolver_one (P : CoarsePartition Ω) :
    initialResolver P 1 = stabilizer P := by
  have hsqrt1 : diagSqrt (1 : LinftySpace Ω) = 1 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_diagSqrt (1 : LinftySpace Ω),
      Lp.coeFn_one (E := ℝ) (μ := VolMeasure Ω)] with x hx h1
    rw [hx, h1, Pi.one_apply]
    norm_num
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [initialResolver_apply, stabilizer_apply, hsqrt1, one_mul]

/-- Operator-norm bound `‖ℛ⁰ ξ‖_{L^∞} ≤ h⁻¹ ‖D‖_{L^∞} ‖ξ‖_{(L^∞)'}`. -/
theorem norm_initialResolver_le (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ‖initialResolver P D ξ‖ ≤ P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖ :=
  (initialResolver P D).le_opNorm ξ |>.trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
      (mul_nonneg (inv_nonneg.mpr P.meshFloor_pos.le) (norm_nonneg D)) _) (norm_nonneg ξ)

/-- `L¹`-input bound `‖ℛ⁰ (l1ToDual ζ)‖_{L^∞} ≤ h⁻¹ ‖D‖_{L^∞} ‖ζ‖_{L¹}`. -/
theorem norm_initialResolver_l1_le (P : CoarsePartition Ω) (D : LinftySpace Ω) (ζ : L1Space Ω) :
    ‖initialResolver P D (l1ToDual ζ)‖ ≤ P.meshFloor⁻¹ * ‖D‖ * ‖ζ‖ :=
  (norm_initialResolver_le P D (l1ToDual ζ)).trans_eq (by rw [norm_l1ToDual])

/-- Quadratic bound `⟨ξ, ℛ⁰ ξ⟩ ≤ h⁻¹ ‖D‖_{L^∞} ‖ξ‖_{(L^∞)'}²`. -/
theorem initialResolver_self_le (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ξ : StrongDual ℝ (LinftySpace Ω)) :
    ξ (initialResolver P D ξ) ≤ P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖ ^ 2 := by
  calc ξ (initialResolver P D ξ) ≤ |ξ (initialResolver P D ξ)| := le_abs_self _
    _ ≤ ‖ξ‖ * ‖initialResolver P D ξ‖ := ξ.le_opNorm _
    _ ≤ ‖ξ‖ * (P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_initialResolver_le P D ξ) (norm_nonneg ξ)
    _ = P.meshFloor⁻¹ * ‖D‖ * ‖ξ‖ ^ 2 := by ring

/-- Local-cell integral representation of the stabilizer `𝒮` on `L¹(Ω)`:
`(𝒮 ζ)(x) = |Q_x|^{-1/2} ∫_{Q_x} |Q_{x'}|^{-1/2} ζ(x') dx'` almost everywhere. -/
theorem coeFn_stabilizer_l1_eq_localCell (P : CoarsePartition Ω) (ζ : L1Space Ω) :
    ∀ᵐ x ∂VolMeasure Ω,
      stabilizer P (l1ToDual ζ) x =
        (Real.sqrt (P.localCellVol x))⁻¹ *
          ∫ x' in P.localCell x, (Real.sqrt (P.localCellVol x'))⁻¹ * ζ x' ∂VolMeasure Ω := by
  filter_upwards [P.ae_mem_union, coeFn_stabilizer P (l1ToDual ζ)] with x ⟨j, hj⟩ hstab
  rw [hstab, sum_disjoint_indicator_eq P.pairwise_disjoint _ hj,
    P.localCell_eq_of_mem hj, P.localCellVol_eq_of_mem hj]
  have hpair : l1ToDual ζ (P.cellInd j) = ∫ x' in P.cells j, ζ x' ∂VolMeasure Ω := by
    rw [l1ToDual_apply]
    have hae : (fun x' ↦ ζ x' * (P.cellInd j) x') =ᵐ[VolMeasure Ω]
        (P.cells j).indicator (fun x' ↦ ζ x') := by
      filter_upwards [TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω)
        (P.measurableSet_cells j)] with x' hx'
      rw [CoarsePartition.cellInd_def, hx']
      by_cases hmem : x' ∈ P.cells j <;> simp [hmem]
    rw [integral_congr_ae hae, integral_indicator (P.measurableSet_cells j)]
  have hint_eq : ∫ x' in P.cells j, (Real.sqrt (P.localCellVol x'))⁻¹ * ζ x' ∂VolMeasure Ω =
      (Real.sqrt (P.cellVol j))⁻¹ * ∫ x' in P.cells j, ζ x' ∂VolMeasure Ω := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (P.measurableSet_cells j) fun x' hx' ↦ ?_
    simp only [P.localCellVol_eq_of_mem hx']
  rw [hpair, hint_eq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (P.cellVol_pos j).le]

/-- Local-cell integral representation of the initial resolver `ℛ⁰` on `L¹(Ω)`:
`(ℛ⁰ ζ)(x) = (D(x)^{1/2} / |Q_x|^{1/2}) ∫_{Q_x} (D(x')^{1/2} / |Q_{x'}|^{1/2}) ζ(x') dx'`
almost everywhere. -/
theorem coeFn_initialResolver_l1_eq_localCell (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ζ : L1Space Ω) :
    ∀ᵐ x ∂VolMeasure Ω,
      initialResolver P D (l1ToDual ζ) x =
        (diagSqrt D x / Real.sqrt (P.localCellVol x)) *
          ∫ x' in P.localCell x,
            (diagSqrt D x' / Real.sqrt (P.localCellVol x')) * ζ x' ∂VolMeasure Ω := by
  filter_upwards [P.ae_mem_union, coeFn_initialResolver P D (l1ToDual ζ)] with x ⟨j, hj⟩ hinit
  rw [hinit, sum_disjoint_indicator_eq P.pairwise_disjoint _ hj,
    P.localCell_eq_of_mem hj, P.localCellVol_eq_of_mem hj]
  have hpair : l1ToDual ζ (diagSqrt D * P.cellInd j) =
      ∫ x' in P.cells j, diagSqrt D x' * ζ x' ∂VolMeasure Ω := by
    rw [l1ToDual_apply]
    have hae : (fun x' ↦ ζ x' * (diagSqrt D * P.cellInd j) x') =ᵐ[VolMeasure Ω]
        (P.cells j).indicator (fun x' ↦ diagSqrt D x' * ζ x') := by
      filter_upwards [Lp.coeFn_mul (diagSqrt D) (P.cellInd j),
        TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
        x' hmul hind
      rw [hmul, Pi.mul_apply, CoarsePartition.cellInd_def, hind]
      by_cases hmem : x' ∈ P.cells j <;> simp [hmem, mul_comm]
    rw [integral_congr_ae hae, integral_indicator (P.measurableSet_cells j)]
  have hint_eq :
      ∫ x' in P.cells j,
          (diagSqrt D x' / Real.sqrt (P.localCellVol x')) * ζ x' ∂VolMeasure Ω =
        (Real.sqrt (P.cellVol j))⁻¹ *
          ∫ x' in P.cells j, diagSqrt D x' * ζ x' ∂VolMeasure Ω := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (P.measurableSet_cells j) fun x' hx' ↦ ?_
    simp only [P.localCellVol_eq_of_mem hx', div_eq_mul_inv]
    ring
  rw [hpair, hint_eq, div_eq_mul_inv]
  have hsq : (Real.sqrt (P.cellVol j))⁻¹ * (Real.sqrt (P.cellVol j))⁻¹ = (P.cellVol j)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (P.cellVol_pos j).le]
  calc (P.cellVol j)⁻¹ * (∫ x' in P.cells j, diagSqrt D x' * ζ x' ∂VolMeasure Ω) * diagSqrt D x
      = ((Real.sqrt (P.cellVol j))⁻¹ * (Real.sqrt (P.cellVol j))⁻¹) *
          (∫ x' in P.cells j, diagSqrt D x' * ζ x' ∂VolMeasure Ω) * diagSqrt D x := by
        rw [hsq]
    _ = diagSqrt D x * (Real.sqrt (P.cellVol j))⁻¹ *
          ((Real.sqrt (P.cellVol j))⁻¹ *
            ∫ x' in P.cells j, diagSqrt D x' * ζ x' ∂VolMeasure Ω) := by ring

/-- Measurability of the local cell `P.localCell x` for every `x ∈ ℝ^d`. -/
theorem CoarsePartition.measurableSet_localCell (P : CoarsePartition Ω) (x : Euclid d) :
    MeasurableSet (P.localCell x) := by
  rw [CoarsePartition.localCell_def]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ P.measurableSet_cells j

/-- Characteristic `L^∞(Ω)` indicator `χ_{Q_x}` of the local cell `P.localCell x`. -/
def CoarsePartition.localCellInd (P : CoarsePartition Ω) (x : Euclid d) : LinftySpace Ω :=
  TauCeti.linftyIndicator (VolMeasure Ω) (P.localCell x) (P.measurableSet_localCell x)

/-- Definitional unfolding of `CoarsePartition.localCellInd`. -/
theorem CoarsePartition.localCellInd_def (P : CoarsePartition Ω) (x : Euclid d) :
    P.localCellInd x =
      TauCeti.linftyIndicator (VolMeasure Ω) (P.localCell x) (P.measurableSet_localCell x) := by
  rfl

/-- Piecewise-constant `L^∞(Ω)` weight representing `x' ↦ |Q_{x'}|^{-1/2}` across the partition
cells. -/
def CoarsePartition.invSqrtLocalCellVol (P : CoarsePartition Ω) : LinftySpace Ω :=
  ∑ j : Fin P.numCells, (Real.sqrt (P.cellVol j))⁻¹ • P.cellInd j

/-- Definitional unfolding of `CoarsePartition.invSqrtLocalCellVol`. -/
theorem CoarsePartition.invSqrtLocalCellVol_def (P : CoarsePartition Ω) :
    P.invSqrtLocalCellVol =
      ∑ j : Fin P.numCells, (Real.sqrt (P.cellVol j))⁻¹ • P.cellInd j := by rfl

/-- Almost-everywhere evaluation `P.invSqrtLocalCellVol x' = |Q_{x'}|^{-1/2}` on `Ω`. -/
theorem CoarsePartition.coeFn_invSqrtLocalCellVol (P : CoarsePartition Ω) :
    ∀ᵐ x' ∂VolMeasure Ω,
      P.invSqrtLocalCellVol x' = (Real.sqrt (P.localCellVol x'))⁻¹ := by
  filter_upwards [P.ae_mem_union,
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin P.numCells ↦ (Real.sqrt (P.cellVol j))⁻¹ • P.cellInd j),
    ae_all_iff.mpr fun j : Fin P.numCells ↦
      Lp.coeFn_smul (Real.sqrt (P.cellVol j))⁻¹ (P.cellInd j),
    ae_all_iff.mpr fun j : Fin P.numCells ↦
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
    x' ⟨j, hj⟩ hsum hsmul hind
  rw [CoarsePartition.invSqrtLocalCellVol_def, hsum, P.localCellVol_eq_of_mem hj,
    Finset.sum_eq_single j]
  · rw [hsmul j, Pi.smul_apply, CoarsePartition.cellInd_def, hind j, indicator_of_mem hj,
      Pi.one_apply, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [hsmul i, Pi.smul_apply, CoarsePartition.cellInd_def, hind i,
      indicator_of_notMem (Set.disjoint_left.mp (P.pairwise_disjoint hij.symm) hj), smul_zero]
  · simp

/-- Exact `(L^∞(Ω))'` duality-pairing representation of `initialResolver` (`eqn18`):
`(ℛ⁰ ζ)(x) = (D(x)^{1/2} / |Q_x|^{1/2}) ⟨ζ, D^{1/2} |Q_·|^{-1/2} χ_{Q_x}⟩` almost everywhere for
every dual element `ζ ∈ (L^∞(Ω))'`. -/
theorem coeFn_initialResolver_eq_localCell (P : CoarsePartition Ω) (D : LinftySpace Ω)
    (ζ : StrongDual ℝ (LinftySpace Ω)) :
    ∀ᵐ x ∂VolMeasure Ω,
      initialResolver P D ζ x =
        (diagSqrt D x / Real.sqrt (P.localCellVol x)) *
          ζ (diagSqrt D * P.invSqrtLocalCellVol * P.localCellInd x) := by
  filter_upwards [P.ae_mem_union, coeFn_initialResolver P D ζ] with x ⟨j, hj⟩ hinit
  rw [hinit, sum_disjoint_indicator_eq P.pairwise_disjoint _ hj, P.localCellVol_eq_of_mem hj]
  have hprod : diagSqrt D * P.invSqrtLocalCellVol * P.localCellInd x =
      (Real.sqrt (P.cellVol j))⁻¹ • (diagSqrt D * P.cellInd j) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_mul (diagSqrt D * P.invSqrtLocalCellVol) (P.localCellInd x),
      Lp.coeFn_mul (diagSqrt D) P.invSqrtLocalCellVol,
      P.coeFn_invSqrtLocalCellVol,
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_localCell x),
      Lp.coeFn_smul (Real.sqrt (P.cellVol j))⁻¹ (diagSqrt D * P.cellInd j),
      Lp.coeFn_mul (diagSqrt D) (P.cellInd j),
      TauCeti.coeFn_linftyIndicator (μ := VolMeasure Ω) (P.measurableSet_cells j)] with
      x' hm1 hm2 hvol hloc hsm hm3 hind
    rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply, hvol, CoarsePartition.localCellInd_def, hloc,
      P.localCell_eq_of_mem hj, hsm, Pi.smul_apply, hm3, Pi.mul_apply,
      CoarsePartition.cellInd_def, hind, smul_eq_mul]
    by_cases hx' : x' ∈ P.cells j
    · rw [P.localCellVol_eq_of_mem hx', indicator_of_mem hx', Pi.one_apply]
      ring
    · rw [indicator_of_notMem hx', mul_zero, mul_zero, mul_zero]
  rw [hprod, map_smul, smul_eq_mul, div_eq_mul_inv]
  have hsq : (Real.sqrt (P.cellVol j))⁻¹ * (Real.sqrt (P.cellVol j))⁻¹ = (P.cellVol j)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (P.cellVol_pos j).le]
  calc (P.cellVol j)⁻¹ * ζ (diagSqrt D * P.cellInd j) * diagSqrt D x
      = ((Real.sqrt (P.cellVol j))⁻¹ * (Real.sqrt (P.cellVol j))⁻¹) *
          ζ (diagSqrt D * P.cellInd j) * diagSqrt D x := by rw [hsq]
    _ = diagSqrt D x * (Real.sqrt (P.cellVol j))⁻¹ *
          ((Real.sqrt (P.cellVol j))⁻¹ * ζ (diagSqrt D * P.cellInd j)) := by ring

end StabilizerAndInitialResolver

/-! ### Section 3: Interior Boundary Margin and Heterogeneous Diagonal Weight -/

section HeterogeneousDiagonalWeight

/-- Interior margin subdomain `Ω^ε = {x ∈ Ω | ε ≤ dist(x, ∂Ω)}` at distance at least `ε` from
the topological frontier `∂Ω`. -/
def interiorMarginSet {d : ℕ} (Ω : Opens (Euclid d)) (ε : ℝ) : Set (Euclid d) :=
  {x ∈ (Ω : Set (Euclid d)) | ε ≤ Metric.infDist x (frontier (Ω : Set (Euclid d)))}

/-- Definitional unfolding of `interiorMarginSet`. -/
theorem interiorMarginSet_def {d : ℕ} (Ω : Opens (Euclid d)) (ε : ℝ) :
    interiorMarginSet Ω ε =
      {x ∈ (Ω : Set (Euclid d)) | ε ≤ Metric.infDist x (frontier (Ω : Set (Euclid d)))} := by rfl

/-- Membership characterization for `interiorMarginSet`. -/
@[simp, grind =]
theorem mem_interiorMarginSet_iff {d : ℕ} (Ω : Opens (Euclid d)) (ε : ℝ) (x : Euclid d) :
    x ∈ interiorMarginSet Ω ε ↔
      x ∈ (Ω : Set (Euclid d)) ∧ ε ≤ Metric.infDist x (frontier (Ω : Set (Euclid d))) := by
  rfl

/-- Measurability of `interiorMarginSet Ω ε`. -/
theorem measurableSet_interiorMarginSet {d : ℕ} (Ω : Opens (Euclid d)) (ε : ℝ) :
    MeasurableSet (interiorMarginSet Ω ε) :=
  Ω.isOpen.measurableSet.inter
    (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable)

/-- Containment `interiorMarginSet Ω ε ⊆ Ω`. -/
theorem interiorMarginSet_subset {d : ℕ} (Ω : Opens (Euclid d)) (ε : ℝ) :
    interiorMarginSet Ω ε ⊆ (Ω : Set (Euclid d)) :=
  fun _ hx ↦ hx.1

/-- Every point `x ∈ interiorMarginSet Ω ε` is separated by at least `ε` from every boundary point
`y ∈ frontier Ω`. -/
theorem le_dist_frontier_of_mem_interiorMarginSet {d : ℕ} {Ω : Opens (Euclid d)} {ε : ℝ}
    {x y : Euclid d} (hx : x ∈ interiorMarginSet Ω ε) (hy : y ∈ frontier (Ω : Set (Euclid d))) :
    ε ≤ dist x y :=
  hx.2.trans (Metric.infDist_le_dist_of_mem hy)

/-- Heterogeneously weighted fundamental-solution boundary trace combination
`Φ_x (α_D / (1 + α_D)) + |∇Φ_x| (1 / (1 + α_D))` in `L²(∂Ω, σ_∂)`. -/
def hrFundSolCombo {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (x : Euclid d) : BoundaryL2 Ω :=
  hrWeightMul Ω ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn)) (Φ x) +
    hrWeightMul Ω ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn)) (gradNormΦ x)

/-- Definitional unfolding of `hrFundSolCombo`. -/
theorem hrFundSolCombo_def {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω) :
    hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ =
      fun x ↦
        hrWeightMul Ω ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn)) (Φ x) +
          hrWeightMul Ω ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn)) (gradNormΦ x) := by rfl

/-- Evaluation of `hrFundSolCombo`. -/
@[simp, grind =]
theorem hrFundSolCombo_apply {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (x : Euclid d) :
    hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x =
      hrWeightMul Ω ΓD hΓD (αd / (1 + αd)) (αn / (1 + αn)) (Φ x) +
        hrWeightMul Ω ΓD hΓD (1 / (1 + αd)) (1 / (1 + αn)) (gradNormΦ x) := by rfl

/-- `L^∞(Ω)` membership of the heterogeneous diagonal weight
`x ↦ χ_{Ω^ε}(x) c_D ‖hrFundSolCombo ... x‖_{L²(∂Ω)}^{-γ}` when the boundary trace combination is
uniformly bounded below by `cLow > 0` on `Ω^ε`. -/
theorem memLp_hrDiagonalWeight {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε cD γ : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) :
    MemLp
      (fun x ↦ (interiorMarginSet Ω ε).indicator
        (fun x ↦ cD * ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖ ^ (-γ)) x)
      ∞ (VolMeasure Ω) := by
  have hm : Measurable (fun x ↦ (interiorMarginSet Ω ε).indicator
      (fun x ↦ cD * ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖ ^ (-γ)) x) :=
    (measurable_const.mul (hmeas.pow_const (-γ))).indicator (measurableSet_interiorMarginSet Ω ε)
  refine memLp_top_of_bound hm.aestronglyMeasurable (|cD| * cLow ^ (-γ))
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ interiorMarginSet Ω ε
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hcLow (hlow x hx) (neg_nonpos.mpr hγ))
      (abs_nonneg cD)
  · rw [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (abs_nonneg cD) (Real.rpow_nonneg hcLow.le _)

/-- Heterogeneous partial-data diagonal weight
`D(x) = c_D ‖Φ_x α_D / (1 + α_D) + |∇Φ_x| / (1 + α_D)‖_{L²(∂Ω)}^{-γ} χ_{Ω^ε}(x)` in `L^∞(Ω)`. -/
def hrDiagonalWeight {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε cD γ : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) : LinftySpace Ω :=
  (memLp_hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow).toLp _

/-- Definitional unfolding of `hrDiagonalWeight`. -/
theorem hrDiagonalWeight_def {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε cD γ : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) :
    hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow =
      (memLp_hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow).toLp _ := by
  rfl

/-- Almost-everywhere evaluation of `hrDiagonalWeight`. -/
theorem coeFn_hrDiagonalWeight {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε cD γ : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) :
    (hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow : Euclid d → ℝ) =ᵐ[
        VolMeasure Ω]
      fun x ↦ (interiorMarginSet Ω ε).indicator
        (fun x ↦ cD * ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖ ^ (-γ)) x :=
  MemLp.coeFn_toLp (memLp_hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow)

/-- Nonnegativity `0 ≤ hrDiagonalWeight ...` in `L^∞(Ω)` when `0 ≤ cD`. -/
theorem hrDiagonalWeight_nonneg {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε : ℝ) {cD γ : ℝ} (hcD : 0 ≤ cD)
    (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) :
    0 ≤ hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow]
    with x hx
  rw [Pi.zero_apply, hx]
  by_cases hmem : x ∈ interiorMarginSet Ω ε
  · rw [indicator_of_mem hmem]
    exact mul_nonneg hcD (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [indicator_of_notMem hmem]

/-- Uniform `L^∞` norm bound `‖hrDiagonalWeight ...‖ ≤ |cD| * cLow ^ (-γ)`. -/
theorem norm_hrDiagonalWeight_le {d : ℕ} (Ω : Opens (Euclid d)) (ΓD : Set (Euclid d))
    (hΓD : MeasurableSet ΓD) (αd αn ε cD γ : ℝ) (Φ gradNormΦ : Euclid d → BoundaryL2 Ω)
    (hmeas : Measurable (fun x ↦ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖))
    {cLow : ℝ} (hγ : 0 ≤ γ) (hcLow : 0 < cLow)
    (hlow : ∀ x ∈ interiorMarginSet Ω ε,
      cLow ≤ ‖hrFundSolCombo Ω ΓD hΓD αd αn Φ gradNormΦ x‖) :
    ‖hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow‖ ≤
      |cD| * cLow ^ (-γ) := by
  refine Lp.norm_top_le_of_ae_bound (mul_nonneg (abs_nonneg cD) (Real.rpow_nonneg hcLow.le _)) ?_
  filter_upwards [coeFn_hrDiagonalWeight Ω ΓD hΓD αd αn ε cD γ Φ gradNormΦ hmeas hγ hcLow hlow]
    with x hx
  rw [hx]
  by_cases hmem : x ∈ interiorMarginSet Ω ε
  · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hcLow (hlow x hmem) (neg_nonpos.mpr hγ))
      (abs_nonneg cD)
  · rw [indicator_of_notMem hmem, norm_zero]
    exact mul_nonneg (abs_nonneg cD) (Real.rpow_nonneg hcLow.le _)

end HeterogeneousDiagonalWeight

end Papers.arxiv_2511_08171
