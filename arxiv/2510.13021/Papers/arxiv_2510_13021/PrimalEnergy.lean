module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.PolygonalPacking
public import Mathlib.Data.EReal.Basic

import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discrete Tresca Primal Energy, Feasibility Cones, and Coercivity

Formalizes in Lean with standard axioms Sections 2.4 and 2.5 (primal variational formulation and
Proposition 2 existence/coercivity analysis) of `arXiv:2510.13021` (*"Computation of stresses in
jammed packings modeled with Tresca friction"*):
1. Boundary Hausdorff averages, Tresca pair energy, external work, primal energy, feasibility
   cones, and geometric Slater witnesses (Section 2.4).
2. Extended convex primal energy, literal Proposition 2 existence and translational vacuity
   (`not_tendsto_primalEnergy_cobounded_atTop`), repaired existence on zero-mean feasible cones
   under zero net boundary load, and homogeneous compression coercivity on `twoCellSquareMesh` and
   `fourCellSquareMesh` (Section 2.5).

## Main declarations

* Section 2.4: `PolygonalPackingMesh.euclideanHausdorffMeasure_edgeSegment`, `edgeAvgLoad`,
  `pairEnergy`, `externalWork`, `primalEnergy`, `IsNonInterpenetrating`, `HasZeroMeanDisp`,
  `IsPrimalFeasible`, `IsPrimalMinimizer`, `exists_strict_isPrimalFeasible`.
* Section 2.5: `nonnegIndicator`, `extendedPrimalEnergy`,
  `exists_minimizer_extendedPrimalEnergy_of_cobounded`, `not_tendsto_primalEnergy_cobounded_atTop`,
  `exists_isPrimalMinimizer_of_tendsto_feasible`, `unitSquareOutwardNormal`,
  `tendsto_primalEnergy_twoCell_homogeneousCompression`,
  `tendsto_primalEnergy_fourCell_homogeneousCompression`.

## Formalization Notes

* Proposition 2: global coercivity on `CellDisp` fails on every nonempty
  mesh (`not_tendsto_primalEnergy_cobounded_atTop`), and `IsNonInterpenetrating` is a proper cone
  when $\mathcal{E}^i \neq \emptyset$. Coercivity on `IsPrimalFeasible` plus zero net boundary
  load restores existence.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Module Set TopologicalSpace Filter
open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2510_13021

noncomputable section

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
variable (M : PolygonalPackingMesh Cell Edge)

/-! ### Section 2.4: Boundary Edge Hausdorff Averages & Primal Energy -/

private def edgeParam (e : Edge) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  M.edgeStart e + t • ((M.edgeLen e)⁻¹ • (M.edgeEnd e - M.edgeStart e))

private lemma edgeParam_isometry (e : Edge) : Isometry (M.edgeParam e) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  have hlen := M.edgeLen_pos e
  have hnorm : ‖M.edgeEnd e - M.edgeStart e‖ = M.edgeLen e := by rw [← dist_eq_norm', edgeLen_def]
  have hsub : M.edgeParam e s - M.edgeParam e t =
      (s - t) • ((M.edgeLen e)⁻¹ • (M.edgeEnd e - M.edgeStart e)) := by
    simp only [edgeParam]; module
  rw [dist_eq_norm, hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm,
    abs_of_pos (inv_pos.mpr hlen), inv_mul_cancel₀ hlen.ne', mul_one, Real.dist_eq]

private lemma edgeParam_image_Icc (e : Edge) :
    M.edgeParam e '' Icc 0 (M.edgeLen e) = M.edgeSegment e := by
  have hlen := M.edgeLen_pos e
  ext x; rw [mem_image, edgeSegment_def, segment_eq_image]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t / M.edgeLen e, ⟨div_nonneg ht0 hlen.le, (div_le_one hlen).mpr ht1⟩,
      by simp only [edgeParam, div_eq_mul_inv]; module⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨s * M.edgeLen e, ⟨mul_nonneg hs0 hlen.le, mul_le_of_le_one_left hlen.le hs1⟩,
      by simp only [edgeParam, smul_smul, mul_assoc, mul_inv_cancel₀ hlen.ne', mul_one]; module⟩

private lemma edgeParam_image_Ioo (e : Edge) :
    M.edgeParam e '' Ioo 0 (M.edgeLen e) = openSegment ℝ (M.edgeStart e) (M.edgeEnd e) := by
  have hlen := M.edgeLen_pos e
  ext x; rw [mem_image, openSegment_eq_image]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t / M.edgeLen e, ⟨div_pos ht0 hlen, (div_lt_one hlen).mpr ht1⟩,
      by simp only [edgeParam, div_eq_mul_inv]; module⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨s * M.edgeLen e, ⟨mul_pos hs0 hlen, (mul_lt_iff_lt_one_left hlen).mpr hs1⟩,
      by simp only [edgeParam, smul_smul, mul_assoc, mul_inv_cancel₀ hlen.ne', mul_one]; module⟩

/-- Exact $1$-dimensional Euclidean Hausdorff measure of a mesh edge segment. -/
theorem euclideanHausdorffMeasure_edgeSegment (e : Edge) :
    μHE[1] (M.edgeSegment e) = ENNReal.ofReal (M.edgeLen e) := by
  rw [← M.edgeParam_image_Icc e, (M.edgeParam_isometry e).euclideanHausdorffMeasure_image,
    ← Module.finrank_self ℝ, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc,
    sub_zero]

/-- Real $1$-dimensional Euclidean Hausdorff measure of a mesh edge segment equals `M.edgeLen e`. -/
theorem real_euclideanHausdorffMeasure_edgeSegment (e : Edge) :
    (μHE[1]).real (M.edgeSegment e) = M.edgeLen e := by
  rw [Measure.real, M.euclideanHausdorffMeasure_edgeSegment e,
    ENNReal.toReal_ofReal (M.edgeLen_pos e).le]

/-- Boundary edge Hausdorff average $\mathbf{g}_e := |e|^{-1} \int_e \mathbf{g}\, d\mathcal{H}^1$.
-/
def edgeAvgLoad (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (e : Edge) :
    EuclideanSpace ℝ (Fin 2) := (M.edgeLen e)⁻¹ • ∫ x in M.edgeSegment e, g x ∂μHE[1]

/-- Definitional unfolding of `edgeAvgLoad`. -/
theorem edgeAvgLoad_def (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (e : Edge) :
    M.edgeAvgLoad g e = (M.edgeLen e)⁻¹ • ∫ x in M.edgeSegment e, g x ∂μHE[1] := rfl

/-- Clearing the length factor: $|e|\,\mathbf{g}_e = \int_e \mathbf{g}\, d\mathcal{H}^1$. -/
theorem edgeLen_smul_edgeAvgLoad (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (e : Edge) : M.edgeLen e • M.edgeAvgLoad g e = ∫ x in M.edgeSegment e, g x ∂μHE[1] := by
  rw [edgeAvgLoad_def, smul_smul, mul_inv_cancel₀ (M.edgeLen_pos e).ne', one_smul]

/-- The Hausdorff average of a constant load $\mathbf{v}$ on any mesh edge equals $\mathbf{v}$. -/
theorem edgeAvgLoad_const (v : EuclideanSpace ℝ (Fin 2)) (e : Edge) :
    M.edgeAvgLoad (fun _ ↦ v) e = v := by
  rw [edgeAvgLoad_def, setIntegral_const, M.real_euclideanHausdorffMeasure_edgeSegment e, smul_smul,
    inv_mul_cancel₀ (M.edgeLen_pos e).ne', one_smul]

/-- If `g` agrees with `v` on the open edge segment, then `M.edgeAvgLoad g e = v`. -/
theorem edgeAvgLoad_eq_of_eqOn_openSegment
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {e : Edge}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ x ∈ openSegment ℝ (M.edgeStart e) (M.edgeEnd e), g x = v) :
    M.edgeAvgLoad g e = v := by
  have hmeas : MeasurableSet (M.edgeSegment e) := by
    rw [← M.edgeParam_image_Icc e]
    exact (isCompact_Icc.image (M.edgeParam_isometry e).continuous).measurableSet
  have hdiff : M.edgeSegment e \ openSegment ℝ (M.edgeStart e) (M.edgeEnd e) ⊆
      ({M.edgeStart e, M.edgeEnd e} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x ⟨hx_seg, hx_open⟩
    rw [← M.edgeParam_image_Icc e] at hx_seg; rw [← M.edgeParam_image_Ioo e] at hx_open
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx_seg
    rcases eq_or_lt_of_le ht0 with rfl | h0
    · left; simp [edgeParam]
    · right
      have ht_eq : t = M.edgeLen e :=
        le_antisymm ht1 (le_of_not_gt fun h ↦ hx_open ⟨t, ⟨h0, h⟩, rfl⟩)
      subst ht_eq; simp [edgeParam, smul_smul, mul_inv_cancel₀ (M.edgeLen_pos e).ne']
  have hnull_pair : μHE[1] ({M.edgeStart e, M.edgeEnd e} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    have hsing : ∀ p : EuclideanSpace ℝ (Fin 2), μH[(1 : ℝ)] ({p} : Set _) = 0 := fun p ↦
      (Measure.hausdorffMeasure_zero_or_top (zero_lt_one' ℝ) {p}).resolve_right
        (by rw [Measure.hausdorffMeasure_zero_singleton]; simp)
    have h0 : μH[(1 : ℝ)] ({M.edgeStart e, M.edgeEnd e} : Set _) = 0 :=
      nonpos_iff_eq_zero.mp
        ((Set.insert_eq (M.edgeStart e) {M.edgeEnd e} ▸ measure_union_le _ _).trans
          (by rw [hsing, hsing, add_zero]))
    simp [Measure.euclideanHausdorffMeasure_def, h0]
  have hae : ∀ᵐ x ∂μHE[1], x ∈ M.edgeSegment e → g x = v := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff hnull_pair)] with x hx hseg
    by_cases hopen : x ∈ openSegment ℝ (M.edgeStart e) (M.edgeEnd e)
    · exact hg x hopen
    · exact False.elim (hx ⟨hseg, hopen⟩)
  rw [edgeAvgLoad_def, setIntegral_congr_ae hmeas hae, ← edgeAvgLoad_def, M.edgeAvgLoad_const v e]

/-- Pairwise Tresca friction energy $E_e(\mathbf{u}) = s_T |e| |\langle [\mathbf{u}]_e,
\mathbf{t}_e\rangle|$. -/
def pairEnergy (s_T : ℝ) (e : Edge) (u : M.CellDisp) : ℝ :=
  s_T * M.edgeLen e * |⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ|

/-- Definitional unfolding of `pairEnergy`. -/
theorem pairEnergy_def (s_T : ℝ) (e : Edge) (u : M.CellDisp) :
    M.pairEnergy s_T e u = s_T * M.edgeLen e * |⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ| := rfl

/-- Work of external boundary loads $E_{\mathrm{ext}}(\mathbf{u}) =
\sum_{e \in \mathcal{E}^\partial} |e| \langle \mathbf{g}_e, \mathbf{R}_e(\mathbf{u})\rangle$. -/
def externalWork [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) : ℝ :=
  ∑ e ∈ M.boundaryEdges, M.edgeLen e * ⟪M.edgeAvgLoad g e, M.bdryReconstruct e u⟫_ℝ

/-- Definitional unfolding of `externalWork`. -/
theorem externalWork_def [DecidableEq Edge]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.externalWork g u =
      ∑ e ∈ M.boundaryEdges, M.edgeLen e * ⟪M.edgeAvgLoad g e, M.bdryReconstruct e u⟫_ℝ := rfl

/-- Total discrete Tresca primal energy $E(\mathbf{u}) = \sum_{e \in \mathcal{E}^i}
E_e(\mathbf{u}) - E_{\mathrm{ext}}(\mathbf{u})$. -/
def primalEnergy [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) : ℝ :=
  (∑ e ∈ M.interiorEdges, M.pairEnergy s_T e u) - M.externalWork g u

/-- Definitional unfolding of `primalEnergy`. -/
theorem primalEnergy_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.primalEnergy s_T g u =
      (∑ e ∈ M.interiorEdges, M.pairEnergy s_T e u) - M.externalWork g u := rfl

private lemma continuous_cellProj (c : Cell) : Continuous (fun u : M.CellDisp ↦ u c) :=
  PiLp.continuous_apply 2 (fun _ : Cell ↦ EuclideanSpace ℝ (Fin 2)) c

private lemma continuous_edgeJump (e : Edge) : Continuous (fun u : M.CellDisp ↦ M.edgeJump e u) :=
  (continuous_cellProj M (M.plusCell e)).sub (continuous_cellProj M (M.minusCell e))

/-- Continuity of `primalEnergy` on `M.CellDisp`. -/
theorem continuous_primalEnergy [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Continuous (M.primalEnergy s_T g) :=
  (continuous_finset_sum _ fun e _ ↦
    continuous_const.mul ((continuous_edgeJump M e).inner continuous_const).abs).sub
    (continuous_finset_sum _ fun e _ ↦
      continuous_const.mul (continuous_const.inner (continuous_cellProj M (M.bdryCell e))))

/-- `primalEnergy` vanishes at zero displacement. -/
@[simp] theorem primalEnergy_zero [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : M.primalEnergy s_T g 0 = 0 := by
  simp [primalEnergy_def, pairEnergy_def, externalWork_def]

/-- Positive $1$-homogeneity of `primalEnergy`. -/
theorem primalEnergy_smul_of_nonneg [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t)
    (u : M.CellDisp) : M.primalEnergy s_T g (t • u) = t * M.primalEnergy s_T g u := by
  have hj : ∀ e, M.edgeJump e (t • u) = t • M.edgeJump e u := fun e ↦ by
    simp [edgeJump_apply, smul_sub]
  have hb : ∀ e, M.bdryReconstruct e (t • u) = t • M.bdryReconstruct e u := fun e ↦ by
    simp [bdryReconstruct_apply]
  simp only [primalEnergy_def, pairEnergy_def, externalWork_def, hj, hb, real_inner_smul_left,
    real_inner_smul_right, abs_mul, abs_of_nonneg ht]
  simp_rw [show ∀ e, s_T * M.edgeLen e * (t * |⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ|) =
      t * (s_T * M.edgeLen e * |⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ|) by intro; ring,
    show ∀ e, M.edgeLen e * (t * ⟪M.edgeAvgLoad g e, M.bdryReconstruct e u⟫_ℝ) =
      t * (M.edgeLen e * ⟪M.edgeAvgLoad g e, M.bdryReconstruct e u⟫_ℝ) by intro; ring,
    ← Finset.mul_sum, mul_sub]

/-- Subadditivity of `primalEnergy` when $0 \le s_T$. -/
theorem primalEnergy_add_le [DecidableEq Edge] {s_T : ℝ} (hs : 0 ≤ s_T)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u v : M.CellDisp) :
    M.primalEnergy s_T g (u + v) ≤ M.primalEnergy s_T g u + M.primalEnergy s_T g v := by
  have hj : ∀ e, M.edgeJump e (u + v) = M.edgeJump e u + M.edgeJump e v := fun e ↦ by
    simp [edgeJump_apply]; abel
  have hsum_le : ∑ e ∈ M.interiorEdges, M.pairEnergy s_T e (u + v) ≤
      (∑ e ∈ M.interiorEdges, M.pairEnergy s_T e u) +
        ∑ e ∈ M.interiorEdges, M.pairEnergy s_T e v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [pairEnergy_def, hj, inner_add_left]
    linarith [mul_le_mul_of_nonneg_left
      (abs_add_le ⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ ⟪M.edgeJump e v, M.edgeTangent e⟫_ℝ)
      (mul_nonneg hs (M.edgeLen_pos e).le)]
  have hext : M.externalWork g (u + v) = M.externalWork g u + M.externalWork g v := by
    simp only [externalWork_def, bdryReconstruct_apply, PiLp.add_apply, inner_add_right, mul_add,
      Finset.sum_add_distrib]
  rw [primalEnergy_def, primalEnergy_def, primalEnergy_def, hext]; linarith

/-- Convexity of `primalEnergy` on `M.CellDisp` for $0 \le s_T$. -/
theorem convexOn_primalEnergy [DecidableEq Edge] {s_T : ℝ} (hs : 0 ≤ s_T)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (M.primalEnergy s_T g) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul, M.primalEnergy_smul_of_nonneg s_T g ha u,
    M.primalEnergy_smul_of_nonneg s_T g hb v] using M.primalEnergy_add_le hs g (a • u) (b • v)

/-- Non-interpenetration constraint $\forall e \in \mathcal{E}^i,\ 0 \le \langle [\mathbf{u}]_e,
\mathbf{n}_e\rangle$. -/
def IsNonInterpenetrating (u : M.CellDisp) : Prop :=
  ∀ e ∈ M.interiorEdges, 0 ≤ ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ

/-- Definitional unfolding of `IsNonInterpenetrating`. -/
theorem isNonInterpenetrating_def (u : M.CellDisp) :
    M.IsNonInterpenetrating u = ∀ e ∈ M.interiorEdges, 0 ≤ ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := rfl

/-- Zero-mean displacement constraint $\sum_{c \in \mathcal{M}} \mathbf{u}_c = 0$. -/
def HasZeroMeanDisp (u : M.CellDisp) : Prop := ∑ c : Cell, u c = 0

/-- Definitional unfolding of `HasZeroMeanDisp`. -/
theorem hasZeroMeanDisp_def (u : M.CellDisp) :
    M.HasZeroMeanDisp u = (∑ c : Cell, u c = 0) := rfl

/-- Primal feasibility predicate combining non-interpenetration and zero mean displacement. -/
def IsPrimalFeasible (u : M.CellDisp) : Prop := M.IsNonInterpenetrating u ∧ M.HasZeroMeanDisp u

/-- Definitional unfolding of `IsPrimalFeasible`. -/
theorem isPrimalFeasible_def (u : M.CellDisp) :
    M.IsPrimalFeasible u = (M.IsNonInterpenetrating u ∧ M.HasZeroMeanDisp u) := rfl

/-- Global optimality predicate for the constrained primal problem. -/
def IsPrimalMinimizer [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) : Prop :=
  M.IsPrimalFeasible u ∧ ∀ v : M.CellDisp, M.IsPrimalFeasible v →
    M.primalEnergy s_T g u ≤ M.primalEnergy s_T g v

/-- Definitional unfolding of `IsPrimalMinimizer`. -/
theorem isPrimalMinimizer_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.IsPrimalMinimizer s_T g u = (M.IsPrimalFeasible u ∧
      ∀ v : M.CellDisp, M.IsPrimalFeasible v →
        M.primalEnergy s_T g u ≤ M.primalEnergy s_T g v) := rfl

/-- Zero displacement is non-interpenetrating. -/
theorem isNonInterpenetrating_zero : M.IsNonInterpenetrating 0 := by
  intro e _; simp [edgeJump_apply]

/-- Zero displacement is primal feasible. -/
theorem isPrimalFeasible_zero : M.IsPrimalFeasible 0 :=
  ⟨M.isNonInterpenetrating_zero, by simp [hasZeroMeanDisp_def]⟩

/-- The non-interpenetration cone `{u | M.IsNonInterpenetrating u}` is closed in `M.CellDisp`. -/
theorem isClosed_isNonInterpenetrating : IsClosed {u : M.CellDisp | M.IsNonInterpenetrating u} := by
  rw [show {u : M.CellDisp | M.IsNonInterpenetrating u} =
      ⋂ e ∈ M.interiorEdges, {u : M.CellDisp | 0 ≤ ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ} from by
    ext u; simp [isNonInterpenetrating_def]]
  exact isClosed_biInter fun e _ ↦
    isClosed_le continuous_const ((continuous_edgeJump M e).inner continuous_const)

/-- The non-interpenetration cone `{u | M.IsNonInterpenetrating u}` is convex. -/
theorem convex_isNonInterpenetrating : Convex ℝ {u : M.CellDisp | M.IsNonInterpenetrating u} := by
  intro u hu v hv a b ha hb _ e he
  have hj : M.edgeJump e (a • u + b • v) = a • M.edgeJump e u + b • M.edgeJump e v := by
    simp only [edgeJump_apply, PiLp.add_apply, PiLp.smul_apply]; module
  rw [hj, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha (hu e he)) (mul_nonneg hb (hv e he))

/-- The non-interpenetration set is invariant under positive scalar multiplication. -/
theorem isNonInterpenetrating_smul {u : M.CellDisp} (hu : M.IsNonInterpenetrating u)
    {t : ℝ} (ht : 0 ≤ t) : M.IsNonInterpenetrating (t • u) := fun e he ↦ by
  have hj : M.edgeJump e (t • u) = t • M.edgeJump e u := by simp [edgeJump_apply, smul_sub]
  rw [hj, real_inner_smul_left]; exact mul_nonneg ht (hu e he)

/-- The zero-mean subspace `{u | M.HasZeroMeanDisp u}` is closed. -/
theorem isClosed_hasZeroMeanDisp : IsClosed {u : M.CellDisp | M.HasZeroMeanDisp u} :=
  isClosed_eq (continuous_finset_sum _ fun c _ ↦ continuous_cellProj M c) continuous_const

/-- The primal feasible cone `{u | M.IsPrimalFeasible u}` is closed. -/
theorem isClosed_isPrimalFeasible : IsClosed {u : M.CellDisp | M.IsPrimalFeasible u} :=
  M.isClosed_isNonInterpenetrating.inter M.isClosed_hasZeroMeanDisp

/-- Convexity of the primal feasible cone `{u | M.IsPrimalFeasible u}`. -/
theorem convex_isPrimalFeasible : Convex ℝ {u : M.CellDisp | M.IsPrimalFeasible u} := by
  have h2 : Convex ℝ {u : M.CellDisp | M.HasZeroMeanDisp u} := fun u hu v hv a b _ _ _ ↦ by
    change ∑ c : Cell, (a • u + b • v) c = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [show ∑ c : Cell, u c = 0 from hu, show ∑ c : Cell, v c = 0 from hv]; simp
  simpa [Set.inter_def, isPrimalFeasible_def] using M.convex_isNonInterpenetrating.inter h2

/-- Geometric Slater separation: the radial cell-center field `c ↦ M.cellCenter c` strictly
separates all internal edges. -/
theorem inner_edgeJump_radial_pos (e : Edge) (he : e ∈ M.interiorEdges) :
    0 < ⟪M.edgeJump e (WithLp.toLp 2 M.cellCenter), M.edgeNormal e⟫_ℝ := by
  obtain ⟨im, him⟩ := (M.mem_cellEdge_interior_iff he (M.minusCell e)).mpr (Or.inl rfl)
  obtain ⟨ip, hip⟩ := (M.mem_cellEdge_interior_iff he (M.plusCell e)).mpr (Or.inr rfl)
  have h_orth : ∀ (c : Cell) (i : Fin (M.numVertices c)),
      segment ℝ (M.edgeStart e) (M.edgeEnd e) = (M.cellPolygon c).edgeSet ℝ i →
      ⟪(M.cellPolygon c).edgeVec i, M.edgeNormal e⟫_ℝ = 0 →
      ⟪M.edgeStart e - (M.cellPolygon c) i, M.edgeNormal e⟫_ℝ = 0 := fun c i hseg hperp ↦ by
    have hm := hseg ▸ left_mem_segment ℝ (M.edgeStart e) (M.edgeEnd e)
    rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image] at hm
    obtain ⟨t, _, ht⟩ := hm
    rw [show M.edgeStart e - (M.cellPolygon c) i = t • (M.cellPolygon c).edgeVec i by
      rw [← ht, Polygon.edgeVec_def, vsub_eq_sub]; module, real_inner_smul_left, hperp, mul_zero]
  have h_orth_m := h_orth (M.minusCell e) im
    (by have h := M.edgeSegment_cellEdge (M.minusCell e) im; rwa [him] at h)
    (by rw [← M.outwardNormal_minusCell he im him]; exact inner_edgeVec_polygonOutwardNormal _ _)
  have h_orth_p := h_orth (M.plusCell e) ip
    (by have h := M.edgeSegment_cellEdge (M.plusCell e) ip; rwa [hip] at h)
    (by
      have hp := inner_edgeVec_polygonOutwardNormal (M.cellPolygon (M.plusCell e)) ip
      rwa [M.outwardNormal_plusCell he ip hip, inner_neg_right, neg_eq_zero] at hp)
  have hm_neg := inner_sub_polygonOutwardNormal_neg_of_mem_interior
    (M.cell_strictlyPosConvex (M.minusCell e)) (M.cellCenter_mem_interior (M.minusCell e)) im
  rw [M.outwardNormal_minusCell he im him] at hm_neg
  have hp_neg := inner_sub_polygonOutwardNormal_neg_of_mem_interior
    (M.cell_strictlyPosConvex (M.plusCell e)) (M.cellCenter_mem_interior (M.plusCell e)) ip
  rw [M.outwardNormal_plusCell he ip hip, inner_neg_right, neg_lt_zero] at hp_neg
  have hjm : M.edgeJump e (WithLp.toLp 2 M.cellCenter) =
      ((M.cellCenter (M.plusCell e) - (M.cellPolygon (M.plusCell e)) ip) -
        (M.edgeStart e - (M.cellPolygon (M.plusCell e)) ip)) -
      ((M.cellCenter (M.minusCell e) - (M.cellPolygon (M.minusCell e)) im) -
        (M.edgeStart e - (M.cellPolygon (M.minusCell e)) im)) := by
    simp only [edgeJump_apply]; abel
  have h1 : ⟪(M.cellCenter (M.plusCell e) - (M.cellPolygon (M.plusCell e)) ip) -
      (M.edgeStart e - (M.cellPolygon (M.plusCell e)) ip), M.edgeNormal e⟫_ℝ =
      ⟪M.cellCenter (M.plusCell e) - (M.cellPolygon (M.plusCell e)) ip, M.edgeNormal e⟫_ℝ := by
    rw [inner_sub_left, h_orth_p, sub_zero]
  have h2 : ⟪(M.cellCenter (M.minusCell e) - (M.cellPolygon (M.minusCell e)) im) -
      (M.edgeStart e - (M.cellPolygon (M.minusCell e)) im), M.edgeNormal e⟫_ℝ =
      ⟪M.cellCenter (M.minusCell e) - (M.cellPolygon (M.minusCell e)) im, M.edgeNormal e⟫_ℝ := by
    rw [inner_sub_left, h_orth_m, sub_zero]
  rw [hjm, inner_sub_left, h1, h2]; linarith

/-- Centered geometric Slater witness: subtracting the mean cell center yields a primal-feasible
displacement with strictly positive normal jump across every internal edge. -/
theorem exists_strict_isPrimalFeasible [Nonempty Cell] :
    ∃ u : M.CellDisp, M.HasZeroMeanDisp u ∧
      ∀ e ∈ M.interiorEdges, 0 < ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := by
  let avg : EuclideanSpace ℝ (Fin 2) := ((Fintype.card Cell : ℝ)⁻¹) • ∑ c : Cell, M.cellCenter c
  let u : M.CellDisp := WithLp.toLp 2 fun c ↦ M.cellCenter c - avg
  refine ⟨u, ?_, fun e he ↦ ?_⟩
  · change ∑ c : Cell, (M.cellCenter c - avg) = 0
    have hcard : (Fintype.card Cell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [avg, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  · rw [show M.edgeJump e u = M.edgeJump e (WithLp.toLp 2 M.cellCenter) from by
      simp only [edgeJump_apply, u]; abel]
    exact M.inner_edgeJump_radial_pos e he

/-- Whenever $\mathcal{E}^i \neq \emptyset$, the non-interpenetration cone is a proper convex cone
rather than a vector subspace. -/
theorem not_subspace_isNonInterpenetrating (hne : M.interiorEdges.Nonempty) :
    ∃ u : M.CellDisp, M.IsNonInterpenetrating u ∧ ¬ M.IsNonInterpenetrating (-u) := by
  obtain ⟨e, he⟩ := hne
  refine ⟨WithLp.toLp 2 M.cellCenter, fun e' he' ↦ (M.inner_edgeJump_radial_pos e' he').le,
    fun hneg ↦ ?_⟩
  have h1 := M.inner_edgeJump_radial_pos e he; have h2 := hneg e he
  rw [show M.edgeJump e (-WithLp.toLp 2 M.cellCenter) =
      -M.edgeJump e (WithLp.toLp 2 M.cellCenter) from by
    simp only [edgeJump_apply, PiLp.neg_apply]; abel, inner_neg_left] at h2
  linarith

end PolygonalPackingMesh

/-! ### Section 2.5: Extended Convex Energy & Proposition 2 Analysis -/

/-- Extended-real nonnegativity indicator $I(x) = 0$ if $0 \le x$ and $+\infty$ if $x < 0$. -/
def nonnegIndicator (x : ℝ) : EReal := if 0 ≤ x then 0 else ⊤

/-- Definitional unfolding of `nonnegIndicator`. -/
theorem nonnegIndicator_def (x : ℝ) : nonnegIndicator x = if 0 ≤ x then 0 else ⊤ := rfl

/-- Zero value of `nonnegIndicator` on nonnegative inputs. -/
@[simp] theorem nonnegIndicator_of_nonneg {x : ℝ} (hx : 0 ≤ x) : nonnegIndicator x = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Infinite value of `nonnegIndicator` on negative inputs. -/
@[simp] theorem nonnegIndicator_of_neg {x : ℝ} (hx : x < 0) : nonnegIndicator x = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hx h)

private lemma nonnegIndicator_ne_bot (x : ℝ) : nonnegIndicator x ≠ ⊥ := by
  unfold nonnegIndicator; split_ifs <;> simp

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
variable (M : PolygonalPackingMesh Cell Edge)

/-- Extended convex primal energy $\mathtt{E}(\mathbf{u}) = E(\mathbf{u}) +
\sum_{e \in \mathcal{E}^i} I(\langle [\mathbf{u}]_e, \mathbf{n}_e\rangle)$. -/
def extendedPrimalEnergy [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) : EReal :=
  (M.primalEnergy s_T g u : EReal) +
    ∑ e ∈ M.interiorEdges, nonnegIndicator ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ

/-- Definitional unfolding of `extendedPrimalEnergy`. -/
theorem extendedPrimalEnergy_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.extendedPrimalEnergy s_T g u = (M.primalEnergy s_T g u : EReal) +
      ∑ e ∈ M.interiorEdges, nonnegIndicator ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := rfl

/-- On non-interpenetrating displacements, `extendedPrimalEnergy` equals `(primalEnergy : EReal)`.
-/
theorem extendedPrimalEnergy_of_isNonInterpenetrating [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {u : M.CellDisp}
    (hu : M.IsNonInterpenetrating u) :
    M.extendedPrimalEnergy s_T g u = (M.primalEnergy s_T g u : EReal) := by
  rw [extendedPrimalEnergy_def,
    Finset.sum_eq_zero (fun e he ↦ nonnegIndicator_of_nonneg (hu e he)), add_zero]

/-- On interpenetrating displacements, `extendedPrimalEnergy` equals `⊤`. -/
theorem extendedPrimalEnergy_of_not_isNonInterpenetrating [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {u : M.CellDisp}
    (hu : ¬ M.IsNonInterpenetrating u) : M.extendedPrimalEnergy s_T g u = ⊤ := by
  have hex : ∃ e ∈ M.interiorEdges, ¬ 0 ≤ ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := by
    simpa [isNonInterpenetrating_def] using hu
  obtain ⟨e₀, he₀, hlt⟩ := hex
  classical
  have hsum : (∑ e ∈ M.interiorEdges, nonnegIndicator ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ) = ⊤ := by
    rw [← Finset.add_sum_erase M.interiorEdges
      (fun e ↦ nonnegIndicator ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ) he₀,
      nonnegIndicator_of_neg (lt_of_not_ge hlt), EReal.top_add_of_ne_bot]
    exact Finset.sum_induction _ (fun x : EReal ↦ x ≠ ⊥)
      (fun a b ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp)
      fun _ _ ↦ nonnegIndicator_ne_bot _
  rw [extendedPrimalEnergy_def, hsum, EReal.coe_add_top]

/-- Piecewise representation of `extendedPrimalEnergy`. -/
theorem extendedPrimalEnergy_eq_ite [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp)
    [Decidable (M.IsNonInterpenetrating u)] :
    M.extendedPrimalEnergy s_T g u =
      if M.IsNonInterpenetrating u then (M.primalEnergy s_T g u : EReal) else ⊤ := by
  split_ifs with h
  · exact M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g h
  · exact M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g h

/-- Unconstrained existence under global coercivity of $E$ on `M.CellDisp`: $\mathtt{E}$ attains
a global minimizer. -/
theorem exists_minimizer_extendedPrimalEnergy_of_cobounded [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hcoerc : Tendsto (M.primalEnergy s_T g) (Bornology.cobounded M.CellDisp) atTop) :
    ∃ u : M.CellDisp, ∀ v : M.CellDisp,
      M.extendedPrimalEnergy s_T g u ≤ M.extendedPrimalEnergy s_T g v := by
  obtain ⟨u, hu, hmin⟩ := (M.continuous_primalEnergy s_T g).continuousOn.exists_isMinOn'
    M.isClosed_isNonInterpenetrating M.isNonInterpenetrating_zero
    (((hcoerc.mono_left Metric.cobounded_eq_cocompact.ge).eventually_ge_atTop
      (M.primalEnergy s_T g 0)).filter_mono inf_le_left)
  refine ⟨u, fun v ↦ ?_⟩
  rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hu]
  by_cases hv : M.IsNonInterpenetrating v
  · rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hv, EReal.coe_le_coe_iff]
    exact hmin hv
  · rw [M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g hv]; exact le_top

private lemma edgeJump_const (e : Edge) (w : EuclideanSpace ℝ (Fin 2)) :
    M.edgeJump e (WithLp.toLp 2 fun _ : Cell ↦ w) = 0 := by simp [edgeJump_apply]

private lemma primalEnergy_const [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    M.primalEnergy s_T g (WithLp.toLp 2 fun _ : Cell ↦ w) =
      -⟪∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e, w⟫_ℝ := by
  simp only [primalEnergy_def, pairEnergy_def, externalWork_def, edgeJump_const, inner_zero_left,
    abs_zero, mul_zero, Finset.sum_const_zero, zero_sub, bdryReconstruct_apply]
  congr 1; rw [sum_inner]
  exact Finset.sum_congr rfl fun e _ ↦ (real_inner_smul_left _ _ _).symm

/-- Translational non-coercivity: for **every** nonempty mesh, $s_T$, and $\mathbf{g}$,
`M.primalEnergy s_T g` fails to tend to $+\infty$ along `Bornology.cobounded`. -/
theorem not_tendsto_primalEnergy_cobounded_atTop [DecidableEq Edge] [Nonempty Cell]
    (s_T : ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ Tendsto (M.primalEnergy s_T g) (Bornology.cobounded M.CellDisp) atTop := by
  intro hcoerc
  set L : EuclideanSpace ℝ (Fin 2) := ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e
  obtain ⟨w, hw_ne, hwL⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ 0 ≤ ⟪L, w⟫_ℝ := by
    by_cases hL : L = 0
    · exact ⟨!₂[1, 0], fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0,
        by simp [hL]⟩
    · exact ⟨L, hL, real_inner_self_nonneg⟩
  obtain ⟨R, _, hR⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : M.CellDisp)).eventually_iff.mp
      (hcoerc (Ici_mem_atTop 1))
  let w_disp : M.CellDisp := WithLp.toLp 2 fun _ : Cell ↦ w
  have hw_pos : 0 < ‖w_disp‖ := by
    obtain ⟨c₀⟩ := ‹Nonempty Cell›
    exact norm_pos_iff.mpr fun h0 ↦ hw_ne (congrArg (fun f : M.CellDisp ↦ f c₀) h0)
  let t : ℝ := max 1 ((R + 1) / ‖w_disp‖)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u : M.CellDisp := WithLp.toLp 2 fun _ : Cell ↦ t • w
  have hu_ge : R < ‖u‖ := by
    rw [show u = t • w_disp from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((R + 1) / ‖w_disp‖)) hw_pos.le
    rw [div_mul_cancel₀ _ hw_pos.ne'] at hmul; linarith
  have h1 : 1 ≤ M.primalEnergy s_T g u := hR (by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_compl_iff]; exact hu_ge)
  rw [M.primalEnergy_const, real_inner_smul_right] at h1; linarith [mul_nonneg ht_pos.le hwL]

/-- Existence of a primal minimizer under coercivity of $E$ on the constrained feasible set
`{v | M.IsPrimalFeasible v}`. -/
theorem exists_isPrimalMinimizer_of_tendsto_feasible [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hcoerc : Tendsto (fun u : {v : M.CellDisp // M.IsPrimalFeasible v} ↦
      M.primalEnergy s_T g u.1) (Bornology.cobounded _) atTop) :
    ∃ u : M.CellDisp, M.IsPrimalMinimizer s_T g u := by
  let _ : ProperSpace {v : M.CellDisp // M.IsPrimalFeasible v} :=
    ProperSpace.of_isClosed M.isClosed_isPrimalFeasible
  let _ : Nonempty {v : M.CellDisp // M.IsPrimalFeasible v} := ⟨⟨0, M.isPrimalFeasible_zero⟩⟩
  obtain ⟨u, hu⟩ := ((M.continuous_primalEnergy s_T g).comp continuous_subtype_val).exists_forall_le
    (hcoerc.mono_left Metric.cobounded_eq_cocompact.ge)
  exact ⟨u.1, u.2, fun v hv ↦ hu ⟨v, hv⟩⟩

/-- Translation-shift formula for `primalEnergy` under uniform cell shift `w`. -/
theorem primalEnergy_add_const [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp)
    (w : EuclideanSpace ℝ (Fin 2)) :
    M.primalEnergy s_T g (u + WithLp.toLp 2 fun _ : Cell ↦ w) =
      M.primalEnergy s_T g u - ⟪∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e, w⟫_ℝ := by
  have hj : ∀ e, M.edgeJump e (u + WithLp.toLp 2 fun _ : Cell ↦ w) = M.edgeJump e u := fun e ↦ by
    simp only [edgeJump_apply, PiLp.add_apply]; abel
  have hext : M.externalWork g (u + WithLp.toLp 2 fun _ : Cell ↦ w) =
      M.externalWork g u + ⟪∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e, w⟫_ℝ := by
    simp only [externalWork_def, bdryReconstruct_apply, PiLp.add_apply, inner_add_right, mul_add,
      Finset.sum_add_distrib]
    congr 1; rw [sum_inner]
    exact Finset.sum_congr rfl fun e _ ↦ (real_inner_smul_left _ _ _).symm
  simp only [primalEnergy_def, pairEnergy_def, hj, hext]; ring

/-- When net boundary load vanishes, `primalEnergy` is invariant under uniform translations. -/
theorem primalEnergy_add_const_of_netLoad_zero [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0)
    (u : M.CellDisp) (w : EuclideanSpace ℝ (Fin 2)) :
    M.primalEnergy s_T g (u + WithLp.toLp 2 fun _ : Cell ↦ w) = M.primalEnergy s_T g u := by
  rw [M.primalEnergy_add_const, hnet, inner_zero_left, sub_zero]

/-- Under zero net boundary load, any constrained `IsPrimalMinimizer` globally minimizes
`extendedPrimalEnergy` over `M.CellDisp`. -/
theorem IsPrimalMinimizer.minimizes_extendedPrimalEnergy_of_netLoad_zero [DecidableEq Edge]
    [Nonempty Cell] {s_T : ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0)
    {u : M.CellDisp} (hu : M.IsPrimalMinimizer s_T g u) (v : M.CellDisp) :
    M.extendedPrimalEnergy s_T g u ≤ M.extendedPrimalEnergy s_T g v := by
  rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hu.1.1]
  by_cases hv : M.IsNonInterpenetrating v
  · rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hv, EReal.coe_le_coe_iff]
    let w : EuclideanSpace ℝ (Fin 2) := -((Fintype.card Cell : ℝ)⁻¹ • ∑ c : Cell, v c)
    let v₀ : M.CellDisp := v + WithLp.toLp 2 fun _ : Cell ↦ w
    have hv₀_non : M.IsNonInterpenetrating v₀ := fun e he ↦ by
      rw [show M.edgeJump e v₀ = M.edgeJump e v from by
        simp only [v₀, edgeJump_apply, PiLp.add_apply]; abel]; exact hv e he
    have hv₀_mean : M.HasZeroMeanDisp v₀ := by
      change ∑ c : Cell, (v c + w) = 0
      have hcard : (Fintype.card Cell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [w, smul_neg, smul_smul, mul_inv_cancel₀ hcard, one_smul, add_neg_cancel]
    calc M.primalEnergy s_T g u ≤ M.primalEnergy s_T g v₀ := hu.2 v₀ ⟨hv₀_non, hv₀_mean⟩
      _ = M.primalEnergy s_T g v := M.primalEnergy_add_const_of_netLoad_zero s_T g hnet v w
  · rw [M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g hv]; exact le_top

/-- If net boundary load is nonzero, `extendedPrimalEnergy` is unbounded below on `M.CellDisp`. -/
theorem extendedPrimalEnergy_unboundedBelow_of_netLoad_ne_zero [DecidableEq Edge]
    {s_T : ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e ≠ 0) (B : ℝ) :
    ∃ v : M.CellDisp, M.extendedPrimalEnergy s_T g v < (B : EReal) := by
  let L := ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e
  have hL : 0 < ⟪L, L⟫_ℝ := real_inner_self_pos.mpr hnet
  let t : ℝ := max 1 ((1 - B) / ⟪L, L⟫_ℝ)
  let v : M.CellDisp := WithLp.toLp 2 fun _ : Cell ↦ t • L
  refine ⟨v, ?_⟩
  rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g (fun _ _ ↦ by simp [v, edgeJump_apply]),
    M.primalEnergy_const, real_inner_smul_right, EReal.coe_lt_coe_iff]
  linarith [(div_le_iff₀ hL).mp (le_max_right (1 : ℝ) ((1 - B) / ⟪L, L⟫_ℝ))]

/-! ### Discrete Divergence Identity and Homogeneous Compression Coercivity -/

private lemma cellEdge_sum_indicator [DecidableEq Edge] (f : Edge → Cell → ℝ) :
    (∑ c : Cell, ∑ e ∈ M.cellEdges c, f e c) =
      (∑ e ∈ M.interiorEdges, (f e (M.minusCell e) + f e (M.plusCell e))) +
        ∑ e ∈ M.boundaryEdges, f e (M.bdryCell e) := by
  classical
  have hswap : (∑ c : Cell, ∑ e ∈ M.cellEdges c, f e c) =
      ∑ e : Edge, ∑ c : Cell, if e ∈ M.cellEdges c then f e c else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by simp only [Finset.sum_ite_mem, Finset.univ_inter]
  have hpart : (∑ e : Edge, ∑ c : Cell, if e ∈ M.cellEdges c then f e c else 0) =
      (∑ e ∈ M.interiorEdges, ∑ c : Cell, if e ∈ M.cellEdges c then f e c else 0) +
        ∑ e ∈ M.boundaryEdges, ∑ c : Cell, if e ∈ M.cellEdges c then f e c else 0 := by
    rw [← Finset.sum_union M.disjoint_interiorEdges_boundaryEdges,
      M.interiorEdges_union_boundaryEdges]
  rw [hswap, hpart]; congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hm : e ∈ M.cellEdges (M.minusCell e) :=
      M.mem_cellEdges_iff.mpr ((M.mem_cellEdge_interior_iff he (M.minusCell e)).mpr (Or.inl rfl))
    have hp : e ∈ M.cellEdges (M.plusCell e) :=
      M.mem_cellEdges_iff.mpr ((M.mem_cellEdge_interior_iff he (M.plusCell e)).mpr (Or.inr rfl))
    have honly : ∀ c, e ∈ M.cellEdges c ↔ (c = M.minusCell e ∨ c = M.plusCell e) := fun c ↦ by
      rw [M.mem_cellEdges_iff, M.mem_cellEdge_interior_iff he]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (M.minusCell e)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨(M.minusCell_ne_plusCell e he).symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero (fun c hc ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
        simp [(honly c).not.mpr (not_or.mpr ⟨hc.2, hc.1⟩)]),
      add_zero, ite_eq_left_iff.mpr fun h ↦ (h hm).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hnot : e ∉ M.interiorEdges := M.mem_boundaryEdges_iff.mp he
    have hb : e ∈ M.cellEdges (M.bdryCell e) :=
      M.mem_cellEdges_iff.mpr ((M.mem_cellEdge_bdry_iff hnot (M.bdryCell e)).mpr rfl)
    rw [Finset.sum_eq_single (M.bdryCell e) (fun c _ hcb ↦ by
        simp [show e ∉ M.cellEdges c by
          rw [M.mem_cellEdges_iff, M.mem_cellEdge_bdry_iff hnot]; exact hcb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hb]

/-- Universal discrete divergence identity under inward normal boundary load
$\mathbf{g}_e = -\mathbf{n}_e$: $E_{\mathrm{ext}}(\mathbf{u}) = -\sum_{e \in \mathcal{E}^i}
|e|\,\langle [\mathbf{u}]_e, \mathbf{n}_e\rangle$. -/
theorem externalWork_eq_neg_sum_interior [DecidableEq Edge]
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges, M.edgeAvgLoad g e = -M.edgeNormal e) (u : M.CellDisp) :
    M.externalWork g u =
      - ∑ e ∈ M.interiorEdges, M.edgeLen e * ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := by
  have hzero : ∑ c : Cell, ∑ e ∈ M.cellEdges c,
      M.edgeLen e * ⟪M.cellOutwardNormal c e, u c⟫_ℝ = 0 := Finset.sum_eq_zero fun c _ ↦ by
    have hinn : ⟪∑ e ∈ M.cellEdges c, M.edgeLen e • M.cellOutwardNormal c e, u c⟫_ℝ = 0 := by
      rw [M.sum_edgeLen_smul_cellOutwardNormal c, inner_zero_left]
    rwa [sum_inner, Finset.sum_congr rfl (fun e _ ↦ real_inner_smul_left _ _ _)] at hinn
  have hpart := M.cellEdge_sum_indicator fun e c ↦ M.edgeLen e * ⟪M.cellOutwardNormal c e, u c⟫_ℝ
  rw [hzero] at hpart
  have hint : ∑ e ∈ M.interiorEdges,
      (M.edgeLen e * ⟪M.cellOutwardNormal (M.minusCell e) e, u (M.minusCell e)⟫_ℝ +
        M.edgeLen e * ⟪M.cellOutwardNormal (M.plusCell e) e, u (M.plusCell e)⟫_ℝ) =
      - ∑ e ∈ M.interiorEdges, M.edgeLen e * ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [M.cellOutwardNormal_minusCell he, M.cellOutwardNormal_plusCell he, inner_neg_left,
      edgeJump_apply, inner_sub_left, real_inner_comm (M.edgeNormal e) (u (M.minusCell e)),
      real_inner_comm (M.edgeNormal e) (u (M.plusCell e))]; ring
  have hbdry : ∑ e ∈ M.boundaryEdges,
      M.edgeLen e * ⟪M.cellOutwardNormal (M.bdryCell e) e, u (M.bdryCell e)⟫_ℝ =
      - M.externalWork g u := by
    rw [externalWork_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [M.cellOutwardNormal_bdryCell he, hg e he, inner_neg_left, bdryReconstruct_apply]; ring
  rw [hint, hbdry] at hpart; linarith

/-- Under inward normal boundary load $\mathbf{g}_e = -\mathbf{n}_e$, the net boundary force
vanishes on every mesh. -/
theorem sum_bdryLoad_eq_zero_of_inwardNormal [DecidableEq Edge]
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges, M.edgeAvgLoad g e = -M.edgeNormal e) :
    ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0 := by
  apply ext_inner_right ℝ; intro w; rw [inner_zero_left]
  have h1 : M.externalWork g (WithLp.toLp 2 fun _ : Cell ↦ w) = 0 := by
    rw [M.externalWork_eq_neg_sum_interior hg]; simp [edgeJump_apply]
  have h2 : M.externalWork g (WithLp.toLp 2 fun _ : Cell ↦ w) =
      ⟪∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e, w⟫_ℝ := by
    rw [externalWork_def, sum_inner]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [bdryReconstruct_apply, ← real_inner_smul_left]
  linarith

/-- Simplified primal energy formula under inward normal boundary load $\mathbf{g}_e =
-\mathbf{n}_e$. -/
theorem primalEnergy_eq_of_inwardNormal [DecidableEq Edge] (s_T : ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ e ∈ M.boundaryEdges, M.edgeAvgLoad g e = -M.edgeNormal e) (u : M.CellDisp) :
    M.primalEnergy s_T g u = ∑ e ∈ M.interiorEdges,
      M.edgeLen e * (s_T * |⟪M.edgeJump e u, M.edgeTangent e⟫_ℝ| +
        ⟪M.edgeJump e u, M.edgeNormal e⟫_ℝ) := by
  rw [primalEnergy_def, M.externalWork_eq_neg_sum_interior hg, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [pairEnergy_def]; ring

/-- Outward unit normal vector field on $\partial (0, 1)^2$ for the homogeneous compression test. -/
def unitSquareOutwardNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 then !₂[0, -1]
  else if x 0 = 1 then !₂[1, 0]
  else if x 1 = 1 then !₂[0, 1]
  else if x 0 = 0 then !₂[-1, 0]
  else 0

/-- Definitional unfolding of `unitSquareOutwardNormal`. -/
theorem unitSquareOutwardNormal_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareOutwardNormal x =
      if x 1 = 0 then !₂[0, -1] else if x 0 = 1 then !₂[1, 0]
      else if x 1 = 1 then !₂[0, 1] else if x 0 = 0 then !₂[-1, 0] else 0 := rfl

private lemma unitSquareOutwardNormal_cases {x : EuclideanSpace ℝ (Fin 2)} :
    (x 1 = 0 → unitSquareOutwardNormal x = !₂[0, -1]) ∧
    (x 1 ≠ 0 → x 0 = 1 → unitSquareOutwardNormal x = !₂[1, 0]) ∧
    (x 1 = 1 → x 0 ≠ 1 → unitSquareOutwardNormal x = !₂[0, 1]) ∧
    (x 1 ≠ 0 → x 1 ≠ 1 → x 0 = 0 → unitSquareOutwardNormal x = !₂[-1, 0]) :=
  ⟨fun h ↦ by simp [unitSquareOutwardNormal_def, h],
   fun h1 h0 ↦ by simp [unitSquareOutwardNormal_def, h1, h0],
   fun h1 h0 ↦ by simp [unitSquareOutwardNormal_def, h1, h0],
   fun h1 h1' h0 ↦ by simp [unitSquareOutwardNormal_def, h1, h1', h0]⟩

/-- On `twoCellSquareMesh`, the boundary average of `-unitSquareOutwardNormal` equals
`-edgeNormal e` on every boundary edge. -/
theorem edgeAvgLoad_neg_unitSquareOutwardNormal_twoCell :
    ∀ e ∈ twoCellSquareMesh.boundaryEdges,
      twoCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e =
        -twoCellSquareMesh.edgeNormal e := by
  intro e he
  refine twoCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  simp only [Pi.neg_apply]; congr 1
  have hs : twoCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[0, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[2⁻¹, 0], !₂[1, 0], !₂[1, 1]] := rfl
  have he_end : twoCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 1], !₂[2⁻¹, 0], !₂[0, 1], !₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[2⁻¹, 1]] := rfl
  have hn : twoCellSquareMesh.edgeNormal =
      ![!₂[1, 0], !₂[0, -1], !₂[0, 1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1]] := rfl
  rw [hs, he_end, hn]
  fin_cases e
  · exact False.elim ((twoCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact unitSquareOutwardNormal_cases.1 (by simp)
  · exact unitSquareOutwardNormal_cases.2.2.1 (by simp) (by simp; linarith)
  · exact unitSquareOutwardNormal_cases.2.2.2 (by simp; linarith) (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.1 (by simp)
  · exact unitSquareOutwardNormal_cases.2.1 (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.2.2.1 (by simp) (by simp; linarith)

/-- On `fourCellSquareMesh`, the boundary average of `-unitSquareOutwardNormal` equals
`-edgeNormal e` on every boundary edge. -/
theorem edgeAvgLoad_neg_unitSquareOutwardNormal_fourCell :
    ∀ e ∈ fourCellSquareMesh.boundaryEdges,
      fourCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e =
        -fourCellSquareMesh.edgeNormal e := by
  intro e he
  refine fourCellSquareMesh.edgeAvgLoad_eq_of_eqOn_openSegment fun x hx ↦ ?_
  rw [openSegment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  simp only [Pi.neg_apply]; congr 1
  have hs : fourCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹], !₂[2⁻¹, 2⁻¹],
        !₂[0, 0], !₂[0, 2⁻¹], !₂[2⁻¹, 0], !₂[1, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[1, 2⁻¹],
        !₂[1, 1]] := rfl
  have he_end : fourCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 2⁻¹], !₂[2⁻¹, 1], !₂[2⁻¹, 2⁻¹], !₂[1, 2⁻¹],
        !₂[2⁻¹, 0], !₂[0, 0], !₂[1, 0], !₂[1, 2⁻¹], !₂[0, 1], !₂[0, 2⁻¹], !₂[1, 1],
        !₂[2⁻¹, 1]] := rfl
  have hn : fourCellSquareMesh.edgeNormal =
      ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1],
        !₂[0, -1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[1, 0],
        !₂[0, 1]] := rfl
  rw [hs, he_end, hn]
  fin_cases e
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact False.elim ((fourCellSquareMesh.mem_boundaryEdges_iff.mp he) (by decide))
  · exact unitSquareOutwardNormal_cases.1 (by simp)
  · exact unitSquareOutwardNormal_cases.2.2.2 (by simp; linarith) (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.1 (by simp)
  · exact unitSquareOutwardNormal_cases.2.1 (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.2.2.1 (by simp) (by simp; linarith)
  · exact unitSquareOutwardNormal_cases.2.2.2 (by simp; linarith) (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.2.1 (by simp; linarith) (by simp)
  · exact unitSquareOutwardNormal_cases.2.2.1 (by simp) (by simp; linarith)

/-- Net boundary force of `-unitSquareOutwardNormal` vanishes on `twoCellSquareMesh`. -/
theorem sum_bdryLoad_neg_unitSquareOutwardNormal_twoCell :
    ∑ e ∈ twoCellSquareMesh.boundaryEdges, twoCellSquareMesh.edgeLen e •
      twoCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e = 0 :=
  twoCellSquareMesh.sum_bdryLoad_eq_zero_of_inwardNormal
    edgeAvgLoad_neg_unitSquareOutwardNormal_twoCell

/-- Net boundary force of `-unitSquareOutwardNormal` vanishes on `fourCellSquareMesh`. -/
theorem sum_bdryLoad_neg_unitSquareOutwardNormal_fourCell :
    ∑ e ∈ fourCellSquareMesh.boundaryEdges, fourCellSquareMesh.edgeLen e •
      fourCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e = 0 :=
  fourCellSquareMesh.sum_bdryLoad_eq_zero_of_inwardNormal
    edgeAvgLoad_neg_unitSquareOutwardNormal_fourCell

private lemma tendsto_subtype_norm_cobounded {α : Type*} [NormedAddCommGroup α]
    {P : α → Prop} (h0 : P 0) :
    Tendsto (fun u : {v : α // P v} ↦ ‖u.1‖) (Bornology.cobounded _) atTop := by
  simpa [Subtype.dist_eq, dist_zero_right] using
    Metric.tendsto_dist_right_cobounded_atTop (⟨0, h0⟩ : {v : α // P v})

/-- On `twoCellSquareMesh` under homogeneous compression `-unitSquareOutwardNormal`, for every
$s_T > 0$, `primalEnergy` is strictly coercive on the zero-mean feasible set. -/
theorem tendsto_primalEnergy_twoCell_homogeneousCompression {s_T : ℝ} (hs : 0 < s_T) :
    Tendsto (fun u : {v : twoCellSquareMesh.CellDisp // twoCellSquareMesh.IsPrimalFeasible v} ↦
      twoCellSquareMesh.primalEnergy s_T (-unitSquareOutwardNormal) u.1)
      (Bornology.cobounded _) atTop := by
  have hcoerc_le : ∀ u : {v : twoCellSquareMesh.CellDisp // twoCellSquareMesh.IsPrimalFeasible v},
      min (1 : ℝ) s_T / 4 * ‖u.1‖ ≤
        twoCellSquareMesh.primalEnergy s_T (-unitSquareOutwardNormal) u.1 := by
    rintro ⟨u, hnon, hmean⟩
    have hu1 : u 1 = -u 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [hasZeroMeanDisp_def, Fin.sum_univ_two] using hmean)
    have hplus0 : twoCellSquareMesh.plusCell 0 = 1 := rfl
    have hminus0 : twoCellSquareMesh.minusCell 0 = 0 := rfl
    have hnorm0 : twoCellSquareMesh.edgeNormal 0 = !₂[1, 0] := rfl
    have hj0 : twoCellSquareMesh.edgeJump 0 u = (-2 : ℝ) • u 0 := by
      rw [edgeJump_apply, hplus0, hminus0, hu1]
      ext k; simp; ring
    have hn_ge : 0 ≤ -(u 0 0) := by
      have h := hnon 0 (by decide); rw [hj0, hnorm0] at h
      simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h
      linarith
    have h_e : twoCellSquareMesh.primalEnergy s_T (-unitSquareOutwardNormal) u =
        2 * (s_T * |u 0 1| + -(u 0 0)) := by
      have hlen0 : twoCellSquareMesh.edgeLen 0 = 1 := by
        have hs0 : twoCellSquareMesh.edgeStart 0 = !₂[2⁻¹, 0] := rfl
        have he0 : twoCellSquareMesh.edgeEnd 0 = !₂[2⁻¹, 1] := rfl
        rw [edgeLen_def, EuclideanSpace.dist_eq, Fin.sum_univ_two, hs0, he0]
        simp [Real.dist_eq]
      have ht0 : twoCellSquareMesh.edgeTangent 0 = !₂[0, 1] := by
        rw [edgeTangent_def, hnorm0]; simp [quarterTurn_eq]
      rw [twoCellSquareMesh.primalEnergy_eq_of_inwardNormal s_T
        edgeAvgLoad_neg_unitSquareOutwardNormal_twoCell u,
        show twoCellSquareMesh.interiorEdges = {0} from rfl, Finset.sum_singleton, hlen0, one_mul,
        hj0, ht0, hnorm0]
      simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
        zero_mul, zero_add, one_mul, add_zero, abs_mul, abs_neg, abs_two]; ring
    have hnorm_u : ‖u‖ ≤ 2 * (|u 0 0| + |u 0 1|) := by
      have hsq : ‖u‖ ^ 2 = 2 * ((u 0 0) ^ 2 + (u 0 1) ^ 2) := by
        simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hu1]; ring
      have hle_sq : ‖u‖ ^ 2 ≤ (2 * (|u 0 0| + |u 0 1|)) ^ 2 := by
        rw [hsq, ← sq_abs (u 0 0), ← sq_abs (u 0 1)]
        nlinarith [abs_nonneg (u 0 0), abs_nonneg (u 0 1)]
      nlinarith [norm_nonneg u, abs_nonneg (u 0 0), abs_nonneg (u 0 1)]
    have hc_le : min (1 : ℝ) s_T * (|u 0 0| + |u 0 1|) ≤ 2 * (s_T * |u 0 1| + -(u 0 0)) := by
      rw [abs_of_nonpos (by linarith)]
      nlinarith [min_le_left (1 : ℝ) s_T, min_le_right (1 : ℝ) s_T, abs_nonneg (u 0 1)]
    rw [h_e]
    have hnon_rhs : 0 ≤ s_T * |u 0 1| + -(u 0 0) :=
      add_nonneg (mul_nonneg hs.le (abs_nonneg _)) hn_ge
    nlinarith [mul_le_mul_of_nonneg_left hnorm_u (by positivity : 0 ≤ min (1 : ℝ) s_T / 4)]
  exact tendsto_atTop_mono hcoerc_le
    ((tendsto_subtype_norm_cobounded twoCellSquareMesh.isPrimalFeasible_zero).const_mul_atTop
      (by positivity))

private lemma edgeLen_fourCell (e : Fin 12) : fourCellSquareMesh.edgeLen e = 2⁻¹ := by
  have hs : fourCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹], !₂[2⁻¹, 2⁻¹],
        !₂[0, 0], !₂[0, 2⁻¹], !₂[2⁻¹, 0], !₂[1, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[1, 2⁻¹],
        !₂[1, 1]] := rfl
  have he : fourCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 2⁻¹], !₂[2⁻¹, 1], !₂[2⁻¹, 2⁻¹], !₂[1, 2⁻¹],
        !₂[2⁻¹, 0], !₂[0, 0], !₂[1, 0], !₂[1, 2⁻¹], !₂[0, 1], !₂[0, 2⁻¹], !₂[1, 1],
        !₂[2⁻¹, 1]] := rfl
  rw [edgeLen_def]; refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sq_sqrt (by positivity), hs, he]
  fin_cases e <;> norm_num

private lemma fourCell_norm_le_sum_jumps (u : fourCellSquareMesh.CellDisp)
    (hmean : fourCellSquareMesh.HasZeroMeanDisp u) :
    ‖u‖ ≤ 4 * (‖fourCellSquareMesh.edgeJump 0 u‖ + ‖fourCellSquareMesh.edgeJump 1 u‖ +
      ‖fourCellSquareMesh.edgeJump 2 u‖ + ‖fourCellSquareMesh.edgeJump 3 u‖) := by
  have hm : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [hasZeroMeanDisp_def, Fin.sum_univ_four, add_assoc] using hmean
  have hj0 : fourCellSquareMesh.edgeJump 0 u = u 1 - u 0 := rfl
  have hj1 : fourCellSquareMesh.edgeJump 1 u = u 3 - u 2 := rfl
  have hj2 : fourCellSquareMesh.edgeJump 2 u = u 2 - u 0 := rfl
  have h40 : (4 : ℝ) • u 0 = -(fourCellSquareMesh.edgeJump 0 u +
      (2 : ℝ) • fourCellSquareMesh.edgeJump 2 u + fourCellSquareMesh.edgeJump 1 u) := by
    rw [hj0, hj1, hj2]; ext k; simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.add_apply,
      PiLp.sub_apply, smul_eq_mul]
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hm
    simp only [PiLp.add_apply, PiLp.zero_apply] at hk; linarith
  set S := ‖fourCellSquareMesh.edgeJump 0 u‖ + ‖fourCellSquareMesh.edgeJump 1 u‖ +
    ‖fourCellSquareMesh.edgeJump 2 u‖ + ‖fourCellSquareMesh.edgeJump 3 u‖
  have hS : 0 ≤ S := by positivity
  have hu0 : ‖u 0‖ ≤ S / 2 := by
    have hn := congrArg norm h40; rw [norm_smul, Real.norm_ofNat, norm_neg] at hn
    have htri := (norm_add_le (fourCellSquareMesh.edgeJump 0 u +
        (2 : ℝ) • fourCellSquareMesh.edgeJump 2 u) (fourCellSquareMesh.edgeJump 1 u)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_ofNat] at htri; dsimp only [S]
    linarith [norm_nonneg (fourCellSquareMesh.edgeJump 0 u),
      norm_nonneg (fourCellSquareMesh.edgeJump 1 u),
      norm_nonneg (fourCellSquareMesh.edgeJump 3 u)]
  have hu1 : ‖u 1‖ ≤ ‖u 0‖ + ‖fourCellSquareMesh.edgeJump 0 u‖ := by
    rw [show u 1 = u 0 + fourCellSquareMesh.edgeJump 0 u from by rw [hj0]; abel]
    exact norm_add_le _ _
  have hu2 : ‖u 2‖ ≤ ‖u 0‖ + ‖fourCellSquareMesh.edgeJump 2 u‖ := by
    rw [show u 2 = u 0 + fourCellSquareMesh.edgeJump 2 u from by rw [hj2]; abel]
    exact norm_add_le _ _
  have hu3 : ‖u 3‖ ≤ ‖u 2‖ + ‖fourCellSquareMesh.edgeJump 1 u‖ := by
    rw [show u 3 = u 2 + fourCellSquareMesh.edgeJump 1 u from by rw [hj1]; abel]
    exact norm_add_le _ _
  have h1S : ‖u 1‖ ≤ 3 / 2 * S := by
    dsimp only [S]; linarith [norm_nonneg (fourCellSquareMesh.edgeJump 1 u),
      norm_nonneg (fourCellSquareMesh.edgeJump 2 u), norm_nonneg (fourCellSquareMesh.edgeJump 3 u)]
  have h2S : ‖u 2‖ ≤ 3 / 2 * S := by
    dsimp only [S]; linarith [norm_nonneg (fourCellSquareMesh.edgeJump 0 u),
      norm_nonneg (fourCellSquareMesh.edgeJump 1 u), norm_nonneg (fourCellSquareMesh.edgeJump 3 u)]
  have h3S : ‖u 3‖ ≤ 5 / 2 * S := by
    dsimp only [S]; linarith [norm_nonneg (fourCellSquareMesh.edgeJump 0 u),
      norm_nonneg (fourCellSquareMesh.edgeJump 2 u), norm_nonneg (fourCellSquareMesh.edgeJump 3 u)]
  have hsq : ‖u‖ ^ 2 ≤ (4 * S) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (u 0)]) hu0,
      sq_le_sq' (by linarith [norm_nonneg (u 1)]) h1S,
      sq_le_sq' (by linarith [norm_nonneg (u 2)]) h2S,
      sq_le_sq' (by linarith [norm_nonneg (u 3)]) h3S]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- On `fourCellSquareMesh` under homogeneous compression `-unitSquareOutwardNormal`, for every
$s_T > 0$, `primalEnergy` is strictly coercive on the zero-mean feasible set. -/
theorem tendsto_primalEnergy_fourCell_homogeneousCompression {s_T : ℝ} (hs : 0 < s_T) :
    Tendsto (fun u : {v : fourCellSquareMesh.CellDisp // fourCellSquareMesh.IsPrimalFeasible v} ↦
      fourCellSquareMesh.primalEnergy s_T (-unitSquareOutwardNormal) u.1)
      (Bornology.cobounded _) atTop := by
  have hcoerc_le : ∀ u : {v : fourCellSquareMesh.CellDisp // fourCellSquareMesh.IsPrimalFeasible v},
      min (1 : ℝ) s_T / 16 * ‖u.1‖ ≤
        fourCellSquareMesh.primalEnergy s_T (-unitSquareOutwardNormal) u.1 := by
    rintro ⟨u, hnon, hmean⟩
    rw [fourCellSquareMesh.primalEnergy_eq_of_inwardNormal s_T
      edgeAvgLoad_neg_unitSquareOutwardNormal_fourCell u]
    have hterm : ∀ e ∈ fourCellSquareMesh.interiorEdges,
        min (1 : ℝ) s_T / 4 * ‖fourCellSquareMesh.edgeJump e u‖ ≤
          fourCellSquareMesh.edgeLen e *
            (s_T * |⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeTangent e⟫_ℝ| +
              ⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeNormal e⟫_ℝ) := by
      intro e he
      have hdecomp : fourCellSquareMesh.edgeJump e u =
          ⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeNormal e⟫_ℝ •
            fourCellSquareMesh.edgeNormal e +
          ⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeTangent e⟫_ℝ •
            fourCellSquareMesh.edgeTangent e := by
        have h := eq_normalComp_add_tangentialVec (fourCellSquareMesh.edgeNormal e)
          (fourCellSquareMesh.edgeJump e u)
        rwa [normalComp_def, tangentialVec_eq_inner_quarterTurn_smul
          (fourCellSquareMesh.norm_edgeNormal e), ← edgeTangent_def] at h
      have horth : ‖fourCellSquareMesh.edgeJump e u‖ ≤
          |⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeTangent e⟫_ℝ| +
            ⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeNormal e⟫_ℝ := by
        have h1 := (congrArg norm hdecomp).le.trans (norm_add_le _ _)
        simp only [norm_smul, Real.norm_eq_abs, fourCellSquareMesh.norm_edgeNormal,
          fourCellSquareMesh.norm_edgeTangent, mul_one, abs_of_nonneg (hnon e he)] at h1; linarith
      rw [edgeLen_fourCell e]
      nlinarith [min_le_left (1 : ℝ) s_T, min_le_right (1 : ℝ) s_T, le_min zero_le_one hs.le,
        hnon e he, abs_nonneg ⟪fourCellSquareMesh.edgeJump e u, fourCellSquareMesh.edgeTangent e⟫_ℝ]
    have hsum_ge := Finset.sum_le_sum hterm
    rw [show fourCellSquareMesh.interiorEdges = {0, 1, 2, 3} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_ge
    have hm_nonneg : 0 ≤ min (1 : ℝ) s_T := le_min zero_le_one hs.le
    calc min (1 : ℝ) s_T / 16 * ‖u‖
        ≤ min (1 : ℝ) s_T / 16 * (4 * (‖fourCellSquareMesh.edgeJump 0 u‖ +
            ‖fourCellSquareMesh.edgeJump 1 u‖ + ‖fourCellSquareMesh.edgeJump 2 u‖ +
            ‖fourCellSquareMesh.edgeJump 3 u‖)) :=
          mul_le_mul_of_nonneg_left (fourCell_norm_le_sum_jumps u hmean) (by positivity)
      _ = min (1 : ℝ) s_T / 4 * ‖fourCellSquareMesh.edgeJump 0 u‖ +
            (min (1 : ℝ) s_T / 4 * ‖fourCellSquareMesh.edgeJump 1 u‖ +
              (min (1 : ℝ) s_T / 4 * ‖fourCellSquareMesh.edgeJump 2 u‖ +
                min (1 : ℝ) s_T / 4 * ‖fourCellSquareMesh.edgeJump 3 u‖)) := by ring
      _ ≤ _ := hsum_ge
  exact tendsto_atTop_mono hcoerc_le
    ((tendsto_subtype_norm_cobounded fourCellSquareMesh.isPrimalFeasible_zero).const_mul_atTop
      (by positivity))

end PolygonalPackingMesh

end

end Papers.arxiv_2510_13021
