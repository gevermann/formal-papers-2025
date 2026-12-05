module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/


public import Papers.arxiv_2511_12235.AreaFactors2D

import Mathlib.Data.List.Sort

/-!
# Two-Dimensional Lebesgue Measure, Three-Zone Partition, and Algorithm 1 Consistency

Formalizes the 2D Lebesgue measure reduction, sorted vertex angles `Γ`, three-zone partition of
unity, matrix sweep, and Algorithm 1 consistency from Section III.B of Simbrunner, Krenn, Zach,
and Habring, *Computation of a Consistent System Matrix for Cone-beam Computed Tomography*
(`arXiv:2511.12235v1`), under standard Lean axioms.

## Main declarations

- **Sorted vertex angles & 3-zone Lebesgue area**: `sortedVertexAngles`, `voxelSectorAreaRel2D`,
  `analyticCumArea2D`, `volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D`,
  `volume_real_voxel2D_inter_trap_eq_areaRelTrapezoid2D`,
  `voxelSectorAreaRel2D_eq_analyticCumArea2D`, `partition_of_unity_2D`,
  `volume_real_voxel2D_inter_detectorSector2D_eq_sub`.
- **Matrix sweep & Algorithm 1 consistency**: `procedure2DMatrix`, `procedure2DVec`,
  `procedure2DWeights`, `procedure2DWeights_eq_sector_area`, `wlogAnalyticWeight2D`,
  `systemMatrix2D`, `algoForwardProj2D`, `beamVolumeProj_eq_systemMatrix2D_mulVec`,
  `beamVolumeProj_eq_algoForwardProj2D`.
-/

public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set
open scoped ENNReal Function Real

private lemma tan_le_tan_iff {α β : ℝ} (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Real.tan α ≤ Real.tan β ↔ α ≤ β :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_lt_of_ge h (Real.strictMonoOn_tan hβ hα hlt),
   fun h ↦ h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (Real.strictMonoOn_tan hα hβ hlt).le⟩

private lemma tan_lt_tan_iff {α β : ℝ} (hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Real.tan α < Real.tan β ↔ α < β := by
  rw [← not_le, tan_le_tan_iff hβ hα, not_le]

private lemma voxelInSourceHalfPlane_vertex {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) (j : Fin 4) :
    0 < sourceHalfPlane s φ (voxelVertex2D a b nx ny j 0) (voxelVertex2D a b nx ny j 1) := by
  rw [voxelInSourceHalfPlane_def] at hpos; exact hpos j

/-! ### 2D Lebesgue measure reduction, sorted vertex angles, and 3-zone decomposition -/

section MeasureAndThreeZones

private def prodToEucl2Iso : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun x := WithLp.toLp 2 (x 0, x 1)
  left_inv _ := by apply WithLp.ofLp_injective; ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private def prodToEucl2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans prodToEucl2Iso.toMeasurableEquiv

private lemma measurePreserving_prodToEucl2 :
    MeasurePreserving prodToEucl2 (volume.prod volume) volume :=
  prodToEucl2Iso.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)

private lemma volume_real_rect_inter_le_graph {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁)
    {f : ℝ → ℝ} (hf : Continuous f) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc x₀ x₁ ∧ p 1 ∈ Icc y₀ y₁ ∧ p 1 ≤ f (p 0)} =
      ∫ x in x₀..x₁, max 0 (min y₁ (f x) - y₀) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc x₀ x₁ ∧ p 1 ∈ Icc y₀ y₁ ∧ p 1 ≤ f (p 0)}
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hS : MeasurableSet S := (measurableSet_Icc.preimage hc0.measurable).inter
    ((measurableSet_Icc.preimage hc1.measurable).inter
      (measurableSet_le hc1.measurable (hf.comp hc0).measurable))
  have hvol : volume S = ∫⁻ x in Icc x₀ x₁, ENNReal.ofReal (max 0 (min y₁ (f x) - y₀)) := by
    rw [← measurePreserving_prodToEucl2.measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply (hS.preimage prodToEucl2.measurable),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxm : x ∈ Icc x₀ x₁
    · simp only [Set.indicator_of_mem hxm]
      have hslice : Prod.mk x ⁻¹' (prodToEucl2 ⁻¹' S) = Icc y₀ (min y₁ (f x)) := by
        ext y; simp [S, prodToEucl2, prodToEucl2Iso, hxm.1, hxm.2, le_min_iff, and_assoc]
      rw [hslice, Real.volume_Icc]
      rcases le_total 0 (min y₁ (f x) - y₀) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · simp only [Set.indicator_of_notMem hxm]
      have hslice : Prod.mk x ⁻¹' (prodToEucl2 ⁻¹' S) = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hy; exact hxm (by simpa [S, prodToEucl2, prodToEucl2Iso] using hy.1)
      rw [hslice, measure_empty]
  have hg_int : IntegrableOn (fun x ↦ max 0 (min y₁ (f x) - y₀)) (Icc x₀ x₁) volume :=
    (continuous_const.max
      ((continuous_const.min hf).sub continuous_const)).continuousOn.integrableOn_Icc
  rw [Measure.real, hvol,
    ← ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_left _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]

private lemma volume_graph_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)} = 0 := by
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurable
  rw [← measurePreserving_prodToEucl2.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage prodToEucl2.measurable)]
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  rw [show Prod.mk x ⁻¹' (prodToEucl2 ⁻¹' {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)}) =
    {f x} by ext y; simp [prodToEucl2, prodToEucl2Iso], Real.volume_singleton]

private lemma volume_vertical_line_eq_zero (c : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = 0 := by
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      measurable_const
  rw [← measurePreserving_prodToEucl2.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hS.preimage prodToEucl2.measurable)]
  refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
  rw [show (fun x ↦ (x, y)) ⁻¹' (prodToEucl2 ⁻¹' {p : EuclideanSpace ℝ (Fin 2) | p 0 = c}) =
    {c} by ext x; simp [prodToEucl2, prodToEucl2Iso], Real.volume_singleton]

private lemma volume_voxel2D_inter_angle_eq_zero {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) (β : ℝ) :
    volume (voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) = β}) = 0 := by
  by_cases hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
  · have hsub : voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) = β} ⊆
        {p : EuclideanSpace ℝ (Fin 2) |
          p 1 * Real.cos (φ - β) - p 0 * Real.sin (φ - β) = s * Real.sin β} := by
      rintro p ⟨hp, hpeq⟩
      have htan : (p 1 * Real.cos φ - p 0 * Real.sin φ) / sourceHalfPlane s φ (p 0) (p 1) =
          Real.sin β / Real.cos β := by
        rw [← Real.tan_eq_sin_div_cos, ← hpeq, tan_pointTopAngle, sourceHalfPlane_def]
      rw [div_eq_div_iff (sourceHalfPlane_pos_of_mem_voxel2D hpos hp).ne'
        (Real.cos_pos_of_mem_Ioo hβ).ne', sourceHalfPlane_def] at htan
      rw [mem_ofPred_eq, Real.cos_sub, Real.sin_sub]; linear_combination htan
    by_cases hcos : Real.cos (φ - β) ≠ 0
    · refine measure_mono_null (hsub.trans fun p hp ↦ ?_)
        (volume_graph_eq_zero (f := fun x ↦ (s * Real.sin β + x * Real.sin (φ - β)) /
          Real.cos (φ - β)) (by fun_prop))
      rw [mem_ofPred_eq] at hp ⊢; exact eq_div_of_mul_eq hcos (by linarith)
    · push Not at hcos
      have hsin : Real.sin (φ - β) ≠ 0 := fun hs ↦ by
        have := Real.cos_sq_add_sin_sq (φ - β); rw [hcos, hs] at this; norm_num at this
      refine measure_mono_null (hsub.trans fun p hp ↦ ?_)
        (volume_vertical_line_eq_zero (-(s * Real.sin β) / Real.sin (φ - β)))
      rw [mem_ofPred_eq] at hp ⊢; rw [hcos, mul_zero, zero_sub] at hp
      exact eq_div_of_mul_eq hsin (by linarith)
  · exact measure_mono_null (fun p hp ↦ absurd (hp.2 ▸ pointTopAngle_mem_Ioo s φ (p 0) (p 1)) hβ)
      (measure_empty (μ := volume))

private lemma measure_eq_of_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : μ (s \ t) = 0) (hts : μ (t \ s) = 0) : μ s = μ t := by
  refine le_antisymm ?_ ?_
  · calc μ s ≤ μ (t ∪ (s \ t)) := measure_mono fun x hx ↦ by by_cases ht : x ∈ t <;> simp_all
      _ ≤ μ t + μ (s \ t) := measure_union_le _ _
      _ = μ t := by rw [hst, add_zero]
  · calc μ t ≤ μ (s ∪ (t \ s)) := measure_mono fun x hx ↦ by by_cases hs : x ∈ s <;> simp_all
      _ ≤ μ s + μ (t \ s) := measure_union_le _ _
      _ = μ s := by rw [hts, add_zero]

private lemma cos_pos_of_mem_Icc {α₁ α₂ α : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂)
    (hlt : α₂ - α₁ < Real.pi) (hc1 : 0 < Real.cos α₁) (hc2 : 0 < Real.cos α₂) :
    0 < Real.cos α := by
  rcases eq_or_lt_of_le h1 with rfl | _; · exact hc1
  rcases eq_or_lt_of_le h2 with rfl | _; · exact hc2
  have hst : 0 < Real.sin (α - α₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsu : 0 < Real.sin (α₂ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hstu : 0 < Real.sin ((α - α₁) + (α₂ - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hca₁ : Real.cos α₁ = Real.cos (α - (α - α₁)) := by congr 1; ring
  have hca₂ : Real.cos α₂ = Real.cos (α + (α₂ - α)) := by congr 1; ring
  have hid : Real.sin ((α - α₁) + (α₂ - α)) * Real.cos α =
      Real.sin (α₂ - α) * Real.cos α₁ + Real.sin (α - α₁) * Real.cos α₂ := by
    rw [hca₁, hca₂, Real.cos_sub α (α - α₁), Real.cos_add α (α₂ - α),
      Real.sin_add (α - α₁) (α₂ - α)]; ring
  nlinarith

private lemma cos_sub_pos_of_mem_Icc_vertexAngles {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤ β)
    (hβ₂ : β ≤ max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    0 < Real.cos (φ - β) := by
  have hs := nx_succ_mul_lt_source_cos ha hb hpos hwlog
  have hcv : ∀ j : Fin 4, 0 < Real.cos (φ - vertexAngle s a b φ nx ny j) := fun j ↦ by
    have hj := voxelInSourceHalfPlane_vertex hpos j
    rw [sourceHalfPlane_def] at hj
    rw [vertexAngle_def, cos_sub_pointTopAngle hj]
    have hn : 0 < s * Real.cos φ - voxelVertex2D a b nx ny j 0 := by
      fin_cases j <;> simp <;> linarith
    exact div_pos hn (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hn) (sq_nonneg _)))
  have hc_min : 0 < Real.cos (φ - min (vertexAngle s a b φ nx ny 0)
      (vertexAngle s a b φ nx ny 1)) := by
    rcases min_cases (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1)
      with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hcv _
  have hc_max : 0 < Real.cos (φ - max (vertexAngle s a b φ nx ny 2)
      (vertexAngle s a b φ nx ny 3)) := by
    rcases max_cases (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)
      with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hcv _
  have hm := (min_max_vertexAngle_mem_Ioo s a b φ nx ny).1.1
  have hM := (min_max_vertexAngle_mem_Ioo s a b φ nx ny).2.2
  exact cos_pos_of_mem_Icc (by linarith) (by linarith) (by linarith) hc_max hc_min

private lemma rayY_cross_diff (s φ β x y : ℝ) (hcos : Real.cos (φ - β) ≠ 0) :
    (y * Real.cos φ - x * Real.sin φ) * Real.cos β -
      (s - y * Real.sin φ - x * Real.cos φ) * Real.sin β =
      (y - rayY s φ β x) * Real.cos (φ - β) := by
  have hlin := rayY_linear_eq s φ β x hcos
  rw [Real.cos_sub, Real.sin_sub] at hlin; rw [Real.cos_sub]; linear_combination hlin

private lemma pointTopAngle_le_iff_le_rayY {s φ β x y : ℝ}
    (hpos : 0 < sourceHalfPlane s φ x y)
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : 0 < Real.cos (φ - β)) :
    pointTopAngle s φ x y ≤ β ↔ y ≤ rayY s φ β x := by
  rw [sourceHalfPlane_def] at hpos
  rw [← tan_le_tan_iff (pointTopAngle_mem_Ioo ..) hβ, tan_pointTopAngle, Real.tan_eq_sin_div_cos,
    div_le_div_iff₀ hpos (Real.cos_pos_of_mem_Ioo hβ)]
  have := rayY_cross_diff s φ β x y hcos.ne'
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma pointTopAngle_lt_iff_lt_rayY {s φ β x y : ℝ}
    (hpos : 0 < sourceHalfPlane s φ x y)
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : 0 < Real.cos (φ - β)) :
    pointTopAngle s φ x y < β ↔ y < rayY s φ β x := by
  rw [sourceHalfPlane_def] at hpos
  rw [← tan_lt_tan_iff (pointTopAngle_mem_Ioo ..) hβ, tan_pointTopAngle, Real.tan_eq_sin_div_cos,
    div_lt_div_iff₀ hpos (Real.cos_pos_of_mem_Ioo hβ)]
  have := rayY_cross_diff s φ β x y hcos.ne'
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma le_pointTopAngle_iff_rayY_le {s φ β x y : ℝ}
    (hpos : 0 < sourceHalfPlane s φ x y)
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : 0 < Real.cos (φ - β)) :
    β ≤ pointTopAngle s φ x y ↔ rayY s φ β x ≤ y := by
  rw [← not_lt, pointTopAngle_lt_iff_lt_rayY hpos hβ hcos, not_lt]

private lemma lt_pointTopAngle_iff_rayY_lt {s φ β x y : ℝ}
    (hpos : 0 < sourceHalfPlane s φ x y)
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : 0 < Real.cos (φ - β)) :
    β < pointTopAngle s φ x y ↔ rayY s φ β x < y := by
  rw [← not_le, pointTopAngle_le_iff_le_rayY hpos hβ hcos, not_le]

/-- Sorted vertex angles `Γ₁ ≤ Γ₂ ≤ Γ₃ ≤ Γ₄` of pixel `(nx, ny)` at gantry angle `φ`. -/
def sortedVertexAngles (s a b φ : ℝ) (nx ny : ℤ) : Fin 4 → ℝ :=
  fun i ↦ ((List.ofFn (vertexAngle s a b φ nx ny)).mergeSort (· ≤ ·)).get ⟨i.1, by simp⟩

theorem sortedVertexAngles_perm (s a b φ : ℝ) (nx ny : ℤ) :
    (List.ofFn (sortedVertexAngles s a b φ nx ny)).Perm
      (List.ofFn (vertexAngle s a b φ nx ny)) := by
  have hlist : List.ofFn (sortedVertexAngles s a b φ nx ny) =
      (List.ofFn (vertexAngle s a b φ nx ny)).mergeSort (· ≤ ·) := by
    refine List.ext_get (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, sortedVertexAngles]
  rw [hlist]; exact List.mergeSort_perm _ _

theorem sortedVertexAngles_mono (s a b φ : ℝ) (nx ny : ℤ) :
    Monotone (sortedVertexAngles s a b φ nx ny) := by
  intro i j hij
  have hp : ((List.ofFn (vertexAngle s a b φ nx ny)).mergeSort (· ≤ ·)).Pairwise
      (fun x y ↦ decide (x ≤ y) = true) :=
    List.pairwise_mergeSort (le := fun x y ↦ decide (x ≤ y))
      (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun x y ↦ by rcases le_total x y with h | h <;> simp [h]) _
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact of_decide_eq_true (List.pairwise_iff_get.mp hp
      ⟨i.1, by rw [List.length_mergeSort, List.length_ofFn]; exact i.2⟩
      ⟨j.1, by rw [List.length_mergeSort, List.length_ofFn]; exact j.2⟩ hlt)

private lemma sortedVertexAngles_pairwise (s a b φ : ℝ) (nx ny : ℤ) :
    (List.ofFn (sortedVertexAngles s a b φ nx ny)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp only [List.getElem_ofFn]
  exact sortedVertexAngles_mono s a b φ nx ny
    (show (⟨i, by simpa using hi⟩ : Fin 4) ≤ ⟨j, by simpa using hj⟩ from Nat.le_of_lt hij)

private lemma sortedVertexAngles_mem_Ioo (s a b φ : ℝ) (nx ny : ℤ) (i : Fin 4) :
    sortedVertexAngles s a b φ nx ny i ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp ((sortedVertexAngles_perm s a b φ nx ny).subset
    (List.mem_ofFn.mpr ⟨i, rfl⟩))
  exact hj ▸ vertexAngle_mem_Ioo s a b φ nx ny j

private lemma sortedVertexAngles_bounds (s a b φ : ℝ) (nx ny : ℤ) (j : Fin 4) :
    sortedVertexAngles s a b φ nx ny 0 ≤ vertexAngle s a b φ nx ny j ∧
      vertexAngle s a b φ nx ny j ≤ sortedVertexAngles s a b φ nx ny 3 := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ((sortedVertexAngles_perm s a b φ nx ny).symm.subset
    (List.mem_ofFn.mpr ⟨j, rfl⟩))
  rw [← hi]
  exact ⟨sortedVertexAngles_mono _ _ _ _ _ _ (Fin.zero_le i),
    sortedVertexAngles_mono _ _ _ _ _ _ (Fin.le_last i)⟩

/-- Quarter-turn rotations leave `sortedVertexAngles` invariant. -/
theorem sortedVertexAngles_quarterTurnParams (s a b φ : ℝ) (nx ny : ℤ) (k : Fin 4) :
    let q := quarterTurnParams a b φ nx ny k
    sortedVertexAngles s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
      sortedVertexAngles s a b φ nx ny :=
  quarterTurnParams_ind (P := fun a' b' φ' nx' ny' ↦
      sortedVertexAngles s a' b' φ' nx' ny' = sortedVertexAngles s a b φ nx ny)
    (fun a' b' φ' nx' ny' hprev ↦ by
      rw [← hprev]
      have hshift : (List.ofFn (vertexAngle s b' a' (φ' - Real.pi / 2) ny' (-nx' - 1))).Perm
          (List.ofFn (vertexAngle s a' b' φ' nx' ny')) := by
        rw [show List.ofFn (vertexAngle s b' a' (φ' - Real.pi / 2) ny' (-nx' - 1)) =
            List.ofFn (fun j : Fin 4 ↦ vertexAngle s a' b' φ' nx' ny' (j + 1)) from
          congrArg List.ofFn (funext (vertexAngle_rotQuarter2D s a' b' φ' nx' ny'))]
        set g := vertexAngle s a' b' φ' nx' ny'
        simpa [List.ofFn_succ] using
          (List.perm_append_comm (l₁ := [g 1, g 2, g 3]) (l₂ := [g 0]))
      have heq := ((sortedVertexAngles_perm ..).trans (hshift.trans
          (sortedVertexAngles_perm ..).symm)).eq_of_pairwise
        (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (sortedVertexAngles_pairwise ..) (sortedVertexAngles_pairwise ..)
      ext i; have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) heq
      simpa only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] using hget)
    rfl k

/-- Under WLOG orientation `max(γ₀, γ₁) ≤ min(γ₂, γ₃)`, sorted vertex angles equal
`min(γ₀, γ₁), max(γ₀, γ₁), min(γ₂, γ₃), max(γ₂, γ₃)`. -/
theorem sortedVertexAngles_eq_of_wlog {s a b φ : ℝ} {nx ny : ℤ}
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    sortedVertexAngles s a b φ nx ny 0 =
        min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ∧
    sortedVertexAngles s a b φ nx ny 1 =
        max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ∧
    sortedVertexAngles s a b φ nx ny 2 =
        min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3) ∧
    sortedVertexAngles s a b φ nx ny 3 =
        max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3) := by
  set g0 := vertexAngle s a b φ nx ny 0; set g1 := vertexAngle s a b φ nx ny 1
  set g2 := vertexAngle s a b φ nx ny 2; set g3 := vertexAngle s a b φ nx ny 3
  let L₁ := List.ofFn (sortedVertexAngles s a b φ nx ny)
  let L₂ := [min g0 g1, max g0 g1, min g2 g3, max g2 g3]
  have hp : ∀ x y : ℝ, [min x y, max x y].Perm [x, y] := fun x y ↦ by
    rcases le_total x y with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, List.Perm.swap]
  have hperm : L₁.Perm L₂ := (sortedVertexAngles_perm ..).trans
    ((show List.ofFn (vertexAngle s a b φ nx ny) = [g0, g1, g2, g3] by simp [List.ofFn_succ, g0, g1,
      g2, g3]) ▸ ((hp g0 g1).append (hp g2 g3)).symm)
  have hp2 : L₂.Pairwise (· ≤ ·) := by
    simp only [L₂, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨min_le_max, min_le_max.trans hwlog, (min_le_max.trans hwlog).trans min_le_max⟩,
      ⟨hwlog, hwlog.trans min_le_max⟩, min_le_max, fun _ h ↦ h.elim⟩
  have heq : L₁ = L₂ := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (sortedVertexAngles_pairwise ..) hp2
  have hget : ∀ i : Fin 4,
      sortedVertexAngles s a b φ nx ny i = L₂[i.1]'(by simp [L₂]) := fun i ↦ by
    have h1 := congrArg (fun l : List ℝ ↦ l[i.1]?) heq
    have hi : i.1 < L₂.length := by simp [L₂]
    rw [show L₁[i.1]? = some (sortedVertexAngles s a b φ nx ny i) by
        simp only [L₁, List.getElem?_ofFn, i.2, ↓reduceDIte],
      List.getElem?_eq_getElem hi] at h1
    exact Option.some.inj h1
  exact ⟨hget 0, hget 1, hget 2, hget 3⟩

/-- Every point of `voxel2D a b nx ny` has `pointTopAngle` inside `[Γ₁, Γ₄]`. -/
theorem pointTopAngle_mem_Icc_sortedVertexAngles {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ voxel2D a b nx ny) :
    pointTopAngle s φ (p 0) (p 1) ∈
      Icc (sortedVertexAngles s a b φ nx ny 0) (sortedVertexAngles s a b φ nx ny 3) := by
  set Γ := sortedVertexAngles s a b φ nx ny
  have hpu := sourceHalfPlane_pos_of_mem_voxel2D hpos hp
  rw [sourceHalfPlane_def] at hpu
  have hv_lo : ∀ j : Fin 4,
      0 ≤ -Real.tan (Γ 0) * s + (Real.tan (Γ 0) * Real.cos φ - Real.sin φ) *
        voxelVertex2D a b nx ny j 0 + (Real.cos φ + Real.tan (Γ 0) * Real.sin φ) *
        voxelVertex2D a b nx ny j 1 := fun j ↦ by
    have hle := (tan_le_tan_iff (sortedVertexAngles_mem_Ioo ..) (vertexAngle_mem_Ioo ..)).mpr
      (sortedVertexAngles_bounds s a b φ nx ny j).1
    rw [vertexAngle_def, tan_pointTopAngle] at hle
    have hj := voxelInSourceHalfPlane_vertex hpos j
    rw [sourceHalfPlane_def] at hj
    have := (le_div_iff₀ hj).mp hle; linarith
  have hv_hi : ∀ j : Fin 4,
      0 ≤ Real.tan (Γ 3) * s + (Real.sin φ - Real.tan (Γ 3) * Real.cos φ) *
        voxelVertex2D a b nx ny j 0 + (-Real.cos φ - Real.tan (Γ 3) * Real.sin φ) *
        voxelVertex2D a b nx ny j 1 := fun j ↦ by
    have hle := (tan_le_tan_iff (vertexAngle_mem_Ioo ..) (sortedVertexAngles_mem_Ioo ..)).mpr
      (sortedVertexAngles_bounds s a b φ nx ny j).2
    rw [vertexAngle_def, tan_pointTopAngle] at hle
    have hj := voxelInSourceHalfPlane_vertex hpos j
    rw [sourceHalfPlane_def] at hj
    have := (div_le_iff₀ hj).mp hle; linarith
  have hlo := affine_nonneg_on_voxel2D (hv_lo 0) (hv_lo 1) (hv_lo 2) (hv_lo 3) hp
  have hhi := affine_nonneg_on_voxel2D (hv_hi 0) (hv_hi 1) (hv_hi 2) (hv_hi 3) hp
  refine ⟨(tan_le_tan_iff (sortedVertexAngles_mem_Ioo ..) (pointTopAngle_mem_Ioo ..)).mp ?_,
    (tan_le_tan_iff (pointTopAngle_mem_Ioo ..) (sortedVertexAngles_mem_Ioo ..)).mp ?_⟩
  · rw [tan_pointTopAngle]; exact (le_div_iff₀ hpu).mpr (by linarith)
  · rw [tan_pointTopAngle]; exact (div_le_iff₀ hpu).mpr (by linarith)

/-- Cumulative relative pixel-sector area
`volume.real (voxel2D ∩ {pointTopAngle ≤ β}) / (a * b)`. -/
def voxelSectorAreaRel2D (s a b φ : ℝ) (nx ny : ℤ) (β : ℝ) : ℝ :=
  volume.real (voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β}) / (a * b)

theorem voxelSectorAreaRel2D_def (s a b φ : ℝ) (nx ny : ℤ) (β : ℝ) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      volume.real (voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β}) / (a * b) := by rfl

private def rotQuarter2DIsoLocal :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rotQuarter2D
  map_add' p q := by ext i; fin_cases i <;> simp [rotQuarter2D_def]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  invFun p := WithLp.toLp 2 ![-p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  right_inv p := by ext i; fin_cases i <;> simp [rotQuarter2D_def]
  norm_map' p := by
    change ‖rotQuarter2D p‖ = ‖p‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, rotQuarter2D_apply_zero, rotQuarter2D_apply_one,
      Real.norm_eq_abs, sq_abs, neg_sq, add_comm]

/-- Quarter-turn rotations preserve `voxelSectorAreaRel2D`. -/
theorem voxelSectorAreaRel2D_rotQuarter2D (s a b φ : ℝ) (nx ny : ℤ) (β : ℝ) :
    voxelSectorAreaRel2D s b a (φ - Real.pi / 2) ny (-nx - 1) β =
      voxelSectorAreaRel2D s a b φ nx ny β := by
  let S' := voxel2D b a ny (-nx - 1) ∩ {p | pointTopAngle s (φ - Real.pi / 2) (p 0) (p 1) ≤ β}
  have hS' : MeasurableSet S' := (measurableSet_voxel2D ..).inter
    (measurableSet_Iic.preimage (measurable_pointTopAngle_eval ..))
  have hpre : rotQuarter2D ⁻¹' S' =
      voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β} := by
    ext p
    simp only [S', Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_voxel2D_rotQuarter2D_iff, rotQuarter2D_apply_zero, rotQuarter2D_apply_one,
      pointTopAngle_rotQuarter2D]
  rw [voxelSectorAreaRel2D_def, voxelSectorAreaRel2D_def, mul_comm b a, Measure.real, Measure.real,
    ← rotQuarter2DIsoLocal.measurePreserving.measure_preimage hS'.nullMeasurableSet]
  change (volume (rotQuarter2D ⁻¹' S')).toReal / (a * b) = _; rw [hpre]

theorem voxelSectorAreaRel2D_quarterTurnParams (s a b φ : ℝ) (nx ny : ℤ) (k : Fin 4) (β : ℝ) :
    let q := quarterTurnParams a b φ nx ny k
    voxelSectorAreaRel2D s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 β =
      voxelSectorAreaRel2D s a b φ nx ny β :=
  quarterTurnParams_ind (P := fun a' b' φ' nx' ny' ↦
      voxelSectorAreaRel2D s a' b' φ' nx' ny' β = voxelSectorAreaRel2D s a b φ nx ny β)
    (fun _ _ _ _ _ h ↦ (voxelSectorAreaRel2D_rotQuarter2D ..).trans h) rfl k

/-- Closed-form three-zone cumulative relative pixel-sector area `F(β)` (Section III.B). -/
def analyticCumArea2D (s a b φ : ℝ) (nx ny : ℤ) (β : ℝ) : ℝ :=
  let Γ := sortedVertexAngles s a b φ nx ny
  if β ≤ Γ 0 then 0
  else if β ≤ Γ 1 then areaRelTriangle2D a b φ (Γ 0) (Γ 1) β
  else if β ≤ Γ 2 then areaRelTriangle2D a b φ (Γ 0) (Γ 1) (Γ 1) +
    areaRelTrapezoid2D s a b φ nx (Γ 1) β
  else if β ≤ Γ 3 then 1 - areaRelTriangle2D a b φ (Γ 3) (Γ 2) β
  else 1

theorem analyticCumArea2D_def (s a b φ : ℝ) (nx ny : ℤ) (β : ℝ) :
    analyticCumArea2D s a b φ nx ny β =
      let Γ := sortedVertexAngles s a b φ nx ny
      if β ≤ Γ 0 then 0
      else if β ≤ Γ 1 then areaRelTriangle2D a b φ (Γ 0) (Γ 1) β
      else if β ≤ Γ 2 then areaRelTriangle2D a b φ (Γ 0) (Γ 1) (Γ 1) +
        areaRelTrapezoid2D s a b φ nx (Γ 1) β
      else if β ≤ Γ 3 then 1 - areaRelTriangle2D a b φ (Γ 3) (Γ 2) β
      else 1 := by rfl

private lemma intervalIntegral_affine (x₀ x₁ m c : ℝ) :
    ∫ x in x₀..x₁, (m * x + c) = (x₁ - x₀) * (m * (x₀ + x₁) / 2 + c) := by
  have hid : ∫ x in x₀..x₁, x = (x₁ - x₀) * (x₀ + x₁) / 2 := by
    have h1 : ∫ x in x₀..x₁, ((x₀ + x₁) - x) = ∫ x in x₀..x₁, x := by
      simpa [add_sub_cancel_left, add_sub_cancel_right] using
        intervalIntegral.integral_comp_sub_left (f := fun x : ℝ ↦ x) (x₀ + x₁) (a := x₀) (b := x₁)
    have h2 : (∫ x in x₀..x₁, ((x₀ + x₁) - x)) + ∫ x in x₀..x₁, x =
        ∫ x in x₀..x₁, (x₀ + x₁) := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [sub_add_cancel]
    rw [h1, intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hid,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_affine_triangle_abs {x₀ x₁ y₀ y₁ m c xstar x_c x_a : ℝ}
    (hx : x₀ < x₁) (hpair : (x_c = x₁ ∧ x_a = x₀) ∨ (x_c = x₀ ∧ x_a = x₁))
    (hlo : m * x_a + c ≤ y₀) (hgt : y₀ < m * x_c + c) (hhi : m * x_c + c ≤ y₁)
    (hroot : m * xstar + c = y₀) :
    ∫ x in x₀..x₁, max 0 (min y₁ (m * x + c) - y₀) =
      |(m * x_c + c - y₀) * (x_c - xstar)| / 2 := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun x ↦ max 0 (min y₁ (m * x + c) - y₀)) volume u v :=
    fun u v ↦ (continuous_const.max ((continuous_const.min (by fun_prop)).sub
      continuous_const)).intervalIntegrable u v
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm : 0 < m := by nlinarith
    have h0 : x_a ≤ xstar := by nlinarith
    have h1 : xstar ≤ x_c := by nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint x_a xstar) (hint xstar x_c)]
    have hz : ∫ x in x_a..xstar, max 0 (min y₁ (m * x + c) - y₀) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx' ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le h0] at hx'
      have hmx : m * x + c ≤ y₀ := by nlinarith [hx'.2]
      exact max_eq_left (by linarith [min_le_right y₁ (m * x + c)])
    have hp : ∫ x in xstar..x_c, max 0 (min y₁ (m * x + c) - y₀) =
        ∫ x in xstar..x_c, (m * x + (c - y₀)) :=
      intervalIntegral.integral_congr fun x hx' ↦ by
        rw [uIcc_of_le h1] at hx'
        rw [min_eq_right (by nlinarith [hx'.2]), max_eq_right (by nlinarith [hx'.1])]; ring
    rw [hz, zero_add, hp, intervalIntegral_affine,
      abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]; nlinarith
  · have hm : m < 0 := by nlinarith
    have h0 : x_c ≤ xstar := by nlinarith
    have h1 : xstar ≤ x_a := by nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint x_c xstar) (hint xstar x_a)]
    have hp : ∫ x in x_c..xstar, max 0 (min y₁ (m * x + c) - y₀) =
        ∫ x in x_c..xstar, (m * x + (c - y₀)) :=
      intervalIntegral.integral_congr fun x hx' ↦ by
        rw [uIcc_of_le h0] at hx'
        rw [min_eq_right (by nlinarith [hx'.1]), max_eq_right (by nlinarith [hx'.2])]; ring
    have hz : ∫ x in xstar..x_a, max 0 (min y₁ (m * x + c) - y₀) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx' ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le h1] at hx'
      have hmx : m * x + c ≤ y₀ := by nlinarith [hx'.1]
      exact max_eq_left (by linarith [min_le_right y₁ (m * x + c)])
    rw [hz, add_zero, hp, intervalIntegral_affine,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]; nlinarith

private lemma max_zero_min_add_reflect {y₀ y₁ r : ℝ} (hy : y₀ ≤ y₁) :
    max 0 (min y₁ r - y₀) + max 0 (min y₁ (y₁ + y₀ - r) - y₀) = y₁ - y₀ := by
  rcases le_total r y₀ with h1 | h1
  · rw [min_eq_right (h1.trans hy), max_eq_left (by linarith),
      min_eq_left (by linarith), max_eq_right (by linarith), zero_add]
  · rcases le_total r y₁ with h2 | h2
    · rw [min_eq_right h2, max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left h2, max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_left (by linarith), add_zero]

private lemma sin_mul_sub_ne_zero_of_ne_angle {s φ x₁ x₂ y : ℝ}
    (hpos₁ : 0 < sourceHalfPlane s φ x₁ y) (hpos₂ : 0 < sourceHalfPlane s φ x₂ y)
    (hne : pointTopAngle s φ x₁ y ≠ pointTopAngle s φ x₂ y) :
    s * Real.sin φ - y ≠ 0 := fun h0 ↦ by
  have hh := tan_pointTopAngle_sub_horizontal hpos₁ hpos₂
  rw [h0, mul_zero, zero_div, sub_eq_zero] at hh
  exact hne (Real.strictMonoOn_tan.injOn (pointTopAngle_mem_Ioo ..) (pointTopAngle_mem_Ioo ..) hh)

private lemma voxelSectorAreaRel2D_eq_integral {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤ β)
    (hβ₂ : β ≤ max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β x) - (ny : ℝ) * b)) / (a * b) := by
  have hβ_Ioo : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (min_max_vertexAngle_mem_Ioo ..).1.1 hβ₁,
     lt_of_le_of_lt hβ₂ (min_max_vertexAngle_mem_Ioo ..).2.2⟩
  have hcos := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog hβ₁ hβ₂
  have hset : voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β} =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) ∧
        p 1 ∈ Icc ((ny : ℝ) * b) (((ny : ℝ) + 1) * b) ∧ p 1 ≤ rayY s φ β (p 0)} := by
    ext p; exact ⟨fun ⟨hp, hle⟩ ↦ ⟨(mem_voxel2D_iff.mp hp).1, (mem_voxel2D_iff.mp hp).2,
        (pointTopAngle_le_iff_le_rayY (sourceHalfPlane_pos_of_mem_voxel2D hpos hp)
          hβ_Ioo hcos).mp hle⟩,
      fun ⟨hx, hy, hle⟩ ↦ ⟨⟨hx, hy⟩, (pointTopAngle_le_iff_le_rayY
        (sourceHalfPlane_pos_of_mem_voxel2D hpos ⟨hx, hy⟩) hβ_Ioo hcos).mpr hle⟩⟩
  have hcont : Continuous (rayY s φ β) := by
    rw [show rayY s φ β = fun x ↦ s * Real.sin φ - (s * Real.cos φ - x) * Real.tan (φ - β) from
      funext (rayY_def s φ β)]; fun_prop
  rw [voxelSectorAreaRel2D_def, hset, volume_real_rect_inter_le_graph (by linarith) hcont]

private lemma integral_bottom_tri_eq {s a b φ β x_c x_a : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hcos : 0 < Real.cos (φ - β))
    (hpair : (x_c = ((nx : ℝ) + 1) * a ∧ x_a = (nx : ℝ) * a) ∨
      (x_c = (nx : ℝ) * a ∧ x_a = ((nx : ℝ) + 1) * a))
    (hpos_c : 0 < sourceHalfPlane s φ x_c ((ny : ℝ) * b))
    (hpos_a : 0 < sourceHalfPlane s φ x_a ((ny : ℝ) * b))
    (hne : pointTopAngle s φ x_c ((ny : ℝ) * b) ≠ pointTopAngle s φ x_a ((ny : ℝ) * b))
    (hlo : rayY s φ β x_a ≤ (ny : ℝ) * b) (hgt : (ny : ℝ) * b < rayY s φ β x_c)
    (hhi : rayY s φ β x_c ≤ ((ny : ℝ) + 1) * b) :
    (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β x) - (ny : ℝ) * b)) / (a * b) =
      areaRelTriangle2D a b φ (pointTopAngle s φ x_c ((ny : ℝ) * b))
        (pointTopAngle s φ x_a ((ny : ℝ) * b)) β := by
  have hray : ∀ x, rayY s φ β x =
      Real.tan (φ - β) * x + (s * Real.sin φ - s * Real.cos φ * Real.tan (φ - β)) :=
    fun x ↦ by rw [rayY_def]; ring
  have hsin : Real.sin (φ - β) ≠ 0 := fun hs ↦ by
    have hd : rayY s φ β x_c - rayY s φ β x_a =
        (x_c - x_a) * (Real.sin (φ - β) / Real.cos (φ - β)) := by
      rw [rayY_def, rayY_def, Real.tan_eq_sin_div_cos]; ring
    rw [hs, zero_div, mul_zero] at hd; linarith
  have hroot : Real.tan (φ - β) * rayX s φ β ((ny : ℝ) * b) +
      (s * Real.sin φ - s * Real.cos φ * Real.tan (φ - β)) = (ny : ℝ) * b := by
    rw [rayX_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp [hcos.ne', hsin]; ring
  have hδ : |x_a - x_c| = a := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (nx : ℝ) * a - ((nx : ℝ) + 1) * a = -a by ring, abs_neg, abs_of_pos ha]
    · rw [show ((nx : ℝ) + 1) * a - (nx : ℝ) * a = a by ring, abs_of_pos ha]
  simp_rw [hray]
  rw [integral_affine_triangle_abs (by linarith) hpair (by rwa [← hray]) (by rwa [← hray])
    (by rwa [← hray]) hroot, ← hray, div_div, show (2 : ℝ) * (a * b) = 2 * a * b by ring]
  have hleg := areaRelTriangle2D_eq_corner_legs (s := s) (a := a) (b := b) (φ := φ)
    (x_c := x_c) (y_c := (ny : ℝ) * b) (δ := x_a - x_c) (β := β)
    ha hb hδ hpos_c (by simpa [add_sub_cancel] using hpos_a)
    (sin_mul_sub_ne_zero_of_ne_angle hpos_c hpos_a hne) hcos.ne' hsin
  simpa [add_sub_cancel] using hleg

private lemma integral_top_tri_eq {s a b φ β x_c x_a : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hcos : 0 < Real.cos (φ - β))
    (hpair : (x_c = ((nx : ℝ) + 1) * a ∧ x_a = (nx : ℝ) * a) ∨
      (x_c = (nx : ℝ) * a ∧ x_a = ((nx : ℝ) + 1) * a))
    (hpos_c : 0 < sourceHalfPlane s φ x_c (((ny : ℝ) + 1) * b))
    (hpos_a : 0 < sourceHalfPlane s φ x_a (((ny : ℝ) + 1) * b))
    (hne : pointTopAngle s φ x_c (((ny : ℝ) + 1) * b) ≠
      pointTopAngle s φ x_a (((ny : ℝ) + 1) * b))
    (hlo : ((ny : ℝ) + 1) * b ≤ rayY s φ β x_a) (hgt : rayY s φ β x_c < ((ny : ℝ) + 1) * b)
    (hhi : (ny : ℝ) * b ≤ rayY s φ β x_c) :
    (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b)
          (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x) - (ny : ℝ) * b)) / (a * b) =
      areaRelTriangle2D a b φ (pointTopAngle s φ x_c (((ny : ℝ) + 1) * b))
        (pointTopAngle s φ x_a (((ny : ℝ) + 1) * b)) β := by
  set m := -Real.tan (φ - β)
  set c := ((ny : ℝ) + 1) * b + (ny : ℝ) * b - (s * Real.sin φ - s * Real.cos φ * Real.tan (φ - β))
  have haff : ∀ x, ((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x = m * x + c :=
    fun x ↦ by dsimp only [m, c]; rw [rayY_def]; ring
  have hsin : Real.sin (φ - β) ≠ 0 := fun hs ↦ by
    have hd : rayY s φ β x_c - rayY s φ β x_a =
        (x_c - x_a) * (Real.sin (φ - β) / Real.cos (φ - β)) := by
      rw [rayY_def, rayY_def, Real.tan_eq_sin_div_cos]; ring
    rw [hs, zero_div, mul_zero] at hd; linarith
  have hroot : m * rayX s φ β (((ny : ℝ) + 1) * b) + c = (ny : ℝ) * b := by
    dsimp only [m, c]; rw [rayX_def, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    field_simp [hcos.ne', hsin]; ring
  have hδ : |x_a - x_c| = a := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (nx : ℝ) * a - ((nx : ℝ) + 1) * a = -a by ring, abs_neg, abs_of_pos ha]
    · rw [show ((nx : ℝ) + 1) * a - (nx : ℝ) * a = a by ring, abs_of_pos ha]
  simp_rw [haff]
  rw [integral_affine_triangle_abs (by linarith) hpair (by rw [← haff]; linarith)
    (by rw [← haff]; linarith) (by rw [← haff]; linarith) hroot, ← haff, div_div,
    show (2 : ℝ) * (a * b) = 2 * a * b by ring,
    show (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x_c - (ny : ℝ) * b) *
        (x_c - rayX s φ β (((ny : ℝ) + 1) * b)) =
      -((rayY s φ β x_c - ((ny : ℝ) + 1) * b) * (x_c - rayX s φ β (((ny : ℝ) + 1) * b))) by ring,
    abs_neg]
  have hleg := areaRelTriangle2D_eq_corner_legs (s := s) (a := a) (b := b) (φ := φ)
    (x_c := x_c) (y_c := ((ny : ℝ) + 1) * b) (δ := x_a - x_c) (β := β)
    ha hb hδ hpos_c (by simpa [add_sub_cancel] using hpos_a)
    (sin_mul_sub_ne_zero_of_ne_angle hpos_c hpos_a hne) hcos.ne' hsin
  simpa [add_sub_cancel] using hleg

/-- **Genuine 2D Lebesgue measure theorem for Triangle `A₃` (Zone 1)**: for `Γ₁ ≤ β ≤ Γ₂`,
`voxelSectorAreaRel2D s a b φ nx ny β = areaRelTriangle2D a b φ (Γ₁) (Γ₂) β`. -/
theorem volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : sortedVertexAngles s a b φ nx ny 0 ≤ β)
    (hβ₂ : β ≤ sortedVertexAngles s a b φ nx ny 1) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      areaRelTriangle2D a b φ (sortedVertexAngles s a b φ nx ny 0)
        (sortedVertexAngles s a b φ nx ny 1) β := by
  obtain ⟨hG0, hG1, _, _⟩ := sortedVertexAngles_eq_of_wlog hwlog
  rw [hG0] at hβ₁ ⊢; rw [hG1] at hβ₂ ⊢
  have hβ_max := hβ₂.trans (hwlog.trans min_le_max)
  have hβ_Ioo : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (min_max_vertexAngle_mem_Ioo ..).1.1 hβ₁,
     lt_of_le_of_lt hβ_max (min_max_vertexAngle_mem_Ioo ..).2.2⟩
  have hcos := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog hβ₁ hβ_max
  rw [voxelSectorAreaRel2D_eq_integral ha hb hpos hwlog hβ₁ hβ_max]
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_gt
  · rw [areaRelTriangle2D_eq_corner]
    set β₀ := min (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1)
    have hle0 := (le_pointTopAngle_iff_rayY_le (voxelInSourceHalfPlane_vertex hpos 0)
      hβ_Ioo hcos).mp (min_le_left _ _)
    have hle1 := (le_pointTopAngle_iff_rayY_le (voxelInSourceHalfPlane_vertex hpos 1)
      hβ_Ioo hcos).mp (min_le_right _ _)
    have hz : ∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β₀ x) - (ny : ℝ) * b) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hx
      have hrx : rayY s φ β₀ x ≤ (ny : ℝ) * b := by
        simp only [rayY_def, voxelVertex2D_zero_apply_zero, voxelVertex2D_zero_apply_one,
          voxelVertex2D_one_apply_zero, voxelVertex2D_one_apply_one] at hle0 hle1 ⊢
        rcases le_total 0 (Real.tan (φ - β₀)) with ht | ht <;> nlinarith [hx.1, hx.2]
      have hmin := min_le_right (((ny : ℝ) + 1) * b) (rayY s φ β₀ x)
      exact max_eq_left (by linarith)
    rw [hz, zero_div]
  · rcases lt_trichotomy (vertexAngle s a b φ nx ny 1) (vertexAngle s a b φ nx ny 0)
      with h10 | h10 | h01
    · simp only [min_eq_right h10.le, max_eq_left h10.le] at hβ_gt hβ₂ ⊢
      exact integral_bottom_tri_eq ha hb hcos (Or.inl ⟨rfl, rfl⟩)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 1)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 0)
        (by
          simp only [voxelVertex2D_one_apply_zero, voxelVertex2D_zero_apply_zero,
            ← vertexAngle_one_eq, ← vertexAngle_zero_eq]
          exact h10.ne)
        ((le_pointTopAngle_iff_rayY_le
          (by simpa using voxelInSourceHalfPlane_vertex hpos 0) hβ_Ioo hcos).mp hβ₂)
        ((pointTopAngle_lt_iff_lt_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 1) hβ_Ioo hcos).mp hβ_gt)
        ((le_pointTopAngle_iff_rayY_le
          (by simpa using voxelInSourceHalfPlane_vertex hpos 2) hβ_Ioo hcos).mp
          (hβ₂.trans ((le_max_left _ _).trans (hwlog.trans (min_le_left _ _)))))
    · simp only [h10, min_self, max_self] at hβ_gt hβ₂; linarith
    · simp only [min_eq_left h01.le, max_eq_right h01.le] at hβ_gt hβ₂ ⊢
      exact integral_bottom_tri_eq ha hb hcos (Or.inr ⟨rfl, rfl⟩)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 0)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 1)
        (by
          simp only [voxelVertex2D_zero_apply_zero, voxelVertex2D_one_apply_zero,
            ← vertexAngle_zero_eq, ← vertexAngle_one_eq]
          exact h01.ne)
        ((le_pointTopAngle_iff_rayY_le
          (by simpa using voxelInSourceHalfPlane_vertex hpos 1) hβ_Ioo hcos).mp hβ₂)
        ((pointTopAngle_lt_iff_lt_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 0) hβ_Ioo hcos).mp hβ_gt)
        ((le_pointTopAngle_iff_rayY_le
          (by simpa using voxelInSourceHalfPlane_vertex hpos 3) hβ_Ioo hcos).mp
          (hβ₂.trans ((le_max_right _ _).trans (hwlog.trans (min_le_right _ _)))))

private lemma voxelSectorAreaRel2D_zone2_linear {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : sortedVertexAngles s a b φ nx ny 1 ≤ β)
    (hβ₂ : β ≤ sortedVertexAngles s a b φ nx ny 2) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      (rayY s φ β (((nx : ℝ) + 1 / 2) * a) - (ny : ℝ) * b) / b := by
  obtain ⟨_, hG1, hG2, _⟩ := sortedVertexAngles_eq_of_wlog hwlog
  rw [hG1] at hβ₁; rw [hG2] at hβ₂
  have hβ_min := min_le_max.trans hβ₁; have hβ_max := hβ₂.trans min_le_max
  have hβ_Ioo : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (min_max_vertexAngle_mem_Ioo ..).1.1 hβ_min,
     lt_of_le_of_lt hβ_max (min_max_vertexAngle_mem_Ioo ..).2.2⟩
  have hcos := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog hβ_min hβ_max
  have hlo0 := (pointTopAngle_le_iff_le_rayY (voxelInSourceHalfPlane_vertex hpos 0)
    hβ_Ioo hcos).mp ((le_max_left _ _).trans hβ₁)
  have hlo1 := (pointTopAngle_le_iff_le_rayY (voxelInSourceHalfPlane_vertex hpos 1)
    hβ_Ioo hcos).mp ((le_max_right _ _).trans hβ₁)
  have hhi2 := (le_pointTopAngle_iff_rayY_le (voxelInSourceHalfPlane_vertex hpos 2)
    hβ_Ioo hcos).mp (hβ₂.trans (min_le_left _ _))
  have hhi3 := (le_pointTopAngle_iff_rayY_le (voxelInSourceHalfPlane_vertex hpos 3)
    hβ_Ioo hcos).mp (hβ₂.trans (min_le_right _ _))
  rw [voxelSectorAreaRel2D_eq_integral ha hb hpos hwlog hβ_min hβ_max]
  have hcongr : ∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
      max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β x) - (ny : ℝ) * b) =
      ∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        (Real.tan (φ - β) * x +
          (s * Real.sin φ - s * Real.cos φ * Real.tan (φ - β) - (ny : ℝ) * b)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hlo : (ny : ℝ) * b ≤ rayY s φ β x := by
      simp only [rayY_def, voxelVertex2D_zero_apply_zero, voxelVertex2D_zero_apply_one,
        voxelVertex2D_one_apply_zero, voxelVertex2D_one_apply_one] at hlo0 hlo1 ⊢
      rcases le_total 0 (Real.tan (φ - β)) with ht | ht <;> nlinarith [hx.1, hx.2]
    have hhi : rayY s φ β x ≤ ((ny : ℝ) + 1) * b := by
      simp only [rayY_def, voxelVertex2D_two_apply_zero, voxelVertex2D_two_apply_one,
        voxelVertex2D_three_apply_zero, voxelVertex2D_three_apply_one] at hhi2 hhi3 ⊢
      rcases le_total 0 (Real.tan (φ - β)) with ht | ht <;> nlinarith [hx.1, hx.2]
    rw [min_eq_right hhi, max_eq_right (by linarith), rayY_def]; ring
  rw [hcongr, intervalIntegral_affine, rayY_def]; field_simp [ha.ne', hb.ne']; ring

/-- Difference of cumulative pixel-sector areas in Zone 2 equals `areaRelTrapezoid2D`. -/
theorem voxelSectorAreaRel2D_zone2_sub {s a b φ β₁ β₂ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (h1 : sortedVertexAngles s a b φ nx ny 1 ≤ β₁) (h12 : β₁ ≤ β₂)
    (h2 : β₂ ≤ sortedVertexAngles s a b φ nx ny 2) :
    voxelSectorAreaRel2D s a b φ nx ny β₂ - voxelSectorAreaRel2D s a b φ nx ny β₁ =
      areaRelTrapezoid2D s a b φ nx β₁ β₂ := by
  rw [voxelSectorAreaRel2D_zone2_linear ha hb hpos hwlog (h1.trans h12) h2,
    voxelSectorAreaRel2D_zone2_linear ha hb hpos hwlog h1 (h12.trans h2),
    areaRelTrapezoid2D_def, rayY_def, rayY_def]
  obtain ⟨_, hG1, hG2, _⟩ := sortedVertexAngles_eq_of_wlog hwlog
  have hcos1 := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog
    (min_le_max.trans (hG1 ▸ h1)) ((h12.trans h2).trans (hG2 ▸ min_le_max))
  have hcos2 := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog
    (min_le_max.trans (hG1 ▸ (h1.trans h12))) (h2.trans (hG2 ▸ min_le_max))
  have hs : 0 ≤ s * Real.cos φ - ((nx : ℝ) + 1 / 2) * a := by
    linarith [nx_succ_mul_lt_source_cos ha hb hpos hwlog]
  have htan : 0 ≤ Real.tan (φ - β₁) - Real.tan (φ - β₂) := by
    have hdiff : Real.tan (φ - β₁) - Real.tan (φ - β₂) =
        Real.sin (β₂ - β₁) / (Real.cos (φ - β₁) * Real.cos (φ - β₂)) := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
        show β₂ - β₁ = (φ - β₁) - (φ - β₂) by ring, Real.sin_sub (φ - β₁) (φ - β₂)]
      field_simp [hcos1.ne', hcos2.ne']
    rw [hdiff]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [(sortedVertexAngles_mem_Ioo s a b φ nx ny 1).1,
        (sortedVertexAngles_mem_Ioo s a b φ nx ny 2).2])) (mul_pos hcos1 hcos2).le
  rw [abs_of_nonneg hs, abs_of_nonneg htan]; ring

private lemma volume_real_voxel2D_inter_Ico_and_Icc {s a b φ β₁ β₂ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hpos : VoxelInSourceHalfPlane s a b φ nx ny) (h12 : β₁ ≤ β₂) :
    volume.real (voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ∈ Ico β₁ β₂}) / (a * b) =
        voxelSectorAreaRel2D s a b φ nx ny β₂ - voxelSectorAreaRel2D s a b φ nx ny β₁ ∧
    volume.real (voxel2D a b nx ny ∩
        {p | β₁ ≤ pointTopAngle s φ (p 0) (p 1) ∧ pointTopAngle s φ (p 0) (p 1) ≤ β₂}) / (a * b) =
        voxelSectorAreaRel2D s a b φ nx ny β₂ - voxelSectorAreaRel2D s a b φ nx ny β₁ := by
  let A₁ := voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β₁}
  let A₂ := voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β₂}
  let D := voxel2D a b nx ny ∩
    {p | β₁ < pointTopAngle s φ (p 0) (p 1) ∧ pointTopAngle s φ (p 0) (p 1) ≤ β₂}
  have hfin : ∀ S, S ⊆ voxel2D a b nx ny → volume S ≠ ⊤ := fun S hS ↦
    ne_top_of_le_ne_top (by rw [volume_voxel2D ha.le b nx ny]; exact ENNReal.ofReal_ne_top)
      (measure_mono hS)
  have hmeasD : MeasurableSet D := (measurableSet_voxel2D ..).inter
    (measurableSet_Ioc.preimage (measurable_pointTopAngle_eval s φ))
  have hunion : A₂ = A₁ ∪ D := by
    ext p; simp only [A₁, A₂, D, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hp, hle⟩ ↦ (le_or_gt _ β₁).elim (fun h ↦ Or.inl ⟨hp, h⟩)
        (fun h ↦ Or.inr ⟨hp, h, hle⟩),
      fun h ↦ h.elim (fun ⟨hp, h⟩ ↦ ⟨hp, h.trans h12⟩) (fun ⟨hp, _, h⟩ ↦ ⟨hp, h⟩)⟩
  have hdisj : Disjoint A₁ D := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
  have hsub : volume.real D = volume.real A₂ - volume.real A₁ := by
    have := measureReal_union hdisj hmeasD (hfin A₁ inter_subset_left) (hfin D inter_subset_left)
    rw [← hunion] at this; linarith
  have hIco : volume (voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ∈ Ico β₁ β₂}) =
      volume D := by
    refine measure_eq_of_diff_null
      (measure_mono_null ?_ (volume_voxel2D_inter_angle_eq_zero hpos β₁))
      (measure_mono_null ?_ (volume_voxel2D_inter_angle_eq_zero hpos β₂))
    · rintro p ⟨⟨hp, h1, h2⟩, hnd⟩
      exact ⟨hp, le_antisymm (not_lt.mp fun hlt ↦ hnd ⟨hp, hlt, h2.le⟩) h1⟩
    · rintro p ⟨⟨hp, h1, h2⟩, hnc⟩
      exact ⟨hp, le_antisymm h2 (not_lt.mp fun hlt ↦ hnc ⟨hp, h1.le, hlt⟩)⟩
  have hIcc : volume (voxel2D a b nx ny ∩
        {p | β₁ ≤ pointTopAngle s φ (p 0) (p 1) ∧ pointTopAngle s φ (p 0) (p 1) ≤ β₂}) =
      volume D := by
    refine measure_eq_of_diff_null
      (measure_mono_null ?_ (volume_voxel2D_inter_angle_eq_zero hpos β₁))
      (measure_mono_null ?_ (measure_empty (μ := volume)))
    · rintro p ⟨⟨hp, h1, h2⟩, hnd⟩
      exact ⟨hp, le_antisymm (not_lt.mp fun hlt ↦ hnd ⟨hp, hlt, h2⟩) h1⟩
    · rintro p ⟨⟨hp, h1, h2⟩, hnc⟩
      exact absurd ⟨hp, h1.le, h2⟩ hnc
  simp only [voxelSectorAreaRel2D_def, ← sub_div]
  exact ⟨by rw [Measure.real, hIco, ← Measure.real, hsub],
    by rw [Measure.real, hIcc, ← Measure.real, hsub]⟩

/-- **Genuine 2D Lebesgue measure theorem for Trapezoid `A₄` (Zone 2)**: for `Γ₂ ≤ β₁ ≤ β₂ ≤ Γ₃`,
the relative 2D Lebesgue measure of `voxel2D ∩ {β₁ ≤ pointTopAngle ≤ β₂}` equals `A₄`. -/
theorem volume_real_voxel2D_inter_trap_eq_areaRelTrapezoid2D {s a b φ β₁ β₂ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (h1 : sortedVertexAngles s a b φ nx ny 1 ≤ β₁) (h12 : β₁ ≤ β₂)
    (h2 : β₂ ≤ sortedVertexAngles s a b φ nx ny 2) :
    volume.real (voxel2D a b nx ny ∩
        {p | β₁ ≤ pointTopAngle s φ (p 0) (p 1) ∧ pointTopAngle s φ (p 0) (p 1) ≤ β₂}) / (a * b) =
      areaRelTrapezoid2D s a b φ nx β₁ β₂ := by
  rw [(volume_real_voxel2D_inter_Ico_and_Icc ha hpos h12).2,
    voxelSectorAreaRel2D_zone2_sub ha hb hpos hwlog h1 h12 h2]

/-- Cumulative area in Zone 2 (`Γ₂ ≤ β ≤ Γ₃`): `A₃(φ, Γ₁, Γ₂, Γ₂) + A₄(φ, nx, Γ₂, β)`. -/
theorem voxelSectorAreaRel2D_zone2 {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : sortedVertexAngles s a b φ nx ny 1 ≤ β)
    (hβ₂ : β ≤ sortedVertexAngles s a b φ nx ny 2) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      areaRelTriangle2D a b φ (sortedVertexAngles s a b φ nx ny 0)
        (sortedVertexAngles s a b φ nx ny 1) (sortedVertexAngles s a b φ nx ny 1) +
      areaRelTrapezoid2D s a b φ nx (sortedVertexAngles s a b φ nx ny 1) β := by
  have h1 := volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D ha hb hpos hwlog
    (sortedVertexAngles_mono s a b φ nx ny (by decide)) le_rfl
  linarith [voxelSectorAreaRel2D_zone2_sub ha hb hpos hwlog le_rfl hβ₁ hβ₂]

/-- **Genuine 2D Lebesgue measure theorem for Zone 3 (`Γ₃ ≤ β ≤ Γ₄`)**:
`voxelSectorAreaRel2D s a b φ nx ny β = 1 - areaRelTriangle2D a b φ (Γ₄) (Γ₃) β`. -/
theorem volume_real_voxel2D_inter_sector_zone3 {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hβ₁ : sortedVertexAngles s a b φ nx ny 2 ≤ β)
    (hβ₂ : β ≤ sortedVertexAngles s a b φ nx ny 3) :
    voxelSectorAreaRel2D s a b φ nx ny β =
      1 - areaRelTriangle2D a b φ (sortedVertexAngles s a b φ nx ny 3)
        (sortedVertexAngles s a b φ nx ny 2) β := by
  obtain ⟨_, _, hG2, hG3⟩ := sortedVertexAngles_eq_of_wlog hwlog
  rw [hG2] at hβ₁ ⊢; rw [hG3] at hβ₂ ⊢
  have hβ_min := (min_le_max.trans hwlog).trans hβ₁
  have hβ_Ioo : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (min_max_vertexAngle_mem_Ioo ..).1.1 hβ_min,
     lt_of_le_of_lt hβ₂ (min_max_vertexAngle_mem_Ioo ..).2.2⟩
  have hcos := cos_sub_pos_of_mem_Icc_vertexAngles ha hb hpos hwlog hβ_min hβ₂
  have hrefl : voxelSectorAreaRel2D s a b φ nx ny β =
      1 - (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b)
          (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x) - (ny : ℝ) * b)) / (a * b) := by
    rw [voxelSectorAreaRel2D_eq_integral ha hb hpos hwlog hβ_min hβ₂]
    have hcont : Continuous (rayY s φ β) := by
      rw [show rayY s φ β = fun x ↦ s * Real.sin φ - (s * Real.cos φ - x) * Real.tan (φ - β) from
        funext (rayY_def s φ β)]; fun_prop
    have hi1 : IntervalIntegrable
        (fun x ↦ max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β x) - (ny : ℝ) * b))
        volume ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) :=
      (continuous_const.max ((continuous_const.min hcont).sub continuous_const)).intervalIntegrable
        _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ max 0 (min (((ny : ℝ) + 1) * b)
          (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x) - (ny : ℝ) * b))
        volume ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) :=
      (continuous_const.max ((continuous_const.min (continuous_const.sub hcont)).sub
        continuous_const)).intervalIntegrable _ _
    have hsum : (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
          max 0 (min (((ny : ℝ) + 1) * b) (rayY s φ β x) - (ny : ℝ) * b)) +
        (∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
          max 0 (min (((ny : ℝ) + 1) * b)
            (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β x) - (ny : ℝ) * b)) = a * b := by
      rw [← intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_congr (g := fun _ ↦ ((ny : ℝ) + 1) * b - (ny : ℝ) * b) fun x _ ↦
          max_zero_min_add_reflect (by linarith),
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self (mul_pos ha hb).ne']
  rw [hrefl]; congr 1
  rcases eq_or_lt_of_le hβ₂ with rfl | hβ_lt
  · rw [areaRelTriangle2D_eq_corner]
    set β₃ := max (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)
    have hge2 := (pointTopAngle_le_iff_le_rayY (voxelInSourceHalfPlane_vertex hpos 2)
      hβ_Ioo hcos).mp (le_max_left _ _)
    have hge3 := (pointTopAngle_le_iff_le_rayY (voxelInSourceHalfPlane_vertex hpos 3)
      hβ_Ioo hcos).mp (le_max_right _ _)
    have hz : ∫ x in ((nx : ℝ) * a)..(((nx : ℝ) + 1) * a),
        max 0 (min (((ny : ℝ) + 1) * b)
          (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β₃ x) - (ny : ℝ) * b) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le (by linarith)] at hx
      have hrx : ((ny : ℝ) + 1) * b ≤ rayY s φ β₃ x := by
        simp only [rayY_def, voxelVertex2D_two_apply_zero, voxelVertex2D_two_apply_one,
          voxelVertex2D_three_apply_zero, voxelVertex2D_three_apply_one] at hge2 hge3 ⊢
        rcases le_total 0 (Real.tan (φ - β₃)) with ht | ht <;> nlinarith [hx.1, hx.2]
      have hmin := min_le_right (((ny : ℝ) + 1) * b)
        (((ny : ℝ) + 1) * b + (ny : ℝ) * b - rayY s φ β₃ x)
      exact max_eq_left (by linarith)
    rw [hz, zero_div]
  · rcases lt_trichotomy (vertexAngle s a b φ nx ny 3) (vertexAngle s a b φ nx ny 2)
      with h32 | h32 | h23
    · simp only [min_eq_right h32.le, max_eq_left h32.le] at hβ₁ hβ_lt ⊢
      exact integral_top_tri_eq ha hb hcos (Or.inl ⟨rfl, rfl⟩)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 2)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 3)
        (by
          simp only [voxelVertex2D_two_apply_zero, voxelVertex2D_three_apply_zero,
            ← vertexAngle_two_eq, ← vertexAngle_three_eq]
          exact h32.ne')
        ((pointTopAngle_le_iff_le_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 3) hβ_Ioo hcos).mp hβ₁)
        ((lt_pointTopAngle_iff_rayY_lt
          (by simpa using voxelInSourceHalfPlane_vertex hpos 2) hβ_Ioo hcos).mp hβ_lt)
        ((pointTopAngle_le_iff_le_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 1) hβ_Ioo hcos).mp
          (((le_max_right _ _).trans (hwlog.trans (min_le_right _ _))).trans hβ₁))
    · simp only [h32, min_self, max_self] at hβ₁ hβ_lt; linarith
    · simp only [min_eq_left h23.le, max_eq_right h23.le] at hβ₁ hβ_lt ⊢
      exact integral_top_tri_eq ha hb hcos (Or.inr ⟨rfl, rfl⟩)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 3)
        (by simpa using voxelInSourceHalfPlane_vertex hpos 2)
        (by
          simp only [voxelVertex2D_three_apply_zero, voxelVertex2D_two_apply_zero,
            ← vertexAngle_three_eq, ← vertexAngle_two_eq]
          exact h23.ne')
        ((pointTopAngle_le_iff_le_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 2) hβ_Ioo hcos).mp hβ₁)
        ((lt_pointTopAngle_iff_rayY_lt
          (by simpa using voxelInSourceHalfPlane_vertex hpos 3) hβ_Ioo hcos).mp hβ_lt)
        ((pointTopAngle_le_iff_le_rayY
          (by simpa using voxelInSourceHalfPlane_vertex hpos 0) hβ_Ioo hcos).mp
          (((le_max_left _ _).trans (hwlog.trans (min_le_left _ _))).trans hβ₁))

/-- For `β ≤ Γ₁`, `voxelSectorAreaRel2D s a b φ nx ny β = 0`. -/
theorem voxelSectorAreaRel2D_eq_zero_of_le {s a b φ β : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hβ : β ≤ sortedVertexAngles s a b φ nx ny 0) :
    voxelSectorAreaRel2D s a b φ nx ny β = 0 := by
  have hsub : voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β} ⊆
      voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) = β} := fun p ⟨hp, hle⟩ ↦
    ⟨hp, le_antisymm hle (hβ.trans (pointTopAngle_mem_Icc_sortedVertexAngles hpos hp).1)⟩
  rw [voxelSectorAreaRel2D_def, Measure.real,
    measure_mono_null hsub (volume_voxel2D_inter_angle_eq_zero hpos β), ENNReal.toReal_zero,
    zero_div]

/-- For `Γ₄ ≤ β`, `voxelSectorAreaRel2D s a b φ nx ny β = 1`. -/
theorem voxelSectorAreaRel2D_eq_one_of_ge {s a b φ β : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hβ : sortedVertexAngles s a b φ nx ny 3 ≤ β) :
    voxelSectorAreaRel2D s a b φ nx ny β = 1 := by
  have heq : voxel2D a b nx ny ∩ {p | pointTopAngle s φ (p 0) (p 1) ≤ β} = voxel2D a b nx ny :=
    inter_eq_left.mpr fun p hp ↦ (pointTopAngle_mem_Icc_sortedVertexAngles hpos hp).2.trans hβ
  rw [voxelSectorAreaRel2D_def, heq, volume_real_voxel2D ha.le hb.le, div_self (mul_pos ha hb).ne']

/-- **Master three-zone cumulative area theorem (Section III.B)**: for every `β : ℝ`, the genuine
2D Lebesgue measure `voxelSectorAreaRel2D s a b φ nx ny β` equals `analyticCumArea2D`. -/
theorem voxelSectorAreaRel2D_eq_analyticCumArea2D {s a b φ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) (β : ℝ) :
    voxelSectorAreaRel2D s a b φ nx ny β = analyticCumArea2D s a b φ nx ny β := by
  rw [analyticCumArea2D_def]; dsimp only
  split_ifs with h0 h1 h2 h3
  · exact voxelSectorAreaRel2D_eq_zero_of_le hpos h0
  · exact volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D ha hb hpos hwlog
      (le_of_not_ge h0) h1
  · exact voxelSectorAreaRel2D_zone2 ha hb hpos hwlog (le_of_not_ge h1) h2
  · exact volume_real_voxel2D_inter_sector_zone3 ha hb hpos hwlog (le_of_not_ge h2) h3
  · exact voxelSectorAreaRel2D_eq_one_of_ge ha hb hpos (le_of_not_ge h3)

/-- **Three-zone partition of unity**: the two outer triangles and central trapezoid sum to `1`. -/
theorem partition_of_unity_2D {s a b φ : ℝ} {nx ny : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    let Γ := sortedVertexAngles s a b φ nx ny
    areaRelTriangle2D a b φ (Γ 0) (Γ 1) (Γ 1) +
      areaRelTrapezoid2D s a b φ nx (Γ 1) (Γ 2) +
      areaRelTriangle2D a b φ (Γ 3) (Γ 2) (Γ 2) = 1 := by
  have hz2 := voxelSectorAreaRel2D_zone2 ha hb hpos hwlog
    (sortedVertexAngles_mono s a b φ nx ny (by decide)) le_rfl
  have hz3 := volume_real_voxel2D_inter_sector_zone3 ha hb hpos hwlog le_rfl
    (sortedVertexAngles_mono s a b φ nx ny (by decide))
  linarith

/-- **Detector-sector area difference formula**: relative 2D Lebesgue measure of
`voxel2D a b nx ny ∩ detectorSector2D s d dy φ m` equals `F(β_{m+1}) - F(β_m)`. -/
theorem volume_real_voxel2D_inter_detectorSector2D_eq_sub {s d dy a b φ : ℝ} {nx ny m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3)) :
    volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ m) / (a * b) =
      analyticCumArea2D s a b φ nx ny (detectorAngle s d dy (m + 1)) -
        analyticCumArea2D s a b φ nx ny (detectorAngle s d dy m) := by
  rw [detectorSector2D_def, (volume_real_voxel2D_inter_Ico_and_Icc ha hpos
      (detectorAngle_strictMono_my hsd hdy (by omega : m < m + 1)).le).1,
    voxelSectorAreaRel2D_eq_analyticCumArea2D ha hb hpos hwlog,
    voxelSectorAreaRel2D_eq_analyticCumArea2D ha hb hpos hwlog]

end MeasureAndThreeZones

/-! ### Matrix sweep and Algorithm 1 consistency -/

section ProcedureAndAlgorithm1

/-- The `7 × 7` difference matrix in `\label{eq:2d procedure}` (Section III.B, lines 732--740). -/
def procedure2DMatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  ![![ 1, 0, 0, 0, 0,  0,  0], ![-1, 1, 0, 0, 0,  0,  0], ![ 0, 0, 1, 0, 0,  0,  0],
    ![ 0, 0, 0, 1, 0,  0,  0], ![ 0, 0, 0, 0, 1, -1,  0], ![ 0, 0, 0, 0, 0,  1, -1],
    ![ 0, 0, 0, 0, 0,  0,  1]]

/-- The 7-entry area vector of `\label{eq:2d procedure}` (Section III.B, lines 741--749). -/
def procedure2DVec (s d dy a b φ : ℝ) (nx ny : ℤ) : Fin 7 → ℝ :=
  let Γ := sortedVertexAngles s a b φ nx ny
  ![areaRelTriangle2D a b φ (Γ 0) (Γ 1) (detectorAngle s d dy (-3)),
    areaRelTriangle2D a b φ (Γ 0) (Γ 1) (Γ 1),
    areaRelTrapezoid2D s a b φ nx (Γ 1) (detectorAngle s d dy (-2)),
    areaRelTrapezoid2D s a b φ nx (detectorAngle s d dy (-2)) (Γ 2),
    areaRelTriangle2D a b φ (Γ 3) (Γ 2) (Γ 2),
    areaRelTriangle2D a b φ (Γ 3) (Γ 2) (detectorAngle s d dy (-1)),
    areaRelTriangle2D a b φ (Γ 3) (Γ 2) (detectorAngle s d dy 0)]

/-- Combined detector weights `(w_{-4}, w_{-3}, w_{-2}, w_{-1}, w_0)` from `\label{eq:2d procedure}`
with `w_{-3} = w_{-3}^1 + w_{-3}^2` and `w_{-2} = w_{-2}^1 + w_{-2}^2` (line 795). -/
def procedure2DWeights (s d dy a b φ : ℝ) (nx ny : ℤ) : Fin 5 → ℝ :=
  let w := procedure2DMatrix.mulVec (procedure2DVec s d dy a b φ nx ny)
  ![w 0, w 1 + w 2, w 3 + w 4, w 5, w 6]

/-- **Correctness of `\label{eq:2d procedure}`**: whenever detector rays `β_{-4}, ..., β_1` split
across the three zones as in Fig. 2, `procedure2DWeights` equals the exact relative 2D Lebesgue
sector area for each detector `m = -4, ..., 0`, and the five weights sum to `1`. -/
theorem procedure2DWeights_eq_sector_area {s d dy a b φ : ℝ} {nx ny : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny)
    (hwlog : max (vertexAngle s a b φ nx ny 0) (vertexAngle s a b φ nx ny 1) ≤
      min (vertexAngle s a b φ nx ny 2) (vertexAngle s a b φ nx ny 3))
    (hm4 : detectorAngle s d dy (-4) ≤ sortedVertexAngles s a b φ nx ny 0)
    (hm3_lo : sortedVertexAngles s a b φ nx ny 0 ≤ detectorAngle s d dy (-3))
    (hm3_hi : detectorAngle s d dy (-3) ≤ sortedVertexAngles s a b φ nx ny 1)
    (hm2_lo : sortedVertexAngles s a b φ nx ny 1 ≤ detectorAngle s d dy (-2))
    (hm2_hi : sortedVertexAngles s a b φ nx ny 2 ≥ detectorAngle s d dy (-2))
    (hm1_lo : sortedVertexAngles s a b φ nx ny 2 ≤ detectorAngle s d dy (-1))
    (h0_hi : detectorAngle s d dy 0 ≤ sortedVertexAngles s a b φ nx ny 3)
    (h1 : sortedVertexAngles s a b φ nx ny 3 ≤ detectorAngle s d dy 1) :
    (∀ k : Fin 5,
      procedure2DWeights s d dy a b φ nx ny k =
        volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ ((k : ℤ) - 4)) / (a * b)) ∧
    ∑ k : Fin 5, procedure2DWeights s d dy a b φ nx ny k = 1 := by
  have hm10 : detectorAngle s d dy (-1) ≤ detectorAngle s d dy 0 :=
    (detectorAngle_strictMono_my hsd hdy (by omega : (-1 : ℤ) < 0)).le
  have hF_m4 := voxelSectorAreaRel2D_eq_zero_of_le hpos hm4
  have hF_m3 := volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D ha hb hpos hwlog hm3_lo hm3_hi
  have hF_m2 := voxelSectorAreaRel2D_zone2 ha hb hpos hwlog hm2_lo hm2_hi
  have hF_m1 := volume_real_voxel2D_inter_sector_zone3 ha hb hpos hwlog hm1_lo (hm10.trans h0_hi)
  have hF_0 := volume_real_voxel2D_inter_sector_zone3 ha hb hpos hwlog (hm1_lo.trans hm10) h0_hi
  have hF_1 := voxelSectorAreaRel2D_eq_one_of_ge ha hb hpos h1
  have hta : areaRelTrapezoid2D s a b φ nx (sortedVertexAngles s a b φ nx ny 1)
      (detectorAngle s d dy (-2)) +
      areaRelTrapezoid2D s a b φ nx (detectorAngle s d dy (-2))
        (sortedVertexAngles s a b φ nx ny 2) =
      areaRelTrapezoid2D s a b φ nx (sortedVertexAngles s a b φ nx ny 1)
        (sortedVertexAngles s a b φ nx ny 2) := by
    linarith [voxelSectorAreaRel2D_zone2_sub ha hb hpos hwlog le_rfl hm2_lo hm2_hi,
      voxelSectorAreaRel2D_zone2_sub ha hb hpos hwlog hm2_lo hm2_hi le_rfl,
      voxelSectorAreaRel2D_zone2_sub ha hb hpos hwlog le_rfl (hm2_lo.trans hm2_hi) le_rfl]
  have hpou := partition_of_unity_2D ha hb hpos hwlog
  have hsec : ∀ m : ℤ,
      volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ m) / (a * b) =
        voxelSectorAreaRel2D s a b φ nx ny (detectorAngle s d dy (m + 1)) -
          voxelSectorAreaRel2D s a b φ nx ny (detectorAngle s d dy m) := fun m ↦ by
    rw [detectorSector2D_def, (volume_real_voxel2D_inter_Ico_and_Icc ha hpos
      (detectorAngle_strictMono_my hsd hdy (by omega : m < m + 1)).le).1]
  have hw : ∀ k : Fin 5,
      procedure2DWeights s d dy a b φ nx ny k =
        volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ ((k : ℤ) - 4)) / (a * b) := by
    intro k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Int.natCast_zero,
        Int.natCast_one, procedure2DWeights, procedure2DMatrix, procedure2DVec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, hsec] <;>
      norm_num <;> linarith
  refine ⟨hw, ?_⟩
  simp only [Fin.sum_univ_five, Fin.isValue, hw, hsec]; norm_num; linarith

/-- Canonical quadrant rotation index achieving the WLOG orientation `max(γ₀, γ₁) ≤ min(γ₂, γ₃)`. -/
def wlogQuarterTurnIdx (s a b φ : ℝ) (nx ny : ℤ) : Fin 4 :=
  let g := vertexAngle s a b φ nx ny
  if max (g 0) (g 1) ≤ min (g 2) (g 3) then 0
  else if max (g 1) (g 2) ≤ min (g 3) (g 0) then 1
  else if max (g 2) (g 3) ≤ min (g 0) (g 1) then 2
  else 3

private lemma quarterTurnParams_pos {a b φ : ℝ} {nx ny : ℤ} (ha : 0 < a) (hb : 0 < b) (k : Fin 4) :
    let q := quarterTurnParams a b φ nx ny k; 0 < q.1 ∧ 0 < q.2.1 :=
  quarterTurnParams_ind (P := fun a' b' _ _ _ ↦ 0 < a' ∧ 0 < b')
    (fun _ _ _ _ _ h ↦ ⟨h.2, h.1⟩) ⟨ha, hb⟩ k

private lemma wlogQuarterTurnIdx_spec {s a b φ : ℝ} {nx ny : ℤ}
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) :
    let q := quarterTurnParams a b φ nx ny (wlogQuarterTurnIdx s a b φ nx ny)
    max (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0)
        (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 1) ≤
    min (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 2)
        (vertexAngle s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 3) := by
  have hdisj := wlog_quadrant_disjunction hpos
  dsimp only [wlogQuarterTurnIdx]
  split_ifs with h0 h1 h2
  · simpa [vertexAngle_quarterTurnParams] using h0
  · simpa [vertexAngle_quarterTurnParams] using h1
  · simpa [vertexAngle_quarterTurnParams] using h2
  · rcases hdisj with c | c | c | c
    · exact absurd c h0
    · exact absurd c h1
    · exact absurd c h2
    · simpa [vertexAngle_quarterTurnParams] using c

/-- Analytic pixel-detector weight `w_{m,n}` computed via `analyticCumArea2D` after applying
`wlogQuarterTurnIdx`. -/
def wlogAnalyticWeight2D (s d dy a b φ : ℝ) (nx ny m : ℤ) : ℝ :=
  let q := quarterTurnParams a b φ nx ny (wlogQuarterTurnIdx s a b φ nx ny)
  analyticCumArea2D s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (detectorAngle s d dy (m + 1)) -
    analyticCumArea2D s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (detectorAngle s d dy m)

/-- For any pixel in the open source half-plane (no WLOG assumption needed), `wlogAnalyticWeight2D`
equals `volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ m) / (a * b)`. -/
theorem wlogAnalyticWeight2D_eq_volume_real {s d dy a b φ : ℝ} {nx ny m : ℤ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (hpos : VoxelInSourceHalfPlane s a b φ nx ny) :
    wlogAnalyticWeight2D s d dy a b φ nx ny m =
      volume.real (voxel2D a b nx ny ∩ detectorSector2D s d dy φ m) / (a * b) := by
  obtain ⟨hqa, hqb⟩ := quarterTurnParams_pos (φ := φ) (nx := nx) (ny := ny) ha hb
    (wlogQuarterTurnIdx s a b φ nx ny)
  have hqpos := voxelInSourceHalfPlane_quarterTurnParams hpos (wlogQuarterTurnIdx s a b φ nx ny)
  have hqwlog := wlogQuarterTurnIdx_spec hpos
  rw [wlogAnalyticWeight2D,
    ← voxelSectorAreaRel2D_eq_analyticCumArea2D hqa hqb hqpos hqwlog,
    ← voxelSectorAreaRel2D_eq_analyticCumArea2D hqa hqb hqpos hqwlog,
    voxelSectorAreaRel2D_quarterTurnParams, voxelSectorAreaRel2D_quarterTurnParams,
    detectorSector2D_def, (volume_real_voxel2D_inter_Ico_and_Icc ha hpos
      (detectorAngle_strictMono_my hsd hdy (by omega : m < m + 1)).le).1]

/-- Fan-beam detector regions indexed by `(projectionIdx, detectorIdx) : P × D`. -/
def coneBeams2D {P D : Type*} (s d dy : ℝ) (φs : P → ℝ) (ms : D → ℤ) :
    P × D → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun idx ↦ detectorSector2D s d dy (φs idx.1) (ms idx.2)

theorem coneBeams2D_def {P D : Type*} (s d dy : ℝ) (φs : P → ℝ) (ms : D → ℤ) :
    coneBeams2D s d dy φs ms = fun idx ↦ detectorSector2D s d dy (φs idx.1) (ms idx.2) := by rfl

@[simp, grind =] theorem coneBeams2D_apply {P D : Type*} (s d dy : ℝ) (φs : P → ℝ) (ms : D → ℤ)
    (idx : P × D) :
    coneBeams2D s d dy φs ms idx = detectorSector2D s d dy (φs idx.1) (ms idx.2) := by rfl

/-- Planar pixel grid `j ↦ voxel2D a b (coords j).1 (coords j).2`. -/
def pixelGrid2D {J : Type*} (a b : ℝ) (coords : J → ℤ × ℤ) :
    J → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun j ↦ voxel2D a b (coords j).1 (coords j).2

theorem pixelGrid2D_def {J : Type*} (a b : ℝ) (coords : J → ℤ × ℤ) :
    pixelGrid2D a b coords = fun j ↦ voxel2D a b (coords j).1 (coords j).2 := by rfl

@[simp, grind =] theorem pixelGrid2D_apply {J : Type*} (a b : ℝ) (coords : J → ℤ × ℤ) (j : J) :
    pixelGrid2D a b coords j = voxel2D a b (coords j).1 (coords j).2 := by rfl

/-- Corrected relevant detector index set `𝒟` for pixel `(nx, ny)` at gantry angle `φ` (matching
the exact element overlap bounds of `detectorElement_overlap_iff`). -/
def relevantDetectors2D {D : Type*} [Fintype D] (s d dy a b φ : ℝ) (nx ny : ℤ)
    (ms : D → ℤ) : Finset D := by
  classical
  exact Finset.univ.filter fun i ↦
    Real.tan (sortedVertexAngles s a b φ nx ny 0) * (s + d) / dy - 1 < (ms i : ℝ) ∧
    (ms i : ℝ) < Real.tan (sortedVertexAngles s a b φ nx ny 3) * (s + d) / dy

theorem mem_relevantDetectors2D_iff {D : Type*} [Fintype D] {s d dy a b φ : ℝ} {nx ny : ℤ}
    {ms : D → ℤ} {i : D} :
    i ∈ relevantDetectors2D s d dy a b φ nx ny ms ↔
      Real.tan (sortedVertexAngles s a b φ nx ny 0) * (s + d) / dy - 1 < (ms i : ℝ) ∧
      (ms i : ℝ) < Real.tan (sortedVertexAngles s a b φ nx ny 3) * (s + d) / dy := by
  classical
  simp [relevantDetectors2D]

/-- 2D consistent cone-beam system matrix `W` from the closed-form 3-zone area factors. -/
def systemMatrix2D {P D J : Type*} (s d dy a b : ℝ) (φs : P → ℝ) (ms : D → ℤ)
    (coords : J → ℤ × ℤ) : Matrix (P × D) J ℝ :=
  fun idx j ↦ wlogAnalyticWeight2D s d dy a b (φs idx.1) (coords j).1 (coords j).2 (ms idx.2)

@[simp, grind =] theorem systemMatrix2D_apply {P D J : Type*} (s d dy a b : ℝ) (φs : P → ℝ)
    (ms : D → ℤ) (coords : J → ℤ × ℤ) (idx : P × D) (j : J) :
    systemMatrix2D s d dy a b φs ms coords idx j =
      wlogAnalyticWeight2D s d dy a b (φs idx.1) (coords j).1 (coords j).2 (ms idx.2) := by rfl

/-- **Algorithm 1 (`\label{algo:forward projection 2d}`, lines 797--815)**: restricts to
`relevantDetectors2D` and accumulates `w_{m,n} * u_n`. -/
def algoForwardProj2D {P D J : Type*} [Fintype D] [Fintype J] (s d dy a b : ℝ)
    (φs : P → ℝ) (ms : D → ℤ) (coords : J → ℤ × ℤ) (u : J → ℝ) (idx : P × D) : ℝ := by
  classical
  exact ∑ j : J,
    if idx.2 ∈ relevantDetectors2D s d dy a b (φs idx.1) (coords j).1 (coords j).2 ms then
      wlogAnalyticWeight2D s d dy a b (φs idx.1) (coords j).1 (coords j).2 (ms idx.2) * u j
    else 0

/-- Restricting to `relevantDetectors2D` in Algorithm 1 drops only zero weights. -/
theorem algoForwardProj2D_eq_mulVec {P D J : Type*} [Fintype D] [Fintype J] {s d dy a b : ℝ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (φs : P → ℝ) (ms : D → ℤ) (coords : J → ℤ × ℤ)
    (hpos : ∀ p j, VoxelInSourceHalfPlane s a b (φs p) (coords j).1 (coords j).2) (u : J → ℝ) :
    algoForwardProj2D s d dy a b φs ms coords u =
      (systemMatrix2D s d dy a b φs ms coords).mulVec u := by
  classical
  ext ⟨p, i⟩; rw [algoForwardProj2D, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hrel
  · rfl
  · rw [systemMatrix2D_apply, wlogAnalyticWeight2D_eq_volume_real hsd hdy ha hb (hpos p j)]
    have hnot : ¬ (sortedVertexAngles s a b (φs p) (coords j).1 (coords j).2 0 <
        detectorAngle s d dy (ms i + 1) ∧
      detectorAngle s d dy (ms i) <
        sortedVertexAngles s a b (φs p) (coords j).1 (coords j).2 3) := by
      rintro ⟨h1, h2⟩; apply hrel; rw [mem_relevantDetectors2D_iff]
      rw [lt_detectorAngle_iff hsd hdy (sortedVertexAngles_mem_Ioo ..)] at h1
      rw [detectorAngle_lt_iff hsd hdy (sortedVertexAngles_mem_Ioo ..)] at h2
      push_cast at h1; exact ⟨by linarith, h2⟩
    have hle := (detectorAngle_strictMono_my hsd hdy (by omega : ms i < ms i + 1)).le
    rw [detectorSector2D_def, (volume_real_voxel2D_inter_Ico_and_Icc ha (hpos p j) hle).1]
    rcases not_and_or.mp hnot with h1 | h2
    · push Not at h1
      rw [voxelSectorAreaRel2D_eq_zero_of_le (hpos p j) h1,
        voxelSectorAreaRel2D_eq_zero_of_le (hpos p j) (hle.trans h1), sub_self, zero_mul]
    · push Not at h2
      rw [voxelSectorAreaRel2D_eq_one_of_ge ha hb (hpos p j) (h2.trans hle),
        voxelSectorAreaRel2D_eq_one_of_ge ha hb (hpos p j) h2, sub_self, zero_mul]

/-- **2D Cone-Beam System Matrix Consistency**: `beamVolumeProj` on piecewise-constant fields
`voxelField (pixelGrid2D a b coords) u` coincides identically with `systemMatrix2D.mulVec u`. -/
theorem beamVolumeProj_eq_systemMatrix2D_mulVec {P D J : Type*} [Fintype J] {s d dy a b : ℝ}
    (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (φs : P → ℝ) (ms : D → ℤ) (coords : J → ℤ × ℤ)
    (hpos : ∀ p j, VoxelInSourceHalfPlane s a b (φs p) (coords j).1 (coords j).2) (u : J → ℝ) :
    beamVolumeProj volume (coneBeams2D s d dy φs ms) (a * b)
        (voxelField (pixelGrid2D a b coords) u) =
      (systemMatrix2D s d dy a b φs ms coords).mulVec u := by
  refine (beamVolumeProj_voxelField_eq_mulVec_iff
    (fun idx ↦ measurableSet_detectorSector2D s d dy (φs idx.1) (ms idx.2))
    (fun j ↦ measurableSet_voxel2D a b (coords j).1 (coords j).2)
    (fun idx j ↦ ne_top_of_le_ne_top
      (by rw [volume_voxel2D ha.le b (coords j).1 (coords j).2]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right))
    (mul_pos ha hb).ne'
    (systemMatrix2D s d dy a b φs ms coords)).mpr (fun ⟨p, i⟩ j ↦ ?_) u
  rw [systemMatrix2D_apply, Set.inter_comm,
    wlogAnalyticWeight2D_eq_volume_real hsd hdy ha hb (hpos p j)]

/-- **Algorithm 1 Exact Forward-Projection Consistency**: `algoForwardProj2D` computes the exact
continuous beam-volume projection `beamVolumeProj` of any piecewise-constant 2D image. -/
theorem beamVolumeProj_eq_algoForwardProj2D {P D J : Type*} [Fintype D] [Fintype J]
    {s d dy a b : ℝ} (hsd : 0 < s + d) (hdy : 0 < dy) (ha : 0 < a) (hb : 0 < b)
    (φs : P → ℝ) (ms : D → ℤ) (coords : J → ℤ × ℤ)
    (hpos : ∀ p j, VoxelInSourceHalfPlane s a b (φs p) (coords j).1 (coords j).2) (u : J → ℝ) :
    beamVolumeProj volume (coneBeams2D s d dy φs ms) (a * b)
        (voxelField (pixelGrid2D a b coords) u) =
      algoForwardProj2D s d dy a b φs ms coords u := by
  rw [algoForwardProj2D_eq_mulVec hsd hdy ha hb φs ms coords hpos u,
    beamVolumeProj_eq_systemMatrix2D_mulVec hsd hdy ha hb φs ms coords hpos u]

end ProcedureAndAlgorithm1

end Papers.arxiv_2511_12235
