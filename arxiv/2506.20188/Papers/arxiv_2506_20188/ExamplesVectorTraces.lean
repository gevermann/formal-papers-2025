module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2506_20188.ExamplesVector

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Edge Trace Spaces and Discrete Divergence for `RT_1` on the Reference Triangle

This module formalizes under standard Lean axioms the explicit edge `e2` trace decomposition for
both `rt1PointElement` and `rt1IntegralElement` (the 5D edge trace space, 3D tangential
uncontrolled trace, pushforward 1D Lebesgue edge measure `edge2LebesgueMeasure`, and 2D normal
controlled trace), together with the surjective discrete divergence operator
`rt1Div : rt1TriangleSpace →ₗ[ℝ] trianglePolySpace 1` whose kernel has dimension `5`.

## Main declarations

* `Papers.arxiv_2506_20188.rt1Edge2RestrictionGen`,
  `Papers.arxiv_2506_20188.linearIndependent_rt1Edge2RestrictionGen`,
  `Papers.arxiv_2506_20188.traceSpace_rt1_e2_eq_span`,
  `Papers.arxiv_2506_20188.finrank_traceSpace_rt1_e2`.
* `Papers.arxiv_2506_20188.rt1Edge2UncontrolledGen`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_rt1Point_e2_eq_span`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_rt1Integral_e2_eq_span`.
* `Papers.arxiv_2506_20188.edge2Homeomorph`, `Papers.arxiv_2506_20188.edge2LebesgueMeasure`,
  `Papers.arxiv_2506_20188.instIsFaithfulTraceMeasureEdge2`,
  `Papers.arxiv_2506_20188.rt1Edge2ControlledGen`,
  `Papers.arxiv_2506_20188.controlledTrace_rt1Point_e2_eq_span`,
  `Papers.arxiv_2506_20188.controlledTrace_rt1Integral_e2_eq_span`.
* `Papers.arxiv_2506_20188.vec2Div`, `Papers.arxiv_2506_20188.rt1Div`,
  `Papers.arxiv_2506_20188.surjective_rt1Div`, `Papers.arxiv_2506_20188.finrank_ker_rt1Div`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 921–924): `vec2Div`, `rt1Div`, `surjective_rt1Div`,
    `finrank_ker_rt1Div`.
  * ,  (lines 1499, 1523–1562): `rt1Edge2RestrictionGen`,
    `traceSpace_rt1_e2_eq_span`, `finrank_traceSpace_rt1_e2`, `rt1Edge2UncontrolledGen`,
    `uncontrolledTrace_rt1Point_e2_eq_span`, `uncontrolledTrace_rt1Integral_e2_eq_span`,
    `edge2Homeomorph`, `edge2LebesgueMeasure`, `instIsFaithfulTraceMeasureEdge2`,
    `rt1Edge2ControlledGen`, `controlledTrace_rt1Point_e2_eq_span`,
    `controlledTrace_rt1Integral_e2_eq_span`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement MeasureTheory
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Edge `e2` Trace Space, Uncontrolled Trace, Lebesgue Measure, and Controlled Trace -/

section RaviartThomasEdgeTraces

/-- The five spanning generators `(1, 0), (x, 0), (0, 1), (0, x), (x², 0)` of `rt1TriangleSpace`
restricted to edge `e2 = {(x, 0) | 0 ≤ x ≤ 1}`. -/
def rt1Edge2RestrictionGen : Fin 5 → (triangleCell.entitySet .e2 → EuclideanSpace ℝ (Fin 2))
  | 0 => fun _ ↦ vec2 1 0 | 1 => fun x ↦ vec2 (x.1 0) 0
  | 2 => fun _ ↦ vec2 0 1 | 3 => fun x ↦ vec2 0 (x.1 0)
  | 4 => fun x ↦ vec2 (x.1 0 ^ 2) 0

/-- The five edge-restriction generators `rt1Edge2RestrictionGen` are linearly independent. -/
theorem linearIndependent_rt1Edge2RestrictionGen :
    LinearIndependent ℝ rt1Edge2RestrictionGen := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have e0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c 0 + c 1 * t + c 4 * t ^ 2 = 0 := fun t h0 h1 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congrFun hc ⟨![t, 0], h0, h1, rfl⟩)
    rw [Finset.sum_apply, Fin.sum_univ_five] at h
    change c 0 * 1 + c 1 * t + c 2 * 0 + c 3 * 0 + c 4 * t ^ 2 = 0 at h
    linarith
  have e1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c 2 + c 3 * t = 0 := fun t h0 h1 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (congrFun hc ⟨![t, 0], h0, h1, rfl⟩)
    rw [Finset.sum_apply, Fin.sum_univ_five] at h
    change c 0 * 0 + c 1 * 0 + c 2 * 1 + c 3 * t + c 4 * 0 = 0 at h
    linarith
  have a0 := e0 0 (by norm_num) (by norm_num)
  have a1 := e0 (1 / 2) (by norm_num) (by norm_num)
  have a2 := e0 1 (by norm_num) (by norm_num)
  have b0 := e1 0 (by norm_num) (by norm_num)
  have b1 := e1 1 (by norm_num) (by norm_num)
  norm_num at a0 a1 a2 b0 b1
  have z0 : c 0 = 0 := (by linarith); have z1 : c 1 = 0 := (by linarith)
  have z2 : c 2 = 0 := (by linarith); have z3 : c 3 = 0 := (by linarith)
  have z4 : c 4 = 0 := (by linarith); intro i; fin_cases i <;> assumption

/-- Exact edge trace space of `rt1TriangleSpace` on `e2`: spanned by `rt1Edge2RestrictionGen`. -/
theorem traceSpace_rt1_e2_eq_span :
    traceSpace rt1TriangleSpace (triangleCell.entitySet .e2) =
      Submodule.span ℝ (Set.range rt1Edge2RestrictionGen) := by
  let E2 : Set (Fin 2 → ℝ) := triangleCell.entitySet .e2
  have hhy : ∀ x : E2, x.1 1 = 0 := fun x ↦ x.2.2.2
  change traceSpace rt1TriangleSpace E2 = Submodule.span ℝ (Set.range rt1Edge2RestrictionGen)
  rw [traceSpace_def, rt1TriangleSpace_def, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> dsimp only
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · erw [show restrictLinearMap E2 (rt1Gen 2) = 0 by
        ext x j; fin_cases j <;> simp [rt1Gen_2, vec2_def, hhy x]]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · erw [show restrictLinearMap E2 (rt1Gen 5) = 0 by
        ext x j; fin_cases j <;> simp [rt1Gen_5, vec2_def, hhy x]]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨4, by
        ext x j; fin_cases j <;> simp [rt1Gen_6, rt1Edge2RestrictionGen, vec2_def, hhy x]⟩
    · erw [show restrictLinearMap E2 (rt1Gen 7) = 0 by
        ext x j; fin_cases j <;> simp [rt1Gen_7, vec2_def, hhy x]]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · exact Submodule.subset_span ⟨rt1Gen 0, ⟨0, rfl⟩, rfl⟩
    · exact Submodule.subset_span ⟨rt1Gen 1, ⟨1, rfl⟩, rfl⟩
    · exact Submodule.subset_span ⟨rt1Gen 3, ⟨3, rfl⟩, rfl⟩
    · exact Submodule.subset_span ⟨rt1Gen 4, ⟨4, rfl⟩, rfl⟩
    · exact Submodule.subset_span ⟨rt1Gen 6, ⟨6, rfl⟩, by
        ext x j; fin_cases j <;> simp [rt1Gen_6, rt1Edge2RestrictionGen, vec2_def, hhy x]⟩

/-- The edge trace space of `rt1TriangleSpace` on `e2` has dimension `5`. -/
theorem finrank_traceSpace_rt1_e2 :
    Module.finrank ℝ (traceSpace rt1TriangleSpace (triangleCell.entitySet .e2)) = 5 := by
  rw [traceSpace_rt1_e2_eq_span, finrank_span_eq_card linearIndependent_rt1Edge2RestrictionGen,
    Fintype.card_fin]

/-- The three tangential spanning generators `(1, 0), (x, 0), (x², 0)` of the uncontrolled trace
space of `RT_1` on edge `e2`. -/
def rt1Edge2UncontrolledGen : Fin 3 → (triangleCell.entitySet .e2 → EuclideanSpace ℝ (Fin 2))
  | 0 => fun _ ↦ vec2 1 0 | 1 => fun x ↦ vec2 (x.1 0) 0 | 2 => fun x ↦ vec2 (x.1 0 ^ 2) 0

/-- Linear independence of `rt1Edge2UncontrolledGen`. -/
theorem linearIndependent_rt1Edge2UncontrolledGen :
    LinearIndependent ℝ rt1Edge2UncontrolledGen := by
  let emb : Fin 3 ↪ Fin 5 := ⟨![0, 1, 4], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [show rt1Edge2UncontrolledGen = rt1Edge2RestrictionGen ∘ emb by ext i x j; fin_cases i <;> rfl]
  exact linearIndependent_rt1Edge2RestrictionGen.comp emb emb.injective

/-- Explicit uncontrolled trace space of `rt1PointElement` on edge `e2`. -/
theorem uncontrolledTrace_rt1Point_e2_eq_span :
    uncontrolledTrace rt1PointElement.dual .e2 =
      Submodule.span ℝ (Set.range rt1Edge2UncontrolledGen) := by
  suffices h : uncontrolledTrace rt1PointDual (.e2 : triangleCell.Entity) =
      Submodule.span ℝ (Set.range rt1Edge2UncontrolledGen) from h
  let i4 : Fin rt1PointDual.dim := Fin.cast rt1PointDual_dim.symm 4
  let i5 : Fin rt1PointDual.dim := Fin.cast rt1PointDual_dim.symm 5
  have hcl : rt1PointDual.closureDofIndices .e2 = {i4, i5} :=
    (rt1Dual_closureDofIndices rt1PointDual rt1PointDual_dim (fun _ ↦ rfl)).2.2.2.2.2.1
  have hhy : ∀ x : triangleCell.entitySet .e2, x.1 1 = 0 := fun x ↦ x.2.2.2
  apply le_antisymm
  · intro f hf; rcases mem_uncontrolledTrace_iff.mp hf with ⟨p, rfl, hp⟩; rw [hcl] at hp
    have hp4 : rt1PointDofFun 4 p.1 = 0 := hp i4 (by simp)
    have hp5 : rt1PointDofFun 5 p.1 = 0 := hp i5 (by simp)
    let c : Fin 8 → ℝ := fun i ↦ rt1GenBasis.repr p i
    have hpeq : p.1 = ∑ i : Fin 8, c i • rt1Gen i := rt1_eq_sum_rt1Gen p
    rw [hpeq] at hp4 hp5
    simp [rt1PointDofFun_4, rt1PointDofFun_5, mkDotDof_apply, Fin.sum_univ_eight,
      rt1Gen_0, rt1Gen_1, rt1Gen_2, rt1Gen_3, rt1Gen_4, rt1Gen_5, rt1Gen_6, rt1Gen_7,
      vec2_def] at hp4 hp5
    norm_num at hp4 hp5
    have hc3 : c 3 = 0 := by linarith
    have hc4 : c 4 = 0 := by linarith
    rw [show (triangleCell.entitySet .e2).domRestrict p.1 =
        c 0 • rt1Edge2UncontrolledGen 0 + c 1 • rt1Edge2UncontrolledGen 1 +
          c 6 • rt1Edge2UncontrolledGen 2 by
      ext x j; rw [Set.domRestrict_apply, hpeq]
      fin_cases j <;>
        (erw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
         simp [Fin.sum_univ_eight, rt1Gen_0, rt1Gen_1, rt1Gen_2, rt1Gen_3, rt1Gen_4, rt1Gen_5,
           rt1Gen_6, rt1Gen_7, rt1Edge2UncontrolledGen, hhy x, hc3, hc4, vec2_def])]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    erw [SetLike.mem_coe, mem_uncontrolledTrace_iff, hcl]
    have hvan : ∀ {idx : Fin 8}, idx ∈ ({0, 1, 6} : Finset (Fin 8)) →
        ∀ i ∈ ({i4, i5} : Finset (Fin rt1PointDual.dim)),
        rt1PointDual.dofs i ⟨rt1Gen idx, Submodule.subset_span ⟨idx, rfl⟩⟩ = 0 := by
      intro idx hidx i hi
      have hidx' : idx = 0 ∨ idx = 1 ∨ idx = 6 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hidx
      have hi' : i = i4 ∨ i = i5 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      rcases hi' with rfl | rfl <;> rcases hidx' with rfl | rfl | rfl <;>
        simp [rt1PointDual_dofs_apply, rt1PointDofFun_4, rt1PointDofFun_5, mkDotDof_apply,
          rt1Gen_0, rt1Gen_1, rt1Gen_6, vec2_def, i4, i5]
    fin_cases k
    · exact ⟨⟨rt1Gen 0, Submodule.subset_span ⟨0, rfl⟩⟩, rfl, hvan (by simp)⟩
    · exact ⟨⟨rt1Gen 1, Submodule.subset_span ⟨1, rfl⟩⟩, rfl, hvan (by simp)⟩
    · refine ⟨⟨rt1Gen 6, Submodule.subset_span ⟨6, rfl⟩⟩, ?_, hvan (by simp)⟩
      ext x j; rw [Set.domRestrict_apply]; fin_cases j
      · simp [rt1Gen_6, rt1Edge2UncontrolledGen, vec2_def]
      · simp [rt1Gen_6, rt1Edge2UncontrolledGen, vec2_def, hhy x]

/-- Explicit uncontrolled trace space of `rt1IntegralElement` on edge `e2`. -/
theorem uncontrolledTrace_rt1Integral_e2_eq_span :
    uncontrolledTrace rt1IntegralElement.dual .e2 =
      Submodule.span ℝ (Set.range rt1Edge2UncontrolledGen) :=
  (uncontrolledTrace_eq_of_closureDofSpan_eq rt1PointDual rt1IntegralDual .e2
    (rt1_closureDofSpan_eq .e2)).symm.trans uncontrolledTrace_rt1Point_e2_eq_span

/-- Homeomorphism between `refInterval` and triangle edge `e2` via `y ↦ (y₀, 0)`. -/
def edge2Homeomorph : refInterval ≃ₜ triangleCell.entitySet .e2 where
  toFun y := ⟨![y.1 0, 0], y.2.1, y.2.2, rfl⟩
  invFun x := ⟨![x.1 0], x.2.1, x.2.2.1⟩
  left_inv y := Subtype.ext <| funext fun i ↦ by fin_cases i; rfl
  right_inv x := Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [x.2.2.2]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i <;> dsimp
    · exact (continuous_apply 0).comp continuous_subtype_val
    · exact continuous_const) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i; dsimp; exact (continuous_apply 0).comp continuous_subtype_val) _

/-- Pushforward 1D Lebesgue measure on triangle edge `e2 = {(x, 0) | 0 ≤ x ≤ 1}`. -/
noncomputable def edge2LebesgueMeasure : Measure (triangleCell.entitySet .e2) :=
  Measure.map edge2Homeomorph (traceMeasureOfAmbient refInterval (volume : Measure (Fin 1 → ℝ)))

/-- `edge2LebesgueMeasure` is a faithful `L²` trace measure on the edge trace space of
`rt1TriangleSpace`. -/
instance instIsFaithfulTraceMeasureEdge2 :
    IsFaithfulTraceMeasure
      (traceSpace rt1TriangleSpace (triangleCell.entitySet .e2)) edge2LebesgueMeasure := by
  let μ₀ : Measure refInterval := traceMeasureOfAmbient refInterval (volume : Measure (Fin 1 → ℝ))
  let U := traceSpace rt1TriangleSpace (triangleCell.entitySet .e2)
  let pull : (triangleCell.entitySet .e2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (refInterval → EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun f ↦ f ∘ edge2Homeomorph, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hK : IsCompact refInterval := by
    rw [show refInterval = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1 by
      ext x; simp [mem_refInterval_iff, Pi.le_def, Fin.forall_fin_one]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : (interior refInterval).Nonempty :=
    ⟨![1 / 2], mem_interior.mpr ⟨Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1,
      fun _ hx ↦ ⟨(hx 0 ⟨⟩).1.le, (hx 0 ⟨⟩).2.le⟩,
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, by simp; norm_num⟩⟩
  have hfaith₀ : IsFaithfulTraceMeasure (U.map pull) μ₀ :=
    isFaithfulTraceMeasure_volume_of_convex_compact hK convex_refInterval hne (U.map pull)
      fun _ hf ↦ by
        rcases Submodule.mem_map.mp hf with ⟨g, hg, rfl⟩
        rcases mem_traceSpace_iff.mp hg with ⟨p, rfl⟩
        exact ((continuous_of_mem_rt1TriangleSpace p.2).comp continuous_subtype_val).comp
          edge2Homeomorph.continuous
  refine ⟨fun f hf g hg ↦ ?_, fun f hf hint ↦ ?_⟩
  · rw [edge2LebesgueMeasure, edge2Homeomorph.measurableEmbedding.integrable_map_iff]
    exact hfaith₀.integrable_inner _ (Submodule.mem_map_of_mem hf) _ (Submodule.mem_map_of_mem hg)
  · rw [edge2LebesgueMeasure, edge2Homeomorph.measurableEmbedding.integral_map] at hint
    have h0 := hfaith₀.eq_zero_of_integral_norm_sq_eq_zero _ (Submodule.mem_map_of_mem hf) hint
    funext x
    have hx := congrFun h0 (edge2Homeomorph.symm ⟨x.1, x.2⟩)
    dsimp only [pull, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply] at hx
    rw [edge2Homeomorph.apply_symm_apply] at hx; exact hx

/-- The two normal spanning generators `(0, 1)` and `(0, x)` of the controlled trace space of
`RT_1` on edge `e2`. -/
def rt1Edge2ControlledGen : Fin 2 → (triangleCell.entitySet .e2 → EuclideanSpace ℝ (Fin 2))
  | 0 => fun _ ↦ vec2 0 1 | 1 => fun x ↦ vec2 0 (x.1 0)

/-- Linear independence of `rt1Edge2ControlledGen`. -/
theorem linearIndependent_rt1Edge2ControlledGen : LinearIndependent ℝ rt1Edge2ControlledGen := by
  let emb : Fin 2 ↪ Fin 5 := ⟨![2, 3], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [show rt1Edge2ControlledGen = rt1Edge2RestrictionGen ∘ emb by ext i x j; fin_cases i <;> rfl]
  exact linearIndependent_rt1Edge2RestrictionGen.comp emb emb.injective

/-- Explicit controlled trace space of `rt1PointElement` on edge `e2` with respect to
`edge2LebesgueMeasure`. -/
theorem controlledTrace_rt1Point_e2_eq_span :
    controlledTrace rt1PointElement.dual .e2 edge2LebesgueMeasure =
      Submodule.span ℝ (Set.range rt1Edge2ControlledGen) := by
  have hunc_snd : ∀ g ∈ uncontrolledTrace rt1PointDual .e2,
      ∀ x : triangleCell.entitySet .e2, g x 1 = 0 := by
    have hu : uncontrolledTrace rt1PointDual .e2 =
        Submodule.span ℝ (Set.range rt1Edge2UncontrolledGen) :=
      uncontrolledTrace_rt1Point_e2_eq_span
    rw [hu]; intro g hg
    refine Submodule.span_induction ?_ (fun _ ↦ rfl)
      (fun _ _ _ _ h₁ h₂ x ↦ by
        simp only [Pi.add_apply, WithLp.ofLp_add]; rw [h₁ x, h₂ x, add_zero])
      (fun _ _ _ h₁ x ↦ by
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]; rw [h₁ x, mul_zero]) hg
    rintro _ ⟨k, rfl⟩ _; fin_cases k <;> rfl
  have hle : Submodule.span ℝ (Set.range rt1Edge2ControlledGen) ≤
      controlledTrace rt1PointDual .e2 edge2LebesgueMeasure := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    erw [SetLike.mem_coe, mem_controlledTrace_iff_of_faithful]
    have htr : rt1Edge2ControlledGen k ∈
        traceSpace rt1TriangleSpace (triangleCell.entitySet .e2) := by
      rw [traceSpace_rt1_e2_eq_span]; fin_cases k
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    refine ⟨htr, fun g hg ↦ ?_⟩
    rw [traceInner_def, show (fun x : triangleCell.entitySet .e2 ↦
      ⟪rt1Edge2ControlledGen k x, g x⟫_ℝ) = fun _ ↦ 0 by
        ext x; rw [PiLp.inner_apply, Fin.sum_univ_two]
        have hx0 : rt1Edge2ControlledGen k x 0 = 0 := by fin_cases k <;> rfl
        simp [hx0, hunc_snd g hg x]]
    simp only [integral_zero]
  have _ : Module.Finite ℝ (controlledTrace rt1PointDual .e2 edge2LebesgueMeasure) :=
    Module.Finite.of_basis (controlledTraceBasis rt1PointDual .e2 edge2LebesgueMeasure)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  let i4 : Fin rt1PointDual.dim := Fin.cast rt1PointDual_dim.symm 4
  let i5 : Fin rt1PointDual.dim := Fin.cast rt1PointDual_dim.symm 5
  have hcl : rt1PointDual.closureDofIndices .e2 = {i4, i5} :=
    (rt1Dual_closureDofIndices rt1PointDual rt1PointDual_dim (fun _ ↦ rfl)).2.2.2.2.2.1
  have hcard : (rt1PointDual.closureDofIndices .e2).card = 2 := by
    rw [hcl, Finset.card_pair (by intro h; exact absurd (congrArg Fin.val h) (by decide))]
  rw [finrank_span_eq_card linearIndependent_rt1Edge2ControlledGen, Fintype.card_fin]
  erw [finrank_controlledTrace]
  exact hcard.symm

/-- Explicit controlled trace space of `rt1IntegralElement` on edge `e2` with respect to
`edge2LebesgueMeasure`. -/
theorem controlledTrace_rt1Integral_e2_eq_span :
    controlledTrace rt1IntegralElement.dual .e2 edge2LebesgueMeasure =
      Submodule.span ℝ (Set.range rt1Edge2ControlledGen) :=
  (controlledTrace_eq_of_uncontrolledTrace_eq rt1PointDual rt1IntegralDual .e2
    edge2LebesgueMeasure (uncontrolledTrace_eq_of_closureDofSpan_eq rt1PointDual
      rt1IntegralDual .e2 (rt1_closureDofSpan_eq .e2))).symm.trans
    controlledTrace_rt1Point_e2_eq_span

end RaviartThomasEdgeTraces

/-! ### 2. Discrete Divergence Operator on `rt1TriangleSpace` -/

section DiscreteDivergence

/-- Pointwise two-dimensional divergence `∂(v₀)/∂x₀ + ∂(v₁)/∂x₁` of a planar vector field. -/
@[expose] noncomputable def vec2Div
    (v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ v ![s, x 1] 0) (x 0) + deriv (fun t : ℝ ↦ v ![x 0, t] 1) (x 1)

private lemma rt1_slice_diff {v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ rt1TriangleSpace) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ v ![s, x 1] 0) (x 0) ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ v ![x 0, t] 1) (x 1) := by
  refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ hu hw ↦ ⟨hu.1.add hw.1, hu.2.add hw.2⟩)
    (fun c _ _ hu ↦ ⟨hu.1.const_mul c, hu.2.const_mul c⟩) hv
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [rt1Gen_0], by simp [rt1Gen_0]⟩
  · exact ⟨by simp only [rt1Gen_1, vec2_apply_zero, Matrix.cons_val_zero]; fun_prop,
      by simp [rt1Gen_1]⟩
  · exact ⟨by simp [rt1Gen_2], by simp [rt1Gen_2]⟩
  · exact ⟨by simp [rt1Gen_3], by simp [rt1Gen_3]⟩
  · exact ⟨by simp [rt1Gen_4], by simp [rt1Gen_4]⟩
  · exact ⟨by simp [rt1Gen_5],
      by simp only [rt1Gen_5, vec2_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop⟩
  · exact ⟨by simp only [rt1Gen_6, vec2_apply_zero, Matrix.cons_val_zero]; fun_prop,
      by simp only [rt1Gen_6, vec2_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop⟩
  · exact
      ⟨by simp only [rt1Gen_7, vec2_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
          fun_prop,
       by simp only [rt1Gen_7, vec2_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          fun_prop⟩

/-- Additivity of `vec2Div` on `rt1TriangleSpace`. -/
theorem vec2Div_add {u w : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ rt1TriangleSpace) (hw : w ∈ rt1TriangleSpace) :
    vec2Div (u + w) = vec2Div u + vec2Div w := by
  ext x; obtain ⟨du0, du1⟩ := rt1_slice_diff hu x; obtain ⟨dw0, dw1⟩ := rt1_slice_diff hw x
  change deriv (fun s ↦ u ![s, x 1] 0 + w ![s, x 1] 0) (x 0) +
    deriv (fun t ↦ u ![x 0, t] 1 + w ![x 0, t] 1) (x 1) = _
  rw [deriv_fun_add du0 dw0, deriv_fun_add du1 dw1]; dsimp [vec2Div]; ring

/-- Homogeneity of `vec2Div` on `rt1TriangleSpace`. -/
theorem vec2Div_smul (c : ℝ) {u : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ rt1TriangleSpace) : vec2Div (c • u) = c • vec2Div u := by
  ext x; obtain ⟨du0, du1⟩ := rt1_slice_diff hu x
  change deriv (fun s ↦ c * u ![s, x 1] 0) (x 0) + deriv (fun t ↦ c * u ![x 0, t] 1) (x 1) = _
  rw [deriv_const_mul c du0, deriv_const_mul c du1]; dsimp [vec2Div]; ring

private lemma vec2Div_rt1Gen (i : Fin 8) :
    vec2Div (rt1Gen i) = match i with
      | 1 | 5 => fun _ ↦ 1 | 6 => fun x ↦ 3 * x 0 | 7 => fun x ↦ 3 * x 1 | _ => 0 := by
  ext x; fin_cases i <;>
    simp [vec2Div, rt1Gen_0, rt1Gen_1, rt1Gen_2, rt1Gen_3, rt1Gen_4, rt1Gen_5, rt1Gen_6, rt1Gen_7]
  all_goals ring

/-- The divergence of any element of `rt1TriangleSpace` belongs to `trianglePolySpace 1`. -/
theorem vec2Div_mem_trianglePolySpace {v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ rt1TriangleSpace) : vec2Div v ∈ trianglePolySpace 1 := by
  refine Submodule.span_induction ?_
    (by rw [show vec2Div 0 = 0 by ext x; simp [vec2Div]]; exact Submodule.zero_mem _)
    (fun _ _ hu hw hdu hdw ↦ vec2Div_add hu hw ▸ Submodule.add_mem _ hdu hdw)
    (fun c _ hu hdu ↦ vec2Div_smul c hu ▸ Submodule.smul_mem _ c hdu) hv
  rintro _ ⟨i, rfl⟩; rw [vec2Div_rt1Gen i]
  fin_cases i <;> try exact Submodule.zero_mem _
  · simpa using monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 0) (k := 1) (by omega)
  · simpa using monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 0) (k := 1) (by omega)
  · convert Submodule.smul_mem _ (3 : ℝ)
      (monomial_mem_trianglePolySpace (p₀ := 1) (p₁ := 0) (k := 1) (by omega)) using 1
    ext x; simp
  · convert Submodule.smul_mem _ (3 : ℝ)
      (monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 1) (k := 1) (by omega)) using 1
    ext x; simp

/-- Discrete divergence operator `∇ · : rt1TriangleSpace →ₗ[ℝ] trianglePolySpace 1` on the
reference triangle. -/
@[expose] noncomputable def rt1Div : rt1TriangleSpace →ₗ[ℝ] trianglePolySpace 1 where
  toFun p := ⟨vec2Div p.1, vec2Div_mem_trianglePolySpace p.2⟩
  map_add' p q := Subtype.ext (vec2Div_add p.2 q.2)
  map_smul' c p := Subtype.ext (vec2Div_smul c p.2)

@[simp, grind =] theorem coe_rt1Div_apply (p : rt1TriangleSpace) :
    (rt1Div p : (Fin 2 → ℝ) → ℝ) = vec2Div p.1 := rfl

/-- The discrete divergence `rt1Div : rt1TriangleSpace →ₗ[ℝ] trianglePolySpace 1` is surjective. -/
theorem surjective_rt1Div : Function.Surjective rt1Div := by
  have hle : trianglePolySpace 1 ≤ (LinearMap.range rt1Div).map (trianglePolySpace 1).subtype := by
    nth_rw 1 [trianglePolySpace_def]
    rw [Submodule.span_le]; rintro _ ⟨p₀, p₁, hp, rfl⟩
    rcases (by omega : (p₀ = 0 ∧ p₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 0) ∨ (p₀ = 0 ∧ p₁ = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rt1Div ⟨rt1Gen 1, Submodule.subset_span ⟨1, rfl⟩⟩, ⟨_, rfl⟩,
        by ext x; rw [Submodule.coe_subtype, coe_rt1Div_apply, vec2Div_rt1Gen]; simp⟩
    · exact ⟨rt1Div ((1 / 3 : ℝ) • ⟨rt1Gen 6, Submodule.subset_span ⟨6, rfl⟩⟩), ⟨_, rfl⟩,
        by ext x; rw [Submodule.coe_subtype, map_smul, SetLike.val_smul, coe_rt1Div_apply,
          vec2Div_rt1Gen]; simp⟩
    · exact ⟨rt1Div ((1 / 3 : ℝ) • ⟨rt1Gen 7, Submodule.subset_span ⟨7, rfl⟩⟩), ⟨_, rfl⟩,
        by ext x; rw [Submodule.coe_subtype, map_smul, SetLike.val_smul, coe_rt1Div_apply,
          vec2Div_rt1Gen]; simp⟩
  intro q; rcases Submodule.mem_map.mp (hle q.2) with ⟨_, ⟨p, rfl⟩, hrq⟩
  exact ⟨p, Subtype.ext hrq⟩

/-- The divergence-free subspace `LinearMap.ker rt1Div` of `rt1TriangleSpace` has dimension `5`. -/
theorem finrank_ker_rt1Div : Module.finrank ℝ (LinearMap.ker rt1Div) = 5 := by
  have _ := finite_rt1TriangleSpace
  have h := LinearMap.finrank_range_add_finrank_ker rt1Div
  rw [LinearMap.range_eq_top.mpr surjective_rt1Div, finrank_top,
    show Module.finrank ℝ (trianglePolySpace 1) = 3 from finrank_completePolySpace .triangle 1,
    finrank_rt1TriangleSpace] at h
  omega

end DiscreteDivergence

end Papers.arxiv_2506_20188
