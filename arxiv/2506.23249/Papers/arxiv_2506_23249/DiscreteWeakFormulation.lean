/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.EnergyFunctionals
public import Papers.arxiv_2506_23249.FiniteElementSpaces

import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Discrete Weak Formulation and Picard Linearization

Formalization of the discrete weak formulation and Picard iterative linearization of Section 3.1
(`\label{sec:discrete_formulation}`, `\eqref{eq:discrete_u}`, `\eqref{eq:discrete_v}`,
lines 523–553) of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`).

## Main declarations

- **Elementwise integral assembly**: `volume_frontier_unitSquareOpen`,
  `integral_domain_eq_sum_cells`, `picardMechForm_eq_sum_cells`,
  `picardPhaseFieldForm_eq_sum_cells`, `picardPhaseFieldRhs_eq_sum_cells`.
- **Picard mechanical diffusion weights and bilinear form**: `picardMechWeight`,
  `picardMechWeight_beta_zero`, `picardMechWeight_pos_and_bounds`, `eulerLagrangeMechWeight`,
  `eulerLagrangeMechWeight_beta_zero`, `eulerLagrangeMechWeight_eq_div`,
  `picardMechWeight_ne_eulerLagrangeMechWeight`, `picardMechForm`, `picardMechForm_beta_zero`,
  `picardMechForm_symm`, `picardMechForm_sub_left`, `picardMechForm_coercive`.
- **Mechanical Picard step, finite-dimensional existence, and test-space counterexample**:
  `finrank_feHomDirichletSpace`, `IsPicardMechStep`, `IsPicardMechStep.unique`,
  `existsUnique_isPicardMechStep`, `not_exists_picardMech_all_feSpace_of_ne_const`,
  `isPreconnected_unitSquareOpen`, `unitSquareMesh_not_exists_picardMech_all_feSpace`.
- **Phase-field Picard step and finite-dimensional existence**: `picardPhaseFieldForm`,
  `picardPhaseFieldRhs`, `picardPhaseFieldForm_symm`, `picardPhaseFieldForm_sub_left`,
  `picardPhaseFieldRhs_sub`, `picardPhaseFieldForm_coercive`, `IsPicardPhaseFieldStep`,
  `IsPicardPhaseFieldStep.unique_of_elasticDriving`, `IsPicardPhaseFieldStep.unique_of_eq_at_node`,
  `existsUnique_isPicardPhaseFieldStep_of_elasticDriving`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- Elementwise assembly `\sum_{K \in T_h} \int_K` over conforming simplicial cells (lines 536–543):
  `integral_domain_eq_sum_cells`, `volume_frontier_unitSquareOpen`,
  `picardMechForm_eq_sum_cells`, `picardPhaseFieldForm_eq_sum_cells`,
  `picardPhaseFieldRhs_eq_sum_cells`.
- Discrete mechanical Picard step `\eqref{eq:discrete_u}` (lines 536–538) and linear-elastic
  initialization `\beta = 0` (`Algorithm 1`, line 600): `picardMechWeight`,
  `picardMechWeight_beta_zero`, `eulerLagrangeMechWeight`,
  `picardMechWeight_ne_eulerLagrangeMechWeight`, `picardMechForm`, `IsPicardMechStep`,
  `IsPicardMechStep.unique`, `existsUnique_isPicardMechStep`.
- Discrete phase-field Picard step `\eqref{eq:discrete_v}` (lines 540–544):
  `picardPhaseFieldForm`, `picardPhaseFieldRhs`, `IsPicardPhaseFieldStep`,
  `IsPicardPhaseFieldStep.unique_of_elasticDriving`, `IsPicardPhaseFieldStep.unique_of_eq_at_node`,
  `existsUnique_isPicardPhaseFieldStep_of_elasticDriving`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace NNReal Topology

/-! ### Elementwise Integral Assembly on Conforming Planar Meshes -/

section ElementwiseAssembly

private lemma volume_linearEq_eq_zero {ℓ : PlanarE2 →ₗ[ℝ] ℝ} {u : PlanarE2} (hu : ℓ u ≠ 0)
    (c : ℝ) : (volume : Measure PlanarE2) {x : PlanarE2 | ℓ x = c} = 0 := by
  let p₀ : PlanarE2 := (c / ℓ u) • u
  have hp₀ : ℓ p₀ = c := by simp [p₀, smul_eq_mul, div_mul_cancel₀ c hu]
  let S : AffineSubspace ℝ PlanarE2 := AffineSubspace.mk' p₀ (LinearMap.ker ℓ)
  have hsub : {x : PlanarE2 | ℓ x = c} ⊆ (S : Set PlanarE2) := fun x hx ↦ by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hx, hp₀,
      sub_self]
  have hne : S ≠ ⊤ := fun htop ↦ hu (by
    have hm : p₀ + u ∈ S := htop ▸ AffineSubspace.mem_top ℝ PlanarE2 (p₀ + u)
    rwa [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hm)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne)

private lemma volume_segment_eq_zero (p q : PlanarE2) :
    (volume : Measure PlanarE2) (segment ℝ p q) = 0 := by
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  by_cases hpq : p = q
  · subst hpq
    refine measure_mono_null (fun x hx ↦ ?_) (volume_linearEq_eq_zero (ℓ := p0)
      (u := WithLp.toLp 2 ![1, 0])
      (by change (WithLp.toLp 2 ![1, 0] : PlanarE2) 0 ≠ 0; norm_num) (p 0))
    rw [segment_same, mem_singleton_iff] at hx; simp [hx, p0]
  · let d : PlanarE2 := q - p
    let ℓ : PlanarE2 →ₗ[ℝ] ℝ := d 1 • p0 - d 0 • p1
    let u : PlanarE2 := WithLp.toLp 2 ![d 1, -(d 0)]
    have hd_ne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hpq; symm; rw [← sub_eq_zero]
      ext i; fin_cases i <;> [exact h0.1; exact h0.2]
    have hu : ℓ u ≠ 0 := by
      change d 1 * d 1 - d 0 * -(d 0) ≠ 0
      rcases hd_ne with h0 | h1
      · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (d 1)]
      · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (d 0)]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_linearEq_eq_zero hu (ℓ p))
    rw [segment_eq_image] at hx; obtain ⟨t, _, rfl⟩ := hx
    change d 1 * ((1 - t) * p 0 + t * q 0) - d 0 * ((1 - t) * p 1 + t * q 1) =
      d 1 * p 0 - d 0 * p 1
    have hd0 : d 0 = q 0 - p 0 := rfl
    have hd1 : d 1 = q 1 - p 1 := rfl
    rw [hd0, hd1]; ring

private lemma volume_cellClosed_inter_eq_zero {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    (volume : Measure PlanarE2) (M.cellClosed k₁ ∩ M.cellClosed k₂) = 0 := by
  rw [PlanarSimplicialMesh.cellClosed_def, PlanarSimplicialMesh.cellClosed_def,
    PlanarSimplicialMesh.cellCoords_def, PlanarSimplicialMesh.cellCoords_def]
  rcases M.conforming k₁ k₂ hne with hemp | ⟨j₁, _, _, hsing⟩ | ⟨_, _, _, _, _, _, _, _, hseg⟩
  · rw [hemp, measure_empty]
  · rw [hsing, ← segment_same ℝ]; exact volume_segment_eq_zero _ _
  · rw [hseg]; exact volume_segment_eq_zero _ _

private lemma setIntegral_union_of_null_inter {s t : Set PlanarE2}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hinter : (volume : Measure PlanarE2) (s ∩ t) = 0)
    {f : PlanarE2 → ℝ} (hfs : IntegrableOn f s volume) (hft : IntegrableOn f t volume) :
    ∫ x in s ∪ t, f x = (∫ x in s, f x) + ∫ x in t, f x := by
  have hunion : s ∪ t = s ∪ (t \ s) := Set.union_sdiff_self.symm
  have hae : (t \ s : Set PlanarE2) =ᵐ[volume] t := by
    rw [eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hinter
    by_contra hnot
    exact hx ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun hs ↦ hnot ⟨hs, ht⟩⟩⟩
  rw [hunion, setIntegral_union disjoint_sdiff_self_right (ht.diff hs) hfs
    (hft.mono_set Set.sdiff_subset), setIntegral_congr_set hae]

/-- The topological frontier of the open unit square `(0, 1)^2` has planar Lebesgue measure `0`. -/
theorem volume_frontier_unitSquareOpen :
    (volume : Measure PlanarE2) (frontier (unitSquareOpen : Set PlanarE2)) = 0 := by
  let p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have h0 (c : ℝ) : (volume : Measure PlanarE2) {x : PlanarE2 | x 0 = c} = 0 :=
    volume_linearEq_eq_zero (ℓ := p0) (u := WithLp.toLp 2 ![1, 0])
      (by change (WithLp.toLp 2 ![1, 0] : PlanarE2) 0 ≠ 0; norm_num) c
  have h1 (c : ℝ) : (volume : Measure PlanarE2) {x : PlanarE2 | x 1 = c} = 0 :=
    volume_linearEq_eq_zero (ℓ := p1) (u := WithLp.toLp 2 ![0, 1])
      (by change (WithLp.toLp 2 ![0, 1] : PlanarE2) 1 ≠ 0; norm_num) c
  have hsub : frontier (unitSquareOpen : Set PlanarE2) ⊆
      ({x : PlanarE2 | x 0 = 0} ∪ {x : PlanarE2 | x 0 = 1}) ∪
        ({x : PlanarE2 | x 1 = 0} ∪ {x : PlanarE2 | x 1 = 1}) := fun x hx ↦ by
    rw [frontier, Set.mem_sdiff, closure_unitSquareOpen_eq_q1ClosedSquare,
      Matrix.mem_q1ClosedSquare_iff, Matrix.gridNode1D_def, unitSquareOpen.isOpen.interior_eq,
      SetLike.mem_coe, mem_unitSquareOpen_iff] at hx
    rcases hx with ⟨⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩, hnot⟩
    norm_num at hx00 hx01 hx10 hx11
    by_contra hnone; simp only [mem_union, Set.mem_ofPred_eq, not_or] at hnone
    exact hnot ⟨lt_of_le_of_ne hx00 (Ne.symm hnone.1.1), lt_of_le_of_ne hx01 hnone.1.2,
      lt_of_le_of_ne hx10 (Ne.symm hnone.2.1), lt_of_le_of_ne hx11 hnone.2.2⟩
  exact measure_mono_null hsub
    (measure_union_null (measure_union_null (h0 0) (h0 1)) (measure_union_null (h1 0) (h1 1)))

/-- Elementwise integral assembly on a conforming planar simplicial mesh whose domain boundary
has planar Lebesgue measure `0`: the domain integral decomposes as the sum of closed-cell
integrals. -/
theorem integral_domain_eq_sum_cells {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε)
    (hfront : (volume : Measure PlanarE2) (frontier (M.domain : Set PlanarE2)) = 0)
    {f : PlanarE2 → ℝ} (hf : IntegrableOn f (M.domain : Set PlanarE2) volume) :
    ∫ x in (M.domain : Set PlanarE2), f x = ∑ k : κ, ∫ x in M.cellClosed k, f x := by
  classical
  have hae : (M.domain : Set PlanarE2) =ᵐ[volume] closure (M.domain : Set PlanarE2) := by
    rw [eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hfront
    rw [frontier, Set.mem_sdiff, M.domain.isOpen.interior_eq]
    refine ⟨?_, fun hd ↦ hx ⟨fun _ ↦ subset_closure hd, fun _ ↦ hd⟩⟩
    by_contra hcl
    exact hx ⟨fun hd ↦ (hcl (subset_closure hd)).elim, fun h ↦ (hcl h).elim⟩
  have hf_cl : IntegrableOn f (closure (M.domain : Set PlanarE2)) volume :=
    hf.congr_set_ae hae.symm
  have hsum : ∀ s : Finset κ,
      ∫ x in (⋃ k ∈ s, M.cellClosed k), f x = ∑ k ∈ s, ∫ x in M.cellClosed k, f x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have hunion : (⋃ j ∈ insert k s, M.cellClosed j) =
          M.cellClosed k ∪ ⋃ j ∈ s, M.cellClosed j := Finset.set_biUnion_insert k s M.cellClosed
      have hms_k : MeasurableSet (M.cellClosed k) := (M.cellClosed_props k).1.measurableSet
      have hms_s : MeasurableSet (⋃ j ∈ s, M.cellClosed j) :=
        MeasurableSet.biUnion s.countable_toSet fun j _ ↦ (M.cellClosed_props j).1.measurableSet
      have hinter : (volume : Measure PlanarE2)
          (M.cellClosed k ∩ ⋃ j ∈ s, M.cellClosed j) = 0 := by
        rw [inter_iUnion₂]
        exact (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj ↦
          volume_cellClosed_inter_eq_zero M (fun hkj ↦ hk (hkj ▸ hj))
      have hsub_s : (⋃ j ∈ s, M.cellClosed j) ⊆ closure (M.domain : Set PlanarE2) :=
        iUnion₂_subset fun j _ ↦ (M.cellClosed_props j).2.2.2
      rw [hunion, setIntegral_union_of_null_inter hms_k hms_s hinter
        (hf_cl.mono_set (M.cellClosed_props k).2.2.2) (hf_cl.mono_set hsub_s), ih,
        Finset.sum_insert hk]
  have hcover : closure (M.domain : Set PlanarE2) =
      ⋃ k ∈ (Finset.univ : Finset κ), M.cellClosed k := by
    simp [← M.cover, PlanarSimplicialMesh.cellClosed_def, PlanarSimplicialMesh.cellCoords_def]
  rw [setIntegral_congr_set hae, hcover, hsum Finset.univ]

end ElementwiseAssembly

/-! ### Sobolev Integrability and Piecewise-Affine Gradient Kernel Helpers -/

private lemma integrable_inner_gradients {Ω : Opens PlanarE2} (u v : H1Space Ω) :
    Integrable (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) := by
  refine (((Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq.add
    (Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq).div_const 2).mono'
    ((Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable.inner
      (Lp.memLp (TauCeti.W1p.gradient v)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hab := abs_real_inner_le_norm (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x)
  nlinarith [sq_nonneg (‖TauCeti.W1p.gradient u x‖ - ‖TauCeti.W1p.gradient v x‖)]

private lemma integrable_mul_values {Ω : Opens PlanarE2} (u v : H1Space Ω) :
    Integrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hsq (w : H1Space Ω) : Integrable (fun x ↦ (TauCeti.W1p.value w x) ^ 2)
      (volume.restrict (Ω : Set PlanarE2)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value w)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
  refine (((hsq u).add (hsq v)).div_const 2).mono'
    ((Lp.memLp (TauCeti.W1p.value u)).aestronglyMeasurable.mul
      (Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|TauCeti.W1p.value u x| - |TauCeti.W1p.value v x|),
    sq_abs (TauCeti.W1p.value u x), sq_abs (TauCeti.W1p.value v x)]

private lemma feSpace_const_on_cell_of_gradient_ae_eq_zero {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    {ψ : PlanarE2 → ℝ} (hψ : ψ ∈ feSpace M B)
    (hw : (TauCeti.W1p.gradient (feSpace.toW1p M B ⟨ψ, hψ⟩) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 0)
    (k : κ) {x y : PlanarE2} (hx : x ∈ M.cellClosed k) (hy : y ∈ M.cellClosed k) :
    ψ x = ψ y := by
  have hweak : TauCeti.HasWeakFDerivOn volume M.domain ψ (0 : PlanarE2 → PlanarE2 →L[ℝ] ℝ) :=
    ((TauCeti.W1p.hasWeakFDerivOn _).congr_ae (feSpace.value_toW1p_ae B ⟨ψ, hψ⟩)).congr_ae_deriv
      (hw.mono fun z hz ↦ by simp [hz])
  obtain ⟨a, ha⟩ := piecewiseAffine_of_mem_feSpace B hψ k
  let U : Opens PlanarE2 := ⟨interior (M.cellClosed k), isOpen_interior⟩
  let V : Opens PlanarE2 := U ⊓ M.domain
  have hV_ne : (V : Set PlanarE2).Nonempty := by
    let z₀ : PlanarE2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
    have hz₀ : z₀ ∈ refSimplex2D := by rw [mem_refSimplex2D_iff]; norm_num [z₀]
    have hx₀ : M.refAffineEquiv k z₀ ∈ (U : Set PlanarE2) :=
      (M.bijOn_refAffineEquiv k).1.mapsTo hz₀
    exact mem_closure_iff.mp ((M.cellClosed_props k).2.2.2 (interior_subset hx₀))
      (U : Set PlanarE2) U.isOpen hx₀
  have hfderiv_eq : ∀ z ∈ (V : Set PlanarE2),
      DifferentiableAt ℝ ψ z ∧ fderiv ℝ ψ z = a.linear.toContinuousLinearMap := by
    intro z hz
    have haff : HasFDerivAt a a.linear.toContinuousLinearMap z := by
      have heq : (a : PlanarE2 → ℝ) = fun p ↦ a.linear.toContinuousLinearMap p + a 0 :=
        funext fun p ↦ by simpa [vadd_eq_add, add_comm] using a.map_vadd (0 : PlanarE2) p
      rw [heq]; simpa using (a.linear.toContinuousLinearMap.hasFDerivAt (x := z)).add_const (a 0)
    have hψ_at : HasFDerivAt ψ a.linear.toContinuousLinearMap z :=
      haff.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)
        fun p hp ↦ ha (interior_subset hp.1))
    exact ⟨hψ_at.differentiableAt, hψ_at.fderiv⟩
  have hd_loc : LocallyIntegrableOn (fderiv ℝ ψ) V volume := fun z hz ↦ by
    obtain ⟨r, hr0, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hz)
    refine ⟨Metric.closedBall z r, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z hr0), ?_⟩
    exact (integrableOn_const (C := a.linear.toContinuousLinearMap)
      (hs := (isCompact_closedBall z r).measure_lt_top.ne)).congr_fun
      (fun p hp ↦ (hfderiv_eq p (hrsub hp)).2.symm) measurableSet_closedBall
  have hae_fderiv : (0 : PlanarE2 → PlanarE2 →L[ℝ] ℝ) =ᵐ[volume.restrict (V : Set PlanarE2)]
      fderiv ℝ ψ :=
    (hweak.mono inf_le_right).ae_eq_fderiv hd_loc fun z hz ↦ (hfderiv_eq z hz).1
  have hμV : volume.restrict (V : Set PlanarE2) ≠ 0 := by
    intro h0; have hpos := V.isOpen.measure_pos volume hV_ne
    rw [← Measure.restrict_apply_univ, h0] at hpos; simp at hpos
  have : (ae (volume.restrict (V : Set PlanarE2))).NeBot := ae_neBot.mpr hμV
  obtain ⟨w₀, hw₀_eq, hw₀_mem⟩ :=
    (hae_fderiv.and (ae_restrict_mem V.isOpen.measurableSet)).exists
  have hlin0 : a.linear = 0 := LinearMap.ext fun v ↦
    congrArg (fun f : PlanarE2 →L[ℝ] ℝ ↦ f v) ((hfderiv_eq w₀ hw₀_mem).2.symm.trans hw₀_eq.symm)
  have hax : a x = a y := by
    have h1 := a.map_vadd y (x - y)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h1
    rw [h1, hlin0, LinearMap.zero_apply, zero_add]
  exact (ha hx).trans (hax.trans (ha hy).symm)

private lemma feSpace_const_on_closure_of_gradient_ae_eq_zero {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {ψ : PlanarE2 → ℝ} (hψ : ψ ∈ feSpace M B)
    (hw : (TauCeti.W1p.gradient (feSpace.toW1p M B ⟨ψ, hψ⟩) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 0) :
    ∃ c : ℝ, ∀ x ∈ closure (M.domain : Set PlanarE2), ψ x = c := by
  classical
  by_cases hne_dom : (closure (M.domain : Set PlanarE2)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne_dom
    refine ⟨ψ x₀, fun x hx ↦ ?_⟩
    by_contra hne_val
    let S₀ : Set PlanarE2 := {z ∈ closure (M.domain : Set PlanarE2) | ψ z = ψ x₀}
    let S₁ : Set PlanarE2 :=
      ⋃ k : {k : κ // ¬ Set.EqOn ψ (fun _ ↦ ψ x₀) (M.cellClosed k)}, M.cellClosed k.1
    have hS₀_closed : IsClosed S₀ :=
      (continuousOn_of_mem_feSpace B hψ).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_singleton
    have hS₁_closed : IsClosed S₁ := isClosed_iUnion_of_finite fun k ↦ (M.cellClosed_props k.1).1
    have hdisj : Disjoint S₀ S₁ := by
      rw [Set.disjoint_left]; intro z hz₀ hz₁
      obtain ⟨⟨k, hnot⟩, hzk⟩ := mem_iUnion.mp hz₁
      exact hnot fun y hy ↦
        (feSpace_const_on_cell_of_gradient_ae_eq_zero M B hψ hw k hy hzk).trans hz₀.2
    have hsub : closure (M.domain : Set PlanarE2) ⊆ S₀ ∪ S₁ := by
      intro z hz; rw [← M.cover, mem_iUnion] at hz; obtain ⟨k, hzk⟩ := hz
      by_cases heq : Set.EqOn ψ (fun _ ↦ ψ x₀) (M.cellClosed k)
      · exact Or.inl ⟨M.cover ▸ mem_iUnion.mpr ⟨k, hzk⟩, heq hzk⟩
      · exact Or.inr (mem_iUnion.mpr ⟨⟨k, heq⟩, hzk⟩)
    have hxc : closure (M.domain : Set PlanarE2) ⊆ S₀ᶜ ∪ S₁ᶜ := fun z _ ↦ by
      by_cases hz₀ : z ∈ S₀
      · exact Or.inr fun hz₁ ↦ Set.disjoint_left.mp hdisj hz₀ hz₁
      · exact Or.inl hz₀
    obtain ⟨w, _, hw₀, hw₁⟩ := hconn.closure S₀ᶜ S₁ᶜ hS₀_closed.isOpen_compl
      hS₁_closed.isOpen_compl hxc ⟨x, hx, fun hx₀' ↦ hne_val hx₀'.2⟩
      ⟨x₀, hx₀, fun hx₁' ↦ Set.disjoint_left.mp hdisj ⟨hx₀, rfl⟩ hx₁'⟩
    rcases hsub ‹w ∈ closure (M.domain : Set PlanarE2)› with hS₀ | hS₁
    · exact hw₀ hS₀
    · exact hw₁ hS₁
  · rw [Set.not_nonempty_iff_eq_empty] at hne_dom
    exact ⟨0, fun x hx ↦ by rw [hne_dom] at hx; exact hx.elim⟩

private lemma eq_zero_of_mem_feSpace_const_vertex {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    {φ : PlanarE2 → ℝ} (hφ : φ ∈ feSpace M B) {c : ℝ}
    (hc : ∀ x ∈ closure (M.domain : Set PlanarE2), φ x = c) (hc0 : c = 0) : φ = 0 := by
  rw [eq_sum_nodal_of_mem_feSpace B hφ]
  ext x; simp [fun i ↦ (hc (M.vertices i) (M.vertex_mem_closure i)).trans hc0]

private lemma eq_zero_of_mem_feHomDirichletSpace_of_gradient_ae_eq_zero {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (hconn : IsPreconnected (M.domain : Set PlanarE2)) (hD : M.dirichletNodes.Nonempty)
    {ψ : PlanarE2 → ℝ} (hψ : ψ ∈ feHomDirichletSpace M B)
    (hw : (TauCeti.W1p.gradient (feSpace.toW1p M B ⟨ψ, hψ.1⟩) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 0) : ψ = 0 := by
  obtain ⟨c, hc⟩ := feSpace_const_on_closure_of_gradient_ae_eq_zero M B hconn hψ.1 hw
  obtain ⟨i₀, hi₀⟩ := hD
  exact eq_zero_of_mem_feSpace_const_vertex hψ.1 hc
    ((hc (M.vertices i₀) (M.vertex_mem_closure i₀)).symm.trans (hψ.2 i₀ hi₀))

/-! ### Picard Mechanical Subproblem, Existence, and Test-Space Counterexample -/

section PicardMechanical

/-- Frozen-secant Picard diffusion weight `(μ / 2) * degrad κ φ_prev / (...)^(1 / α)` in the
linearized mechanical subproblem. -/
def picardMechWeight (μ α β κ φ_prev : ℝ) (g_prev : PlanarE2) : ℝ :=
  (μ / 2) * degrad κ φ_prev /
    (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α)

/-- Defining formula for `picardMechWeight`. -/
theorem picardMechWeight_def (μ α β κ φ_prev : ℝ) (g_prev : PlanarE2) :
    picardMechWeight μ α β κ φ_prev g_prev =
      (μ / 2) * degrad κ φ_prev /
        (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α) := rfl

/-- Linear-elastic limit `β = 0` of `picardMechWeight`, independent of the iterate gradient
`g_prev`. -/
@[simp, grind =] theorem picardMechWeight_beta_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0)
    (κ φ_prev : ℝ) (g_prev : PlanarE2) :
    picardMechWeight μ α 0 κ φ_prev g_prev = (μ / 2) * degrad κ φ_prev := by
  rw [picardMechWeight_def, Real.zero_rpow hα, zero_mul, zero_mul, add_zero, Real.one_rpow,
    div_one]

/-- Uniform strict positivity and two-sided bounds `0 < c₀ ≤ picardMechWeight ≤ μ / 2` under
bounded phase-field and gradient norms. -/
theorem picardMechWeight_pos_and_bounds {μ α β κ φ_prev G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hφ : |φ_prev| ≤ 1) (hG : 0 ≤ G_max) {g_prev : PlanarE2} (hg : ‖g_prev‖ ≤ G_max) :
    let c₀ := (μ / 2) * κ / (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α)
    0 < c₀ ∧ c₀ ≤ picardMechWeight μ α β κ φ_prev g_prev ∧
      picardMechWeight μ α β κ φ_prev g_prev ≤ μ / 2 := by
  dsimp only
  have hdeg_lo : κ ≤ degrad κ φ_prev := by
    rw [degrad_def]; linarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg φ_prev)]
  have hdeg_hi : degrad κ φ_prev ≤ 1 := degrad_le_one hκ₁ hφ
  have hdeg_pos : 0 < degrad κ φ_prev := hκ₀.trans_le hdeg_lo
  have hden_max_pos : 0 < 1 + β ^ α * G_max ^ (2 * α) := by
    linarith [mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hG (2 * α))]
  have hden_ge_one : 1 ≤ 1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg hdeg_pos.le α)) (Real.rpow_nonneg (norm_nonneg g_prev) (2 * α))]
  have hden_le : 1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) ≤
      1 + β ^ α * G_max ^ (2 * α) := by
    have h1 : (degrad κ φ_prev) ^ α ≤ 1 := by
      simpa using Real.rpow_le_rpow hdeg_pos.le hdeg_hi hα.le
    have h2 : ‖g_prev‖ ^ (2 * α) ≤ G_max ^ (2 * α) :=
      Real.rpow_le_rpow (norm_nonneg g_prev) hg (by positivity)
    have h3 : (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) ≤ 1 * G_max ^ (2 * α) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg g_prev) _) zero_le_one
    nlinarith [Real.rpow_nonneg hβ α]
  have hrpow_ge_one : 1 ≤ (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α) :=
    Real.one_le_rpow hden_ge_one (by positivity)
  have hrpow_le : (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α) ≤
      (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α) :=
    Real.rpow_le_rpow (zero_le_one.trans hden_ge_one) hden_le (by positivity)
  refine ⟨div_pos (mul_pos (by positivity) hκ₀) (Real.rpow_pos_of_pos hden_max_pos _), ?_, ?_⟩
  · rw [picardMechWeight_def]
    calc (μ / 2) * κ / (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α)
        ≤ (μ / 2) * degrad κ φ_prev / (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_lo (by positivity))
            (Real.rpow_nonneg hden_max_pos.le _)
      _ ≤ (μ / 2) * degrad κ φ_prev /
            (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) hdeg_pos.le)
            (zero_lt_one.trans_le hrpow_ge_one) hrpow_le
  · rw [picardMechWeight_def]
    calc (μ / 2) * degrad κ φ_prev /
          (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 / α)
        ≤ (μ / 2) * degrad κ φ_prev := div_le_self (mul_nonneg (by positivity) hdeg_pos.le)
          hrpow_ge_one
      _ ≤ (μ / 2) * 1 := mul_le_mul_of_nonneg_left hdeg_hi (by positivity)
      _ = μ / 2 := mul_one _

/-- Frozen Euler–Lagrange diffusion weight `(μ / 2) * degrad κ φ_prev / (...)^(1 + 1 / α)` arising
from the exact Gateaux derivative of the regularized strain-energy density with respect to `∇Φ`. -/
def eulerLagrangeMechWeight (μ α β κ φ_prev : ℝ) (g_prev : PlanarE2) : ℝ :=
  (μ / 2) * degrad κ φ_prev /
    (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 + 1 / α)

/-- Defining formula for `eulerLagrangeMechWeight`. -/
theorem eulerLagrangeMechWeight_def (μ α β κ φ_prev : ℝ) (g_prev : PlanarE2) :
    eulerLagrangeMechWeight μ α β κ φ_prev g_prev =
      (μ / 2) * degrad κ φ_prev /
        (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) ^ (1 + 1 / α) := rfl

/-- Linear-elastic limit `β = 0` of `eulerLagrangeMechWeight`, agreeing with
`picardMechWeight_beta_zero`. -/
@[simp, grind =] theorem eulerLagrangeMechWeight_beta_zero (μ : ℝ) {α : ℝ} (hα : α ≠ 0)
    (κ φ_prev : ℝ) (g_prev : PlanarE2) :
    eulerLagrangeMechWeight μ α 0 κ φ_prev g_prev = (μ / 2) * degrad κ φ_prev := by
  rw [eulerLagrangeMechWeight_def, Real.zero_rpow hα, zero_mul, zero_mul, add_zero, Real.one_rpow,
    div_one]

/-- Exact quotient relation between `eulerLagrangeMechWeight` and `picardMechWeight`. -/
theorem eulerLagrangeMechWeight_eq_div (μ α : ℝ) {β κ φ_prev : ℝ} (hβ : 0 ≤ β)
    (hdeg : 0 ≤ degrad κ φ_prev) (g_prev : PlanarE2) :
    eulerLagrangeMechWeight μ α β κ φ_prev g_prev =
      picardMechWeight μ α β κ φ_prev g_prev /
        (1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α)) := by
  have hden_pos : 0 < 1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hdeg α))
      (Real.rpow_nonneg (norm_nonneg g_prev) (2 * α))]
  rw [eulerLagrangeMechWeight_def, picardMechWeight_def, Real.rpow_add hden_pos 1 (1 / α),
    Real.rpow_one, div_div]; ring

/-- For nonlinear strain-limiting parameters `μ > 0`, `α > 0`, `β > 0`, positive degradation, and
nonzero gradient `g_prev ≠ 0`, `eulerLagrangeMechWeight` is strictly smaller than
`picardMechWeight`, which in turn is strictly smaller than `(μ / 2) * degrad κ φ_prev`. -/
theorem picardMechWeight_ne_eulerLagrangeMechWeight {μ α β κ φ_prev : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hdeg : 0 < degrad κ φ_prev)
    {g_prev : PlanarE2} (hg : g_prev ≠ 0) :
    eulerLagrangeMechWeight μ α β κ φ_prev g_prev < picardMechWeight μ α β κ φ_prev g_prev ∧
      picardMechWeight μ α β κ φ_prev g_prev < (μ / 2) * degrad κ φ_prev ∧
      picardMechWeight μ α β κ φ_prev g_prev ≠ eulerLagrangeMechWeight μ α β κ φ_prev g_prev := by
  have hterm_pos : 0 < β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hβ α) (Real.rpow_pos_of_pos hdeg α))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) (2 * α))
  have hden_gt_one : 1 < 1 + β ^ α * (degrad κ φ_prev) ^ α * ‖g_prev‖ ^ (2 * α) := by linarith
  have hpic_pos : 0 < picardMechWeight μ α β κ φ_prev g_prev := by
    rw [picardMechWeight_def]
    exact div_pos (mul_pos (by positivity) hdeg)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hden_gt_one) _)
  have hpic_lt : picardMechWeight μ α β κ φ_prev g_prev < (μ / 2) * degrad κ φ_prev := by
    rw [picardMechWeight_def]
    exact div_lt_self (mul_pos (by positivity) hdeg)
      (Real.one_lt_rpow hden_gt_one (one_div_pos.mpr hα))
  have hlt : eulerLagrangeMechWeight μ α β κ φ_prev g_prev <
      picardMechWeight μ α β κ φ_prev g_prev := by
    rw [eulerLagrangeMechWeight_eq_div μ α hβ.le hdeg.le g_prev]
    exact div_lt_self hpic_pos hden_gt_one
  exact ⟨hlt, hpic_lt, hlt.ne'⟩

/-- Picard-linearized mechanical bilinear form over an open planar domain `Ω`. -/
def picardMechForm (Ω : Opens PlanarE2) (μ α β κ : ℝ) (Φ_prev φ_prev Φ ψ : H1Space Ω) : ℝ :=
  ∫ x in (Ω : Set PlanarE2),
    2 * picardMechWeight μ α β κ (TauCeti.W1p.value φ_prev x) (TauCeti.W1p.gradient Φ_prev x) *
      ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ

/-- Defining formula for `picardMechForm`. -/
theorem picardMechForm_def (Ω : Opens PlanarE2) (μ α β κ : ℝ) (Φ_prev φ_prev Φ ψ : H1Space Ω) :
    picardMechForm Ω μ α β κ Φ_prev φ_prev Φ ψ =
      ∫ x in (Ω : Set PlanarE2),
        2 * picardMechWeight μ α β κ (TauCeti.W1p.value φ_prev x) (TauCeti.W1p.gradient Φ_prev x) *
          ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ := rfl

/-- At `β = 0` (`α ≠ 0`), `picardMechForm` reduces to the linear degraded anti-plane shear
bilinear form, independent of `Φ_prev`. -/
theorem picardMechForm_beta_zero (Ω : Opens PlanarE2) (μ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ : ℝ)
    (Φ_prev φ_prev Φ ψ : H1Space Ω) :
    picardMechForm Ω μ α 0 κ Φ_prev φ_prev Φ ψ =
      ∫ x in (Ω : Set PlanarE2),
        μ * degrad κ (TauCeti.W1p.value φ_prev x) *
          ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
  rw [picardMechForm_def]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [picardMechWeight_beta_zero μ hα]; ring

private lemma integrable_picardMechIntegrand {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (Φ_prev φ_prev Φ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1) :
    Integrable (fun x ↦
      2 * picardMechWeight μ α β κ (TauCeti.W1p.value φ_prev x) (TauCeti.W1p.gradient Φ_prev x) *
        ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦ picardMechWeight μ α β κ z.2 z.1) := by
    simp only [picardMechWeight_def, degrad_def]
    have hd : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    exact (measurable_const.mul hd).div
      ((measurable_const.add ((measurable_const.mul (hd.pow_const α)).mul
        ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _)
  have hp := (Lp.memLp (TauCeti.W1p.gradient Φ_prev)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.value φ_prev)).aestronglyMeasurable
  have haesm_in : AEStronglyMeasurable
      (fun x ↦ ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.inner
      (Lp.memLp (TauCeti.W1p.gradient ψ)).aestronglyMeasurable
  refine ((integrable_inner_gradients Φ ψ).norm.const_mul μ).mono'
    ((hm.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable.const_mul 2 |>.mul haesm_in) ?_
  filter_upwards [hφ] with x hx
  have hdeg0 : 0 ≤ degrad κ (TauCeti.W1p.value φ_prev x) := degrad_nonneg hκ₀ hκ₁ _
  have hdeg1 : degrad κ (TauCeti.W1p.value φ_prev x) ≤ 1 := degrad_le_one hκ₁ hx
  have hterm : 0 ≤ β ^ α * (degrad κ (TauCeti.W1p.value φ_prev x)) ^ α *
      ‖TauCeti.W1p.gradient Φ_prev x‖ ^ (2 * α) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hdeg0 α))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hden : 1 ≤ (1 + β ^ α * (degrad κ (TauCeti.W1p.value φ_prev x)) ^ α *
      ‖TauCeti.W1p.gradient Φ_prev x‖ ^ (2 * α)) ^ (1 / α) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hw0 : 0 ≤ picardMechWeight μ α β κ (TauCeti.W1p.value φ_prev x)
      (TauCeti.W1p.gradient Φ_prev x) :=
    div_nonneg (mul_nonneg (by positivity) hdeg0) (zero_le_one.trans hden)
  have hw1 : picardMechWeight μ α β κ (TauCeti.W1p.value φ_prev x)
      (TauCeti.W1p.gradient Φ_prev x) ≤ μ / 2 :=
    (div_le_self (mul_nonneg (by positivity) hdeg0) hden).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hdeg1 (by positivity : 0 ≤ μ / 2)])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hw0)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Elementwise cell-sum assembly identity for `picardMechForm` on any conforming planar mesh whose
domain frontier has Lebesgue measure `0`. -/
theorem picardMechForm_eq_sum_cells {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε)
    (hfront : (volume : Measure PlanarE2) (frontier (M.domain : Set PlanarE2)) = 0)
    {μ α β κ₀ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ₀) (hκ₁ : κ₀ ≤ 1)
    (Φ_prev φ_prev Φ ψ : H1Space M.domain)
    (hφ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1) :
    picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev Φ ψ =
      ∑ k : κ, ∫ x in M.cellClosed k,
        2 * picardMechWeight μ α β κ₀ (TauCeti.W1p.value φ_prev x)
          (TauCeti.W1p.gradient Φ_prev x) *
          ⟪TauCeti.W1p.gradient Φ x, TauCeti.W1p.gradient ψ x⟫_ℝ :=
  integral_domain_eq_sum_cells M hfront
    (integrable_picardMechIntegrand hμ hα hβ hκ₀ hκ₁ Φ_prev φ_prev Φ ψ hφ)

/-- Symmetry of `picardMechForm` in its trial and test arguments. -/
theorem picardMechForm_symm (Ω : Opens PlanarE2) (μ α β κ : ℝ) (Φ_prev φ_prev Φ ψ : H1Space Ω) :
    picardMechForm Ω μ α β κ Φ_prev φ_prev Φ ψ = picardMechForm Ω μ α β κ Φ_prev φ_prev ψ Φ := by
  simp only [picardMechForm_def, real_inner_comm]

private lemma picardMechForm_add_left {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (Φ_prev φ_prev Φ₁ Φ₂ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1) :
    picardMechForm Ω μ α β κ Φ_prev φ_prev (Φ₁ + Φ₂) ψ =
      picardMechForm Ω μ α β κ Φ_prev φ_prev Φ₁ ψ +
        picardMechForm Ω μ α β κ Φ_prev φ_prev Φ₂ ψ := by
  have hi₁ := integrable_picardMechIntegrand hμ hα hβ hκ₀ hκ₁ Φ_prev φ_prev Φ₁ ψ hφ
  have hi₂ := integrable_picardMechIntegrand hμ hα hβ hκ₀ hκ₁ Φ_prev φ_prev Φ₂ ψ hφ
  rw [picardMechForm_def, picardMechForm_def, picardMechForm_def, ← integral_add hi₁ hi₂]
  have hg : (TauCeti.W1p.gradient (Φ₁ + Φ₂) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)]
      fun x ↦ TauCeti.W1p.gradient Φ₁ x + TauCeti.W1p.gradient Φ₂ x := by
    rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
  refine integral_congr_ae (hg.mono fun x hx ↦ ?_); dsimp only; rw [hx, inner_add_left, mul_add]

private lemma picardMechForm_smul_left {Ω : Opens PlanarE2} (μ α β κ c : ℝ)
    (Φ_prev φ_prev Φ ψ : H1Space Ω) :
    picardMechForm Ω μ α β κ Φ_prev φ_prev (c • Φ) ψ =
      c * picardMechForm Ω μ α β κ Φ_prev φ_prev Φ ψ := by
  rw [picardMechForm_def, picardMechForm_def, ← integral_const_mul]
  have hg : (TauCeti.W1p.gradient (c • Φ) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ c • TauCeti.W1p.gradient Φ x := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    exact Lp.coeFn_smul _ _
  refine integral_congr_ae (hg.mono fun x hx ↦ ?_); dsimp only; rw [hx, real_inner_smul_left]; ring

/-- Left subtraction linearity of `picardMechForm` when `|φ_prev| ≤ 1` almost everywhere. -/
theorem picardMechForm_sub_left {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (Φ_prev φ_prev Φ₁ Φ₂ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1) :
    picardMechForm Ω μ α β κ Φ_prev φ_prev (Φ₁ - Φ₂) ψ =
      picardMechForm Ω μ α β κ Φ_prev φ_prev Φ₁ ψ -
        picardMechForm Ω μ α β κ Φ_prev φ_prev Φ₂ ψ := by
  rw [sub_eq_add_neg, picardMechForm_add_left hμ hα hβ hκ₀ hκ₁ Φ_prev φ_prev Φ₁ (-Φ₂) ψ hφ,
    show (-Φ₂ : H1Space Ω) = (-1 : ℝ) • Φ₂ by simp, picardMechForm_smul_left]; ring

/-- Gradient coercivity of `picardMechForm` under bounded `|φ_prev| ≤ 1` and `‖∇Φ_prev‖ ≤ G_max`. -/
theorem picardMechForm_coercive {Ω : Opens PlanarE2} {μ α β κ G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hG : 0 ≤ G_max)
    (Φ_prev φ_prev ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max) :
    2 * ((μ / 2) * κ / (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α)) *
      ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient ψ x‖ ^ 2 ≤
      picardMechForm Ω μ α β κ Φ_prev φ_prev ψ ψ := by
  rw [picardMechForm_def, ← integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp (TauCeti.W1p.gradient ψ)).norm.integrable_sq.const_mul _)
    (integrable_picardMechIntegrand hμ.le hα hβ hκ₀.le hκ₁ Φ_prev φ_prev ψ ψ hφ) ?_
  filter_upwards [hφ, hΦ] with x hxφ hxΦ
  have hlo := (picardMechWeight_pos_and_bounds hμ hα hβ hκ₀ hκ₁ hxφ hG hxΦ).2.1
  rw [real_inner_self_eq_norm_sq, mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖TauCeti.W1p.gradient ψ x‖)) zero_le_two

private lemma feHomDirichletSpace_eq_span_compl {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    [DecidableEq ι] (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    feHomDirichletSpace M B =
      Submodule.span ℝ (B.basis '' ((Finset.univ \ M.dirichletNodes : Finset ι) : Set ι)) := by
  apply le_antisymm
  · intro ψ hψ
    rw [eq_sum_nodal_of_mem_feSpace B hψ.1]
    have hsplit : (∑ i : ι, ψ (M.vertices i) • B.basis i) =
        ∑ i ∈ Finset.univ \ M.dirichletNodes, ψ (M.vertices i) • B.basis i := by
      symm; refine Finset.sum_subset (Finset.sdiff_subset) fun i _ hi ↦ ?_
      have hiD : i ∈ M.dirichletNodes := by
        by_contra hni; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
      rw [hψ.2 i hiD, zero_smul]
    rw [hsplit]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    have hi' : i ∉ M.dirichletNodes := (Finset.mem_sdiff.mp hi).2
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, fun j hj ↦ B.kronecker_ne (fun hij ↦ hi' (hij ▸ hj))⟩

/-- Exact dimension formula for the homogeneous Dirichlet finite element space `feHomDirichletSpace`
in terms of the non-Dirichlet mesh nodes. -/
theorem finrank_feHomDirichletSpace {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Module.finrank ℝ (feHomDirichletSpace M B) = Fintype.card ι - M.dirichletNodes.card := by
  classical
  let s : Finset ι := Finset.univ \ M.dirichletNodes
  have hli : LinearIndependent ℝ (fun i : s ↦ B.basis i.1) :=
    (linearIndependent_nodalP1Basis M B).comp Subtype.val Subtype.val_injective
  have himg : B.basis '' (s : Set ι) = Set.range (fun i : s ↦ B.basis i.1) := by ext f; simp [s]
  rw [feHomDirichletSpace_eq_span_compl M B, himg, finrank_span_eq_card hli, Fintype.card_coe,
    Finset.card_sdiff]; simp

/-- Finite-dimensionality of `feHomDirichletSpace M B` over `ℝ`. -/
instance instModuleFiniteFeHomDirichletSpace {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M) :
    Module.Finite ℝ (feHomDirichletSpace M B) := by
  classical
  rw [feHomDirichletSpace_eq_span_compl M B]
  exact Module.Finite.span_of_finite ℝ
    ((Finset.univ \ M.dirichletNodes).finite_toSet.image B.basis)

/-- Discrete weak mechanical Picard step seeking `Φ_curr ∈ feInhomDirichletSet M B g` orthogonal
under `picardMechForm` to every homogeneous Dirichlet test function
`ψ ∈ feHomDirichletSpace M B`. -/
def IsPicardMechStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (g : PlanarE2 → ℝ) (μ α β κ₀ : ℝ) (Φ_prev φ_prev : H1Space M.domain)
    (Φ_curr : PlanarE2 → ℝ) : Prop :=
  ∃ hΦ : Φ_curr ∈ feInhomDirichletSet M B g,
    ∀ (ψ : PlanarE2 → ℝ) (hψ : ψ ∈ feHomDirichletSpace M B),
      picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev
        (feSpace.toW1p M B ⟨Φ_curr, hΦ.1⟩) (feSpace.toW1p M B ⟨ψ, hψ.1⟩) = 0

private lemma picardMechForm_eq_zero_imp_grad_ae_zero {Ω : Opens PlanarE2} {μ α β κ₀ G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) (hG : 0 ≤ G_max)
    {Φ_prev φ_prev : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max)
    {w : H1Space Ω} (hform0 : picardMechForm Ω μ α β κ₀ Φ_prev φ_prev w w = 0) :
    (TauCeti.W1p.gradient w : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun _ ↦ 0 := by
  have hcoerc := picardMechForm_coercive hμ hα hβ hκ₀ hκ₁ hG Φ_prev φ_prev w hφ hΦ
  rw [hform0] at hcoerc
  have hc₀_pos : 0 < (μ / 2) * κ₀ / (1 + β ^ α * G_max ^ (2 * α)) ^ (1 / α) :=
    (picardMechWeight_pos_and_bounds hμ hα hβ hκ₀ hκ₁ (by norm_num : |(0 : ℝ)| ≤ 1) hG
      (g_prev := 0) (by simp [hG])).1
  have hint_zero : ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient w x‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hcoerc (mul_pos zero_lt_two hc₀_pos))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).mp hint_zero).mono fun x hx ↦ by
    dsimp only at hx; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Uniqueness of the mechanical Picard iterate `Φ_curr` on any preconnected mesh domain with at
least one Dirichlet boundary node. -/
theorem IsPicardMechStep.unique {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2)) (hD : M.dirichletNodes.Nonempty)
    {g : PlanarE2 → ℝ} {μ α β κ₀ G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) (hG : 0 ≤ G_max)
    {Φ_prev φ_prev : H1Space M.domain}
    (hφ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max)
    {Φ₁ Φ₂ : PlanarE2 → ℝ}
    (h₁ : IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev Φ₁)
    (h₂ : IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev Φ₂) : Φ₁ = Φ₂ := by
  have hdiff_mem : Φ₁ - Φ₂ ∈ feHomDirichletSpace M B :=
    (sub_mem_feHomDirichletSpace_iff B h₂.1).mpr h₁.1
  let w₁ : H1Space M.domain := feSpace.toW1p M B ⟨Φ₁, h₁.1.1⟩
  let w₂ : H1Space M.domain := feSpace.toW1p M B ⟨Φ₂, h₂.1.1⟩
  let wd : H1Space M.domain := feSpace.toW1p M B ⟨Φ₁ - Φ₂, hdiff_mem.1⟩
  have hwd_eq : wd = w₁ - w₂ := map_sub (feSpace.toW1p M B) ⟨Φ₁, h₁.1.1⟩ ⟨Φ₂, h₂.1.1⟩
  have hform0 : picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev wd wd = 0 := by
    rw [show picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev wd wd =
          picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev (w₁ - w₂) wd by rw [← hwd_eq],
      picardMechForm_sub_left hμ.le hα hβ hκ₀.le hκ₁ Φ_prev φ_prev w₁ w₂ wd hφ,
      h₁.2 (Φ₁ - Φ₂) hdiff_mem, h₂.2 (Φ₁ - Φ₂) hdiff_mem, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mem_feHomDirichletSpace_of_gradient_ae_eq_zero M B hconn hD
    hdiff_mem (picardMechForm_eq_zero_imp_grad_ae_zero hμ hα hβ hκ₀ hκ₁ hG hφ hΦ hform0))

/-- Existence and uniqueness of the discrete mechanical Picard iterate `Φ_curr` on any preconnected
mesh domain with at least one Dirichlet boundary node. -/
theorem existsUnique_isPicardMechStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2)) (hD : M.dirichletNodes.Nonempty)
    (g : PlanarE2 → ℝ) {μ α β κ₀ G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) (hG : 0 ≤ G_max)
    {Φ_prev φ_prev : H1Space M.domain}
    (hφ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max) :
    ∃! Φ_curr : PlanarE2 → ℝ, IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev Φ_curr := by
  let V := feHomDirichletSpace M B
  let emb : V →ₗ[ℝ] H1Space M.domain :=
    (feSpace.toW1p M B).comp (Submodule.inclusion (feHomDirichletSpace_le_feSpace B))
  have h_lift : dirichletLift M B g ∈ feInhomDirichletSet M B g :=
    dirichletLift_mem_feInhomDirichletSet B g
  let w_lift : H1Space M.domain := feSpace.toW1p M B ⟨dirichletLift M B g, h_lift.1⟩
  let mkDual (w : H1Space M.domain) : Module.Dual ℝ V :=
    { toFun := fun v ↦ picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev w (emb v)
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, picardMechForm_symm,
          picardMechForm_add_left hμ.le hα hβ hκ₀.le hκ₁ Φ_prev φ_prev (emb v₁) (emb v₂) w hφ,
          picardMechForm_symm M.domain _ _ _ _ _ _ (emb v₁),
          picardMechForm_symm M.domain _ _ _ _ _ _ (emb v₂)]
      map_smul' := fun c v ↦ by
        rw [map_smul, picardMechForm_symm, picardMechForm_smul_left,
          picardMechForm_symm M.domain _ _ _ _ _ _ (emb v), smul_eq_mul, RingHom.id_apply] }
  let a : V →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun u ↦ mkDual (emb u)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [mkDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          picardMechForm_add_left hμ.le hα hβ hκ₀.le hκ₁ Φ_prev φ_prev (emb u₁) (emb u₂)
            (emb v) hφ]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [mkDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          picardMechForm_smul_left, smul_eq_mul, RingHom.id_apply] }
  have hinj : Function.Injective a := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have huu : picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev (emb u) (emb u) = 0 :=
      congrArg (fun f : Module.Dual ℝ V ↦ f u) hu
    ext x; exact congrFun (eq_zero_of_mem_feHomDirichletSpace_of_gradient_ae_eq_zero M B hconn hD
      u.2 (picardMechForm_eq_zero_imp_grad_ae_zero hμ hα hβ hκ₀ hκ₁ hG hφ hΦ huu)) x
  have hsurj : Function.Surjective a :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hinj
  obtain ⟨u₀, hu₀⟩ := hsurj (-mkDual w_lift)
  let Φ_curr : PlanarE2 → ℝ := (feInhomDirichletEquivHom M B g u₀).1
  have hΦ_curr : Φ_curr ∈ feInhomDirichletSet M B g := (feInhomDirichletEquivHom M B g u₀).2
  have hstep : IsPicardMechStep M B g μ α β κ₀ Φ_prev φ_prev Φ_curr := by
    refine ⟨hΦ_curr, fun ψ hψ ↦ ?_⟩
    have hw_eq : feSpace.toW1p M B ⟨Φ_curr, hΦ_curr.1⟩ = w_lift + emb u₀ :=
      map_add (feSpace.toW1p M B) ⟨dirichletLift M B g, h_lift.1⟩ ⟨u₀.1, u₀.2.1⟩
    have happ := congrArg (fun f : Module.Dual ℝ V ↦ f ⟨ψ, hψ⟩) hu₀
    simp only [a, mkDual, emb, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      LinearMap.comp_apply, Submodule.inclusion_apply] at happ
    rw [hw_eq, picardMechForm_add_left hμ.le hα hβ hκ₀.le hκ₁ Φ_prev φ_prev w_lift (emb u₀) _ hφ]
    dsimp only [emb, LinearMap.comp_apply, Submodule.inclusion_apply]
    linarith
  exact ⟨Φ_curr, hstep, fun Φ' hΦ' ↦
    IsPicardMechStep.unique hconn hD hμ hα hβ hκ₀ hκ₁ hG hφ hΦ hΦ' hstep⟩

/-- Nonexistence of a discrete mechanical Picard iterate when the weak equation is demanded against
all test functions in `feSpace M B` rather than `feHomDirichletSpace M B` and two Dirichlet nodes
on a shared cell (or preconnected domain) carry distinct boundary values. -/
theorem not_exists_picardMech_all_feSpace_of_ne_const {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    {g : PlanarE2 → ℝ} {μ α β κ₀ G_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) (hG : 0 ≤ G_max)
    {Φ_prev φ_prev : H1Space M.domain}
    (hφ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |TauCeti.W1p.value φ_prev x| ≤ 1)
    (hΦ : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      ‖TauCeti.W1p.gradient Φ_prev x‖ ≤ G_max)
    (k : κ) {a b : Fin 3}
    (ha : M.cellVertices k a ∈ M.dirichletNodes) (hb : M.cellVertices k b ∈ M.dirichletNodes)
    (hg_ne : g (M.vertices (M.cellVertices k a)) ≠ g (M.vertices (M.cellVertices k b))) :
    ¬ ∃ Φ_curr : PlanarE2 → ℝ, ∃ hΦ_curr : Φ_curr ∈ feInhomDirichletSet M B g,
      ∀ (ψ : PlanarE2 → ℝ) (hψ : ψ ∈ feSpace M B),
        picardMechForm M.domain μ α β κ₀ Φ_prev φ_prev
          (feSpace.toW1p M B ⟨Φ_curr, hΦ_curr.1⟩) (feSpace.toW1p M B ⟨ψ, hψ⟩) = 0 := by
  rintro ⟨Φ_curr, hΦ_curr, hall⟩
  have hself := hall Φ_curr hΦ_curr.1
  have hae := picardMechForm_eq_zero_imp_grad_ae_zero hμ hα hβ hκ₀ hκ₁ hG hφ hΦ hself
  have hmem_a : M.vertices (M.cellVertices k a) ∈ M.cellClosed k := subset_convexHull ℝ _ ⟨a, rfl⟩
  have hmem_b : M.vertices (M.cellVertices k b) ∈ M.cellClosed k := subset_convexHull ℝ _ ⟨b, rfl⟩
  have heq := feSpace_const_on_cell_of_gradient_ae_eq_zero M B hΦ_curr.1 hae k hmem_a hmem_b
  rw [hΦ_curr.2 _ ha, hΦ_curr.2 _ hb] at heq
  exact hg_ne heq

/-- Preconnectedness of the open unit square `(0, 1)^2` via convexity. -/
theorem isPreconnected_unitSquareOpen : IsPreconnected (unitSquareOpen : Set PlanarE2) := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  rw [SetLike.mem_coe, mem_unitSquareOpen_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hseg {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
      0 < a * u + b * v ∧ a * u + b * v < 1 := by
    rcases eq_or_lt_of_le ha with rfl | _
    · simp only [zero_add] at hab; subst hab; exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨(hseg hx.1 hx.2.1 hy.1 hy.2.1).1, (hseg hx.1 hx.2.1 hy.1 hy.2.1).2,
    (hseg hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2).1, (hseg hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2).2⟩

/-- Concrete counterexample and sharp repair on `unitSquareMesh` with boundary datum `g(x) = x_0`:
requiring orthogonality against all `ψ ∈ feSpace` admits no solution in `feInhomDirichletSet`,
whereas restricting test functions to `feHomDirichletSpace` (`IsPicardMechStep`) admits a unique
solution. -/
theorem unitSquareMesh_not_exists_picardMech_all_feSpace {μ α β κ₀ : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1) :
    (¬ ∃ Φ_curr : PlanarE2 → ℝ,
      ∃ hΦ : Φ_curr ∈ feInhomDirichletSet unitSquareMesh unitSquareBasis (fun x ↦ x 0),
        ∀ (ψ : PlanarE2 → ℝ) (hψ : ψ ∈ feSpace unitSquareMesh unitSquareBasis),
          picardMechForm unitSquareMesh.domain μ α β κ₀ 0 0
            (feSpace.toW1p unitSquareMesh unitSquareBasis ⟨Φ_curr, hΦ.1⟩)
            (feSpace.toW1p unitSquareMesh unitSquareBasis ⟨ψ, hψ⟩) = 0) ∧
    (∃! Φ_curr : PlanarE2 → ℝ,
      IsPicardMechStep unitSquareMesh unitSquareBasis (fun x ↦ x 0) μ α β κ₀ 0 0 Φ_curr) := by
  have hg0 : (TauCeti.W1p.gradient (0 : H1Space unitSquareMesh.domain) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (unitSquareMesh.domain : Set PlanarE2)] fun _ ↦ 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
  have hv0 : (TauCeti.W1p.value (0 : H1Space unitSquareMesh.domain) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (unitSquareMesh.domain : Set PlanarE2)] fun _ ↦ 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
  have hφ_bd : ∀ᵐ x ∂volume.restrict (unitSquareMesh.domain : Set PlanarE2),
      |TauCeti.W1p.value (0 : H1Space unitSquareMesh.domain) x| ≤ 1 :=
    hv0.mono fun x hx ↦ by rw [hx]; norm_num
  have hΦ_bd : ∀ᵐ x ∂volume.restrict (unitSquareMesh.domain : Set PlanarE2),
      ‖TauCeti.W1p.gradient (0 : H1Space unitSquareMesh.domain) x‖ ≤ (0 : ℝ) :=
    hg0.mono fun x hx ↦ by rw [hx]; simp
  refine ⟨not_exists_picardMech_all_feSpace_of_ne_const hμ hα hβ hκ₀ hκ₁ le_rfl hφ_bd hΦ_bd
    (k := 0) (a := 0) (b := 1) (Finset.mem_univ _) (Finset.mem_univ _) ?_,
    existsUnique_isPicardMechStep isPreconnected_unitSquareOpen ⟨0, Finset.mem_univ 0⟩
      (fun x ↦ x 0) hμ hα hβ hκ₀ hκ₁ le_rfl hφ_bd hΦ_bd⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

end PicardMechanical

/-! ### Picard Phase-Field Subproblem and Finite-Dimensional Existence -/

section PicardPhaseField

/-- Picard-linearized phase-field bilinear form over an open planar domain `Ω`. -/
def picardPhaseFieldForm (Ω : Opens PlanarE2) (μ α β κ Gc cv : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ_curr φ_prev φ ψ : H1Space Ω) : ℝ :=
  ((μ / 2) * ∫ x in (Ω : Set PlanarE2),
    (2 * (1 - κ) * regStrainDensity α β κ
      (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
      (TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x)) +
  ((2 * Gc / cv) * ∫ x in (Ω : Set PlanarE2),
    xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)

/-- Defining formula for `picardPhaseFieldForm`. -/
theorem picardPhaseFieldForm_def (Ω : Opens PlanarE2) (μ α β κ Gc cv : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ_curr φ_prev φ ψ : H1Space Ω) :
    picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ ψ =
      ((μ / 2) * ∫ x in (Ω : Set PlanarE2),
        (2 * (1 - κ) * regStrainDensity α β κ
          (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
          (TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x)) +
      ((2 * Gc / cv) * ∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) := rfl

/-- Right-hand side linear functional of the discrete phase-field subproblem. -/
def picardPhaseFieldRhs (Ω : Opens PlanarE2) (Gc cv : ℝ)
    (xiField : PlanarE2 → ℝ) (ψ : H1Space Ω) : ℝ :=
  (Gc / cv) * ∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x

/-- Defining formula for `picardPhaseFieldRhs`. -/
theorem picardPhaseFieldRhs_def (Ω : Opens PlanarE2) (Gc cv : ℝ)
    (xiField : PlanarE2 → ℝ) (ψ : H1Space Ω) :
    picardPhaseFieldRhs Ω Gc cv xiField ψ =
      (Gc / cv) * ∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x := rfl

private lemma regStrainDensity_le_inv_mul_kappa {α β κ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (p : PlanarE2) (v : ℝ) :
    regStrainDensity α β κ p v ≤ 1 / (β * κ) := by
  have hdeg : κ ≤ degrad κ v := by
    rw [degrad_def]; linarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sq_nonneg v)]
  have hprod : degrad κ v * regStrainDensity α β κ p v ≤ 1 / β := by
    have hb := regElasticIntegrand_le_bound (μ := 2) zero_le_two hα hβ hκ₀.le hκ₁ p v
    rw [regElasticIntegrand_def] at hb
    linarith [show (2 : ℝ) / 2 = 1 by norm_num, show (2 : ℝ) / (2 * β) = 1 / β by ring]
  calc regStrainDensity α β κ p v
      = (degrad κ v * regStrainDensity α β κ p v) / degrad κ v := by
        field_simp [(hκ₀.trans_le hdeg).ne']
    _ ≤ (1 / β) / κ := div_le_div₀ (by positivity) hprod hκ₀ hdeg
    _ = 1 / (β * κ) := by ring

private lemma integrable_pf_reaction {Ω : Opens PlanarE2} {α β κ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (Φ_curr φ_prev φ ψ : H1Space Ω) :
    Integrable (fun x ↦
      (2 * (1 - κ) * regStrainDensity α β κ
        (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
        (TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦
      2 * (1 - κ) * regStrainDensity α β κ z.1 z.2) := by
    simp only [regStrainDensity_def, degrad_def]
    have hd : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    exact measurable_const.mul (((measurable_norm.comp measurable_fst).pow_const 2).div
      ((measurable_const.add ((measurable_const.mul (hd.pow_const α)).mul
        ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _))
  have hp := (Lp.memLp (TauCeti.W1p.gradient Φ_curr)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.value φ_prev)).aestronglyMeasurable
  have haesm_v : AEStronglyMeasurable
      (fun x ↦ TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.mul
      (Lp.memLp (TauCeti.W1p.value ψ)).aestronglyMeasurable
  refine ((integrable_mul_values φ ψ).norm.const_mul (2 * (1 - κ) * (1 / (β * κ)))).mono'
    ((hm.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable.mul haesm_v)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hw0 : 0 ≤ 2 * (1 - κ) * regStrainDensity α β κ
      (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x) :=
    mul_nonneg (by linarith) (regStrainDensity_nonneg hβ.le hκ₀.le hκ₁ _ _)
  have hw1 : 2 * (1 - κ) * regStrainDensity α β κ
      (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x) ≤
      2 * (1 - κ) * (1 / (β * κ)) :=
    mul_le_mul_of_nonneg_left (regStrainDensity_le_inv_mul_kappa hα hβ hκ₀ hκ₁ _ _) (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)

private lemma integrable_pf_diffusion {Ω : Opens PlanarE2} {xi_max : ℝ}
    {xiField : PlanarE2 → ℝ} (hxi_meas : AEStronglyMeasurable xiField
      (volume.restrict (Ω : Set PlanarE2)))
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |xiField x| ≤ xi_max)
    (φ ψ : H1Space Ω) :
    Integrable (fun x ↦ xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have haesm_in : AEStronglyMeasurable
      (fun x ↦ ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.inner
      (Lp.memLp (TauCeti.W1p.gradient ψ)).aestronglyMeasurable
  refine ((integrable_inner_gradients φ ψ).norm.const_mul xi_max).mono'
    (hxi_meas.mul haesm_in) ?_
  filter_upwards [hxi_le] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma integrable_pf_rhs {Ω : Opens PlanarE2}
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {xi_min : ℝ} (hxi_min : 0 < xi_min) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_ge : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xi_min ≤ xiField x)
    (ψ : H1Space Ω) :
    Integrable (fun x ↦ TauCeti.W1p.value ψ x / xiField x)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hL1 : Integrable (fun x ↦ TauCeti.W1p.value ψ x) (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.value ψ)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have haesm : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.value ψ x * (xiField x)⁻¹)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.value ψ)).aestronglyMeasurable.mul
      (measurable_inv.comp_aemeasurable hxi_meas.aemeasurable).aestronglyMeasurable
  refine (hL1.norm.const_mul (1 / xi_min)).mono'
    (by simpa only [div_eq_mul_inv] using haesm) ?_
  filter_upwards [hxi_ge] with x hx
  have hpos : 0 < xiField x := hxi_min.trans_le hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv, one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hxi_min hx) (abs_nonneg _)

/-- Elementwise cell-sum assembly identity for `picardPhaseFieldForm` on any conforming planar mesh
whose domain frontier has Lebesgue measure `0`. -/
theorem picardPhaseFieldForm_eq_sum_cells {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε)
    (hfront : (volume : Measure PlanarE2) (frontier (M.domain : Set PlanarE2)) = 0)
    {μ α β κ₀ Gc cv xi_max : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_le : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |xiField x| ≤ xi_max)
    (Φ_curr φ_prev φ ψ : H1Space M.domain) :
    picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ ψ =
      ((μ / 2) * ∑ k : κ, ∫ x in M.cellClosed k,
        (2 * (1 - κ₀) * regStrainDensity α β κ₀
          (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
          (TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x)) +
      ((2 * Gc / cv) * ∑ k : κ, ∫ x in M.cellClosed k,
        xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) := by
  rw [picardPhaseFieldForm_def,
    integral_domain_eq_sum_cells M hfront (integrable_pf_reaction hα hβ hκ₀ hκ₁ Φ_curr φ_prev φ ψ),
    integral_domain_eq_sum_cells M hfront (integrable_pf_diffusion hxi_meas hxi_le φ ψ)]

/-- Elementwise cell-sum assembly identity for `picardPhaseFieldRhs` on any conforming planar mesh
whose domain frontier has Lebesgue measure `0`. -/
theorem picardPhaseFieldRhs_eq_sum_cells {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε)
    (hfront : (volume : Measure PlanarE2) (frontier (M.domain : Set PlanarE2)) = 0)
    {Gc cv xi_min : ℝ} (hxi_min : 0 < xi_min) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_ge : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), xi_min ≤ xiField x)
    (ψ : H1Space M.domain) :
    picardPhaseFieldRhs M.domain Gc cv xiField ψ =
      (Gc / cv) * ∑ k : κ, ∫ x in M.cellClosed k, TauCeti.W1p.value ψ x / xiField x := by
  let _ := M.isFiniteMeasure_domain
  rw [picardPhaseFieldRhs_def,
    integral_domain_eq_sum_cells M hfront (integrable_pf_rhs hxi_min hxi_meas hxi_ge ψ)]

/-- Symmetry of `picardPhaseFieldForm` in its trial and test arguments. -/
theorem picardPhaseFieldForm_symm (Ω : Opens PlanarE2) (μ α β κ Gc cv : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ_curr φ_prev φ ψ : H1Space Ω) :
    picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ ψ =
      picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev ψ φ := by
  simp only [picardPhaseFieldForm_def, mul_comm (TauCeti.W1p.value φ _), real_inner_comm]

private lemma picardPhaseFieldForm_add_left {Ω : Opens PlanarE2} {μ α β κ Gc cv xi_max : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |xiField x| ≤ xi_max)
    (Φ_curr φ_prev φ₁ φ₂ ψ : H1Space Ω) :
    picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev (φ₁ + φ₂) ψ =
      picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ₁ ψ +
        picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ₂ ψ := by
  have hr₁ := integrable_pf_reaction hα hβ hκ₀ hκ₁ Φ_curr φ_prev φ₁ ψ
  have hr₂ := integrable_pf_reaction hα hβ hκ₀ hκ₁ Φ_curr φ_prev φ₂ ψ
  have hd₁ := integrable_pf_diffusion hxi_meas hxi_le φ₁ ψ
  have hd₂ := integrable_pf_diffusion hxi_meas hxi_le φ₂ ψ
  have hr_eq : (∫ x in (Ω : Set PlanarE2),
      (2 * (1 - κ) * regStrainDensity α β κ
        (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
        (TauCeti.W1p.value (φ₁ + φ₂) x * TauCeti.W1p.value ψ x)) =
      (∫ x in (Ω : Set PlanarE2),
        (2 * (1 - κ) * regStrainDensity α β κ
          (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
          (TauCeti.W1p.value φ₁ x * TauCeti.W1p.value ψ x)) +
      (∫ x in (Ω : Set PlanarE2),
        (2 * (1 - κ) * regStrainDensity α β κ
          (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
          (TauCeti.W1p.value φ₂ x * TauCeti.W1p.value ψ x)) := by
    rw [← integral_add hr₁ hr₂]
    refine integral_congr_ae ((TauCeti.W1p.value_add_ae φ₁ φ₂).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Pi.add_apply]; ring
  have hg : (TauCeti.W1p.gradient (φ₁ + φ₂) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)]
      fun x ↦ TauCeti.W1p.gradient φ₁ x + TauCeti.W1p.gradient φ₂ x := by
    rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
  have hd_eq : (∫ x in (Ω : Set PlanarE2),
      xiField x * ⟪TauCeti.W1p.gradient (φ₁ + φ₂) x, TauCeti.W1p.gradient ψ x⟫_ℝ) =
      (∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient φ₁ x, TauCeti.W1p.gradient ψ x⟫_ℝ) +
      (∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient φ₂ x, TauCeti.W1p.gradient ψ x⟫_ℝ) := by
    rw [← integral_add hd₁ hd₂]
    refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, inner_add_left, mul_add]
  rw [picardPhaseFieldForm_def, picardPhaseFieldForm_def, picardPhaseFieldForm_def, hr_eq, hd_eq]
  ring

private lemma picardPhaseFieldForm_smul_left {Ω : Opens PlanarE2} (μ α β κ Gc cv c : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ_curr φ_prev φ ψ : H1Space Ω) :
    picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev (c • φ) ψ =
      c * picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ ψ := by
  have hv : (TauCeti.W1p.value (c • φ) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ c • TauCeti.W1p.value φ x := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_smul c (TauCeti.W1p.value φ)
  have hr_eq : (∫ x in (Ω : Set PlanarE2),
      (2 * (1 - κ) * regStrainDensity α β κ
        (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
        (TauCeti.W1p.value (c • φ) x * TauCeti.W1p.value ψ x)) =
      c * ∫ x in (Ω : Set PlanarE2),
        (2 * (1 - κ) * regStrainDensity α β κ
          (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
          (TauCeti.W1p.value φ x * TauCeti.W1p.value ψ x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only; rw [smul_eq_mul]; ring
  have hg : (TauCeti.W1p.gradient (c • φ) : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ c • TauCeti.W1p.gradient φ x := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    exact Lp.coeFn_smul c (TauCeti.W1p.gradient φ)
  have hd_eq : (∫ x in (Ω : Set PlanarE2),
      xiField x * ⟪TauCeti.W1p.gradient (c • φ) x, TauCeti.W1p.gradient ψ x⟫_ℝ) =
      c * ∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only; rw [real_inner_smul_left]; ring
  rw [picardPhaseFieldForm_def, picardPhaseFieldForm_def, hr_eq, hd_eq]; ring

/-- Left subtraction linearity of `picardPhaseFieldForm`. -/
theorem picardPhaseFieldForm_sub_left {Ω : Opens PlanarE2} {μ α β κ Gc cv xi_max : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |xiField x| ≤ xi_max)
    (Φ_curr φ_prev φ₁ φ₂ ψ : H1Space Ω) :
    picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev (φ₁ - φ₂) ψ =
      picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ₁ ψ -
        picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev φ₂ ψ := by
  rw [sub_eq_add_neg,
    picardPhaseFieldForm_add_left hα hβ hκ₀ hκ₁ hxi_meas hxi_le Φ_curr φ_prev φ₁ (-φ₂) ψ,
    show (-φ₂ : H1Space Ω) = (-1 : ℝ) • φ₂ by simp, picardPhaseFieldForm_smul_left]; ring

private lemma picardPhaseFieldRhs_add {Ω : Opens PlanarE2}
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {Gc cv xi_min : ℝ} (hxi_min : 0 < xi_min) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_ge : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xi_min ≤ xiField x)
    (ψ₁ ψ₂ : H1Space Ω) :
    picardPhaseFieldRhs Ω Gc cv xiField (ψ₁ + ψ₂) =
      picardPhaseFieldRhs Ω Gc cv xiField ψ₁ + picardPhaseFieldRhs Ω Gc cv xiField ψ₂ := by
  rw [picardPhaseFieldRhs_def, picardPhaseFieldRhs_def, picardPhaseFieldRhs_def, ← mul_add,
    ← integral_add (integrable_pf_rhs hxi_min hxi_meas hxi_ge ψ₁)
      (integrable_pf_rhs hxi_min hxi_meas hxi_ge ψ₂)]
  congr 1; refine integral_congr_ae ((TauCeti.W1p.value_add_ae ψ₁ ψ₂).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Pi.add_apply, add_div]

private lemma picardPhaseFieldRhs_smul {Ω : Opens PlanarE2} (Gc cv c : ℝ)
    (xiField : PlanarE2 → ℝ) (ψ : H1Space Ω) :
    picardPhaseFieldRhs Ω Gc cv xiField (c • ψ) =
      c * picardPhaseFieldRhs Ω Gc cv xiField ψ := by
  have hv : (TauCeti.W1p.value (c • ψ) : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (Ω : Set PlanarE2)] fun x ↦ c • TauCeti.W1p.value ψ x := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_smul c (TauCeti.W1p.value ψ)
  rw [picardPhaseFieldRhs_def, picardPhaseFieldRhs_def, mul_left_comm]
  congr 1; rw [← integral_const_mul]; refine integral_congr_ae (hv.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; dsimp only; rw [smul_eq_mul, mul_div_assoc]

/-- Subtraction linearity of `picardPhaseFieldRhs` on finite-measure domains with uniformly
positive length-scale field `xiField`. -/
theorem picardPhaseFieldRhs_sub (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    {Gc cv xi_min : ℝ} (hxi_min : 0 < xi_min) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_ge : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xi_min ≤ xiField x)
    (ψ₁ ψ₂ : H1Space Ω) :
    picardPhaseFieldRhs Ω Gc cv xiField (ψ₁ - ψ₂) =
      picardPhaseFieldRhs Ω Gc cv xiField ψ₁ - picardPhaseFieldRhs Ω Gc cv xiField ψ₂ := by
  rw [sub_eq_add_neg, picardPhaseFieldRhs_add hxi_min hxi_meas hxi_ge ψ₁ (-ψ₂),
    show (-ψ₂ : H1Space Ω) = (-1 : ℝ) • ψ₂ by simp, picardPhaseFieldRhs_smul]; ring

/-- Gradient coercivity of `picardPhaseFieldForm` for uniformly positive bounded `xiField`. -/
theorem picardPhaseFieldForm_coercive {Ω : Opens PlanarE2} {μ α β κ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    (Φ_curr φ_prev ψ : H1Space Ω) :
    (2 * Gc * xi_min / cv) * ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient ψ x‖ ^ 2 ≤
      picardPhaseFieldForm Ω μ α β κ Gc cv xiField Φ_curr φ_prev ψ ψ := by
  rw [picardPhaseFieldForm_def]
  have hreact_nonneg : 0 ≤ (μ / 2) * ∫ x in (Ω : Set PlanarE2),
      (2 * (1 - κ) * regStrainDensity α β κ
        (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
        (TauCeti.W1p.value ψ x * TauCeti.W1p.value ψ x) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by linarith)
      (regStrainDensity_nonneg hβ.le hκ₀.le hκ₁ _ _)) (mul_self_nonneg _))
  have hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |xiField x| ≤ xi_max :=
    hxi_bounds.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hdiff : (2 * Gc * xi_min / cv) *
      ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient ψ x‖ ^ 2 ≤
      (2 * Gc / cv) * ∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient ψ x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
    rw [show 2 * Gc * xi_min / cv = (2 * Gc / cv) * xi_min by ring, mul_assoc, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae
      ((Lp.memLp (TauCeti.W1p.gradient ψ)).norm.integrable_sq.const_mul xi_min)
      (integrable_pf_diffusion hxi_meas hxi_le ψ ψ) ?_) (by positivity)
    filter_upwards [hxi_bounds] with x hx
    rw [real_inner_self_eq_norm_sq]; exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  linarith

/-- Discrete weak phase-field Picard step seeking `φ_curr ∈ feSpace M B` satisfying the linearized
phase-field variational equation against all test functions `ψ ∈ feSpace M B`. -/
def IsPicardPhaseFieldStep {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    (M : PlanarSimplicialMesh ι κ ε) (B : NodalP1Basis M)
    (μ α β κ₀ Gc cv : ℝ) (xiField : PlanarE2 → ℝ)
    (Φ_curr φ_prev : H1Space M.domain) (φ_curr : PlanarE2 → ℝ) : Prop :=
  ∃ hφ : φ_curr ∈ feSpace M B,
    ∀ (ψ : PlanarE2 → ℝ) (hψ : ψ ∈ feSpace M B),
      picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev
        (feSpace.toW1p M B ⟨φ_curr, hφ⟩) (feSpace.toW1p M B ⟨ψ, hψ⟩) =
      picardPhaseFieldRhs M.domain Gc cv xiField (feSpace.toW1p M B ⟨ψ, hψ⟩)

private lemma picardPhaseField_const_and_grad_zero_of_form_eq_zero {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {μ α β κ₀ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    {Φ_curr φ_prev : H1Space M.domain} {u : PlanarE2 → ℝ} (hu : u ∈ feSpace M B)
    (hform0 : picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev
      (feSpace.toW1p M B ⟨u, hu⟩) (feSpace.toW1p M B ⟨u, hu⟩) = 0) :
    ∃ c : ℝ,
      (TauCeti.W1p.gradient (feSpace.toW1p M B ⟨u, hu⟩) : PlanarE2 → PlanarE2)
        =ᵐ[volume.restrict (M.domain : Set PlanarE2)] (fun _ ↦ 0) ∧
      ∀ x ∈ closure (M.domain : Set PlanarE2), u x = c := by
  let wd : H1Space M.domain := feSpace.toW1p M B ⟨u, hu⟩
  have hcoerc := picardPhaseFieldForm_coercive (α := α) hμ hβ hκ₀ hκ₁ hGc hcv hxi_min
    hxi_meas hxi_bounds Φ_curr φ_prev wd
  rw [hform0] at hcoerc
  have hint_grad0 : ∫ x in (M.domain : Set PlanarE2), ‖TauCeti.W1p.gradient wd x‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hcoerc (by positivity))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_grad : (TauCeti.W1p.gradient wd : PlanarE2 → PlanarE2)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Lp.memLp (TauCeti.W1p.gradient wd)).norm.integrable_sq).mp hint_grad0).mono fun x hx ↦ by
      dsimp only at hx; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  obtain ⟨c, hc⟩ := feSpace_const_on_closure_of_gradient_ae_eq_zero M B hconn hu hae_grad
  exact ⟨c, hae_grad, hc⟩

private lemma picardPhaseField_eq_zero_of_form_eq_zero_elasticDriving {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {μ α β κ₀ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ < 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    {Φ_curr φ_prev : H1Space M.domain}
    (hdrive : 0 < ∫ x in (M.domain : Set PlanarE2),
      regStrainDensity α β κ₀ (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x))
    {u : PlanarE2 → ℝ} (hu : u ∈ feSpace M B)
    (hform0 : picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev
      (feSpace.toW1p M B ⟨u, hu⟩) (feSpace.toW1p M B ⟨u, hu⟩) = 0) : u = 0 := by
  obtain ⟨c, hae_grad, hc⟩ := picardPhaseField_const_and_grad_zero_of_form_eq_zero hconn
    hμ.le hβ hκ₀ hκ₁.le hGc hcv hxi_min hxi_meas hxi_bounds hu hform0
  let wd : H1Space M.domain := feSpace.toW1p M B ⟨u, hu⟩
  have hval_ae : (TauCeti.W1p.value wd : PlanarE2 → ℝ)
      =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ c :=
    (feSpace.value_toW1p_ae B ⟨u, hu⟩).trans
      ((ae_restrict_iff' M.domain.isOpen.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ hc x (subset_closure hx)))
  have hreact_eq : (∫ x in (M.domain : Set PlanarE2),
      (2 * (1 - κ₀) * regStrainDensity α β κ₀
        (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) *
        (TauCeti.W1p.value wd x * TauCeti.W1p.value wd x)) =
      (2 * (1 - κ₀) * c ^ 2) * ∫ x in (M.domain : Set PlanarE2),
        regStrainDensity α β κ₀ (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hval_ae.mono fun x hx ↦ ?_); dsimp only; rw [hx]; ring
  have hdiff_zero : (2 * Gc / cv) * ∫ x in (M.domain : Set PlanarE2),
      xiField x * ⟪TauCeti.W1p.gradient wd x, TauCeti.W1p.gradient wd x⟫_ℝ = 0 := by
    have hae0 : (fun x ↦ xiField x * ⟪TauCeti.W1p.gradient wd x, TauCeti.W1p.gradient wd x⟫_ℝ)
        =ᵐ[volume.restrict (M.domain : Set PlanarE2)] fun _ ↦ (0 : ℝ) :=
      hae_grad.mono fun x hx ↦ by dsimp only [wd]; rw [hx]; simp
    rw [integral_congr_ae hae0, integral_zero, mul_zero]
  change picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev wd wd = 0 at hform0
  simp only [picardPhaseFieldForm_def, hreact_eq, hdiff_zero, add_zero] at hform0
  have hc_sq0 : c ^ 2 = 0 := by
    have hprod0 : ((μ / 2) * (2 * (1 - κ₀) * c ^ 2)) *
        ∫ x in (M.domain : Set PlanarE2),
          regStrainDensity α β κ₀ (TauCeti.W1p.gradient Φ_curr x)
            (TauCeti.W1p.value φ_prev x) = 0 := by linarith
    have h1 := (mul_eq_zero.mp hprod0).resolve_right hdrive.ne'
    have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    exact (mul_eq_zero.mp h2).resolve_left (by linarith)
  exact eq_zero_of_mem_feSpace_const_vertex hu hc (sq_eq_zero_iff.mp hc_sq0)

/-- Uniqueness of the phase-field Picard iterate `φ_curr` under positive elastic driving. -/
theorem IsPicardPhaseFieldStep.unique_of_elasticDriving {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {μ α β κ₀ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ < 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    {Φ_curr φ_prev : H1Space M.domain}
    (hdrive : 0 < ∫ x in (M.domain : Set PlanarE2),
      regStrainDensity α β κ₀ (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x))
    {φ₁ φ₂ : PlanarE2 → ℝ}
    (h₁ : IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ₁)
    (h₂ : IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ₂) :
    φ₁ = φ₂ := by
  have hdiff : φ₁ - φ₂ ∈ feSpace M B := Submodule.sub_mem _ h₁.1 h₂.1
  let w₁ : H1Space M.domain := feSpace.toW1p M B ⟨φ₁, h₁.1⟩
  let w₂ : H1Space M.domain := feSpace.toW1p M B ⟨φ₂, h₂.1⟩
  let wd : H1Space M.domain := feSpace.toW1p M B ⟨φ₁ - φ₂, hdiff⟩
  have hwd_eq : wd = w₁ - w₂ := map_sub (feSpace.toW1p M B) ⟨φ₁, h₁.1⟩ ⟨φ₂, h₂.1⟩
  have hxi_le : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |xiField x| ≤ xi_max :=
    hxi_bounds.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hform0 : picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev wd wd = 0 := by
    rw [show picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev wd wd =
          picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev (w₁ - w₂) wd by
          rw [← hwd_eq],
      picardPhaseFieldForm_sub_left hα hβ hκ₀ hκ₁.le hxi_meas hxi_le Φ_curr φ_prev w₁ w₂ wd,
      h₁.2 _ hdiff, h₂.2 _ hdiff, sub_self]
  exact sub_eq_zero.mp (picardPhaseField_eq_zero_of_form_eq_zero_elasticDriving hconn
    hμ hβ hκ₀ hκ₁ hGc hcv hxi_min hxi_meas hxi_bounds hdrive hdiff hform0)

/-- Uniqueness of the phase-field Picard iterate `φ_curr` when `φ₁` and `φ₂` agree at a mesh
vertex. -/
theorem IsPicardPhaseFieldStep.unique_of_eq_at_node {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {μ α β κ₀ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ ≤ 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    (Φ_curr φ_prev : H1Space M.domain) {φ₁ φ₂ : PlanarE2 → ℝ}
    (i₀ : ι) (hnode : φ₁ (M.vertices i₀) = φ₂ (M.vertices i₀))
    (h₁ : IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ₁)
    (h₂ : IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ₂) :
    φ₁ = φ₂ := by
  have hdiff : φ₁ - φ₂ ∈ feSpace M B := Submodule.sub_mem _ h₁.1 h₂.1
  let w₁ : H1Space M.domain := feSpace.toW1p M B ⟨φ₁, h₁.1⟩
  let w₂ : H1Space M.domain := feSpace.toW1p M B ⟨φ₂, h₂.1⟩
  let wd : H1Space M.domain := feSpace.toW1p M B ⟨φ₁ - φ₂, hdiff⟩
  have hwd_eq : wd = w₁ - w₂ := map_sub (feSpace.toW1p M B) ⟨φ₁, h₁.1⟩ ⟨φ₂, h₂.1⟩
  have hxi_le : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |xiField x| ≤ xi_max :=
    hxi_bounds.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hform0 : picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev wd wd = 0 := by
    rw [show picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev wd wd =
          picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev (w₁ - w₂) wd by
          rw [← hwd_eq],
      picardPhaseFieldForm_sub_left hα hβ hκ₀ hκ₁ hxi_meas hxi_le Φ_curr φ_prev w₁ w₂ wd,
      h₁.2 _ hdiff, h₂.2 _ hdiff, sub_self]
  obtain ⟨c, _, hc⟩ := picardPhaseField_const_and_grad_zero_of_form_eq_zero hconn
    hμ hβ hκ₀ hκ₁ hGc hcv hxi_min hxi_meas hxi_bounds hdiff hform0
  have hc0 : c = 0 := by
    have h0 := hc (M.vertices i₀) (M.vertex_mem_closure i₀)
    simp only [Pi.sub_apply, hnode, sub_self] at h0; exact h0.symm
  exact sub_eq_zero.mp (eq_zero_of_mem_feSpace_const_vertex hdiff hc hc0)

/-- Existence and uniqueness of the discrete phase-field Picard iterate `φ_curr` on any
preconnected mesh domain under positive elastic driving. -/
theorem existsUnique_isPicardPhaseFieldStep_of_elasticDriving {ι κ ε : Type*}
    [Fintype ι] [Fintype κ] [Fintype ε]
    {M : PlanarSimplicialMesh ι κ ε} {B : NodalP1Basis M}
    (hconn : IsPreconnected (M.domain : Set PlanarE2))
    {μ α β κ₀ Gc cv xi_min xi_max : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ₀) (hκ₁ : κ₀ < 1)
    (hGc : 0 < Gc) (hcv : 0 < cv) (hxi_min : 0 < xi_min)
    {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (M.domain : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2),
      xi_min ≤ xiField x ∧ xiField x ≤ xi_max)
    {Φ_curr φ_prev : H1Space M.domain}
    (hdrive : 0 < ∫ x in (M.domain : Set PlanarE2),
      regStrainDensity α β κ₀ (TauCeti.W1p.gradient Φ_curr x) (TauCeti.W1p.value φ_prev x)) :
    ∃! φ_curr : PlanarE2 → ℝ,
      IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev φ_curr := by
  let _ := M.isFiniteMeasure_domain
  let W := feSpace M B
  let emb : W →ₗ[ℝ] H1Space M.domain := feSpace.toW1p M B
  have hxi_le : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), |xiField x| ≤ xi_max :=
    hxi_bounds.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hxi_ge : ∀ᵐ x ∂volume.restrict (M.domain : Set PlanarE2), xi_min ≤ xiField x :=
    hxi_bounds.mono fun _ hx ↦ hx.1
  let mkDual (w : H1Space M.domain) : Module.Dual ℝ W :=
    { toFun := fun v ↦
        picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev w (emb v)
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, picardPhaseFieldForm_symm,
          picardPhaseFieldForm_add_left hα hβ hκ₀ hκ₁.le hxi_meas hxi_le Φ_curr φ_prev
            (emb v₁) (emb v₂) w,
          picardPhaseFieldForm_symm M.domain _ _ _ _ _ _ _ _ _ (emb v₁),
          picardPhaseFieldForm_symm M.domain _ _ _ _ _ _ _ _ _ (emb v₂)]
      map_smul' := fun c v ↦ by
        rw [map_smul, picardPhaseFieldForm_symm, picardPhaseFieldForm_smul_left,
          picardPhaseFieldForm_symm M.domain _ _ _ _ _ _ _ _ _ (emb v), smul_eq_mul,
          RingHom.id_apply] }
  let a : W →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u ↦ mkDual (emb u)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [mkDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          picardPhaseFieldForm_add_left hα hβ hκ₀ hκ₁.le hxi_meas hxi_le Φ_curr φ_prev
            (emb u₁) (emb u₂) (emb v)]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [mkDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          picardPhaseFieldForm_smul_left, smul_eq_mul, RingHom.id_apply] }
  let L : Module.Dual ℝ W :=
    { toFun := fun v ↦ picardPhaseFieldRhs M.domain Gc cv xiField (emb v)
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, picardPhaseFieldRhs_add hxi_min hxi_meas hxi_ge (emb v₁) (emb v₂)]
      map_smul' := fun c v ↦ by
        rw [map_smul, picardPhaseFieldRhs_smul, smul_eq_mul, RingHom.id_apply] }
  have hinj : Function.Injective a := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have huu : picardPhaseFieldForm M.domain μ α β κ₀ Gc cv xiField Φ_curr φ_prev
        (emb u) (emb u) = 0 := congrArg (fun f : Module.Dual ℝ W ↦ f u) hu
    ext x; exact congrFun (picardPhaseField_eq_zero_of_form_eq_zero_elasticDriving hconn
      hμ hβ hκ₀ hκ₁ hGc hcv hxi_min hxi_meas hxi_bounds hdrive u.2 huu) x
  have hsurj : Function.Surjective a :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).mp hinj
  obtain ⟨u₀, hu₀⟩ := hsurj L
  have hstep : IsPicardPhaseFieldStep M B μ α β κ₀ Gc cv xiField Φ_curr φ_prev u₀.1 :=
    ⟨u₀.2, fun ψ hψ ↦ congrArg (fun f : Module.Dual ℝ W ↦ f ⟨ψ, hψ⟩) hu₀⟩
  exact ⟨u₀.1, hstep, fun φ' hφ' ↦ IsPicardPhaseFieldStep.unique_of_elasticDriving hconn
    hμ hα hβ hκ₀ hκ₁ hGc hcv hxi_min hxi_meas hxi_bounds hdrive hφ' hstep⟩

end PicardPhaseField

end
end
end Papers.arxiv_2506_23249
