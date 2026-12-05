module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2511_08774.CharacteristicsFlow
public import Papers.arxiv_2511_08774.CharacteristicsCalculus

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Characteristic Diffeomorphism, Well-Posedness, and Global Domain Properties

Formalization in Lean with standard Lean axioms of the global $C^{m+1}$ characteristic flow
diffeomorphism, classical well-posedness and $C^m$ regularity of the stationary transport
boundary-value problem, and the Appendix A completeness and global tube coverage results for
$\mathbb{R}^d_+ = (0, +\infty) \times \mathbb{R}^{d-1}$ ($d \ge 2$).

## Main declarations

* **Flow diffeomorphism & classical well-posedness**:
  `Papers.arxiv_2511_08774.isInvertible_fderiv_charFlowCoord`,
  `Papers.arxiv_2511_08774.isOpen_image_charFlow_of_isOpen`,
  `Papers.arxiv_2511_08774.charPartialHomeomorph`,
  `Papers.arxiv_2511_08774.charDiffeo`,
  `Papers.arxiv_2511_08774.contDiffOn_charIntFactor`,
  `Papers.arxiv_2511_08774.contDiffOn_charSolRep`,
  `Papers.arxiv_2511_08774.existsUnique_transport_sol_of_contDiffOn`,
  `Papers.arxiv_2511_08774.existsUnique_transport_sol_omegaTube`,
  `Papers.arxiv_2511_08774.prop_caract_domain`.
* **Completeness & global domain properties (Appendix A)**:
  `Papers.arxiv_2511_08774.gronwall_charFlow`,
  `Papers.arxiv_2511_08774.Ici_subset_charInterval`,
  `Papers.arxiv_2511_08774.exists_omegaTube_subset_charDomain`,
  `Papers.arxiv_2511_08774.exists_halfSpaceStrip_subset_image_charFlow`,
  `Papers.arxiv_2511_08774.prop_ex_flow`.

## Source correspondence

Formalizes Propositions `prop_ex_flow` and `prop_caract_domain` of Section 2 and Appendix A of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*
(`arXiv:2511.08774v1`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2511_08774

open TauCeti

/-! ### 6. Diffeomorphism, Parametric Smoothness, and Classical Well-Posedness -/

section DiffeomorphismAndWellPosedness

variable {d : ℕ}

/-- Under `HasIncomingBound` and `a ∈ C¹(U)`, `fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)`
is invertible at every `(s, ξ) ∈ charDomain hd U a`. -/
theorem isInvertible_fderiv_charFlowCoord {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)).IsInvertible := by
  classical
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  have hflow_open := TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM
  have hflow_md := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) le_rfl hvM
  have hx0U : toCoord hd 0 ξ ∈ U := toCoord_zero_mem_of_mem_charDomain hs
  let x₀M : M := ⟨toCoord hd 0 ξ, hx0U⟩
  let y₀M : M := TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) s x₀M
  have hs_flow : (s, x₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
    (mem_charDomain_iff_mem_flowDomain hU ha hx0U).mp hs
  have hns_flow : (-s, y₀M) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
    TauCeti.neg_mem_flowDomain_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hs_flow
  let Ψ : CoordinateSpace d → CoordinateSpace d := fun w ↦
    if hw : w ∈ U then
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) s ⟨w, hw⟩).1
    else w
  let Ψ_inv : CoordinateSpace d → CoordinateSpace d := fun z ↦
    if hz : z ∈ U then
      (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨z, hz⟩).1
    else z
  have contDiffAt_timeSlice : ∀ (t : ℝ) {w₀ : CoordinateSpace d} (hw₀ : w₀ ∈ U)
      (htw : (t, (⟨w₀, hw₀⟩ : M)) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)),
      ContDiffAt ℝ 1 (fun w ↦ if hw : w ∈ U then
        (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) t ⟨w, hw⟩).1 else w) w₀ := by
    intro t w₀ hw₀ htw
    let w₀M : M := ⟨w₀, hw₀⟩
    have hsub : ContMDiffAt 𝓘(ℝ, CoordinateSpace d) 𝓘(ℝ, CoordinateSpace d) 1
        (fun w : M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) t w).1) w₀M :=
      (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d)) (U := M)).contMDiffAt.comp w₀M
        ((hflow_md.contMDiffAt (hflow_open.mem_nhds htw)).comp w₀M
          (contMDiffAt_const.prodMk contMDiffAt_id))
    have hext := contMDiffAt_iff_contDiffAt.mp (hsub.extend_subtypeVal id)
    refine hext.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hw₀] with w hw
    rw [dite_eq_left hw]
    exact (Subtype.val_injective.extend_apply
      (fun w : M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) t w).1) id (⟨w, hw⟩ : M)).symm
  have hΨ_cd : ContDiffAt ℝ 1 Ψ (toCoord hd 0 ξ) := contDiffAt_timeSlice s hx0U hs_flow
  have hΨinv_cd : ContDiffAt ℝ 1 Ψ_inv y₀M.1 := contDiffAt_timeSlice (-s) y₀M.2 hns_flow
  have hΨ_at : Ψ (toCoord hd 0 ξ) = y₀M.1 := dite_eq_left hx0U
  have hΨinv_at : Ψ_inv y₀M.1 = toCoord hd 0 ξ := by
    rw [show Ψ_inv y₀M.1 = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨y₀M.1, y₀M.2⟩).1 from dite_eq_left y₀M.2]
    exact congrArg Subtype.val (TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d))
      (M := M) hvM hs_flow)
  have hinv_id : Ψ_inv ∘ Ψ =ᶠ[𝓝 (toCoord hd 0 ξ)] id := by
    have hf_nhds : {w : M | (s, w) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} ∈
        𝓝 x₀M :=
      (hflow_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hs_flow
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hf_nhds
    have hw_open : {w : CoordinateSpace d |
        ∃ hw : w ∈ U, (s, (⟨w, hw⟩ : M)) ∈
          TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} ∈
        𝓝 (toCoord hd 0 ξ) := by
      refine _root_.mem_nhds_iff.mpr
        ⟨Subtype.val '' V, ?_, hU.isOpenEmbedding_subtypeVal.isOpenMap V hV_open,
          ⟨x₀M, hxV, rfl⟩⟩
      rintro _ ⟨⟨w, hw⟩, hwV, rfl⟩
      exact ⟨hw, hV_sub hwV⟩
    filter_upwards [hw_open] with w ⟨hw, hsw⟩
    have hyw := (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) s ⟨w, hw⟩).2
    change Ψ_inv (Ψ w) = w
    rw [show Ψ w = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) s ⟨w, hw⟩).1 from dite_eq_left hw]
    rw [show Ψ_inv _ = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨_, hyw⟩).1 from dite_eq_left hyw]
    exact congrArg Subtype.val (TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      hvM hsw)
  have hL_left : (fderiv ℝ Ψ_inv y₀M.1).comp (fderiv ℝ Ψ (toCoord hd 0 ξ)) =
      ContinuousLinearMap.id ℝ (CoordinateSpace d) := by
    have h1 : HasFDerivAt Ψ_inv (fderiv ℝ Ψ_inv y₀M.1) (Ψ (toCoord hd 0 ξ)) := by
      rw [hΨ_at]; exact (hΨinv_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact ((h1.comp (toCoord hd 0 ξ)
      (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
      hinv_id.symm).unique (hasFDerivAt_id _)
  have h_id_inv : Ψ ∘ Ψ_inv =ᶠ[𝓝 y₀M.1] id := by
    have hf_nhds : {z : M | (-s, z) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} ∈
        𝓝 y₀M :=
      (hflow_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hns_flow
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := _root_.mem_nhds_iff.mp hf_nhds
    have hz_open : {z : CoordinateSpace d |
        ∃ hz : z ∈ U, (-s, (⟨z, hz⟩ : M)) ∈
          TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} ∈
        𝓝 y₀M.1 := by
      refine _root_.mem_nhds_iff.mpr
        ⟨Subtype.val '' V, ?_, hU.isOpenEmbedding_subtypeVal.isOpenMap V hV_open,
          ⟨y₀M, hyV, rfl⟩⟩
      rintro _ ⟨⟨z, hz⟩, hzV, rfl⟩
      exact ⟨hz, hV_sub hzV⟩
    filter_upwards [hz_open] with z ⟨hz, hsz⟩
    have hxz := (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) (-s) ⟨z, hz⟩).2
    change Ψ (Ψ_inv z) = z
    rw [show Ψ_inv z = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨z, hz⟩).1 from dite_eq_left hz]
    rw [show Ψ _ = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) s ⟨_, hxz⟩).1 from dite_eq_left hxz]
    have hs_back : (s, TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) (-s) ⟨z, hz⟩) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) := by
      simpa using TauCeti.neg_mem_flowDomain_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        hvM hsz
    have hadd := (TauCeti.flowOf_add (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hsz hs_back).2
    simpa using congrArg Subtype.val hadd
  have hL_right : (fderiv ℝ Ψ (toCoord hd 0 ξ)).comp (fderiv ℝ Ψ_inv y₀M.1) =
      ContinuousLinearMap.id ℝ (CoordinateSpace d) := by
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (toCoord hd 0 ξ)) (Ψ_inv y₀M.1) := by
      rw [hΨinv_at]; exact (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact ((h1.comp y₀M.1
      (hΨinv_cd.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
      h_id_inv.symm).unique (hasFDerivAt_id _)
  let Ls : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
    { toLinearMap := fderiv ℝ Ψ (toCoord hd 0 ξ)
      invFun := fderiv ℝ Ψ_inv y₀M.1
      left_inv := fun v ↦ DFunLike.congr_fun hL_left v
      right_inv := fun v ↦ DFunLike.congr_fun hL_right v
      continuous_toFun := (fderiv ℝ Ψ (toCoord hd 0 ξ)).continuous
      continuous_invFun := (fderiv ℝ Ψ_inv y₀M.1).continuous }
  have ha' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha
  have hφ_diff : DifferentiableAt ℝ (charFlowCoord hd U a) (toCoord hd s ξ) :=
    (charFlowCoord_contDiffAt hU ha' hs).differentiableAt one_ne_zero
  have hLs_a : Ls (a (toCoord hd 0 ξ)) = a (charFlow hd U a (s, ξ)) := by
    have hcurve : (fun r : ℝ ↦ Ψ (charFlow hd U a (r, ξ))) =ᶠ[𝓝 (0 : ℝ)]
        fun r ↦ charFlow hd U a (s + r, ξ) := by
      have h0U : {r : ℝ | (r, ξ) ∈ charDomain hd U a} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_charInterval hd hU ha ξ).mem_nhds (zero_mem_charInterval hd hU ha hx0U)
      have hflow_cont : ContinuousAt
          (fun r : ℝ ↦ TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
            (charOpenVec hU a) r x₀M) 0 :=
        (TauCeti.mdifferentiableAt_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM
          (TauCeti.mem_flowDomain_zero (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM x₀M)
          ).continuousAt
      have hs_xr : {r : ℝ | (s, TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) r x₀M) ∈
          TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a)} ∈
          𝓝 (0 : ℝ) :=
        (continuousAt_const.prodMk hflow_cont).preimage_mem_nhds
          (hflow_open.mem_nhds (by simpa [TauCeti.flowOf_zero] using hs_flow))
      filter_upwards [h0U, hs_xr] with r hr hsr
      have hrU := charFlow_mem hU ha hr
      have hr_flow := (mem_charDomain_iff_mem_flowDomain hU ha hx0U).mp hr
      have h_eq : (⟨charFlow hd U a (r, ξ), hrU⟩ : M) =
          TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) r x₀M :=
        Subtype.ext (charFlow_eq_flowOf_val hU ha r hx0U)
      obtain ⟨_, hadd_val⟩ :=
        TauCeti.flowOf_add (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM hr_flow hsr
      rw [show Ψ (charFlow hd U a (r, ξ)) = (TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) s ⟨charFlow hd U a (r, ξ), hrU⟩).1 from dite_eq_left hrU]
      rw [h_eq, hadd_val, add_comm, ← charFlow_eq_flowOf_val hU ha (s + r) hx0U]
    have hdL :
        HasDerivAt (fun r ↦ Ψ (charFlow hd U a (r, ξ))) (Ls (a (toCoord hd 0 ξ))) (0 : ℝ) := by
      have h0d : HasFDerivAt Ψ (fderiv ℝ Ψ (toCoord hd 0 ξ)) (charFlow hd U a (0, ξ)) := by
        rw [charFlow_zero]; exact (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt
      have hc := h0d.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_charFlow hU ha (zero_mem_charDomain hd hU ha hx0U))
      rw [charFlow_zero] at hc
      exact hc
    have hdR := (hasDerivAt_charFlow hU ha hs).scomp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add s) (add_zero s).symm
    rw [one_smul] at hdR
    exact (hdL.congr_of_eventuallyEq hcurve.symm).unique hdR
  have hderiv_e0 : fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)
      (toCoord hd 1 (0 : CoordinateSpace (d - 1))) = Ls (a (toCoord hd 0 ξ)) := by
    rw [hLs_a]
    have hline : (fun r : ℝ ↦
        charFlowCoord hd U a (toCoord hd s ξ + r • toCoord hd 1 (0 : CoordinateSpace (d - 1)))) =
        fun r ↦ charFlow hd U a (s + r, ξ) := by
      funext r
      rw [toCoord_add_smul_one_zero hd s r ξ, charFlowCoord_toCoord]
    have hlin : HasDerivAt
        (fun r : ℝ ↦ toCoord hd s ξ + r • toCoord hd 1 (0 : CoordinateSpace (d - 1)))
        (toCoord hd 1 (0 : CoordinateSpace (d - 1))) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (toCoord hd 1 (0 : CoordinateSpace (d - 1)))).const_add (toCoord hd s ξ)
    have hφ0 : HasFDerivAt (charFlowCoord hd U a)
        (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ))
        (toCoord hd s ξ + (0 : ℝ) • toCoord hd 1 (0 : CoordinateSpace (d - 1))) := by
      simpa using hφ_diff.hasFDerivAt
    have hd1 := hφ0.comp_hasDerivAt (0 : ℝ) hlin
    have hcomp : (charFlowCoord hd U a ∘
        fun r : ℝ ↦ toCoord hd s ξ + r • toCoord hd 1 (0 : CoordinateSpace (d - 1))) =
        fun r ↦ charFlow hd U a (s + r, ξ) := hline
    rw [hcomp] at hd1
    have hd2 := (hasDerivAt_charFlow hU ha hs).scomp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add s) (add_zero s).symm
    rw [one_smul] at hd2
    exact hd1.unique hd2
  have hderiv_tail : ∀ w : CoordinateSpace (d - 1),
      fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) (toCoord hd 0 w) = Ls (toCoord hd 0 w) := by
    intro w
    have hnear :
        (fun r : ℝ ↦ charFlowCoord hd U a (toCoord hd s ξ + r • toCoord hd 0 w)) =ᶠ[𝓝 (0 : ℝ)]
          fun r ↦ Ψ (toCoord hd 0 ξ + r • toCoord hd 0 w) := by
      have hU_r : {r : ℝ | toCoord hd 0 (ξ + r • w) ∈ U} ∈ 𝓝 (0 : ℝ) :=
        ((contDiff_toCoord hd (n := 1)).continuous.comp
          (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
          ).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx0U)
      have hdom_r : {r : ℝ | (s, ξ + r • w) ∈ charDomain hd U a} ∈ 𝓝 (0 : ℝ) :=
        (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
          ).continuousAt.preimage_mem_nhds
          ((isOpen_charDomain hd hU ha).mem_nhds (by simpa using hs))
      filter_upwards [hU_r, hdom_r] with r hrU _
      have hsum1 : toCoord hd s ξ + r • toCoord hd 0 w = toCoord hd s (ξ + r • w) := by
        simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, mul_zero, add_zero]
      have hsum2 : toCoord hd 0 ξ + r • toCoord hd 0 w = toCoord hd 0 (ξ + r • w) := by
        simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul, mul_zero, add_zero]
      rw [hsum1, hsum2, charFlowCoord_toCoord, charFlow_eq_flowOf_val hU ha s hrU]
      exact (show Ψ (toCoord hd 0 (ξ + r • w)) = _ from dite_eq_left hrU).symm
    have hlin1 : HasDerivAt (fun r : ℝ ↦ toCoord hd s ξ + r • toCoord hd 0 w)
        (toCoord hd 0 w) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toCoord hd 0 w)).const_add (toCoord hd s ξ)
    have hφ0 : HasFDerivAt (charFlowCoord hd U a)
        (fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ))
        (toCoord hd s ξ + (0 : ℝ) • toCoord hd 0 w) := by
      simpa using hφ_diff.hasFDerivAt
    have hd1 := hφ0.comp_hasDerivAt (0 : ℝ) hlin1
    have hlin2 : HasDerivAt (fun r : ℝ ↦ toCoord hd 0 ξ + r • toCoord hd 0 w)
        (toCoord hd 0 w) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toCoord hd 0 w)).const_add (toCoord hd 0 ξ)
    have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (toCoord hd 0 ξ))
        (toCoord hd 0 ξ + (0 : ℝ) • toCoord hd 0 w) := by
      simpa using (hΨ_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hd2 := hΨ0.comp_hasDerivAt (0 : ℝ) hlin2
    exact (hd1.congr_of_eventuallyEq hnear.symm).unique hd2
  have hzero_add : ∀ w₁ w₂ : CoordinateSpace (d - 1),
      toCoord hd 0 (w₁ + w₂) = toCoord hd 0 w₁ + toCoord hd 0 w₂ := fun w₁ w₂ ↦ by
    rw [toCoord_def, toCoord_def, toCoord_def, ← map_add, Prod.mk_add_mk, zero_add]
  have hzero_sub : ∀ w₁ w₂ : CoordinateSpace (d - 1),
      toCoord hd 0 (w₁ - w₂) = toCoord hd 0 w₁ - toCoord hd 0 w₂ := fun w₁ w₂ ↦ by
    rw [toCoord_def, toCoord_def, toCoord_def, ← map_sub, Prod.mk_sub_mk, sub_zero]
  have hzero_smul : ∀ (c : ℝ) (w : CoordinateSpace (d - 1)),
      toCoord hd 0 (c • w) = c • toCoord hd 0 w := fun c w ↦ by
    rw [toCoord_def, toCoord_def, ← map_smul, Prod.smul_mk, smul_zero]
  let a₁ : ℝ := firstCoord (a (toCoord hd 0 ξ))
  have ha₁ : a₁ ≠ 0 := (hinc.firstCoord_pos ξ).ne'
  let T₀_to : CoordinateSpace d →ₗ[ℝ] CoordinateSpace d :=
    { toFun := fun v ↦ firstCoord v • a (toCoord hd 0 ξ) + toCoord hd 0 (tailCoord v)
      map_add' := fun u v ↦ by
        have hf : firstCoord (u + v) = firstCoord u + firstCoord v := by
          simp [firstCoord_apply hd]
        have ht : tailCoord (u + v) = tailCoord u + tailCoord v := by
          ext i; simp [tailCoord_apply hd]
        rw [hf, ht, add_smul, hzero_add]
        abel
      map_smul' := fun c v ↦ by
        have hf : firstCoord (c • v) = c * firstCoord v := by
          simp [firstCoord_apply hd, smul_eq_mul]
        have ht : tailCoord (c • v) = c • tailCoord v := by
          ext i; simp [tailCoord_apply hd, smul_eq_mul]
        rw [hf, ht, RingHom.id_apply, mul_smul, hzero_smul, smul_add] }
  let T₀_inv : CoordinateSpace d →ₗ[ℝ] CoordinateSpace d :=
    { toFun := fun u ↦ (firstCoord u / a₁) • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
        toCoord hd 0 (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)))
      map_add' := fun u v ↦ by
        have hf : firstCoord (u + v) = firstCoord u + firstCoord v := by
          simp [firstCoord_apply hd]
        have ht : tailCoord (u + v) = tailCoord u + tailCoord v := by
          ext i; simp [tailCoord_apply hd]
        rw [hf, ht, add_div, add_smul, add_smul, hzero_sub, hzero_sub, hzero_sub,
          hzero_add, hzero_add]
        abel
      map_smul' := fun c u ↦ by
        have hf : firstCoord (c • u) = c * firstCoord u := by
          simp [firstCoord_apply hd, smul_eq_mul]
        have ht : tailCoord (c • u) = c • tailCoord u := by
          ext i; simp [tailCoord_apply hd, smul_eq_mul]
        rw [hf, ht, RingHom.id_apply, mul_div_assoc, mul_smul, mul_smul,
          hzero_sub, hzero_smul, hzero_smul, hzero_sub, smul_add, smul_sub] }
  let T₀ : CoordinateSpace d ≃L[ℝ] CoordinateSpace d :=
    { toLinearMap := T₀_to
      invFun := T₀_inv
      left_inv := fun v ↦ by
        dsimp [T₀_to, T₀_inv]
        have hf : firstCoord (firstCoord v • a (toCoord hd 0 ξ) + toCoord hd 0 (tailCoord v)) =
            firstCoord v * a₁ := by
          have h0 : (toCoord hd 0 (tailCoord v)) ⟨0, by omega⟩ = 0 := by
            rw [← firstCoord_apply hd, firstCoord_toCoord hd]
          simp [firstCoord_apply hd, a₁, h0]
        have ht : tailCoord (firstCoord v • a (toCoord hd 0 ξ) + toCoord hd 0 (tailCoord v)) =
            firstCoord v • tailCoord (a (toCoord hd 0 ξ)) + tailCoord v := by
          ext i
          have h1 : (toCoord hd 0 (tailCoord v)) ⟨i.1 + 1, by omega⟩ = tailCoord v i := by
            rw [← tailCoord_apply hd _ i, tailCoord_toCoord hd]
          simp [tailCoord_apply hd, h1]
        rw [hf, ht, mul_div_cancel_right₀ _ ha₁]
        simp only [add_sub_cancel_left]
        have hsplit : firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
            toCoord hd 0 (tailCoord v) = toCoord hd (firstCoord v) (tailCoord v) := by
          simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
            smul_eq_mul, mul_one, smul_zero, add_zero, zero_add]
        rw [hsplit, toCoord_firstCoord_tailCoord]
      right_inv := fun u ↦ by
        dsimp [T₀_to, T₀_inv]
        have hf : firstCoord ((firstCoord u / a₁) • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
            toCoord hd 0 (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)))) =
            firstCoord u / a₁ := by
          have h1 : firstCoord (toCoord hd 1 (0 : CoordinateSpace (d - 1))) = 1 :=
            firstCoord_toCoord hd _ _
          have h2 : firstCoord (toCoord hd 0 (tailCoord u -
              (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)))) = 0 :=
            firstCoord_toCoord hd _ _
          simp only [firstCoord_apply hd] at h1 h2 ⊢
          simp [h1, h2]
        have ht : tailCoord ((firstCoord u / a₁) • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
            toCoord hd 0 (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)))) =
            tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)) := by
          ext i
          have h1 : (toCoord hd 1 (0 : CoordinateSpace (d - 1))) ⟨i.1 + 1, by omega⟩ = 0 := by
            rw [← tailCoord_apply hd _ i, tailCoord_toCoord hd]; rfl
          have h2 : (toCoord hd 0 (tailCoord u -
              (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)))) ⟨i.1 + 1, by omega⟩ =
              (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ))) i := by
            rw [← tailCoord_apply hd _ i, tailCoord_toCoord hd]
          simp [tailCoord_apply hd, h1, h2]
        rw [hf, ht]
        have ha_split : a (toCoord hd 0 ξ) =
            a₁ • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
              toCoord hd 0 (tailCoord (a (toCoord hd 0 ξ))) := by
          have h := toCoord_firstCoord_tailCoord hd (a (toCoord hd 0 ξ))
          nth_rw 1 [← h]
          simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
            smul_eq_mul, mul_one, smul_zero, add_zero, zero_add, a₁]
        nth_rw 1 [ha_split]
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ha₁, add_assoc]
        have h1 : (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ)) +
            (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ))) = tailCoord u :=
          add_sub_cancel _ _
        have h2 : (firstCoord u / a₁) • toCoord hd 0 (tailCoord (a (toCoord hd 0 ξ))) +
            toCoord hd 0 (tailCoord u - (firstCoord u / a₁) • tailCoord (a (toCoord hd 0 ξ))) =
            toCoord hd 0 (tailCoord u) := by
          rw [← hzero_smul, ← hzero_add, h1]
        rw [h2]
        have h3 : firstCoord u • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
            toCoord hd 0 (tailCoord u) = toCoord hd (firstCoord u) (tailCoord u) := by
          simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
            smul_eq_mul, mul_one, smul_zero, add_zero, zero_add]
        rw [h3, toCoord_firstCoord_tailCoord]
      continuous_toFun := T₀_to.continuous_of_finiteDimensional
      continuous_invFun := T₀_inv.continuous_of_finiteDimensional }
  refine ⟨T₀.trans Ls, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v = firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
      toCoord hd 0 (tailCoord v) := by
    have h1 : firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
        toCoord hd 0 (tailCoord v) = toCoord hd (firstCoord v) (tailCoord v) := by
      simp only [toCoord_def, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        mul_one, smul_zero, add_zero, zero_add]
    rw [h1, toCoord_firstCoord_tailCoord]
  calc (T₀.trans Ls) v
      = Ls (firstCoord v • a (toCoord hd 0 ξ) + toCoord hd 0 (tailCoord v)) := rfl
    _ = firstCoord v • Ls (a (toCoord hd 0 ξ)) + Ls (toCoord hd 0 (tailCoord v)) := by
        rw [map_add, map_smul]
    _ = fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ)
          (firstCoord v • toCoord hd 1 (0 : CoordinateSpace (d - 1)) +
            toCoord hd 0 (tailCoord v)) := by
        rw [map_add, map_smul, hderiv_e0, hderiv_tail]
    _ = fderiv ℝ (charFlowCoord hd U a) (toCoord hd s ξ) v := congrArg _ hv.symm

/-- Under `HasIncomingBound` and `a ∈ C¹(U)`, the image `charFlow hd U a '' D` of any open set
`D ⊆ charDomain hd U a` is open in `CoordinateSpace d`. -/
theorem isOpen_image_charFlow_of_isOpen {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    IsOpen (charFlow hd U a '' D) := by
  let e := coordEquiv hd
  let E_D : Set (CoordinateSpace d) := e '' D
  have hE_open : IsOpen E_D := e.toHomeomorph.isOpenMap _ hD_open
  have himg : charFlow hd U a '' D = charFlowCoord hd U a '' E_D := by
    ext x
    simp only [E_D, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨e p, ⟨p, hp, rfl⟩, charFlowCoord_toCoord hd U a p.1 p.2⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (charFlowCoord_toCoord hd U a p.1 p.2).symm⟩
  have hcd : ContDiffOn ℝ 1 (charFlowCoord hd U a) E_D := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := hy
    have ha' : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha
    exact (charFlowCoord_contDiffAt hU ha' (hD_sub hp)).contDiffWithinAt
  have hmap := (mapsTo_image (charFlowCoord hd U a) E_D).interior_of_contDiffOn hcd le_rfl
    fun y hy ↦ by
      rw [hE_open.interior_eq] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      exact isInvertible_fderiv_charFlowCoord hU ha hinc (hD_sub hp)
  rw [hE_open.interior_eq] at hmap
  rw [himg, ← interior_eq_iff_isOpen]
  exact Subset.antisymm interior_subset fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ hmap hy

/-- `charFlow` restricted to an open `D ⊆ charDomain hd U a` as an `OpenPartialHomeomorph`,
with `C^{m+1}` inverse on `charFlow hd U a '' D` whenever `a ∈ C^{m+1}(U)`. -/
@[expose]
def charPartialHomeomorph {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    OpenPartialHomeomorph (ℝ × CoordinateSpace (d - 1)) (CoordinateSpace d) :=
  let pe := ((injOn_charFlow hU ha hinc).mono hD_sub).toPartialEquiv (charFlow hd U a) D
  have hc : ContinuousOn pe pe.source := by
    have hcd : ContDiffOn ℝ 1 (charFlow hd U a) D :=
      (contDiffOn_charFlow hd hU (m := 0) (by simpa using ha)).mono hD_sub
    exact hcd.continuousOn
  have ho : IsOpenMap (pe.source.domRestrict pe) := by
    intro W hW
    have hW_open : IsOpen (Subtype.val '' W) :=
      hD_open.isOpenEmbedding_subtypeVal.isOpenMap W hW
    have himg : pe.source.domRestrict pe '' W = charFlow hd U a '' (Subtype.val '' W) := by
      ext x
      simp only [mem_image, Subtype.exists, Set.domRestrict_apply]
      constructor
      · rintro ⟨p, hpD, hpW, rfl⟩; exact ⟨p, ⟨p, hpD, hpW, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨p, hpD, hpW, rfl⟩, rfl⟩; exact ⟨p, hpD, hpW, rfl⟩
    rw [himg]
    exact isOpen_image_charFlow_of_isOpen hU ha hinc hW_open (by
      rintro _ ⟨⟨p, hpD⟩, _, rfl⟩
      exact hD_sub hpD)
  OpenPartialHomeomorph.ofContinuousOpenRestrict pe hc ho hD_open

@[simp]
lemma charPartialHomeomorph_source {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    (charPartialHomeomorph hU ha hinc hD_open hD_sub).source = D := rfl

@[simp]
lemma charPartialHomeomorph_target {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    (charPartialHomeomorph hU ha hinc hD_open hD_sub).target = charFlow hd U a '' D := rfl

@[simp]
lemma charPartialHomeomorph_apply {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) (p : ℝ × CoordinateSpace (d - 1)) :
    charPartialHomeomorph hU ha hinc hD_open hD_sub p = charFlow hd U a p := rfl

lemma contDiffOn_charPartialHomeomorph_symm {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
    ContDiffOn ℝ (m + 1 : ℕ∞)
      (charPartialHomeomorph hU ha1 hinc hD_open hD_sub).symm (charFlow hd U a '' D) := by
  intro ha1
  let Φ_eph := charPartialHomeomorph hU ha1 hinc hD_open hD_sub
  have hΦ_cd : ContDiffOn ℝ ((m + 1 : ℕ∞) : ℕ∞ω) Φ_eph Φ_eph.source :=
    ((contDiffOn_charFlow hd hU ha).mono hD_sub).of_le le_rfl
  refine Φ_eph.contDiffOn_symm_of_isInvertible_fderiv hΦ_cd fun p hp ↦ ?_
  have heq : charFlow hd U a = charFlowCoord hd U a ∘ coordEquiv hd := by
    funext q; simp only [Function.comp_apply, charFlowCoord_def, splitCoord_def,
      ContinuousLinearEquiv.symm_apply_apply]
  have hdiff_c : DifferentiableAt ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2) :=
    (charFlowCoord_contDiffAt hU (m := 0) (by simpa using ha1)
      (hD_sub hp)).differentiableAt one_ne_zero
  have hf_eq : fderiv ℝ Φ_eph p =
      (fderiv ℝ (charFlowCoord hd U a) (toCoord hd p.1 p.2)).comp
        (coordEquiv hd : ℝ × CoordinateSpace (d - 1) →L[ℝ] CoordinateSpace d) := by
    change fderiv ℝ (charFlow hd U a) p = _
    rw [heq]
    exact (hdiff_c.hasFDerivAt.comp p (coordEquiv hd).hasFDerivAt).fderiv
  obtain ⟨e, he⟩ := isInvertible_fderiv_charFlowCoord hU ha1 hinc (hD_sub hp)
  refine ⟨(coordEquiv hd).trans e, ?_⟩
  rw [hf_eq, ← he]
  rfl

/-- **Flow diffeomorphism**: for any open set `D ⊆ charDomain hd U a` and `a ∈ C^{m+1}(U)`
(`m : ℕ∞`), `charFlow hd U a` restricts to a `C^{m+1}` diffeomorphism between `⟨D, hD_open⟩` and
`⟨charFlow hd U a '' D, ...⟩`. -/
def charDiffeo {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a) :
    Diffeomorph 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)) 𝓘(ℝ, CoordinateSpace d)
      (⟨D, hD_open⟩ : Opens (ℝ × CoordinateSpace (d - 1)))
      (⟨charFlow hd U a '' D, isOpen_image_charFlow_of_isOpen hU
        (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))) hinc hD_open hD_sub⟩ :
        Opens (CoordinateSpace d))
      (m + 1 : ℕ∞) where
  toEquiv :=
    { toFun := fun p ↦
        ⟨(charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub) p.1,
          (charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub).map_source p.2⟩
      invFun := fun x ↦
        ⟨(charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub).symm x.1,
          (charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub).map_target x.2⟩
      left_inv := fun p ↦ Subtype.ext
        ((charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub).left_inv p.2)
      right_inv := fun x ↦ Subtype.ext
        ((charPartialHomeomorph hU (ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1)))
            hinc hD_open hD_sub).right_inv x.2) }
  contMDiff_toFun := fun p ↦ by
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
    refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff
      (I := 𝓘(ℝ, ℝ × CoordinateSpace (d - 1))) (I' := 𝓘(ℝ, CoordinateSpace d))
      _ _ p).mp ?_
    exact (((contDiffOn_charFlow hd hU ha).contDiffAt
      ((isOpen_charDomain hd hU ha1).mem_nhds (hD_sub p.2))).contMDiffAt).comp p
      (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)))
        (U := (⟨D, hD_open⟩ : Opens _)) p)
  contMDiff_invFun := fun x ↦ by
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
    refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff
      (I := 𝓘(ℝ, CoordinateSpace d)) (I' := 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)))
      _ _ x).mp ?_
    have hsymm := contDiffOn_charPartialHomeomorph_symm hU ha hinc hD_open hD_sub
    exact ((hsymm.contDiffAt ((isOpen_image_charFlow_of_isOpen hU ha1 hinc hD_open hD_sub).mem_nhds
      x.2)).contMDiffAt).comp x
      (contMDiff_subtype_val (I := 𝓘(ℝ, CoordinateSpace d))
        (U := (⟨charFlow hd U a '' D, isOpen_image_charFlow_of_isOpen hU ha1 hinc hD_open hD_sub⟩ :
          Opens _)) x)

private def unitIntervalMeas : Measure (Icc (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap ((↑) : Icc (0 : ℝ) 1 → ℝ)

private instance instIsFiniteMeasureUnitIntervalMeas :
    IsFiniteMeasure unitIntervalMeas := by
  constructor
  rw [unitIntervalMeas, comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

private lemma contDiffOn_intervalIntegral_zero
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_star : ∀ p ∈ D, ∀ y ∈ Icc (0 : ℝ) 1, (y * p.1, p.2) ∈ D)
    {m : ℕ∞} {f : ℝ × CoordinateSpace (d - 1) → ℝ} (hf : ContDiffOn ℝ m f D) :
    ContDiffOn ℝ m (fun p : ℝ × CoordinateSpace (d - 1) ↦ ∫ t in (0 : ℝ)..p.1, f (t, p.2)) D := by
  let W : Set ((ℝ × CoordinateSpace (d - 1)) × ℝ) := {q | (q.2 * q.1.1, q.1.2) ∈ D}
  have hmap_cont : Continuous (fun q : (ℝ × CoordinateSpace (d - 1)) × ℝ ↦ (q.2 * q.1.1, q.1.2)) :=
    (continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)
  have hW_open : IsOpen W := hD_open.preimage hmap_cont
  have hF_cd : ContDiffOn ℝ m
      (fun q : (ℝ × CoordinateSpace (d - 1)) × ℝ ↦ f (q.2 * q.1.1, q.1.2)) W :=
    hf.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).contDiffOn fun _ h ↦ h
  have hI_cd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := unitIntervalMeas) (g := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
    continuous_subtype_val hW_open hF_cd (fun p hp y ↦ hD_star p hp y.1 y.2)
  refine (contDiffOn_fst.mul hI_cd).congr fun p hp ↦ ?_
  dsimp only
  have hcont_line : ContinuousOn (fun y : ℝ ↦ f (y * p.1, p.2)) (Icc 0 1) := fun y hy ↦
    (hf.continuousOn.continuousAt (hD_open.mem_nhds (hD_star p hp y hy))).comp_of_eq
      ((continuousAt_id.mul continuousAt_const).prodMk continuousAt_const) rfl |>.continuousWithinAt
  have hsub : ∫ y : Icc (0 : ℝ) 1, (1 : ℝ) • f (y.1 * p.1, p.2) ∂unitIntervalMeas =
      ∫ y in (0 : ℝ)..1, f (y * p.1, p.2) := by
    simp_rw [one_smul]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hmp : Measure.map ((↑) : Icc (0 : ℝ) 1 → ℝ) unitIntervalMeas =
        volume.restrict (Icc (0 : ℝ) 1) := map_comap_subtype_coe measurableSet_Icc volume
    rw [← hmp]
    exact (integral_map continuous_subtype_val.measurable.aemeasurable
      (by rw [hmp]; exact hcont_line.aestronglyMeasurable measurableSet_Icc)).symm
  rw [hsub]
  rcases eq_or_ne p.1 0 with h0 | hne
  · simp [h0]
  · have hmul := intervalIntegral.integral_comp_mul_right (fun t ↦ f (t, p.2)) hne
      (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [hmul, zero_mul, one_mul, smul_eq_mul, mul_inv_cancel_left₀ hne]

lemma contDiffOn_charIntFactor {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {a₀ : CoordinateSpace d → ℝ} (ha₀ : ContDiffOn ℝ m a₀ U) :
    ContDiffOn ℝ m (fun p : ℝ × CoordinateSpace (d - 1) ↦ charIntFactor hd U a a₀ p.1 p.2)
      (charDomain hd U a) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
  have hflow_cd := (contDiffOn_charFlow hd hU ha).of_le
    (WithTop.coe_mono (le_self_add : m ≤ m + 1))
  have hdiv_cd : ContDiffOn ℝ m (MeasureTheory.fderivDivergence a) U := by
    rw [MeasureTheory.fderivDivergence_def]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have haj : ContDiffOn ℝ (m + 1 : ℕ∞) (fun y : CoordinateSpace d ↦ a y j) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn ha
    exact ((haj.fderivWithin (hU.uniqueDiffOn) le_rfl).congr (fun y hy ↦ by
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hy)
        ((haj.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy))])).clm_apply
      contDiffOn_const
  have hsum_cd : ContDiffOn ℝ m (fun x ↦ MeasureTheory.fderivDivergence a x + a₀ x) U :=
    hdiv_cd.add ha₀
  have hcomp_cd : ContDiffOn ℝ m (fun p : ℝ × CoordinateSpace (d - 1) ↦
      MeasureTheory.fderivDivergence a (charFlow hd U a p) + a₀ (charFlow hd U a p))
      (charDomain hd U a) :=
    hsum_cd.comp hflow_cd (fun _ hp ↦ charFlow_mem hU ha1 hp)
  have hstar : ∀ p ∈ charDomain hd U a, ∀ y ∈ Icc (0 : ℝ) 1,
      (y * p.1, p.2) ∈ charDomain hd U a := by
    intro ⟨s, ξ⟩ hs y hy
    have h0I := zero_mem_charInterval hd hU ha1 (toCoord_zero_mem_of_mem_charDomain hs)
    have hord := ordConnected_charInterval hd hU ha1 ξ
    rcases le_total 0 s with hs0 | hs0
    · exact hord.out h0I hs ⟨mul_nonneg hy.1 hs0, mul_le_of_le_one_left hs0 hy.2⟩
    · exact hord.out hs h0I
        ⟨by nlinarith [hy.1, hy.2, hs0], mul_nonpos_of_nonneg_of_nonpos hy.1 hs0⟩
  exact contDiffOn_intervalIntegral_zero (isOpen_charDomain hd hU ha1) hstar hcomp_cd

lemma contDiffOn_charSolRep {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞}
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ m g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ m S U) (ha₀ : ContDiffOn ℝ m a₀ U) :
    ContDiffOn ℝ m (fun p : ℝ × CoordinateSpace (d - 1) ↦ charSolRep hd U a g S a₀ p.1 p.2)
      (charDomain hd U a) := by
  have ha1 : ContDiffOn ℝ 1 a U :=
    ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
  have hflow_cd := (contDiffOn_charFlow hd hU ha).of_le
    (WithTop.coe_mono (le_self_add : m ≤ m + 1))
  have hI_cd := contDiffOn_charIntFactor (hd := hd) hU ha ha₀
  have hint_cd : ContDiffOn ℝ m (fun p : ℝ × CoordinateSpace (d - 1) ↦
      S (charFlow hd U a p) * Real.exp (charIntFactor hd U a a₀ p.1 p.2)) (charDomain hd U a) :=
    (hS.comp hflow_cd fun _ hp ↦ charFlow_mem hU ha1 hp).mul hI_cd.exp
  have hstar : ∀ p ∈ charDomain hd U a, ∀ y ∈ Icc (0 : ℝ) 1,
      (y * p.1, p.2) ∈ charDomain hd U a := by
    intro ⟨s, ξ⟩ hs y hy
    have h0I := zero_mem_charInterval hd hU ha1 (toCoord_zero_mem_of_mem_charDomain hs)
    have hord := ordConnected_charInterval hd hU ha1 ξ
    rcases le_total 0 s with hs0 | hs0
    · exact hord.out h0I hs ⟨mul_nonneg hy.1 hs0, mul_le_of_le_one_left hs0 hy.2⟩
    · exact hord.out hs h0I
        ⟨by nlinarith [hy.1, hy.2, hs0], mul_nonpos_of_nonneg_of_nonpos hy.1 hs0⟩
  have hJ_cd := contDiffOn_intervalIntegral_zero (isOpen_charDomain hd hU ha1) hstar hint_cd
  exact ((hg.comp contDiff_snd).contDiffOn.add hJ_cd).mul hI_cd.neg.exp

/-- **Classical well-posedness and $C^m$ regularity**:
for `1 ≤ m`, `a ∈ C^{m+1}(U)` with `HasIncomingBound`, `g ∈ C^m(ℝ^{d-1})`, `a₀, S ∈ C^m(U)`, and any
open `D ⊆ charDomain hd U a` with order-connected slices containing `0`, the boundary value problem
`div(a u) + a₀ u = S` on `Φ(D)` with `u(0, ξ) = g(ξ)` has a unique $C^1$ solution, which is in
$C^m(\Phi(D))$ and is given explicitly by `charSolRep ∘ Φ⁻¹`. -/
theorem existsUnique_transport_sol_of_contDiffOn {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞} (hm : 1 ≤ m)
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ m g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ m S U) (ha₀ : ContDiffOn ℝ m a₀ U)
    {D : Set (ℝ × CoordinateSpace (d - 1))} (hD_open : IsOpen D)
    (hD_sub : D ⊆ charDomain hd U a)
    (hD_zero : ∀ p ∈ D, ((0 : ℝ), p.2) ∈ D)
    (hD_ord : ∀ ξ, {τ : ℝ | (τ, ξ) ∈ D}.OrdConnected) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
    let Φ_eph := charPartialHomeomorph hU ha1 hinc hD_open hD_sub
    let V := charFlow hd U a '' D
    let u₀ : CoordinateSpace d → ℝ :=
      fun x ↦ charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
    ContDiffOn ℝ m u₀ V ∧
      (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u₀ y • a y) x + a₀ x * u₀ x = S x) ∧
      (∀ ξ : CoordinateSpace (d - 1), ((0 : ℝ), ξ) ∈ D → u₀ (toCoord hd 0 ξ) = g ξ) ∧
      (∀ v : CoordinateSpace d → ℝ, (∀ x ∈ V, DifferentiableAt ℝ v x) →
        (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ v y • a y) x + a₀ x * v x = S x) →
        (∀ ξ : CoordinateSpace (d - 1), ((0 : ℝ), ξ) ∈ D → v (toCoord hd 0 ξ) = g ξ) →
        EqOn v u₀ V) := by
  intro ha1 Φ_eph V u₀
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc hD_open hD_sub
  have hsymm_cd : ContDiffOn ℝ m Φ_eph.symm V :=
    (contDiffOn_charPartialHomeomorph_symm hU ha hinc hD_open hD_sub).of_le
      (WithTop.coe_mono (le_self_add : m ≤ m + 1))
  have hu_cd : ContDiffOn ℝ m u₀ V :=
    (contDiffOn_charSolRep hU ha hg hS ha₀).comp hsymm_cd fun x hx ↦ hD_sub (Φ_eph.map_target hx)
  have hu_diff : ∀ x ∈ V, DifferentiableAt ℝ u₀ x := fun x hx ↦
    (hu_cd.contDiffAt (hV_open.mem_nhds hx)).differentiableAt
      (by exact_mod_cast (lt_of_lt_of_le one_pos hm).ne')
  have hpde : ∀ x ∈ V,
      MeasureTheory.fderivDivergence (fun y ↦ u₀ y • a y) x + a₀ x * u₀ x = S x := by
    rintro x ⟨⟨s, ξ⟩, hpD, rfl⟩
    have hs := hD_sub hpD
    have hV_nhds : {τ : ℝ | (τ, ξ) ∈ D} ∈ 𝓝 s :=
      (hD_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hpD
    have hev : (fun τ ↦ u₀ (charFlow hd U a (τ, ξ))) =ᶠ[𝓝 s]
        fun τ ↦ charSolRep hd U a g S a₀ τ ξ := by
      filter_upwards [hV_nhds] with τ hτD
      have hleft : Φ_eph.symm (charFlow hd U a (τ, ξ)) = (τ, ξ) := Φ_eph.left_inv hτD
      dsimp only [u₀]
      rw [hleft]
    have hx_mem : charFlow hd U a (s, ξ) ∈ V := ⟨(s, ξ), hpD, rfl⟩
    have hd1 := (hu_diff _ hx_mem).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_charFlow hU ha1 hs)
    have hd2 := hasDerivAt_charSolRep hU ha1 (g := g) hS.continuousOn ha₀.continuousOn hs
    have hderiv_eq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    have hu_val : u₀ (charFlow hd U a (s, ξ)) = charSolRep hd U a g S a₀ s ξ :=
      hev.eq_of_nhds
    have ha_at : DifferentiableAt ℝ a (charFlow hd U a (s, ξ)) :=
      (ha1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (charFlow_mem hU ha1 hs))
    rw [fderivDivergence_smul_at (hu_diff _ hx_mem) ha_at, hu_val]
    linarith
  have hbc : ∀ ξ : CoordinateSpace (d - 1), ((0 : ℝ), ξ) ∈ D → u₀ (toCoord hd 0 ξ) = g ξ := by
    intro ξ h0D
    have hleft : Φ_eph.symm (toCoord hd 0 ξ) = (0, ξ) := by
      rw [← charFlow_zero U a ξ]
      exact Φ_eph.left_inv h0D
    dsimp only [u₀]
    rw [hleft, charSolRep_zero]
  refine ⟨hu_cd, hpde, hbc, fun v hv_diff hv_pde hv_bc x hx ↦ ?_⟩
  rcases hx with ⟨⟨s, ξ⟩, hpD, rfl⟩
  have hleft : Φ_eph.symm (charFlow hd U a (s, ξ)) = (s, ξ) := Φ_eph.left_inv hpD
  dsimp only [u₀]
  rw [hleft]
  let F : ℝ → ℝ := fun τ ↦ v (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ)
  have h0D : ((0 : ℝ), ξ) ∈ D := hD_zero (s, ξ) hpD
  have hF_deriv : ∀ τ ∈ uIcc (0 : ℝ) s,
      HasDerivAt F (S (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ)) τ := by
    intro τ hτ
    have hτD : (τ, ξ) ∈ D := (hD_ord ξ).uIcc_subset h0D hpD hτ
    have hτI : (τ, ξ) ∈ charDomain hd U a := hD_sub hτD
    have hmem : charFlow hd U a (τ, ξ) ∈ V := ⟨(τ, ξ), hτD, rfl⟩
    have hv_at := hv_diff _ hmem
    have ha_at : DifferentiableAt ℝ a (charFlow hd U a (τ, ξ)) :=
      (ha1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (charFlow_mem hU ha1 hτI))
    have hmul := (hv_at.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_charFlow hU ha1 hτI)).mul
      (hasDerivAt_charIntFactor hU ha1 ha₀.continuousOn hτI).exp
    refine hmul.congr_deriv ?_
    have hpde_τ := hv_pde _ hmem
    rw [fderivDivergence_smul_at hv_at ha_at] at hpde_τ
    calc fderiv ℝ v (charFlow hd U a (τ, ξ)) (a (charFlow hd U a (τ, ξ))) *
            Real.exp (charIntFactor hd U a a₀ τ ξ) +
          v (charFlow hd U a (τ, ξ)) * (Real.exp (charIntFactor hd U a a₀ τ ξ) *
            (MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
              a₀ (charFlow hd U a (τ, ξ))))
        = (fderiv ℝ v (charFlow hd U a (τ, ξ)) (a (charFlow hd U a (τ, ξ))) +
            v (charFlow hd U a (τ, ξ)) * MeasureTheory.fderivDivergence a (charFlow hd U a (τ, ξ)) +
            a₀ (charFlow hd U a (τ, ξ)) * v (charFlow hd U a (τ, ξ))) *
          Real.exp (charIntFactor hd U a a₀ τ ξ) := by ring
      _ = S (charFlow hd U a (τ, ξ)) * Real.exp (charIntFactor hd U a a₀ τ ξ) := by rw [hpde_τ]
  have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (ContinuousOn.intervalIntegrable (ContinuousOn.mul
      (fun τ hτ ↦ ((hS.continuousOn.continuousAt (hU.mem_nhds
        (charFlow_mem hU ha1 (hD_sub ((hD_ord ξ).uIcc_subset h0D hpD hτ))))).comp_of_eq
        (hasDerivAt_charFlow hU ha1
          (hD_sub ((hD_ord ξ).uIcc_subset h0D hpD hτ))).continuousAt rfl).continuousWithinAt)
      (fun τ hτ ↦ (Real.continuous_exp.continuousAt.comp
        (hasDerivAt_charIntFactor hU ha1 ha₀.continuousOn
          (hD_sub ((hD_ord ξ).uIcc_subset h0D hpD hτ))).continuousAt).continuousWithinAt)))
  have hF0 : F 0 = g ξ := by simp [F, charFlow_zero, hv_bc ξ h0D]
  have hFs : F s = g ξ + ∫ t in (0 : ℝ)..s,
      S (charFlow hd U a (t, ξ)) * Real.exp (charIntFactor hd U a a₀ t ξ) := by
    linarith [hF_int, hF0]
  rw [charSolRep_def, ← hFs]
  dsimp only [F]
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Tube specialization of `existsUnique_transport_sol_of_contDiffOn` on
$\widetilde{U}_\ell = \Phi(\Omega_\ell)$ (`ℓ > 0`). -/
theorem existsUnique_transport_sol_omegaTube {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} {m : ℕ∞} (hm : 1 ≤ m)
    (ha : ContDiffOn ℝ (m + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ m g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ m S U) (ha₀ : ContDiffOn ℝ m a₀ U)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))
    let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    let V := charFlow hd U a '' omegaTube d ℓ
    let u₀ : CoordinateSpace d → ℝ :=
      fun x ↦ charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
    ContDiffOn ℝ m u₀ V ∧
      (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u₀ y • a y) x + a₀ x * u₀ x = S x) ∧
      (∀ ξ : CoordinateSpace (d - 1), u₀ (toCoord hd 0 ξ) = g ξ) ∧
      (∀ v : CoordinateSpace d → ℝ, (∀ x ∈ V, DifferentiableAt ℝ v x) →
        (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ v y • a y) x + a₀ x * v x = S x) →
        (∀ ξ : CoordinateSpace (d - 1), v (toCoord hd 0 ξ) = g ξ) →
        EqOn v u₀ V) := by
  intro ha1 Φ_eph V u₀
  have hord : ∀ ξ : CoordinateSpace (d - 1),
      ({τ : ℝ | (τ, ξ) ∈ omegaTube d ℓ}).OrdConnected := by
    intro ξ
    have hset : {τ : ℝ | (τ, ξ) ∈ omegaTube d ℓ} = Ioi (-ℓ) := by
      ext τ; simp [mem_omegaTube_iff]
    rw [hset]
    exact ordConnected_Ioi
  have hres := existsUnique_transport_sol_of_contDiffOn hU hm ha hinc hg hS ha₀
    (isOpen_omegaTube ℓ) hΩ (fun p _ ↦ by simp [hℓ]) hord
  refine ⟨hres.1, hres.2.1, fun ξ ↦ hres.2.2.1 ξ (by simp [hℓ]),
    fun v hv1 hv2 hv3 ↦ hres.2.2.2 v hv1 hv2 (fun ξ _ ↦ hv3 ξ)⟩

/-- **Proposition `prop_caract_domain`** (Section 2): for `m ∈ ℕ` with `1 ≤ m`,
`a ∈ C^{m+1}(U)`, `g ∈ C^m(ℝ^{d-1})`, and `a₀, S ∈ C^m(U)` under `HasIncomingBound` and
`omegaTube d ℓ ⊆ charDomain hd U a` (`ℓ > 0`),
(i) `charFlow` restricts to a $C^{m+1}$ diffeomorphism from $\Omega_\ell$ onto
$\widetilde{U}_\ell = \Phi(\Omega_\ell) \subseteq U$, and
(ii) the transport boundary-value problem $\mathrm{div}(a u) + a_0 u = S$ on $\widetilde{U}_\ell$
with $u(0, \xi) = g(\xi)$ has a unique $C^1$ solution, which belongs to $C^m(\widetilde{U}_\ell)$
and is given by `charSolRep ∘ Φ⁻¹`. -/
theorem prop_caract_domain {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {m : ℕ} (hm : 1 ≤ m) {a : CoordinateSpace d → CoordinateSpace d}
    (ha : ContDiffOn ℝ ((m : ℕ∞) + 1 : ℕ∞) a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} (hg : ContDiff ℝ m g)
    {S a₀ : CoordinateSpace d → ℝ} (hS : ContDiffOn ℝ m S U) (ha₀ : ContDiffOn ℝ m a₀ U)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a) :
    have ha1 : ContDiffOn ℝ 1 a U :=
      ha.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ (m : ℕ∞) + 1))
    let Φ_eph := charPartialHomeomorph hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
    let V := charFlow hd U a '' omegaTube d ℓ
    let u₀ : CoordinateSpace d → ℝ :=
      fun x ↦ charSolRep hd U a g S a₀ (Φ_eph.symm x).1 (Φ_eph.symm x).2
    (V ⊆ U ∧ ∃ Φ_d : Diffeomorph 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)) 𝓘(ℝ, CoordinateSpace d)
      (⟨omegaTube d ℓ, isOpen_omegaTube ℓ⟩ : Opens (ℝ × CoordinateSpace (d - 1)))
      (⟨V, isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ⟩ :
        Opens (CoordinateSpace d))
      ((m : ℕ∞) + 1 : ℕ∞), ∀ p, (Φ_d p).1 = charFlow hd U a p.1) ∧
    (ContDiffOn ℝ m u₀ V ∧
      (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ u₀ y • a y) x + a₀ x * u₀ x = S x) ∧
      (∀ ξ : CoordinateSpace (d - 1), u₀ (toCoord hd 0 ξ) = g ξ) ∧
      (∀ v : CoordinateSpace d → ℝ, (∀ x ∈ V, DifferentiableAt ℝ v x) →
        (∀ x ∈ V, MeasureTheory.fderivDivergence (fun y ↦ v y • a y) x + a₀ x * v x = S x) →
        (∀ ξ : CoordinateSpace (d - 1), v (toCoord hd 0 ξ) = g ξ) →
        EqOn v u₀ V)) := by
  intro ha1 Φ_eph V u₀
  have hm' : (1 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hm
  refine ⟨⟨?_, charDiffeo hU ha hinc (isOpen_omegaTube ℓ) hΩ, fun _ ↦ rfl⟩,
    existsUnique_transport_sol_omegaTube hU hm' ha hinc hg hS ha₀ hℓ hΩ⟩
  rintro _ ⟨p, hp, rfl⟩
  exact charFlow_mem hU ha1 (hΩ hp)

end DiffeomorphismAndWellPosedness

/-! ### 7. Completeness and Global Domain Properties (Appendix A) -/

section CompletenessAndGlobalDomain

variable {d : ℕ}

private lemma isCompact_preimage_subtypeVal {U K₀ : Set (CoordinateSpace d)} (hU : IsOpen U)
    (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ U) :
    IsCompact ((Subtype.val : (⟨U, hU⟩ : Opens (CoordinateSpace d)) → CoordinateSpace d) ⁻¹'
      K₀) := by
  have himg : Subtype.val '' ((Subtype.val : (⟨U, hU⟩ : Opens _) → _) ⁻¹' K₀) = K₀ := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨z, _, hzK, hzy⟩ ↦ hzy ▸ hzK, fun hy ↦ ⟨y, hsub hy, hy, rfl⟩⟩
  rw [← himg] at hK₀
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK₀

private lemma gronwall_ode_bound {U : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d}
    {P : NNReal} (hlip : LipschitzOnWith P a U) {γ : ℝ → CoordinateSpace d}
    {x₀ : CoordinateSpace d}
    {M₀ a₀ b₀ : ℝ} (h0_ab : (0 : ℝ) ∈ Icc a₀ b₀) (hγ0 : γ 0 = x₀)
    (hx₀ : x₀ ∈ U) (hax₀ : ‖a x₀‖ ≤ M₀)
    (hγ : ∀ t ∈ Icc a₀ b₀, γ t ∈ U ∧ HasDerivAt γ (a (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc a₀ b₀) :
    ‖γ t - x₀‖ ≤ gronwallBound 0 (P : ℝ) M₀ |t| := by
  rcases le_total 0 t with ht0 | ht0
  · have hf_cont : ContinuousOn (fun τ ↦ γ τ - x₀) (Icc 0 t) := fun τ hτ ↦
      ((hγ τ ⟨h0_ab.1.trans hτ.1, hτ.2.trans ht.2⟩).2.continuousAt.sub
        continuousAt_const).continuousWithinAt
    have hf_deriv : ∀ τ ∈ Ico 0 t,
        HasDerivWithinAt (fun τ ↦ γ τ - x₀) (a (γ τ)) (Ici τ) τ := fun τ hτ ↦
      ((hγ τ ⟨h0_ab.1.trans hτ.1, hτ.2.le.trans ht.2⟩).2.sub_const x₀).hasDerivWithinAt
    have hbound : ∀ τ ∈ Ico 0 t, ‖a (γ τ)‖ ≤ (P : ℝ) * ‖γ τ - x₀‖ + M₀ := by
      intro τ hτ
      have hτ_ab : τ ∈ Icc a₀ b₀ := ⟨h0_ab.1.trans hτ.1, hτ.2.le.trans ht.2⟩
      calc ‖a (γ τ)‖ = ‖(a (γ τ) - a x₀) + a x₀‖ := by simp
        _ ≤ ‖a (γ τ) - a x₀‖ + ‖a x₀‖ := norm_add_le _ _
        _ ≤ (P : ℝ) * ‖γ τ - x₀‖ + M₀ := by gcongr; exact hlip.norm_sub_le (hγ τ hτ_ab).1 hx₀
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hf_cont hf_deriv
      (by simp [hγ0]) hbound t ⟨ht0, le_rfl⟩
    simpa [abs_of_nonneg ht0] using hgr
  · have hf_cont : ContinuousOn (fun τ ↦ γ (-τ) - x₀) (Icc 0 (-t)) := fun τ hτ ↦
      (((hγ (-τ) ⟨ht.1.trans (by linarith [hτ.2]), (neg_nonpos.mpr hτ.1).trans h0_ab.2⟩
        ).2.continuousAt.comp (continuousAt_id.neg)).sub continuousAt_const).continuousWithinAt
    have hf_deriv : ∀ τ ∈ Ico 0 (-t),
        HasDerivWithinAt (fun τ ↦ γ (-τ) - x₀) (-a (γ (-τ))) (Ici τ) τ := by
      intro τ hτ
      have hτ_ab : -τ ∈ Icc a₀ b₀ :=
        ⟨ht.1.trans (by linarith [hτ.2]), (neg_nonpos.mpr hτ.1).trans h0_ab.2⟩
      have hc := ((hγ (-τ) hτ_ab).2.scomp τ (hasDerivAt_neg τ)).sub_const x₀
      exact (hc.congr_deriv (by simp)).hasDerivWithinAt
    have hbound : ∀ τ ∈ Ico 0 (-t), ‖-a (γ (-τ))‖ ≤ (P : ℝ) * ‖γ (-τ) - x₀‖ + M₀ := by
      intro τ hτ
      have hτ_ab : -τ ∈ Icc a₀ b₀ :=
        ⟨ht.1.trans (by linarith [hτ.2]), (neg_nonpos.mpr hτ.1).trans h0_ab.2⟩
      rw [norm_neg]
      calc ‖a (γ (-τ))‖ = ‖(a (γ (-τ)) - a x₀) + a x₀‖ := by simp
        _ ≤ ‖a (γ (-τ)) - a x₀‖ + ‖a x₀‖ := norm_add_le _ _
        _ ≤ (P : ℝ) * ‖γ (-τ) - x₀‖ + M₀ := by gcongr; exact hlip.norm_sub_le (hγ (-τ) hτ_ab).1 hx₀
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hf_cont hf_deriv
      (by simp [hγ0]) hbound (-t) ⟨neg_nonneg.mpr ht0, le_rfl⟩
    simpa [abs_of_nonpos ht0] using hgr

/-- Grönwall growth estimate for the maximal characteristic flow when `a` is globally `P`-Lipschitz
on `U` and satisfies `HasIncomingBound hd a α β`. -/
theorem gronwall_charFlow {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {P : NNReal} (hlip : LipschitzOnWith P a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {s : ℝ} {ξ : CoordinateSpace (d - 1)} (hs : (s, ξ) ∈ charDomain hd U a) :
    ‖charFlow hd U a (s, ξ) - toCoord hd 0 ξ‖ ≤ gronwallBound 0 (P : ℝ) β |s| := by
  have h0I := zero_mem_charInterval hd hU ha (toCoord_zero_mem_of_mem_charDomain hs)
  have hord := ordConnected_charInterval hd hU ha ξ
  have hu := hord.uIcc_subset h0I hs
  exact gronwall_ode_bound hlip ⟨min_le_left _ _, le_max_left _ _⟩ (charFlow_zero U a ξ)
    (toCoord_zero_mem_of_mem_charDomain hs) (hinc.norm_le ξ)
    (fun τ hτ ↦ ⟨charFlow_mem hU ha (hu hτ), hasDerivAt_charFlow hU ha (hu hτ)⟩)
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Forward completeness of characteristic curves (Proposition `prop_ex_flow` (i)): if
`closedUpperHalfSpace d ⊆ U`, `a ∈ C¹(U)` is globally Lipschitz on `U`, and `HasIncomingBound`,
then `T_max(ξ) = +∞`, i.e., `Ici 0 ⊆ charInterval hd U a ξ`. -/
theorem Ici_subset_charInterval {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    (hclosed : closedUpperHalfSpace d ⊆ U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {P : NNReal} (hlip : LipschitzOnWith P a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) (ξ : CoordinateSpace (d - 1)) :
    Ici (0 : ℝ) ⊆ charInterval hd U a ξ := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  have hx0 : toCoord hd 0 ξ ∈ U := hclosed (by simp [firstCoord_toCoord hd])
  let x₀M : M := ⟨toCoord hd 0 ξ, hx0⟩
  have heq_I : charInterval hd U a ξ =
      maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) x₀M := by
    ext t
    rw [mem_charInterval_iff, mem_charDomain_iff_mem_flowDomain hU ha hx0,
      TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
  rw [heq_I]
  have h0I := zero_mem_maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
    (M := M) (v := charOpenVec hU a) (x := x₀M) hvM.contMDiffAt
  have hup : ¬ BddAbove (maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := M) (charOpenVec hU a) x₀M) := by
    intro hbdd
    have hlub := isLUB_csSup ⟨0, h0I⟩ hbdd
    set b := sSup (maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := M) (charOpenVec hU a) x₀M)
    obtain ⟨a₀, ha₀, hb0, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    let R : ℝ := gronwallBound 0 (P : ℝ) β b
    let K₀ : Set (CoordinateSpace d) := closedBall (toCoord hd 0 ξ) R ∩ closedUpperHalfSpace d
    have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) :=
      isCompact_preimage_subtypeVal hU
        ((isCompact_closedBall _ R).inter_right (isClosed_closedUpperHalfSpace hd))
        (fun _ hy ↦ hclosed hy.2)
    obtain ⟨t, ht_Ioo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub hK_comp)).exists
    have ht_dom : (t, ξ) ∈ charDomain hd U a := by
      rw [mem_charDomain_iff_mem_flowDomain hU ha hx0,
        TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
      exact hsub ⟨ha₀.trans ht_Ioo.1, ht_Ioo.2⟩
    have h1 : 0 ≤ firstCoord (charFlow hd U a (t, ξ)) :=
      firstCoord_charFlow_nonneg_of_nonneg hU ha hinc ht_dom ht_Ioo.1.le
    have h2 : ‖charFlow hd U a (t, ξ) - toCoord hd 0 ξ‖ ≤ R :=
      (gronwall_charFlow hU ha hlip hinc ht_dom).trans
        (gronwallBound_mono le_rfl hinc.pos_beta.le P.coe_nonneg
          (by rw [abs_of_nonneg ht_Ioo.1.le]; exact ht_Ioo.2.le))
    have h_val : (maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) x₀M t : CoordinateSpace d) = charFlow hd U a (t, ξ) := by
      rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace d)) (M := M),
        ← charFlow_eq_flowOf_val hU ha t hx0]
    refine htK ⟨?_, ?_⟩
    · rw [h_val, mem_closedBall_iff_norm]; exact h2
    · rw [h_val]; exact h1
  intro t ht
  obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hup t
  exact ordConnected_maximalIntegralCurveInterval.out h0I hs ⟨ht, hts.le⟩

/-- Backward tube existence (Proposition `prop_ex_flow` (iii)): if `0 < L`,
`halfSpaceStrip d L ⊆ U`, `a ∈ C¹(U)` is globally `P`-Lipschitz on `U`, and
`HasIncomingBound hd a α β`, then there exists `ℓ > 0` such that
`omegaTube d ℓ ⊆ charDomain hd U a`. -/
theorem exists_omegaTube_subset_charDomain {hd : 2 ≤ d} {L : ℝ} (hL : 0 < L)
    {U : Set (CoordinateSpace d)} (hU : IsOpen U) (hUL : halfSpaceStrip d L ⊆ U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {P : NNReal} (hlip : LipschitzOnWith P a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) :
    ∃ ℓ > 0, omegaTube d ℓ ⊆ charDomain hd U a := by
  let P' : ℝ := max (P : ℝ) 1
  have hP' : 0 < P' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlip' : LipschitzOnWith (⟨P', hP'.le⟩ : NNReal) a U :=
    hlip.weaken (by exact_mod_cast (le_max_left (P : ℝ) 1))
  let ℓ : ℝ := Real.log (1 + L * P' / β) / P'
  have hlog_gt : 1 < 1 + L * P' / β := by
    have : 0 < L * P' / β := div_pos (mul_pos hL hP') hinc.pos_beta
    linarith
  have hℓ : 0 < ℓ := div_pos (Real.log_pos hlog_gt) hP'
  refine ⟨ℓ, hℓ, ?_⟩
  rintro ⟨s, ξ⟩ hs
  rw [mem_omegaTube_iff] at hs
  have hx0 : toCoord hd 0 ξ ∈ U := hUL (by simp [firstCoord_toCoord hd, hL])
  rcases le_total 0 s with hs0 | hs0
  · exact Ici_subset_charInterval hU
      (fun _ hx ↦ hUL (closedUpperHalfSpace_subset_halfSpaceStrip hL hx)) ha hlip hinc ξ hs0
  · let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
    let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
      (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
    have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
    let x₀M : M := ⟨toCoord hd 0 ξ, hx0⟩
    have h0I := zero_mem_maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := M) (v := charOpenVec hU a) (x := x₀M) hvM.contMDiffAt
    have heq_I : charInterval hd U a ξ =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
          (charOpenVec hU a) x₀M := by
      ext t
      rw [mem_charInterval_iff, mem_charDomain_iff_mem_flowDomain hU ha hx0,
        TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
    rw [← mem_charInterval_iff, heq_I]
    by_contra hs_not
    have hlow : BddBelow (maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
        (M := M) (charOpenVec hU a) x₀M) := by
      refine ⟨s, fun t ht ↦ ?_⟩
      by_contra hts
      exact hs_not (ordConnected_maximalIntegralCurveInterval.out ht h0I ⟨(not_le.mp hts).le, hs0⟩)
    have hglb := isGLB_csInf ⟨0, h0I⟩ hlow
    set a_min := sInf (maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := M) (charOpenVec hU a) x₀M)
    have ha_ge : s ≤ a_min := le_csInf ⟨0, h0I⟩ fun t ht ↦ by
      by_contra hts; exact hs_not (ordConnected_maximalIntegralCurveInterval.out ht h0I
        ⟨(not_le.mp hts).le, hs0⟩)
    have ha_lt_ℓ : -a_min < ℓ := by linarith
    have ha_nonpos : a_min ≤ 0 := csInf_le hlow h0I
    let R : ℝ := gronwallBound 0 P' β (-a_min)
    have hR_lt_L : R < L := by
      have hR_eq : R = (β / P') * (Real.exp (P' * (-a_min)) - 1) := by
        simp [R, gronwallBound_of_K_ne_0 hP'.ne']
      have hexp : Real.exp (P' * (-a_min)) < 1 + L * P' / β := by
        calc Real.exp (P' * (-a_min)) < Real.exp (P' * ℓ) :=
              Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ha_lt_ℓ hP')
          _ = 1 + L * P' / β := by
              rw [mul_div_cancel₀ _ hP'.ne', Real.exp_log (by linarith)]
      rw [hR_eq]
      calc (β / P') * (Real.exp (P' * (-a_min)) - 1)
          < (β / P') * (L * P' / β) := by
            gcongr
            · exact div_pos hinc.pos_beta hP'
            · linarith
        _ = L := by field_simp [hinc.pos_beta.ne', hP'.ne']
    obtain ⟨b, hb, ha0, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    let K₀ : Set (CoordinateSpace d) := closedBall (toCoord hd 0 ξ) R ∩ {y | -R ≤ firstCoord y}
    have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) :=
      isCompact_preimage_subtypeVal hU
        ((isCompact_closedBall _ R).inter_right
          (isClosed_le continuous_const (continuous_firstCoord hd)))
        (fun y hy ↦ hUL (by
          have hy2 : -R ≤ firstCoord y := hy.2
          rw [mem_halfSpaceStrip_iff]; linarith [hy2, hR_lt_L]))
    obtain ⟨t, ht_Ioo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hvM hglb hK_comp)).exists
    have ht_dom : (t, ξ) ∈ charDomain hd U a := by
      rw [mem_charDomain_iff_mem_flowDomain hU ha hx0,
        TauCeti.mem_flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
      exact hsub ⟨ht_Ioo.1, ht_Ioo.2.trans hb⟩
    have hnorm : ‖charFlow hd U a (t, ξ) - toCoord hd 0 ξ‖ ≤ R :=
      (gronwall_charFlow hU ha hlip' hinc ht_dom).trans
        (gronwallBound_mono le_rfl hinc.pos_beta.le hP'.le
          (by rw [abs_le]; constructor <;> linarith [ht_Ioo.1, ha_nonpos, ht_Ioo.2, ha0]))
    have hfc : -R ≤ firstCoord (charFlow hd U a (t, ξ)) := by
      have h1 : |firstCoord (charFlow hd U a (t, ξ))| ≤
          ‖charFlow hd U a (t, ξ) - toCoord hd 0 ξ‖ := by
        have := PiLp.norm_apply_le (charFlow hd U a (t, ξ) - toCoord hd 0 ξ) ⟨0, by omega⟩
        have hf0 : toCoord hd 0 ξ ⟨0, by omega⟩ = 0 := by
          simpa [firstCoord_apply hd] using firstCoord_toCoord hd 0 ξ
        simpa [firstCoord_apply hd, hf0, Real.norm_eq_abs] using this
      linarith [(abs_le.mp (h1.trans hnorm)).1]
    have h_val : (maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
        (charOpenVec hU a) x₀M t : CoordinateSpace d) = charFlow hd U a (t, ξ) := by
      rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace d)) (M := M),
        ← charFlow_eq_flowOf_val hU ha t hx0]
    refine htK ⟨?_, ?_⟩
    · rw [h_val, mem_closedBall_iff_norm]; exact hnorm
    · rw [h_val]; exact hfc

private lemma firstCoord_sub_ge_alpha_mul {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α : ℝ} (hpos : ∀ y ∈ U, α ≤ firstCoord (a y))
    {x₀ : CoordinateSpace d} (hx₀ : x₀ ∈ U) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hIcc : Icc t₁ t₂ ⊆ maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := (⟨U, hU⟩ : Opens _)) (charOpenVec hU a) ⟨x₀, hx₀⟩) :
    let γ := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := (⟨U, hU⟩ : Opens _))
      (charOpenVec hU a) ⟨x₀, hx₀⟩
    α * (t₂ - t₁) ≤
      firstCoord (γ t₂ : CoordinateSpace d) - firstCoord (γ t₁ : CoordinateSpace d) := by
  intro γ
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha : ContDiffOn ℝ 1 a U)
  have hopen := isOpen_maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
    (v := charOpenVec hU a) (x := ⟨x₀, hx₀⟩)
  have hderiv : ∀ r ∈ Icc t₁ t₂,
      HasDerivAt (fun u ↦ firstCoord (γ u : CoordinateSpace d) - α * u)
        (firstCoord (a (γ r : CoordinateSpace d)) - α) r := by
    intro r hr
    have hγr := hasDerivAt_val_of_isMIntegralCurveOn hU hopen
      (isMIntegralCurveOn_maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM)
      (hIcc hr)
    have hL₀ : HasDerivAt
        (fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)) (γ u : CoordinateSpace d))
        (firstCoord (a (γ r : CoordinateSpace d))) r := by
      rw [firstCoord_apply hd]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).hasFDerivAt.comp_hasDerivAt r
        hγr
    have hc' : HasDerivAt (fun u ↦ firstCoord (γ u : CoordinateSpace d))
        (firstCoord (a (γ r : CoordinateSpace d))) r :=
      hL₀.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ firstCoord_apply hd _)
    have hsub := hc'.fun_sub ((hasDerivAt_id' r).const_mul α)
    simpa only [mul_one] using hsub
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hderiv r (interior_subset hr)).deriv]
      exact sub_nonneg.mpr (hpos _ (γ r).2))
  have hle := hmono ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
  linarith

private lemma mem_image_omegaTube_of_hit_zero {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {ℓ : ℝ} {x : CoordinateSpace d} (hx : x ∈ U) {t₀ : ℝ} (ht₀_lt : t₀ < ℓ)
    (ht₀ : t₀ ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d))
      (M := (⟨U, hU⟩ : Opens _)) (charOpenVec hU a) ⟨x, hx⟩)
    (hzero : firstCoord ((maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d))
      (M := (⟨U, hU⟩ : Opens _)) (charOpenVec hU a) ⟨x, hx⟩ t₀ : CoordinateSpace d)) = 0) :
    x ∈ charFlow hd U a '' omegaTube d ℓ := by
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  let xM : M := ⟨x, hx⟩
  let γ := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) xM
  let ξ : CoordinateSpace (d - 1) := tailCoord (γ t₀ : CoordinateSpace d)
  have hγt₀ : toCoord hd 0 ξ = (γ t₀ : CoordinateSpace d) := by
    rw [← hzero, toCoord_firstCoord_tailCoord]
  have hx0U : toCoord hd 0 ξ ∈ U := by rw [hγt₀]; exact (γ t₀).2
  have ht₀_flow : (t₀, xM) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) :=
    TauCeti.mem_flowDomain.mpr ht₀
  have hflow_eq : TauCeti.flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
      (charOpenVec hU a) t₀ xM = ⟨toCoord hd 0 ξ, hx0U⟩ := by
    apply Subtype.ext; rw [TauCeti.flowOf_apply, ← hγt₀]
  have hneg_val := TauCeti.flowOf_neg_flowOf (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM ht₀_flow
  rw [hflow_eq] at hneg_val
  refine ⟨(-t₀, ξ), by simp [mem_omegaTube_iff, ht₀_lt], ?_⟩
  rw [charFlow_eq_flowOf_val hU ha (-t₀) hx0U]
  exact congrArg Subtype.val hneg_val

/-- Extended strip coverage (Proposition `prop_ex_flow` (iv)): under the hypotheses of
`exists_omegaTube_subset_charDomain` together with `∀ x ∈ U, α ≤ firstCoord (a x)`, there exist
`ℓ > 0` and `δ > 0` such that `omegaTube d ℓ ⊆ charDomain hd U a` and
`halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ`. -/
theorem exists_halfSpaceStrip_subset_image_charFlow {hd : 2 ≤ d} {L : ℝ} (hL : 0 < L)
    {U : Set (CoordinateSpace d)} (hU : IsOpen U) (hUL : halfSpaceStrip d L ⊆ U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {P : NNReal} (hlip : LipschitzOnWith P a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    (hpos : ∀ x ∈ U, α ≤ firstCoord (a x)) :
    ∃ ℓ > 0, ∃ δ > 0, omegaTube d ℓ ⊆ charDomain hd U a ∧
      halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ := by
  obtain ⟨ℓ, hℓ, hΩ⟩ := exists_omegaTube_subset_charDomain hL hU hUL ha hlip hinc
  let δ : ℝ := min (L / 2) (α * ℓ / 2)
  have hδ : 0 < δ := lt_min (half_pos hL) (half_pos (mul_pos hinc.pos_alpha hℓ))
  refine ⟨ℓ, hℓ, δ, hδ, hΩ, fun x hx ↦ ?_⟩
  rw [mem_halfSpaceStrip_iff] at hx
  have hδ_le_L : δ ≤ L / 2 := min_le_left _ _
  have hδ_le_αℓ : δ ≤ α * ℓ / 2 := min_le_right _ _
  have hxU : x ∈ U := hUL (by rw [mem_halfSpaceStrip_iff]; linarith)
  let M : Opens (CoordinateSpace d) := ⟨U, hU⟩
  let _ : IsManifold 𝓘(ℝ, CoordinateSpace d) 1 M :=
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace d) ω M).of_le le_top
  have hvM := contMDiff_charOpenVec hU (by exact_mod_cast ha)
  let xM : M := ⟨x, hxU⟩
  let γ := maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) (charOpenVec hU a) xM
  let Ix := maximalIntegralCurveInterval (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)
    (charOpenVec hU a) xM
  have h0I : (0 : ℝ) ∈ Ix := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hopen_I : IsOpen Ix := isOpen_maximalIntegralCurveInterval
  have hord_I : Ix.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have hγ_deriv : ∀ t ∈ Ix,
      HasDerivAt (fun r ↦ (γ r : CoordinateSpace d)) (a (γ t : CoordinateSpace d)) t :=
    fun t ht ↦ hasDerivAt_val_of_isMIntegralCurveOn hU hopen_I
      (isMIntegralCurveOn_maximalIntegralCurve (I := 𝓘(ℝ, CoordinateSpace d)) (M := M) hvM) ht
  have hγ0 : (γ 0 : CoordinateSpace d) = x := by
    dsimp only [γ]
    rw [← TauCeti.flowOf_apply (I := 𝓘(ℝ, CoordinateSpace d)) (M := M),
      TauCeti.flowOf_zero (I := 𝓘(ℝ, CoordinateSpace d)) (M := M)]
  rcases lt_trichotomy (firstCoord x) 0 with hx_neg | hx_zero | hx_pos
  · -- Negative first coordinate: flow forward from `x` to `{x₁ = 0}` on `[0, ℓ / 2]`.
    have hI_fwd : Icc 0 (ℓ / 2) ⊆ Ix := by
      intro t ht
      by_contra hnot
      have hup : BddAbove Ix := ⟨t, fun r hr ↦ by
        by_contra hrt; exact hnot (hord_I.out h0I hr ⟨ht.1, (not_le.mp hrt).le⟩)⟩
      have hlub := isLUB_csSup ⟨0, h0I⟩ hup
      set b := sSup Ix
      have hb_le : b ≤ ℓ / 2 := (csSup_le ⟨0, h0I⟩ fun r hr ↦ by
        by_contra hrt; exact hnot (hord_I.out h0I hr ⟨ht.1, (not_le.mp hrt).le⟩)).trans ht.2
      obtain ⟨a₀, ha₀, hb0, hsub⟩ :=
        exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
      let R : ℝ := gronwallBound 0 (P : ℝ) ‖a x‖ b
      let K₀ : Set (CoordinateSpace d) := closedBall x R ∩ {y | firstCoord x ≤ firstCoord y}
      have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) :=
        isCompact_preimage_subtypeVal hU
          ((isCompact_closedBall x R).inter_right
            (isClosed_le continuous_const (continuous_firstCoord hd)))
          (fun y hy ↦ hUL (by
            have hy2 : firstCoord x ≤ firstCoord y := hy.2
            rw [mem_halfSpaceStrip_iff]; linarith))
      obtain ⟨r, hr_Ioo, hrK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
        (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub hK_comp)).exists
      have h0r : Icc 0 r ⊆ Ix := fun u hu ↦ hsub ⟨ha₀.trans_le hu.1, hu.2.trans_lt hr_Ioo.2⟩
      have hfc := firstCoord_sub_ge_alpha_mul (hd := hd) hU ha hpos hxU hr_Ioo.1.le h0r
      dsimp only at hfc
      rw [hγ0] at hfc
      have h1 : firstCoord x ≤ firstCoord (γ r : CoordinateSpace d) := by
        nlinarith [hinc.pos_alpha, hr_Ioo.1]
      have h2 : ‖(γ r : CoordinateSpace d) - x‖ ≤ R := by
        calc ‖(γ r : CoordinateSpace d) - x‖
            ≤ gronwallBound 0 (P : ℝ) ‖a x‖ |r| :=
              gronwall_ode_bound hlip ⟨le_rfl, hr_Ioo.1.le⟩ hγ0 hxU le_rfl
                (fun u hu ↦ ⟨(γ u).2, hγ_deriv u (h0r hu)⟩) ⟨hr_Ioo.1.le, le_rfl⟩
          _ ≤ R := gronwallBound_mono le_rfl (norm_nonneg _) P.coe_nonneg
              (by rw [abs_of_nonneg hr_Ioo.1.le]; exact hr_Ioo.2.le)
      exact hrK ⟨by rwa [mem_closedBall_iff_norm], h1⟩
    have h_end_ge := firstCoord_sub_ge_alpha_mul (hd := hd) hU ha hpos hxU (half_pos hℓ).le hI_fwd
    dsimp only at h_end_ge
    rw [hγ0, sub_zero] at h_end_ge
    have h_end_pos : 0 ≤ firstCoord (γ (ℓ / 2) : CoordinateSpace d) := by linarith
    have hcont : ContinuousOn (fun r ↦ firstCoord (γ r : CoordinateSpace d)) (Icc 0 (ℓ / 2)) :=
      fun r hr ↦ ((continuous_firstCoord hd).continuousAt.comp
        (hγ_deriv r (hI_fwd hr)).continuousAt).continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (half_pos hℓ).le hcont
      ⟨by rw [hγ0]; exact hx_neg.le, h_end_pos⟩
    exact mem_image_omegaTube_of_hit_zero hU ha hxU (by linarith [ht₀_mem.2])
      (hI_fwd ht₀_mem) ht₀_zero
  · -- Zero first coordinate: `x = charFlow hd U a (0, tailCoord x)`.
    refine ⟨(0, tailCoord x), by simp [hℓ], ?_⟩
    rw [charFlow_zero]
    simpa [hx_zero] using toCoord_firstCoord_tailCoord hd x
  · -- Positive first coordinate: flow backward from `x` to hit `{x₁ = 0}` at some `τ₀ ≤ 0`.
    have hex_nonpos : ∃ τ₁ ∈ Ix, τ₁ ≤ 0 ∧ firstCoord (γ τ₁ : CoordinateSpace d) ≤ 0 := by
      by_contra hall
      push Not at hall
      have hlow : BddBelow Ix := by
        refine ⟨-(firstCoord x / α), fun τ hτ ↦ ?_⟩
        rcases le_total 0 τ with hτ0 | hτ0
        · linarith [div_nonneg hx_pos.le hinc.pos_alpha.le]
        · have hge := firstCoord_sub_ge_alpha_mul (hd := hd) hU ha hpos hxU hτ0
            (hord_I.out hτ h0I)
          dsimp only at hge
          rw [hγ0] at hge
          have hpos_τ := hall τ hτ hτ0
          have h1 : α * (-τ) < firstCoord x := by linarith
          have h2 : -τ < firstCoord x / α := (lt_div_iff₀ hinc.pos_alpha).mpr (by linarith)
          linarith
      have hglb := isGLB_csInf ⟨0, h0I⟩ hlow
      set a_min := sInf Ix
      have ha_nonpos : a_min ≤ 0 := csInf_le hlow h0I
      obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
      let R : ℝ := gronwallBound 0 (P : ℝ) ‖a x‖ (-a_min)
      let K₀ : Set (CoordinateSpace d) := closedBall x R ∩ closedUpperHalfSpace d
      have hK_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set M) :=
        isCompact_preimage_subtypeVal hU
          ((isCompact_closedBall x R).inter_right (isClosed_closedUpperHalfSpace hd))
          (fun _ hy ↦ hUL (closedUpperHalfSpace_subset_halfSpaceStrip hL hy.2))
      obtain ⟨r, hr_Ioo, hrK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
        (eventually_notMem_nhdsGT_maximalIntegralCurve hvM hglb hK_comp)).exists
      have hr0 : Icc r 0 ⊆ Ix := fun u hu ↦ hsub ⟨hr_Ioo.1.trans_le hu.1, hu.2.trans_lt hb⟩
      have hnorm : ‖(γ r : CoordinateSpace d) - x‖ ≤ R := by
        calc ‖(γ r : CoordinateSpace d) - x‖
            ≤ gronwallBound 0 (P : ℝ) ‖a x‖ |r| :=
              gronwall_ode_bound hlip ⟨hr_Ioo.2.le, le_rfl⟩ hγ0 hxU le_rfl
                (fun u hu ↦ ⟨(γ u).2, hγ_deriv u (hr0 hu)⟩) ⟨le_rfl, hr_Ioo.2.le⟩
          _ ≤ R := gronwallBound_mono le_rfl (norm_nonneg _) P.coe_nonneg
              (by rw [abs_of_nonpos hr_Ioo.2.le]; linarith [hr_Ioo.1])
      have hr_dom : r ∈ Ix := hsub ⟨hr_Ioo.1, hr_Ioo.2.trans hb⟩
      exact hrK ⟨by rwa [mem_closedBall_iff_norm], (hall r hr_dom hr_Ioo.2.le).le⟩
    obtain ⟨τ₁, hτ₁_I, hτ₁_le, hτ₁_fc⟩ := hex_nonpos
    have hIcc : Icc τ₁ 0 ⊆ Ix := hord_I.out hτ₁_I h0I
    have hcont : ContinuousOn (fun r ↦ firstCoord (γ r : CoordinateSpace d)) (Icc τ₁ 0) :=
      fun r hr ↦ ((continuous_firstCoord hd).continuousAt.comp
        (hγ_deriv r (hIcc hr)).continuousAt).continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc hτ₁_le hcont
      ⟨hτ₁_fc, by rw [hγ0]; exact hx_pos.le⟩
    exact mem_image_omegaTube_of_hit_zero hU ha hxU (ht₀_mem.2.trans_lt hℓ)
      (hIcc ht₀_mem) ht₀_zero

/-- **Proposition `prop_ex_flow`** (Section 2 & Appendix A): let `L > 0` and
`halfSpaceStrip d L ⊆ U` (`U` open), with `a ∈ C¹(U)` globally `P`-Lipschitz on `U` and satisfying
`HasIncomingBound hd a α β`. Then:
(i) for every `ξ ∈ ℝ^{d-1}`, the maximal characteristic interval `charInterval hd U a ξ` is open,
order-connected, contains `[0, +∞)` and some `t₁ < 0` (`T_min(ξ) < 0` and `T_max(ξ) = +∞`),
`s ↦ charFlow hd U a (s, ξ)` solves `x' = a(x)`, `x(0) = (0, ξ)` uniquely on open intervals around
`0`, and `charFlow ∈ C¹(Ω)`;
(ii) distinct characteristics (`ξ ≠ η`) do not intersect;
(iii) there exists `ℓ > 0` such that `omegaTube d ℓ ⊆ charDomain hd U a` and `charFlow` restricts
to a $C^1$ diffeomorphism onto its open image `Φ(Ω_ℓ) ⊆ U` (Assumption `assump_flow` (i));
(iv) if moreover `∀ x ∈ U, α ≤ firstCoord (a x)`, there exist `ℓ > 0` and `δ > 0` satisfying both
parts (i) and (ii) of Assumption `assump_flow` (`halfSpaceStrip d δ ⊆ Φ(Ω_ℓ) ⊆ U`). -/
theorem prop_ex_flow {hd : 2 ≤ d} {L : ℝ} (hL : 0 < L)
    {U : Set (CoordinateSpace d)} (hU : IsOpen U) (hUL : halfSpaceStrip d L ⊆ U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {P : NNReal} (hlip : LipschitzOnWith P a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) :
    ((∀ ξ : CoordinateSpace (d - 1),
        IsOpen (charInterval hd U a ξ) ∧
        (charInterval hd U a ξ).OrdConnected ∧
        (∃ t₁ < 0, t₁ ∈ charInterval hd U a ξ) ∧
        Ici (0 : ℝ) ⊆ charInterval hd U a ξ ∧
        ContDiffOn ℝ 1 (fun s ↦ charFlow hd U a (s, ξ)) (charInterval hd U a ξ) ∧
        charFlow hd U a (0, ξ) = toCoord hd 0 ξ ∧
        (∀ s ∈ charInterval hd U a ξ,
          charFlow hd U a (s, ξ) ∈ U ∧
          HasDerivAt (fun τ ↦ charFlow hd U a (τ, ξ)) (a (charFlow hd U a (s, ξ))) s)) ∧
      ContDiffOn ℝ 1 (charFlow hd U a) (charDomain hd U a)) ∧
    (∀ ⦃ξ η : CoordinateSpace (d - 1)⦄, ξ ≠ η →
      ∀ s ∈ charInterval hd U a ξ, ∀ t ∈ charInterval hd U a η,
        charFlow hd U a (s, ξ) ≠ charFlow hd U a (t, η)) ∧
    (∃ ℓ > 0, ∃ hΩ : omegaTube d ℓ ⊆ charDomain hd U a,
      charFlow hd U a '' omegaTube d ℓ ⊆ U ∧
      ∃ Φ_d : Diffeomorph 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)) 𝓘(ℝ, CoordinateSpace d)
        (⟨omegaTube d ℓ, isOpen_omegaTube ℓ⟩ : Opens (ℝ × CoordinateSpace (d - 1)))
        (⟨charFlow hd U a '' omegaTube d ℓ,
          isOpen_image_charFlow_of_isOpen hU ha hinc (isOpen_omegaTube ℓ) hΩ⟩ :
          Opens (CoordinateSpace d))
        1, ∀ p, (Φ_d p).1 = charFlow hd U a p.1) ∧
    ((∀ x ∈ U, α ≤ firstCoord (a x)) →
      ∃ ℓ > 0, ∃ δ > 0, ∃ hΩ : omegaTube d ℓ ⊆ charDomain hd U a,
        halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ ∧
        charFlow hd U a '' omegaTube d ℓ ⊆ U ∧
        ∃ Φ_d : Diffeomorph 𝓘(ℝ, ℝ × CoordinateSpace (d - 1)) 𝓘(ℝ, CoordinateSpace d)
          (⟨omegaTube d ℓ, isOpen_omegaTube ℓ⟩ : Opens (ℝ × CoordinateSpace (d - 1)))
          (⟨charFlow hd U a '' omegaTube d ℓ,
            isOpen_image_charFlow_of_isOpen hU ha hinc (isOpen_omegaTube ℓ) hΩ⟩ :
            Opens (CoordinateSpace d))
          1, ∀ p, (Φ_d p).1 = charFlow hd U a p.1) := by
  have ha0 : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U := by simpa using ha
  have hflow_cd : ContDiffOn ℝ 1 (charFlow hd U a) (charDomain hd U a) := by
    simpa using contDiffOn_charFlow hd hU ha0
  have hclosed : closedUpperHalfSpace d ⊆ U :=
    fun _ hx ↦ hUL (closedUpperHalfSpace_subset_halfSpaceStrip hL hx)
  refine ⟨⟨fun ξ ↦ ?_, hflow_cd⟩, ?_, ?_, ?_⟩
  · have hopen := isOpen_charInterval hd hU ha ξ
    have h0 : (0 : ℝ) ∈ charInterval hd U a ξ :=
      zero_mem_charInterval hd hU ha (hUL (by simp [firstCoord_toCoord hd, hL]))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have ht₁ : -(ε / 2) ∈ charInterval hd U a ξ :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
                exact half_lt_self hε)
    exact ⟨hopen, ordConnected_charInterval hd hU ha ξ,
      ⟨-(ε / 2), neg_neg_of_pos (half_pos hε), ht₁⟩,
      Ici_subset_charInterval hU hclosed ha hlip hinc ξ,
      hflow_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs ↦ hs),
      charFlow_zero U a ξ,
      fun s hs ↦ ⟨charFlow_mem hU ha hs, hasDerivAt_charFlow hU ha hs⟩⟩
  · intro ξ η hne s hs t ht heq
    have hinj := injOn_charFlow hU ha hinc hs ht heq
    exact hne (congrArg Prod.snd hinj)
  · obtain ⟨ℓ, hℓ, hΩ⟩ := exists_omegaTube_subset_charDomain hL hU hUL ha hlip hinc
    let e := charDiffeo hU ha0 hinc (isOpen_omegaTube ℓ) hΩ
    refine ⟨ℓ, hℓ, hΩ, ?_, ⟨⟨e.toEquiv, by simpa using e.contMDiff_toFun,
      by simpa using e.contMDiff_invFun⟩, fun _ ↦ rfl⟩⟩
    rintro _ ⟨p, hp, rfl⟩
    exact charFlow_mem hU ha (hΩ hp)
  · intro hpos
    obtain ⟨ℓ, hℓ, δ, hδ, hΩ, hstrip⟩ :=
      exists_halfSpaceStrip_subset_image_charFlow hL hU hUL ha hlip hinc hpos
    let e := charDiffeo hU ha0 hinc (isOpen_omegaTube ℓ) hΩ
    refine ⟨ℓ, hℓ, δ, hδ, hΩ, hstrip, ?_, ⟨⟨e.toEquiv, by simpa using e.contMDiff_toFun,
      by simpa using e.contMDiff_invFun⟩, fun _ ↦ rfl⟩⟩
    rintro _ ⟨p, hp, rfl⟩
    exact charFlow_mem hU ha (hΩ hp)

end CompletenessAndGlobalDomain

end Papers.arxiv_2511_08774
