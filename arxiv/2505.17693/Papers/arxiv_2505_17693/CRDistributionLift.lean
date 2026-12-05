module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.SmoothZariskiTangent
public import PaperLib.Topology.Grassmannian.SubspaceBundle
public import Papers.arxiv_2505_17693.ComplexGrassmannianCore
public import Papers.arxiv_2505_17693.CountableRegularity
public import TauCeti.Topology.VectorBundle.Complexification

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# Canonical $(1,0)$-Lift of CR Distributions to Complexified Tangent Bundles

This module formalizes the canonical $(1,0)$-bridge relating ambient complex CR distributions
`𝒟 : M → Submodule ℂ V` on smoothly embedded real submanifolds `M ⊆ V` of finite-dimensional
complex normed spaces `V` to complex tangent distributions on the complexified tangent bundle
`ℂ TM`, from Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer, *The Levi $q$-core and
Property ($P_q$)* (`arXiv:2505.17693`).

## Main declarations

- `Papers.arxiv_2505_17693.subtypeTangentPushforward`: ambient `ℝ`-linear pushforward
  `T_x M →L[ℝ] V` induced by `Subtype.val : M → V`.
- `Papers.arxiv_2505_17693.liftCRDistribution`,
  `Papers.arxiv_2505_17693.liftCRDistributionEquiv`: canonical $(1,0)$-lift of `𝒟` into
  `ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x` and fiberwise `ℂ`-linear equivalence with `𝒟 x`.
- `Papers.arxiv_2505_17693.isClosed_totalSpace_liftCRDistribution`,
  `Papers.arxiv_2505_17693.mem_manifoldComplexZariskiTangent_of_mem_liftCRDistribution_iff`:
  closedness preservation and smooth Zariski tangent compatibility for `liftCRDistribution`.
- `Papers.arxiv_2505_17693.manifoldComplexSupportLevel_liftCRDistribution`,
  `Papers.arxiv_2505_17693.support_manifoldComplexGrassmannianQCore_liftCRDistribution`,
  `Papers.arxiv_2505_17693.manifoldComplexGrassmannianQCore_liftCRDistribution_eq_empty_iff`,
  `Papers.arxiv_2505_17693.isCountablyQRegular_liftCRDistribution_iff_complexQCore_eq_empty`:
  transfinite support-level preservation, Grassmannian $q$-core emptiness equivalence, and
  countable $q$-regularity criterion on embedded real submanifolds `M ⊆ V`.

## Source correspondence

- `q_core.tex`, Remark 2.7 (complexified tangent-bundle remark)
  and Section 3 ("Connection to Zaitsev's generalized stratifications"), Definition 3.1,
  and Theorem 3.2 (bridging embedded CR distributions `𝒟 ⊆ H M` to `ℂ TM`).
-/

public section

open Bundle Filter Function Module PaperLib Set Topology
open scoped ContDiff Manifold TauCeti.Complexification TensorProduct Topology

noncomputable section

namespace Papers.arxiv_2505_17693

local notation "ℂTBundle[" E ", " M ", " I "]" =>
  TotalSpace (TauCeti.Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x)

section LiftCRDistribution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma complex_re_im_smul {c : ℂ} {w : V} :
    c.re • w + c.im • (Complex.I • w) = c • w := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]

/-- Ambient `ℝ`-linear tangent pushforward `T_x M →L[ℝ] V` induced by `Subtype.val : M → V`. -/
@[expose] def subtypeTangentPushforward (m : ℕ) {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (x : M) : TangentSpace 𝓘(ℝ, Fin m → ℝ) x →L[ℝ] V :=
  mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) x

/-- Defining formula for `subtypeTangentPushforward`. -/
theorem subtypeTangentPushforward_apply (m : ℕ) {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (x : M) (u : TangentSpace 𝓘(ℝ, Fin m → ℝ) x) : subtypeTangentPushforward m x u =
      mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) x u := rfl

/-- Canonical $(1,0)$-lift of a complex distribution `𝒟 : M → Submodule ℂ V` on a submanifold
`M : Set V` into the complexified tangent bundle `ℂ TM`, consisting of vectors `z ∈ ℂ ⊗[ℝ] T_x M`
such that `dx(im z) = -I • dx(re z)` and `dx(re z) ∈ 𝒟 x`. -/
@[expose] def liftCRDistribution (m : ℕ) {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (𝒟 : M → Submodule ℂ V) (x : M) :
    Submodule ℂ (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x) where
  carrier := {z |
    subtypeTangentPushforward m x (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) =
      -(Complex.I • subtypeTangentPushforward m x
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z)) ∧
    subtypeTangentPushforward m x (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈ 𝒟 x}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {z₁ z₂} hz₁ hz₂ := ⟨by
    change subtypeTangentPushforward m x (TauCeti.imaginaryPart _ (z₁ + z₂)) =
      -(Complex.I • subtypeTangentPushforward m x (TauCeti.realPart _ (z₁ + z₂)))
    rw [map_add, map_add, map_add, map_add, hz₁.1, hz₂.1, smul_add]; abel, by
    change subtypeTangentPushforward m x (TauCeti.realPart _ (z₁ + z₂)) ∈ 𝒟 x
    rw [map_add, map_add]; exact (𝒟 x).add_mem hz₁.2 hz₂.2⟩
  smul_mem' c {z} hz := by
    let dx := subtypeTangentPushforward m x
    set w : V := dx (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z)
    have hre_c : dx (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) (c • z)) = c • w := by
      rw [TauCeti.realPart_smul, map_sub, map_smul, map_smul, hz.1, smul_neg, sub_neg_eq_add]
      exact complex_re_im_smul
    refine ⟨?_, ?_⟩
    · change dx (TauCeti.imaginaryPart _ (c • z)) = -(Complex.I • dx (TauCeti.realPart _ (c • z)))
      rw [hre_c, TauCeti.imaginaryPart_smul, map_add, map_smul, map_smul, hz.1, smul_neg]
      have hIw : Complex.I • (c • w) = c.re • (Complex.I • w) - c.im • w := by
        rw [← complex_re_im_smul (c := c) (w := w), smul_add, smul_comm Complex.I c.re w,
          smul_comm Complex.I c.im (Complex.I • w), ← mul_smul, Complex.I_mul_I, neg_one_smul,
          smul_neg, sub_eq_add_neg]
      rw [hIw]; abel
    · change dx (TauCeti.realPart _ (c • z)) ∈ 𝒟 x; rw [hre_c]; exact (𝒟 x).smul_mem c hz.2

/-- Defining formula for `liftCRDistribution`. -/
theorem liftCRDistribution_def (m : ℕ) {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (𝒟 : M → Submodule ℂ V) (x : M) :
    (liftCRDistribution m 𝒟 x : Set (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x)) =
      {z | subtypeTangentPushforward m x (TauCeti.imaginaryPart
          (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) = -(Complex.I • subtypeTangentPushforward m x
          (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z)) ∧
        subtypeTangentPushforward m x (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈
          𝒟 x} := rfl

@[simp, grind =]
theorem mem_liftCRDistribution_iff {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    {𝒟 : M → Submodule ℂ V} {x : M} {z : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x} :
    z ∈ liftCRDistribution m 𝒟 x ↔
      subtypeTangentPushforward m x (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) =
        -(Complex.I • subtypeTangentPushforward m x
          (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z)) ∧
      subtypeTangentPushforward m x (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈
        𝒟 x := Iff.rfl

private lemma exists_smooth_local_retraction_of_smoothEmbedding
    {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V)) (x : M) :
    ∃ (U_V : Set V) (ρ : V → M), IsOpen U_V ∧ x.1 ∈ U_V ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ∞ ρ U_V ∧ ∀ y : M, y.1 ∈ U_V → ρ y.1 = y := by
  let him := hemb.isImmersion.isImmersionAt x
  obtain ⟨W_dom, hW_dom_open, hW_dom_pre⟩ := isOpen_induced_iff.mp him.domChart.open_source
  let proj₁ : V →L[ℝ] (Fin m → ℝ) := (ContinuousLinearMap.fst ℝ (Fin m → ℝ) him.complement).comp
    him.equiv.symm.toContinuousLinearMap
  let π₁ : V → (Fin m → ℝ) := fun z ↦ proj₁ (him.codChart z)
  have hπ₁_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ∞ π₁ him.codChart.source :=
    proj₁.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas him.codChart_mem_maximalAtlas)
  have hπ₁_on_dom : ∀ y ∈ him.domChart.source, π₁ y.1 = him.domChart y := fun y hy ↦ by
    have hw := him.writtenInCharts (by simpa using him.domChart.map_source hy)
    have hcod_y : him.codChart y.1 = him.equiv (him.domChart y, 0) :=
      (congrArg (fun q : M ↦ him.codChart q.1) (him.domChart.left_inv hy)).symm.trans hw
    dsimp only [π₁, proj₁]; rw [hcod_y, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, him.equiv.symm_apply_apply]; rfl
  let U_V : Set V := (him.codChart.source ∩ π₁ ⁻¹' him.domChart.target) ∩ W_dom
  have hx_dom : x ∈ him.domChart.source := him.mem_domChart_source
  have hx_tgt : π₁ x.1 ∈ him.domChart.target :=
    hπ₁_on_dom x hx_dom ▸ him.domChart.map_source hx_dom
  refine ⟨U_V, fun z ↦ him.domChart.symm (π₁ z), (hπ₁_smooth.continuousOn.isOpen_inter_preimage
    him.codChart.open_source him.domChart.open_target).inter hW_dom_open,
    ⟨⟨him.mem_codChart_source, hx_tgt⟩, (hW_dom_pre.symm ▸ hx_dom : x ∈ Subtype.val ⁻¹' W_dom)⟩,
    (contMDiffOn_symm_of_mem_maximalAtlas him.domChart_mem_maximalAtlas).comp
      (hπ₁_smooth.mono fun _ hz ↦ hz.1.1) (fun _ hz ↦ hz.1.2), fun y hyU ↦ ?_⟩
  have hy_dom : y ∈ him.domChart.source := hW_dom_pre ▸ hyU.2
  dsimp only; rw [hπ₁_on_dom y hy_dom, him.domChart.left_inv hy_dom]

private lemma submanifoldTangent_le_range_mfderiv_subtypeVal
    {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V)) (x : M) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M x.1 ≤
      LinearMap.range (subtypeTangentPushforward m x).toLinearMap := by
  have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  obtain ⟨U_V, ρ, hU_V_open, hxU_V, hρ_smooth, hρ_id⟩ :=
    exists_smooth_local_retraction_of_smoothEmbedding hemb x
  let g : V → V := fun z ↦ z - (ρ z).1
  have hg_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ g U_V :=
    contMDiffOn_id.sub (hemb.contMDiff.comp_contMDiffOn hρ_smooth)
  have hg_zero : ∀ z ∈ M ∩ U_V, g z = 0 := fun z ⟨hzM, hzU⟩ ↦ by
    dsimp only [g]; rw [congrArg Subtype.val (hρ_id ⟨z, hzM⟩ hzU), sub_self]
  have hle_ker := submanifoldTangentSubspace_le_ker_mfderiv_of_vanish 𝓘(ℝ, V)
    (by simp : (1 : ℕ∞ω) ≤ ∞) hU_V_open hg_smooth hg_zero hxU_V
  rw [Manifold.submanifoldTangentSubspace_inter_isOpen hU_V_open hxU_V] at hle_ker
  intro v hv
  have hρ_md : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1) :=
    ((hρ_smooth.contMDiffAt (hU_V_open.mem_nhds hxU_V)).mdifferentiableAt hne_top).hasMFDerivAt
  have hval_md : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) (ρ x.1)
      (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) (ρ x.1)) :=
    ((hemb.contMDiff.mdifferentiable hne_top) (ρ x.1)).hasMFDerivAt
  let Lρ : V →L[ℝ] V :=
    (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) (ρ x.1)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1)
  have hcomp_fd : HasFDerivAt (Subtype.val ∘ ρ) Lρ x.1 :=
    hasMFDerivAt_iff_hasFDerivAt.mp (HasMFDerivAt.comp x.1 hval_md hρ_md)
  have hg_fd : fderiv ℝ g x.1 = ContinuousLinearMap.id ℝ V - Lρ :=
    ((hasFDerivAt_id x.1).sub hcomp_fd).fderiv
  let vV : V := v
  have hgv : fderiv ℝ g x.1 vV = 0 := by
    have h := hle_ker hv
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g x.1 vV = 0 at h
    rwa [mfderiv_eq_fderiv] at h
  have h0 := DFunLike.congr_fun hg_fd vV
  rw [hgv, sub_apply, ContinuousLinearMap.id_apply] at h0
  have hLρv : Lρ vV =
      subtypeTangentPushforward m x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1 v) := by
    change mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) Subtype.val (ρ x.1)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1 v) = _
    rw [hρ_id x hxU_V]; rfl
  exact ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin m → ℝ) ρ x.1 v,
    hLρv.symm.trans (sub_eq_zero.mp h0.symm).symm⟩

private lemma mfderiv_subtypeVal_mem_smoothZariski_iff [FiniteDimensional ℂ V]
    {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    (S : Set M) (x : M) (u : TangentSpace 𝓘(ℝ, Fin m → ℝ) x) :
    subtypeTangentPushforward m x u ∈
        Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1 ↔
      u ∈ Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, Fin m → ℝ) S x := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hval_md : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V) x :=
    (hemb.contMDiff.mdifferentiable hne_top) x
  refine ⟨fun hdx ↦ Manifold.mem_smoothZariskiTangentSubspace_iff.mpr fun h hhS ↦ ?_,
    fun hu ↦ Manifold.mem_smoothZariskiTangentSubspace_iff.mpr fun f hfS ↦ ?_⟩
  · obtain ⟨U_V, ρ, hU_V_open, hxU_V, hρ_smooth, hρ_id⟩ :=
      exists_smooth_local_retraction_of_smoothEmbedding hemb x
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_V_open x.1 hxU_V
    let b : ContDiffBump x.1 :=
      { rIn := R / 3, rOut := R / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    let fFun : V → ℝ := fun z ↦ b.toFun z * h (ρ z)
    have hf_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ fFun := by
      rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]; intro z
      by_cases hz_ball : z ∈ Metric.ball x.1 R
      · exact b.contDiff.contDiffAt.mul (contMDiffAt_iff_contDiffAt.mp
          (h.contMDiff.contMDiffAt.comp z
            (hρ_smooth.contMDiffAt (hU_V_open.mem_nhds (hR_sub hz_ball)))))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isClosed_closedBall (x := x.1) (ε := R / 2)).isOpen_compl.mem_nhds
          (fun hm ↦ hz_ball (Metric.closedBall_subset_ball (by linarith) hm))] with w hw
        have hbw : b.toFun w = 0 := b.zero_of_le_dist (by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hw; dsimp [b]; linarith)
        simp [fFun, hbw]
    let fMap : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fFun, hf_smooth⟩
    have hf_vanish : ∀ z ∈ (Subtype.val '' S : Set V), fMap z = 0 := by
      rintro _ ⟨y, hyS, rfl⟩
      by_cases hyU : y.1 ∈ U_V
      · change b.toFun y.1 * h (ρ y.1) = 0; rw [hρ_id y hyU, hhS y hyS, mul_zero]
      · have hbw : b.toFun y.1 = 0 := b.zero_of_le_dist (by
          by_contra hlt; rw [not_le] at hlt
          exact hyU (hR_sub (Metric.ball_subset_ball (by dsimp [b]; linarith) hlt)))
        change b.toFun y.1 * h (ρ y.1) = 0; rw [hbw, zero_mul]
    have hzero := Manifold.mem_smoothZariskiTangentSubspace_iff.mp hdx fMap hf_vanish
    have hf_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) fMap x.1 :=
      (fMap.contMDiff.mdifferentiable hne_top) x.1
    have hcomp_eq : fMap ∘ (Subtype.val : M → V) =ᶠ[𝓝 x] h := by
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually b.eventuallyEq_one,
        (hU_V_open.preimage continuous_subtype_val).mem_nhds hxU_V] with y hby hyU
      change b.toFun y.1 * h (ρ y.1) = h y; rw [hby, Pi.one_apply, one_mul, hρ_id y hyU]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) fMap x.1 (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) Subtype.val x u) = 0
      at hzero
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hf_md hval_md,
      hcomp_eq.mfderiv_eq] at hzero
    exact hzero
  · let fM : C^∞⟮𝓘(ℝ, Fin m → ℝ), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨f ∘ Subtype.val, f.contMDiff.comp hemb.contMDiff⟩
    have hf_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f x.1 :=
      (f.contMDiff.mdifferentiable hne_top) x.1
    have hcomp := DFunLike.congr_fun (mfderiv_comp x hf_md hval_md) u
    rw [ContinuousLinearMap.comp_apply] at hcomp
    exact hcomp.symm.trans
      (Manifold.mem_smoothZariskiTangentSubspace_iff.mp hu fM fun y hy ↦ hfS y.1 ⟨y, hy, rfl⟩)

/-- The projection `z ↦ dx(re z)` restricts to a `ℂ`-linear equivalence
`liftCRDistribution m 𝒟 x ≃ₗ[ℂ] 𝒟 x` whenever `𝒟 x ≤ H_x M`. -/
def liftCRDistributionEquiv {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y)
    (x : M) : liftCRDistribution m 𝒟 x ≃ₗ[ℂ] 𝒟 x :=
  LinearEquiv.ofBijective
    { toFun := fun z ↦ ⟨subtypeTangentPushforward m x
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z.1), z.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add])
      map_smul' := fun c z ↦ Subtype.ext <| by
        change subtypeTangentPushforward m x (TauCeti.realPart _ (c • z.1)) =
          c • subtypeTangentPushforward m x (TauCeti.realPart _ z.1)
        rw [TauCeti.realPart_smul, map_sub, map_smul, map_smul, z.2.1, smul_neg, sub_neg_eq_add]
        exact complex_re_im_smul }
    (by
      let dx := subtypeTangentPushforward m x
      have hdx_inj : Function.Injective dx :=
        hemb.isImmersion.mfderiv_injective (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) x
      refine ⟨fun z₁ z₂ hφ ↦ ?_, ?_⟩
      · have hre_dx : dx (TauCeti.realPart _ z₁.1) = dx (TauCeti.realPart _ z₂.1) :=
          congrArg Subtype.val hφ
        have him_dx : dx (TauCeti.imaginaryPart _ z₁.1) = dx (TauCeti.imaginaryPart _ z₂.1) := by
          change subtypeTangentPushforward m x _ = subtypeTangentPushforward m x _
          rw [z₁.2.1, z₂.2.1]; exact congrArg (fun u : V ↦ -(Complex.I • u)) hre_dx
        exact Subtype.ext (TauCeti.complexification_ext (hdx_inj hre_dx) (hdx_inj him_dx))
      · rintro ⟨(v : V), hv⟩
        have himg_univ : (Subtype.val '' (Set.univ : Set M) : Set V) = M := by ext u; simp
        have hv_tan : v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V)
              (Subtype.val '' (Set.univ : Set M)) x.1 ∧
            Complex.I • v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V)
              (Subtype.val '' (Set.univ : Set M)) x.1 := h𝒟_tan x hv
        rw [himg_univ] at hv_tan
        have hrange := submanifoldTangent_le_range_mfderiv_subtypeVal hemb x
        obtain ⟨u₀, hu₀⟩ := hrange hv_tan.1; obtain ⟨w₁, hw₁⟩ := hrange hv_tan.2
        let z : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x :=
          (1 : ℂ) ⊗ₜ[ℝ] u₀ + Complex.I ⊗ₜ[ℝ] (-w₁)
        have hz_re : TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z = u₀ := by
          dsimp only [z]; rw [map_add, TauCeti.realPart_one_tmul, TauCeti.realPart_tmul,
            Complex.I_re, zero_smul, add_zero]
        have hz_im : TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z = -w₁ := by
          dsimp only [z]; rw [map_add, TauCeti.imaginaryPart_tmul, Complex.one_im, zero_smul,
            zero_add, TauCeti.imaginaryPart_tmul, Complex.I_im, one_smul]
        have hz_mem : z ∈ liftCRDistribution m 𝒟 x := by
          rw [mem_liftCRDistribution_iff, hz_re, hz_im, map_neg]
          change -(dx w₁) = -(Complex.I • dx u₀) ∧ dx u₀ ∈ 𝒟 x
          rw [show dx u₀ = v from hu₀, show dx w₁ = Complex.I • v from hw₁]; exact ⟨rfl, hv⟩
        refine ⟨⟨z, hz_mem⟩, Subtype.ext ?_⟩
        change dx (TauCeti.realPart _ z) = v; rw [hz_re]; exact hu₀)

@[simp]
theorem liftCRDistributionEquiv_apply {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y)
    (x : M) (z : liftCRDistribution m 𝒟 x) : ((liftCRDistributionEquiv hemb h𝒟_tan x z : 𝒟 x) : V) =
      subtypeTangentPushforward m x
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z.1) := by
  rfl

/-- Closedness of `liftCRDistribution m 𝒟` in the complexified tangent bundle `ℂ TM` whenever `𝒟`
is closed in `TotalSpace V (Bundle.Trivial M V)`. -/
theorem isClosed_totalSpace_liftCRDistribution {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) :
    IsClosed {z : ℂTBundle[Fin m → ℝ, M, 𝓘(ℝ, Fin m → ℝ)] |
      z.2 ∈ liftCRDistribution m 𝒟 z.proj} := by
  let Z_T := ℂTBundle[Fin m → ℝ, M, 𝓘(ℝ, Fin m → ℝ)]
  have hcont_parts := (TauCeti.continuous_complexification_totalSpace_iff (F := Fin m → ℝ)
    (E := TangentSpace 𝓘(ℝ, Fin m → ℝ) (M := M)) (f := (id : Z_T → Z_T))).mp continuous_id
  have htm_cont : Continuous (tangentMap 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) (Subtype.val : M → V)) :=
    hemb.contMDiff.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)
  let snd_V : TangentBundle 𝓘(ℝ, V) V → V := fun p ↦ p.2
  have hsnd_V : Continuous snd_V :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).congr fun _ ↦ rfl
  let Φ_re : Z_T → V := fun z ↦
    subtypeTangentPushforward m z.proj (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) z.proj) z.2)
  let Φ_im : Z_T → V := fun z ↦ subtypeTangentPushforward m z.proj
    (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) z.proj) z.2)
  have hΦ_re_cont : Continuous Φ_re := hsnd_V.comp (htm_cont.comp hcont_parts.1)
  have hΦ_im_cont : Continuous Φ_im := hsnd_V.comp (htm_cont.comp hcont_parts.2)
  have hproj_cont : Continuous (fun z : Z_T ↦ z.proj) := FiberBundle.continuous_proj
    (TauCeti.Complexification (Fin m → ℝ)) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x)
  have htriv_cont : Continuous
      (fun z : Z_T ↦ @TotalSpace.mk' M (Bundle.Trivial M V) V z.proj (Φ_re z)) := by
    by_cases hM_ne : Nonempty M
    · obtain ⟨x₀⟩ := hM_ne; let eM := trivializationAt V (Bundle.Trivial M V) x₀
      exact (eM.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (hproj_cont.prodMk hΦ_re_cont) fun _ ↦ mem_univ _).congr fun _ ↦ rfl
    · rw [not_nonempty_iff] at hM_ne; rw [continuous_iff_continuousAt]; intro z
      exact hM_ne.elim z.proj
  have heq : {z : Z_T | z.2 ∈ liftCRDistribution m 𝒟 z.proj} =
      {z : Z_T | Φ_im z = -(Complex.I • Φ_re z)} ∩
      (fun z : Z_T ↦ @TotalSpace.mk' M (Bundle.Trivial M V) V z.proj (Φ_re z)) ⁻¹'
        {p : TotalSpace V (Bundle.Trivial M V) | p.2 ∈ 𝒟 p.proj} := by
    ext z; simp only [mem_ofPred_eq, mem_liftCRDistribution_iff, mem_inter_iff, mem_preimage,
      Φ_re, Φ_im]
  rw [heq]
  exact (isClosed_eq hΦ_im_cont ((continuous_const_smul Complex.I).comp hΦ_re_cont).neg).inter
    (h𝒟.preimage htriv_cont)

/-- Compatibility of `liftCRDistribution` with smooth Zariski tangent spaces: for any `S ⊆ M` and
`z ∈ liftCRDistribution m 𝒟 x`, `z ∈ manifoldComplexZariskiTangent 𝓘(ℝ, Fin m → ℝ) S x` if and only
if `dx(re z) ∈ complexifiedZariskiTangentSubspace V S x`. -/
theorem mem_manifoldComplexZariskiTangent_of_mem_liftCRDistribution_iff [FiniteDimensional ℂ V]
    {m : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V} {S : Set M} {x : M}
    {z : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) x} (hz : z ∈ liftCRDistribution m 𝒟 x) :
    z ∈ manifoldComplexZariskiTangent 𝓘(ℝ, Fin m → ℝ) S x ↔
      subtypeTangentPushforward m x (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈
        complexifiedZariskiTangentSubspace V S x := by
  let W_S := Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1
  have him_neg : -(subtypeTangentPushforward m x (TauCeti.imaginaryPart
      (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) : TangentSpace 𝓘(ℝ, V) x.1) =
      Complex.I • subtypeTangentPushforward m x
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) := by rw [hz.1, neg_neg]
  have hre_neg : -(Complex.I • subtypeTangentPushforward m x (TauCeti.realPart
      (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) : TangentSpace 𝓘(ℝ, V) x.1) =
      subtypeTangentPushforward m x
        (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) := by rw [hz.1]
  have him_iff : subtypeTangentPushforward m x
      (TauCeti.imaginaryPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈ W_S ↔
      Complex.I • subtypeTangentPushforward m x
        (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) x) z) ∈ W_S :=
    ⟨fun h ↦ him_neg ▸ W_S.neg_mem h, fun h ↦ hre_neg ▸ W_S.neg_mem h⟩
  exact mem_manifoldComplexZariskiTangent_iff.trans
    (((and_congr (mfderiv_subtypeVal_mem_smoothZariski_iff hemb S x _).symm
      ((mfderiv_subtypeVal_mem_smoothZariski_iff hemb S x _).symm.trans him_iff))).trans
      mem_complexifiedZariskiTangentSubspace_iff_smoothZariski.symm)

private def mapInducedGrassmannian {B F₁ : Type*} (F₂ : Type*) {q : ℕ}
    {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    {𝒟₁ : ∀ x : B, Submodule ℂ (E₁ x)} {𝒟₂ : ∀ x : B, Submodule ℂ (E₂ x)}
    (e : ∀ x : B, 𝒟₁ x ≃ₗ[ℂ] 𝒟₂ x) (p : Grassmannian.inducedGrassmannian ℂ q F₁ 𝒟₁) :
    Grassmannian.inducedGrassmannian ℂ q F₂ 𝒟₂ :=
  let x := p.1.proj
  let ψ : 𝒟₁ x →ₗ[ℂ] E₂ x := (𝒟₂ x).subtype.comp (e x).toLinearMap
  let W₀ : Submodule ℂ (𝒟₁ x) := p.1.subspace.comap (𝒟₁ x).subtype
  have hW₀_map : Submodule.map (𝒟₁ x).subtype W₀ = p.1.subspace := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right p.2]
  have hfin : Module.finrank ℂ (Submodule.map ψ W₀) = q := by
    rw [(Submodule.equivMapOfInjective ψ ((𝒟₂ x).injective_subtype.comp (e x).injective)
          W₀).symm.finrank_eq,
      ← (Submodule.equivMapOfInjective (𝒟₁ x).subtype (𝒟₁ x).injective_subtype
          W₀).symm.finrank_eq, hW₀_map, p.1.finrank_subspace]
  ⟨Grassmannian.SubspaceBundle.mk (F := F₂) (E := E₂) x (Submodule.map ψ W₀) hfin, by
    change Submodule.map ψ W₀ ≤ 𝒟₂ x; rintro _ ⟨w, -, rfl⟩; exact (e x w).2⟩

private lemma mem_mapInducedGrassmannian_subspace_iff {B F₁ : Type*} (F₂ : Type*) {q : ℕ}
    {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    {𝒟₁ : ∀ x : B, Submodule ℂ (E₁ x)} {𝒟₂ : ∀ x : B, Submodule ℂ (E₂ x)}
    (e : ∀ x : B, 𝒟₁ x ≃ₗ[ℂ] 𝒟₂ x) (p : Grassmannian.inducedGrassmannian ℂ q F₁ 𝒟₁)
    (v : E₂ p.1.proj) : v ∈ (mapInducedGrassmannian F₂ e p).1.subspace ↔
      ∃ w : 𝒟₁ p.1.proj, w.1 ∈ p.1.subspace ∧ ((e p.1.proj w : 𝒟₂ p.1.proj) : E₂ p.1.proj) = v := by
  change v ∈ Submodule.map ((𝒟₂ p.1.proj).subtype.comp (e p.1.proj).toLinearMap)
    (p.1.subspace.comap (𝒟₁ p.1.proj).subtype) ↔ _
  simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.coe_comp, Submodule.coe_subtype,
    Function.comp_apply, LinearEquiv.coe_coe]

private lemma mapInducedGrassmannian_symm {B : Type*} (F₁ F₂ : Type*) {q : ℕ}
    {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
    {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    {𝒟₁ : ∀ x : B, Submodule ℂ (E₁ x)} {𝒟₂ : ∀ x : B, Submodule ℂ (E₂ x)}
    (e : ∀ x : B, 𝒟₁ x ≃ₗ[ℂ] 𝒟₂ x) (w : Grassmannian.inducedGrassmannian ℂ q F₂ 𝒟₂) :
    mapInducedGrassmannian F₂ e (mapInducedGrassmannian F₁ (fun x ↦ (e x).symm) w) = w := by
  apply Subtype.ext
  have hproj : (mapInducedGrassmannian F₂ e
      (mapInducedGrassmannian F₁ (fun x ↦ (e x).symm) w)).1.proj = w.1.proj := rfl
  refine Grassmannian.SubspaceBundle.ext hproj (heq_of_eq (Submodule.ext fun v ↦ ?_))
  refine (mem_mapInducedGrassmannian_subspace_iff F₂ e
    (mapInducedGrassmannian F₁ (fun x ↦ (e x).symm) w) v).trans ⟨?_, fun hv ↦
      ⟨(e w.1.proj).symm ⟨v, w.2 hv⟩, (mem_mapInducedGrassmannian_subspace_iff F₁ _ w _).mpr
        ⟨⟨v, w.2 hv⟩, hv, rfl⟩, congrArg Subtype.val ((e w.1.proj).apply_symm_apply ⟨v, w.2 hv⟩)⟩⟩
  rintro ⟨u, hu_sub, hu_eq⟩
  rcases (mem_mapInducedGrassmannian_subspace_iff F₁ _ w _).mp hu_sub with ⟨y, hy, hyu⟩
  change ((e w.1.proj u : 𝒟₂ w.1.proj) : E₂ w.1.proj) = v at hu_eq
  rw [← hu_eq, show u = (e w.1.proj).symm y from Subtype.ext hyu.symm,
    (e w.1.proj).apply_symm_apply]
  exact hy

private lemma mem_derivedIter_liftCRDistribution_iff [FiniteDimensional ℂ V]
    {m q : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y) (α : Ordinal)
    (p : Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification (Fin m → ℝ))
      (liftCRDistribution m 𝒟)) :
    p.1 ∈ manifoldComplexGrassmannianDerivedIter 𝓘(ℝ, Fin m → ℝ) q
        (Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification (Fin m → ℝ))
          (liftCRDistribution m 𝒟)) α ↔
      (mapInducedGrassmannian V (E₂ := Bundle.Trivial M V)
          (liftCRDistributionEquiv hemb h𝒟_tan) p).1 ∈ complexGrassmannianDerivedIter V
          (Grassmannian.inducedGrassmannian ℂ q V (E := Bundle.Trivial M V) 𝒟) α := by
  let Fc := TauCeti.Complexification (Fin m → ℝ)
  let ℱ₀' := Grassmannian.inducedGrassmannian ℂ q Fc (liftCRDistribution m 𝒟)
  let ℱ₀ := Grassmannian.inducedGrassmannian ℂ q V (E := Bundle.Trivial M V) 𝒟
  let e := liftCRDistributionEquiv hemb h𝒟_tan
  have hzar_step : ∀ (S : Set M) (a : ℱ₀'),
      a.1.subspace ≤ manifoldComplexZariskiTangent 𝓘(ℝ, Fin m → ℝ) S a.1.proj ↔
        (mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e a).1.subspace ≤
          complexifiedZariskiTangentSubspace V S a.1.proj := by
    intro S a; refine ⟨fun ha v hv ↦ ?_, fun ha z hz ↦ ?_⟩
    · rcases (mem_mapInducedGrassmannian_subspace_iff V (E₂ := Bundle.Trivial M V) e a v).mp hv
        with ⟨w, hw, rfl⟩
      rw [liftCRDistributionEquiv_apply]
      exact (mem_manifoldComplexZariskiTangent_of_mem_liftCRDistribution_iff hemb w.2).mp (ha hw)
    · have hzD : z ∈ liftCRDistribution m 𝒟 a.1.proj := a.2 hz
      refine (mem_manifoldComplexZariskiTangent_of_mem_liftCRDistribution_iff hemb hzD).mpr ?_
      have hmem : subtypeTangentPushforward m a.1.proj
          (TauCeti.realPart (TangentSpace 𝓘(ℝ, Fin m → ℝ) a.1.proj) z) ∈
          (mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e a).1.subspace := by
        rw [mem_mapInducedGrassmannian_subspace_iff V (E₂ := Bundle.Trivial M V),
          ← liftCRDistributionEquiv_apply hemb h𝒟_tan a.1.proj ⟨z, hzD⟩]
        exact ⟨⟨z, hzD⟩, hz, rfl⟩
      exact ha hmem
  revert p; induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro p; rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simp only [manifoldComplexGrassmannianDerivedIter_zero, complexGrassmannianDerivedIter_zero]
      exact ⟨fun _ ↦ (mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e p).2, fun _ ↦ p.2⟩
    · rw [Order.succ_eq_add_one] at *
      have hsupp_eq : Grassmannian.SubspaceBundle.support
          (manifoldComplexGrassmannianDerivedIter 𝓘(ℝ, Fin m → ℝ) q ℱ₀' β) =
          Grassmannian.SubspaceBundle.support (complexGrassmannianDerivedIter V ℱ₀ β) := by
        ext x; simp only [Grassmannian.SubspaceBundle.mem_support_iff]; refine ⟨?_, ?_⟩
        · rintro ⟨v, hvβ, rfl⟩
          have hvβ' := hvβ; rw [manifoldComplexGrassmannianDerivedIter_def] at hvβ'
          have hv₀ := OrdinalApprox.gfpApprox_le
            (manifoldComplexGrassmannianDerivedHom 𝓘(ℝ, Fin m → ℝ) q) hvβ'
          exact ⟨(mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e ⟨v, hv₀⟩).1,
            (ih β (Order.lt_succ β) ⟨v, hv₀⟩).mp hvβ, rfl⟩
        · rintro ⟨w, hwβ, rfl⟩
          have hwβ' := hwβ; rw [complexGrassmannianDerivedIter_def] at hwβ'
          have hw₀ := OrdinalApprox.gfpApprox_le (complexGrassmannianDerivedHom V M q) hwβ'
          let a := mapInducedGrassmannian Fc
            (E₂ := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) y)
            (fun y ↦ (e y).symm) ⟨w, hw₀⟩
          have ha_eq := mapInducedGrassmannian_symm Fc V (E₂ := Bundle.Trivial M V) e ⟨w, hw₀⟩
          exact ⟨a.1, (ih β (Order.lt_succ β) a).mpr (by rw [ha_eq]; exact hwβ), rfl⟩
      rw [manifoldComplexGrassmannianDerivedIter_succ_eq_inter,
        complexGrassmannianDerivedIter_succ_eq_inter, hsupp_eq]
      simp only [mem_inter_iff, Grassmannian.mem_inducedGrassmannian_iff]
      exact ⟨fun ⟨h1, _⟩ ↦
          ⟨(hzar_step _ p).mp h1, (mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e p).2⟩,
        fun ⟨h1, _⟩ ↦ ⟨(hzar_step _ p).mpr h1, p.2⟩⟩
    · rw [manifoldComplexGrassmannianDerivedIter_of_isSuccLimit _ _ _ hlim,
        complexGrassmannianDerivedIter_of_isSuccLimit _ _ hlim]
      simp only [mem_iInter]
      exact ⟨fun h β hβ ↦ (ih β hβ p).mp (h β hβ), fun h β hβ ↦ (ih β hβ p).mpr (h β hβ)⟩

/-- Equality of transfinite support levels between `liftCRDistribution m 𝒟` on `ℂ TM` and `𝒟` on
`M × V`. -/
theorem manifoldComplexSupportLevel_liftCRDistribution [FiniteDimensional ℂ V]
    {m q : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y) (α : Ordinal) :
    manifoldComplexSupportLevel 𝓘(ℝ, Fin m → ℝ) q (liftCRDistribution m 𝒟) α =
      complexSupportLevel (q := q) V 𝒟 α := by
  let e := liftCRDistributionEquiv hemb h𝒟_tan
  ext x; simp only [manifoldComplexSupportLevel_def, complexSupportLevel_def,
    Grassmannian.SubspaceBundle.mem_support_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' := hv; rw [manifoldComplexGrassmannianDerivedIter_def] at hv'
    have hv₀ :=
      OrdinalApprox.gfpApprox_le (manifoldComplexGrassmannianDerivedHom 𝓘(ℝ, Fin m → ℝ) q) hv'
    exact ⟨(mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e ⟨v, hv₀⟩).1,
      (mem_derivedIter_liftCRDistribution_iff hemb h𝒟_tan α ⟨v, hv₀⟩).mp hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' := hw; rw [complexGrassmannianDerivedIter_def] at hw'
    have hw₀ := OrdinalApprox.gfpApprox_le (complexGrassmannianDerivedHom V M q) hw'
    let a := mapInducedGrassmannian (TauCeti.Complexification (Fin m → ℝ))
      (E₂ := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) y) (fun y ↦ (e y).symm) ⟨w, hw₀⟩
    have ha_eq := mapInducedGrassmannian_symm (TauCeti.Complexification (Fin m → ℝ)) V
      (E₂ := Bundle.Trivial M V) e ⟨w, hw₀⟩
    exact ⟨a.1, (mem_derivedIter_liftCRDistribution_iff hemb h𝒟_tan α a).mpr
      (by rw [ha_eq]; exact hw), rfl⟩

/-- Equality of Grassmannian $q$-core supports between `liftCRDistribution m 𝒟` on `ℂ TM` and `𝒟`
on `M × V`. -/
theorem support_manifoldComplexGrassmannianQCore_liftCRDistribution [FiniteDimensional ℂ V]
    {m q : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y) :
    Grassmannian.SubspaceBundle.support
        (manifoldComplexGrassmannianQCore 𝓘(ℝ, Fin m → ℝ) q (liftCRDistribution m 𝒟)) =
      Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟) := by
  let e := liftCRDistributionEquiv hemb h𝒟_tan
  ext x; simp only [Grassmannian.SubspaceBundle.mem_support_iff,
    mem_manifoldComplexGrassmannianQCore_iff, complexGrassmannianQCore_def,
    complexGrassmannianCore_def, mem_iInter]; refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    have hv₀ : v ∈ Grassmannian.inducedGrassmannian ℂ q (TauCeti.Complexification (Fin m → ℝ))
        (liftCRDistribution m 𝒟) := by
      simpa only [manifoldComplexGrassmannianDerivedIter_zero] using hv 0
    exact ⟨(mapInducedGrassmannian V (E₂ := Bundle.Trivial M V) e ⟨v, hv₀⟩).1,
      fun α ↦ (mem_derivedIter_liftCRDistribution_iff hemb h𝒟_tan α ⟨v, hv₀⟩).mp (hv α), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hw₀ : w ∈ Grassmannian.inducedGrassmannian ℂ q V (E := Bundle.Trivial M V) 𝒟 := by
      simpa only [complexGrassmannianDerivedIter_zero] using hw 0
    let a := mapInducedGrassmannian (TauCeti.Complexification (Fin m → ℝ))
      (E₂ := fun y : M ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℝ) y) (fun y ↦ (e y).symm) ⟨w, hw₀⟩
    have ha_eq := mapInducedGrassmannian_symm (TauCeti.Complexification (Fin m → ℝ)) V
      (E₂ := Bundle.Trivial M V) e ⟨w, hw₀⟩
    exact ⟨a.1, fun α ↦ (mem_derivedIter_liftCRDistribution_iff hemb h𝒟_tan α a).mpr
      (by rw [ha_eq]; exact hw α), rfl⟩

/-- Emptiness equivalence between `manifoldComplexGrassmannianQCore` of `liftCRDistribution m 𝒟`
and `complexGrassmannianQCore` of `𝒟`. -/
theorem manifoldComplexGrassmannianQCore_liftCRDistribution_eq_empty_iff [FiniteDimensional ℂ V]
    {m q : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y) :
    manifoldComplexGrassmannianQCore 𝓘(ℝ, Fin m → ℝ) q (liftCRDistribution m 𝒟) = ∅ ↔
      complexGrassmannianQCore (q := q) V 𝒟 = ∅ := by
  rw [← Set.image_eq_empty (f := Grassmannian.SubspaceBundle.proj),
    ← Set.image_eq_empty (f := Grassmannian.SubspaceBundle.proj)]
  exact Iff.of_eq (congrArg (· = ∅)
    (support_manifoldComplexGrassmannianQCore_liftCRDistribution (q := q) hemb h𝒟_tan))

/-- Countable $q$-regularity of a smoothly embedded real submanifold `M ⊆ V` with respect to the
$(1,0)$-lift of a closed CR distribution `𝒟` holds if and only if `complexGrassmannianQCore V 𝒟`
is empty. -/
theorem isCountablyQRegular_liftCRDistribution_iff_complexQCore_eq_empty [FiniteDimensional ℂ V]
    {m q : ℕ} {M : Set V} [ChartedSpace (Fin m → ℝ) M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]
    (hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ (Subtype.val : M → V))
    {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj})
    (h𝒟_tan : ∀ y : M, 𝒟 y ≤ complexSubmanifoldTangentSubspace V Set.univ y) :
    IsCountablyQRegular 𝓘(ℝ, Fin m → ℝ) q (liftCRDistribution m 𝒟) ↔
      complexGrassmannianQCore (q := q) V 𝒟 = ∅ := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  rw [isCountablyQRegular_iff_manifoldComplexGrassmannianQCore_eq_empty 𝓘(ℝ, Fin m → ℝ)
    (isClosed_totalSpace_liftCRDistribution hemb h𝒟),
    manifoldComplexGrassmannianQCore_liftCRDistribution_eq_empty_iff hemb h𝒟_tan]

end LiftCRDistribution

end Papers.arxiv_2505_17693
