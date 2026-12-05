module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09745.MorseFlow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Connecting Trajectories in Dimension at Least Two

This module proves Lemma 6 (Eq. (5)) of Jelena Katić and Darko Milinković,
*"Shadowing property on hyperspace of continua induced by Morse gradient system"*
(`arXiv:2503.09745`, 2026): on any closed connected smooth Riemannian manifold `M` of dimension
`dim M ≥ 2` and for any Morse function `F : M → ℝ`, there exist critical points `p ≠ q` and two
disjoint negative gradient trajectories `γ₁, γ₂ : ℝ → M` joining `p` at `-∞` to `q` at
`+∞`.

Rather than relying on unformalized global stable manifold submanifold structure or gluing theory,
we prove this directly under standard Lean axioms in three steps:
1. **Linearization of `-∇_g F` at critical points**: differentiating the chart inner products
   `⟪-∇_g F, e_j⟫` in two ways identifies the linearization of `-∇_g F` in tangent
   coordinates with `-H_q`, the negative Riesz operator of the critical Hessian.
2. **Meagerness of positive-index stable sets**: applying
   `ContinuousLinearMap.exists_localStableGraph_of_contDiffAt` from `TauCeti` to `-H_q` shows that
   `W^s(q)` is meagre in `M` whenever `m_F(q) ≥ 1`.
3. **Baire category and Hausdorff dimension**: for a global maximum `p` of index `dim M`, the open
   non-meagre basin `W^u(p)` cannot lie inside the finite union of meagre `W^s(q)` (`m_F(q) ≥ 1`),
   so `W^u(p) ∩ W^s(q)` is nonempty and open for some index-`0` critical point `q`. Since
   `dim M ≥ 2`, `DifferentiableOn.dense_compl_image_of_dimH_lt_finrank` yields a second orbit in
   `W^u(p) ∩ W^s(q)` disjoint from the first.

## Main declarations

- `Papers.arxiv_2503_09745.exists_two_connecting_trajectories_of_isMorse`: Lemma 6 (Eq. (5),
  `dim M ≥ 2`).

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 3, Step 1, Lemma 6 (Eq. (5)): `exists_two_connecting_trajectories_of_isMorse`.
-/

public section

namespace Papers.arxiv_2503_09745

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

section StableMeagre

private lemma hasFDerivAt_zero_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {df : E →L[ℝ] ℝ} {z₀ : E}
    (hf : HasFDerivAt f df z₀) (hf0 : f z₀ = 0) (hg : ContinuousAt g z₀) :
    HasFDerivAt (fun z ↦ f z * g z) (g z₀ • df) z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have hf' : (fun h : E ↦ f (z₀ + h) - f z₀ - df h) =o[𝓝 0] (fun h : E ↦ ‖h‖) := hf.norm_right
  have hadd : Tendsto (fun h : E ↦ z₀ + h) (𝓝 (0 : E)) (𝓝 z₀) := by
    have hcont : Continuous (fun h : E ↦ z₀ + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hcont.continuousAt (x := (0 : E))).tendsto
  have h1 : (fun h : E ↦ (f (z₀ + h) - f z₀ - df h) * g (z₀ + h)) =o[𝓝 0]
      (fun h : E ↦ ‖h‖) := by
    have hbg : (fun h : E ↦ g (z₀ + h)) =O[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖g z₀‖ + 1, ?_⟩
      have htend := (hg.tendsto.comp hadd).norm
      filter_upwards [htend (Iio_mem_nhds (lt_add_one ‖g z₀‖))] with h hh
      simpa using hh.le
    simpa [mul_one] using hf'.mul_isBigO hbg
  have h2 : (fun h : E ↦ df h * (g (z₀ + h) - g z₀)) =o[𝓝 0] (fun h : E ↦ ‖h‖) := by
    have hdg : (fun h : E ↦ g (z₀ + h) - g z₀) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa [sub_self] using (hg.tendsto.comp hadd).sub_const (g z₀)
    have hdf : df =O[𝓝 0] (fun h : E ↦ ‖h‖) :=
      Asymptotics.isBigO_iff.mpr ⟨‖df‖, Eventually.of_forall fun h ↦ by simpa using df.le_opNorm h⟩
    simpa [mul_one] using hdf.mul_isLittleO hdg
  have hnorm_id : (fun h : E ↦ ‖h‖) =O[𝓝 0] (id : E → E) :=
    (Asymptotics.isBigO_refl (id : E → E) (𝓝 0)).norm_left
  refine ((h1.add h2).trans_isBigO hnorm_id).congr'
    (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [hf0, zero_mul, sub_zero, smul_apply, smul_eq_mul]
  ring

private lemma isOpen_extChartAt_image_of_subset_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x : M} {s : Set M} (hs_open : IsOpen s) (hs_sub : s ⊆ (extChartAt I x).source) :
    IsOpen ((extChartAt I x) '' s) := by
  have himg : (extChartAt I x) '' s = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(extChartAt I x).map_source (hs_sub hy), ?_⟩
      have hleft : (extChartAt I x).symm (extChartAt I x y) = y :=
        (extChartAt I x).left_inv (hs_sub hy)
      rw [Set.mem_preimage, hleft]
      exact hy
    · rintro ⟨hz, hzs⟩
      exact ⟨(extChartAt I x).symm z, hzs, (extChartAt I x).right_inv hz⟩
  rw [himg]
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hs_open

private lemma fderiv_chartVectorField_eq_neg_hessianOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : M → ℝ} (hF2 : ContMDiff I 𝓘(ℝ) 2 F) {q : M} (hq : q ∈ TauCeti.criticalPoints I F) :
    let triv := trivializationAt E (TangentSpace I) q
    let ψ : E ≃L[ℝ] TangentSpace I q :=
      { toLinearEquiv :=
          { toFun := triv.symmL ℝ q
            invFun := triv.continuousLinearMapAt ℝ q
            left_inv := fun v ↦
              triv.continuousLinearMapAt_symmL
                (by simp [triv]) v
            right_inv := fun u ↦
              triv.symmL_continuousLinearMapAt
                (by simp [triv]) u
            map_add' := map_add _
            map_smul' := map_smul _ }
        continuous_toFun := (triv.symmL ℝ q).continuous
        continuous_invFun := (triv.continuousLinearMapAt ℝ q).continuous }
    let V_E : E → E :=
      VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I q).symm (-TauCeti.Manifold.mgradient I F)
    let V_Tq : TangentSpace I q → TangentSpace I q := fun w ↦ ψ (V_E (ψ.symm w))
    let H_op : TangentSpace I q →L[ℝ] TangentSpace I q :=
      InnerProductSpace.toDualSymmL.comp (TauCeti.criticalHessian I F q)
    ContDiffAt ℝ 1 V_Tq (ψ (extChartAt I q q)) ∧
      V_Tq (ψ (extChartAt I q q)) = 0 ∧
      HasFDerivAt V_Tq (-H_op) (ψ (extChartAt I q q)) := by
  intro triv ψ V_E V_Tq H_op
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : IsManifold I (1 + 1 : ℕ∞ω) M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set z₀ : E := extChartAt I q q
  have hqb : q ∈ triv.baseSet := by simp [triv]
  have hz₀_target : z₀ ∈ (extChartAt I q).target := mem_extChartAt_target q
  have hV_sec : ContMDiffOn I I.tangent 1
      (fun y ↦ (⟨y, (-TauCeti.Manifold.mgradient I F) y⟩ : TangentBundle I M)) univ :=
    (TauCeti.Manifold.contMDiff_neg_mgradient_one hF2).contMDiffOn
  have hVE_contOn : ContDiffOn ℝ 1 V_E (extChartAt I q).target := by
    have h := ContMDiffOn.contDiffOn_mpullback_extChartAt_symm (I := I) (x := q) hV_sec
      (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)
    dsimp only [V_E]
    simpa only [preimage_univ, inter_univ, (isOpen_extChartAt_target q).interior_eq] using h
  have hVE_contAt : ContDiffAt ℝ 1 V_E z₀ :=
    hVE_contOn.contDiffAt ((isOpen_extChartAt_target q).mem_nhds hz₀_target)
  have hVTq_contAt : ContDiffAt ℝ 1 V_Tq (ψ z₀) := by
    have hsymm := (ψ.symm.toContinuousLinearMap.contDiff (n := (1 : ℕ∞ω))).contDiffAt
      (x := ψ z₀)
    have hVE_contAt' : ContDiffAt ℝ 1 V_E (ψ.symm (ψ z₀)) :=
      (ψ.symm_apply_apply z₀).symm ▸ hVE_contAt
    have h1 : ContDiffAt ℝ 1 (V_E ∘ ψ.symm) (ψ z₀) := hVE_contAt'.comp (ψ z₀) hsymm
    exact ((ψ.toContinuousLinearMap.contDiff (n := (1 : ℕ∞ω))).contDiffAt).comp _ h1
  have hcrit_mv : mvfderiv I F q = 0 := TauCeti.mem_criticalPoints.mp hq
  have hgrad0 : -TauCeti.Manifold.mgradient I F q = 0 := by
    simp [TauCeti.Manifold.mgradient_eq_zero_iff.mpr hcrit_mv]
  have hVE0 : V_E z₀ = 0 := by
    have hpull := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv
      (-TauCeti.Manifold.mgradient I F) (mem_extChartAt_source q)
      (I.range_eq_univ ▸ Filter.univ_mem)
    change VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I q).symm (-TauCeti.Manifold.mgradient I F)
      (extChartAt I q q) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I q) q) (-TauCeti.Manifold.mgradient I F q) at hpull
    rw [hgrad0, map_zero] at hpull
    exact hpull
  have hVTq0 : V_Tq (ψ z₀) = 0 := by
    dsimp [V_Tq]
    rw [ψ.symm_apply_apply, hVE0, map_zero]
  have hVE_diff : DifferentiableAt ℝ V_E z₀ := hVE_contAt.differentiableAt one_ne_zero
  have hVTq_deriv : HasFDerivAt V_Tq (ψ.toContinuousLinearMap.comp
      ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap)) (ψ z₀) := by
    have hVE_diff' : HasFDerivAt V_E (fderiv ℝ V_E z₀) (ψ.symm (ψ z₀)) :=
      (ψ.symm_apply_apply z₀).symm ▸ hVE_diff.hasFDerivAt
    have h1 : HasFDerivAt (V_E ∘ ψ.symm)
        ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) (ψ z₀) :=
      hVE_diff'.comp (ψ z₀) ψ.symm.toContinuousLinearMap.hasFDerivAt
    exact ψ.toContinuousLinearMap.hasFDerivAt.comp (ψ z₀) h1
  let bE : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hlin_eq : ψ.toContinuousLinearMap.comp
      ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) = -H_op := by
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    have hv_span : ∀ w : TangentSpace I q, (∀ j : Fin (Module.finrank ℝ E),
        inner ℝ (ψ.toContinuousLinearMap.comp
          ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) u) (ψ (bE j)) =
          inner ℝ (-H_op u) (ψ (bE j))) →
        inner ℝ (ψ.toContinuousLinearMap.comp
          ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) u) w =
          inner ℝ (-H_op u) w := by
      intro w hw
      have hrepr : w = ∑ j, bE.repr (ψ.symm w) j • ψ (bE j) := by
        calc w = ψ (ψ.symm w) := (ψ.apply_symm_apply w).symm
          _ = ψ (∑ j, bE.repr (ψ.symm w) j • bE j) := by rw [bE.sum_repr (ψ.symm w)]
          _ = ∑ j, bE.repr (ψ.symm w) j • ψ (bE j) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ map_smul ψ _ _
      rw [hrepr, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, hw j]
    refine hv_span v fun j ↦ ?_
    let a : E := ψ.symm u
    have hua : u = ψ a := (ψ.apply_symm_apply u).symm
    let G : E → ℝ := fun z ↦
      inner ℝ (-TauCeti.Manifold.mgradient I F ((extChartAt I q).symm z))
        (Riemannian.Tensor.chartLocalFrame (I := I) q j ((extChartAt I q).symm z))
    have hF_c2 : ContDiffAt ℝ 2 (F ∘ (extChartAt I q).symm) z₀ :=
      (hF2 q).contDiffAt_comp_extChartAt_symm
    have hDF : DifferentiableAt ℝ (fderiv ℝ (F ∘ (extChartAt I q).symm)) z₀ :=
      (hF_c2.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
    let df₁ : E →L[ℝ] ℝ := -((ContinuousLinearMap.apply ℝ ℝ (bE j)).comp
      (fderiv ℝ (fderiv ℝ (F ∘ (extChartAt I q).symm)) z₀))
    have hWay1 : HasFDerivAt G df₁ z₀ := by
      have hd1 : HasFDerivAt (fun z ↦ -fderiv ℝ (F ∘ (extChartAt I q).symm) z (bE j)) df₁ z₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ (bE j)).hasFDerivAt.comp z₀ hDF.hasFDerivAt).neg
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz₀_target] with z hz
      let y := (extChartAt I q).symm z
      have hy_src : y ∈ (chartAt H q).source := by
        simpa only [extChartAt_source] using (extChartAt I q).map_target hz
      have hFy : MDifferentiableAt I 𝓘(ℝ) F y := (hF2 y).mdifferentiableAt (by norm_num)
      dsimp only [G]
      rw [inner_neg_left, TauCeti.Manifold.inner_mgradient,
        Riemannian.Tensor.mvfderiv_chartLocalFrame (I := I) q hy_src hFy j,
        (extChartAt I q).right_inv hz]
    let coordProj : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i ↦
      ((Finsupp.lapply (R := ℝ) (α := Fin (Module.finrank ℝ E)) (M := ℝ) i).comp
        bE.repr.toLinearMap).toContinuousLinearMap
    let df₂ : E →L[ℝ] ℝ := ∑ i, (Riemannian.Tensor.chartGramMatrix (I := I) q q i j) •
      ((coordProj i).comp (fderiv ℝ V_E z₀))
    have hWay2 : HasFDerivAt G df₂ z₀ := by
      let f_coord : Fin (Module.finrank ℝ E) → E → ℝ := fun i z ↦ coordProj i (V_E z)
      let g_gram : Fin (Module.finrank ℝ E) → E → ℝ :=
        fun i z ↦ Riemannian.Tensor.chartGramMatrix (I := I) q ((extChartAt I q).symm z) i j
      have hcoord_deriv : ∀ i, HasFDerivAt (f_coord i)
          ((coordProj i).comp (fderiv ℝ V_E z₀)) z₀ := fun i ↦
        (coordProj i).hasFDerivAt.comp z₀ hVE_diff.hasFDerivAt
      have hgram_cont : ∀ i, ContinuousAt (g_gram i) z₀ := fun i ↦ by
        have hcm : ContMDiffOn I 𝓘(ℝ) 1
            (fun y ↦ Riemannian.Tensor.chartGramMatrix (I := I) q y i j)
            triv.baseSet :=
          Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) (n := 1) q i j
        have hcontAt : ContinuousAt
            (fun y ↦ Riemannian.Tensor.chartGramMatrix (I := I) q y i j) q :=
          hcm.continuousOn.continuousAt (triv.open_baseSet.mem_nhds hqb)
        have hcontAt' : ContinuousAt
            (fun y ↦ Riemannian.Tensor.chartGramMatrix (I := I) q y i j)
            ((extChartAt I q).symm z₀) := by
          simpa only [z₀, extChartAt_to_inv] using hcontAt
        have hsymm_cont : ContinuousAt (extChartAt I q).symm z₀ :=
          continuousAt_extChartAt_symm (I := I) q
        exact hcontAt'.comp hsymm_cont
      have hterm : ∀ i, HasFDerivAt (fun z ↦ f_coord i z * g_gram i z)
          ((Riemannian.Tensor.chartGramMatrix (I := I) q q i j) •
            ((coordProj i).comp (fderiv ℝ V_E z₀))) z₀ := fun i ↦ by
        have h0 : f_coord i z₀ = 0 := by simp [f_coord, hVE0]
        have hg0 : g_gram i z₀ = Riemannian.Tensor.chartGramMatrix (I := I) q q i j := by
          dsimp only [g_gram, z₀]
          rw [extChartAt_to_inv]
        have hzm := hasFDerivAt_zero_mul (hcoord_deriv i) h0 (hgram_cont i)
        rw [hg0] at hzm
        exact hzm
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz₀_target] with z hz
      let y := (extChartAt I q).symm z
      have hy_ext : y ∈ (extChartAt I q).source := (extChartAt I q).map_target hz
      have hy_triv : y ∈ triv.baseSet := by simpa [triv, extChartAt_source] using hy_ext
      have hVE_eq : V_E z = (triv ⟨y, -TauCeti.Manifold.mgradient I F y⟩).2 := by
        have h1 := VectorField.mpullbackWithin_extChartAt_symm_apply
          (-TauCeti.Manifold.mgradient I F) hy_ext
        rw [(extChartAt I q).right_inv hz, I.range_eq_univ, VectorField.mpullbackWithin_univ] at h1
        exact h1
      have hgrad_eq : -TauCeti.Manifold.mgradient I F y = triv.symmL ℝ y (V_E z) := by
        rw [hVE_eq, ← triv.continuousLinearMapAt_apply_of_mem (R := ℝ) hy_triv]
        exact (triv.symmL_continuousLinearMapAt hy_triv _).symm
      have hVE_repr : V_E z = ∑ i, (bE.repr (V_E z) i) • bE i := (bE.sum_repr (V_E z)).symm
      have hgrad_sum : -TauCeti.Manifold.mgradient I F y =
          ∑ i, (bE.repr (V_E z) i) • Riemannian.Tensor.chartLocalFrame (I := I) q i y := by
        calc -TauCeti.Manifold.mgradient I F y
            = triv.symmL ℝ y (V_E z) := hgrad_eq
          _ = triv.symmL ℝ y (∑ i, (bE.repr (V_E z) i) • bE i) := by rw [← hVE_repr]
          _ = ∑ i, triv.symmL ℝ y ((bE.repr (V_E z) i) • bE i) := map_sum _ _ _
          _ = ∑ i, (bE.repr (V_E z) i) • Riemannian.Tensor.chartLocalFrame (I := I) q i y := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, Riemannian.Tensor.chartLocalFrame_eq_symmL]
      dsimp only [G]
      rw [hgrad_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
      dsimp only [y, f_coord, g_gram]
      rw [Riemannian.Tensor.chartGramMatrix_apply]
      simp [coordProj]
    have hdf_eq : df₂ a = df₁ a := congrArg (· a) (hWay2.unique hWay1)
    have hLHS : df₁ a = inner ℝ (-H_op u) (ψ (bE j)) := by
      have hhess := TauCeti.criticalHessian_trivializationAt_symm_apply (I := I) (x₀ := q)
        (mem_chart_source H q) ((hF2 q).contMDiffAt Filter.univ_mem) hcrit_mv a (bE j)
      have hsymm_a : triv.symm q a = ψ a := (triv.symmL_apply hqb a).symm
      have hsymm_b : triv.symm q (bE j) = ψ (bE j) := (triv.symmL_apply hqb (bE j)).symm
      rw [hsymm_a, hsymm_b, ← hua] at hhess
      change -((fderiv ℝ (fderiv ℝ (F ∘ (extChartAt I q).symm)) z₀) a (bE j)) =
        inner ℝ (-H_op u) (ψ (bE j))
      rw [← hhess, inner_neg_left, neg_inj]
      dsimp only [H_op, ContinuousLinearMap.comp_apply]
      rw [InnerProductSpace.toDualSymmL_apply]
      exact (InnerProductSpace.toDual_symm_apply).symm
    have hRHS : df₂ a = inner ℝ (ψ.toContinuousLinearMap.comp
        ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) u) (ψ (bE j)) := by
      have hdf₂ : df₂ a = ∑ i, Riemannian.Tensor.chartGramMatrix (I := I) q q i j *
          bE.repr (fderiv ℝ V_E z₀ a) i := by
        dsimp only [df₂]
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [hdf₂]
      calc ∑ i, Riemannian.Tensor.chartGramMatrix (I := I) q q i j *
              bE.repr (fderiv ℝ V_E z₀ a) i
          = ∑ i, inner ℝ (bE.repr (fderiv ℝ V_E z₀ a) i • ψ (bE i)) (ψ (bE j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left, mul_comm, Riemannian.Tensor.chartGramMatrix_apply,
                Riemannian.Tensor.chartLocalFrame_eq_symmL,
                Riemannian.Tensor.chartLocalFrame_eq_symmL]
              rfl
        _ = inner ℝ (∑ i, bE.repr (fderiv ℝ V_E z₀ a) i • ψ (bE i)) (ψ (bE j)) := by
              rw [sum_inner]
        _ = inner ℝ (ψ (∑ i, bE.repr (fderiv ℝ V_E z₀ a) i • bE i)) (ψ (bE j)) := by
              congr 1
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ (map_smul ψ _ _).symm
        _ = inner ℝ (ψ (fderiv ℝ V_E z₀ a)) (ψ (bE j)) := by
              rw [bE.sum_repr]
        _ = inner ℝ (ψ.toContinuousLinearMap.comp
              ((fderiv ℝ V_E z₀).comp ψ.symm.toContinuousLinearMap) u) (ψ (bE j)) := by
              simp [a]
    exact hRHS.symm.trans (hdf_eq.trans hLHS)
  exact ⟨hVTq_contAt, hVTq0, hlin_eq ▸ hVTq_deriv⟩

/-- On a closed manifold, the stable set `W^s(q)` of any critical point `q` of Morse index
`m_F(q) ≥ 1` is meagre in `M`. -/
private lemma isMeagre_stableSet_of_one_le_manifoldMorseIndex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {F : M → ℝ} (hF : TauCeti.IsMorse I F) {q : M}
    (hq : q ∈ TauCeti.criticalPoints I F) (hq_idx : 1 ≤ TauCeti.manifoldMorseIndex I F q) :
    IsMeagre ((negGradientFlow I (hF.contMDiff.of_le (by norm_cast))).stableSet q) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  let triv := trivializationAt E (TangentSpace I) q
  let ψ : E ≃L[ℝ] TangentSpace I q :=
    { toLinearEquiv :=
        { toFun := triv.symmL ℝ q
          invFun := triv.continuousLinearMapAt ℝ q
          left_inv := fun v ↦ triv.continuousLinearMapAt_symmL (by simp [triv]) v
          right_inv := fun u ↦ triv.symmL_continuousLinearMapAt (by simp [triv]) u
          map_add' := map_add _
          map_smul' := map_smul _ }
      continuous_toFun := (triv.symmL ℝ q).continuous
      continuous_invFun := (triv.continuousLinearMapAt ℝ q).continuous }
  let V_E : E → E :=
    VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I q).symm (-TauCeti.Manifold.mgradient I F)
  let V_Tq : TangentSpace I q → TangentSpace I q := fun w ↦ ψ (V_E (ψ.symm w))
  let H_op : TangentSpace I q →L[ℝ] TangentSpace I q :=
    InnerProductSpace.toDualSymmL.comp (TauCeti.criticalHessian I F q)
  set w₀ : TangentSpace I q := ψ (extChartAt I q q)
  obtain ⟨hVTq_contAt, hVTq0, hVTq_deriv⟩ := fderiv_chartVectorField_eq_neg_hessianOp I hF2 hq
  have hH_symm : (H_op : TangentSpace I q →ₗ[ℝ] TangentSpace I q).IsSymmetric := by
    intro u v
    dsimp only [ContinuousLinearMap.coe_coe, H_op, ContinuousLinearMap.comp_apply]
    rw [InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDualSymmL_apply,
      InnerProductSpace.toDual_symm_apply,
      TauCeti.criticalHessian_apply_swap ((hF2 q).contMDiffAt Filter.univ_mem),
      real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hq_nd := hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hq
  have hH_ker : LinearMap.ker (H_op : TangentSpace I q →ₗ[ℝ] TangentSpace I q) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv0 : (InnerProductSpace.toDual ℝ (TangentSpace I q)).symm
        (TauCeti.criticalHessian I F q v) = 0 := by
      simpa only [ContinuousLinearMap.coe_coe, H_op, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDualSymmL_apply] using hv
    have hcrit_v : TauCeti.criticalHessian I F q v = 0 :=
      (InnerProductSpace.toDual ℝ (TangentSpace I q)).symm.injective (by simpa using hv0)
    exact hq_nd.isInvertible_criticalHessian.injective (by simpa using hcrit_v)
  let n : ℕ := Module.finrank ℝ (TangentSpace I q)
  have hn : Module.finrank ℝ (TangentSpace I q) = n := rfl
  let E_s : Submodule ℝ (TangentSpace I q) := hH_symm.positiveSpectralSubspace hn
  let E_u : Submodule ℝ (TangentSpace I q) := hH_symm.negativeSpectralSubspace hn
  have hcompl : IsCompl E_s E_u :=
    (hH_symm.isCompl_negativeSpectralSubspace_positiveSpectralSubspace_of_ker_eq_bot
      hn hH_ker).symm
  let P : TangentSpace I q →L[ℝ] TangentSpace I q :=
    (E_s.projection E_u hcompl).toContinuousLinearMap
  have hP_proj : ∀ w : TangentSpace I q, P (P w) = P w := fun w ↦
    Submodule.projection_apply_of_mem_left hcompl (Submodule.projection_apply_mem hcompl w)
  have hP_idem : IsIdempotentElem P := ContinuousLinearMap.ext hP_proj
  have hP_range : P.range = E_s := Submodule.range_projection hcompl
  have hP_ker : P.ker = E_u := Submodule.ker_projection hcompl
  have hP_left : ∀ z ∈ E_s, P z = z := fun z hz ↦
    Submodule.projection_apply_of_mem_left hcompl hz
  have hP_right : ∀ z ∈ E_u, P z = 0 := fun z hz ↦
    Submodule.projection_apply_of_mem_right hcompl hz
  have hsub_Eu : ∀ w : TangentSpace I q, w - P w ∈ E_u := fun w ↦ by
    rw [← hP_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hP_proj, sub_self]
  have hcomm : Commute (-H_op) P := by
    rw [Commute, SemiconjBy]
    ext w
    change (-H_op) (P w) = P ((-H_op) w)
    rw [neg_apply, neg_apply, map_neg, neg_inj]
    have h1 : H_op (P w) ∈ E_s :=
      hH_symm.map_positiveSpectralSubspace_le hn ⟨P w, Submodule.projection_apply_mem hcompl w, rfl⟩
    have h2 : H_op (w - P w) ∈ E_u :=
      hH_symm.map_negativeSpectralSubspace_le hn ⟨w - P w, hsub_Eu w, rfl⟩
    have hw_split : H_op w = H_op (P w) + H_op (w - P w) := by
      rw [← map_add, add_sub_cancel]
    calc H_op (P w) = P (H_op (P w)) := (hP_left _ h1).symm
      _ = P (H_op (P w)) + P (H_op (w - P w)) := by rw [hP_right _ h2, add_zero]
      _ = P (H_op w) := by rw [← map_add, ← hw_split]
  obtain ⟨alpha₀, halpha₀_pos, hs₀, hu₀⟩ := hH_symm.exists_exponential_bounds_spectralSubspaces hn
  obtain ⟨K, rate, _, hrate_pos, hs_proj, hu_proj⟩ :=
    ContinuousLinearMap.IsIdempotentElem.exists_projection_exponential_bounds hP_idem
      (A := -H_op) (C := 1) halpha₀_pos
      (fun t ht w hw ↦ by
        rw [hP_range] at hw
        simpa [ContinuousLinearMap.flow_apply] using hs₀ t ht w hw)
      (fun t ht w hw ↦ by
        rw [hP_ker] at hw
        simpa [ContinuousLinearMap.flow_apply] using hu₀ t ht w hw)
  obtain ⟨r, hr, ρ, hρ, g, _, _, _, _, _, hPg, _, hgraph_eq, _⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt
      (-H_op) P hs_proj hu_proj hrate_pos hP_idem hcomm (n := 1) (by decide)
      hVTq_contAt hVTq0 hVTq_deriv
  set S : Set (TangentSpace I q) := (fun z ↦ z + g z) '' (Set.range P ∩ Metric.closedBall 0 ρ)
  have hEu_ne_bot : E_u ≠ ⊥ := by
    intro hbot
    obtain ⟨W, hW_rank, hW_neg⟩ :=
      TauCeti.exists_negDef_subspace_finrank_eq_manifoldMorseIndex (I := I) (f := F) (x := q)
    have hW_pos : 0 < Module.finrank ℝ W := by omega
    have : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
    obtain ⟨⟨v, hvW⟩, hv_ne⟩ := exists_ne (0 : W)
    have hneg_val : inner ℝ (H_op v) v < 0 := by
      have hpos := hW_neg ⟨v, hvW⟩ hv_ne
      change 0 < -(TauCeti.criticalHessian I F q v v) at hpos
      have hinner : inner ℝ (H_op v) v = TauCeti.criticalHessian I F q v v := by
        dsimp only [H_op, ContinuousLinearMap.comp_apply]
        rw [InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDual_symm_apply]
      linarith
    let b := hH_symm.eigenvectorBasis hn
    have heig_nonneg : ∀ i : Fin n, 0 ≤ hH_symm.eigenvalues hn i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hmem : b i ∈ E_u :=
        (hH_symm.mem_negativeSpectralSubspace_iff hn).mpr fun j hj ↦ by
          have hbij : b.toBasis.repr (b i) j = Finsupp.single i (1 : ℝ) j := by
            rw [← b.coe_toBasis]
            exact congrFun (congrArg DFunLike.coe (b.toBasis.repr_self i)) j
          rw [Finsupp.mem_support_iff, hbij, Finsupp.single_apply] at hj
          split_ifs at hj with hij
          · subst hij
            exact hlt
          · exact (hj rfl).elim
      rw [hbot] at hmem
      exact b.orthonormal.ne_zero i hmem
    let c : Fin n → ℝ := fun i ↦ inner ℝ (b i) v
    have hrepr_v : v = ∑ i, c i • b i := (b.sum_repr' v).symm
    have hHop_v : H_op v = ∑ i, (c i * hH_symm.eigenvalues hn i) • b i := by
      calc H_op v = H_op (∑ i, c i • b i) := by rw [← hrepr_v]
        _ = ∑ i, c i • H_op (b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ map_smul H_op _ _
        _ = ∑ i, (c i * hH_symm.eigenvalues hn i) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hb_eig : H_op (b i) = hH_symm.eigenvalues hn i • b i :=
              hH_symm.apply_eigenvectorBasis hn i
            rw [hb_eig, smul_smul]
    have hinner_nonneg : 0 ≤ inner ℝ (H_op v) v := by
      rw [hHop_v, sum_inner]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [real_inner_smul_left]
      change 0 ≤ (c i * hH_symm.eigenvalues hn i) * c i
      nlinarith [heig_nonneg i, sq_nonneg (c i)]
    linarith
  have hEu_exists : ∃ u₀ : TangentSpace I q, u₀ ≠ 0 ∧ P u₀ = 0 := by
    by_contra hnone
    push Not at hnone
    apply hEu_ne_bot
    rw [eq_bot_iff]
    intro u hu
    by_contra hu0
    exact hnone u hu0 (Submodule.projection_apply_of_mem_right hcompl hu)
  obtain ⟨u₀, hu₀_ne, hPu₀⟩ := hEu_exists
  have hS_int : interior S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let t : ℝ := (ε / 2) / ‖u₀‖
    have ht_pos : 0 < t := div_pos (half_pos hε) hu₀_pos
    let y' : TangentSpace I q := y + t • u₀
    have hy'_mem : y' ∈ S := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      rw [div_mul_cancel₀ _ hu₀_pos.ne']
      exact half_lt_self hε
    obtain ⟨z, ⟨hzP, _⟩, hzy⟩ := interior_subset hy
    obtain ⟨z', ⟨hz'P, _⟩, hzy'⟩ := hy'_mem
    have hPz : P z = z := by
      rcases hzP with ⟨w, rfl⟩
      exact hP_proj w
    have hPz' : P z' = z' := by
      rcases hz'P with ⟨w, rfl⟩
      exact hP_proj w
    have hPy : P y = z := by
      rw [← hzy, map_add, hPz, hPg z, add_zero]
    have hPy' : P y' = z' := by
      rw [← hzy', map_add, hPz', hPg z', add_zero]
    have hPy_eq : P y' = P y := by
      dsimp [y']
      rw [map_add, map_smul, hPu₀, smul_zero, add_zero]
    have hzz' : z = z' := by rw [← hPy, ← hPy', hPy_eq]
    have hy_eq : y = y' := by rw [← hzy, ← hzy', hzz']
    have htu₀ : t • u₀ = 0 := by
      have : y + t • u₀ = y := hy_eq.symm
      simpa using this
    rcases smul_eq_zero.mp htu₀ with ht0 | hu0
    · exact ht_pos.ne' ht0
    · exact hu₀_ne hu0
  have htarget_open : IsOpen (ψ.symm ⁻¹' (extChartAt I q).target) :=
    (isOpen_extChartAt_target q).preimage ψ.symm.continuous
  have hw₀_pre : w₀ ∈ ψ.symm ⁻¹' (extChartAt I q).target := by
    simp only [mem_preimage, w₀, ψ.symm_apply_apply]
    exact mem_extChartAt_target q
  obtain ⟨ε₀, hε₀, hball_ε₀⟩ := Metric.isOpen_iff.mp htarget_open w₀ hw₀_pre
  set δ₀ : ℝ := min (min r (ρ / (‖P‖ + 1))) (ε₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hr (div_pos hρ (by positivity))) (half_pos hε₀)
  have hδ₀_r : δ₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_ρ : ‖P‖ * δ₀ ≤ ρ := by
    have h1 : δ₀ ≤ ρ / (‖P‖ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc ‖P‖ * δ₀ ≤ ‖P‖ * (ρ / (‖P‖ + 1)) := by gcongr
      _ ≤ (‖P‖ + 1) * (ρ / (‖P‖ + 1)) := by gcongr; linarith
      _ = ρ := mul_div_cancel₀ ρ (by positivity)
  have hδ₀_target : ψ.symm '' Metric.closedBall w₀ δ₀ ⊆ (extChartAt I q).target := by
    rintro _ ⟨w, hw, rfl⟩
    apply hball_ε₀
    rw [Metric.mem_ball]
    calc dist w w₀ ≤ δ₀ := Metric.mem_closedBall.mp hw
      _ ≤ ε₀ / 2 := min_le_right _ _
      _ < ε₀ := half_lt_self hε₀
  let K_q : Set M := (extChartAt I q).symm '' (ψ.symm '' Metric.closedBall w₀ δ₀)
  have hKq_compact : IsCompact K_q :=
    ((isCompact_closedBall w₀ δ₀).image ψ.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm q).mono hδ₀_target)
  have hKq_closed : IsClosed K_q := hKq_compact.isClosed
  have hKq_nhds : K_q ∈ 𝓝 q := by
    let V₀ : Set M := (extChartAt I q).source ∩ (extChartAt I q) ⁻¹' (ψ.symm '' Metric.ball w₀ δ₀)
    have hV₀_open : IsOpen V₀ := by
      have himg_open : IsOpen (ψ.symm '' Metric.ball w₀ δ₀) := by
        have himg_eq : ψ.symm '' Metric.ball w₀ δ₀ = ψ ⁻¹' Metric.ball w₀ δ₀ := by
          ext z
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw,
            fun hz ↦ ⟨ψ z, hz, ψ.symm_apply_apply z⟩⟩
        rw [himg_eq]
        exact Metric.isOpen_ball.preimage ψ.continuous
      exact (continuousOn_extChartAt q).isOpen_inter_preimage
        (isOpen_extChartAt_source q) himg_open
    have hq_V₀ : q ∈ V₀ := ⟨mem_extChartAt_source q, ⟨w₀, Metric.mem_ball_self hδ₀_pos,
      ψ.symm_apply_apply _⟩⟩
    have hV₀_sub : V₀ ⊆ K_q := by
      intro x ⟨hx_src, w, hw, hwx⟩
      refine ⟨extChartAt I q x, ⟨w, Metric.ball_subset_closedBall hw, hwx⟩, ?_⟩
      exact (extChartAt I q).left_inv hx_src
    exact mem_nhds_iff.mpr ⟨V₀, hV₀_sub, hV₀_open, hq_V₀⟩
  let L_q : Set M := {x : M | ∀ t ∈ Ici (0 : ℝ), φ t x ∈ K_q}
  have hLq_closed : IsClosed L_q := by
    have hLq_eq : L_q = ⋂ t ∈ Ici (0 : ℝ), (fun x : M ↦ φ t x) ⁻¹' K_q := by
      ext x
      simp [L_q]
    rw [hLq_eq]
    exact isClosed_biInter fun t _ ↦
      hKq_closed.preimage (φ.continuous continuous_const continuous_id)
  -- Any point trapped in `K_q` in forward time lies in the local stable graph `S`.
  have hLq_sub : ∀ x ∈ L_q, ψ (extChartAt I q x) - w₀ ∈ S := by
    intro x hxL
    have hxK : x ∈ K_q := by simpa [L_q] using hxL 0 le_rfl
    have hK_sub_src : K_q ⊆ (extChartAt I q).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (extChartAt I q).map_target (hδ₀_target hz)
    let γ : ℝ → M := fun t ↦ φ t x
    let α : ℝ → E := fun t ↦ extChartAt I q (γ t)
    let y : ℝ → TangentSpace I q := fun t ↦ ψ (α t) - w₀
    have hγ_src : ∀ t ∈ Ici (0 : ℝ), γ t ∈ (extChartAt I q).source := fun t ht ↦
      hK_sub_src (hxL t ht)
    have hγ_curve : IsMIntegralCurveOn γ (-TauCeti.Manifold.mgradient I F) (Ici 0) :=
      (isMIntegralCurve_negGradientFlow hF2 x).isMIntegralCurveOn (Ici 0)
    have hα_curve : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) α V_E (Ici 0) := by
      refine hγ_curve.map_of_mfderiv_eq (f := extChartAt I q)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hsrc_i : γ t ∈ (chartAt H q).source := by
          simpa only [extChartAt_source] using hγ_src t ht
        exact mdifferentiableAt_extChartAt hsrc_i
      · dsimp only [α, V_E]
        exact (VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv
          (-TauCeti.Manifold.mgradient I F) (hγ_src t ht)
          (I.range_eq_univ ▸ Filter.univ_mem)).symm
    have hα_int : IsIntegralCurveOn α (fun _ z ↦ V_E z) (Ici 0) :=
      TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hα_curve
    have hy_int : IsIntegralCurveOn y (fun _ w ↦ V_Tq (w₀ + w)) (Ici 0) := by
      intro t ht
      have hderiv : HasDerivWithinAt (fun s ↦ ψ (α s) - w₀) (ψ (V_E (α t))) (Ici 0) t :=
        (ψ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hα_int t ht)).sub_const w₀
      change HasDerivWithinAt y (V_Tq (w₀ + y t)) (Ici 0) t
      have hV : ψ (V_E (α t)) = V_Tq (w₀ + y t) := by
        dsimp only [y, V_Tq]
        rw [add_comm w₀, sub_add_cancel, ψ.symm_apply_apply]
      exact hV ▸ hderiv
    have hy_maps : MapsTo y (Ici 0) (Metric.closedBall 0 r) := by
      intro t ht
      obtain ⟨z, ⟨w, hw, rfl⟩, hzx⟩ := hxL t ht
      have hαt : α t = ψ.symm w := by
        dsimp only [α, γ]
        rw [← hzx, (extChartAt I q).right_inv (hδ₀_target ⟨w, hw, rfl⟩)]
      have hy_eq : y t = w - w₀ := by simp [y, hαt]
      rw [hy_eq, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hw).trans hδ₀_r
    have hy0_bd : ‖P (y 0)‖ ≤ ρ := by
      have hy0_ball : y 0 ∈ Metric.closedBall 0 δ₀ := by
        obtain ⟨z, ⟨w, hw, rfl⟩, hzx⟩ := hxK
        have hα0 : α 0 = ψ.symm w := by
          dsimp only [α, γ]
          rw [Flow.map_zero_apply, ← hzx, (extChartAt I q).right_inv (hδ₀_target ⟨w, hw, rfl⟩)]
        simpa [y, hα0, dist_eq_norm] using hw
      calc ‖P (y 0)‖ ≤ ‖P‖ * ‖y 0‖ := P.le_opNorm (y 0)
        _ ≤ ‖P‖ * δ₀ := by gcongr; simpa [dist_zero_right] using Metric.mem_closedBall.mp hy0_ball
        _ ≤ ρ := hδ₀_ρ
    have hy0_S : y 0 ∈ S := by
      rw [← hgraph_eq]
      exact ⟨⟨y, hy_int, rfl, hy_maps⟩, hy0_bd⟩
    simpa [y, α, γ] using hy0_S
  have hLq_int : interior L_q = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx_int
    let U := interior L_q
    have hU_sub_src : U ⊆ (extChartAt I q).source := by
      intro z hz
      have hzK : z ∈ K_q := by simpa [L_q] using (interior_subset hz) 0 le_rfl
      rcases hzK with ⟨w, hw, rfl⟩
      exact (extChartAt I q).map_target (hδ₀_target hw)
    have hUe_open : IsOpen ((extChartAt I q) '' U) :=
      isOpen_extChartAt_image_of_subset_source isOpen_interior hU_sub_src
    let e_Tq : E ≃ₜ TangentSpace I q := ψ.toHomeomorph.trans (Homeomorph.addLeft (-w₀))
    have hU_Tq_open : IsOpen (e_Tq '' ((extChartAt I q) '' U)) :=
      e_Tq.isOpen_image.mpr hUe_open
    have hU_Tq_sub : e_Tq '' ((extChartAt I q) '' U) ⊆ S := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hs := hLq_sub z (interior_subset hz)
      simpa [e_Tq, sub_eq_neg_add] using hs
    have hmem_int : e_Tq (extChartAt I q x) ∈ interior S :=
      (interior_maximal hU_Tq_sub hU_Tq_open) ⟨extChartAt I q x, ⟨x, hx_int, rfl⟩, rfl⟩
    rw [hS_int] at hmem_int
    exact hmem_int
  have hLq_meagre : IsMeagre L_q := (hLq_closed.isNowhereDense_iff.mpr hLq_int).isMeagre
  have hstable_sub : φ.stableSet q ⊆ ⋃ n : ℕ, (φ.toHomeomorph (n : ℝ)) ⁻¹' L_q := by
    intro x hx
    rw [Flow.mem_stableSet] at hx
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hx hKq_nhds)
    obtain ⟨n, hn⟩ := exists_nat_ge T
    refine mem_iUnion.mpr ⟨n, fun t ht ↦ ?_⟩
    change φ t (φ (n : ℝ) x) ∈ K_q
    rw [← Flow.map_add]
    have ht0 : (0 : ℝ) ≤ t := ht
    exact hT (t + n) (by linarith)
  have hunion_meagre : IsMeagre (⋃ n : ℕ, (φ.toHomeomorph (n : ℝ)) ⁻¹' L_q) := by
    refine isMeagre_iUnion fun n ↦ ?_
    let hn_homeo := φ.toHomeomorph (n : ℝ)
    have hcl : IsClosed (hn_homeo ⁻¹' L_q) := hLq_closed.preimage hn_homeo.continuous
    have hint : interior (hn_homeo ⁻¹' L_q) = ∅ := by
      rw [← hn_homeo.preimage_interior, hLq_int, preimage_empty]
    exact (hcl.isNowhereDense_iff.mpr hint).isMeagre
  exact Filter.mem_of_superset hunion_meagre (compl_subset_compl.mpr hstable_sub)

end StableMeagre

section HigherDim

open scoped ENNReal

/-- On any closed connected boundaryless smooth manifold `M` with `dim M ≥ 2` equipped with a
compatible metric and a `C¹` Riemannian metric, every smooth Morse function `F : M → ℝ` admits two
distinct critical points `p ≠ q` and two continuous negative gradient trajectories `γ₁, γ₂ : ℝ → M`
with disjoint ranges solving `γᵢ'(t) = -∇_g F(γᵢ(t))` with
`φ¹(γᵢ(t)) = γᵢ(t + 1)`, `γᵢ(-∞) = p`, `γᵢ(+∞) = q`, and
strict decrease of `F ∘ γᵢ`. -/
theorem exists_two_connecting_trajectories_of_isMorse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hE : 2 ≤ Module.finrank ℝ E) {F : M → ℝ} (hF : TauCeti.IsMorse I F) :
    ∃ (p q : M) (γ₁ γ₂ : ℝ → M),
      p ∈ TauCeti.criticalPoints I F ∧
      q ∈ TauCeti.criticalPoints I F ∧
      p ≠ q ∧
      IsMIntegralCurve γ₁ (-TauCeti.Manifold.mgradient I F) ∧
      IsMIntegralCurve γ₂ (-TauCeti.Manifold.mgradient I F) ∧
      Continuous γ₁ ∧ Continuous γ₂ ∧
      (∀ t : ℝ, negGradientFlow_timeOne I (hF.contMDiff.of_le (by norm_cast)) (γ₁ t) =
        γ₁ (t + 1)) ∧
      (∀ t : ℝ, negGradientFlow_timeOne I (hF.contMDiff.of_le (by norm_cast)) (γ₂ t) =
        γ₂ (t + 1)) ∧
      Tendsto γ₁ atBot (𝓝 p) ∧ Tendsto γ₁ atTop (𝓝 q) ∧
      Tendsto γ₂ atBot (𝓝 p) ∧ Tendsto γ₂ atTop (𝓝 q) ∧
      StrictAnti (F ∘ γ₁) ∧ StrictAnti (F ∘ γ₂) ∧
      Disjoint (Set.range γ₁) (Set.range γ₂) := by
  classical
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  set f := negGradientFlow_timeOne I hF2
  have hp_cnt := hF.criticalCount_finrank_ne_zero
  rw [TauCeti.criticalCount_def, Set.encard_ne_zero] at hp_cnt
  obtain ⟨p, hp_crit, hp_idx⟩ := hp_cnt
  have hWu_open : IsOpen (φ.unstableSet p) :=
    isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hF hp_crit hp_idx
  have hp_Wu : p ∈ φ.unstableSet p := by
    rw [Flow.mem_unstableSet]
    have hconst : ∀ t : ℝ, φ t p = p := (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp_crit
    simp only [hconst]
    exact tendsto_const_nhds
  have hWu_not_meagre : ¬ IsMeagre (φ.unstableSet p) :=
    not_isMeagre_of_isOpen hWu_open ⟨p, hp_Wu⟩
  let C_ge1 : Set M := {q ∈ TauCeti.criticalPoints I F | 1 ≤ TauCeti.manifoldMorseIndex I F q}
  have hC_ge1_fin : C_ge1.Finite := hF.finite_criticalPoints.subset fun _ h ↦ h.1
  have hunion_meagre : IsMeagre (⋃ q ∈ C_ge1, φ.stableSet q) :=
    isMeagre_biUnion hC_ge1_fin.countable fun q hq ↦
      isMeagre_stableSet_of_one_le_manifoldMorseIndex I hF hq.1 hq.2
  have hx₁_ex : ∃ x₁ ∈ φ.unstableSet p, x₁ ∉ ⋃ q ∈ C_ge1, φ.stableSet q := by
    by_contra hnone
    push Not at hnone
    exact hWu_not_meagre (Filter.mem_of_superset hunion_meagre (compl_subset_compl.mpr hnone))
  obtain ⟨x₁, hx₁_Wu, hx₁_not⟩ := hx₁_ex
  obtain ⟨q, hq_crit, hx₁_top⟩ := exists_tendsto_atTop_negGradientFlow hF x₁
  have hx₁_Ws : x₁ ∈ φ.stableSet q := Flow.mem_stableSet.mpr hx₁_top
  have hq_idx : TauCeti.manifoldMorseIndex I F q = 0 := by
    by_contra hne0
    exact hx₁_not (mem_biUnion ⟨hq_crit, Nat.pos_of_ne_zero hne0⟩ hx₁_Ws)
  have hpq : p ≠ q := fun h ↦ by
    rw [h] at hp_idx
    omega
  have hWs_open : IsOpen (φ.stableSet q) :=
    isOpen_stableSet_of_manifoldMorseIndex_eq_zero hF hq_crit hq_idx
  let U : Set M := φ.unstableSet p ∩ φ.stableSet q
  have hU_open : IsOpen U := hWu_open.inter hWs_open
  have hx₁_U : x₁ ∈ U := ⟨hx₁_Wu, hx₁_Ws⟩
  have hU_ncrit : ∀ x ∈ U, x ∉ TauCeti.criticalPoints I F := by
    intro x ⟨hx_u, hx_s⟩ hxc
    have hconst : ∀ t : ℝ, φ t x = x := (forall_negGradientFlow_eq_self_iff hF2 x).mpr hxc
    rw [Flow.mem_unstableSet] at hx_u
    rw [Flow.mem_stableSet] at hx_s
    simp only [hconst] at hx_u hx_s
    exact hpq ((tendsto_nhds_unique hx_u tendsto_const_nhds).trans
      (tendsto_nhds_unique hx_s tendsto_const_nhds).symm)
  let γ₁ : ℝ → M := fun t ↦ φ t x₁
  let B : Set M := U ∩ (extChartAt I x₁).source
  have hB_open : IsOpen B := hU_open.inter (isOpen_extChartAt_source x₁)
  have hx₁_B : x₁ ∈ B := ⟨hx₁_U, mem_extChartAt_source x₁⟩
  let V_E : Set E := (extChartAt I x₁) '' B
  have hVE_open : IsOpen V_E :=
    isOpen_extChartAt_image_of_subset_source hB_open inter_subset_right
  have hVE_ne : V_E.Nonempty := ⟨extChartAt I x₁ x₁, mem_image_of_mem _ hx₁_B⟩
  let T₁ : Set ℝ := γ₁ ⁻¹' B
  let ψ_E : ℝ → E := (extChartAt I x₁) ∘ γ₁
  have hψ_diff : DifferentiableOn ℝ ψ_E T₁ := by
    intro t ht
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ) I γ₁ t :=
      ((contMDiff_negGradientFlow_orbit hF2 x₁).mdifferentiable one_ne_zero) t
    have hchart_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₁) (γ₁ t) :=
      mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ht.2)
    exact (hchart_mdiff.comp t hγ_mdiff).differentiableAt.differentiableWithinAt
  have hdim_lt : dimH T₁ < (Module.finrank ℝ E : ℝ≥0∞) := by
    calc dimH T₁ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ T₁)
      _ = ((1 : ℕ) : ℝ≥0∞) := by simp [Real.dimH_univ]
      _ < (Module.finrank ℝ E : ℝ≥0∞) := Nat.cast_lt.mpr (by omega)
  have hdense : Dense (ψ_E '' T₁)ᶜ :=
    hψ_diff.dense_compl_image_of_dimH_lt_finrank hdim_lt
  obtain ⟨z₂, hz₂_VE, hz₂_compl⟩ := hdense.inter_open_nonempty V_E hVE_open hVE_ne
  obtain ⟨x₂, hx₂_B, hx₂_eq⟩ := hz₂_VE
  have hx₂_U : x₂ ∈ U := hx₂_B.1
  have hx₂_not_range : x₂ ∉ Set.range γ₁ := by
    rintro ⟨t, rfl⟩
    apply hz₂_compl
    exact ⟨t, hx₂_B, hx₂_eq⟩
  let γ₂ : ℝ → M := fun t ↦ φ t x₂
  have hstep : ∀ x : M, ∀ t : ℝ, f (φ t x) = φ (t + 1) x := fun x t ↦ by
    dsimp only [f]
    rw [negGradientFlow_timeOne_apply, ← Flow.map_add, add_comm 1 t]
  have hdisj : Disjoint (Set.range γ₁) (Set.range γ₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, h⟩
    apply hx₂_not_range
    refine ⟨t₁ - t₂, ?_⟩
    dsimp only [γ₁, γ₂] at h ⊢
    calc φ (t₁ - t₂) x₁ = φ (-t₂ + t₁) x₁ := by ring_nf
      _ = φ (-t₂) (φ t₁ x₁) := Flow.map_add φ (-t₂) t₁ x₁
      _ = φ (-t₂) (φ t₂ x₂) := by rw [h]
      _ = x₂ := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  refine ⟨p, q, γ₁, γ₂, hp_crit, hq_crit, hpq,
    isMIntegralCurve_negGradientFlow hF2 x₁,
    isMIntegralCurve_negGradientFlow hF2 x₂,
    φ.continuous continuous_id continuous_const,
    φ.continuous continuous_id continuous_const,
    hstep x₁, hstep x₂,
    Flow.mem_unstableSet.mp hx₁_U.1, Flow.mem_stableSet.mp hx₁_U.2,
    Flow.mem_unstableSet.mp hx₂_U.1, Flow.mem_stableSet.mp hx₂_U.2,
    strictAnti_comp_negGradientFlow_of_notMem_criticalPoints hF2 (hU_ncrit x₁ hx₁_U),
    strictAnti_comp_negGradientFlow_of_notMem_criticalPoints hF2 (hU_ncrit x₂ hx₂_U),
    hdisj⟩

end HigherDim

end Papers.arxiv_2503_09745


