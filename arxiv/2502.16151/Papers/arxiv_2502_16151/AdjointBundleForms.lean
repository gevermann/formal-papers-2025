module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Connections
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap

/-!
# Adjoint-Bundle Isomorphism and Connection Identification

Formalization of the adjoint-bundle isomorphism (`Theorem \ref{curvatureadjointbundle}`) and
connection-space identifications from Section 2 of Borsboom and Posthuma (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex`):

* `adjointLieFormEquivHorizontalAdForm` (`Theorem \ref{curvatureadjointbundle}`,
  `SciPostversion2__1_.tex:215-217`): the canonical linear isomorphism
  `AdjointLieForm IB IG G P k ≃ₗ[ℝ] HorizontalAdForm IB IG G P k` induced by `π^*`.
* `principalConnectionEquivAdjointLieFormOfRef` and `principalConnectionTangentEquivOfRef`:
  identifying `Conn(P)` and `T Conn(P)` with `Ω¹(B, Ad(P))` and `Ω¹(B, Ad(P))²` relative to a
  reference connection (`SciPostversion2__1_.tex:219, 221`).
* `adjointLieFormEquivSmoothFormOfComm` (`SciPostversion2__1_.tex:219-220`): canonical
  trivialization of `Ω^k(B, Ad(P))` for abelian structure groups.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric MulOpposite Set TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2502_16151

/-! ### Adjoint-Bundle Isomorphism (`Theorem \ref{curvatureadjointbundle}`) and Non-Vacuity -/

section AdjointBundleIsomorphism

variable {EB HB B EG HG : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

private noncomputable def adjointFormPullbackRaw {k : ℕ} (α : AdjointLieForm IB IG G P k) :
    RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k :=
  fun x ↦
    let x₀ := (ManifoldTotalSpace.homeomorph G P).symm x
    (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
      x₀.2).symm.toContinuousLinearMap.compContinuousAlternatingMap
      ((α.1 x₀.proj).compContinuousLinearMap (mfderiv (IB.prod IG) IB totalProj x))

omit [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem adjointFormPullbackRaw_apply {k : ℕ} (α : AdjointLieForm IB IG G P k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    adjointFormPullbackRaw α x v =
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
        ((ManifoldTotalSpace.homeomorph G P).symm x).2).symm
        (α.1 ((ManifoldTotalSpace.homeomorph G P).symm x).proj
          (fun i ↦ mfderiv (IB.prod IG) IB totalProj x (v i))) := rfl

omit [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem adjointFormPullbackRaw_isHorizontalAd {k : ℕ}
    (α : AdjointLieForm IB IG G P k) :
    IsHorizontalForm (adjointFormPullbackRaw α) ∧
      IsRightEquivariantForm (adjointFormPullbackRaw α) := by
  rw [isHorizontalForm_def, isRightEquivariantForm_def]
  refine ⟨fun x v ⟨i, hi⟩ ↦ ?_, fun h x v ↦ ?_⟩
  · have h0 : mfderiv (IB.prod IG) IB totalProj x (v i) = 0 :=
      LinearMap.mem_ker.mp (isVerticalTangent_iff.mp hi)
    rw [adjointFormPullbackRaw_apply]
    have hm0 : α.1 ((ManifoldTotalSpace.homeomorph G P).symm x).proj
        (fun j ↦ mfderiv (IB.prod IG) IB totalProj x (v j)) = 0 :=
      (α.1 ((ManifoldTotalSpace.homeomorph G P).symm x).proj).map_coord_zero i h0
    rw [hm0, map_zero]
  · let y := op h • x
    let x₀ := (ManifoldTotalSpace.homeomorph G P).symm x
    let y₀ := (ManifoldTotalSpace.homeomorph G P).symm y
    have hy₀ : y₀ = ⟨x₀.proj, op h • x₀.2⟩ := by
      have hx : x = ManifoldTotalSpace.homeomorph G P x₀ := (Homeomorph.apply_symm_apply _ x).symm
      calc (ManifoldTotalSpace.homeomorph G P).symm (op h • x)
          = (ManifoldTotalSpace.homeomorph G P).symm
              (op h • ManifoldTotalSpace.homeomorph G P x₀) := by rw [← hx]
        _ = (ManifoldTotalSpace.homeomorph G P).symm
              (ManifoldTotalSpace.homeomorph G P ⟨x₀.proj, op h • x₀.2⟩) := by
              rw [ManifoldTotalSpace.smul_homeomorph]
        _ = ⟨x₀.proj, op h • x₀.2⟩ := Homeomorph.symm_apply_apply _ _
    have hcomp : (totalProj (G := G) (P := P) ∘ fun z : ManifoldTotalSpace G P ↦ op h • z) =
        totalProj := funext (totalProj_op_smul h)
    have hsmul : ContMDiff (IB.prod IG) (IB.prod IG) ∞
        (fun z : ManifoldTotalSpace G P ↦ op h • z) :=
      contMDiff_const_smul (I := IB.prod IG) (M := ManifoldTotalSpace G P) (n := ∞) (op h)
    have hmf (i : Fin k) :
        mfderiv (IB.prod IG) IB totalProj y
          (mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op h • z) x (v i)) =
          mfderiv (IB.prod IG) IB totalProj x (v i) := by
      rw [← mfderiv_comp_apply_of_eq x ((contMDiff_totalProj y).mdifferentiableAt (by simp))
        ((hsmul.mdifferentiable (by simp)) x) rfl (v i), hcomp]
    apply (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G y₀.2).injective
    have hL : (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G y₀.2)
        (TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun z ↦ op h • z)
          (adjointFormPullbackRaw α) x v) =
        α.1 y₀.proj (fun i ↦ mfderiv (IB.prod IG) IB totalProj y
          (mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op h • z) x (v i))) := by
      rw [TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG),
        adjointFormPullbackRaw_apply]
      exact (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G y₀.2).apply_symm_apply _
    have hR : ∀ {b₁ b₂ : B} (p₁ : P b₁) (hb : b₁ = x₀.proj) (hb₂ : b₂ = x₀.proj)
        (hp : hb ▸ p₁ = op h • x₀.2)
        (w₁ : Fin k → TangentSpace IB b₁) (w₂ : Fin k → TangentSpace IB b₂)
        (hw : ∀ i, (hb.trans hb₂.symm) ▸ w₁ i = w₂ i),
        α.1 b₁ w₁ =
          (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G p₁)
            (h⁻¹ • (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G x₀.2).symm
              (α.1 b₂ w₂)) := by
      rintro _ _ p₁ rfl rfl rfl w₁ w₂ hw
      rw [TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply,
        TauCeti.AssociatedBundle.mk_smul, smul_inv_smul,
        ← TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ),
        (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G x₀.2).apply_symm_apply]
      exact congrArg (α.1 x₀.proj) (funext hw)
    have hy₀_proj : y₀.proj = x₀.proj := by rw [hy₀]
    refine hL.trans (hR y₀.2 hy₀_proj rfl ?_ _
      (fun i ↦ mfderiv (IB.prod IG) IB totalProj x (v i)) fun i ↦ ?_)
    · have haux : ∀ {b₀ : B} {p₀ : P b₀} {q : TotalSpace G P} (hq : q = ⟨b₀, p₀⟩)
          (hb : q.proj = b₀), hb ▸ q.2 = p₀ := by
        intro _ _ _ hq hb; cases hq; cases hb; rfl
      exact haux hy₀ hy₀_proj
    · have htriv : ∀ {b₁ b₂ : B} (u₁ : TangentSpace IB b₁) (u₂ : TangentSpace IB b₂)
          (heq : b₁ = b₂), (u₁ : EB) = (u₂ : EB) → heq ▸ u₁ = u₂ := by
        rintro _ _ u₁ u₂ rfl hu; exact hu
      exact htriv _ _ _ (hmf i)

private theorem adjointFormPullbackRaw_isSmoothForm [FiniteDimensional ℝ EB] {k : ℕ}
    (α : AdjointLieForm IB IG G P k) :
    IsSmoothForm (IB.prod IG) ∞ (adjointFormPullbackRaw α) := by
  have : ContMDiffVectorBundle ∞ (AdjointLieFiber IG G)
      (AssociatedBundle G P (AdjointLieFiber IG G)) IB :=
    adjointLieBundleContMDiffVectorBundle IB IG G P
  refine TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun x w ↦ ?_
  let b₀ : B := ((ManifoldTotalSpace.homeomorph G P).symm x).proj
  let e := trivializationAt G P b₀
  let eAdj := trivializationAt (AdjointLieFiber IG G)
    (AssociatedBundle G P (AdjointLieFiber IG G)) b₀
  let eT := trivializationAt (EB × EG) (TangentSpace (IB.prod IG)) x
  let U : Fin k → (y : ManifoldTotalSpace G P) → TangentSpace IB (totalProj y) :=
    fun i y ↦ mfderiv (IB.prod IG) IB totalProj y (eT.symmL ℝ y (w i))
  have hU (i : Fin k) : ContMDiffAt (IB.prod IG) IB.tangent ∞
      (fun y ↦ TotalSpace.mk' EB (totalProj y) (U i y)) x :=
    ((contMDiff_totalProj.contMDiff_tangentMap (n := ∞) le_rfl).contMDiffAt
      (x := TotalSpace.mk' (EB × EG) x (eT.symmL ℝ x (w i)))).comp x
      (contMDiffAt_trivializationAt_tangent_symmL (IB.prod IG) x (w i))
  have hα_comp :=
    ((TauCeti.isSmoothBundleForm_def ∞ _).mp
      (TauCeti.mem_smoothBundleForms.mp α.2)).contMDiffAt.comp x
      (contMDiff_totalProj (IB := IB) (IG := IG) (G := G) (P := P) x)
  have heval_bun := hα_comp.continuousAlternatingMap_bundle_apply hU
  have heval_triv : ContMDiffAt (IB.prod IG) 𝓘(ℝ, AdjointLieFiber IG G) ∞
      (fun y ↦ (eAdj ⟨totalProj y, α.1 (totalProj y) (fun i ↦ U i y)⟩).2) x := by
    have hmem : (⟨totalProj x, α.1 (totalProj x) (fun i ↦ U i x)⟩ :
        TotalSpace (AdjointLieFiber IG G) (AssociatedBundle G P (AdjointLieFiber IG G))) ∈
        eAdj.source := by
      rw [eAdj.mem_source, TauCeti.AssociatedBundle.baseSet_trivializationAt, totalProj_apply]
      exact mem_baseSet_trivializationAt G P b₀
    exact (contMDiff_snd (I := IB) (J := 𝓘(ℝ, AdjointLieFiber IG G))
        (M := B) (N := AdjointLieFiber IG G)).contMDiffAt.comp x
      ((eAdj.contMDiffOn.contMDiffAt (eAdj.open_source.mem_nhds hmem)).comp x heval_bun)
  have hcoord_inv : ContMDiffAt (IB.prod IG) IG ∞
      (fun y ↦ (e ((ManifoldTotalSpace.homeomorph G P).symm y)).2⁻¹) x :=
    (ManifoldTotalSpace.contMDiffAt_trivializationAt_snd ∞ IB IG x).inv
  refine (hcoord_inv.smul heval_triv).congr_of_eventuallyEq ?_
  filter_upwards [((contMDiff_totalProj (IB := IB) (IG := IG) (G := G)
      (P := P)).continuous.continuousAt (x := x))
    (e.open_baseSet.mem_nhds (by rw [totalProj_apply]; exact mem_baseSet_trivializationAt G P b₀))]
    with y hy
  let y₀ := (ManifoldTotalSpace.homeomorph G P).symm y
  have hy₀ : y₀.proj ∈ e.baseSet := (totalProj_apply y) ▸ hy
  have hmk : TauCeti.AssociatedBundle.mk G y₀.2
      (adjointFormPullbackRaw α y (eT.symmL ℝ y ∘ w)) =
      α.1 y₀.proj (fun i ↦ mfderiv (IB.prod IG) IB totalProj y (eT.symmL ℝ y (w i))) := by
    rw [adjointFormPullbackRaw_apply,
      ← TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ)]
    exact (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G y₀.2).apply_symm_apply _
  have htriv_snd : (eAdj ⟨totalProj y, α.1 (totalProj y) (fun i ↦ U i y)⟩).2 =
      (e ⟨y₀.proj, y₀.2⟩).2 • adjointFormPullbackRaw α y (eT.symmL ℝ y ∘ w) := by
    have hpair : (⟨totalProj y, α.1 (totalProj y) (fun i ↦ U i y)⟩ :
        TotalSpace (AdjointLieFiber IG G) (AssociatedBundle G P (AdjointLieFiber IG G))) =
        ⟨y₀.proj, TauCeti.AssociatedBundle.mk G y₀.2
          (adjointFormPullbackRaw α y (eT.symmL ℝ y ∘ w))⟩ := by
      have haux : ∀ (b₁ b₂ : B) (hb : b₁ = b₂) (u₁ : Fin k → TangentSpace IB b₁)
          (u₂ : Fin k → TangentSpace IB b₂) (hu : ∀ i, hb ▸ u₁ i = u₂ i)
          (z₂ : AssociatedBundle G P (AdjointLieFiber IG G) b₂),
          α.1 b₂ u₂ = z₂ →
          (⟨b₁, α.1 b₁ u₁⟩ : TotalSpace (AdjointLieFiber IG G)
            (AssociatedBundle G P (AdjointLieFiber IG G))) = ⟨b₂, z₂⟩ := by
        rintro _ _ rfl u₁ u₂ hu _ rfl
        exact congrArg (TotalSpace.mk _) (congrArg (α.1 _) (funext hu))
      have htriv : ∀ {b₁ b₂ : B} (v₁ : TangentSpace IB b₁) (v₂ : TangentSpace IB b₂)
          (heq : b₁ = b₂), (v₁ : EB) = (v₂ : EB) → heq ▸ v₁ = v₂ := by
        rintro _ _ _ _ rfl hv; exact hv
      exact haux (totalProj y) y₀.proj (totalProj_apply y) _ _
        (fun i ↦ htriv _ _ _ rfl) _ hmk.symm
    rw [hpair, TauCeti.AssociatedBundle.trivializationAt_mk_snd hy₀ y₀.2]
  change adjointFormPullbackRaw α y (eT.symmL ℝ y ∘ w) =
    (e y₀).2⁻¹ • (eAdj ⟨totalProj y, α.1 (totalProj y) (fun i ↦ U i y)⟩).2
  rw [htriv_snd, TotalSpace.eta, inv_smul_smul]

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EG]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem horizontalForm_apply_eq_of_vertical_sub {k : ℕ}
    {η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) (AdjointLieFiber IG G) k}
    (hhor : IsHorizontalForm η)
    {x : ManifoldTotalSpace G P} {v w : Fin k → TangentSpace (IB.prod IG) x}
    (hvert : ∀ i, IsVerticalTangent (IB := IB) x (w i - v i)) :
    η x w = η x v := by
  rw [isHorizontalForm_def] at hhor
  have hsplit : w = v + (w - v) := (add_sub_cancel _ _).symm
  change (η x).toContinuousMultilinearMap.toMultilinearMap w =
    (η x).toContinuousMultilinearMap.toMultilinearMap v
  rw [hsplit, (η x).toContinuousMultilinearMap.toMultilinearMap.map_add_univ,
    Finset.sum_eq_single Finset.univ]
  · simp [Finset.piecewise_univ]
  · intro s _ hs
    have ⟨j, hj⟩ : ∃ j, j ∉ s := by by_contra! h; exact hs (Finset.eq_univ_iff_forall.mpr h)
    exact hhor x _ ⟨j, by simp [Finset.piecewise, hj, hvert j]⟩
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def adjointFormDescentRaw {k : ℕ}
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k) (b : B) :
    TangentSpace IB b [⋀^Fin k]→L[ℝ] AssociatedBundle G P (AdjointLieFiber IG G) b :=
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  let t := trivializationAt G P b
  let σ : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y 1⟩
  (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
    (t.symm b 1)).toContinuousLinearMap.compContinuousAlternatingMap
    ((η.1.1 (σ b)).compContinuousLinearMap (mfderiv IB (IB.prod IG) σ b))

omit [FiniteDimensional ℝ EG] in
private theorem adjointFormDescentRaw_eq_of_section {k : ℕ}
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k)
    {b : B} (p : P b) {s : B → ManifoldTotalSpace G P}
    (hs_proj : ∀ᶠ y in nhds b, totalProj (s y) = y)
    (hs_b : s b = ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
    (hs_diff : MDifferentiableAt IB (IB.prod IG) s b)
    (u : Fin k → TangentSpace IB b) :
    adjointFormDescentRaw η b u =
      TauCeti.AssociatedBundle.mk G p
        (η.1.1 (s b) (fun i ↦ mfderiv IB (IB.prod IG) s b (u i))) := by
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  obtain ⟨hη_hor, hη_eq⟩ := (isHorizontalAdForm_def η.1).mp ((mem_horizontalAdForms_iff η.1).mp η.2)
  rw [isRightEquivariantForm_def] at hη_eq
  let t := trivializationAt G P b
  have hb : b ∈ t.baseSet := mem_baseSet_trivializationAt G P b
  let σ : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y 1⟩
  have hσ : ContMDiffAt IB (IB.prod IG) ∞ σ b :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (IB := IB) (IF := IG) b
      (1 : G)
  let g : G := TauCeti.PrincipalBundle.division G p (t.symm b 1)
  have hp_eq : t.symm b 1 = op g • p :=
    (TauCeti.PrincipalBundle.smul_division p (t.symm b 1)).symm
  let s_g : B → ManifoldTotalSpace G P := fun y ↦ op g • s y
  have hσ_b : s_g b = σ b := by
    change op g • s b = σ b
    rw [hs_b, ManifoldTotalSpace.smul_homeomorph]
    exact congrArg (ManifoldTotalSpace.homeomorph G P) (congrArg (TotalSpace.mk b) hp_eq.symm)
  have hsg_diff : MDifferentiableAt IB (IB.prod IG) s_g b :=
    ((contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp) (s b)).comp
      b hs_diff
  have hproj_σ : ∀ᶠ y in nhds b, totalProj (σ y) = y := by
    filter_upwards [t.open_baseSet.mem_nhds hb] with y _; exact totalProj_homeomorph _
  have hproj_sg : ∀ᶠ y in nhds b, totalProj (s_g y) = y := by
    filter_upwards [hs_proj] with y hy; rw [totalProj_op_smul, hy]
  have hsect_eq : ∀ (q : ManifoldTotalSpace G P) (hq : σ b = q)
      (w : Fin k → TangentSpace (IB.prod IG) q),
      (∀ i, mfderiv (IB.prod IG) IB totalProj q (w i) = u i) →
      η.1.1 (σ b) (fun i ↦ mfderiv IB (IB.prod IG) σ b (u i)) = η.1.1 q w := by
    rintro _ rfl w hw
    exact (horizontalForm_apply_eq_of_vertical_sub hη_hor fun i ↦
      isVerticalTangent_iff.mpr (LinearMap.mem_ker.mpr
        ((LinearMap.map_sub _ _ _).trans (sub_eq_zero.mpr
          ((hw i).trans (mfderiv_totalProj_section_apply
            (hσ.mdifferentiableAt (by simp)) hproj_σ (u i)).symm))))).symm
  have hpush (i : Fin k) : mfderiv (IB.prod IG) IB totalProj (s_g b)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op g • z) (s b)
        (mfderiv IB (IB.prod IG) s b (u i))) = u i := by
    rw [← mfderiv_comp_apply_of_eq b
      (((contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp)) (s b))
      hs_diff rfl (u i)]
    exact mfderiv_totalProj_section_apply hsg_diff hproj_sg (u i)
  have hη_equiv : η.1.1 (s_g b) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op g • z) (s b)
      (mfderiv IB (IB.prod IG) s b (u i))) =
      g⁻¹ • η.1.1 (s b) (fun i ↦ mfderiv IB (IB.prod IG) s b (u i)) := by
    rw [← TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG)
      (fun w : ManifoldTotalSpace G P ↦ op g • w) η.1.1 (s b) _]
    exact hη_eq g (s b) _
  have hdesc : adjointFormDescentRaw η b u =
      TauCeti.AssociatedBundle.mk G (t.symm b 1)
        (η.1.1 (σ b) (fun i ↦ mfderiv IB (IB.prod IG) σ b (u i))) :=
    TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ) (t.symm b 1) _
  rw [hdesc, hsect_eq (s_g b) hσ_b.symm _ hpush, hη_equiv, hp_eq,
    TauCeti.AssociatedBundle.mk_smul, smul_inv_smul]

private theorem adjointFormDescentRaw_isSmooth [FiniteDimensional ℝ EB] {k : ℕ}
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k) :
    ContMDiff IB (IB.prod 𝓘(ℝ, EB [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G) b
        (adjointFormDescentRaw η b)) := by
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  intro b₀
  rw [contMDiffAt_section_iff]
  simp only [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
  intro w
  let t₀ := trivializationAt G P b₀
  let eTB := trivializationAt EB (TangentSpace IB) b₀
  let σ₀ : B → ManifoldTotalSpace G P :=
    fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, t₀.symm b 1⟩
  let U : Fin k → (b : B) → TangentSpace (IB.prod IG) (σ₀ b) :=
    fun i b ↦ mfderiv IB (IB.prod IG) σ₀ b (eTB.symmL ℝ b (w i))
  have hσ₀_at : ContMDiffAt IB (IB.prod IG) ∞ σ₀ b₀ :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (IB := IB) (IF := IG)
      b₀ (1 : G)
  have hU (i : Fin k) : ContMDiffAt IB (IB.prod IG).tangent ∞
      (fun b ↦ TotalSpace.mk' (EB × EG) (σ₀ b) (U i b)) b₀ :=
    (hσ₀_at.contMDiffAt_tangentMap (m := ∞) le_rfl).comp b₀
      (contMDiffAt_trivializationAt_tangent_symmL IB b₀ (w i))
  have hη_comp :=
    ((TauCeti.isSmoothBundleForm_def ∞ η.1.1).mp
      (TauCeti.mem_smoothBundleForms.mp η.1.2)).contMDiffAt.comp b₀ hσ₀_at
  have hev_bun := hη_comp.continuousAlternatingMap_bundle_apply hU
  have hev_triv : ContMDiffAt IB 𝓘(ℝ, AdjointLieFiber IG G) ∞
      (fun b ↦ η.1.1 (σ₀ b) (fun i ↦ U i b)) b₀ :=
    ((Bundle.contMDiffAt_totalSpace_iff.mp hev_bun).2).congr_of_eventuallyEq (.of_forall fun b ↦ by
      simp [Bundle.Trivial.eq_trivialization])
  refine hev_triv.congr_of_eventuallyEq ?_
  filter_upwards [t₀.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P b₀)] with b hb
  have hproj : ∀ᶠ y in nhds b, totalProj (σ₀ y) = y := by
    filter_upwards [t₀.open_baseSet.mem_nhds hb] with y _; exact totalProj_homeomorph _
  have hdiff : MDifferentiableAt IB (IB.prod IG) σ₀ b := by
    have hmem_tgt : (b, (1 : G)) ∈ t₀.target := t₀.mem_target.mpr hb
    have hcOn : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞
        (fun p : B × G ↦ ManifoldTotalSpace.homeomorph G P (t₀.toOpenPartialHomeomorph.symm p))
        (b, (1 : G)) :=
      (ManifoldTotalSpace.contMDiffOn_trivialization_symm (n := ∞) (IB := IB) (IF := IG)
        t₀).contMDiffAt (t₀.open_target.mem_nhds hmem_tgt)
    have hpair : ContMDiffAt IB (IB.prod IG) ∞ (fun y : B ↦ (y, (1 : G))) b :=
      (contMDiffAt_id (I := IB) (n := ∞)).prodMk (contMDiffAt_const (I := IB) (I' := IG) (c := 1))
    refine ((hcOn.comp b hpair).congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
    filter_upwards [t₀.open_baseSet.mem_nhds hb] with y hy
    exact congrArg (ManifoldTotalSpace.homeomorph G P) (t₀.mk_symm hy 1)
  change (trivializationAt (EB [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G)
    (fun x ↦ TangentSpace IB x [⋀^Fin k]→L[ℝ] AssociatedBundle G P (AdjointLieFiber IG G) x) b₀
      ⟨b, adjointFormDescentRaw η b⟩).2 w = η.1.1 (σ₀ b) (fun i ↦ U i b)
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  change (trivializationAt (AdjointLieFiber IG G)
      (AssociatedBundle G P (AdjointLieFiber IG G)) b₀).continuousLinearMapAt ℝ b
      (adjointFormDescentRaw η b (eTB.symmL ℝ b ∘ w)) = _
  have hb_adj : b ∈ (trivializationAt (AdjointLieFiber IG G)
      (AssociatedBundle G P (AdjointLieFiber IG G)) b₀).baseSet := by
    rw [TauCeti.AssociatedBundle.baseSet_trivializationAt]; exact hb
  rw [Trivialization.continuousLinearMapAt_apply,
    Trivialization.coe_linearMapAt_of_mem _ hb_adj,
    adjointFormDescentRaw_eq_of_section η (t₀.symm b 1) hproj rfl hdiff]
  dsimp only
  rw [TauCeti.AssociatedBundle.trivializationAt_mk_snd hb,
    congrArg Prod.snd (trivializationAt_apply_mk_symm hb 1), one_smul]
  rfl

variable [FiniteDimensional ℝ EB]

/-- **Theorem `\label{curvatureadjointbundle}` (`SciPostversion2__1_.tex:215-217`)**: For every
principal `G`-bundle `π : P → B`, the space `Ω^k(B, Ad(P))` of smooth adjoint-bundle-valued
`k`-forms is canonically linearly isomorphic to `Ω^k_hor(P, 𝔤)^Ad` via pullback along `π`. -/
def adjointLieFormEquivHorizontalAdForm (k : ℕ) :
    AdjointLieForm IB IG G P k ≃ₗ[ℝ]
      HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k :=
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  { toFun := fun α ↦
      ⟨⟨adjointFormPullbackRaw α,
          TauCeti.IsSmoothForm.mem_smoothBundleForms (adjointFormPullbackRaw_isSmoothForm α)⟩,
        (mem_horizontalAdForms_iff _).mpr ((isHorizontalAdForm_def _).mpr
          (adjointFormPullbackRaw_isHorizontalAd α))⟩
    invFun := fun η ↦
      ⟨adjointFormDescentRaw η,
        TauCeti.mem_smoothBundleForms.mpr
          ((TauCeti.isSmoothBundleForm_def ∞ _).mpr (adjointFormDescentRaw_isSmooth η))⟩
    map_add' := fun α₁ α₂ ↦ by
      apply HorizontalAdForm.ext; intro x v
      change adjointFormPullbackRaw (α₁ + α₂) x v =
        adjointFormPullbackRaw α₁ x v + adjointFormPullbackRaw α₂ x v
      rw [adjointFormPullbackRaw_apply, adjointFormPullbackRaw_apply, adjointFormPullbackRaw_apply]
      exact map_add _ _ _
    map_smul' := fun c α ↦ by
      apply HorizontalAdForm.ext; intro x v
      change adjointFormPullbackRaw (c • α) x v = c • adjointFormPullbackRaw α x v
      rw [adjointFormPullbackRaw_apply, adjointFormPullbackRaw_apply]
      exact map_smul _ _ _
    left_inv := fun α ↦ by
      apply SmoothBundleForm.ext; intro b u
      let t := trivializationAt G P b
      have hb : b ∈ t.baseSet := mem_baseSet_trivializationAt G P b
      let σ : B → ManifoldTotalSpace G P :=
        fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y 1⟩
      have hσ : ContMDiffAt IB (IB.prod IG) ∞ σ b :=
        ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (IB := IB) (IF := IG)
          b (1 : G)
      have hproj : ∀ᶠ y in nhds b, totalProj (σ y) = y := by
        filter_upwards [t.open_baseSet.mem_nhds hb] with y _; exact totalProj_homeomorph _
      have hsec (i : Fin k) :
          mfderiv (IB.prod IG) IB totalProj (σ b) (mfderiv IB (IB.prod IG) σ b (u i)) = u i :=
        mfderiv_totalProj_section_apply (hσ.mdifferentiableAt (by simp)) hproj (u i)
      have hdesc : adjointFormDescentRaw
          ⟨⟨adjointFormPullbackRaw α,
              TauCeti.IsSmoothForm.mem_smoothBundleForms (adjointFormPullbackRaw_isSmoothForm α)⟩,
            (mem_horizontalAdForms_iff _).mpr ((isHorizontalAdForm_def _).mpr
              (adjointFormPullbackRaw_isHorizontalAd α))⟩ b u =
          (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G (t.symm b 1))
            (adjointFormPullbackRaw α (σ b) (fun i ↦ mfderiv IB (IB.prod IG) σ b (u i))) := rfl
      change adjointFormDescentRaw _ b u = α.1 b u
      rw [hdesc, adjointFormPullbackRaw_apply]
      have hmk : ∀ {b₁ : B} (p₁ : P b₁) (hb₁ : b₁ = b) (hp₁ : hb₁ ▸ p₁ = t.symm b 1)
          (w : Fin k → TangentSpace IB b₁)
          (hw : ∀ i, hb₁ ▸ w i = u i),
          (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G (t.symm b 1))
            ((TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G p₁).symm (α.1 b₁ w)) =
            α.1 b u := by
        rintro b₁ p₁ (rfl : b₁ = b) (rfl : p₁ = t.symm b₁ 1) w hw
        rw [show w = u from funext hw]
        exact
          (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G (t.symm b₁ 1)).apply_symm_apply _
      have hq_eq : (ManifoldTotalSpace.homeomorph G P).symm (σ b) = ⟨b, t.symm b 1⟩ :=
        Homeomorph.symm_apply_apply _ _
      have hq_proj : ((ManifoldTotalSpace.homeomorph G P).symm (σ b)).proj = b :=
        congrArg TotalSpace.proj hq_eq
      refine hmk ((ManifoldTotalSpace.homeomorph G P).symm (σ b)).2 hq_proj ?_
        (fun i ↦ mfderiv (IB.prod IG) IB totalProj (σ b) (mfderiv IB (IB.prod IG) σ b (u i)))
        fun i ↦ ?_
      · have haux : ∀ {b₀ : B} {p₀ : P b₀} {q : TotalSpace G P} (hq : q = ⟨b₀, p₀⟩)
            (hb₁ : q.proj = b₀), hb₁ ▸ q.2 = p₀ := by
          intro _ _ _ hq hb₁; cases hq; cases hb₁; rfl
        exact haux hq_eq hq_proj
      · have htriv : ∀ {b₁ b₂ : B} (u₁ : TangentSpace IB b₁) (u₂ : TangentSpace IB b₂)
            (heq : b₁ = b₂), (u₁ : EB) = (u₂ : EB) → heq ▸ u₁ = u₂ := by
          rintro _ _ u₁ u₂ rfl hu; exact hu
        exact htriv _ _ _ (hsec i)
    right_inv := fun η ↦ by
      apply HorizontalAdForm.ext; intro x v
      let x₀ := (ManifoldTotalSpace.homeomorph G P).symm x
      let b := x₀.proj
      let t := trivializationAt G P b
      have hb : b ∈ t.baseSet := mem_baseSet_trivializationAt G P b
      let g : G := (t x₀).2
      let s : B → ManifoldTotalSpace G P :=
        fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y g⟩
      have hs_diff : MDifferentiableAt IB (IB.prod IG) s b :=
        (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (IB := IB) (IF := IG)
          (n := ∞) b g).mdifferentiableAt (by simp)
      have hs_b : s b = ManifoldTotalSpace.homeomorph G P ⟨b, x₀.2⟩ := by
        change ManifoldTotalSpace.homeomorph G P ⟨b, t.symm b g⟩ = _
        have hsy : t.symm b (t ⟨b, x₀.2⟩).2 = x₀.2 := t.symm_apply_apply_mk hb x₀.2
        exact congrArg (ManifoldTotalSpace.homeomorph G P) (congrArg (TotalSpace.mk b) hsy)
      have hsb_x : s b = x := hs_b.trans (Homeomorph.apply_symm_apply _ x)
      have hs_proj : ∀ᶠ y in nhds b, totalProj (s y) = y := by
        filter_upwards [t.open_baseSet.mem_nhds hb] with y _; exact totalProj_homeomorph _
      let w : Fin k → TangentSpace (IB.prod IG) x :=
        fun i ↦ (hsb_x ▸ mfderiv IB (IB.prod IG) s b
          (mfderiv (IB.prod IG) IB totalProj x (v i)) : TangentSpace (IB.prod IG) x)
      have hw_coe (i : Fin k) :
          (w i : EB × EG) =
            (mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB totalProj x (v i)) :
              EB × EG) := by
        have hcast : ∀ {q₁ q₂ : ManifoldTotalSpace G P} (hq : q₁ = q₂)
            (u : TangentSpace (IB.prod IG) q₁), ((hq ▸ u : TangentSpace (IB.prod IG) q₂) :
              EB × EG) = (u : EB × EG) := by rintro _ _ rfl _; rfl
        exact hcast hsb_x _
      have hdiff_vert (i : Fin k) : IsVerticalTangent (IB := IB) x (w i - v i) := by
        rw [isVerticalTangent_iff, LinearMap.mem_ker, LinearMap.map_sub, sub_eq_zero]
        have hbase : ∀ (q : ManifoldTotalSpace G P) (hq : s b = q)
            (z : TangentSpace (IB.prod IG) q),
            (z : EB × EG) =
              (mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB totalProj x (v i)) :
                EB × EG) →
            mfderiv (IB.prod IG) IB totalProj q z =
              mfderiv (IB.prod IG) IB totalProj (s b) (mfderiv IB (IB.prod IG) s b
                (mfderiv (IB.prod IG) IB totalProj x (v i))) := by
          rintro _ rfl z hz; exact congrArg (mfderiv (IB.prod IG) IB totalProj (s b)) hz
        exact (hbase x hsb_x (w i) (hw_coe i)).trans
          (mfderiv_totalProj_section_apply hs_diff hs_proj
            (mfderiv (IB.prod IG) IB totalProj x (v i)))
      obtain ⟨hη_hor, _⟩ := (isHorizontalAdForm_def η.1).mp ((mem_horizontalAdForms_iff η.1).mp η.2)
      have hη_wv : η.1.1 x w = η.1.1 x v :=
        horizontalForm_apply_eq_of_vertical_sub hη_hor hdiff_vert
      have hpb : adjointFormPullbackRaw
          ⟨adjointFormDescentRaw η,
            TauCeti.mem_smoothBundleForms.mpr
              ((TauCeti.isSmoothBundleForm_def ∞ _).mpr (adjointFormDescentRaw_isSmooth η))⟩ x v =
          (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G x₀.2).symm
            (adjointFormDescentRaw η x₀.proj
              (fun i ↦ mfderiv (IB.prod IG) IB totalProj x (v i))) := rfl
      change adjointFormPullbackRaw _ x v = η.1.1 x v
      rw [hpb]
      have hev_b : adjointFormDescentRaw η x₀.proj
          (fun i ↦ mfderiv (IB.prod IG) IB totalProj x (v i)) =
          TauCeti.AssociatedBundle.mk G x₀.2
            (η.1.1 (s b) (fun i ↦ mfderiv IB (IB.prod IG) s b
              (mfderiv (IB.prod IG) IB totalProj x (v i)))) :=
        adjointFormDescentRaw_eq_of_section η x₀.2 hs_proj hs_b hs_diff _
      have hη_pt : ∀ (q : ManifoldTotalSpace G P) (hq : s b = q)
          (z : Fin k → TangentSpace (IB.prod IG) q),
          (∀ i, (z i : EB × EG) =
            (mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB totalProj x (v i)) : EB × EG)) →
          η.1.1 (s b) (fun i ↦ mfderiv IB (IB.prod IG) s b
            (mfderiv (IB.prod IG) IB totalProj x (v i))) = η.1.1 q z := by
        rintro _ rfl z hz
        exact congrArg (η.1.1 (s b)) (funext fun i ↦ (hz i).symm)
      rw [hev_b, hη_pt x hsb_x w hw_coe, hη_wv,
        ← TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ)]
      exact (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G x₀.2).symm_apply_apply _ }

@[simp]
theorem adjointLieFormEquivHorizontalAdForm_apply {k : ℕ}
    (α : AdjointLieForm IB IG G P k) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (adjointLieFormEquivHorizontalAdForm k α).1.1 x v =
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
        ((ManifoldTotalSpace.homeomorph G P).symm x).2).symm
        (α.1 ((ManifoldTotalSpace.homeomorph G P).symm x).proj
          (fun i : Fin k ↦ mfderiv (IB.prod IG) IB totalProj x (v i))) := (rfl)

@[simp]
theorem adjointLieFormEquivHorizontalAdForm_symm_apply {k : ℕ}
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) k)
    (b : B) (u : Fin k → TangentSpace IB b) :
    have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
    let t := trivializationAt G P b
    let σ : B → ManifoldTotalSpace G P :=
      fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y 1⟩
    ((adjointLieFormEquivHorizontalAdForm k).symm η).1 b u =
      TauCeti.AssociatedBundle.mk G (t.symm b 1)
        (η.1.1 (σ b) (fun i : Fin k ↦ mfderiv IB (IB.prod IG) σ b (u i))) :=
  TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply _ _

/-- Relative to a fixed reference connection `A_ref`, the space of principal connections `Conn(P)`
is canonically identified with the vector space `Ω¹(B, Ad(P))` (`SciPostversion2__1_.tex:219`). -/
def principalConnectionEquivAdjointLieFormOfRef
    (A_ref : PrincipalConnection IB IG G P) :
    PrincipalConnection IB IG G P ≃ AdjointLieForm IB IG G P 1 :=
  have : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  { toFun := fun A ↦ (adjointLieFormEquivHorizontalAdForm 1).symm
      ⟨A.toForm - A_ref.toForm, connection_sub_mem_horizontalAdForms A A_ref⟩
    invFun := fun α ↦ (adjointLieFormEquivHorizontalAdForm 1 α) +ᵥ A_ref
    left_inv := fun A ↦ by
      apply PrincipalConnection.ext
      rw [vadd_connection_toForm, (adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply,
        add_sub_cancel]
    right_inv := fun α ↦ by
      apply (adjointLieFormEquivHorizontalAdForm 1).injective
      rw [(adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply]
      ext x v; simp }

theorem principalConnectionEquivAdjointLieFormOfRef_apply (A_ref A : PrincipalConnection IB IG G P)
    :
    principalConnectionEquivAdjointLieFormOfRef A_ref A =
      (adjointLieFormEquivHorizontalAdForm 1).symm
        ⟨A.toForm - A_ref.toForm, connection_sub_mem_horizontalAdForms A A_ref⟩ := (rfl)

theorem principalConnectionEquivAdjointLieFormOfRef_symm_apply
    (A_ref : PrincipalConnection IB IG G P) (α : AdjointLieForm IB IG G P 1) :
    (principalConnectionEquivAdjointLieFormOfRef A_ref).symm α =
      adjointLieFormEquivHorizontalAdForm 1 α +ᵥ A_ref := (rfl)

/-- Tangent bundle identification `T Conn(P) ≃ Ω¹(B, Ad(P)) × Ω¹(B, Ad(P))`
(`SciPostversion2__1_.tex:221`). -/
def principalConnectionTangentEquivOfRef (A_ref : PrincipalConnection IB IG G P) :
    (PrincipalConnection IB IG G P × AdjointLieForm IB IG G P 1) ≃
      (AdjointLieForm IB IG G P 1 × AdjointLieForm IB IG G P 1) :=
  (principalConnectionEquivAdjointLieFormOfRef A_ref).prodCongr (Equiv.refl _)

end AdjointBundleIsomorphism

section CommAdjointBundle

variable {EB HB B EG HG : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [CommGroup G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB]

/-- When `G` is abelian, the adjoint bundle `Ad(P)` is canonically trivial and
`Ω^k(B, Ad(P)) ≃ₗ[ℝ] Ω^k(B, 𝔤)` (`SciPostversion2__1_.tex:219-220`). -/
def adjointLieFormEquivSmoothFormOfComm (k : ℕ) :
    AdjointLieForm IB IG G P k ≃ₗ[ℝ] SmoothForm IB B (AdjointLieFiber IG G) k :=
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  let iso (b : B) : AssociatedBundle G P (AdjointLieFiber IG G) b ≃L[ℝ] AdjointLieFiber IG G :=
    (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
      ((FiberBundle.homeomorphAt G P b).symm 1)).symm
  have hiso_triv : ∀ (b₀ b : B) (hb : b ∈ (trivializationAt G P b₀).baseSet)
      (z : AssociatedBundle G P (AdjointLieFiber IG G) b),
      (trivializationAt (AdjointLieFiber IG G)
        (AssociatedBundle G P (AdjointLieFiber IG G)) b₀ ⟨b, z⟩).2 = iso b z := by
    intro b₀ b hb z
    have hmk_z : TauCeti.AssociatedBundle.mk G ((FiberBundle.homeomorphAt G P b).symm 1)
        (iso b z) = z :=
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ)
        ((FiberBundle.homeomorphAt G P b).symm 1) (iso b z)).symm.trans
        ((TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G
          ((FiberBundle.homeomorphAt G P b).symm 1)).apply_symm_apply z)
    have htriv := TauCeti.AssociatedBundle.trivializationAt_mk_snd (F := AdjointLieFiber IG G)
      hb ((FiberBundle.homeomorphAt G P b).symm 1) (iso b z)
    rw [hmk_z, adjoint_smul_eq_self_of_comm] at htriv; exact htriv
  have htriv_alt : ∀ (b₀ b : B) (hb : b ∈ (trivializationAt G P b₀).baseSet)
      (w : Fin k → EB)
      (f : TangentSpace IB b [⋀^Fin k]→L[ℝ] AssociatedBundle G P (AdjointLieFiber IG G) b),
      (trivializationAt (EB [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G)
        (fun x ↦ TangentSpace IB x [⋀^Fin k]→L[ℝ] Bundle.Trivial B (AdjointLieFiber IG G) x) b₀
          ⟨b, (iso b).toContinuousLinearMap.compContinuousAlternatingMap f⟩).2 w =
      (trivializationAt (EB [⋀^Fin k]→L[ℝ] AdjointLieFiber IG G)
        (fun x ↦ TangentSpace IB x [⋀^Fin k]→L[ℝ]
          AssociatedBundle G P (AdjointLieFiber IG G) x) b₀ ⟨b, f⟩).2 w := by
    intro b₀ b hb w f
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    change iso b (f ((trivializationAt EB (TangentSpace IB) b₀).symmL ℝ b ∘ w)) =
      (trivializationAt (AdjointLieFiber IG G)
        (AssociatedBundle G P (AdjointLieFiber IG G)) b₀).continuousLinearMapAt ℝ b
        (f ((trivializationAt EB (TangentSpace IB) b₀).symmL ℝ b ∘ w))
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _
      (by rw [TauCeti.AssociatedBundle.baseSet_trivializationAt]; exact hb)]
    exact (hiso_triv b₀ b hb _).symm
  { toFun := fun α ↦
      ⟨fun b ↦ (iso b).toContinuousLinearMap.compContinuousAlternatingMap (α.1 b),
        TauCeti.mem_smoothBundleForms.mpr ((TauCeti.isSmoothBundleForm_def ∞ _).mpr fun b₀ ↦ by
          have hα := (TauCeti.isSmoothBundleForm_def ∞ _).mp
            (TauCeti.mem_smoothBundleForms.mp α.2) b₀
          rw [contMDiffAt_section_iff] at hα ⊢
          simp only [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hα ⊢
          exact fun w ↦ (hα w).congr_of_eventuallyEq (by
            filter_upwards [(trivializationAt G P b₀).open_baseSet.mem_nhds
              (mem_baseSet_trivializationAt G P b₀)] with b hb
            exact htriv_alt b₀ b hb w (α.1 b)))⟩
    invFun := fun β ↦
      ⟨fun b ↦ (iso b).symm.toContinuousLinearMap.compContinuousAlternatingMap (β.1 b),
        TauCeti.mem_smoothBundleForms.mpr ((TauCeti.isSmoothBundleForm_def ∞ _).mpr fun b₀ ↦ by
          have hβ := (TauCeti.isSmoothBundleForm_def ∞ _).mp
            (TauCeti.mem_smoothBundleForms.mp β.2) b₀
          rw [contMDiffAt_section_iff] at hβ ⊢
          simp only [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hβ ⊢
          exact fun w ↦ (hβ w).congr_of_eventuallyEq (by
            filter_upwards [(trivializationAt G P b₀).open_baseSet.mem_nhds
              (mem_baseSet_trivializationAt G P b₀)] with b hb
            have h := htriv_alt b₀ b hb w
              ((iso b).symm.toContinuousLinearMap.compContinuousAlternatingMap (β.1 b))
            rw [show (iso b).toContinuousLinearMap.compContinuousAlternatingMap
                ((iso b).symm.toContinuousLinearMap.compContinuousAlternatingMap (β.1 b)) =
                β.1 b from ContinuousAlternatingMap.ext fun u ↦ (iso b).apply_symm_apply _] at h
            exact h.symm))⟩
    map_add' := fun α₁ α₂ ↦ SmoothBundleForm.ext fun b u ↦ map_add (iso b) (α₁.1 b u) (α₂.1 b u)
    map_smul' := fun c α ↦ SmoothBundleForm.ext fun b u ↦ map_smul (iso b) c (α.1 b u)
    left_inv := fun α ↦ SmoothBundleForm.ext fun b u ↦ (iso b).symm_apply_apply _
    right_inv := fun β ↦ SmoothBundleForm.ext fun b u ↦ (iso b).apply_symm_apply _ }

end CommAdjointBundle

end Papers.arxiv_2502_16151
