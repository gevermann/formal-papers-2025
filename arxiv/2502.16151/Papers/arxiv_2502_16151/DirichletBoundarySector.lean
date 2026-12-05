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

public import Papers.arxiv_2502_16151.ConnectionAffineWitnesses
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Dirichlet Boundary-Condition Dynamical Sector and `D³ × SU(2)` Witness

Formalization of the Dirichlet boundary-condition dynamical sector on `Conn(P)` and its
non-degenerate `CompactSpace3 × SU(2)` witness from Section 3 of Borsboom and Posthuma
(`arXiv:2502.16151v4`, `SciPostversion2__1_.tex:304-309, 354, 361-364`):

* `InDirichletSector` and `vanishingOnBoundaryForms`: connections agreeing with `A_ref` along
  `S ⊆ B` and adjoint-bundle 1-forms vanishing on `S`.
* `inDirichletSector_iff_adjointLieForm_vanishes` and `inDirichletSector_vadd_iff`: equivalence
  with `vanishingOnBoundaryForms S` under `principalConnectionEquivAdjointLieFormOfRef`.
* `exists_nontrivial_inDirichletSector_compactSpace3_su2`: explicit nontrivial `SU(2)`
  connection on `CompactSpace3 × SU(2)` agreeing with the flat connection along `∂D³ = S²`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric MulOpposite Set TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

/-! ### Dirichlet Boundary-Condition Dynamical Sector (`SciPostversion2__1_.tex:304-309, 354,
  361-364`) -/

section DirichletBoundarySector

variable {EB HB B EG HG : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TauCeti.PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG]

/-- A connection `A` lies in the Dirichlet boundary sector of `A_ref` along `S ⊆ B` when it
agrees with `A_ref` on every fiber over `S` (`SciPostversion2__1_.tex:304-309, 354, 361-364`). -/
def InDirichletSector (A_ref : PrincipalConnection IB IG G P) (S : Set B)
    (A : PrincipalConnection IB IG G P) : Prop :=
  ∀ x : ManifoldTotalSpace G P, totalProj x ∈ S → A.toForm.1 x = A_ref.toForm.1 x

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
theorem inDirichletSector_def (A_ref : PrincipalConnection IB IG G P) (S : Set B)
    (A : PrincipalConnection IB IG G P) : InDirichletSector A_ref S A ↔
      ∀ x : ManifoldTotalSpace G P, totalProj x ∈ S → A.toForm.1 x = A_ref.toForm.1 x := Iff.rfl

/-- Subspace of adjoint-bundle 1-forms `Ω¹(B, Ad(P))` vanishing pointwise along `S ⊆ B`
(`SciPostversion2__1_.tex:354, 361-364`). -/
def vanishingOnBoundaryForms (S : Set B) : Submodule ℝ (AdjointLieForm IB IG G P 1) where
  carrier := {α | ∀ b ∈ S, α.1 b = 0}
  zero_mem' _ _ := rfl
  add_mem' {α β} hα hβ b hb := by change α.1 b + β.1 b = 0; rw [hα b hb, hβ b hb, add_zero]
  smul_mem' c {α} hα b hb := by change c • α.1 b = 0; rw [hα b hb, smul_zero]

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] theorem mem_vanishingOnBoundaryForms_iff (S : Set B) (α : AdjointLieForm IB IG G P 1) :
    α ∈ vanishingOnBoundaryForms S ↔ ∀ b ∈ S, α.1 b = 0 := Iff.rfl

omit [FiniteDimensional ℝ EG] [TauCeti.PrincipalBundle G P] in
theorem inDirichletSector_self (A_ref : PrincipalConnection IB IG G P) (S : Set B) :
    InDirichletSector A_ref S A_ref := fun _ _ ↦ rfl

/-- Relative to `A_ref`, `A` lies in the Dirichlet sector over `S` iff its corresponding
adjoint-bundle 1-form vanishes along `S` (`SciPostversion2__1_.tex:354, 361-364`). -/
theorem inDirichletSector_iff_adjointLieForm_vanishes [FiniteDimensional ℝ EB]
    (A_ref : PrincipalConnection IB IG G P) (S : Set B) (A : PrincipalConnection IB IG G P) :
    InDirichletSector A_ref S A ↔
      principalConnectionEquivAdjointLieFormOfRef A_ref A ∈ vanishingOnBoundaryForms S := by
  have : ∀ y, Nonempty (P y) := fun y ↦ ⟨(FiberBundle.homeomorphAt G P y).symm 1⟩
  rw [inDirichletSector_def, mem_vanishingOnBoundaryForms_iff]
  refine ⟨fun h b hb ↦ ContinuousAlternatingMap.ext fun u ↦ ?_,
    fun h x hx ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · let t := trivializationAt G P b
    let σ : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, t.symm y 1⟩
    rw [principalConnectionEquivAdjointLieFormOfRef_apply,
      adjointLieFormEquivHorizontalAdForm_symm_apply]
    have h0 : (A.toForm - A_ref.toForm).1 (σ b) (fun i ↦ mfderiv IB (IB.prod IG) σ b (u i)) =
      0 := by
      change A.toForm.1 (σ b) _ - A_ref.toForm.1 (σ b) _ = 0
      rw [h (σ b) (by dsimp only [σ]; rw [totalProj_homeomorph]; exact hb), sub_self]
    change TauCeti.AssociatedBundle.mk G (t.symm b 1) ((A.toForm - A_ref.toForm).1 (σ b) _) = 0
    rw [← TauCeti.AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ), h0, map_zero]
  · have hsub : (A.toForm - A_ref.toForm).1 x v = (adjointLieFormEquivHorizontalAdForm 1
        (principalConnectionEquivAdjointLieFormOfRef A_ref A)).1.1 x v := by
      rw [principalConnectionEquivAdjointLieFormOfRef_apply,
        (adjointLieFormEquivHorizontalAdForm 1).apply_symm_apply]
    have h0 : (principalConnectionEquivAdjointLieFormOfRef A_ref A).1
        ((ManifoldTotalSpace.homeomorph G P).symm x).proj = 0 :=
      h _ (by rw [← totalProj_apply x]; exact hx)
    rw [adjointLieFormEquivHorizontalAdForm_apply, h0] at hsub
    change (A.toForm - A_ref.toForm).1 x v =
      (TauCeti.AssociatedBundle.mkContinuousLinearEquiv ℝ G _).symm 0 at hsub
    rw [map_zero] at hsub; exact sub_eq_zero.mp hsub

/-- Translating `A` in `InDirichletSector A_ref S` preserves the sector iff the perturbation
vanishes on `S` (`SciPostversion2__1_.tex:304-309, 354`). -/
theorem inDirichletSector_vadd_iff [FiniteDimensional ℝ EB]
    {A_ref A : PrincipalConnection IB IG G P} {S : Set B} (hA : InDirichletSector A_ref S A)
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1) :
    InDirichletSector A_ref S (η +ᵥ A) ↔
      (adjointLieFormEquivHorizontalAdForm 1).symm η ∈ vanishingOnBoundaryForms S := by
  rw [inDirichletSector_iff_adjointLieForm_vanishes,
    principalConnectionEquivAdjointLieFormOfRef_vadd]
  exact Submodule.add_mem_iff_left _
    ((inDirichletSector_iff_adjointLieForm_vanishes A_ref S A).mp hA)

private theorem inDirichletSector_trivialBundleConnectionOfBaseForm [FiniteDimensional ℝ EB]
    {S : Set B} {a : SmoothForm IB B (AdjointLieFiber IG G) 1} (ha : ∀ b ∈ S, a.1 b = 0) :
    InDirichletSector (trivialBundleFlatConnection (B := B) IB IG G) S
      (trivialBundleConnectionOfBaseForm a) := by
  intro x hx; refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [trivialBundleConnectionOfBaseForm_toForm_apply, SmoothForm.mpullback_apply, ha _ hx]
  change (trivialBundleFlatConnection (B := B) IB IG G).toForm.1 x v +
    (trivialBundleFiberProj (B := B) IB IG G x)⁻¹ • (0 : AdjointLieFiber IG G) = _
  rw [smul_zero, add_zero]

private noncomputable def interiorCutoffBaseForm (ξ₀ : GroupLieAlgebra IG G) :
    SmoothForm 𝓘(ℝ, Space3) Space3 (AdjointLieFiber IG G) 1 :=
  let p0 : Space3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap
  let p1 : Space3 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap
  let f : Space3 → Space3 →L[ℝ] AdjointLieFiber IG G :=
    fun b ↦ (((1 - ‖b‖ ^ 2) * p1 b) • p0).smulRight ⟨ξ₀⟩
  have hf : ContMDiff 𝓘(ℝ, Space3) 𝓘(ℝ, Space3 →L[ℝ] AdjointLieFiber IG G) ∞ f :=
    (((ContinuousLinearMap.smulRightL ℝ Space3 (AdjointLieFiber IG G)).flip ⟨ξ₀⟩).contDiff.comp
      (((contDiff_const.sub (contDiff_norm_sq ℝ)).mul p1.contDiff).smul
        contDiff_const)).contMDiff
  SmoothForm.degreeOneEquiv.symm ⟨f, fun b₀ ↦ by
    rw [contMDiffAt_hom_bundle]; exact ⟨contMDiffAt_id, (hf b₀).congr_of_eventuallyEq (.of_forall
      fun y ↦ ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.inCoordinates]; rfl)⟩⟩

omit [FiniteDimensional ℝ EG] in
private theorem interiorCutoffBaseForm_apply (ξ₀ : GroupLieAlgebra IG G)
    (y : Space3) (w : Fin 1 → TangentSpace 𝓘(ℝ, Space3) y) :
    (interiorCutoffBaseForm (IG := IG) (G := G) ξ₀).1 y w = (((1 - ‖y‖ ^ 2) * (y.ofLp 1 : ℝ)) *
      ((w 0 : Space3).ofLp 0 : ℝ)) • (⟨ξ₀⟩ : AdjointLieFiber IG G) := by
  dsimp only [interiorCutoffBaseForm]; rw [SmoothForm.degreeOneEquiv_symm_apply_apply]
  let w' : Space3 := w 0
  change (((((1 - ‖y‖ ^ 2) * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap y) •
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap).smulRight
      (⟨ξ₀⟩ : AdjointLieFiber IG G) : Space3 →L[ℝ] AdjointLieFiber IG G) w') = _
  simp [mul_smul, mul_assoc]; rfl

private theorem contMDiff_subtypeVal_compactSpace3 :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space3) ∞ (Subtype.val : CompactSpace3 → Space3) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.contMDiff_subtypeVal_closedBall

private noncomputable def interiorCutoffCompactSpace3Form (ξ₀ : GroupLieAlgebra IG G) :
    SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) 1 :=
  SmoothForm.mpullback Subtype.val contMDiff_subtypeVal_compactSpace3
    (interiorCutoffBaseForm (IG := IG) (G := G) ξ₀)

omit [FiniteDimensional ℝ EG] in
private theorem interiorCutoffCompactSpace3Form_eq_zero_on_boundary (ξ₀ : GroupLieAlgebra IG G)
    (b : CompactSpace3) (hb : b ∈ (𝓡∂ 3).boundary CompactSpace3) :
    (interiorCutoffCompactSpace3Form (IG := IG) (G := G) ξ₀).1 b = 0 := by
  have hnorm : ‖(b : Space3)‖ = 1 := mem_boundary_compactSpace3_iff.mp hb
  refine ContinuousAlternatingMap.ext fun w ↦ ?_; dsimp only [interiorCutoffCompactSpace3Form]
  rw [SmoothForm.mpullback_apply, interiorCutoffBaseForm_apply, hnorm]; simp

private theorem trivialBundleConnection_interiorCutoff_ne_flat
    {ξ₀ : GroupLieAlgebra IG G} (hξ₀ : ξ₀ ≠ 0) :
    trivialBundleConnectionOfBaseForm (interiorCutoffCompactSpace3Form (IG := IG) (G := G) ξ₀) ≠
      trivialBundleFlatConnection (B := CompactSpace3) (𝓡∂ 3) IG G := by
  intro hEq
  have hpb := congrArg (fun C : PrincipalConnection (𝓡∂ 3) IG G (Bundle.Trivial CompactSpace3 G) ↦
      SmoothForm.mpullback (trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) IG G)
        (contMDiff_trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) IG G) C.toForm) hEq
  rw [mpullback_trivialBundleUnitSection_connectionOfBaseForm,
    mpullback_trivialBundleUnitSection_flatConnection] at hpb
  let e₀ : Space3 := EuclideanSpace.single (0 : Fin 3) 1
  let e₁ : Space3 := EuclideanSpace.single (1 : Fin 3) 1
  let y₀Vec : Space3 := (1 / 2 : ℝ) • e₁
  have hyn : ‖y₀Vec‖ = 1 / 2 := by simp [y₀Vec, e₁, norm_smul, PiLp.norm_single]
  let y₀ : CompactSpace3 := ⟨y₀Vec, by rw [Metric.mem_closedBall, dist_zero_right, hyn]; norm_num⟩
  let γ : ℝ → CompactSpace3 := fun t ↦ ⟨y₀Vec + (Real.sin t / 4) • e₀, by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_add_le y₀Vec ((Real.sin t / 4) • e₀), show ‖(Real.sin t / 4) • e₀‖ ≤ 1 / 4 by
      rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one, Real.norm_eq_abs,
        abs_div, show |(4 : ℝ)| = 4 by norm_num]; linarith [Real.abs_sin_le_one t]]⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ := by
    have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
    exact TauCeti.contMDiff_iff_comp_subtypeVal_closedBall.mpr
      ((contDiff_const.add ((Real.contDiff_sin.div_const 4).smul contDiff_const)).contMDiff)
  let u₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0).symm 1
  let v₀ : TangentSpace (𝓡∂ 3) y₀ := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 u₀
  have hv₀ : mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y₀ v₀ = (1 / 4 : ℝ) • e₀ := by
    have hc := mfderiv_comp_apply_of_eq (0 : ℝ) (contMDiff_subtypeVal_compactSpace3.mdifferentiable
      (by simp) y₀) ((hγ.mdifferentiable (by simp)) 0) (by simp [γ, y₀]) u₀
    have hd : HasDerivAt (Subtype.val ∘ γ) ((1 / 4 : ℝ) • e₀) 0 := by simpa [Function.comp_def, γ,
      y₀Vec] using (((Real.hasDerivAt_sin 0).div_const 4).smul_const e₀).const_add y₀Vec
    rw [← hc, mfderiv_eq_fderiv]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, u₀, ContinuousLinearEquiv.apply_symm_apply,
      hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply_one]; rfl
  have heval := congrArg (fun φ : SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber IG G) 1 ↦
    φ.1 y₀ ![v₀]) hpb
  let w₀ : Fin 1 → TangentSpace 𝓘(ℝ, Space3) (y₀ : Space3) := ![(1 / 4 : ℝ) • e₀]
  dsimp only [interiorCutoffCompactSpace3Form] at heval
  rw [SmoothForm.mpullback_apply, show (fun i : Fin 1 ↦ mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3)
      Subtype.val y₀ (![v₀] i)) = w₀ from funext fun i ↦ by fin_cases i; exact hv₀,
    interiorCutoffBaseForm_apply] at heval
  change ((1 - ‖y₀Vec‖ ^ 2) * (y₀Vec.ofLp 1 : ℝ) * (((1 / 4 : ℝ) • e₀).ofLp 0 : ℝ)) •
    (⟨ξ₀⟩ : AdjointLieFiber IG G) = 0 at heval
  have hc0 : (1 - ‖y₀Vec‖ ^ 2) * (y₀Vec.ofLp 1 : ℝ) * (((1 / 4 : ℝ) • e₀).ofLp 0 : ℝ) ≠ 0 := by
    rw [hyn]; simp [y₀Vec, e₁, e₀]; norm_num
  exact hξ₀ (congrArg AdjointLieFiber.val (smul_eq_zero.mp heval |>.resolve_left hc0))

/-- Non-degenerate `CompactSpace3` `SU(2)` witness: there exists a nontrivial principal
`SU(2)`-connection differing from the flat reference connection in the interior while agreeing
with it along `∂D³ = S²` (`SciPostversion2__1_.tex:304-309, 354, 361-364`). -/
theorem exists_nontrivial_inDirichletSector_compactSpace3_su2 :
    ∃ A : PrincipalConnection (𝓡∂ 3) su2Model TauCeti.SU2
        (Bundle.Trivial CompactSpace3 TauCeti.SU2),
      InDirichletSector
        (trivialBundleFlatConnection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2)
        ((𝓡∂ 3).boundary CompactSpace3) A ∧
        A ≠ trivialBundleFlatConnection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2 :=
  ⟨trivialBundleConnectionOfBaseForm (interiorCutoffCompactSpace3Form su2WitnessGenerator),
    inDirichletSector_trivialBundleConnectionOfBaseForm
      (interiorCutoffCompactSpace3Form_eq_zero_on_boundary su2WitnessGenerator),
    trivialBundleConnection_interiorCutoff_ne_flat su2WitnessGenerator_ne_zero⟩

end DirichletBoundarySector

end Papers.arxiv_2502_16151
