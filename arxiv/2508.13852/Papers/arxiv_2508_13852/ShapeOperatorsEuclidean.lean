module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.ShapeOperatorsModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Shape Operators in GRW Euclidean Spacetimes (`arXiv:2508.13852`)

Euclidean specialization of `halfGradNullcone` and its covariant derivative,
nullcone norm identity, null frame vector field `ξ`,
tangential projection of the position vector, normal connection of `ξ`, and shape operators and
null expansions along `Λ⁺ ⊂ -I ×_f E` (Section 3 of
`arXiv:2508.13852v1`).

## Main declarations

- `halfGradNullcone_eq_euclidean`, `leviCivitaConnection_halfGradNullcone_euclidean`,
  `norm_spacelikeCoord_eq_conformalTime`, `grwNullXi_euclidean`.
- `tanProj_spacelikeCoord_euclidean`, `normalConn_grwNullXi_euclidean`,
  `shapeOp_grwNullXi_euclidean`, `shapeOp_grwNullEta_euclidean`, `prop_shapeoperators`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section GRWEuclidean

section GRWEuclideanAmbient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- General Euclidean specialization of `halfGradNullcone` for `r = norm`:
`(1/2) ∇̄F = φ(t) ∂_t + (f(t)²)⁻¹ x`. -/
theorem halfGradNullcone_eq_euclidean (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (p : U × E) :
    halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm p =
      grwPhi f t₀ p.1.1 • grwUnitTimeField (JF := 𝓘(ℝ, E)) U E p +
        (f p.1.1 ^ 2)⁻¹ •
          TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
            (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) p := by
  rw [halfGradNullcone_def]
  congr 1
  rw [div_eq_mul_inv, mul_comm, mul_smul]
  congr 1
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
  rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  ext <;> simp [smul_mgradient_norm_model_space]

/-- **Covariant derivative of `(1/2) ∇̄F` in `-I ×_f E` (`\label{luis4}`, L540–543)**. -/
theorem leviCivitaConnection_halfGradNullcone_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    (p : U × E) (Z : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let t := p.1.1
    let f' := timeDeriv U (f ∘ Subtype.val) p.1
    let ctime := conformalTime f t₀ t
    let dt := grwUnitTimeField (JF := 𝓘(ℝ, E)) U E p
    let xVec := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
      (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) p
    g_grw.leviCivitaConnection (halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm) p Z =
      (f' / f t * (2 * g_grw p Z (halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm p) -
          (f t ^ 2)⁻¹ * g_grw p Z xVec)) • dt +
        (f' / f t ^ 3 * g_grw p Z dt) • xVec +
        ((f t ^ 2)⁻¹ * (f' * ctime + 1)) • Z := by
  intro g_grw t f' ctime dt xVec
  have hfn : f t ≠ 0 := (hf_pos p.1).ne'
  let Xid : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm y
  let r₂ : E → ℝ := fun y ↦ √(‖y‖ ^ 2 + 1)
  have hr₂_pos : ∀ y : E, 0 < r₂ y := fun y ↦ Real.sqrt_pos.mpr (by positivity)
  have hr₂_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ r₂ := by
    have hs : ContDiff ℝ ∞ (fun y : E ↦ √(inner ℝ y y + 1)) :=
      ((ContDiff.inner ℝ contDiff_id contDiff_id).add contDiff_const).sqrt
        fun y ↦ by rw [real_inner_self_eq_norm_sq]; positivity
    have heq : (fun y : E ↦ √(inner ℝ y y + 1)) = r₂ :=
      funext fun y ↦ by simp only [r₂, real_inner_self_eq_norm_sq]
    rw [heq] at hs
    exact hs.contMDiff
  have hr₂_grad (y : E) :
      r₂ y • mgradient 𝓘(ℝ, E) r₂ y = (NormedSpace.fromTangentSpace y).symm y := by
    have hmg : mgradient 𝓘(ℝ, E) r₂ y =
        (r₂ y)⁻¹ • (NormedSpace.fromTangentSpace y).symm y := by
      rw [eq_comm, eq_mgradient_iff]
      intro v
      have hne : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
      have hsq := ((Real.hasStrictDerivAt_sqrt hne).hasDerivAt).comp_hasFDerivAt y
        ((hasStrictFDerivAt_norm_sq y).add (hasStrictFDerivAt_const (1 : ℝ) y)).hasFDerivAt
      have hcomp : HasFDerivAt r₂ ((2 * r₂ y)⁻¹ • (2 • innerSL ℝ y)) y := by
        simpa [r₂, Function.comp_def] using hsq
      have hfd : fderiv ℝ r₂ y = (r₂ y)⁻¹ • innerSL ℝ y := by
        rw [hcomp.fderiv]; ext z
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat]
        field_simp [(hr₂_pos y).ne']
      rw [mvfderiv_eq_fderiv, hfd, ContinuousLinearMap.comp_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      change ⟪(r₂ y)⁻¹ • y, NormedSpace.fromTangentSpace y v⟫_ℝ = _
      rw [inner_smul_left, RCLike.conj_to_real]
      rfl
    rw [hmg, smul_smul, mul_inv_cancel₀ (hr₂_pos y).ne', one_smul]
  have hr₂_half :
      halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm =
        halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ r₂ := by
    ext q
    rw [halfGradNullcone_eq_euclidean, halfGradNullcone_def]
    congr 1
    rw [div_eq_mul_inv, mul_comm, mul_smul]
    congr 1
    apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
    rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext (by simp) (by simp [hr₂_grad])
  let z₂ := (TauCeti.Manifold.tangentSpaceProdEquiv p Z).2
  have hconn_Xid : CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E Xid p.2 z₂ = z₂ := by
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := Xid) (x := p.2)
      differentiableAt_id (tangentSpaceCastModel 𝓘(ℝ, E) p.2 z₂)
    rw [ContinuousLinearEquiv.symm_apply_apply, show (Xid : E → E) = id from rfl, fderiv_id,
      ContinuousLinearMap.id_apply] at h
    exact (tangentSpaceCastModel 𝓘(ℝ, E) p.2).injective h
  have hts : Z = -g_grw p Z dt • dt +
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0, z₂) := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [map_add, map_smul, (TauCeti.Manifold.tangentSpaceProdEquiv p).apply_symm_apply,
      tangentSpaceProdEquiv_grwUnitTimeField]
    refine Prod.ext ?_ (by simp [z₂])
    have hgrw : g_grw p Z dt = -(NormedSpace.fromTangentSpace p.1.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
          (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1)) := by
      rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
        fromTangentSpace_openRealUnitField]
      simp
    rw [hgrw, neg_neg]
    simp only [Prod.smul_fst, Prod.fst_add, add_zero]
    exact eq_smul_openRealUnitField U p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p Z).1
  have hnabla : (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0,
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E
        (fun y ↦ r₂ y • mgradient 𝓘(ℝ, E) r₂ y) p.2 z₂) = Z + g_grw p Z dt • dt := by
    rw [show (fun y : E ↦ r₂ y • mgradient 𝓘(ℝ, E) r₂ y) = Xid from funext hr₂_grad, hconn_Xid]
    conv_rhs => lhs; rw [hts]
    rw [neg_smul]; abel
  let Dr₂ := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
    (mgradient 𝓘(ℝ, E) r₂) p
  have hDr₂ : r₂ p.2 • Dr₂ = xVec := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    refine Prod.ext (by simp) (by simp [hr₂_grad])
  have hZDr₂ : r₂ p.2 * g_grw p Z Dr₂ = g_grw p Z xVec := by
    rw [← smul_eq_mul, ← map_smul, hDr₂]
  have hZhalf : g_grw p Z (halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm p) =
      grwPhi f t₀ t * g_grw p Z dt + (f t ^ 2)⁻¹ * g_grw p Z xVec := by
    rw [halfGradNullcone_eq_euclidean, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [hr₂_half]
  rw [leviCivitaConnection_halfGradNullcone U hf hf_pos gF ht₀ hgF (hr₂_sm p.2) Z]
  change (g_grw p Z dt / f t ^ 2 * (2 * f' * ctime - 1)) • dt +
      (f' * r₂ p.2 / f t ^ 3) • (g_grw p Z Dr₂ • dt + g_grw p Z dt • Dr₂) +
      (f' / f t ^ 2 * ctime) • Z +
      (f t ^ 2)⁻¹ • (TauCeti.Manifold.tangentSpaceProdEquiv p).symm (0,
        CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E
          (fun y ↦ r₂ y • mgradient 𝓘(ℝ, E) r₂ y) p.2 z₂) = _
  rw [hnabla, hZhalf, grwPhi_def]
  simp only [smul_add, smul_smul]
  have h1 : f' * r₂ p.2 / f t ^ 3 * g_grw p Z Dr₂ = f' / f t ^ 3 * g_grw p Z xVec := by
    rw [← hZDr₂]; ring
  have h2 : (f' * r₂ p.2 / f t ^ 3 * g_grw p Z dt) • Dr₂ =
      (f' / f t ^ 3 * g_grw p Z dt) • xVec := by
    rw [← hDr₂, smul_smul]; congr 1; ring
  have hdt_c : g_grw p Z dt / f t ^ 2 * (2 * f' * ctime - 1) + f' / f t ^ 3 * g_grw p Z xVec +
      (f t ^ 2)⁻¹ * g_grw p Z dt =
      f' / f t * (2 * ((f t)⁻¹ * ctime * g_grw p Z dt + (f t ^ 2)⁻¹ * g_grw p Z xVec) -
        (f t ^ 2)⁻¹ * g_grw p Z xVec) := by field_simp [hfn]; ring
  have hZ_c : f' / f t ^ 2 * ctime + (f t ^ 2)⁻¹ = (f t ^ 2)⁻¹ * (f' * ctime + 1) := by
    field_simp [hfn]
  rw [h1, h2]
  change _ =
      (f' / f t * (2 * ((f t)⁻¹ * ctime * g_grw p Z dt + (f t ^ 2)⁻¹ * g_grw p Z xVec) -
        (f t ^ 2)⁻¹ * g_grw p Z xVec)) • dt +
      (f' / f t ^ 3 * g_grw p Z dt) • xVec +
      ((f t ^ 2)⁻¹ * (f' * ctime + 1)) • Z
  rw [← hdt_c, ← hZ_c]
  simp only [add_smul]
  abel

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Nullcone norm identity (`\label{luis3}`, L548–550)**:
along `ψ : S → Λ⁺ ⊂ -U ×_f E`, `‖φ(p)‖ = ∫_{t₀}^{u(p)} ds/f(s) > 0`. -/
theorem norm_spacelikeCoord_eq_conformalTime (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {S : Type*} (ψ : S → U × E) (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) :
    ‖spacelikeCoord U ψ p‖ = conformalTime f t₀ (timelikeCoord U ψ p) ∧
      0 < ‖spacelikeCoord U ψ p‖ := by
  have hmem := mem_grwFutureNullcone.mp (hcone p)
  have hct : 0 < conformalTime f t₀ (timelikeCoord U ψ p) := by
    rw [timelikeCoord_def]
    exact conformalTime_pos_of_mem_opens (continuousOn_of_contMDiff_subtypeVal hf)
      hf_pos ht₀ hmem.2
  have hsq : ‖spacelikeCoord U ψ p‖ ^ 2 = conformalTime f t₀ (timelikeCoord U ψ p) ^ 2 := by
    have h0 := hmem.1
    rw [nullconePotential_def, ← timelikeCoord_def U ψ p, ← spacelikeCoord_def U ψ p] at h0
    linarith
  have heq : ‖spacelikeCoord U ψ p‖ = conformalTime f t₀ (timelikeCoord U ψ p) :=
    (sq_eq_sq₀ (norm_nonneg _) hct.le).mp hsq
  exact ⟨heq, heq ▸ hct⟩

private lemma halfGradNullcone_euclidean_mdiffAt (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (p : U × E) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent
      (T% (halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm)) p := by
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : U × E → U) :=
    contMDiff_fst
  have hphi_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun q : U × E ↦ grwPhi f t₀ q.1.1) := by
    simp only [grwPhi_def]
    exact ((hf.comp hfst).inv₀ fun q ↦ (hf_pos q.1).ne').mul
      ((contMDiff_conformalTime_subtypeVal hf hf_pos ht₀).comp hfst)
  have hinv_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : U × E ↦ (f q.1.1 ^ 2)⁻¹) :=
    ((hf.comp hfst).pow 2).inv₀ fun q ↦ pow_ne_zero 2 (hf_pos q.1).ne'
  have hpos_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun q : U × E ↦ TotalSpace.mk' (ℝ × E) q
        (TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) q)) :=
    TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
      ((contMDiff_vectorSpace_iff_contDiff (E := E) (n := ∞)).2 contDiff_id)
  have h1 := contMDiffAt_smul_along (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ψ := id) (hphi_sm p)
    (contMDiff_grwUnitTimeField (JF := 𝓘(ℝ, E)) U p)
  have h2 := contMDiffAt_smul_along (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ψ := id) (hinv_sm p) (hpos_sm p)
  exact ((contMDiffAt_add_along (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) h1 h2).mdifferentiableAt
    (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [TotalSpace.mk', id]; rw [halfGradNullcone_eq_euclidean])

omit [FiniteDimensional ℝ E] in
private lemma norm_spacelikeCoord_mdiffAt (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {S : Type*} {ψ : S → U × E} (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (q : S) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (norm : E → ℝ) (spacelikeCoord U ψ q) := by
  have hne : spacelikeCoord U ψ q ≠ 0 :=
    norm_pos_iff.mp (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone q).2
  exact ((contDiffAt_norm ℝ (n := ∞) hne).contMDiffAt).mdifferentiableAt (by simp)

/-- **Euclidean null vector field `ξ` (`\label{luis2}`, L554–556)**:
`ξ = (‖φ‖ / f(u)) ∂_t + (f(u)²)⁻¹ φ`. -/
theorem grwNullXi_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {S : Type*} {ψ : S → U × E} (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) :
    grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ p =
      (‖spacelikeCoord U ψ p‖ / f (timelikeCoord U ψ p)) •
          grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ p) +
        (f (timelikeCoord U ψ p) ^ 2)⁻¹ •
          TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
            (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) (ψ p) := by
  rw [grwNullXi_def, halfGradNullcone_eq_euclidean, grwPhi_def, ← timelikeCoord_def U ψ p,
    (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone p).1, div_eq_inv_mul]

end GRWEuclideanAmbient

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma grwNullXi_euclidean_mdiffAt (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {ψ : S → U × E} {p : S}
    (hψ : MDifferentiableAt I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p) :
    MDifferentiableAt I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ q)) p :=
  ((halfGradNullcone_euclidean_mdiffAt U hf hf_pos ht₀ (ψ p)).comp p hψ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [TotalSpace.mk', Function.comp_apply]; rw [grwNullXi_def])

variable
  [FiniteDimensional ℝ E_S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S] in
/-- **Tangential part of the position vector (`L580`)**:
`φ^⊤ = f(u) ‖φ‖ ∇u` (projected to `T_p S`). -/
theorem tanProj_spacelikeCoord_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let φ := spacelikeCoord U ψ
    let xVec := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
      (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) (ψ p)
    tanProj I_S g_grw ψ p xVec = (f (u p) * ‖φ p‖) • mgradient I_S u p := by
  intro g_grw u φ xVec
  have hfn : f (u p) ≠ 0 := by
    dsimp only [u]; rw [timelikeCoord_def]; exact (hf_pos (ψ p).1).ne'
  have hxi0 := tanProj_grwNullXi_eq_zero_of_mdiff I_S U hf hf_pos gF ht₀
    hψ.mdifferentiable hcone hgF (norm_spacelikeCoord_mdiffAt U hf hf_pos ht₀ hcone) p
  rw [grwNullXi_euclidean U hf hf_pos ht₀ hcone p, map_add, map_smul, map_smul,
    tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable p, smul_neg,
    neg_add_eq_zero] at hxi0
  have hinv := congrArg (f (u p) ^ 2 • ·) hxi0.symm
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hfn), one_smul] at hinv
  rw [hinv]; dsimp only [u, φ]; congr 1; field_simp [hfn]

private lemma ambientCovDerivAlong_grwNullXi_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let φ := spacelikeCoord U ψ
    let dt := grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ p)
    let xVec := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
      (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) (ψ p)
    ambientCovDerivAlong I_S g_grw ψ (grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ) p X =
      (timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p) ^ 3) •
        (-g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) xVec • dt +
          g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) dt • xVec) +
        ((timeDeriv U (f ∘ Subtype.val) (ψ p).1 * ‖φ p‖ + 1) / f (u p) ^ 2) •
          mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X := by
  intro g_grw u φ dt xVec
  have hfn : f (u p) ≠ 0 := by
    dsimp only [u]; rw [timelikeCoord_def]; exact (hf_pos (ψ p).1).ne'
  have hW := halfGradNullcone_euclidean_mdiffAt U hf hf_pos ht₀ (ψ p)
  have hxi0 := tanProj_grwNullXi_eq_zero_of_mdiff I_S U hf hf_pos gF ht₀
    hψ.mdifferentiable hcone hgF (norm_spacelikeCoord_mdiffAt U hf hf_pos ht₀ hcone) p
  have hZxi : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X)
      (halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm (ψ p)) = 0 := by
    rw [g_grw.apply_comm, ← inner_tanProj_apply, ← grwNullXi_def, hxi0, inner_zero_left]
  rw [show grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ =
        fun q ↦ halfGradNullcone (JF := 𝓘(ℝ, E)) U f t₀ norm (ψ q) from
      funext fun q ↦ grwNullXi_def _ _ _ _ _ q,
    ambientCovDerivAlong_comp_ambient (hψ.mdifferentiableAt p) hW X,
    leviCivitaConnection_halfGradNullcone_euclidean U hf hf_pos gF ht₀ hgF (ψ p)
      (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X),
    hZxi, ← timelikeCoord_def U ψ p,
    ← (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone p).1]
  dsimp only [u, φ, dt, xVec, g_grw]
  simp only [mul_zero, zero_sub, mul_neg, neg_smul, smul_add, smul_neg, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 2; field_simp [hfn]
  · rfl
  · congr 1; field_simp [hfn]

/-- **Normal connection of `ξ` in `-U ×_f E` (`L574–576`)**:
`∇^⊥_X ξ = (f'(u)/f³(u)) (-⟪X, φ^⊤⟫ ∂_t^⊥ + ⟪X, ∂_t^⊤⟫ φ^⊥)`. -/
theorem normalConn_grwNullXi_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let dt := grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ p)
    let xVec := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
      (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) (ψ p)
    normalConn I_S g_grw ψ (grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ) p X =
      (timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p) ^ 3) •
        (-inner ℝ X (tanProj I_S g_grw ψ p xVec) • norPart I_S g_grw ψ p dt +
          inner ℝ X (tanProj I_S g_grw ψ p dt) • norPart I_S g_grw ψ p xVec) := by
  intro g_grw u dt xVec
  have hZx : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) xVec =
      inner ℝ X (tanProj I_S g_grw ψ p xVec) := by
    rw [g_grw.apply_comm, ← inner_tanProj_apply, real_inner_comm]
  have hZdt : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) dt =
      inner ℝ X (tanProj I_S g_grw ψ p dt) := by
    rw [g_grw.apply_comm, ← inner_tanProj_apply, real_inner_comm]
  rw [normalConn_def, ambientCovDerivAlong_grwNullXi_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone
      p X]
  dsimp only [g_grw, u, dt, xVec] at hZx hZdt ⊢
  simp only [map_add, map_smul, norPart_mfderiv hψ, smul_zero, add_zero, hZx, hZdt]

/-- **Shape operator of `ξ` in `-U ×_f E` (`\label{prop:shapeoperators}`, L605)**:
`A_ξ = ((f'(u) ‖φ‖ + 1) / f(u)²) I`. -/
theorem shapeOp_grwNullXi_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) :
    let u := timelikeCoord U ψ
    let φ := spacelikeCoord U ψ
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    shapeOp I_S g_grw ψ (grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ) p =
      ((timeDeriv U (f ∘ Subtype.val) (ψ p).1 * ‖φ p‖ + 1) / f (u p) ^ 2) • LinearMap.id := by
  intro u φ g_grw
  ext X
  have hxi_diff := grwNullXi_euclidean_mdiffAt I_S U hf hf_pos ht₀ (hψ.mdifferentiableAt p)
  let dt := grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ p)
  let xVec := TauCeti.Manifold.prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
    (fun y : E ↦ (NormedSpace.fromTangentSpace y).symm y) (ψ p)
  have hZx : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) xVec =
      f (u p) * ‖φ p‖ * inner ℝ X (mgradient I_S u p) := by
    rw [g_grw.apply_comm, ← inner_tanProj_apply,
      tanProj_spacelikeCoord_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have hZdt : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ψ p X) dt =
      -inner ℝ X (mgradient I_S u p) := by
    rw [g_grw.apply_comm, ← inner_tanProj_apply,
      tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable p,
      inner_neg_left, real_inner_comm]
  rw [LinearMap.smul_apply, LinearMap.id_apply,
    shapeOp_apply (hψ.contMDiffAt (by simp) p) hxi_diff X,
    ambientCovDerivAlong_grwNullXi_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p X]
  dsimp only [g_grw, u, φ, dt, xVec] at hZx hZdt ⊢
  simp only [map_add, map_smul, tanProj_mfderiv hψ,
    tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable p,
    tanProj_spacelikeCoord_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p, hZx, hZdt]
  simp only [neg_smul, smul_neg, neg_neg, smul_smul]
  rw [← add_smul, neg_mul, mul_comm (inner ℝ X _), add_neg_cancel, zero_smul, smul_zero, zero_add]

/-- **Shape operator of `η` in `-U ×_f E` (`\label{prop:shapeoperators}`, L609–611)**:
`A_η X = -((1 + ‖∇u‖²) / (2 ‖φ‖²) + f'(u)(‖∇u‖² - 1) / (2 ‖φ‖)) X +
(f'(u) / ‖φ‖) ⟪X, ∇u⟫ ∇u + (f(u) / ‖φ‖) ∇_X ∇u`. -/
theorem shapeOp_grwNullEta_euclidean (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm) (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let φ := spacelikeCoord U ψ
    let f' := timeDeriv U (f ∘ Subtype.val) (ψ p).1
    shapeOp I_S g_grw ψ (grwNullEta I_S U hf hf_pos gF t₀ norm ψ) p X =
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * ‖φ p‖ ^ 2) +
          f' * (‖mgradient I_S u p‖ ^ 2 - 1) / (2 * ‖φ p‖)) • X +
        (f' / ‖φ p‖ * inner ℝ X (mgradient I_S u p)) • mgradient I_S u p +
        (f (u p) / ‖φ p‖) •
          CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X := by
  intro g_grw u φ f'
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have hfn : f (u p) ≠ 0 := by
    dsimp only [u]; rw [timelikeCoord_def]; exact (hf_pos (ψ p).1).ne'
  have hnorm_pos : ∀ q, 0 < ‖φ q‖ := fun q ↦
    (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone q).2
  have hnorm_eq : ∀ q, conformalTime f t₀ (u q) = ‖φ q‖ := fun q ↦
    (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone q).1.symm
  have hct_pos : ∀ q, 0 < conformalTime f t₀ (u q) := fun q ↦ hnorm_eq q ▸ hnorm_pos q
  have hfst_sm : ContMDiff I_S 𝓘(ℝ, ℝ) ∞ (fun q ↦ (ψ q).1) := contMDiff_fst.comp hψ.contMDiff
  have hf_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ f (u q)) := by
    rw [show (fun q ↦ f (u q)) = (f ∘ Subtype.val) ∘ fun q ↦ (ψ q).1 from
      funext fun q ↦ by simp [u, timelikeCoord_def]]
    exact hf.comp hfst_sm
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u := by
    rw [show u = Subtype.val ∘ fun q ↦ (ψ q).1 from funext fun _ ↦ timelikeCoord_def _ _ _]
    exact contMDiff_subtype_val.comp hfst_sm
  have hct_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ conformalTime f t₀ (u q)) := by
    rw [show (fun q ↦ conformalTime f t₀ (u q)) =
        (fun t : U ↦ conformalTime f t₀ t.1) ∘ fun q ↦ (ψ q).1 from
      funext fun q ↦ by simp [u, timelikeCoord_def]]
    exact (contMDiff_conformalTime_subtypeVal hf hf_pos ht₀).comp hfst_sm
  have hgrad_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ ‖mgradient I_S u q‖ ^ 2) :=
    contMDiff_norm_sq_mgradient (n := ∞) (hu_sm.of_le (by simp))
  let c₁ : S → ℝ := fun q ↦ -(f (u q) ^ 2 * (1 + ‖mgradient I_S u q‖ ^ 2) /
    (2 * conformalTime f t₀ (u q) ^ 2))
  let c₂ : S → ℝ := fun q ↦ f (u q) / conformalTime f t₀ (u q)
  have hc₁ : MDiffAt c₁ p := (((((hf_sm.pow 2).mul ((contMDiff_const (c := (1 : ℝ))).add
    hgrad_sm)).div₀ ((contMDiff_const (c := (2 : ℝ))).mul (hct_sm.pow 2))
    fun q ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hct_pos q).ne')).neg) p).mdifferentiableAt
    (by simp)
  have hc₂ : MDiffAt c₂ p := ((hf_sm.div₀ hct_sm fun q ↦ (hct_pos q).ne') p).mdifferentiableAt
    (by simp)
  have hxi_diff := grwNullXi_euclidean_mdiffAt I_S U hf hf_pos ht₀ (hψ.mdifferentiableAt p)
  have hnor_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
      (norPart I_S g_grw ψ q (grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ q)))) p :=
    ((contMDiff_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ) p).mdifferentiableAt (by simp)
  have hxi0 := tanProj_grwNullXi_eq_zero_of_mdiff I_S U hf hf_pos gF ht₀
    hψ.mdifferentiable hcone hgF (norm_spacelikeCoord_mdiffAt U hf hf_pos ht₀ hcone) p
  have heta_eq : grwNullEta I_S U hf hf_pos gF t₀ norm ψ = fun q ↦
      c₁ q • grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ q +
        c₂ q • norPart I_S g_grw ψ q (grwUnitTimeField (JF := 𝓘(ℝ, E)) U E (ψ q)) :=
    funext fun q ↦ grwNullEta_eq I_S U hf hf_pos gF ht₀ hψ hcone hgF
      (norm_spacelikeCoord_mdiffAt U hf hf_pos ht₀ hcone) q
  have hψ2 : ContMDiffAt I_S (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 2 ψ p := hψ.contMDiffAt (by simp) p
  rw [heta_eq, shapeOp_add hψ2 (mdifferentiableAt_smul_along I_S hc₁ hxi_diff)
      (mdifferentiableAt_smul_along I_S hc₂ hnor_diff),
    shapeOp_smul_fun hψ2 hc₁ hxi_diff hxi0,
    shapeOp_smul_fun hψ2 hc₂ hnor_diff (tanProj_norPart hψ p _)]
  dsimp only [g_grw]
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    shapeOp_grwNullXi_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p,
    LinearMap.id_apply,
    shapeOp_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p X]
  dsimp only [c₁, c₂]; rw [hnorm_eq p]; simp only [smul_add, smul_smul]
  have hX_c : -(f (u p) ^ 2 * (1 + ‖mgradient I_S u p‖ ^ 2) / (2 * ‖φ p‖ ^ 2)) *
        ((f' * ‖φ p‖ + 1) / f (u p) ^ 2) + (f (u p) / ‖φ p‖) * (f' / f (u p)) =
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * ‖φ p‖ ^ 2) +
        f' * (‖mgradient I_S u p‖ ^ 2 - 1) / (2 * ‖φ p‖)) := by
    field_simp [hfn, (hnorm_pos p).ne']; ring
  have hgrad_c : (f (u p) / ‖φ p‖) * ((f' / f (u p)) * inner ℝ X (mgradient I_S u p)) =
      f' / ‖φ p‖ * inner ℝ X (mgradient I_S u p) := by field_simp [hfn]
  dsimp only [u, φ, f'] at hX_c hgrad_c ⊢
  rw [← hX_c, ← hgrad_c, add_smul]
  abel

/-- **Proposition 3.4 (`\label{prop:shapeoperators}`, L601–623)**:
Shape operators `A_ξ`, `A_η` and null expansions `θ_ξ`, `θ_η` for a spacelike submanifold
factoring through the future nullcone `Λ⁺ ⊂ -U ×_f E`. -/
theorem prop_shapeoperators (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hgF : ∀ y (u w : TangentSpace 𝓘(ℝ, E) y), gF.inner y u w = inner ℝ u w)
    {ψ : S → U × E}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ norm)
    (hn : 0 < Module.finrank ℝ E_S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let φ := spacelikeCoord U ψ
    let f' : S → ℝ := fun q ↦ timeDeriv U (f ∘ Subtype.val) (ψ q).1
    let xi := grwNullXi (JF := 𝓘(ℝ, E)) U f t₀ norm ψ
    let eta := grwNullEta I_S U hf hf_pos gF t₀ norm ψ
    let n : ℝ := Module.finrank ℝ E_S
    (∀ p X, shapeOp I_S g_grw ψ xi p X = ((f' p * ‖φ p‖ + 1) / f (u p) ^ 2) • X) ∧
    (∀ p X, shapeOp I_S g_grw ψ eta p X =
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * ‖φ p‖ ^ 2) +
          f' p * (‖mgradient I_S u p‖ ^ 2 - 1) / (2 * ‖φ p‖)) • X +
        (f' p / ‖φ p‖ * inner ℝ X (mgradient I_S u p)) • mgradient I_S u p +
        (f (u p) / ‖φ p‖) •
          CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X) ∧
    (∀ p, nullExpansion I_S g_grw ψ xi p = (f' p * ‖φ p‖ + 1) / f (u p) ^ 2) ∧
    (∀ p, nullExpansion I_S g_grw ψ eta p =
      (-(n * (1 + ‖mgradient I_S u p‖ ^ 2)) + 2 * f (u p) * ‖φ p‖ * laplaceBeltrami I_S u p) /
          (2 * n * ‖φ p‖ ^ 2) +
        f' p / (2 * n * ‖φ p‖) * (n - (n - 2) * ‖mgradient I_S u p‖ ^ 2)) := by
  intro g_grw u φ f' xi eta n
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun p X ↦ by
      rw [shapeOp_grwNullXi_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p]; rfl,
    fun p X ↦ shapeOp_grwNullEta_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p X,
    fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [nullExpansion_def, shapeOp_grwNullXi_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p,
      map_smul, LinearMap.trace_id, finrank_tangentSpace, smul_eq_mul]
    dsimp only [u, φ, f']; change (1 / n) * (_ * n) = _; field_simp [hn_ne]
  · have hnorm_ne : ‖φ p‖ ≠ 0 :=
      (norm_spacelikeCoord_eq_conformalTime U hf hf_pos ht₀ ψ hcone p).2.ne'
    let c₀ := -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * ‖φ p‖ ^ 2) +
      f' p * (‖mgradient I_S u p‖ ^ 2 - 1) / (2 * ‖φ p‖))
    have hshape : shapeOp I_S g_grw ψ eta p =
        c₀ • LinearMap.id +
          (f' p / ‖φ p‖) • ((InnerProductSpace.toDual ℝ (TangentSpace I_S p)
            (mgradient I_S u p)).toLinearMap.smulRight (mgradient I_S u p)) +
          (f (u p) / ‖φ p‖) •
            (CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p).toLinearMap := by
      ext X
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.toDual_apply_apply]
      rw [shapeOp_grwNullEta_euclidean I_S U hf hf_pos gF ht₀ hgF hψ hcone p X,
        real_inner_comm X (mgradient I_S u p), smul_smul]
    rw [nullExpansion_def, hshape, map_add, map_add, map_smul, map_smul, map_smul,
      LinearMap.trace_id, finrank_tangentSpace, LinearMap.trace_smulRight,
      ← divergence_def, ← laplaceBeltrami_def]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    change (1 / n) * (c₀ * n + f' p / ‖φ p‖ * ‖mgradient I_S u p‖ ^ 2 +
      f (u p) / ‖φ p‖ * laplaceBeltrami I_S u p) = _
    dsimp only [c₀]
    field_simp [hn_ne, hnorm_ne]; ring

end GRWEuclidean

end Papers.arxiv_2508_13852

end
