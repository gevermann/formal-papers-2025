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

public import Papers.arxiv_2508_13852.GaussWeingarten
public import Papers.arxiv_2508_13852.ShapeOperators
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Shape Operators of `∂_t^⊥`, Lorentzian Products, and Minkowski Space (`arXiv:2508.13852`)

Shape operator, normal connection, and null expansion of `(∂_t)^⊥` in a GRW spacetime, shape
operators in Lorentzian products, and shape operators and null expansions in
Lorentz--Minkowski spacetime (Section 3 of
`arXiv:2508.13852v1`).

## Main declarations

- `shapeOp_norPart_grwUnitTimeField`, `normalConn_norPart_grwUnitTimeField`,
  `nullExpansion_norPart_grwUnitTimeField`.
- `shapeOp_grwNullXi_product`, `shapeOp_grwNullEta_product`, `prop_shapeoperators_product`.
- `shapeOp_minkowskiNullXi`, `shapeOp_minkowskiNullEta`, `coro_prop_shapeoperators`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section Lemma31

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [FiniteDimensional ℝ EF] in
private lemma norPart_grwUnitTimeField_eq (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ) (q : S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q)) =
      grwUnitTimeField (JF := JF) U F (ψ q) +
        mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ q (mgradient I_S (timelikeCoord U ψ) q) := by
  intro g_grw
  have h := tanPart_add_norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))
  rw [tanPart_def, tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable q,
    map_neg] at h
  conv_rhs => rw [← h]
  abel

variable [I_S.Boundaryless] [T2Space S]

private lemma ambientCovDerivAlong_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let c := timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p)
    let dt_nor := fun q ↦ norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))
    ambientCovDerivAlong I_S g_grw ψ dt_nor p X =
      mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p
          (CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X +
            c • (X + inner ℝ X (mgradient I_S u p) • mgradient I_S u p)) +
        (-(c * inner ℝ X (mgradient I_S u p)) • dt_nor p -
          secondFundForm I_S g_grw ψ p X (mgradient I_S u p)) := by
  intro g_grw u c dt_nor
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have htim : u = Subtype.val ∘ Prod.fst ∘ ψ := funext fun _ ↦ timelikeCoord_def _ _ _
  have htim_sm : ContMDiff I_S 𝓘(ℝ) (∞ + 1) u := by
    rw [htim]
    exact (contMDiff_subtype_val (n := ∞).comp (contMDiff_fst.comp hψ.contMDiff)).of_le (by simp)
  have hgrad_diff : MDiffAt (T% (mgradient I_S u)) p :=
    (contMDiffAt_mgradient (n := ∞) (htim_sm p)).mdifferentiableAt (by simp)
  have hdt_along : MDiffAt
      (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q) (grwUnitTimeField (JF := JF) U F (ψ q))) p :=
    ((contMDiff_grwUnitTimeField (JF := JF) U (ψ p)).comp p
      (hψ.contMDiff p)).mdifferentiableAt (by simp)
  have hdgrad_along : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q)
      (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ q (mgradient I_S u q))) p :=
    mdifferentiableAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p) hgrad_diff
  have hsplit : dt_nor = fun q ↦ grwUnitTimeField (JF := JF) U F (ψ q) +
      mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ q (mgradient I_S u q) :=
    funext fun q ↦ norPart_grwUnitTimeField_eq I_S U hf hf_pos gF hψ q
  have h1 : ambientCovDerivAlong I_S g_grw ψ
        (fun q ↦ grwUnitTimeField (JF := JF) U F (ψ q)) p X =
      mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p
          (c • (X + inner ℝ X (mgradient I_S u p) • mgradient I_S u p)) -
        (c * inner ℝ X (mgradient I_S u p)) • dt_nor p := by
    rw [ambientCovDerivAlong_comp_ambient (hψ.mdifferentiableAt p)
        ((contMDiff_grwUnitTimeField (JF := JF) U (ψ p)).mdifferentiableAt (by simp)) X,
      leviCivitaConnection_grwUnitTimeField_eq U hf hf_pos gF (ψ p)
        (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)]
    have hpair : g_grw (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)
        (grwUnitTimeField (JF := JF) U F (ψ p)) = -inner ℝ X (mgradient I_S u p) := by
      rw [g_grw.apply_comm, ← inner_tanProj_apply,
        tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable p,
        inner_neg_left, real_inner_comm]
    have hdt_eq : grwUnitTimeField (JF := JF) U F (ψ p) =
        -mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p (mgradient I_S u p) + dt_nor p := by
      have hnp := norPart_grwUnitTimeField_eq I_S U hf hf_pos gF hψ p
      dsimp only [dt_nor, u] at *; rw [hnp]; abel
    have hcu : timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (ψ p).1.1 = c := by
      dsimp only [c, u]; rw [timelikeCoord_def]
    rw [hpair, hdt_eq, hcu]
    simp only [map_add, map_smul, smul_add, smul_neg, neg_smul, neg_neg, smul_smul]
    rw [sub_eq_add_neg]; abel
  have h2 := gauss_formula hψ hgrad_diff X
  conv_lhs => rw [hsplit]
  rw [ambientCovDerivAlong_add_right hdt_along hdgrad_along X, h1, h2, map_add]
  dsimp only [g_grw]
  simp only [sub_eq_add_neg, neg_smul]
  abel

/-- **Lemma 3.1**:
`A_{∂_t^⊥} X = ∇_X ∇u + (f'(u)/f(u)) (X + ⟪X, ∇u⟫ ∇u)`. -/
theorem shapeOp_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    shapeOp I_S g_grw ψ
        (fun q ↦ norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))) p X =
      CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X +
        (timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p)) •
          (X + inner ℝ X (mgradient I_S u p) • mgradient I_S u p) := by
  intro g_grw u
  have hnor_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q)
      (norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q)))) p :=
    ((contMDiff_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ) p).mdifferentiableAt (by simp)
  rw [shapeOp_apply (hψ.contMDiffAt (by simp) p) hnor_diff X,
    ambientCovDerivAlong_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p X]
  dsimp only [g_grw, u]
  simp only [map_add, map_sub, map_smul, tanProj_mfderiv hψ, tanProj_norPart hψ,
    tanProj_secondFundForm hψ, smul_zero, sub_zero, add_zero]

/-- **Normal connection of `∂_t^⊥` (`\label{luis6}`, L465)**:
`∇^⊥_X ∂_t^⊥ = -(f'(u)/f(u) ⟪X, ∇u⟫) ∂_t^⊥ - II(X, ∇u)`. -/
theorem normalConn_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (p : S) (X : TangentSpace I_S p) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let dt_nor := norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p))
    normalConn I_S g_grw ψ
        (fun q ↦ norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))) p X =
      -(timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p) *
          inner ℝ X (mgradient I_S u p)) • dt_nor -
        secondFundForm I_S g_grw ψ p X (mgradient I_S u p) := by
  intro g_grw u dt_nor
  rw [normalConn_def, ambientCovDerivAlong_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p X]
  dsimp only [g_grw, u, dt_nor]
  simp only [map_add, map_sub, map_smul, norPart_mfderiv hψ, norPart_norPart hψ,
    norPart_secondFundForm hψ, smul_zero, zero_add]

/-- **Lemma 3.1 (trace formula, L426–430)**:
`θ_{∂_t^⊥} = (1 / n) Δu + (f'(u) / (n f(u))) (n + ‖∇u‖²)`. -/
theorem nullExpansion_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ) (p : S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ
    let n : ℝ := Module.finrank ℝ E_S
    nullExpansion I_S g_grw ψ
        (fun q ↦ norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))) p =
      (1 / n) * laplaceBeltrami I_S u p +
        (timeDeriv U (f ∘ Subtype.val) (ψ p).1 / (n * f (u p))) *
          (n + ‖mgradient I_S u p‖ ^ 2) := by
  intro g_grw u n
  let c := timeDeriv U (f ∘ Subtype.val) (ψ p).1 / f (u p)
  have hshape : shapeOp I_S g_grw ψ
        (fun q ↦ norPart I_S g_grw ψ q (grwUnitTimeField (JF := JF) U F (ψ q))) p =
      (CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p).toLinearMap +
        c • LinearMap.id +
        c • ((InnerProductSpace.toDual ℝ (TangentSpace I_S p)
          (mgradient I_S u p)).toLinearMap.smulRight (mgradient I_S u p)) := by
    ext X
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.toDual_apply_apply]
    rw [shapeOp_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p X,
      real_inner_comm X (mgradient I_S u p), smul_add, smul_smul, add_assoc]
  rw [nullExpansion_def, hshape, map_add, map_add, map_smul, map_smul,
    ← divergence_def, ← laplaceBeltrami_def, LinearMap.trace_id, finrank_tangentSpace,
    LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  change (1 / n) * (laplaceBeltrami I_S u p + c * n + c * ‖mgradient I_S u p‖ ^ 2) = _
  dsimp only [c]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Lemma31

section ProductCase

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

private lemma conformalTime_one_zero (s : ℝ) : conformalTime (fun _ ↦ 1) 0 s = s := by
  simp [conformalTime_def]

private lemma grwPhi_one_zero (s : ℝ) : grwPhi (fun _ ↦ 1) 0 s = s := by
  simp [grwPhi_def, conformalTime_one_zero]

private lemma timeDeriv_one_const (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ) ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) t = 0 := by
  rw [show ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val : (⊤ : Opens ℝ) → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
    timeDeriv_def, mvfderiv_const, zero_apply]

private lemma halfGradNullcone_product_mdiffAt {r : F → ℝ} {p : (⊤ : Opens ℝ) × F}
    (hr : ContMDiffAt JF 𝓘(ℝ) ∞ r p.2) :
    MDiffAt (T% (halfGradNullcone (JF := JF) ⊤ (fun _ ↦ 1) 0 r)) p := by
  have : IsManifold JF (∞ + 1) F := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun q : (⊤ : Opens ℝ) × F ↦ TotalSpace.mk' (ℝ × EF) q
        (q.1.1 • grwUnitTimeField (JF := JF) ⊤ F q)) p :=
    contMDiffAt_smul_along (𝓘(ℝ, ℝ).prod JF) (ψ := id)
      ((contMDiff_subtype_val (n := ∞).comp contMDiff_fst) p)
      (contMDiff_grwUnitTimeField (JF := JF) ⊤ p)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod JF) (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun q : (⊤ : Opens ℝ) × F ↦ TotalSpace.mk' (ℝ × EF) q
        (TauCeti.Manifold.prodVectorField (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y ↦ r y • mgradient JF r y) q)) p :=
    contMDiffAt_prodVectorField ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) p.1)
      (hr.smul_section (contMDiffAt_mgradient (n := ∞) (hr.of_le (by simp))))
  refine ((contMDiffAt_add_along (𝓘(ℝ, ℝ).prod JF) h1 h2).mdifferentiableAt
    (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [TotalSpace.mk']
  congr 1
  rw [halfGradNullcone_def, grwPhi_one_zero, one_pow, div_one]
  congr 1
  apply (TauCeti.Manifold.tangentSpaceProdEquiv q).injective
  rw [map_smul, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
  ext <;> simp

/-- **Proposition 3.2 (part 1, L474)**:
In a Lorentzian product `-ℝ × F`, `A_ξ X = -⟪X, ∇u⟫ ∇u + (∇^F_{X̂} (r Dr))^⊤`. -/
theorem shapeOp_grwNullXi_product
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {r : F → ℝ} {ψ : S → (⊤ : Opens ℝ) × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) contMDiff_const
        (fun _ ↦ one_pos) gF) ψ)
    (hr : ∀ q, ContMDiffAt JF 𝓘(ℝ) ∞ r (spacelikeCoord ⊤ ψ q))
    (p : S) (X : TangentSpace I_S p) :
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val :
        (⊤ : Opens ℝ) → ℝ) := contMDiff_const
    let g_prod := grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) hf
      (fun _ ↦ one_pos) gF
    let u := timelikeCoord ⊤ ψ
    let x_hat := (TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)
      (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)).2
    shapeOp I_S g_prod ψ (grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ) p X =
      -inner ℝ X (mgradient I_S u p) • mgradient I_S u p +
        tanProj I_S g_prod ψ p ((TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)).symm (0,
          CovariantDerivative.leviCivitaConnection JF F
            (fun y ↦ r y • mgradient JF r y) (ψ p).2 x_hat)) := by
  intro hf g_prod u x_hat
  have hrp : ContMDiffAt JF 𝓘(ℝ) ∞ r (ψ p).2 := spacelikeCoord_def ⊤ ψ p ▸ hr p
  have hW : MDiffAt (T% (halfGradNullcone (JF := JF) ⊤ (fun _ ↦ 1) 0 r)) (ψ p) :=
    halfGradNullcone_product_mdiffAt hrp
  have hxi_diff : MDifferentiableAt I_S (𝓘(ℝ, ℝ).prod JF).tangent
      (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q)
        (grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ q)) p :=
    (hW.comp p (hψ.mdifferentiableAt p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [TotalSpace.mk', Function.comp_apply]; rw [grwNullXi_def])
  have hpair : g_prod (ψ p) (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)
      (grwUnitTimeField (JF := JF) ⊤ F (ψ p)) = -inner ℝ X (mgradient I_S u p) := by
    rw [g_prod.apply_comm, ← inner_tanProj_apply,
      tanProj_grwUnitTimeField I_S ⊤ hf (fun _ ↦ one_pos) gF hψ.mdifferentiable p,
      inner_neg_left, real_inner_comm]
  rw [shapeOp_apply (hψ.contMDiffAt (by simp) p) hxi_diff X,
    show grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ =
      fun q ↦ halfGradNullcone (JF := JF) ⊤ (fun _ ↦ 1) 0 r (ψ q) from
      funext fun q ↦ grwNullXi_def ⊤ (fun _ ↦ 1) 0 r ψ q,
    ambientCovDerivAlong_comp_ambient (hψ.mdifferentiableAt p) hW X,
    leviCivitaConnection_halfGradNullcone_product gF hgF hrp
      (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X),
    map_add, map_smul, hpair, neg_neg,
    tanProj_grwUnitTimeField I_S ⊤ hf (fun _ ↦ one_pos) gF hψ.mdifferentiable p,
    smul_neg, neg_smul]

/-- **Proposition 3.2 (part 2, L478)**:
In a Lorentzian product `-ℝ × F`,
`A_η X = ((1 + ‖∇u‖²) / (2 u²)) (⟪X, ∇u⟫ ∇u - (∇^F_{X̂}(r Dr))^⊤) + u⁻¹ ∇_X ∇u`. -/
theorem shapeOp_grwNullEta_product
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {r : F → ℝ} {ψ : S → (⊤ : Opens ℝ) × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) contMDiff_const
        (fun _ ↦ one_pos) gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone ⊤ (fun _ ↦ 1) 0 r)
    (hr : ∀ q, ContMDiffAt JF 𝓘(ℝ) ∞ r (spacelikeCoord ⊤ ψ q))
    (p : S) (X : TangentSpace I_S p) :
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val :
        (⊤ : Opens ℝ) → ℝ) := contMDiff_const
    let g_prod := grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) hf
      (fun _ ↦ one_pos) gF
    let u := timelikeCoord ⊤ ψ
    let x_hat := (TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)
      (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)).2
    shapeOp I_S g_prod ψ (grwNullEta I_S ⊤ hf (fun _ ↦ one_pos) gF 0 r ψ) p X =
      ((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) •
          (inner ℝ X (mgradient I_S u p) • mgradient I_S u p -
            tanProj I_S g_prod ψ p ((TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)).symm (0,
              CovariantDerivative.leviCivitaConnection JF F
                (fun y ↦ r y • mgradient JF r y) (ψ p).2 x_hat))) +
        (u p)⁻¹ • CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X := by
  intro hf g_prod u x_hat
  have : PreconnectedSpace (⊤ : Opens ℝ) := preconnectedSpace_top_opens
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have hu_pos : ∀ q, 0 < u q := fun q ↦ by
    dsimp only [u]; rw [timelikeCoord_def]; exact (mem_grwFutureNullcone.mp (hcone q)).2
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u := by
    rw [show u = Subtype.val ∘ Prod.fst ∘ ψ from funext fun _ ↦ timelikeCoord_def _ _ _]
    exact contMDiff_subtype_val.comp (contMDiff_fst.comp hψ.contMDiff)
  have hgrad_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ ‖mgradient I_S u q‖ ^ 2) :=
    contMDiff_norm_sq_mgradient (n := ∞) (hu_sm.of_le (by simp))
  let c₁ : S → ℝ := fun q ↦ -((1 + ‖mgradient I_S u q‖ ^ 2) / (2 * u q ^ 2))
  let c₂ : S → ℝ := fun q ↦ (u q)⁻¹
  have hc₁ : MDiffAt c₁ p := (((((contMDiff_const (c := (1 : ℝ))).add hgrad_sm).div₀
    ((contMDiff_const (c := (2 : ℝ))).mul (hu_sm.pow 2))
    fun q ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_pos q).ne')).neg) p).mdifferentiableAt
    (by simp)
  have hc₂ : MDiffAt c₂ p := ((hu_sm.inv₀ fun q ↦ (hu_pos q).ne') p).mdifferentiableAt (by simp)
  have hr_diff : ∀ q, MDifferentiableAt JF 𝓘(ℝ) r (spacelikeCoord ⊤ ψ q) :=
    fun q ↦ (hr q).mdifferentiableAt (by simp)
  have heta_eq : grwNullEta I_S ⊤ hf (fun _ ↦ one_pos) gF 0 r ψ =
      fun q ↦ c₁ q • grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ q +
        c₂ q • norPart I_S g_prod ψ q (grwUnitTimeField (JF := JF) ⊤ F (ψ q)) := by
    ext q
    have hq := grwNullEta_eq I_S ⊤ hf (fun _ ↦ one_pos) gF (Set.mem_univ 0) hψ hcone hgF hr_diff q
    simpa only [conformalTime_one_zero, one_pow, one_mul, one_div, c₁, c₂] using hq
  have hrp : ContMDiffAt JF 𝓘(ℝ) ∞ r (ψ p).2 := spacelikeCoord_def ⊤ ψ p ▸ hr p
  have hxi_diff : MDifferentiableAt I_S (𝓘(ℝ, ℝ).prod JF).tangent
      (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q)
        (grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ q)) p :=
    ((halfGradNullcone_product_mdiffAt hrp).comp p (hψ.mdifferentiableAt p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [TotalSpace.mk', Function.comp_apply]; rw [grwNullXi_def])
  have hnor_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × EF) (ψ q)
      (norPart I_S g_prod ψ q (grwUnitTimeField (JF := JF) ⊤ F (ψ q)))) p :=
    ((contMDiff_norPart_grwUnitTimeField I_S ⊤ hf (fun _ ↦ one_pos) gF hψ) p).mdifferentiableAt
      (by simp)
  have hxi_nor : tanProj I_S g_prod ψ p (grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ p) = 0 :=
    tanProj_grwNullXi_eq_zero_of_mdiff I_S ⊤ hf (fun _ ↦ one_pos) gF (Set.mem_univ 0)
      hψ.mdifferentiable hcone hgF hr_diff p
  have hψ2 : ContMDiffAt I_S (𝓘(ℝ, ℝ).prod JF) 2 ψ p := hψ.contMDiffAt (by simp) p
  rw [heta_eq, shapeOp_add hψ2 (mdifferentiableAt_smul_along I_S hc₁ hxi_diff)
      (mdifferentiableAt_smul_along I_S hc₂ hnor_diff),
    shapeOp_smul_fun hψ2 hc₁ hxi_diff hxi_nor,
    shapeOp_smul_fun hψ2 hc₂ hnor_diff (tanProj_norPart hψ p _)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [shapeOp_grwNullXi_product I_S gF hgF hψ hr p X,
    shapeOp_norPart_grwUnitTimeField I_S ⊤ hf (fun _ ↦ one_pos) gF hψ p X,
    timeDeriv_one_const, zero_div, zero_smul, add_zero]
  dsimp only [c₁, c₂, g_prod, u, x_hat]
  simp only [neg_smul, smul_add, sub_eq_add_neg]
  congr 1
  simp only [smul_neg, neg_neg]

/-- **Proposition 3.2 (`\label{prop:shapeoperators_product}`, L470–480)**:
Combined formulas for `A_ξ` and `A_η` in a Lorentzian product `-ℝ × F`. -/
theorem prop_shapeoperators_product
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ y (u w : TangentSpace JF y), gF.inner y u w = inner ℝ u w)
    {r : F → ℝ} {ψ : S → (⊤ : Opens ℝ) × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) contMDiff_const
        (fun _ ↦ one_pos) gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone ⊤ (fun _ ↦ 1) 0 r)
    (hr : ∀ q, ContMDiffAt JF 𝓘(ℝ) ∞ r (spacelikeCoord ⊤ ψ q)) :
    let hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val :
        (⊤ : Opens ℝ) → ℝ) := contMDiff_const
    let g_prod := grwWarpedMetric ⊤ ((fun _ : ℝ ↦ (1 : ℝ)) ∘ Subtype.val) hf
      (fun _ ↦ one_pos) gF
    let u := timelikeCoord ⊤ ψ
    let xi := grwNullXi (JF := JF) ⊤ (fun _ ↦ 1) 0 r ψ
    let eta := grwNullEta I_S ⊤ hf (fun _ ↦ one_pos) gF 0 r ψ
    (∀ p X, shapeOp I_S g_prod ψ xi p X =
      -inner ℝ X (mgradient I_S u p) • mgradient I_S u p +
        tanProj I_S g_prod ψ p ((TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)).symm (0,
          CovariantDerivative.leviCivitaConnection JF F (fun y ↦ r y • mgradient JF r y)
            (ψ p).2 (TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)
              (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)).2))) ∧
    (∀ p X, shapeOp I_S g_prod ψ eta p X =
      ((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) •
          (inner ℝ X (mgradient I_S u p) • mgradient I_S u p -
            tanProj I_S g_prod ψ p ((TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)).symm (0,
              CovariantDerivative.leviCivitaConnection JF F (fun y ↦ r y • mgradient JF r y)
                (ψ p).2 (TauCeti.Manifold.tangentSpaceProdEquiv (ψ p)
                  (mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p X)).2))) +
        (u p)⁻¹ • CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X) :=
  ⟨fun p X ↦ shapeOp_grwNullXi_product I_S gF hgF hψ hr p X,
   fun p X ↦ shapeOp_grwNullEta_product I_S gF hgF hψ hcone hr p X⟩

end ProductCase

section LorentzMinkowski

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tanProj_minkowskiTimeVec {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ) (p : S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    tanProj I_S (minkowskiMetric E) ψ p
        ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) =
      -mgradient I_S u p := by
  intro u
  symm; rw [eq_tanProj_iff]; intro v; rw [inner_neg_left, inner_mgradient]
  let hlin : ℝ × E →L[ℝ] ℝ := -(minkowskiBilinCLM E).flip (minkowskiTimeVec E)
  rw [show u = (fun y : ℝ × E ↦ hlin y) ∘ ψ from funext fun q ↦ by simp [u, hlin],
    mvfderiv_comp_apply p hlin.differentiableAt.mdifferentiableAt (hψ.mdifferentiableAt p) v,
    mvfderiv_eq_fderiv, hlin.fderiv]
  let w : ℝ × E := NormedSpace.fromTangentSpace (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
  have h1 : -((hlin.comp (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap)
      (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)) = -w.1 := by
    change -(hlin w) = _
    simp [hlin, ContinuousLinearMap.flip_apply, minkowskiTimeVec_def]
  have h2 : minkowskiMetric E (ψ p)
      ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E))
      (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v) = -w.1 := by
    rw [minkowskiMetric_apply]
    change minkowskiBilinCLM E (minkowskiTimeVec E) w = _
    simp [minkowskiTimeVec_def]
  change -((hlin.comp (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap)
      (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)) = _
  rw [h1, h2]

variable [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]

private lemma contMDiff_norPart_minkowskiTimeVec {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ) :
    ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (norPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E)))) := fun p ↦ by
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u := by
    rw [show u = fun q ↦ (ψ q).1 from funext fun q ↦ by
      simp [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def]]
    exact contDiff_fst.contMDiff.comp hψ.contMDiff
  have he1 : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E))) :=
    ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
      contDiff_const).comp hψ.contMDiff
  have htan : ContMDiffAt I_S (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (tanPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E)))) p :=
    (contMDiffAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p)
      (contMDiff_neg_mgradient (n := ∞) (hu_sm.of_le (by simp)) p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [tanPart_def, tanProj_minkowskiTimeVec I_S hψ q])
  exact (contMDiffAt_add_along I_S (he1 p) (contMDiffAt_neg_along I_S htan)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [norPart_def, sub_eq_add_neg])

variable [I_S.Boundaryless] [T2Space S] [FiniteDimensional ℝ E]

private lemma shapeOp_norPart_minkowskiTimeVec {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ) (p : S)
    (X : TangentSpace I_S p) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    shapeOp I_S (minkowskiMetric E) ψ
        (fun q ↦ norPart I_S (minkowskiMetric E) ψ q
          ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E))) p X =
      CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p X := by
  intro u
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have hu_sm : ContMDiff I_S 𝓘(ℝ) (∞ + 1) u := by
    rw [show u = fun q ↦ (ψ q).1 from funext fun q ↦ by
      simp [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def]]
    exact (contDiff_fst.contMDiff.comp hψ.contMDiff).of_le (by simp)
  have hgrad_diff : MDiffAt (T% (mgradient I_S u)) p :=
    (contMDiffAt_mgradient (n := ∞) (hu_sm p)).mdifferentiableAt (by simp)
  have he1_along : MDifferentiableAt I_S (𝓘(ℝ, ℝ × E)).tangent
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E))) p :=
    ((((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
      contDiff_const).comp hψ.contMDiff) p).mdifferentiableAt (by simp)
  have hdgrad_along : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
      (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ q (mgradient I_S u q))) p :=
    mdifferentiableAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p) hgrad_diff
  have hnor_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
      (norPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E)))) p :=
    (contMDiff_norPart_minkowskiTimeVec I_S hψ p).mdifferentiableAt (by simp)
  have hsplit : (fun q ↦ norPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E))) =
      fun q ↦ (NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E) +
        mfderiv I_S 𝓘(ℝ, ℝ × E) ψ q (mgradient I_S u q) := by
    ext q
    have h := tanPart_add_norPart I_S (minkowskiMetric E) ψ q
      ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E))
    rw [tanPart_def, tanProj_minkowskiTimeVec I_S hψ q, map_neg] at h
    conv_rhs => rw [← h]
    abel
  have he1_amb : MDifferentiableAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ × E)).tangent
      (T% (fun y : ℝ × E ↦ (NormedSpace.fromTangentSpace y).symm (minkowskiTimeVec E))) (ψ p) :=
    (((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
      contDiff_const) (ψ p)).mdifferentiableAt (by simp)
  rw [shapeOp_apply (hψ.contMDiffAt (by simp) p) hnor_diff X, hsplit,
    ambientCovDerivAlong_add_right he1_along hdgrad_along X,
    ambientCovDerivAlong_comp_ambient (hψ.mdifferentiableAt p) he1_amb X,
    show (fun y : ℝ × E ↦ (NormedSpace.fromTangentSpace y).symm (minkowskiTimeVec E)) =
        fun _ ↦ minkowskiTimeVec E from rfl,
    leviCivitaConnection_minkowskiMetric_const E (minkowskiTimeVec E), zero_add,
    gauss_formula hψ hgrad_diff X, map_sub, tanProj_mfderiv hψ, tanProj_secondFundForm hψ,
    sub_zero]

/-- **Corollary 3.3 (shape operator of `ξ`, L500)**:
In Lorentz--Minkowski spacetime `ℝ × E`, `A_ξ = I`. -/
theorem shapeOp_minkowskiNullXi {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ) (p : S) :
    shapeOp I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = LinearMap.id := by
  ext X
  let V : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm y
  have hV : MDifferentiableAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ × E)).tangent (T% V) (ψ p) :=
    (((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
      contDiff_id) (ψ p)).mdifferentiableAt (by simp)
  have hxi_diff : MDifferentiableAt I_S (𝓘(ℝ, ℝ × E)).tangent
      (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullXi ψ q)) p :=
    (hV.comp p (hψ.mdifferentiableAt p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [TotalSpace.mk', Function.comp_apply, V]; rw [minkowskiNullXi_def])
  have hid : (fun y : ℝ × E ↦ NormedSpace.fromTangentSpace y (V y)) = id := rfl
  rw [shapeOp_apply (hψ.contMDiffAt (by simp) p) hxi_diff X,
    show minkowskiNullXi ψ = fun q ↦ V (ψ q) from funext fun q ↦ minkowskiNullXi_def ψ q,
    ambientCovDerivAlong_comp_ambient (hψ.mdifferentiableAt p) hV X,
    leviCivitaConnection_minkowskiMetric_apply E hV, hid, fderiv_id,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.symm_apply_apply,
    tanProj_mfderiv hψ, LinearMap.id_apply]

/-- **Corollary 3.3 (shape operator of `η`, L504–510)**:
`A_η = -((1 + ‖∇u‖²) / (2 u²)) I + u⁻¹ ∇²u`. -/
theorem shapeOp_minkowskiNullEta {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E) (p : S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    shapeOp I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p =
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) • LinearMap.id +
        (u p)⁻¹ •
          (CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p).toLinearMap := by
  intro u
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have hu_eq : ∀ q, u q = (ψ q).1 := fun q ↦ by
    simp [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def]
  have hu_pos : ∀ q, 0 < u q := fun q ↦ hu_eq q ▸ ((mem_futureLightCone E).mp (hcone q)).2
  have hu_sm : ContMDiff I_S 𝓘(ℝ) ∞ u := by
    rw [show u = fun q ↦ (ψ q).1 from funext hu_eq]
    exact contDiff_fst.contMDiff.comp hψ.contMDiff
  let c₁ : S → ℝ := fun q ↦ -((1 + ‖mgradient I_S u q‖ ^ 2) / (2 * u q ^ 2))
  let c₂ : S → ℝ := fun q ↦ (u q)⁻¹
  have hc₁ : MDiffAt c₁ p := (((((contMDiff_const (c := (1 : ℝ))).add
    (contMDiff_norm_sq_mgradient (n := ∞) (hu_sm.of_le (by simp)))).div₀
    ((contMDiff_const (c := (2 : ℝ))).mul (hu_sm.pow 2))
    fun q ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_pos q).ne')).neg) p).mdifferentiableAt
    (by simp)
  have hc₂ : MDiffAt c₂ p := ((hu_sm.inv₀ fun q ↦ (hu_pos q).ne') p).mdifferentiableAt (by simp)
  have hnf := coro_prop_null_frame I_S hψ hcone
  have hxi_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullXi ψ q)) p :=
    (hnf.1 p).mdifferentiableAt (by simp)
  have hnor_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q)
      (norPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E)))) p :=
    (contMDiff_norPart_minkowskiTimeVec I_S hψ p).mdifferentiableAt (by simp)
  have heta_eq : minkowskiNullEta I_S ψ = fun q ↦ c₁ q • minkowskiNullXi ψ q +
      c₂ q • norPart I_S (minkowskiMetric E) ψ q
        ((NormedSpace.fromTangentSpace (ψ q)).symm (minkowskiTimeVec E)) := by
    ext q; simp [minkowskiNullEta_def, minkowskiNullXi_def, c₁, c₂, u]
  have hψ2 : ContMDiffAt I_S 𝓘(ℝ, ℝ × E) 2 ψ p := hψ.contMDiffAt (by simp) p
  rw [heta_eq, shapeOp_add hψ2 (mdifferentiableAt_smul_along I_S hc₁ hxi_diff)
      (mdifferentiableAt_smul_along I_S hc₂ hnor_diff),
    shapeOp_smul_fun hψ2 hc₁ hxi_diff (hnf.2.2.1 p),
    shapeOp_smul_fun hψ2 hc₂ hnor_diff (tanProj_norPart hψ p _),
    shapeOp_minkowskiNullXi I_S hψ p]
  ext X
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    LinearMap.id_apply, c₁, c₂]
  rw [shapeOp_norPart_minkowskiTimeVec I_S hψ p X]

/-- **Corollary 3.3 (`\label{coro:prop:shapeoperators}`, L496–523)**:
Shape operators and null expansions along the future light cone in Lorentz--Minkowski spacetime:
`A_ξ = I`, `A_η = -((1 + ‖∇u‖²) / (2 u²)) I + u⁻¹ ∇²u`, `θ_ξ = 1`, and
`θ_η = (-n (1 + ‖∇u‖²) + 2 u Δu) / (2 n u²)`. -/
theorem coro_prop_shapeoperators {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    let xi := minkowskiNullXi ψ
    let eta := minkowskiNullEta I_S ψ
    (∀ p, shapeOp I_S (minkowskiMetric E) ψ xi p = LinearMap.id) ∧
    (∀ p, shapeOp I_S (minkowskiMetric E) ψ eta p =
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) • LinearMap.id +
        (u p)⁻¹ •
          (CovariantDerivative.leviCivitaConnection I_S S (mgradient I_S u) p).toLinearMap) ∧
    (∀ p, nullExpansion I_S (minkowskiMetric E) ψ xi p = 1) ∧
    (∀ p, nullExpansion I_S (minkowskiMetric E) ψ eta p =
      (-(Module.finrank ℝ E_S : ℝ) * (1 + ‖mgradient I_S u p‖ ^ 2) +
          2 * u p * laplaceBeltrami I_S u p) /
        (2 * (Module.finrank ℝ E_S : ℝ) * u p ^ 2)) := by
  intro u xi eta
  have hn_ne : (Module.finrank ℝ E_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu_pos : ∀ p, 0 < u p := fun p ↦ by
    have h := ((mem_futureLightCone E).mp (hcone p)).2
    simpa [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
  refine ⟨fun p ↦ shapeOp_minkowskiNullXi I_S hψ p,
    fun p ↦ shapeOp_minkowskiNullEta I_S hψ hcone p, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [nullExpansion_def, shapeOp_minkowskiNullXi I_S hψ p, LinearMap.trace_id,
      finrank_tangentSpace]
    field_simp [hn_ne]
  · rw [nullExpansion_def, shapeOp_minkowskiNullEta I_S hψ hcone p, map_add, map_smul, map_smul,
      LinearMap.trace_id, finrank_tangentSpace, ← divergence_def, ← laplaceBeltrami_def]
    simp only [smul_eq_mul]
    have hu_ne : -minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E) ≠ 0 := (hu_pos p).ne'
    dsimp only [u]
    field_simp [hn_ne, hu_ne]

end LorentzMinkowski

end Papers.arxiv_2508_13852

end
