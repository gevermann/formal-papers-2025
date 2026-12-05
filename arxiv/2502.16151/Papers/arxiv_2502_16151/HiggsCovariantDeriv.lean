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

public import Papers.arxiv_2502_16151.HiggsFieldTheory
public import Papers.arxiv_2502_16151.Connections
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Covariant Derivative on Higgs Fields and Gauge Covariance

Formalization of the infinitesimal representation, Higgs covariant derivative, and gauge
covariance law in Section 5 (`SciPostversion2__1_.tex:553-564`) of Borsboom and Posthuma
(`arXiv:2502.16151v4`):

* `higgsInfinitesimalRep`, `higgsInfinitesimalRepBilin`: infinitesimal Lie algebra action
  `dρ : 𝔤 →L[ℝ] (V →L[ℝ] V)`.
* `higgsCovDeriv`, `gaugeActLocalConnection`, `higgsCovDeriv_gaugeCovariant`: covariant derivative
  `D_A φ = dφ + dρ(A) • φ` and `D_{A^g}(g • φ) = g • D_A φ`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric MulOpposite Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Covariant Derivative on Higgs Fields and Gauge Equivariance -/

section HiggsCovariantDerivative

variable {EG HG : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul IG 𝓘(ℝ, V) ∞ G V]

private def smulCLM (g : G) : V →L[ℝ] V :=
  (DistribSMul.toLinearMap ℝ V g).toContinuousLinearMap

/-- Infinitesimal representation `dρ : 𝔤 →L[ℝ] (V →L[ℝ] V)` associated with a smooth linear
`G`-action on `V`, defined by `dρ(ξ)(v) = d₁(g ↦ g • v)(ξ)`. -/
def higgsInfinitesimalRep (ξ : AdjointLieFiber IG G) : V →L[ℝ] V :=
  (TauCeti.fundamentalLinearMap IG G V ξ.val).toContinuousLinearMap

omit [LieGroup IG ∞ G] in
@[simp]
theorem higgsInfinitesimalRep_apply (ξ : AdjointLieFiber IG G) (v : V) :
    higgsInfinitesimalRep (IG := IG) (G := G) (V := V) ξ v =
      mvfderiv IG (fun g : G ↦ g • v) 1 ξ.val := by
  change (TauCeti.fundamentalLinearMap IG G V ξ.val) v = _
  exact TauCeti.fundamentalLinearMap_apply ξ.val v

theorem higgsInfinitesimalRep_adjoint [CompleteSpace EG]
    (g : G) (ξ : AdjointLieFiber IG G) (v : V) :
    higgsInfinitesimalRep (IG := IG) (G := G) (V := V) (g • ξ) (g • v) =
      g • higgsInfinitesimalRep (IG := IG) (G := G) (V := V) ξ v := by
  rw [higgsInfinitesimalRep_apply, higgsInfinitesimalRep_apply, AdjointLieFiber.val_gsmul]
  have h1 : mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ h • (g • v)) 1
      (TauCeti.Lie.adjointContinuousLinearMap (I := IG) g ξ.val) =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ g • y) v
        (mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ h • v) 1 ξ.val) := by
    have hcomp := (TauCeti.mfderiv_smul_fundamentalVectorField (I := IG) (I' := 𝓘(ℝ, V))
      (M := V) g ξ.val v).symm
    rw [TauCeti.fundamentalVectorField_apply, TauCeti.fundamentalVectorField_apply] at hcomp
    exact hcomp
  let L : V →L[ℝ] V := smulCLM g
  have hL : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V ↦ L y) v = L :=
    L.hasFDerivAt.hasMFDerivAt.mfderiv
  have hLg : (fun y : V ↦ g • y) = ⇑L := funext fun y ↦ rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, h1, hLg, hL,
    ← mvfderiv_apply_eq_mfderiv_apply (I := IG) (F := V)]
  rfl

variable (IG G V) in
/-- Continuous bilinear evaluation pairing `AdjointLieFiber IG G →L[ℝ] V →L[ℝ] V` induced by
`higgsInfinitesimalRep` when `AdjointLieFiber IG G` is finite-dimensional. -/
def higgsInfinitesimalRepBilin [FiniteDimensional ℝ EG] :
    AdjointLieFiber IG G →L[ℝ] V →L[ℝ] V :=
  ({ toFun := higgsInfinitesimalRep (IG := IG) (G := G) (V := V)
     map_add' := fun ξ η ↦ ContinuousLinearMap.ext fun v ↦ by
       simp only [add_apply, higgsInfinitesimalRep_apply, AdjointLieFiber.val_add]
       have h := LinearMap.congr_fun
         ((TauCeti.fundamentalLinearMap IG G V).map_add ξ.val η.val) v
       simpa only [LinearMap.add_apply, TauCeti.fundamentalLinearMap_apply] using h
     map_smul' := fun c ξ ↦ ContinuousLinearMap.ext fun v ↦ by
       simp only [smul_apply, RingHom.id_apply, higgsInfinitesimalRep_apply,
         AdjointLieFiber.val_smul]
       have h := LinearMap.congr_fun
         ((TauCeti.fundamentalLinearMap IG G V).map_smul c ξ.val) v
       simpa only [LinearMap.smul_apply, RingHom.id_apply,
         TauCeti.fundamentalLinearMap_apply] using h } :
      AdjointLieFiber IG G →ₗ[ℝ] V →L[ℝ] V).toContinuousLinearMap

@[simp]
theorem higgsInfinitesimalRepBilin_apply [FiniteDimensional ℝ EG]
    (ξ : AdjointLieFiber IG G) (v : V) :
    higgsInfinitesimalRepBilin IG G V ξ v =
      higgsInfinitesimalRep (IG := IG) (G := G) (V := V) ξ v :=
  (rfl)

section ManifoldBase

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- Covariant derivative `D_A φ = dφ + dρ(A) • φ` of a trivialized Higgs field `φ : C^∞(B, V)`
with respect to a local connection 1-form `A : Ω¹(B, 𝔤)` (`SciPostversion2__1_.tex:553-556`). -/
def higgsCovDeriv [FiniteDimensional ℝ EG]
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    SmoothForm IB B V 1 :=
  TauCeti.mextDerivₗ IB 0 (SmoothForm.ofFunction φ) +
    SmoothForm.wedgeWith (higgsInfinitesimalRepBilin IG G V) A (SmoothForm.ofFunction φ)

theorem higgsCovDeriv_def [FiniteDimensional ℝ EG]
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsCovDeriv A φ =
      TauCeti.mextDerivₗ IB 0 (SmoothForm.ofFunction φ) +
        SmoothForm.wedgeWith (higgsInfinitesimalRepBilin IG G V) A (SmoothForm.ofFunction φ) :=
  (rfl)

@[simp]
theorem higgsCovDeriv_apply [FiniteDimensional ℝ EG]
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯)
    (b : B) (v : TangentSpace IB b) :
    (higgsCovDeriv A φ).1 b ![v] =
      mvfderiv IB φ b v + higgsInfinitesimalRep (IG := IG) (G := G) (A.1 b ![v]) (φ b) := by
  change (TauCeti.mextDerivₗ IB 0 (SmoothForm.ofFunction φ)).1 b ![v] +
      (SmoothForm.wedgeWith (higgsInfinitesimalRepBilin IG G V) A
        (SmoothForm.ofFunction φ)).1 b ![v] = _
  rw [TauCeti.mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero,
    SmoothForm.wedgeWith_apply_zero_right, congrFun (SmoothForm.ofFunction_apply_zero φ) b,
    higgsInfinitesimalRepBilin_apply]

@[simp]
theorem higgsCovDeriv_zero [FiniteDimensional ℝ EG]
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) :
    higgsCovDeriv A (0 : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) = 0 := by
  apply SmoothBundleForm.ext; intro b v
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, higgsCovDeriv_apply]
  change mvfderiv IB (fun _ : B ↦ (0 : V)) b (v 0) + higgsInfinitesimalRep (A.1 b ![v 0]) 0 = 0
  rw [mvfderiv_const, zero_apply, map_zero, add_zero]

theorem higgsCovDeriv_add [FiniteDimensional ℝ EG]
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) (φ ψ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) :
    higgsCovDeriv A (φ + ψ) = higgsCovDeriv A φ + higgsCovDeriv A ψ := by
  apply SmoothBundleForm.ext; intro b v
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
  change (higgsCovDeriv A (φ + ψ)).1 b ![v 0] =
    (higgsCovDeriv A φ).1 b ![v 0] + (higgsCovDeriv A ψ).1 b ![v 0]
  rw [higgsCovDeriv_apply, higgsCovDeriv_apply, higgsCovDeriv_apply]
  have hdiff := mvfderiv_add ((φ.contMDiff.mdifferentiable (by simp)) b)
    ((ψ.contMDiff.mdifferentiable (by simp)) b)
  change mvfderiv IB (⇑φ + ⇑ψ) b (v 0) + higgsInfinitesimalRep (A.1 b ![v 0]) (φ b + ψ b) = _
  rw [hdiff, add_apply, map_add]; abel

/-- Gauge-transformed local connection 1-form `A^g := Ad_g A + g dg⁻¹ = Ad_g A - (dg) g⁻¹`
for the left action `g • φ` (dual to `A^{g⁻¹} = Ad_{g⁻¹} A + g⁻¹ dg`). -/
def gaugeActLocalConnection [FiniteDimensional ℝ EB]
    (g : C^∞⟮IB, B; IG, G⟯) (A : SmoothForm IB B (AdjointLieFiber IG G) 1) :
    SmoothForm IB B (AdjointLieFiber IG G) 1 :=
  ⟨fun b ↦ (AdjointLieFiber.adjointCLM IG (g b)).compContinuousAlternatingMap (A.1 b) +
      (leftMaurerCartanForm g⁻¹).1 b,
    by
      refine TauCeti.IsSmoothForm.mem_smoothBundleForms ?_
      refine TauCeti.IsSmoothForm.add ?_ (leftMaurerCartanForm g⁻¹).isSmoothForm
      refine TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun b₀ w ↦ ?_
      have hA := TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
        A.isSmoothForm b₀ w
      refine (g.contMDiff.contMDiffAt.smul hA).congr_of_eventuallyEq (.of_forall fun b ↦ ?_)
      simp [ContinuousLinearMap.compContinuousAlternatingMap_coe,
        AdjointLieFiber.adjointCLM_apply]⟩

@[simp]
theorem gaugeActLocalConnection_apply [FiniteDimensional ℝ EB] (g : C^∞⟮IB, B; IG, G⟯)
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1) (b : B) (v : TangentSpace IB b) :
    (gaugeActLocalConnection g A).1 b ![v] =
      g b • A.1 b ![v] + (leftMaurerCartanForm g⁻¹).1 b ![v] := by
  change (AdjointLieFiber.adjointCLM IG (g b)) (A.1 b ![v]) +
    (leftMaurerCartanForm g⁻¹).1 b ![v] = _
  rw [AdjointLieFiber.adjointCLM_apply]

private theorem mvfderiv_higgsFieldSmul_apply
    (g : C^∞⟮IB, B; IG, G⟯) (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯)
    (b : B) (v : TangentSpace IB b) :
    mvfderiv IB (⇑(higgsFieldSmul g φ)) b v =
      g b • mvfderiv IB (⇑φ) b v +
        higgsInfinitesimalRep (IG := IG) (G := G) (-(leftMaurerCartanForm g⁻¹).1 b ![v])
          (g b • φ b) := by
  have hg : MDifferentiableAt IB IG g b := (g.contMDiff.mdifferentiable (by simp)) b
  have hφ : MDifferentiableAt IB 𝓘(ℝ, V) φ b := (φ.contMDiff.mdifferentiable (by simp)) b
  have hsmul : MDifferentiableAt (IG.prod 𝓘(ℝ, V)) 𝓘(ℝ, V)
      (fun p : G × V ↦ p.1 • p.2) (g b, φ b) :=
    ((ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, V)) (n := ∞)).mdifferentiable
      (by simp)) (g b, φ b)
  have hsplit : mfderiv IB 𝓘(ℝ, V) (fun y ↦ g y • φ y) b v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun z : V ↦ g b • z) (φ b) (mfderiv IB 𝓘(ℝ, V) φ b v) +
        mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ h • φ b) (g b) (mfderiv IB IG g b v) := by
    have hmf := mfderiv_comp_apply_of_eq (I := IB) (I' := IG.prod 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      b hsmul (hg.prodMk hφ) rfl v
    have hadd := mfderiv_prod_eq_add_apply (I := IG) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
      (f := fun p : G × V ↦ p.1 • p.2) (p := (g b, φ b))
      (v := ((mfderiv IB IG g b v, mfderiv IB 𝓘(ℝ, V) φ b v) :
        TangentSpace (IG.prod 𝓘(ℝ, V)) (g b, φ b))) hsmul
    have hprod_eq : mfderiv IB (IG.prod 𝓘(ℝ, V)) (fun x ↦ (g x, φ x)) b v =
        ((mfderiv IB IG g b v, mfderiv IB 𝓘(ℝ, V) φ b v) :
          TangentSpace (IG.prod 𝓘(ℝ, V)) (g b, φ b)) :=
      congrArg (fun L : TangentSpace IB b →L[ℝ] TangentSpace (IG.prod 𝓘(ℝ, V)) (g b, φ b) ↦
        L v) (mfderiv_prodMk hg hφ)
    change mfderiv IB 𝓘(ℝ, V) ((fun p : G × V ↦ p.1 • p.2) ∘ fun x ↦ (g x, φ x)) b v = _
    rw [hmf, hprod_eq]
    exact hadd.trans (add_comm _ _)
  have hpart1 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun z : V ↦ g b • z) (φ b) (mfderiv IB 𝓘(ℝ, V) φ b v) =
      g b • mvfderiv IB (⇑φ) b v := by
    let L : V →L[ℝ] V := smulCLM (g b)
    have hL : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w : V ↦ L w) (φ b) = L :=
      L.hasFDerivAt.hasMFDerivAt.mfderiv
    have hLg : (fun z : V ↦ g b • z) = ⇑L := funext fun z ↦ rfl
    rw [hLg, hL, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  have hpart2 : mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ h • φ b) (g b) (mfderiv IB IG g b v) =
      higgsInfinitesimalRep (IG := IG) (G := G) (-(leftMaurerCartanForm g⁻¹).1 b ![v])
        (g b • φ b) := by
    have hleft : (fun h : G ↦ h • φ b) = (fun k : G ↦ k • (g b • φ b)) ∘ (· * (g b)⁻¹) :=
      funext fun h ↦ by simp [mul_smul]
    have hmulR : MDifferentiableAt IG IG (fun h : G ↦ h * (g b)⁻¹) (g b) :=
      (((contMDiff_id (I := IG) (M := G) (n := ∞)).mul
        (contMDiff_const (c := (g b)⁻¹))).mdifferentiable (by simp)) (g b)
    have horb : MDifferentiableAt IG 𝓘(ℝ, V) (fun k : G ↦ k • (g b • φ b)) 1 :=
      (ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := 𝓘(ℝ, V)) (n := ∞)
        (g b • φ b)).mdifferentiableAt (by simp)
    let w : GroupLieAlgebra IG G :=
      (mfderiv IG IG (fun h : G ↦ h * (g b)⁻¹) (g b) (mfderiv IB IG g b v) : EG)
    have hcomp_deriv :
        mfderiv IG 𝓘(ℝ, V) (fun h : G ↦ h • φ b) (g b) (mfderiv IB IG g b v) =
          mvfderiv IG (fun k : G ↦ k • (g b • φ b)) 1 w := by
      have hev : (fun h : G ↦ h • φ b) =ᶠ[nhds (g b)]
          ((fun k : G ↦ k • (g b • φ b)) ∘ (· * (g b)⁻¹)) :=
        Filter.Eventually.of_forall (congrFun hleft)
      rw [← mvfderiv_apply_eq_mfderiv_apply, hev.mvfderiv_eq]
      exact mvfderiv_comp_apply_of_eq (g b) horb hmulR (mul_inv_cancel (g b))
        (mfderiv IB IG g b v)
    have hmc : w = (-(leftMaurerCartanForm g⁻¹).1 b ![v]).val := by
      let C := TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) (g b)
      let p : B → G := fun y ↦ (g b)⁻¹ * g y
      have hp : MDifferentiableAt IB IG p b :=
        ((contMDiff_const.mul g.contMDiff).mdifferentiable (by simp)) b
      have hconj_eq : (fun h : G ↦ h * (g b)⁻¹) ∘ (⇑g) = ⇑C ∘ p := funext fun y ↦ by
        simp [C, p, TauCeti.Lie.conjDiffeomorph_apply]
      let dp : GroupLieAlgebra IG G := (mfderiv IB IG p b v : EG)
      have hd1 : w = mfderiv IB IG (⇑C ∘ p) b v := by
        change mfderiv IG IG (fun h : G ↦ h * (g b)⁻¹) (g b) (mfderiv IB IG g b v) = _
        rw [← mfderiv_comp_apply_of_eq b hmulR hg rfl v, hconj_eq]
      have hd2 : mfderiv IB IG (⇑C ∘ p) b v = mfderiv IG IG C 1 dp :=
        mfderiv_comp_apply_of_eq b ((C.mdifferentiable one_ne_zero) 1) hp (by simp [p]) v
      have hmc_g : ((leftMaurerCartanForm g).1 b ![v]).val = dp :=
        congrArg AdjointLieFiber.val (leftMaurerCartanForm_apply_eq_mfderiv g b v)
      have hneg : -(leftMaurerCartanForm g⁻¹).1 b ![v] =
          g b • (leftMaurerCartanForm g).1 b ![v] := by
        rw [leftMaurerCartanForm_inv_apply, neg_neg]
      rw [hd1, hd2, hneg, AdjointLieFiber.val_gsmul, hmc_g,
        TauCeti.Lie.adjointContinuousLinearMap_apply]
    rw [hcomp_deriv, hmc, higgsInfinitesimalRep_apply, mvfderiv_apply_eq_mfderiv_apply]
  have hfun : (⇑(higgsFieldSmul g φ) : B → V) = fun y ↦ g y • φ y :=
    funext (higgsFieldSmul_apply g φ)
  rw [mvfderiv_apply_eq_mfderiv_apply, hfun]
  exact hsplit.trans (congrArg₂ (· + ·) hpart1 hpart2)

/-- **Gauge covariance of the Higgs covariant derivative** (`SciPostversion2__1_.tex:564`):
`D_{g • A} (g • φ) = g • D_A φ`, i.e. at every point `b` and tangent vector `v`,
`D_{A^g}(g • φ)(b)(v) = g(b) • D_A φ(b)(v)`. -/
theorem higgsCovDeriv_gaugeCovariant [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [FiniteDimensional ℝ EB] (g : C^∞⟮IB, B; IG, G⟯)
    (A : SmoothForm IB B (AdjointLieFiber IG G) 1)
    (φ : C^∞⟮IB, B; 𝓘(ℝ, V), V⟯) (b : B) (v : TangentSpace IB b) :
    (higgsCovDeriv (gaugeActLocalConnection g A) (higgsFieldSmul g φ)).1 b ![v] =
      g b • (higgsCovDeriv A φ).1 b ![v] := by
  rw [higgsCovDeriv_apply, higgsCovDeriv_apply, higgsFieldSmul_apply,
    gaugeActLocalConnection_apply, mvfderiv_higgsFieldSmul_apply, smul_add]
  have hlin : higgsInfinitesimalRep (IG := IG) (G := G) (V := V)
      (g b • A.1 b ![v] + (leftMaurerCartanForm g⁻¹).1 b ![v]) (g b • φ b) =
      higgsInfinitesimalRep (g b • A.1 b ![v]) (g b • φ b) +
        higgsInfinitesimalRep ((leftMaurerCartanForm g⁻¹).1 b ![v]) (g b • φ b) := by
    rw [higgsInfinitesimalRep_apply, higgsInfinitesimalRep_apply, higgsInfinitesimalRep_apply,
      AdjointLieFiber.val_add]
    have h := LinearMap.congr_fun ((TauCeti.fundamentalLinearMap IG G V).map_add
      (g b • A.1 b ![v]).val ((leftMaurerCartanForm g⁻¹).1 b ![v]).val) (g b • φ b)
    simpa only [LinearMap.add_apply, TauCeti.fundamentalLinearMap_apply] using h
  have hneg : higgsInfinitesimalRep (IG := IG) (G := G) (V := V)
      (-(leftMaurerCartanForm g⁻¹).1 b ![v]) (g b • φ b) =
      -higgsInfinitesimalRep ((leftMaurerCartanForm g⁻¹).1 b ![v]) (g b • φ b) := by
    rw [higgsInfinitesimalRep_apply, higgsInfinitesimalRep_apply, AdjointLieFiber.val_neg]
    have h := LinearMap.congr_fun ((TauCeti.fundamentalLinearMap IG G V).map_neg
      ((leftMaurerCartanForm g⁻¹).1 b ![v]).val) (g b • φ b)
    simpa only [LinearMap.neg_apply, TauCeti.fundamentalLinearMap_apply] using h
  rw [hlin, hneg, higgsInfinitesimalRep_adjoint]
  abel

end ManifoldBase

end HiggsCovariantDerivative

end Papers.arxiv_2502_16151
