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

public import Papers.arxiv_2502_16151.Defs
public import PaperLib.Topology.FiberBundle.PrincipalEquiv.GaugeGroup
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Commutation
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Configuration Space of Gauge Fields, Gauge Group Actions, and Curvature Horizontality

Formalization of the first half of Section 2 of Borsboom and Posthuma (`arXiv:2502.16151v4`,
`SciPostversion2__1_.tex`):

* The left Maurer-Cartan 1-form `θ_G` and `g⁻¹ dg` for smooth maps `g : B → G`, with its
  product, inverse, and matrix-group specializations.
* The smooth gauge group `SmoothGaugeGroup IB IG G P` (`Aut^∞(P)`), its diffeomorphism embedding,
  trivializations along smooth global sections and for abelian structure groups, its left
  pullback action on `PrincipalConnection IB IG G P`, central global invariance, and the gauge
  pullback transformation formula `s^* (Φ^* A) = Ad_{g̃⁻¹}(s^* A) + g̃⁻¹ d g̃`.
* The space of connections and curvature horizontality: `A - A' ∈ Ω¹_hor(P, 𝔤)^Ad`,
  `A + ω ∈ Conn(P)`, `AddTorsor` structure on `PrincipalConnection`, and
  `F(A) ∈ Ω²_hor(P, 𝔤)^Ad`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric MulOpposite Set TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2502_16151

/-! ### Left Maurer-Cartan Form -/

section MaurerCartan

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]

private theorem contMDiffAt_mfderiv_inv_mul_comp_symmL_mc (x₀ : G) :
    ContMDiffAt IG 𝓘(ℝ, EG →L[ℝ] EG) ∞
      (fun y : G ↦ (show EG →L[ℝ] EG from (mfderiv IG IG (y⁻¹ * ·) y).comp
        ((trivializationAt EG (TangentSpace IG) x₀).symmL ℝ y))) x₀ := by
  have huncurry : ContMDiffAt (IG.prod IG) IG ∞ (fun p : G × G ↦ p.1⁻¹ * p.2) (x₀, x₀) :=
    (((contMDiff_inv IG ∞).comp contMDiff_fst).mul contMDiff_snd).contMDiffAt
  refine (ContMDiffAt.mfderiv (I := IG) (I' := IG) (J := IG) (m := ∞) (n := ∞)
    (fun x y : G ↦ x⁻¹ * y) (fun x : G ↦ x) huncurry contMDiffAt_id (by simp)
    (x₀ := x₀)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  ext v; simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hid : (trivializationAt EG (TangentSpace IG) (x₀⁻¹ * x₀)).continuousLinearMapAt ℝ
      (y⁻¹ * y) = ContinuousLinearMap.id ℝ EG := by
    rw [inv_mul_cancel, inv_mul_cancel]; ext w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source HG (1 : G))]
    exact (tangentBundleCore IG G).coordChange_self _ _ (mem_chart_source HG (1 : G)) w
  exact (DFunLike.congr_fun hid _).symm

/-- The canonical left-invariant Maurer-Cartan 1-form `θ_G ∈ Ω¹(G, 𝔤)` (`v ↦ d(L_{g⁻¹})_g v`). -/
def maurerCartanForm : SmoothForm IG G (AdjointLieFiber IG G) 1 := by
  let toFiber : EG →L[ℝ] AdjointLieFiber IG G :=
    (AdjointLieFiber.toModelEquiv IG G).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let α : (g : G) → TangentSpace IG g →L[ℝ] AdjointLieFiber IG G :=
    fun g ↦ toFiber.comp (mfderiv IG IG (g⁻¹ * ·) g)
  refine SmoothForm.degreeOneEquiv.symm ⟨α, fun g₀ ↦ ?_⟩
  rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
  let emb := ContinuousLinearMap.compL ℝ EG EG (AdjointLieFiber IG G) toFiber
  have hcoord : (fun y : G ↦ ContinuousLinearMap.inCoordinates EG (AdjointLieFiber IG G)
      (E := TangentSpace IG) (E' := Bundle.Trivial G (AdjointLieFiber IG G)) g₀ y g₀ y (α y)) =
      fun y : G ↦ emb ((mfderiv IG IG (y⁻¹ * ·) y).comp
        ((trivializationAt EG (TangentSpace IG) g₀).symmL ℝ y)) := by
    funext y; ext v; simp only [ContinuousLinearMap.inCoordinates, Bundle.Trivial.eq_trivialization
      G (AdjointLieFiber IG G) (trivializationAt (AdjointLieFiber IG G)
        (Bundle.Trivial G (AdjointLieFiber IG G)) g₀),
      Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply]; rfl
  rw [hcoord]
  exact emb.contDiff.comp_contMDiffAt (contMDiffAt_mfderiv_inv_mul_comp_symmL_mc IG G g₀)

variable {IG G}

@[simp] theorem maurerCartanForm_apply (g : G) (v : Fin 1 → TangentSpace IG g) :
    (maurerCartanForm IG G).1 g v = ⟨mfderiv IG IG (g⁻¹ * ·) g (v 0)⟩ := by
  rw [maurerCartanForm, SmoothForm.degreeOneEquiv_symm_apply_apply]
  exact AdjointLieFiber.toModelEquiv_symm_apply _

theorem maurerCartanForm_mulInvariantVectorField (g : G) (ξ : GroupLieAlgebra IG G) :
    (maurerCartanForm IG G).1 g ![mulInvariantVectorField ξ g] = ⟨ξ⟩ := by
  rw [maurerCartanForm_apply]
  exact congrArg AdjointLieFiber.mk (mfderiv_inv_mul_mulInvariantVectorField ξ g)

theorem mpullback_mul_right_maurerCartanForm (h : G) :
    SmoothForm.mpullback (· * h) (contMDiff_id.mul contMDiff_const) (maurerCartanForm IG G) =
      SmoothForm.mapCoeff (AdjointLieFiber.adjointCLM IG h⁻¹) (maurerCartanForm IG G) := by
  ext g v; rw [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  obtain ⟨ξ, hξ⟩ := TauCeti.exists_mulInvariantVectorField_eq (v 0)
  rw [show v = ![mulInvariantVectorField ξ g] from funext fun i ↦ by fin_cases i; exact hξ.symm,
    maurerCartanForm_mulInvariantVectorField,
    show (fun i : Fin 1 ↦ mfderiv IG IG (· * h) g (![mulInvariantVectorField ξ g] i)) =
      ![mulInvariantVectorField (TauCeti.Lie.adjointContinuousLinearMap (I := IG) h⁻¹ ξ) (g * h)]
      from funext fun i ↦ by
        fin_cases i; exact TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField (I := IG) h g ξ,
    maurerCartanForm_mulInvariantVectorField, AdjointLieFiber.adjointCLM_apply]
  exact (AdjointLieFiber.val_gsmul h⁻¹ ⟨ξ⟩).symm

theorem mextDeriv_maurerCartanForm_add_bracket [CompleteSpace EG]
    (g : G) (v w : TangentSpace IG g) :
    TauCeti.mextDeriv (maurerCartanForm IG G).1 g ![v, w] +
      ⁅(maurerCartanForm IG G).1 g ![v], (maurerCartanForm IG G).1 g ![w]⁆ = 0 := by
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  obtain ⟨ξ, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  obtain ⟨η, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
  rw [TauCeti.mextDeriv_apply_one ((maurerCartanForm IG G).mdifferentiableAt g)
    ((contMDiff_mulInvariantVectorField_infty ξ).mdifferentiable (by simp) g)
    ((contMDiff_mulInvariantVectorField_infty η).mdifferentiable (by simp) g)]
  have hconst (ζ : GroupLieAlgebra IG G) : (fun y : G ↦
      (maurerCartanForm IG G).1 y ![mulInvariantVectorField ζ y]) = fun _ ↦ ⟨ζ⟩ :=
    funext fun y ↦ maurerCartanForm_mulInvariantVectorField y ζ
  have hbr : VectorField.mlieBracket IG (mulInvariantVectorField ξ)
      (mulInvariantVectorField η) g = mulInvariantVectorField ⁅ξ, η⁆ g := by
    rw [GroupLieAlgebra.bracket_def, ← mulInvariantVector_mlieBracket, mulInvariantVectorField_one]
  rw [hconst η, hconst ξ, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_self,
    zero_sub, hbr, maurerCartanForm_mulInvariantVectorField,
    maurerCartanForm_mulInvariantVectorField, maurerCartanForm_mulInvariantVectorField]
  exact AdjointLieFiber.ext (neg_add_cancel _)

section BasePullback

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]

/-- The left Maurer-Cartan 1-form `g⁻¹ dg ∈ Ω¹(B, 𝔤)` of a smooth group-valued map `g : B → G`. -/
def leftMaurerCartanForm (g : C^∞⟮IB, B; IG, G⟯) : SmoothForm IB B (AdjointLieFiber IG G) 1 :=
  SmoothForm.mpullback g g.contMDiff (maurerCartanForm IG G)

theorem leftMaurerCartanForm_def (g : C^∞⟮IB, B; IG, G⟯) :
    leftMaurerCartanForm g = SmoothForm.mpullback g g.contMDiff (maurerCartanForm IG G) := (rfl)

@[simp] theorem leftMaurerCartanForm_apply (g : C^∞⟮IB, B; IG, G⟯) (b : B)
    (v : Fin 1 → TangentSpace IB b) : (leftMaurerCartanForm g).1 b v =
      ⟨mfderiv IG IG ((g b)⁻¹ * ·) (g b) (mfderiv IB IG g b (v 0))⟩ := by
  rw [leftMaurerCartanForm, SmoothForm.mpullback_apply, maurerCartanForm_apply]

theorem leftMaurerCartanForm_apply_eq_mfderiv (g : C^∞⟮IB, B; IG, G⟯) (b : B)
    (v : TangentSpace IB b) :
    (leftMaurerCartanForm g).1 b ![v] = ⟨mfderiv IB IG (fun y ↦ (g b)⁻¹ * g y) b v⟩ := by
  rw [leftMaurerCartanForm_apply]
  exact AdjointLieFiber.ext (mfderiv_comp_apply_of_eq b
    ((contMDiffAt_mul_left (I := IG) (n := ∞)).mdifferentiableAt (by simp))
    ((g.contMDiff b).mdifferentiableAt (by simp)) rfl v).symm

@[simp] theorem leftMaurerCartanForm_const (c : G) :
    leftMaurerCartanForm (ContMDiffMap.const (I := IB) (I' := IG) (M := B) (M' := G) c) = 0 := by
  ext b v; rw [leftMaurerCartanForm_apply]
  change (AdjointLieFiber.mk (mfderiv IG IG (c⁻¹ * ·) c
    (mfderiv IB IG (fun _ : B ↦ c) b (v 0)))).asModel = 0
  rw [mfderiv_const, zero_apply, map_zero]; rfl

@[simp] theorem leftMaurerCartanForm_one : leftMaurerCartanForm (1 : C^∞⟮IB, B; IG, G⟯) = 0 :=
  leftMaurerCartanForm_const (IB := IB) (1 : G)

theorem leftMaurerCartanForm_mul_apply (g h : C^∞⟮IB, B; IG, G⟯) (b : B)
    (v : Fin 1 → TangentSpace IB b) : (leftMaurerCartanForm (g * h)).1 b v =
      (h b)⁻¹ • (leftMaurerCartanForm g).1 b v + (leftMaurerCartanForm h).1 b v := by
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl,
    leftMaurerCartanForm_apply_eq_mfderiv,
    leftMaurerCartanForm_apply_eq_mfderiv, leftMaurerCartanForm_apply_eq_mfderiv]
  apply AdjointLieFiber.ext
  let C := TauCeti.Lie.conjDiffeomorph (I := IG) (n := 1) (h b)⁻¹
  let p : B → G := fun y ↦ (g b)⁻¹ * g y
  let q : B → G := fun y ↦ (h b)⁻¹ * h y
  have hp : MDifferentiableAt IB IG p b :=
    ((contMDiff_const.mul g.contMDiff).mdifferentiable (by simp)) b
  have hq : MDifferentiableAt IB IG q b :=
    ((contMDiff_const.mul h.contMDiff).mdifferentiable (by simp)) b
  have hfun : (fun y ↦ ((g * h) b)⁻¹ * (g * h) y) =
      (fun r : G × G ↦ r.1 * r.2) ∘ fun y ↦ ((⇑C ∘ p) y, q y) := funext fun y ↦ by
    simp only [Function.comp_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_inv_rev, C,
      TauCeti.Lie.conjDiffeomorph_apply, inv_inv, p, q]; group
  let dp : GroupLieAlgebra IG G := (mfderiv IB IG p b (v 0) : EG)
  let dq : GroupLieAlgebra IG G := (mfderiv IB IG q b (v 0) : EG)
  let dCp : GroupLieAlgebra IG G := (mfderiv IB IG (C ∘ p) b (v 0) : EG)
  have hdCp : dCp = mfderiv IG IG C 1 dp :=
    mfderiv_comp_apply_of_eq b ((C.mdifferentiable one_ne_zero) 1) hp (by simp [p]) (v 0)
  have hval := DFunLike.congr_fun
    (((((contMDiff_mul IG ∞).mdifferentiable (by simp)) ((⇑C ∘ p) b, q b)).hasMFDerivAt.comp b
      ((((C.mdifferentiable one_ne_zero) (p b)).comp b hp).hasMFDerivAt.prodMk
        hq.hasMFDerivAt)).congr_of_eventuallyEq (.of_forall fun y ↦ congrFun hfun y)).mfderiv (v 0)
  rw [mfderiv_congr_point (by simp [C, p, q] : ((⇑C ∘ p) b, q b) = (1, 1))] at hval
  change mfderiv IB IG (fun y ↦ ((g * h) b)⁻¹ * (g * h) y) b (v 0) =
    mfderiv (IG.prod IG) IG (fun r : G × G ↦ r.1 * r.2) (1, 1) (dCp, dq) at hval
  change mfderiv IB IG (fun y ↦ ((g * h) b)⁻¹ * (g * h) y) b (v 0) =
    TauCeti.Lie.adjointContinuousLinearMap (I := IG) (h b)⁻¹ dp + dq
  rw [hval, mfderiv_mul_apply_one dCp dq, hdCp, TauCeti.Lie.adjointContinuousLinearMap_apply]

theorem leftMaurerCartanForm_inv_apply (g : C^∞⟮IB, B; IG, G⟯) (b : B)
    (v : Fin 1 → TangentSpace IB b) :
    (leftMaurerCartanForm g⁻¹).1 b v = -((g b) • (leftMaurerCartanForm g).1 b v) := by
  have hmul := leftMaurerCartanForm_mul_apply g⁻¹ g b v
  rw [inv_mul_cancel, leftMaurerCartanForm_one] at hmul
  have h := congrArg (fun x : AdjointLieFiber IG G ↦ g b • x) hmul
  change g b • 0 = _ at h; rw [smul_zero, smul_add, smul_inv_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end BasePullback

section UnitsGroup

variable {EB HB B R : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem leftMaurerCartanForm_units_apply (g : C^∞⟮IB, B; 𝓘(ℝ, R), Rˣ⟯) (b : B)
    (v : TangentSpace IB b) : ((leftMaurerCartanForm g).1 b ![v]).asModel =
      ((g b)⁻¹ : Rˣ).val * mvfderiv IB (fun y ↦ (g y : R)) b v := by
  rw [leftMaurerCartanForm_apply_eq_mfderiv]
  let u : B → Rˣ := fun y ↦ (g b)⁻¹ * g y
  have hu : MDifferentiableAt IB 𝓘(ℝ, R) u b :=
    ((contMDiff_const.mul g.contMDiff).mdifferentiable (by simp)) b
  have h1 : mvfderiv 𝓘(ℝ, R) (Units.val : Rˣ → R) (u b) (mfderiv IB 𝓘(ℝ, R) u b v) =
      (mfderiv IB 𝓘(ℝ, R) u b v : R) := by
    rw [show u b = 1 from inv_mul_cancel _, Units.mvfderiv_val]; rfl
  have hcomp : ((Units.val : Rˣ → R) ∘ u) =
      ((ContinuousLinearMap.mul ℝ R ((g b)⁻¹ : Rˣ).val) ∘ (Units.val ∘ g)) :=
    funext fun y ↦ by simp [u]
  have hchainL : mvfderiv 𝓘(ℝ, R) (Units.val : Rˣ → R) (u b) (mfderiv IB 𝓘(ℝ, R) u b v) =
      mfderiv IB 𝓘(ℝ, R) ((Units.val : Rˣ → R) ∘ u) b v :=
    (mvfderiv_apply_eq_mfderiv_apply (Units.val : Rˣ → R) (u b) _).trans
      (mfderiv_comp_apply_of_eq b
        ((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).mdifferentiable (by simp) (u b))
        hu rfl v).symm
  have hmul_comp := mfderiv_comp_apply_of_eq b
    (ContinuousLinearMap.mul ℝ R ((g b)⁻¹ : Rˣ).val).differentiableAt.mdifferentiableAt
    (((Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).comp g.contMDiff).mdifferentiable
      (by simp) b) rfl v
  refine h1.symm.trans (hchainL.trans ((congrArg (fun f ↦ mfderiv IB 𝓘(ℝ, R) f b v) hcomp).trans
    (hmul_comp.trans ?_)))
  rw [ContinuousLinearMap.mfderiv_eq,
    mvfderiv_apply_eq_mfderiv_apply (fun y ↦ (g y : R)) b v]
  exact ContinuousLinearMap.mul_apply' ℝ R ((g b)⁻¹ : Rˣ).val _

theorem AdjointLieFiber.val_gsmul_units (g : Rˣ) (x : AdjointLieFiber 𝓘(ℝ, R) Rˣ) :
    (g • x).asModel = (g : R) * x.asModel * ((g⁻¹ : Rˣ) : R) := by
  change (g • x).val = _; rw [AdjointLieFiber.val_gsmul, ← TauCeti.Lie.tangentAd_apply]
  exact TauCeti.Lie.tangentAd_units g x.val

end UnitsGroup

end MaurerCartan

/-! ### The Smooth Gauge Group and its Pullback Action on Connections -/

section SmoothGaugeGroupDef

variable {EB HB B EG HG : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- The smooth gauge group `𝒢 = Aut^∞(P)` of smooth right-`G`-equivariant bundle automorphisms. -/
structure SmoothGaugeGroup where
  /-- The underlying topological principal-bundle automorphism. -/
  toGaugeGroup : _root_.Bundle.PrincipalBundle.GaugeGroup G P
  /-- Smoothness of the induced map on the charted total space `ManifoldTotalSpace G P`. -/
  contMDiff_toFun' : ContMDiff (IB.prod IG) (IB.prod IG) ∞
    (ManifoldTotalSpace.fiberwiseMap (F := G) fun b ↦ toGaugeGroup.equivAt b)

variable {IB IG G P}

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
@[ext] theorem SmoothGaugeGroup.ext {Φ Ψ : SmoothGaugeGroup IB IG G P}
    (h : ∀ b (p : P b), Φ.toGaugeGroup.equivAt b p = Ψ.toGaugeGroup.equivAt b p) : Φ = Ψ := by
  cases Φ; cases Ψ; congr 1; ext b p; exact h b p

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
theorem SmoothGaugeGroup.toGaugeGroup_injective :
    Function.Injective (SmoothGaugeGroup.toGaugeGroup (IB := IB) (IG := IG) (G := G) (P := P)) :=
  fun _ _ h ↦ SmoothGaugeGroup.ext fun b p ↦ by rw [h]

/-- The smooth total-space diffeomorphism determined by a smooth gauge transformation. -/
def SmoothGaugeGroup.toDiffeomorph (Φ : SmoothGaugeGroup IB IG G P) :
    ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant G Φ.toGaugeGroup.equivAt
    (fun b g p ↦ Φ.toGaugeGroup.equivAt_op_smul b p g) Φ.contMDiff_toFun'

section SmoothGaugeBasic
omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

@[simp] theorem SmoothGaugeGroup.toDiffeomorph_apply (Φ : SmoothGaugeGroup IB IG G P)
    (p : TotalSpace G P) : Φ.toDiffeomorph (ManifoldTotalSpace.homeomorph G P p) =
      ManifoldTotalSpace.homeomorph G P ⟨p.proj, Φ.toGaugeGroup.equivAt p.proj p.2⟩ :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant_apply _ _ _ p

@[simp] theorem SmoothGaugeGroup.toDiffeomorph_symm_apply (Φ : SmoothGaugeGroup IB IG G P)
    (p : TotalSpace G P) : Φ.toDiffeomorph.symm (ManifoldTotalSpace.homeomorph G P p) =
      ManifoldTotalSpace.homeomorph G P ⟨p.proj, (Φ.toGaugeGroup.equivAt p.proj).symm p.2⟩ :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant_symm_apply _ _ _ p

theorem SmoothGaugeGroup.toDiffeomorph_op_smul (Φ : SmoothGaugeGroup IB IG G P)
    (g : G) (x : ManifoldTotalSpace G P) : Φ.toDiffeomorph (op g • x) = op g • Φ.toDiffeomorph x :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant_op_smul _ _ _ g x

@[simp] theorem SmoothGaugeGroup.totalProj_toDiffeomorph (Φ : SmoothGaugeGroup IB IG G P)
    (x : ManifoldTotalSpace G P) : totalProj (Φ.toDiffeomorph x) = totalProj x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [SmoothGaugeGroup.toDiffeomorph_apply, totalProj_homeomorph, totalProj_homeomorph]

end SmoothGaugeBasic

instance instGroupSmoothGaugeGroup : Group (SmoothGaugeGroup IB IG G P) where
  mul Ψ Φ := ⟨Ψ.toGaugeGroup * Φ.toGaugeGroup, by
    refine (ContMDiff.fiberwiseMap_comp Ψ.contMDiff_toFun' Φ.contMDiff_toFun').congr fun x ↦ ?_
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    simp only [ManifoldTotalSpace.fiberwiseMap_homeomorph,
      _root_.Bundle.PrincipalBundle.GaugeGroup.mul_equivAt]; rfl⟩
  one := ⟨1, contMDiff_id.congr fun x ↦ by
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    simp only [ManifoldTotalSpace.fiberwiseMap_homeomorph,
      _root_.Bundle.PrincipalBundle.GaugeGroup.one_equivAt]; rfl⟩
  inv Φ := ⟨Φ.toGaugeGroup⁻¹, (TauCeti.PrincipalBundle.contMDiff_symm_of_equivariant
    Φ.toGaugeGroup.equivAt (fun b g p ↦ Φ.toGaugeGroup.equivAt_op_smul b p g)
    Φ.contMDiff_toFun').congr fun x ↦ by
      obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
      simp only [ManifoldTotalSpace.fiberwiseMap_homeomorph,
        _root_.Bundle.PrincipalBundle.GaugeGroup.inv_equivAt]⟩
  mul_assoc _ _ _ := SmoothGaugeGroup.toGaugeGroup_injective (mul_assoc _ _ _)
  one_mul _ := SmoothGaugeGroup.toGaugeGroup_injective (one_mul _)
  mul_one _ := SmoothGaugeGroup.toGaugeGroup_injective (mul_one _)
  inv_mul_cancel _ := SmoothGaugeGroup.toGaugeGroup_injective (inv_mul_cancel _)

section SmoothGaugeSimp
omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

@[simp] theorem SmoothGaugeGroup.one_equivAt (b : B) (p : P b) :
    (1 : SmoothGaugeGroup IB IG G P).toGaugeGroup.equivAt b p = p :=
  _root_.Bundle.PrincipalBundle.GaugeGroup.one_equivAt b p

@[simp] theorem SmoothGaugeGroup.mul_equivAt (Ψ Φ : SmoothGaugeGroup IB IG G P) (b : B) (p : P b) :
    (Ψ * Φ).toGaugeGroup.equivAt b p = Ψ.toGaugeGroup.equivAt b (Φ.toGaugeGroup.equivAt b p) :=
  _root_.Bundle.PrincipalBundle.GaugeGroup.mul_equivAt Ψ.toGaugeGroup Φ.toGaugeGroup b p

@[simp] theorem SmoothGaugeGroup.inv_equivAt (Φ : SmoothGaugeGroup IB IG G P) (b : B) (p : P b) :
    Φ⁻¹.toGaugeGroup.equivAt b p = (Φ.toGaugeGroup.equivAt b).symm p :=
  _root_.Bundle.PrincipalBundle.GaugeGroup.inv_equivAt Φ.toGaugeGroup b p

@[simp] theorem SmoothGaugeGroup.one_toDiffeomorph :
    (1 : SmoothGaugeGroup IB IG G P).toDiffeomorph =
    Diffeomorph.refl (IB.prod IG) (ManifoldTotalSpace G P) ∞ := by
  ext x; obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  simp [Diffeomorph.coe_refl]

@[simp] theorem SmoothGaugeGroup.mul_toDiffeomorph (Ψ Φ : SmoothGaugeGroup IB IG G P) :
    (Ψ * Φ).toDiffeomorph = Ψ.toDiffeomorph * Φ.toDiffeomorph := by
  ext x; obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x; simp

@[simp] theorem SmoothGaugeGroup.inv_toDiffeomorph (Φ : SmoothGaugeGroup IB IG G P) :
    Φ⁻¹.toDiffeomorph = (Φ.toDiffeomorph)⁻¹ := by
  ext x; obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x; simp

end SmoothGaugeSimp

variable (IB IG G P) in
/-- Canonical embedding of the smooth gauge group into the topological gauge group. -/
def toGaugeGroupHom :
    SmoothGaugeGroup IB IG G P →* _root_.Bundle.PrincipalBundle.GaugeGroup G P where
  toFun := SmoothGaugeGroup.toGaugeGroup
  map_one' := rfl
  map_mul' _ _ := rfl

variable (IB IG G P) in
/-- Canonical homomorphism embedding `SmoothGaugeGroup` into total-space diffeomorphisms. -/
def toDiffeomorphHom : SmoothGaugeGroup IB IG G P →*
    (ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P) where
  toFun := SmoothGaugeGroup.toDiffeomorph
  map_one' := SmoothGaugeGroup.one_toDiffeomorph
  map_mul' := SmoothGaugeGroup.mul_toDiffeomorph

section Trivializations
variable (IB IG G P)

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem continuous_fiberwiseMap_of_contMDiff {f : ∀ b, P b → P b}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ (ManifoldTotalSpace.fiberwiseMap (F := G) f)) :
    Continuous fun x : TotalSpace G P ↦ (⟨x.proj, f x.proj x.2⟩ : TotalSpace G P) :=
  ((ManifoldTotalSpace.homeomorph G P).symm.continuous.comp
    (hf.continuous.comp (ManifoldTotalSpace.homeomorph G P).continuous)).congr fun x ↦ by
    simp only [Function.comp_apply, ManifoldTotalSpace.fiberwiseMap_homeomorph,
      Homeomorph.symm_apply_apply]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem contMDiff_fiberwiseMap_const_op_smul (z : G) :
    ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (E := P) (E' := P) fun _ p ↦ op z • p) := by
  refine ((TauCeti.PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (G := G) (P := P)).comp
    (contMDiff_id.prodMk (contMDiff_const (c := z)))).congr fun x ↦ ?_
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.fiberwiseMap_homeomorph, Function.comp_apply, id_eq,
    ManifoldTotalSpace.smul_homeomorph]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private theorem contMDiff_fiberwise_section_mul (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (g : C^∞⟮IB, B; IG, G⟯) : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (E := P) (E' := P)
        fun b p ↦ op (g b * TauCeti.PrincipalBundle.division G (σ b) p) • σ b) := by
  have hid : ContMDiff (IB.prod IG) (IB.prod IG) ∞ (fun x : ManifoldTotalSpace G P ↦
      ManifoldTotalSpace.homeomorph G P ⟨((ManifoldTotalSpace.homeomorph G P).symm x).proj,
        ((ManifoldTotalSpace.homeomorph G P).symm x).2⟩) :=
    contMDiff_id.congr fun x ↦ by rw [TotalSpace.eta, Homeomorph.apply_symm_apply, id_eq]
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  refine (ContMDiff.totalSpaceMk_smul (hσ.comp hπ) ((g.contMDiff.comp hπ).mul
    (ContMDiff.division (hσ.comp hπ) hid))).congr fun x ↦ ?_
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.fiberwiseMap_homeomorph]
  exact congrArg (ManifoldTotalSpace.homeomorph G P) (congrArg (fun z : TotalSpace G P ↦
    (⟨z.proj, op (g z.proj * TauCeti.PrincipalBundle.division G (σ z.proj) z.2) • σ z.proj⟩ :
      TotalSpace G P)) (Homeomorph.symm_apply_apply _ _).symm)

/-- Any smooth global section `σ` of `P → B` trivializes `Aut^∞(P) ≃* C^∞(B, G)` via
`Φ(σ(b)) = σ(b) · gMap(b)`. -/
def smoothGaugeGroupMulEquivOfSection (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩)) :
    SmoothGaugeGroup IB IG G P ≃* C^∞⟮IB, B; IG, G⟯ where
  toFun Φ := ⟨fun b ↦ TauCeti.PrincipalBundle.division G (σ b) (Φ.toGaugeGroup.equivAt b (σ b)),
    ContMDiff.division hσ (Φ.contMDiff_toFun'.comp hσ |>.congr fun b ↦ by
      dsimp only [Function.comp_apply]; rw [ManifoldTotalSpace.fiberwiseMap_homeomorph])⟩
  invFun g :=
    let hcont := contMDiff_fiberwise_section_mul IB IG G P σ hσ g
    let equivAt : ∀ b, P b ≃ P b := fun b ↦
      { toFun := fun p ↦ op (g b * TauCeti.PrincipalBundle.division G (σ b) p) • σ b
        invFun := fun p ↦ op ((g b)⁻¹ * TauCeti.PrincipalBundle.division G (σ b) p) • σ b
        left_inv := fun p ↦ by
          dsimp only; rw [TauCeti.PrincipalBundle.division_smul_right,
            TauCeti.PrincipalBundle.division_self, one_mul, inv_mul_cancel_left,
            TauCeti.PrincipalBundle.smul_division]
        right_inv := fun p ↦ by
          dsimp only; rw [TauCeti.PrincipalBundle.division_smul_right,
            TauCeti.PrincipalBundle.division_self, one_mul, mul_inv_cancel_left,
            TauCeti.PrincipalBundle.smul_division] }
    have heq_op : ∀ b (p : P b) (k : G), equivAt b (op k • p) = op k • equivAt b p := fun b p k ↦ by
      change op (g b * TauCeti.PrincipalBundle.division G (σ b) (op k • p)) • σ b =
        op k • (op (g b * TauCeti.PrincipalBundle.division G (σ b) p) • σ b)
      rw [TauCeti.PrincipalBundle.division_smul_right, ← mul_assoc, op_mul, mul_smul]
    have hto := continuous_fiberwiseMap_of_contMDiff IB IG G P hcont
    { toGaugeGroup := ⟨equivAt, hto, by
        have : ContinuousMul G := ⟨(contMDiff_mul IG ∞).continuous⟩
        have : ContinuousInv G := ⟨(contMDiff_inv IG ∞).continuous⟩
        have : IsTopologicalGroup G := {}
        exact TauCeti.PrincipalBundle.continuous_symm_of_equivAt equivAt heq_op hto, heq_op⟩
      contMDiff_toFun' := hcont }
  left_inv Φ := by
    ext b p; change op (TauCeti.PrincipalBundle.division G (σ b) (Φ.toGaugeGroup.equivAt b (σ b)) *
      TauCeti.PrincipalBundle.division G (σ b) p) • σ b = Φ.toGaugeGroup.equivAt b p
    conv_rhs => rw [← TauCeti.PrincipalBundle.smul_division (G := G) (σ b) p]
    rw [Φ.toGaugeGroup.equivAt_op_smul, op_mul, mul_smul, TauCeti.PrincipalBundle.smul_division]
  right_inv g := by
    ext b; change TauCeti.PrincipalBundle.division G (σ b)
      (op (g b * TauCeti.PrincipalBundle.division G (σ b) (σ b)) • σ b) = g b
    rw [TauCeti.PrincipalBundle.division_self, mul_one,
      TauCeti.PrincipalBundle.division_smul_right, TauCeti.PrincipalBundle.division_self, one_mul]
  map_mul' Ψ Φ := by
    ext b; change TauCeti.PrincipalBundle.division G (σ b) ((Ψ * Φ).toGaugeGroup.equivAt b (σ b)) =
      TauCeti.PrincipalBundle.division G (σ b) (Ψ.toGaugeGroup.equivAt b (σ b)) *
        TauCeti.PrincipalBundle.division G (σ b) (Φ.toGaugeGroup.equivAt b (σ b))
    rw [SmoothGaugeGroup.mul_equivAt]
    conv_lhs => rw [← TauCeti.PrincipalBundle.smul_division (G := G) (σ b)
      (Φ.toGaugeGroup.equivAt b (σ b)), Ψ.toGaugeGroup.equivAt_op_smul,
      TauCeti.PrincipalBundle.division_smul_right]

variable {IB IG G P}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] theorem smoothGaugeGroupMulEquivOfSection_apply (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (Φ : SmoothGaugeGroup IB IG G P) (b : B) :
    smoothGaugeGroupMulEquivOfSection IB IG G P σ hσ Φ b =
      TauCeti.PrincipalBundle.division G (σ b) (Φ.toGaugeGroup.equivAt b (σ b)) := (rfl)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
theorem equivAt_section_eq_smul_gaugeEquiv (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (Φ : SmoothGaugeGroup IB IG G P) (b : B) : Φ.toGaugeGroup.equivAt b (σ b) =
      op (smoothGaugeGroupMulEquivOfSection IB IG G P σ hσ Φ b) • σ b := by
  rw [smoothGaugeGroupMulEquivOfSection_apply, TauCeti.PrincipalBundle.smul_division]

end Trivializations

section GlobalGauge
variable (IB IG G P)

/-- Central elements `z ∈ Z(G)` define global smooth gauge automorphisms `p ↦ p · z` of `P`. -/
def centralGlobalGaugeHom : Subgroup.center G →* SmoothGaugeGroup IB IG G P where
  toFun z :=
    let hcont := contMDiff_fiberwiseMap_const_op_smul IB IG G P z.1
    { toGaugeGroup := ⟨fun _ ↦ ⟨fun p ↦ op z.1 • p, fun p ↦ op z.1⁻¹ • p,
        fun p ↦ by simp [← mul_smul], fun p ↦ by simp [← mul_smul]⟩,
        continuous_fiberwiseMap_of_contMDiff IB IG G P hcont,
        continuous_fiberwiseMap_of_contMDiff IB IG G P
          (contMDiff_fiberwiseMap_const_op_smul IB IG G P z.1⁻¹),
        fun b p g ↦ by
          change op z.1 • (op g • p) = op g • (op z.1 • p)
          rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, Subgroup.mem_center_iff.mp z.2 g]⟩
      contMDiff_toFun' := hcont }
  map_one' := by ext b p; simp
  map_mul' z₁ z₂ := by
    ext b p; rw [SmoothGaugeGroup.mul_equivAt]
    change op (z₁.1 * z₂.1) • p = op z₁.1 • (op z₂.1 • p)
    rw [← mul_smul, ← op_mul, (Subgroup.mem_center_iff.mp z₂.2 z₁.1).symm]

variable {IB IG G P}

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] theorem centralGlobalGaugeHom_toDiffeomorph (z : Subgroup.center G)
    (x : ManifoldTotalSpace G P) :
    (centralGlobalGaugeHom IB IG G P z).toDiffeomorph x = op z.1 • x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [SmoothGaugeGroup.toDiffeomorph_apply, ManifoldTotalSpace.smul_homeomorph]; rfl

end GlobalGauge

section ConnectionAction
variable [CompleteSpace EG]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
theorem adjoint_smul_eq_self_of_mem_center {z : G} (hz : z ∈ Subgroup.center G)
    (ξ : AdjointLieFiber IG G) : z • ξ = ξ := by
  apply AdjointLieFiber.ext
  rw [AdjointLieFiber.val_gsmul, TauCeti.Lie.adjointContinuousLinearMap_apply,
    mfderiv_congr (I := IG) (I' := IG) (x := (1 : G)) (show (TauCeti.Lie.conjDiffeomorph (I := IG)
      (n := 1) z : G → G) = id from funext fun h ↦ by
      rw [TauCeti.Lie.conjDiffeomorph_apply, ← Subgroup.mem_center_iff.mp hz h,
        mul_inv_cancel_right, id_eq]), mfderiv_id]; rfl

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P] [CompleteSpace EG] in
private theorem totalSpaceForm_apply_congr {k : ℕ} (η : TotalSpaceLieForm IB IG G P k)
    {x : ManifoldTotalSpace G P} {f g : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hfg : f = g) (v : Fin k → TangentSpace (IB.prod IG) x) :
    η.1 (f x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) f x (v i)) =
      η.1 (g x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) g x (v i)) := by
  subst hfg; rfl

theorem isPrincipalConnection_mpullback_of_equivariant
    (φ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P)
    (hφ : ∀ (g : G) (x : ManifoldTotalSpace G P), φ (op g • x) = op g • φ x)
    (A : PrincipalConnection IB IG G P) :
    IsPrincipalConnection (SmoothForm.mpullback φ φ.contMDiff A.toForm) := by
  rw [isPrincipalConnection_def, isRightEquivariantForm_def]; refine ⟨fun h x v ↦ ?_, fun x ξ ↦ ?_⟩
  · have hcomp : (⇑φ ∘ fun y : ManifoldTotalSpace G P ↦ op h • y) =
        (fun y : ManifoldTotalSpace G P ↦ op h • y) ∘ ⇑φ := funext (hφ h)
    have hsmul : ContMDiff (IB.prod IG) (IB.prod IG) ∞
        (fun y : ManifoldTotalSpace G P ↦ op h • y) :=
      contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op h)
    rw [TauCeti.mpullback_apply, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
    have h1 : A.toForm.1 (φ (op h • x)) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) φ (op h • x)
          (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y) x (v i))) =
        A.toForm.1 ((⇑φ ∘ fun y : ManifoldTotalSpace G P ↦ op h • y) x)
          (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG)
            (⇑φ ∘ fun y : ManifoldTotalSpace G P ↦ op h • y) x (v i)) := by
      dsimp only [Function.comp_apply]; congr 1; funext i
      exact (mfderiv_comp_apply_of_eq x ((φ.contMDiff.mdifferentiable (by simp)) _)
        ((hsmul.mdifferentiable (by simp)) x) rfl (v i)).symm
    have h2 : A.toForm.1 (((fun y : ManifoldTotalSpace G P ↦ op h • y) ∘ ⇑φ) x)
          (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG)
            ((fun y : ManifoldTotalSpace G P ↦ op h • y) ∘ ⇑φ) x (v i)) =
        TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y) A.toForm.1 (φ x)
          (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) φ x (v i)) := by
      rw [TauCeti.mpullback_apply]; dsimp only [Function.comp_apply]; congr 1; funext i
      exact mfderiv_comp_apply_of_eq x ((hsmul.mdifferentiable (by simp)) (φ x))
        ((φ.contMDiff.mdifferentiable (by simp)) x) rfl (v i)
    exact h1.trans ((totalSpaceForm_apply_congr A.toForm hcomp v).trans
      (h2.trans (A.right_equivariant h (φ x) _)))
  · rw [SmoothForm.mpullback_apply]
    have hmf := TauCeti.mfderiv_rightFundamentalVectorField_of_map_op_smul
      (φ.contMDiff.mdifferentiable (by simp) x)
      (TauCeti.PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (B := B) (n := ∞) (by simp) x 1)
      (fun g ↦ hφ g x) ξ
    rw [show (fun i : Fin 1 ↦ mfderiv (IB.prod IG) (IB.prod IG) φ x
        (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] i)) =
        ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ (φ x)] from
      funext fun i ↦ by fin_cases i; exact hmf, A.vertical_eval]

/-- Left pullback action `Φ • A := (Φ⁻¹)^* A` of the smooth gauge group on connections. -/
instance instSMulSmoothGaugeGroupPrincipalConnection :
    SMul (SmoothGaugeGroup IB IG G P) (PrincipalConnection IB IG G P) where
  smul Φ A := ⟨SmoothForm.mpullback Φ⁻¹.toDiffeomorph Φ⁻¹.toDiffeomorph.contMDiff A.toForm,
    isPrincipalConnection_mpullback_of_equivariant Φ⁻¹.toDiffeomorph Φ⁻¹.toDiffeomorph_op_smul A⟩

@[simp] theorem smul_connection_toForm (Φ : SmoothGaugeGroup IB IG G P)
    (A : PrincipalConnection IB IG G P) : (Φ • A).toForm =
      SmoothForm.mpullback Φ⁻¹.toDiffeomorph Φ⁻¹.toDiffeomorph.contMDiff A.toForm := (rfl)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P] [CompleteSpace EG] in
private theorem mpullback_congr_diffeomorph {k : ℕ}
    {φ ψ : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P}
    (hfun : (φ : ManifoldTotalSpace G P → ManifoldTotalSpace G P) = ψ)
    (η : TotalSpaceLieForm IB IG G P k) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback φ φ.contMDiff η).1 x v =
      (SmoothForm.mpullback ψ ψ.contMDiff η).1 x v := by
  have hdiff : φ = ψ := Diffeomorph.ext (congrFun hfun)
  subst hdiff; rfl

instance instMulActionSmoothGaugeGroupPrincipalConnection :
    MulAction (SmoothGaugeGroup IB IG G P) (PrincipalConnection IB IG G P) where
  one_smul A := PrincipalConnection.ext <| SmoothBundleForm.ext fun x v ↦ by
    rw [smul_connection_toForm, mpullback_congr_diffeomorph
      (ψ := Diffeomorph.refl (IB.prod IG) (ManifoldTotalSpace G P) ∞)
      (by rw [inv_one, SmoothGaugeGroup.one_toDiffeomorph]), SmoothForm.mpullback_apply]
    simp only [Diffeomorph.coe_refl, mfderiv_id]; rfl
  mul_smul Ψ Φ A := PrincipalConnection.ext <| SmoothBundleForm.ext fun x v ↦ by
    rw [smul_connection_toForm, smul_connection_toForm, smul_connection_toForm,
      SmoothForm.mpullback_mpullback, mpullback_congr_diffeomorph
        (ψ := Ψ⁻¹.toDiffeomorph.trans Φ⁻¹.toDiffeomorph)
        (by ext y; rw [mul_inv_rev, SmoothGaugeGroup.mul_toDiffeomorph]; rfl)]; rfl

/-- Gauge pullback `Φ^* A = Φ⁻¹ • A` of a principal connection along `Φ ∈ Aut^∞(P)`. -/
def gaugePullback (Φ : SmoothGaugeGroup IB IG G P) (A : PrincipalConnection IB IG G P) :
    PrincipalConnection IB IG G P := Φ⁻¹ • A

theorem gaugePullback_def (Φ : SmoothGaugeGroup IB IG G P) (A : PrincipalConnection IB IG G P) :
    gaugePullback Φ A = Φ⁻¹ • A := (rfl)

@[simp] theorem gaugePullback_toForm (Φ : SmoothGaugeGroup IB IG G P)
    (A : PrincipalConnection IB IG G P) : (gaugePullback Φ A).toForm =
      SmoothForm.mpullback Φ.toDiffeomorph Φ.toDiffeomorph.contMDiff A.toForm := by
  rw [gaugePullback_def, smul_connection_toForm, inv_inv]

@[simp] theorem gaugePullback_one (A : PrincipalConnection IB IG G P) :
    gaugePullback (1 : SmoothGaugeGroup IB IG G P) A = A := by
  rw [gaugePullback_def, inv_one, one_smul]

theorem gaugePullback_mul (Ψ Φ : SmoothGaugeGroup IB IG G P) (A : PrincipalConnection IB IG G P) :
    gaugePullback (Ψ * Φ) A = gaugePullback Φ (gaugePullback Ψ A) := by
  rw [gaugePullback_def, gaugePullback_def, gaugePullback_def, mul_inv_rev, mul_smul]

/-- Central global gauge automorphisms leave every principal connection fixed. -/
@[simp] theorem centralGlobalGaugeHom_smul (z : Subgroup.center G)
    (A : PrincipalConnection IB IG G P) : centralGlobalGaugeHom IB IG G P z • A = A := by
  apply PrincipalConnection.ext; apply SmoothBundleForm.ext; intro x v
  let rInv : ManifoldTotalSpace G P ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P :=
    ⟨MulAction.toPerm (op z.1⁻¹), contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op z.1⁻¹),
      contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op z.1⁻¹)⁻¹⟩
  have hrInv_fun : (rInv : ManifoldTotalSpace G P → ManifoldTotalSpace G P) =
      fun y ↦ op z.1⁻¹ • y := rfl
  rw [smul_connection_toForm, mpullback_congr_diffeomorph (ψ := rInv)
      (funext fun y ↦ by rw [← map_inv, centralGlobalGaugeHom_toDiffeomorph]; rfl),
    SmoothForm.mpullback_apply, totalSpaceForm_apply_congr A.toForm hrInv_fun v,
    ← TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG)
      (fun y : ManifoldTotalSpace G P ↦ op z.1⁻¹ • y) A.toForm.1 x v,
    A.right_equivariant z.1⁻¹ x v, inv_inv]
  exact adjoint_smul_eq_self_of_mem_center z.2 _

@[simp] theorem gaugePullback_centralGlobalGaugeHom (z : Subgroup.center G)
    (A : PrincipalConnection IB IG G P) :
    gaugePullback (centralGlobalGaugeHom IB IG G P z) A = A := by
  rw [gaugePullback_def, ← map_inv, centralGlobalGaugeHom_smul]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [CompleteSpace EG] in
private theorem mfderiv_op_smul_section {s : B → ManifoldTotalSpace G P} {g : B → G} {b : B}
    (hs : MDifferentiableAt IB (IB.prod IG) s b) (hg : MDifferentiableAt IB IG g b)
    (u : TangentSpace IB b) : mfderiv IB (IB.prod IG) (fun y ↦ op (g y) • s y) b u =
      mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op (g b) • z) (s b)
          (mfderiv IB (IB.prod IG) s b u) +
        TauCeti.rightFundamentalVectorField (I' := IB.prod IG) (I := IG) (G := G)
          (mfderiv IG IG ((g b)⁻¹ * ·) (g b) (mfderiv IB IG g b u)) (op (g b) • s b) := by
  let F : ManifoldTotalSpace G P × G → ManifoldTotalSpace G P := fun p ↦ op p.2 • p.1
  have hF : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG) F (s b, g b) :=
    (TauCeti.PrincipalBundle.contMDiff_op_smul (n := ∞) (IB := IB) (IG := IG) (G := G) (P := P)
      (s b, g b)).mdifferentiableAt (by simp)
  have hcomp : mfderiv IB (IB.prod IG) (F ∘ fun y ↦ (s y, g y)) b u =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG) F (s b, g b)
        ((mfderiv IB (IB.prod IG) s b u, mfderiv IB IG g b u) :
          TangentSpace ((IB.prod IG).prod IG) (s b, g b)) := by
    rw [mfderiv_comp_apply_of_eq b hF (hs.prodMk hg) rfl u,
      DFunLike.congr_fun (mfderiv_prodMk hs hg) u]; rfl
  refine hcomp.trans ((mfderiv_prod_eq_add_apply hF).trans ?_); congr 1
  have horbit : (fun h : G ↦ op h • s b) =
      (fun k : G ↦ op k • (op (g b) • s b)) ∘ fun h : G ↦ (g b)⁻¹ * h := funext fun h ↦ by
    change op h • s b = op ((g b)⁻¹ * h) • (op (g b) • s b)
    rw [← mul_smul, ← op_mul, mul_inv_cancel_left]
  change mfderiv IG (IB.prod IG) (fun h : G ↦ op h • s b) (g b) (mfderiv IB IG g b u) = _
  rw [horbit]
  exact (mfderiv_comp_apply_of_eq (g b)
    (TauCeti.PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (B := B) (IG := IG) (G := G)
      (P := P) (n := ∞) (by simp) (op (g b) • s b) 1)
    (((contMDiff_const (c := (g b)⁻¹)).mul contMDiff_id).mdifferentiable (I := IG) (I' := IG)
      (n := ∞) (by simp) (g b)) (inv_mul_cancel (g b)) (mfderiv IB IG g b u)).trans
    (TauCeti.rightFundamentalVectorField_apply (I := IG) (I' := IB.prod IG) _ _).symm

/-- **Gauge transformation law**: `s^* (Φ^* A) = Ad_{g̃⁻¹}(s^* A) + g̃⁻¹ dg̃`
(`SciPostversion2__1_.tex:206-209`). -/
theorem mpullback_section_gaugePullback_apply (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (Φ : SmoothGaugeGroup IB IG G P) (A : PrincipalConnection IB IG G P) (b : B)
    (v : Fin 1 → TangentSpace IB b) :
    let s : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ y⟩
    let gMap : C^∞⟮IB, B; IG, G⟯ := smoothGaugeGroupMulEquivOfSection IB IG G P σ hσ Φ
    (SmoothForm.mpullback s hσ (gaugePullback Φ A).toForm).1 b v =
      (gMap b)⁻¹ • (SmoothForm.mpullback s hσ A.toForm).1 b v +
        (leftMaurerCartanForm gMap).1 b v := by
  intro s gMap; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, gaugePullback_toForm,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_apply]
  have hφ_eq : Φ.toDiffeomorph ∘ s = fun y ↦ op (gMap y) • s y := funext fun y ↦ by
    change Φ.toDiffeomorph (ManifoldTotalSpace.homeomorph G P ⟨y, σ y⟩) =
      op (gMap y) • ManifoldTotalSpace.homeomorph G P ⟨y, σ y⟩
    rw [SmoothGaugeGroup.toDiffeomorph_apply, equivAt_section_eq_smul_gaugeEquiv σ hσ Φ y,
      ManifoldTotalSpace.smul_homeomorph]
  rw [congrArg (fun k : B → ManifoldTotalSpace G P ↦
      A.toForm.1 (k b) (fun i ↦ mfderiv IB (IB.prod IG) k b (![v 0] i))) hφ_eq,
    show (fun i : Fin 1 ↦ mfderiv IB (IB.prod IG) (fun y ↦ op (gMap y) • s y) b (![v 0] i)) =
      ![mfderiv IB (IB.prod IG) (fun y ↦ op (gMap y) • s y) b (v 0)] from
      funext fun i ↦ by fin_cases i; rfl,
    mfderiv_op_smul_section ((hσ.mdifferentiable (by simp)) b)
      ((gMap.contMDiff.mdifferentiable (by simp)) b) (v 0),
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_add,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
  congr 1
  · rw [show ![mfderiv (IB.prod IG) (IB.prod IG) (fun z ↦ op (gMap b) • z) (s b)
        (mfderiv IB (IB.prod IG) s b (v 0))] = (fun i : Fin 1 ↦ mfderiv (IB.prod IG) (IB.prod IG)
          (fun z ↦ op (gMap b) • z) (s b) (![mfderiv IB (IB.prod IG) s b (v 0)] i)) from
        funext fun i ↦ by fin_cases i; rfl,
      ← TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG)
        (fun z ↦ op (gMap b) • z) A.toForm.1 (s b) ![mfderiv IB (IB.prod IG) s b (v 0)],
      A.right_equivariant (gMap b) (s b) ![mfderiv IB (IB.prod IG) s b (v 0)],
      SmoothForm.mpullback_apply, show (fun i : Fin 1 ↦ mfderiv IB (IB.prod IG) s b (![v 0] i)) =
        ![mfderiv IB (IB.prod IG) s b (v 0)] from funext fun i ↦ by fin_cases i; rfl]
  · rw [leftMaurerCartanForm_apply]; exact A.vertical_eval (op (gMap b) • s b) _

theorem mpullback_section_smul_connection_apply (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod IG) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩))
    (Φ : SmoothGaugeGroup IB IG G P) (A : PrincipalConnection IB IG G P) (b : B)
    (v : Fin 1 → TangentSpace IB b) :
    let s : B → ManifoldTotalSpace G P := fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, σ y⟩
    let gMap : C^∞⟮IB, B; IG, G⟯ := smoothGaugeGroupMulEquivOfSection IB IG G P σ hσ Φ
    (SmoothForm.mpullback s hσ (Φ • A).toForm).1 b v =
      (gMap b) • (SmoothForm.mpullback s hσ A.toForm).1 b v +
        (leftMaurerCartanForm gMap⁻¹).1 b v := by
  intro s gMap
  have hinv := mpullback_section_gaugePullback_apply σ hσ Φ⁻¹ A b v; dsimp only at hinv
  rw [gaugePullback_def, inv_inv, map_inv, ContMDiffMap.coe_inv, Pi.inv_apply, inv_inv] at hinv
  exact hinv

theorem mpullback_section_gaugePullback_units_apply {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {P : B → Type*} [TopologicalSpace (TotalSpace Rˣ P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle Rˣ P] [∀ b, MulAction Rˣᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle Rˣ P]
    [ContMDiffFiberBundle ∞ Rˣ P IB 𝓘(ℝ, R)] (σ : ∀ b, P b)
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, R)) ∞ (fun b ↦ ManifoldTotalSpace.homeomorph Rˣ P ⟨b, σ b⟩))
    (Φ : SmoothGaugeGroup IB 𝓘(ℝ, R) Rˣ P) (A : PrincipalConnection IB 𝓘(ℝ, R) Rˣ P)
    (b : B) (v : TangentSpace IB b) :
    let s : B → ManifoldTotalSpace Rˣ P := fun y ↦ ManifoldTotalSpace.homeomorph Rˣ P ⟨y, σ y⟩
    let gMap := smoothGaugeGroupMulEquivOfSection IB 𝓘(ℝ, R) Rˣ P σ hσ Φ
    ((SmoothForm.mpullback s hσ (gaugePullback Φ A).toForm).1 b ![v]).asModel =
      ((gMap b)⁻¹ : Rˣ).val * ((SmoothForm.mpullback s hσ A.toForm).1 b ![v]).asModel *
          (gMap b : R) + ((gMap b)⁻¹ : Rˣ).val * mvfderiv IB (fun y ↦ (gMap y : R)) b v := by
  intro s gMap
  have h := congrArg AdjointLieFiber.asModel (mpullback_section_gaugePullback_apply σ hσ Φ A b ![v])
  rw [AdjointLieFiber.asModel_add, AdjointLieFiber.val_gsmul_units, inv_inv,
    leftMaurerCartanForm_units_apply] at h; exact h

end ConnectionAction
end SmoothGaugeGroupDef

section CommGaugeGroup

variable {EB HB B EG HG : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [CommGroup G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

variable (IB IG G P) in
/-- When `G` is abelian, `Aut^∞(P) ≃* C^∞(B, G)` canonically independently of any section. -/
def smoothGaugeGroupMulEquivOfComm : SmoothGaugeGroup IB IG G P ≃* C^∞⟮IB, B; IG, G⟯ :=
  have : ContinuousMul G := ⟨(contMDiff_mul IG ∞).continuous⟩
  have : ContinuousInv G := ⟨(contMDiff_inv IG ∞).continuous⟩
  have : IsTopologicalGroup G := {}
  { toFun := fun Φ ↦
      ⟨fun b ↦ _root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm Φ.toGaugeGroup b,
        fun b₀ ↦ by
          have : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
          have hs : ContMDiffAt IB (IB.prod IG) ∞
              (fun b ↦ ManifoldTotalSpace.homeomorph G P
                ⟨b, (trivializationAt G P b₀).symm b (1 : G)⟩) b₀ :=
            ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm b₀ (1 : G)
          exact (hs.division ((Φ.toDiffeomorph.contMDiff.contMDiffAt.comp b₀
            hs).congr_of_eventuallyEq
            (.of_forall fun b ↦ (SmoothGaugeGroup.toDiffeomorph_apply Φ
              ⟨b, (trivializationAt G P b₀).symm b (1 : G)⟩).symm))).congr_of_eventuallyEq
            (.of_forall fun b ↦
              _root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply
                Φ.toGaugeGroup b ((trivializationAt G P b₀).symm b (1 : G)))⟩
    invFun := fun g ↦
      ⟨_root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.symm
          (⟨⇑g, g.contMDiff.continuous⟩ : C(B, G)), by
        refine ((TauCeti.PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (G := G)
          (P := P)).comp (contMDiff_id.prodMk (g.contMDiff.comp contMDiff_totalProj))).congr
          fun x ↦ ?_
        obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
        rw [ManifoldTotalSpace.fiberwiseMap_homeomorph, Function.comp_apply, id_eq,
          Function.comp_apply, totalProj_homeomorph, ManifoldTotalSpace.smul_homeomorph]
        exact congrArg (ManifoldTotalSpace.homeomorph G P) (congrArg (TotalSpace.mk b)
          (_root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_symm_apply
            (P := P) (⟨⇑g, g.contMDiff.continuous⟩ : C(B, G)) b p))⟩
    left_inv := fun Φ ↦ SmoothGaugeGroup.toGaugeGroup_injective
      (_root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm.left_inv Φ.toGaugeGroup)
    right_inv := fun g ↦ DFunLike.ext _ _ fun b ↦ DFunLike.congr_fun
      (_root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm (P := P).right_inv
        (⟨⇑g, g.contMDiff.continuous⟩ : C(B, G))) b
    map_mul' := fun Ψ Φ ↦ DFunLike.ext _ _ fun b ↦ DFunLike.congr_fun
      (_root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm (P := P).map_mul
        Ψ.toGaugeGroup Φ.toGaugeGroup) b }

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
theorem smoothGaugeGroupMulEquivOfComm_apply (Φ : SmoothGaugeGroup IB IG G P) (b : B)
    (p : P b) : smoothGaugeGroupMulEquivOfComm IB IG G P Φ b =
      TauCeti.PrincipalBundle.division G p (Φ.toGaugeGroup.equivAt b p) := by
  have : ContinuousMul G := ⟨(contMDiff_mul IG ∞).continuous⟩
  have : ContinuousInv G := ⟨(contMDiff_inv IG ∞).continuous⟩
  have : IsTopologicalGroup G := {}
  dsimp only [smoothGaugeGroupMulEquivOfComm]
  convert _root_.Bundle.PrincipalBundle.gaugeGroupMulEquivContinuousMapOfComm_apply
    Φ.toGaugeGroup b p

variable (IB IG G P) in
/-- When `G` is abelian, every `g ∈ G` defines a global rigid gauge automorphism `p ↦ p · g`. -/
def globalGaugeHom : G →* SmoothGaugeGroup IB IG G P :=
  (centralGlobalGaugeHom IB IG G P).comp
    (MulEquiv.subgroupCongr (Subgroup.center_eq_top (G := G)) |>.symm.toMonoidHom.comp
      (Subgroup.topEquiv.symm.toMonoidHom))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] theorem globalGaugeHom_toDiffeomorph (g : G) (x : ManifoldTotalSpace G P) :
    (globalGaugeHom IB IG G P g).toDiffeomorph x = op g • x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [SmoothGaugeGroup.toDiffeomorph_apply, ManifoldTotalSpace.smul_homeomorph]; rfl

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
theorem adjoint_smul_eq_self_of_comm [CompleteSpace EG] (g : G) (ξ : AdjointLieFiber IG G) :
    g • ξ = ξ :=
  adjoint_smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun h ↦ mul_comm h g) ξ

/-- In an abelian gauge theory, every global rigid gauge transformation fixes every connection. -/
@[simp] theorem globalGaugeHom_smul [CompleteSpace EG] (g : G)
    (A : PrincipalConnection IB IG G P) : globalGaugeHom IB IG G P g • A = A :=
  centralGlobalGaugeHom_smul _ A

end CommGaugeGroup

/-! ### Affine Space of Connections and Curvature Horizontality -/

section ConnectionSpaceAndCurvature

variable {EB HB B EG HG : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

omit [FiniteDimensional ℝ EG] in
/-- The difference of two principal connection 1-forms is a horizontal 1-form of type `Ad`. -/
theorem connection_sub_mem_horizontalAdForms (A A' : PrincipalConnection IB IG G P) :
    A.toForm - A'.toForm ∈ horizontalAdForms IB IG G P 1 := by
  rw [mem_horizontalAdForms_iff, isHorizontalAdForm_def, isHorizontalForm_def,
    isRightEquivariantForm_def]
  refine ⟨fun x v ⟨i, hi⟩ ↦ ?_, fun h x v ↦ ?_⟩
  · fin_cases i; obtain ⟨ξ, hξ⟩ := isVerticalTangent_iff_exists_fundamental.mp hi
    change A.toForm.1 x v - A'.toForm.1 x v = 0
    rw [show v = ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] from
      funext fun j ↦ by fin_cases j; exact hξ, A.vertical_eval, A'.vertical_eval, sub_self]
  · change TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y)
        (A.toForm.1 - A'.toForm.1) x v = h⁻¹ • (A.toForm.1 x v - A'.toForm.1 x v)
    rw [TauCeti.mpullback_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      A.right_equivariant h x v, A'.right_equivariant h x v, smul_sub]

omit [FiniteDimensional ℝ EG] in
/-- Adding a horizontal 1-form of type `Ad` to a principal connection yields a connection. -/
theorem isPrincipalConnection_add_horizontalAdForm (A : PrincipalConnection IB IG G P)
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1) :
    IsPrincipalConnection (A.toForm + η.1) := by
  obtain ⟨hη_hor, hη_eq⟩ := (isHorizontalAdForm_def η.1).mp ((mem_horizontalAdForms_iff η.1).mp η.2)
  rw [isHorizontalForm_def] at hη_hor; rw [isRightEquivariantForm_def] at hη_eq
  rw [isPrincipalConnection_def, isRightEquivariantForm_def]; refine ⟨fun h x v ↦ ?_, fun x ξ ↦ ?_⟩
  · change TauCeti.mpullback (IB.prod IG) (IB.prod IG) (fun y ↦ op h • y)
        (A.toForm.1 + η.1.1) x v = h⁻¹ • (A.toForm.1 x v + η.1.1 x v)
    rw [TauCeti.mpullback_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      A.right_equivariant h x v, hη_eq h x v, smul_add]
  · change A.toForm.1 x _ + η.1.1 x _ = ⟨ξ⟩
    rw [A.vertical_eval, hη_hor x _ ⟨0, isVerticalTangent_fundamental x ξ⟩, add_zero]

instance instVAddHorizontalAdFormPrincipalConnection :
    VAdd (HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1)
      (PrincipalConnection IB IG G P) :=
  ⟨fun η A ↦ ⟨A.toForm + η.1, isPrincipalConnection_add_horizontalAdForm A η⟩⟩

omit [FiniteDimensional ℝ EG] in
@[simp] theorem vadd_connection_toForm
    (η : HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1)
    (A : PrincipalConnection IB IG G P) : (η +ᵥ A).toForm = A.toForm + η.1 := (rfl)

instance instAddActionHorizontalAdFormPrincipalConnection :
    AddAction (HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1)
      (PrincipalConnection IB IG G P) where
  zero_vadd A := PrincipalConnection.ext (add_zero A.toForm)
  add_vadd η₁ η₂ A := PrincipalConnection.ext
    (by change A.toForm + (η₁.1 + η₂.1) = A.toForm + η₂.1 + η₁.1; rw [← add_assoc, add_right_comm])

instance instAddTorsorHorizontalAdFormPrincipalConnection
    [Nonempty (PrincipalConnection IB IG G P)] :
    AddTorsor (HorizontalAdForm (IB := IB) (IG := IG) (G := G) (P := P) 1)
      (PrincipalConnection IB IG G P) where
  vsub A A' := ⟨A.toForm - A'.toForm, connection_sub_mem_horizontalAdForms A A'⟩
  vsub_vadd' A A' := PrincipalConnection.ext
    (by rw [vadd_connection_toForm]; change A'.toForm + (A.toForm - A'.toForm) = A.toForm; abel)
  vadd_vsub' η A := Subtype.ext (add_sub_cancel_left A.toForm η.1)

private theorem curvatureForm_rightEquivariant (A : PrincipalConnection IB IG G P) :
    IsRightEquivariantForm (curvatureForm A).1 := by
  rw [isRightEquivariantForm_def]; intro h x v
  let rh : ManifoldTotalSpace G P → ManifoldTotalSpace G P := fun y ↦ op h • y
  have hrh : ContMDiff (IB.prod IG) (IB.prod IG) ∞ rh :=
    contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op h)
  let L := AdjointLieFiber.adjointCLM IG h⁻¹
  have hA : SmoothForm.mpullback rh hrh A.toForm = SmoothForm.mapCoeff L A.toForm := by
    apply SmoothBundleForm.ext; intro y w
    rw [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      AdjointLieFiber.adjointCLM_apply, ← TauCeti.mpullback_apply]
    exact A.right_equivariant h y w
  have hpb : SmoothForm.mpullback rh hrh (curvatureForm A) =
      SmoothForm.mapCoeff L (curvatureForm A) := by
    rw [curvatureForm_def, map_add, map_smul, map_add, map_smul,
      ← SmoothForm.mextDerivₗ_mpullback rh hrh 1 A.toForm, hA,
      SmoothForm.mextDerivₗ_mapCoeff L A.toForm,
      SmoothForm.mpullback_wedgeWith (AdjointLieFiber.lieBracketCLM IG G) rh hrh A.toForm A.toForm,
      hA, ← SmoothForm.mapCoeff_wedgeWith (AdjointLieFiber.lieBracketCLM IG G)
        (AdjointLieFiber.lieBracketCLM IG G) L L L (fun a b ↦ by
          rw [AdjointLieFiber.lieBracketCLM_apply, AdjointLieFiber.lieBracketCLM_apply,
            AdjointLieFiber.adjointCLM_apply, AdjointLieFiber.adjointCLM_apply,
            AdjointLieFiber.adjointCLM_apply]; exact AdjointLieFiber.gsmul_bracket h⁻¹ a b)
        A.toForm A.toForm]
  have hres := congrArg (fun φ : TotalSpaceLieForm IB IG G P 2 ↦ φ.1 x v) hpb
  rw [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    AdjointLieFiber.adjointCLM_apply, ← TauCeti.mpullback_apply] at hres; exact hres

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Pushforward of `totalProj` along a smooth local section equals the identity on `TB`. -/
theorem mfderiv_totalProj_section_apply {s : B → ManifoldTotalSpace G P} {b : B}
    (hs_diff : MDifferentiableAt IB (IB.prod IG) s b)
    (hs_proj : ∀ᶠ y in nhds b, totalProj (s y) = y) (u : TangentSpace IB b) :
    mfderiv (IB.prod IG) IB totalProj (s b) (mfderiv IB (IB.prod IG) s b u) = u :=
  DFunLike.congr_fun ((((contMDiff_totalProj (s b)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp b hs_diff.hasMFDerivAt).mfderiv.symm.trans
    ((hasMFDerivAt_id (I := IB) (x := b)).congr_of_eventuallyEq hs_proj).mfderiv) u

omit [IsManifold IB ∞ B] [Group G] [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Applying a bundle trivialization to `symm b g` recovers `(b, g)`. -/
theorem trivializationAt_apply_mk_symm [∀ y, Nonempty (P y)]
    {b₀ b : B} (hb : b ∈ (trivializationAt G P b₀).baseSet) (g : G) :
    trivializationAt G P b₀ ⟨b, (trivializationAt G P b₀).symm b g⟩ = (b, g) :=
  (congrArg (trivializationAt G P b₀) ((trivializationAt G P b₀).mk_symm hb g)).trans
    ((trivializationAt G P b₀).apply_symm_apply' hb (x := g))

omit [Group G] [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Smoothness of `symmL` for the tangent bundle trivialization at `m₀`. -/
theorem contMDiffAt_trivializationAt_tangent_symmL {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (m₀ : M) (w : EM) : ContMDiffAt IM IM.tangent ∞
      (fun m : M ↦ TotalSpace.mk' EM m
        ((trivializationAt EM (TangentSpace IM) m₀).symmL ℝ m w)) m₀ := by
  let e := trivializationAt EM (TangentSpace IM) m₀
  refine ((e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds
    (e.mem_target.mpr (mem_baseSet_trivializationAt EM (TangentSpace IM) m₀)))).comp m₀
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace IM) m₀)]
    with m hm
  change TotalSpace.mk' EM m (e.symmL ℝ m w) = e.toPartialEquiv.symm (m, w)
  rw [e.symmL_apply hm]; exact e.mk_symm hm w

private theorem curvatureForm_apply_fundamental [CompleteSpace EB]
    (A : PrincipalConnection IB IG G P) (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G)
    (w : TangentSpace (IB.prod IG) x) :
    (curvatureForm A).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, w] = 0 := by
  have : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have : LieGroup IG (minSmoothness ℝ 2) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have : LieGroup IG 1 G := LieGroup.of_le (n := ∞) (by simp)
  have : ContinuousMul G := ⟨(contMDiff_mul IG ∞).continuous⟩
  have : IsManifold IB (minSmoothness ℝ 2) B := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle (minSmoothness ℝ 2) G P IB IG :=
    TauCeti.ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  have : ∀ b, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  let b₀ : B := totalProj x; let t := trivializationAt G P b₀
  have hx₀ : b₀ ∈ t.baseSet := mem_baseSet_trivializationAt G P b₀
  let x₀ : TotalSpace G P := (ManifoldTotalSpace.homeomorph G P).symm x
  let g₀ : G := (t x₀).2
  let σ : B → ManifoldTotalSpace G P := fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, t.symm b 1⟩
  have hσ : ContMDiffAt IB (IB.prod IG) ∞ σ b₀ :=
    ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (IB := IB) (IF := IG)
      b₀ (1 : G)
  have ht_symm : ∀ {b} (hb : b ∈ t.baseSet) (g : G), t.symm b g = op g • t.symm b 1 := fun hb g ↦ by
    refine ((TauCeti.PrincipalBundle.division_eq_iff (G := G)).mp ?_).symm
    rw [TauCeti.PrincipalBundle.division_eq_of_mem_baseSet (e := t) hb,
      trivializationAt_apply_mk_symm hb 1, trivializationAt_apply_mk_symm hb g]; simp
  let fLoc : B × G → ManifoldTotalSpace G P := fun p ↦ op p.2 • σ p.1
  let gLoc : ManifoldTotalSpace G P → B × G :=
    fun y ↦ (totalProj y, (t ((ManifoldTotalSpace.homeomorph G P).symm y)).2)
  have hfLoc_x : fLoc (b₀, g₀) = x := by
    change op g₀ • ManifoldTotalSpace.homeomorph G P ⟨b₀, t.symm b₀ 1⟩ = x
    rw [ManifoldTotalSpace.smul_homeomorph, ← ht_symm hx₀ g₀]
    exact ((show ∀ (q : TotalSpace G P) (hq : q.proj = b₀),
        ManifoldTotalSpace.homeomorph G P ⟨b₀, t.symm b₀ (t q).2⟩ =
          ManifoldTotalSpace.homeomorph G P q by
        rintro ⟨b', p'⟩ rfl
        exact congrArg (ManifoldTotalSpace.homeomorph G P)
          (congrArg (TotalSpace.mk _) (t.symm_apply_apply_mk hx₀ p'))) x₀ (totalProj_apply x).symm
      ).trans (Homeomorph.apply_symm_apply _ x)
  have hfLoc_mem : ∀ {p : B × G}, p.1 ∈ t.baseSet →
      fLoc p = ManifoldTotalSpace.homeomorph G P ⟨p.1, t.symm p.1 p.2⟩ := fun {p} hp ↦ by
    change op p.2 • ManifoldTotalSpace.homeomorph G P ⟨p.1, t.symm p.1 1⟩ = _
    rw [ManifoldTotalSpace.smul_homeomorph, ← ht_symm hp p.2]
  have hgLoc_fLoc : ∀ᶠ p in nhds (b₀, g₀), gLoc (fLoc p) = p := by
    filter_upwards [continuousAt_fst (t.open_baseSet.mem_nhds hx₀)] with p hp
    rw [hfLoc_mem hp]; ext
    · exact totalProj_homeomorph _
    · change (t ((ManifoldTotalSpace.homeomorph G P).symm
        (ManifoldTotalSpace.homeomorph G P ⟨p.1, t.symm p.1 p.2⟩))).2 = p.2
      rw [Homeomorph.symm_apply_apply, trivializationAt_apply_mk_symm hp p.2]
  have hfLoc_gLoc : ∀ᶠ y in nhds x, fLoc (gLoc y) = y := by
    filter_upwards [((contMDiff_totalProj (IB := IB) (IG := IG) (G := G)
        (P := P)).continuous.continuousAt (x := x)) (t.open_baseSet.mem_nhds hx₀)] with y hy
    have hy' : ((ManifoldTotalSpace.homeomorph G P).symm y).proj ∈ t.baseSet :=
      (totalProj_apply y) ▸ hy
    rw [hfLoc_mem (p := gLoc y) hy]; dsimp only [gLoc]
    rw [show (⟨totalProj y, t.symm (totalProj y)
        (t ((ManifoldTotalSpace.homeomorph G P).symm y)).2⟩ : TotalSpace G P) =
        ⟨((ManifoldTotalSpace.homeomorph G P).symm y).proj,
          t.symm ((ManifoldTotalSpace.homeomorph G P).symm y).proj
            (t ⟨((ManifoldTotalSpace.homeomorph G P).symm y).proj,
              ((ManifoldTotalSpace.homeomorph G P).symm y).2⟩).2⟩ by
        rw [totalProj_apply, TotalSpace.eta],
      t.symm_apply_apply_mk hy', TotalSpace.eta, Homeomorph.apply_symm_apply]
  have hfLoc : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ fLoc (b₀, g₀) :=
    (TauCeti.PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (G := G) (P := P)
      (σ b₀, g₀)).comp (b₀, g₀) ((hσ.comp (b₀, g₀) contMDiffAt_fst).prodMk contMDiffAt_snd)
  have htsnd : ContMDiffAt (IB.prod IG) IG ∞
      (fun y : ManifoldTotalSpace G P ↦ (t ((ManifoldTotalSpace.homeomorph G P).symm y)).2) x := by
    have h0 := ManifoldTotalSpace.contMDiffAt_trivializationAt_snd ∞ IB IG x
    rwa [← totalProj_apply x] at h0
  have hgLoc : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ gLoc x :=
    (contMDiff_totalProj x).prodMk htsnd
  let u₀ : TangentSpace IB b₀ := mfderiv (IB.prod IG) IB totalProj x w
  let wHor : TangentSpace (IB.prod IG) x :=
    mfderiv (IB.prod IG) (IB.prod IG) fLoc (b₀, g₀) ((u₀, (0 : TangentSpace IG g₀)) :
      TangentSpace (IB.prod IG) (b₀, g₀))
  have hwHor_proj : mfderiv (IB.prod IG) IB totalProj x wHor = u₀ := by
    have hconst_g : ContMDiffAt IB IG ∞ (fun _ : B ↦ g₀) b₀ :=
      (contMDiff_const (I := IB) (I' := IG) (c := g₀)).contMDiffAt
    have hslice_diff : ContMDiffAt IB (IB.prod IG) ∞ (fun b : B ↦ fLoc (b, g₀)) b₀ :=
      hfLoc.comp b₀ ((contMDiffAt_id (I := IB) (n := ∞)).prodMk hconst_g)
    have hpr := DFunLike.congr_fun (mfderiv_prodMk (I := IB) (I' := IB) (I'' := IG)
      ((contMDiffAt_id (I := IB) (n := ∞)).mdifferentiableAt (by simp))
      (hconst_g.mdifferentiableAt (by simp))) u₀
    rw [mfderiv_id, mfderiv_const] at hpr
    have hslice : mfderiv IB (IB.prod IG) (fun b : B ↦ fLoc (b, g₀)) b₀ u₀ = wHor :=
      (mfderiv_comp_apply_of_eq b₀ (hfLoc.mdifferentiableAt (by simp))
        (((contMDiffAt_id (I := IB) (n := ∞)).prodMk hconst_g).mdifferentiableAt (by simp)) rfl
        u₀).trans (congrArg (mfderiv (IB.prod IG) (IB.prod IG) fLoc (b₀, g₀)) (hpr.trans rfl))
    have hproj_slice : ∀ᶠ b in nhds b₀, totalProj (fLoc (b, g₀)) = b := by
      filter_upwards [t.open_baseSet.mem_nhds hx₀] with b hb
      rw [hfLoc_mem (p := (b, g₀)) hb, totalProj_homeomorph]
    rw [← hslice]
    have hbase : mfderiv (IB.prod IG) IB totalProj x
        (mfderiv IB (IB.prod IG) (fun b : B ↦ fLoc (b, g₀)) b₀ u₀) =
        mfderiv (IB.prod IG) IB totalProj (fLoc (b₀, g₀))
          (mfderiv IB (IB.prod IG) (fun b : B ↦ fLoc (b, g₀)) b₀ u₀) := by
      rw [hfLoc_x]
    exact hbase.trans
      (mfderiv_totalProj_section_apply (hslice_diff.mdifferentiableAt (by simp)) hproj_slice u₀)
  obtain ⟨η, hη⟩ := isVerticalTangent_iff_exists_fundamental.mp
    (isVerticalTangent_iff.mpr (LinearMap.mem_ker.mpr
      ((LinearMap.map_sub _ w wHor).trans (sub_eq_zero.mpr hwHor_proj.symm))))
  have hw_split : w = wHor + TauCeti.rightFundamentalVectorField (IB.prod IG) η x := by
    rw [← hη, add_sub_cancel]
  have hfund (ζ : GroupLieAlgebra IG G) :=
    TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField (IB := IB) (IG := IG)
      (P := P) (m := ∞) (n := ∞) (by simp) ζ
  have hvert : (curvatureForm A).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x,
      TauCeti.rightFundamentalVectorField (IB.prod IG) η x] = 0 := by
    rw [curvatureForm_apply, TauCeti.mextDeriv_apply_one (A.toForm.mdifferentiableAt x)
      ((hfund ξ).mdifferentiable (by simp) x) ((hfund η).mdifferentiable (by simp) x)]
    have hconst (ζ : GroupLieAlgebra IG G) :
        (fun y ↦ A.toForm.1 y ![TauCeti.rightFundamentalVectorField (IB.prod IG) ζ y]) =
          fun _ ↦ ⟨ζ⟩ := funext fun y ↦ A.vertical_eval y ζ
    have hbr_fund := congrFun (TauCeti.PrincipalBundle.mlieBracket_rightFundamentalVectorField
      (IB := IB) (IG := IG) (G := G) (P := P) ξ η) x
    rw [hconst η, hconst ξ, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_self,
      zero_sub, show (![VectorField.mlieBracket (IB.prod IG)
          (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ)
          (TauCeti.rightFundamentalVectorField (IB.prod IG) η) x] :
          Fin 1 → TangentSpace (IB.prod IG) x) =
        ![TauCeti.rightFundamentalVectorField (IB.prod IG) ⁅ξ, η⁆ x] from
        funext fun i ↦ by fin_cases i; exact hbr_fund,
      A.vertical_eval, A.vertical_eval, A.vertical_eval]
    exact AdjointLieFiber.ext (neg_add_cancel _)
  let eB := trivializationAt EB (TangentSpace IB) b₀
  let U : (b : B) → TangentSpace IB b := fun b ↦ eB.symmL ℝ b (eB.continuousLinearMapAt ℝ b₀ u₀)
  have hU : ContMDiffAt IB IB.tangent ∞ (T% U) b₀ :=
    contMDiffAt_trivializationAt_tangent_symmL IB b₀ (eB.continuousLinearMapAt ℝ b₀ u₀)
  let UProd : (p : B × G) → TangentSpace (IB.prod IG) p :=
    TauCeti.Manifold.prodVectorField U (0 : (g : G) → TangentSpace IG g)
  let W : (y : ManifoldTotalSpace G P) → TangentSpace (IB.prod IG) y :=
    fun y ↦ mfderiv (IB.prod IG) (IB.prod IG) fLoc (gLoc y) (UProd (gLoc y))
  have hUProd : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent ∞ (T% UProd) (b₀, g₀) :=
    TauCeti.Manifold.contMDiffAt_prodVectorField (p := (b₀, g₀)) hU
      ((contMDiff_zeroSection ℝ (TangentSpace IG)).contMDiffAt (x := g₀))
  have hW_smooth : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent ∞ (T% W) x := by
    refine ((hfLoc.contMDiffAt_tangentMap
      (X := TotalSpace.mk' (EB × EG) (b₀, g₀) (UProd (b₀, g₀))) (m := ∞) (by simp)).comp x
      (hUProd.comp x hgLoc)).congr_of_eventuallyEq ?_
    filter_upwards [hfLoc_gLoc] with y hy
    exact congrArg (fun z : ManifoldTotalSpace G P ↦ TotalSpace.mk' (EB × EG) z (W y)) hy.symm
  have hWx : W x = wHor := congrArg (mfderiv (IB.prod IG) (IB.prod IG) fLoc (b₀, g₀))
    (Prod.ext ((TauCeti.Manifold.prodVectorField_fst U _ (b₀, g₀)).trans
      (eB.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt EB (TangentSpace IB) b₀) u₀))
      (TauCeti.Manifold.prodVectorField_snd U _ (b₀, g₀)))
  let V_G : (g : G) → TangentSpace IG g := TauCeti.rightFundamentalVectorField IG ξ
  let VProd : (p : B × G) → TangentSpace (IB.prod IG) p :=
    TauCeti.Manifold.prodVectorField (0 : (b : B) → TangentSpace IB b) V_G
  have hV_G : ContMDiff IG IG.tangent ∞ (T% V_G) := by
    change ContMDiff IG IG.tangent ∞
      (T% (TauCeti.rightFundamentalVectorField IG ξ : (g : G) → TangentSpace IG g))
    rw [TauCeti.rightFundamentalVectorField_eq_mulInvariantVectorField]
    exact contMDiff_mulInvariantVectorField_infty ξ
  have hVProd : ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞ (T% VProd) :=
    TauCeti.Manifold.contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace IB)) hV_G
  have hW_rel : ∀ᶠ p in nhds (b₀, g₀),
      mfderiv (IB.prod IG) (IB.prod IG) fLoc p (UProd p) = W (fLoc p) := by
    filter_upwards [hgLoc_fLoc] with p hp; dsimp only [W]; rw [hp]
  have hV_rel : ∀ᶠ p in nhds (b₀, g₀), mfderiv (IB.prod IG) (IB.prod IG) fLoc p (VProd p) =
      TauCeti.rightFundamentalVectorField (IB.prod IG) ξ (fLoc p) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hfLoc.of_le (by simp))] with p hp
    have horbit_eq : (fLoc ∘ fun k : G ↦ (p.1, p.2 * k)) = fun k : G ↦ op k • fLoc p :=
      funext fun k ↦ by change op (p.2 * k) • σ p.1 = op k • (op p.2 • σ p.1); rw [op_mul, mul_smul]
    have hmulR_G : MDifferentiableAt IG IG (fun k : G ↦ p.2 * k) 1 :=
      ((contMDiff_const (c := p.2)).mul contMDiff_id).mdifferentiable (I := IG) (I' := IG)
        (n := ∞) (by simp) 1
    have hmulR : MDifferentiableAt IG (IB.prod IG) (fun k : G ↦ (p.1, p.2 * k)) 1 :=
      (mdifferentiableAt_const (I := IG) (I' := IB) (c := p.1)).prodMk hmulR_G
    have hpr := DFunLike.congr_fun (mfderiv_prodMk (I := IG) (I' := IB) (I'' := IG)
      (mdifferentiableAt_const (I := IG) (I' := IB) (c := p.1)) hmulR_G) ξ
    rw [mfderiv_const] at hpr
    have hmulR_deriv : mfderiv IG (IB.prod IG) (fun k : G ↦ (p.1, p.2 * k)) 1 ξ = VProd p :=
      hpr.trans (Prod.ext
        (TauCeti.Manifold.prodVectorField_fst (0 : (b : B) → TangentSpace IB b) V_G p).symm
        ((TauCeti.rightFundamentalVectorField_apply (I := IG) (I' := IG) ξ p.2).symm.trans
          (TauCeti.Manifold.prodVectorField_snd (0 : (b : B) → TangentSpace IB b) V_G p).symm))
    rw [← hmulR_deriv, ← mfderiv_comp_apply_of_eq (1 : G) (hp.mdifferentiableAt one_ne_zero)
      hmulR (Prod.ext rfl (mul_one p.2)) ξ, show mfderiv IG (IB.prod IG)
        (fLoc ∘ fun k : G ↦ (p.1, p.2 * k)) 1 ξ =
        mfderiv IG (IB.prod IG) (fun k : G ↦ op k • fLoc p) 1 ξ by rw [horbit_eq],
      TauCeti.rightFundamentalVectorField_apply]
  have hbr_zero : VectorField.mlieBracket (IB.prod IG) W
      (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ) x = 0 := by
    have hrel_x := TauCeti.mfderiv_mlieBracket_of_eventually_related (𝕜 := ℝ) hfLoc (by simp)
      (hUProd.mdifferentiableAt (by simp)) (hVProd.mdifferentiable (by simp) (b₀, g₀))
      (hfLoc_x.symm ▸ hW_smooth.mdifferentiableAt (by simp))
      ((hfund ξ).mdifferentiable (by simp) (fLoc (b₀, g₀))) hW_rel hV_rel
    have hmlie : VectorField.mlieBracket (IB.prod IG) UProd VProd (b₀, g₀) = 0 :=
      TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical (p := (b₀, g₀))
        (hU.mdifferentiableAt (by simp)) (hV_G.mdifferentiable (by simp) g₀)
    rw [hmlie, map_zero] at hrel_x
    exact (congrArg (fun p ↦ VectorField.mlieBracket (IB.prod IG) W
      (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ) p) hfLoc_x).symm.trans hrel_x.symm
  let φ : ManifoldTotalSpace G P → AdjointLieFiber IG G := fun y ↦ A.toForm.1 y ![W y]
  have hd1 : HasDerivAt (fun t : ℝ ↦ φ (op (mulInvariantExp (t • ξ)) • x))
      (mvfderiv (IB.prod IG) φ x (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x)) 0 := by
    rw [mvfderiv_apply_eq_mfderiv_apply φ x]
    have hφ_diff : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, AdjointLieFiber IG G) φ x :=
      (A.toForm.mdifferentiableAt_apply_vectorField (V := ![W]) (x := x) fun i ↦ by
        fin_cases i; exact hW_smooth.mdifferentiableAt (by simp)).congr_of_eventuallyEq
        (.of_forall fun y ↦ congrArg (A.toForm.1 y) (funext fun i ↦ by fin_cases i; rfl))
    exact hφ_diff.hasMFDerivAt.hasDerivAt_comp_op_mulInvariantExp_smul_zero
      (TauCeti.PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (B := B) (n := ∞) (by simp) x 1) ξ
  have hW_orbit : ∀ᶠ k : G in nhds 1, W (op k • x) =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) x (W x) := by
    have hcont_k : ContinuousAt (fun k : G ↦ (b₀, g₀ * k)) (1 : G) :=
      continuousAt_const.prodMk (continuous_const.mul continuous_id).continuousAt
    have hev_k : ∀ᶠ k : G in nhds (1 : G), gLoc (fLoc (b₀, g₀ * k)) = (b₀, g₀ * k) :=
      hcont_k.eventually (by simpa only [mul_one] using hgLoc_fLoc)
    filter_upwards [hev_k] with k hk
    have hfk : fLoc (b₀, g₀ * k) = op k • x := by
      rw [← hfLoc_x]; change op (g₀ * k) • σ b₀ = op k • (op g₀ • σ b₀); rw [op_mul, mul_smul]
    have hRk : (fLoc ∘ fun p : B × G ↦ (p.1, p.2 * k)) =
        (fun y : ManifoldTotalSpace G P ↦ op k • y) ∘ fLoc := funext fun p ↦ by
      change op (p.2 * k) • σ p.1 = op k • (op p.2 • σ p.1); rw [op_mul, mul_smul]
    have hm_Rk2 : MDifferentiableAt (IB.prod IG) IG (fun p : B × G ↦ p.2 * k) (b₀, g₀) :=
      (((contMDiff_id.mul (contMDiff_const (c := k))).mdifferentiable (I := IG) (I' := IG)
        (n := ∞) (by simp)) g₀).comp (b₀, g₀) (mdifferentiable_snd (I := IB) (I' := IG) (b₀, g₀))
    have hm_Rk : MDifferentiableAt (IB.prod IG) (IB.prod IG)
        (fun p : B × G ↦ (p.1, p.2 * k)) (b₀, g₀) :=
      (mdifferentiable_fst (I := IB) (I' := IG) (b₀, g₀)).prodMk hm_Rk2
    have hU_Rk : mfderiv (IB.prod IG) (IB.prod IG)
        (fun p : B × G ↦ (p.1, p.2 * k)) (b₀, g₀) (UProd (b₀, g₀)) = UProd (b₀, g₀ * k) := by
      have hm_id := mdifferentiableAt_id (I := IB.prod IG) (x := (b₀, g₀))
      have hfst1 : mfderiv (IB.prod IG) IB (fun p : B × G ↦ p.1) (b₀, g₀) (UProd (b₀, g₀)) =
          (UProd (b₀, g₀)).1 := by
        have hf := hm_id.mfderiv_fst_apply (UProd (b₀, g₀))
        rw [mfderiv_id, ContinuousLinearMap.id_apply] at hf; exact hf
      have hsnd_zero : mfderiv (IB.prod IG) IG (fun p : B × G ↦ p.2) (b₀, g₀) (UProd (b₀, g₀)) =
          0 := by
        have hs := hm_id.mfderiv_snd_apply (UProd (b₀, g₀))
        rw [mfderiv_id, ContinuousLinearMap.id_apply, TauCeti.Manifold.prodVectorField_snd] at hs
        exact hs
      refine (DFunLike.congr_fun (mfderiv_prodMk (I := IB.prod IG) (I' := IB) (I'' := IG)
        (mdifferentiable_fst (I := IB) (I' := IG) (b₀, g₀)) hm_Rk2) (UProd (b₀, g₀))).trans
        (Prod.ext ?_ ?_)
      · change mfderiv (IB.prod IG) IB (fun p : B × G ↦ p.1) (b₀, g₀) (UProd (b₀, g₀)) =
          (UProd (b₀, g₀ * k)).1
        rw [hfst1, TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_fst]
      · change mfderiv (IB.prod IG) IG ((id * fun _ : G ↦ k) ∘ fun p : B × G ↦ p.2) (b₀, g₀)
          (UProd (b₀, g₀)) = (UProd (b₀, g₀ * k)).2
        rw [TauCeti.Manifold.prodVectorField_snd, mfderiv_comp_apply_of_eq (b₀, g₀)
          (((contMDiff_id.mul (contMDiff_const (c := k))).mdifferentiable (I := IG) (I' := IG)
            (n := ∞) (by simp)) g₀) (mdifferentiable_snd (I := IB) (I' := IG) (b₀, g₀)) rfl
          (UProd (b₀, g₀)), hsnd_zero, map_zero]; rfl
    have hfLoc_gk : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ fLoc (b₀, g₀ * k) := by
      rw [show fLoc = (fun q : ManifoldTotalSpace G P × G ↦ op q.2 • q.1) ∘
          fun p : B × G ↦ (fLoc (p.1, g₀), g₀⁻¹ * p.2) from funext fun p ↦ by
        change op p.2 • σ p.1 = op (g₀⁻¹ * p.2) • (op g₀ • σ p.1)
        rw [← mul_smul, ← op_mul, mul_inv_cancel_left]]
      exact (TauCeti.PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (G := G) (P := P)
        (fLoc (b₀, g₀), g₀⁻¹ * (g₀ * k))).comp (b₀, g₀ * k)
        ((hfLoc.comp (b₀, g₀ * k) (contMDiffAt_fst.prodMk (contMDiffAt_const (c := g₀)))).prodMk
          ((((contMDiff_const (c := g₀⁻¹)).mul contMDiff_id).contMDiffAt).comp (b₀, g₀ * k)
            contMDiffAt_snd))
    have hfinal : W (fLoc (b₀, g₀ * k)) = mfderiv (IB.prod IG) (IB.prod IG)
        (fun y : ManifoldTotalSpace G P ↦ op k • y) (fLoc (b₀, g₀)) (W (fLoc (b₀, g₀))) := by
      have hk' : gLoc (fLoc (b₀, g₀ * k)) = (b₀, g₀ * k) := hk
      have hWk : W (fLoc (b₀, g₀ * k)) =
          mfderiv (IB.prod IG) (IB.prod IG) fLoc (b₀, g₀ * k) (UProd (b₀, g₀ * k)) := by
        dsimp only [W]
        change mfderiv (IB.prod IG) (IB.prod IG) fLoc (gLoc (fLoc (b₀, g₀ * k)))
          (UProd (gLoc (fLoc (b₀, g₀ * k)))) = _; rw [hk']
      rw [hWk, ← hU_Rk, ← mfderiv_comp_apply_of_eq (b₀, g₀) (hfLoc_gk.mdifferentiableAt (by simp))
        hm_Rk rfl (UProd (b₀, g₀)), show mfderiv (IB.prod IG) (IB.prod IG)
          (fLoc ∘ fun p : B × G ↦ (p.1, p.2 * k)) (b₀, g₀) (UProd (b₀, g₀)) =
          mfderiv (IB.prod IG) (IB.prod IG) ((fun y : ManifoldTotalSpace G P ↦ op k • y) ∘ fLoc)
            (b₀, g₀) (UProd (b₀, g₀)) by rw [hRk],
        mfderiv_comp_apply_of_eq (b₀, g₀) ((contMDiff_const_smul (I := IB.prod IG) (n := ∞)
          (op k)).mdifferentiable (by simp) (fLoc (b₀, g₀))) (hfLoc.mdifferentiableAt (by simp))
          rfl (UProd (b₀, g₀))]
      dsimp only [W]; rw [hgLoc_fLoc.self_of_nhds]
    exact (congrArg W hfk).symm.trans (hfinal.trans (congrArg (fun p : ManifoldTotalSpace G P ↦
      mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P ↦ op k • y) p (W p))
      hfLoc_x))
  have hφ_ev : (fun t : ℝ ↦ φ (op (mulInvariantExp (t • ξ)) • x)) =ᶠ[nhds 0]
      fun t : ℝ ↦ mulInvariantExp (t • (-ξ)) • φ x := by
    filter_upwards [(contMDiff_mulInvariantExp_smul (I := IG) (G := G)
      ξ).continuous.continuousAt.eventually
      (by simpa only [zero_smul, mulInvariantExp_zero] using hW_orbit)] with t ht
    change A.toForm.1 (op (mulInvariantExp (t • ξ)) • x)
      ![W (op (mulInvariantExp (t • ξ)) • x)] = _
    rw [show (![W (op (mulInvariantExp (t • ξ)) • x)] : Fin 1 → TangentSpace (IB.prod IG) _) =
        fun i ↦ mfderiv (IB.prod IG) (IB.prod IG)
          (fun y : ManifoldTotalSpace G P ↦ op (mulInvariantExp (t • ξ)) • y) x (![W x] i) from
        funext fun i ↦ by fin_cases i; exact ht,
      ← TauCeti.mpullback_apply (I := IB.prod IG) (I' := IB.prod IG)
        (fun y : ManifoldTotalSpace G P ↦ op (mulInvariantExp (t • ξ)) • y) A.toForm.1 x ![W x],
      A.right_equivariant (mulInvariantExp (t • ξ)) x ![W x], smul_neg, mulInvariantExp_neg]
  have hd2 : HasDerivAt (fun t : ℝ ↦ mulInvariantExp (t • (-ξ)) • φ x)
      (⟨⁅-ξ, (φ x).val⁆⟩ : AdjointLieFiber IG G) 0 := by
    let emb : EG →L[ℝ] AdjointLieFiber IG G :=
      (AdjointLieFiber.toModelEquiv IG G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hc : HasDerivAt
        (fun t : ℝ ↦ emb (TauCeti.Lie.tangentAd (I := IG)
          (mulInvariantExp (I := IG) (t • (-ξ))) (φ x).val : EG))
        (emb ((⁅-ξ, (φ x).val⁆ : GroupLieAlgebra IG G) : EG)) 0 := by
      change HasDerivAt _ (emb (LieAlgebra.ad ℝ (GroupLieAlgebra IG G) (-ξ) (φ x).val : EG)) 0
      exact emb.hasFDerivAt.comp_hasDerivAt 0
        (TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (-ξ) (φ x).val)
    have hfun : (fun t : ℝ ↦ mulInvariantExp (I := IG) (t • (-ξ)) • φ x) =
        fun t : ℝ ↦ emb (TauCeti.Lie.tangentAd (I := IG)
          (mulInvariantExp (I := IG) (t • (-ξ))) (φ x).val : EG) := funext fun t ↦ by
      have hsymm : emb (TauCeti.Lie.tangentAd (I := IG)
          (mulInvariantExp (I := IG) (t • (-ξ))) (φ x).val : EG) =
          ⟨TauCeti.Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (t • (-ξ))) (φ x).val⟩ :=
        AdjointLieFiber.toModelEquiv_symm_apply _
      rw [hsymm]; apply AdjointLieFiber.ext
      rw [AdjointLieFiber.val_gsmul, ← TauCeti.Lie.tangentAd_apply]
    have hd₀ : emb ((⁅-ξ, (φ x).val⁆ : GroupLieAlgebra IG G) : EG) =
        (⟨⁅-ξ, (φ x).val⁆⟩ : AdjointLieFiber IG G) :=
      AdjointLieFiber.toModelEquiv_symm_apply _
    rw [hfun, ← hd₀]
    exact hc
  have hderiv_W : mvfderiv (IB.prod IG) (fun y ↦ A.toForm.1 y ![W y]) x
      (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x) =
      -⁅(⟨ξ⟩ : AdjointLieFiber IG G), A.toForm.1 x ![W x]⁆ := by
    apply AdjointLieFiber.ext
    change (mvfderiv (IB.prod IG) φ x
      (TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x)).val = _
    rw [(hd1.congr_of_eventuallyEq hφ_ev.symm).unique hd2]; exact neg_lie ξ (φ x).val
  have hhor' : (curvatureForm A).1 x
      ![W x, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] = 0 := by
    rw [curvatureForm_apply, TauCeti.mextDeriv_apply_one (A.toForm.mdifferentiableAt x)
      (hW_smooth.mdifferentiableAt (by simp)) ((hfund ξ).mdifferentiable (by simp) x),
      show (fun y ↦ A.toForm.1 y ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ y]) =
        fun _ ↦ (⟨ξ⟩ : AdjointLieFiber IG G) from funext fun y ↦ A.vertical_eval y ξ,
      mvfderiv_const, zero_apply, hderiv_W, hbr_zero,
      show (A.toForm.1 x) ![0] = 0 from (A.toForm.1 x).map_coord_zero (0 : Fin 1) rfl,
      A.vertical_eval, zero_sub, neg_neg, sub_zero, ← lie_skew (⟨ξ⟩ : AdjointLieFiber IG G),
      neg_add_cancel]
  have hhor : (curvatureForm A).1 x
      ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x] = 0 := by
    have hm := ((curvatureForm A).1 x).map_swap
      ![W x, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] (by decide : (0 : Fin 2) ≠ 1)
    rw [show (![W x, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] ∘
        Equiv.swap (0 : Fin 2) 1) =
        ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x] from
      funext fun j ↦ by fin_cases j <;> rfl] at hm
    change (curvatureForm A).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x] =
      -(curvatureForm A).1 x ![W x, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] at hm
    rw [hm, hhor', neg_zero]
  rw [show (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, w] :
        Fin 2 → TangentSpace (IB.prod IG) x) =
      Function.update (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x]) 1
        (W x + TauCeti.rightFundamentalVectorField (IB.prod IG) η x) from
      funext fun i ↦ by fin_cases i <;> simp [hw_split, hWx],
    ((curvatureForm A).1 x).map_update_add,
    show Function.update (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x]) 1 (W x) =
      ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x] from
      funext fun i ↦ by fin_cases i <;> rfl,
    show Function.update (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, W x]) 1
      (TauCeti.rightFundamentalVectorField (IB.prod IG) η x) =
      ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x,
        TauCeti.rightFundamentalVectorField (IB.prod IG) η x] from
      funext fun i ↦ by fin_cases i <;> rfl, hhor, hvert, add_zero]

/-- **Proposition (`SciPostversion2__1_.tex:213`)**: For any principal connection `A`, its
curvature 2-form `F(A)` is a horizontal 2-form of type `Ad`. -/
theorem curvatureForm_mem_horizontalAdForms [CompleteSpace EB]
    (A : PrincipalConnection IB IG G P) : curvatureForm A ∈ horizontalAdForms IB IG G P 2 := by
  rw [mem_horizontalAdForms_iff, isHorizontalAdForm_def, isHorizontalForm_def]
  refine ⟨fun x v ⟨i, hi⟩ ↦ ?_, curvatureForm_rightEquivariant A⟩
  obtain ⟨ξ, hξ⟩ := isVerticalTangent_iff_exists_fundamental.mp hi
  rw [show v = ![v 0, v 1] from funext fun j ↦ by fin_cases j <;> rfl]; fin_cases i
  · change v 0 = _ at hξ; rw [hξ]; exact curvatureForm_apply_fundamental A x ξ (v 1)
  · change v 1 = _ at hξ; rw [hξ]
    have hm := ((curvatureForm A).1 x).map_swap
      ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, v 0] (by decide : (0 : Fin 2) ≠ 1)
    rw [show (![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, v 0] ∘
        Equiv.swap (0 : Fin 2) 1) =
        ![v 0, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] from
      funext fun j ↦ by fin_cases j <;> rfl] at hm
    change (curvatureForm A).1 x ![v 0, TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x] =
      -(curvatureForm A).1 x ![TauCeti.rightFundamentalVectorField (IB.prod IG) ξ x, v 0] at hm
    rw [hm, curvatureForm_apply_fundamental, neg_zero]

end ConnectionSpaceAndCurvature


end Papers.arxiv_2502_16151
