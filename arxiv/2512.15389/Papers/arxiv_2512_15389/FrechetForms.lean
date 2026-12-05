module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HodgeSobolev
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2512_15389.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

/-!
# Differential 1-Form Contact Manifolds, Contact-Type Spheres, and Hamiltonian Flows

This module formalizes the differential 1-form examples and contact Hamiltonian dynamics of
Fraser A.K. Sanders, *Contact geometry in infinite dimensions* (`arXiv:2512.15389`) under
standard Lean axioms:

- **Example 4.2**: The weakly contact manifold `(ℝ × Ω¹(M), η)` for a closed orientable
  Riemannian 2-manifold `(M, g)`, equipped with the `L²` inner product topology on `Ω¹(M)`
  (coarser than the `C^∞` Fréchet topology, so continuity and smoothness of `η`, `ω`, `H`,
  `X_H`, charts, and flows in the `L²` norm imply continuity and smoothness in the Fréchet
  topology as well).
- **Example 4.7**: The sphere `H⁻¹(c)` in `(Ω¹(M), ω)` as a level set of contact type,
  orthographic charts for any `c > 0`, pointwise contact splitting `T_α N = ℋ_α ⊕ 𝒱_α`,
  repaired projection onto `ℋ_α`, and a counterexample to the projection formula printed in
  Example 4.7.
- **Section 5.2 & Remark 5.5**: The contact Hamiltonian system `H(z, α) = κ z + (1/2)(α | α)`
  on `ℝ × Ω¹(M)`, its Hamiltonian vector field and global flow, the local 2×2 coordinate matrix
  analysis with conformal specialization and non-conformal counterexample, and the 3D damped
  harmonic oscillator of Remark 5.5.
-/

public section

noncomputable section

open Bundle Matrix Module Polynomial Submodule TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2512_15389

/-! ### Helper: Smooth 1-Forms on Normed Model Spaces -/

private def ofSubsingletonAlt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0 f

private def smoothFormOfContDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (f : V → (V [⋀^Fin k]→L[ℝ] ℝ)) (hf : ContDiff ℝ ∞ f) :
    SmoothForm 𝓘(ℝ, V) V ℝ k := by
  let f' : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ (f x).compContinuousLinearMap (NormedSpace.fromTangentSpace x).toContinuousLinearMap
  refine ⟨f', (mem_smoothBundleForms (I := 𝓘(ℝ, V)) (M := V) (F := ℝ) (k := k) (φ := f')).2 ?_⟩
  rw [isSmoothBundleForm_def]
  intro x
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V [⋀^Fin k]→L[ℝ] ℝ) ∞
    (fun y ↦ ContinuousAlternatingMap.inCoordinates V ℝ
      (E₁ := TangentSpace 𝓘(ℝ, V)) (E₂ := Bundle.Trivial V ℝ) x y x y (f' y)) x
  have hcoord : (fun y : V ↦ ContinuousAlternatingMap.inCoordinates V ℝ
      (E₁ := TangentSpace 𝓘(ℝ, V)) (E₂ := Bundle.Trivial V ℝ) x y x y (f' y)) = f := by
    funext y; ext v
    simp only [f', ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization V ℝ (trivializationAt ℝ (Trivial V ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space]
    rfl
  rw [hcoord]
  exact hf.contMDiff.contMDiffAt

private theorem mextDeriv_smoothFormOfContDiff_pair {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : V → (V [⋀^Fin 1]→L[ℝ] ℝ)) (hf : ContDiff ℝ ∞ f) (x v w : V) :
    mextDeriv (smoothFormOfContDiff f hf).1 x ![v, w] =
      fderiv ℝ (fun y ↦ f y (fun _ ↦ w)) x v - fderiv ℝ (fun y ↦ f y (fun _ ↦ v)) x w := by
  have heq : (smoothFormOfContDiff f hf).1 = f := by funext y; ext u; rfl
  rw [mextDeriv_eq_extDeriv, heq]
  exact extDeriv_apply_pair_of_differentiableAt (hf.differentiable (by simp) x) v w

/-! ### Section 1: 2D Hodge Identities and the Normed 1-Form Space `Ω¹(M)` -/

section SurfaceOneForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Wedge product of smooth 1-forms is skew-symmetric: `α ∧ β = -(β ∧ α)`. -/
theorem wedge_comm_one_one (α β : SmoothForm I M ℝ 1) :
    SmoothForm.wedge α β = -SmoothForm.wedge β α := by
  apply SmoothBundleForm.ext; intro x v
  simpa using SmoothForm.wedge_comm α β x v

private theorem neg_one_smul_smoothForm (α : SmoothForm I M ℝ 1) : (-1 : ℝ) • α = -α := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.smul_toRoughForm, SmoothForm.neg_toRoughForm]
  change (-1 : ℝ) * α.1 x v = -(α.1 x v)
  ring

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Hodge star operator `* : Ω¹(M) → Ω¹(M)` on an oriented Riemannian 2-manifold `(M, g)`. -/
def hodgeStar2 (o : Manifold.Orientation I M (Fin 2)) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 :=
  SmoothForm.hodgeStar o (rfl : 1 + 1 = 2)

theorem hodgeStar2_def (o : Manifold.Orientation I M (Fin 2)) :
    hodgeStar2 o = SmoothForm.hodgeStar o (rfl : 1 + 1 = 2) := (rfl)

/-- In dimension 2, `**α = -α` for every smooth 1-form `α`. -/
@[simp]
theorem hodgeStar2_hodgeStar2 (o : Manifold.Orientation I M (Fin 2)) (α : SmoothForm I M ℝ 1) :
    hodgeStar2 o (hodgeStar2 o α) = -α := by
  have h := SmoothForm.hodgeStar_hodgeStar o (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2) α
  have hpow : (-1 : ℝ) ^ (1 * 1) = (-1 : ℝ) := by norm_num
  rw [hodgeStar2_def, h, hpow, neg_one_smul_smoothForm]

/-- In dimension 2, `∫_M α ∧ (*β) = (α | β)`. -/
theorem integralTopForm_wedge_hodgeStar2 (o : Manifold.Orientation I M (Fin 2))
    (α β : SmoothForm I M ℝ 1) :
    integralTopForm o (SmoothForm.wedge α (hodgeStar2 o β)).1 = hodgeInner o α β := by
  rw [hodgeInner_def]
  have h := SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o (rfl : 1 + 1 = 2) α β
  simpa [hodgeStar2] using congrArg (integralTopForm o) h.symm

/-- In dimension 2, `∫_M (*α) ∧ β = -(α | β)`. -/
theorem integralTopForm_hodgeStar2_wedge (o : Manifold.Orientation I M (Fin 2))
    (α β : SmoothForm I M ℝ 1) :
    integralTopForm o (SmoothForm.wedge (hodgeStar2 o α) β).1 = -hodgeInner o α β := by
  rw [wedge_comm_one_one (hodgeStar2 o α) β, SmoothForm.neg_toRoughForm]
  have hneg : -(SmoothForm.wedge β (hodgeStar2 o α)).1 =
      (-1 : ℝ) • (SmoothForm.wedge β (hodgeStar2 o α)).1 := by simp
  rw [hneg, integralTopForm_smul, integralTopForm_wedge_hodgeStar2, hodgeInner_comm]; ring

/-- In dimension 2, `∫_M α ∧ β = (*α | β)`. -/
theorem integralTopForm_wedge_eq_hodgeInner_hodgeStar2 (o : Manifold.Orientation I M (Fin 2))
    (α β : SmoothForm I M ℝ 1) :
    integralTopForm o (SmoothForm.wedge α β).1 = hodgeInner o (hodgeStar2 o α) β := by
  have h := integralTopForm_hodgeStar2_wedge o (hodgeStar2 o α) β
  rw [hodgeStar2_hodgeStar2, map_neg, LinearMap.neg_apply, SmoothForm.neg_toRoughForm] at h
  have hneg : -(SmoothForm.wedge α β).1 = (-1 : ℝ) • (SmoothForm.wedge α β).1 := by simp
  rw [hneg, integralTopForm_smul] at h; linarith

/-- The 2D Hodge star is skew-adjoint for the `L²` inner product: `(α | *β) = -(*α | β)`. -/
theorem hodgeInner_hodgeStar2_right (o : Manifold.Orientation I M (Fin 2))
    (α β : SmoothForm I M ℝ 1) :
    hodgeInner o α (hodgeStar2 o β) = -hodgeInner o (hodgeStar2 o α) β := by
  rw [← integralTopForm_wedge_hodgeStar2, hodgeStar2_hodgeStar2, map_neg,
    SmoothForm.neg_toRoughForm]
  have hneg : -(SmoothForm.wedge α β).1 = (-1 : ℝ) • (SmoothForm.wedge α β).1 := by simp
  rw [hneg, integralTopForm_smul, integralTopForm_wedge_eq_hodgeInner_hodgeStar2]; ring

/-- The 2D Hodge star is an `L²` isometry: `(*α | *β) = (α | β)`. -/
theorem hodgeInner_hodgeStar2_hodgeStar2 (o : Manifold.Orientation I M (Fin 2))
    (α β : SmoothForm I M ℝ 1) :
    hodgeInner o (hodgeStar2 o α) (hodgeStar2 o β) = hodgeInner o α β := by
  rw [hodgeInner_hodgeStar2_right, hodgeStar2_hodgeStar2]
  have h := hodgeInner_smul_left o (-1 : ℝ) α β
  rw [neg_one_smul_smoothForm] at h; linarith

/-- Every smooth 1-form on an oriented Riemannian 2-manifold is `L²`-orthogonal to `*α`. -/
theorem hodgeInner_hodgeStar2_self (o : Manifold.Orientation I M (Fin 2))
    (α : SmoothForm I M ℝ 1) : hodgeInner o α (hodgeStar2 o α) = 0 := by
  have h1 := hodgeInner_hodgeStar2_right o α α
  have h2 := hodgeInner_comm o α (hodgeStar2 o α)
  linarith

end SurfaceOneForms

section NormedOneFormSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The space `Ω¹(M)` of smooth 1-forms on an oriented closed Riemannian 2-manifold `(M, g)`
equipped with the `L²` inner product `(α | β) = ∫_M ⟨α, β⟩ vol_g`. Because the `L²` topology is
coarser than the `C^∞` Fréchet topology on `Ω¹(M)`, continuity and smoothness established on
`OneFormSpace o` imply continuity and smoothness in the Fréchet topology as well. -/
@[ext]
structure OneFormSpace (o : Manifold.Orientation I M (Fin 2)) where
  /-- The underlying smooth 1-form in `Ω¹(M)`. -/
  toForm : SmoothForm I M ℝ 1

instance instAddCommGroupOneFormSpace (o : Manifold.Orientation I M (Fin 2)) :
    AddCommGroup (OneFormSpace o) where
  add α β := ⟨α.toForm + β.toForm⟩
  add_assoc _ _ _ := OneFormSpace.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := OneFormSpace.ext (zero_add _)
  add_zero _ := OneFormSpace.ext (add_zero _)
  nsmul n α := ⟨n • α.toForm⟩
  nsmul_zero _ := OneFormSpace.ext (zero_nsmul _)
  nsmul_succ n α := OneFormSpace.ext (succ_nsmul α.toForm n)
  neg α := ⟨-α.toForm⟩
  sub α β := ⟨α.toForm - β.toForm⟩
  sub_eq_add_neg _ _ := OneFormSpace.ext (sub_eq_add_neg _ _)
  zsmul n α := ⟨n • α.toForm⟩
  zsmul_zero' _ := OneFormSpace.ext (zero_zsmul _)
  zsmul_succ' n α := OneFormSpace.ext (by
    change (Int.ofNat n.succ) • α.toForm = (Int.ofNat n) • α.toForm + α.toForm
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n α := OneFormSpace.ext (by
    change (Int.negSucc n) • α.toForm = -((Int.ofNat n.succ) • α.toForm)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := OneFormSpace.ext (neg_add_cancel _)
  add_comm _ _ := OneFormSpace.ext (add_comm _ _)

instance instModuleOneFormSpace (o : Manifold.Orientation I M (Fin 2)) :
    Module ℝ (OneFormSpace o) where
  smul r α := ⟨r • α.toForm⟩
  one_smul _ := OneFormSpace.ext (one_smul _ _)
  mul_smul _ _ _ := OneFormSpace.ext (mul_smul _ _ _)
  smul_zero _ := OneFormSpace.ext (smul_zero _)
  smul_add _ _ _ := OneFormSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := OneFormSpace.ext (add_smul _ _ _)
  zero_smul _ := OneFormSpace.ext (zero_smul _ _)

@[simp] theorem OneFormSpace.toForm_zero (o : Manifold.Orientation I M (Fin 2)) :
    (0 : OneFormSpace o).toForm = 0 := (rfl)
@[simp] theorem OneFormSpace.toForm_add (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : (α + β).toForm = α.toForm + β.toForm := (rfl)
@[simp] theorem OneFormSpace.toForm_sub (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : (α - β).toForm = α.toForm - β.toForm := (rfl)
@[simp] theorem OneFormSpace.toForm_neg (o : Manifold.Orientation I M (Fin 2))
    (α : OneFormSpace o) : (-α).toForm = -α.toForm := (rfl)
@[simp] theorem OneFormSpace.toForm_smul (o : Manifold.Orientation I M (Fin 2))
    (r : ℝ) (α : OneFormSpace o) : (r • α).toForm = r • α.toForm := (rfl)

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The positive-definite `L²` inner product core on `OneFormSpace o`. -/
abbrev oneFormSpaceCore (o : Manifold.Orientation I M (Fin 2)) :
    InnerProductSpace.Core ℝ (OneFormSpace o) where
  inner α β := hodgeInner o α.toForm β.toForm
  conj_inner_symm α β := by simp only [conj_trivial]; exact hodgeInner_comm o _ _
  re_inner_nonneg α := by simp only [RCLike.re_to_real]; exact hodgeInner_self_nonneg o _
  definite α hα := OneFormSpace.ext <|
    (hodgeInner_self_eq_zero_iff o (rfl : 1 + 1 = 2) α.toForm).1 hα
  add_left α β γ := hodgeInner_add_left o (rfl : 1 + 1 = 2) α.toForm β.toForm γ.toForm
  smul_left α β r := by simp only [conj_trivial]; exact hodgeInner_smul_left o r α.toForm β.toForm

instance instNormedAddCommGroupOneFormSpace (o : Manifold.Orientation I M (Fin 2)) :
    NormedAddCommGroup (OneFormSpace o) :=
  (oneFormSpaceCore o).toNormedAddCommGroup

instance instInnerProductSpaceOneFormSpace (o : Manifold.Orientation I M (Fin 2)) :
    InnerProductSpace ℝ (OneFormSpace o) :=
  InnerProductSpace.ofCore (oneFormSpaceCore o).toCore

theorem OneFormSpace.inner_eq (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    ⟪α, β⟫_ℝ = hodgeInner o α.toForm β.toForm := (rfl)

/-- The 2D Hodge star as a continuous linear isometry on `OneFormSpace o`. -/
def hodgeStarL (o : Manifold.Orientation I M (Fin 2)) :
    OneFormSpace o →L[ℝ] OneFormSpace o :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun α ↦ ⟨hodgeStar2 o α.toForm⟩
      map_add' := fun α β ↦ OneFormSpace.ext (map_add (hodgeStar2 o) α.toForm β.toForm)
      map_smul' := fun r α ↦ OneFormSpace.ext (map_smul (hodgeStar2 o) r α.toForm)
      norm_map' := fun α ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        exact hodgeInner_hodgeStar2_hodgeStar2 o α.toForm α.toForm }

@[simp] theorem hodgeStarL_toForm (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    (hodgeStarL o α).toForm = hodgeStar2 o α.toForm := (rfl)

@[simp] theorem hodgeStarL_hodgeStarL (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    hodgeStarL o (hodgeStarL o α) = -α :=
  OneFormSpace.ext (hodgeStar2_hodgeStar2 o α.toForm)

theorem inner_hodgeStarL_right (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    ⟪α, hodgeStarL o β⟫_ℝ = -⟪hodgeStarL o α, β⟫_ℝ :=
  hodgeInner_hodgeStar2_right o α.toForm β.toForm

@[simp] theorem inner_hodgeStarL_self (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    ⟪α, hodgeStarL o α⟫_ℝ = 0 :=
  hodgeInner_hodgeStar2_self o α.toForm

@[simp] theorem inner_hodgeStarL_hodgeStarL (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : ⟪hodgeStarL o α, hodgeStarL o β⟫_ℝ = ⟪α, β⟫_ℝ :=
  hodgeInner_hodgeStar2_hodgeStar2 o α.toForm β.toForm

private theorem norm_hodgeStarL (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    ‖hodgeStarL o α‖ = ‖α‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_hodgeStarL_hodgeStarL]

/-- The continuous alternating bilinear form `ω(β, γ) = ∫_M β ∧ γ = (*β | γ)` on `Ω¹(M)`. -/
def omegaBilin (o : Manifold.Orientation I M (Fin 2)) :
    OneFormSpace o →L[ℝ] OneFormSpace o →L[ℝ] ℝ :=
  (innerSL ℝ).comp (hodgeStarL o)

theorem omegaBilin_apply_eq_inner (o : Manifold.Orientation I M (Fin 2)) (β γ : OneFormSpace o) :
    omegaBilin o β γ = ⟪hodgeStarL o β, γ⟫_ℝ := (rfl)

theorem omegaBilin_apply_eq_integral (o : Manifold.Orientation I M (Fin 2)) (β γ : OneFormSpace o) :
    omegaBilin o β γ = integralTopForm o (SmoothForm.wedge β.toForm γ.toForm).1 :=
  (integralTopForm_wedge_eq_hodgeInner_hodgeStar2 o β.toForm γ.toForm).symm

theorem omegaBilin_antisymm (o : Manifold.Orientation I M (Fin 2)) (β γ : OneFormSpace o) :
    omegaBilin o β γ = -omegaBilin o γ β := by
  rw [omegaBilin_apply_eq_inner, omegaBilin_apply_eq_inner, real_inner_comm,
    inner_hodgeStarL_right]

@[simp] theorem omegaBilin_self (o : Manifold.Orientation I M (Fin 2)) (β : OneFormSpace o) :
    omegaBilin o β β = 0 := by linarith [omegaBilin_antisymm o β β]

@[simp] theorem omegaBilin_hodgeStarL_right (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : omegaBilin o α (hodgeStarL o β) = ⟪α, β⟫_ℝ := by
  rw [omegaBilin_apply_eq_inner, inner_hodgeStarL_hodgeStarL]

theorem omegaBilin_neg_hodgeStarL_left (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : omegaBilin o (-hodgeStarL o α) β = ⟪α, β⟫_ℝ := by
  rw [omegaBilin_apply_eq_inner, map_neg, hodgeStarL_hodgeStarL, neg_neg]

/-! ### Section 2: Example 4.2 — Contact Manifold `(ℝ × Ω¹(M), η)` -/

private def ex42_contactFormFun (o : Manifold.Orientation I M (Fin 2)) :
    (ℝ × OneFormSpace o) → ((ℝ × OneFormSpace o) [⋀^Fin 1]→L[ℝ] ℝ) :=
  fun p ↦ ofSubsingletonAlt
    (ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o) +
      ((1 / 2 : ℝ) • omegaBilin o p.2).comp (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o)))

private theorem contDiff_ex42_contactFormFun (o : Manifold.Orientation I M (Fin 2)) :
    ContDiff ℝ ∞ (ex42_contactFormFun o) := by
  let f : OneFormSpace o → ((ℝ × OneFormSpace o) [⋀^Fin 1]→L[ℝ] ℝ) :=
    fun α ↦ ofSubsingletonAlt
      (((1 / 2 : ℝ) • omegaBilin o α).comp (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o)))
  have hf : IsBoundedLinearMap ℝ f :=
    { map_add := fun α₁ α₂ ↦ by
        ext v
        change (1 / 2 : ℝ) * omegaBilin o (α₁ + α₂) (v 0).2 =
          (1 / 2 : ℝ) * omegaBilin o α₁ (v 0).2 + (1 / 2 : ℝ) * omegaBilin o α₂ (v 0).2
        rw [map_add, add_apply]; ring
      map_smul := fun r α ↦ by
        ext v
        change (1 / 2 : ℝ) * omegaBilin o (r • α) (v 0).2 =
          r * ((1 / 2 : ℝ) * omegaBilin o α (v 0).2)
        rw [map_smul, smul_apply, smul_eq_mul]; ring
      bound := ⟨1 / 2, by positivity, fun α ↦
        ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [Fin.prod_univ_one]
          change ‖(1 / 2 : ℝ) * omegaBilin o α (v 0).2‖ ≤ (1 / 2 : ℝ) * ‖α‖ * ‖v 0‖
          rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            omegaBilin_apply_eq_inner]
          calc (1 / 2 : ℝ) * ‖⟪hodgeStarL o α, (v 0).2⟫_ℝ‖
              ≤ (1 / 2 : ℝ) * (‖hodgeStarL o α‖ * ‖(v 0).2‖) := by
                gcongr; exact norm_inner_le_norm _ _
            _ = (1 / 2 : ℝ) * ‖α‖ * ‖(v 0).2‖ := by rw [norm_hodgeStarL, mul_assoc]
            _ ≤ (1 / 2 : ℝ) * ‖α‖ * ‖v 0‖ := by gcongr; exact norm_snd_le (v 0)⟩ }
  have hf_cd : ContDiff ℝ ∞ f := hf.contDiff
  have hfun : ex42_contactFormFun o = fun p ↦
      ofSubsingletonAlt (ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o)) + f p.2 := by
    funext p; ext v; rfl
  rw [hfun]
  exact contDiff_const.add (hf_cd.comp contDiff_snd)

/-- Example 4.2: The smooth contact 1-form `η_{(z, α)}(ζ, β) = ζ + (1/2) ∫_M α ∧ β`
on `ℝ × Ω¹(M)`. -/
def ex42_contactForm (o : Manifold.Orientation I M (Fin 2)) :
    SmoothForm 𝓘(ℝ, ℝ × OneFormSpace o) (ℝ × OneFormSpace o) ℝ 1 :=
  smoothFormOfContDiff (ex42_contactFormFun o) (contDiff_ex42_contactFormFun o)

@[simp]
theorem ex42_contactForm_apply (o : Manifold.Orientation I M (Fin 2))
    (z : ℝ) (α : OneFormSpace o) (ζ : ℝ) (β : OneFormSpace o) :
    (ex42_contactForm o).1 (z, α) ![(ζ, β)] = ζ + (1 / 2 : ℝ) * omegaBilin o α β := (rfl)

/-- Exterior derivative of `η` in Example 4.2:
`dη_{(z, α)}((ζ₁, β), (ζ₂, γ)) = ∫_M β ∧ γ`. -/
theorem ex42_mextDeriv (o : Manifold.Orientation I M (Fin 2))
    (z : ℝ) (α : OneFormSpace o) (ζ₁ ζ₂ : ℝ) (β γ : OneFormSpace o) :
    mextDeriv (ex42_contactForm o).1 (z, α) ![(ζ₁, β), (ζ₂, γ)] = omegaBilin o β γ := by
  rw [ex42_contactForm, mextDeriv_smoothFormOfContDiff_pair]
  have hderiv : ∀ w v : ℝ × OneFormSpace o,
      fderiv ℝ (fun y : ℝ × OneFormSpace o ↦ ex42_contactFormFun o y (fun _ ↦ w)) (z, α) v =
        (1 / 2 : ℝ) * omegaBilin o v.2 w.2 := by
    intro w v
    let F : (ℝ × OneFormSpace o) →L[ℝ] ℝ :=
      ((1 / 2 : ℝ) • ((omegaBilin o).flip w.2)).comp (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o))
    have hEq : (fun y : ℝ × OneFormSpace o ↦ ex42_contactFormFun o y (fun _ ↦ w)) =
        fun y ↦ w.1 + F y := rfl
    rw [hEq, (F.hasFDerivAt.const_add w.1).fderiv]
    rfl
  rw [hderiv (ζ₂, γ) (ζ₁, β), hderiv (ζ₁, β) (ζ₂, γ), omegaBilin_antisymm o γ β]; ring

/-- The Reeb vector field `R = (1, 0) = ∂/∂z` on `ℝ × Ω¹(M)`. -/
def ex42_reeb (o : Manifold.Orientation I M (Fin 2)) :
    (ℝ × OneFormSpace o) → (ℝ × OneFormSpace o) := fun _ ↦ (1, 0)

@[simp] theorem ex42_reeb_eval (o : Manifold.Orientation I M (Fin 2)) (p : ℝ × OneFormSpace o) :
    (ex42_contactForm o).1 p ![ex42_reeb o p] = 1 := by
  rcases p with ⟨z, α⟩; simp [ex42_reeb]

@[simp] theorem ex42_reeb_mextDeriv (o : Manifold.Orientation I M (Fin 2))
    (p v : ℝ × OneFormSpace o) :
    mextDeriv (ex42_contactForm o).1 p ![ex42_reeb o p, v] = 0 := by
  rcases p with ⟨z, α⟩; rcases v with ⟨ζ, β⟩
  rw [ex42_reeb, ex42_mextDeriv, map_zero, zero_apply]

/-- Example 4.2: `(ℝ × Ω¹(M), η)` is a weakly contact manifold with Reeb vector field `(1, 0)`. -/
theorem ex42_isWeaklyContactForm (o : Manifold.Orientation I M (Fin 2)) :
    IsWeaklyContactForm (ex42_contactForm o) where
  degenerate := by
    rw [isPointwiseDegenerate_iff]
    intro p
    refine ⟨ex42_reeb o p, ?_, fun w ↦ ?_⟩
    · change (1, (0 : OneFormSpace o)) ≠ (0, 0); simp
    · erw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      exact ex42_reeb_mextDeriv o p w
  isContactForm := by
    rw [SmoothForm.isContactForm_iff]
    intro ⟨z, α⟩
    refine ⟨⟨((1, 0) : ℝ × OneFormSpace o), by simp⟩, ?_⟩
    intro v hker hnull
    rcases (v : ℝ × OneFormSpace o) with ⟨ζ, β⟩
    have hβ0 : β = 0 := by
      let w : ℝ × OneFormSpace o :=
        (-(1 / 2 : ℝ) * omegaBilin o α (hodgeStarL o β), hodgeStarL o β)
      have hw : (ex42_contactForm o).1 (z, α) ![w] = 0 := by simp [w]
      have h0 := hnull w hw
      rw [ex42_mextDeriv, omegaBilin_hodgeStarL_right] at h0
      exact inner_self_eq_zero.1 h0
    subst hβ0
    simp only [ex42_contactForm_apply, map_zero, mul_zero, add_zero] at hker
    exact Prod.ext hker rfl

/-! ### Section 3: Example 4.7 — Sphere `H⁻¹(c)` in `Ω¹(M)` as a Contact-Type Submanifold -/

private def ex47_omegaAlt (o : Manifold.Orientation I M (Fin 2)) :
    OneFormSpace o [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.mkContinuous
    { toFun := fun v ↦ omegaBilin o (v 0) (v 1)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_add]
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_smul]
      map_eq_zero_of_eq' := fun _ i j hij hne ↦ by
        fin_cases i <;> fin_cases j
        · exact (hne rfl).elim
        · dsimp at hij; rw [hij]; exact omegaBilin_self o _
        · dsimp at hij; rw [← hij]; exact omegaBilin_self o _
        · exact (hne rfl).elim }
    1
    (fun v ↦ by
      rw [Fin.prod_univ_two, one_mul]
      change ‖omegaBilin o (v 0) (v 1)‖ ≤ ‖v 0‖ * ‖v 1‖
      rw [omegaBilin_apply_eq_inner]
      calc ‖⟪hodgeStarL o (v 0), v 1⟫_ℝ‖ ≤ ‖hodgeStarL o (v 0)‖ * ‖v 1‖ :=
            norm_inner_le_norm _ _
        _ = ‖v 0‖ * ‖v 1‖ := by rw [norm_hodgeStarL])

/-- Example 4.7: The constant smooth 2-form `ω(β, γ) = ∫_M β ∧ γ` on `Ω¹(M)`. -/
def ex47_omega (o : Manifold.Orientation I M (Fin 2)) :
    SmoothTwoForm 𝓘(ℝ, OneFormSpace o) (OneFormSpace o) :=
  SmoothForm.const (ex47_omegaAlt o)

@[simp]
theorem ex47_omega_eval₂ (o : Manifold.Orientation I M (Fin 2)) (α β γ : OneFormSpace o) :
    (ex47_omega o).eval₂ α β γ = omegaBilin o β γ := by
  erw [SmoothBundleForm.eval₂_apply, SmoothForm.const_apply]; rfl

/-- Example 4.7: `ω(β, γ) = ∫_M β ∧ γ` is a weakly symplectic form on `Ω¹(M)`. -/
theorem ex47_omega_isSymplectic (o : Manifold.Orientation I M (Fin 2)) :
    (ex47_omega o).IsSymplectic where
  isClosed := SmoothForm.isClosed_const (ex47_omegaAlt o)
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro α β hβ
    let β' : OneFormSpace o := β
    have h0 : (ex47_omega o).eval₂ α β' (hodgeStarL o β') = 0 :=
      hβ (hodgeStarL o β')
    rw [ex47_omega_eval₂, omegaBilin_hodgeStarL_right] at h0
    exact inner_self_eq_zero.1 h0

/-- Example 4.7: The quadratic Hamiltonian `H(α) = (1/2)(α | α)` on `Ω¹(M)`. -/
def ex47_H (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) : ℝ :=
  (1 / 2 : ℝ) * ⟪α, α⟫_ℝ

theorem ex47_H_eq_neg_half_integral (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    ex47_H o α = -(1 / 2 : ℝ) *
      integralTopForm o (SmoothForm.wedge (hodgeStar2 o α.toForm) α.toForm).1 := by
  rw [ex47_H, integralTopForm_hodgeStar2_wedge, OneFormSpace.inner_eq]; ring

theorem hasFDerivAt_ex47_H (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    HasFDerivAt (ex47_H o) (innerSL ℝ α) α := by
  have h0 := ((hasFDerivAt_id α).inner ℝ (hasFDerivAt_id α)).const_mul (1 / 2 : ℝ)
  have hfun : (fun y : OneFormSpace o ↦ (1 / 2 : ℝ) * ⟪id y, id y⟫_ℝ) = ex47_H o := rfl
  rw [hfun] at h0
  refine h0.congr_fderiv ?_
  ext β
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq, smul_eq_mul,
    real_inner_comm β α]
  ring

theorem fderiv_ex47_H (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    fderiv ℝ (ex47_H o) α β = ⟪α, β⟫_ℝ := by
  rw [(hasFDerivAt_ex47_H o α).fderiv, innerSL_apply_apply]

/-- Example 4.7: The Hamiltonian vector field `X_H(α) = -*α` of `H(α) = (1/2)(α | α)`. -/
def ex47_XH (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) : OneFormSpace o :=
  -hodgeStarL o α

theorem ex47_omega_XH (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    (ex47_omega o).eval₂ α (ex47_XH o α) β = fderiv ℝ (ex47_H o) α β := by
  rw [ex47_omega_eval₂, ex47_XH, omegaBilin_neg_hodgeStarL_left, fderiv_ex47_H]

/-- Example 4.7: The radial vector field `Y(α) = α` on `Ω¹(M)`. -/
def ex47_Y (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) : OneFormSpace o := α

private def ex47_iotaYFun (o : Manifold.Orientation I M (Fin 2)) :
    OneFormSpace o → (OneFormSpace o [⋀^Fin 1]→L[ℝ] ℝ) :=
  fun α ↦ ofSubsingletonAlt (omegaBilin o α)

private theorem contDiff_ex47_iotaYFun (o : Manifold.Orientation I M (Fin 2)) :
    ContDiff ℝ ∞ (ex47_iotaYFun o) := by
  have hf : IsBoundedLinearMap ℝ (ex47_iotaYFun o) :=
    { map_add := fun α₁ α₂ ↦ by
        ext v
        change omegaBilin o (α₁ + α₂) (v 0) = omegaBilin o α₁ (v 0) + omegaBilin o α₂ (v 0)
        rw [map_add, add_apply]
      map_smul := fun r α ↦ by
        ext v; change omegaBilin o (r • α) (v 0) = r * omegaBilin o α (v 0)
        rw [map_smul, smul_apply, smul_eq_mul]
      bound := ⟨1, one_pos, fun α ↦
        ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          rw [one_mul, Fin.prod_univ_one]
          change ‖omegaBilin o α (v 0)‖ ≤ ‖α‖ * ‖v 0‖
          rw [omegaBilin_apply_eq_inner]
          calc ‖⟪hodgeStarL o α, v 0⟫_ℝ‖ ≤ ‖hodgeStarL o α‖ * ‖v 0‖ := norm_inner_le_norm _ _
            _ = ‖α‖ * ‖v 0‖ := by rw [norm_hodgeStarL]⟩ }
  exact hf.contDiff

/-- The contracted 1-form `(ι_Y ω)_α(β) = ∫_M α ∧ β` of Example 4.7. -/
def ex47_iotaY (o : Manifold.Orientation I M (Fin 2)) :
    SmoothForm 𝓘(ℝ, OneFormSpace o) (OneFormSpace o) ℝ 1 :=
  smoothFormOfContDiff (ex47_iotaYFun o) (contDiff_ex47_iotaYFun o)

@[simp] theorem ex47_iotaY_apply (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    (ex47_iotaY o).1 α ![β] = omegaBilin o α β := (rfl)

/-- For `Y(α) = α`, `d(ι_Y ω) = 2 ω` (still satisfying `d(ι_Y ω) = f ω` with nowhere-zero `f ≡ 2`,
fixing the missing factor of `2` in Example 4.7). -/
theorem ex47_mextDeriv_iotaY (o : Manifold.Orientation I M (Fin 2))
    (α β γ : OneFormSpace o) :
    mextDeriv (ex47_iotaY o).1 α ![β, γ] = 2 * (ex47_omega o).eval₂ α β γ := by
  rw [ex47_iotaY, mextDeriv_smoothFormOfContDiff_pair]
  have hfd : ∀ w v : OneFormSpace o,
      fderiv ℝ (fun y : OneFormSpace o ↦ ex47_iotaYFun o y (fun _ ↦ w)) α v = omegaBilin o v w := by
    intro w v
    change fderiv ℝ ((omegaBilin o).flip w) α v = omegaBilin o v w
    rw [ContinuousLinearMap.fderiv]; rfl
  rw [hfd γ β, hfd β γ, ex47_omega_eval₂, omegaBilin_antisymm o γ β]; ring

/-- Transversality of `Y(α) = α`: `dH_α(Y_α) = 2 H(α)` (nonzero on every `H⁻¹(c)` with `c > 0`,
equal to `1` on `H⁻¹(1/2)` and `2` on `H⁻¹(1)`). -/
theorem ex47_dH_Y (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    fderiv ℝ (ex47_H o) α (ex47_Y o α) = 2 * ex47_H o α := by
  rw [fderiv_ex47_H, ex47_Y, ex47_H]; ring

/-! #### Orthographic Charts on `H⁻¹(c)` (`c > 0`) -/

/-- Domain `{ β ∈ ⟨α₀⟩⊥ | (β | β) < 2c }` of the orthographic chart at `α₀ ∈ H⁻¹(c)`. -/
def orthoDomain (o : Manifold.Orientation I M (Fin 2)) (α₀ : OneFormSpace o) (c : ℝ) :
    Set (OneFormSpace o) :=
  { β | ⟪β, α₀⟫_ℝ = 0 ∧ ⟪β, β⟫_ℝ < 2 * c }

/-- Target hemisphere `{ α ∈ H⁻¹(c) | (α | α₀) > 0 }` in `H⁻¹(c)`. -/
def orthoTarget (o : Manifold.Orientation I M (Fin 2)) (α₀ : OneFormSpace o) (c : ℝ) :
    Set (OneFormSpace o) :=
  { α | ex47_H o α = c ∧ 0 < ⟪α, α₀⟫_ℝ }

/-- Generalized orthographic chart `β ↦ β + √(1 - (β | β)/(2c)) • α₀` into `H⁻¹(c)`. -/
def orthoChart (o : Manifold.Orientation I M (Fin 2)) (α₀ : OneFormSpace o) (c : ℝ)
    (β : OneFormSpace o) : OneFormSpace o :=
  β + Real.sqrt (1 - ⟪β, β⟫_ℝ / (2 * c)) • α₀

/-- Inverse of the orthographic chart: `α ↦ α - ((α | α₀)/(2c)) • α₀`. -/
def orthoChartInv (o : Manifold.Orientation I M (Fin 2)) (α₀ : OneFormSpace o) (c : ℝ)
    (α : OneFormSpace o) : OneFormSpace o :=
  α - (⟪α, α₀⟫_ℝ / (2 * c)) • α₀

private theorem inner_orthoChartInv_self (o : Manifold.Orientation I M (Fin 2))
    {α₀ α : OneFormSpace o} {c : ℝ} (hc : 0 < c) (hα₀ : ex47_H o α₀ = c) (hα : ex47_H o α = c) :
    ⟪orthoChartInv o α₀ c α, orthoChartInv o α₀ c α⟫_ℝ = 2 * c - ⟪α, α₀⟫_ℝ ^ 2 / (2 * c) := by
  have hnorm₀ : ⟪α₀, α₀⟫_ℝ = 2 * c := by rw [ex47_H] at hα₀; linarith
  have hnorm : ⟪α, α⟫_ℝ = 2 * c := by rw [ex47_H] at hα; linarith
  have h2c : (2 * c : ℝ) ≠ 0 := by linarith
  have hcomm : ⟪α₀, α⟫_ℝ = ⟪α, α₀⟫_ℝ := real_inner_comm α α₀
  simp only [orthoChartInv, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hnorm, hnorm₀, hcomm]
  field_simp [h2c]; ring

theorem orthoChart_mem_target (o : Manifold.Orientation I M (Fin 2))
    {α₀ : OneFormSpace o} {c : ℝ} (hc : 0 < c) (hα₀ : ex47_H o α₀ = c)
    {β : OneFormSpace o} (hβ : β ∈ orthoDomain o α₀ c) :
    orthoChart o α₀ c β ∈ orthoTarget o α₀ c := by
  have hnorm₀ : ⟪α₀, α₀⟫_ℝ = 2 * c := by rw [ex47_H] at hα₀; linarith
  have h2c : (2 * c : ℝ) ≠ 0 := by linarith
  have hrad : 0 < 1 - ⟪β, β⟫_ℝ / (2 * c) := by
    linarith [(div_lt_one (by linarith)).2 hβ.2]
  have hcomm : ⟪α₀, β⟫_ℝ = 0 := by rw [real_inner_comm]; exact hβ.1
  refine ⟨?_, ?_⟩
  · simp only [ex47_H, orthoChart, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hβ.1, hcomm, hnorm₀, mul_zero, add_zero, zero_add]
    have hmul : Real.sqrt (1 - ⟪β, β⟫_ℝ / (2 * c)) *
        (Real.sqrt (1 - ⟪β, β⟫_ℝ / (2 * c)) * (2 * c)) =
        Real.sqrt (1 - ⟪β, β⟫_ℝ / (2 * c)) ^ 2 * (2 * c) := by ring
    rw [hmul, Real.sq_sqrt hrad.le]; field_simp [h2c]; ring
  · simp only [orthoChart, inner_add_left, inner_smul_left, conj_trivial, hβ.1, zero_add, hnorm₀]
    exact mul_pos (Real.sqrt_pos.2 hrad) (by linarith)

theorem orthoChartInv_mem_domain (o : Manifold.Orientation I M (Fin 2))
    {α₀ : OneFormSpace o} {c : ℝ} (hc : 0 < c) (hα₀ : ex47_H o α₀ = c)
    {α : OneFormSpace o} (hα : α ∈ orthoTarget o α₀ c) :
    orthoChartInv o α₀ c α ∈ orthoDomain o α₀ c := by
  have hnorm₀ : ⟪α₀, α₀⟫_ℝ = 2 * c := by rw [ex47_H] at hα₀; linarith
  have h2c : (2 * c : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [orthoChartInv, inner_sub_left, inner_smul_left, conj_trivial, hnorm₀]
    field_simp [h2c]; ring
  · rw [inner_orthoChartInv_self o hc hα₀ hα.1]
    linarith [div_pos (sq_pos_of_pos hα.2) (by linarith : (0 : ℝ) < 2 * c)]

theorem orthoChartInv_orthoChart (o : Manifold.Orientation I M (Fin 2))
    {α₀ : OneFormSpace o} {c : ℝ} (hc : 0 < c) (hα₀ : ex47_H o α₀ = c)
    {β : OneFormSpace o} (hβ : β ∈ orthoDomain o α₀ c) :
    orthoChartInv o α₀ c (orthoChart o α₀ c β) = β := by
  have hnorm₀ : ⟪α₀, α₀⟫_ℝ = 2 * c := by rw [ex47_H] at hα₀; linarith
  have h2c : (2 * c : ℝ) ≠ 0 := by linarith
  simp only [orthoChartInv, orthoChart, inner_add_left, inner_smul_left, conj_trivial, hβ.1,
    zero_add, hnorm₀, mul_div_cancel_right₀ _ h2c, add_sub_cancel_right]

theorem orthoChart_orthoChartInv (o : Manifold.Orientation I M (Fin 2))
    {α₀ : OneFormSpace o} {c : ℝ} (hc : 0 < c) (hα₀ : ex47_H o α₀ = c)
    {α : OneFormSpace o} (hα : α ∈ orthoTarget o α₀ c) :
    orthoChart o α₀ c (orthoChartInv o α₀ c α) = α := by
  have h2c : (2 * c : ℝ) ≠ 0 := by linarith
  rw [orthoChart, inner_orthoChartInv_self o hc hα₀ hα.1]
  have hrad : 1 - (2 * c - ⟪α, α₀⟫_ℝ ^ 2 / (2 * c)) / (2 * c) = (⟪α, α₀⟫_ℝ / (2 * c)) ^ 2 := by
    field_simp [h2c]; ring
  rw [hrad, Real.sqrt_sq (div_nonneg hα.2.le (by linarith)), orthoChartInv, sub_add_cancel]

/-- Smoothness of the orthographic chart on `{ β | (β | β) < 2c }`. -/
theorem contDiffOn_orthoChart (o : Manifold.Orientation I M (Fin 2))
    (α₀ : OneFormSpace o) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ∞ (orthoChart o α₀ c) { β | ⟪β, β⟫_ℝ < 2 * c } := by
  intro β hβ
  have hrad_pos : 0 < 1 - ⟪β, β⟫_ℝ / (2 * c) := by
    linarith [(div_lt_one (by linarith : (0 : ℝ) < 2 * c)).2 hβ]
  have harg : ContDiffAt ℝ ∞ (fun x : OneFormSpace o ↦ 1 - ⟪x, x⟫_ℝ / (2 * c)) β :=
    contDiffAt_const.sub ((contDiff_id.inner ℝ contDiff_id).contDiffAt.div_const (2 * c))
  exact (contDiffAt_id.add
    (((Real.contDiffAt_sqrt hrad_pos.ne').comp β harg).smul contDiffAt_const)).contDiffWithinAt

/-- Smoothness of the inverse orthographic chart on all of `Ω¹(M)`. -/
theorem contDiff_orthoChartInv (o : Manifold.Orientation I M (Fin 2))
    (α₀ : OneFormSpace o) (c : ℝ) :
    ContDiff ℝ ∞ (orthoChartInv o α₀ c) :=
  contDiff_id.sub
    ((((innerSL ℝ (E := OneFormSpace o)).flip α₀).contDiff.div_const (2 * c)).smul contDiff_const)

/-! #### Pointwise Contact Splitting, Repaired Projection, and Counterexample (Erratum #1) -/

/-- Tangent space `T_α N = ker dH_α = ⟨α⟩⊥` of `N = H⁻¹(c)`. -/
def ex47_tangentSpace (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    Submodule ℝ (OneFormSpace o) :=
  LinearMap.ker (innerSL ℝ α).toLinearMap

@[simp] theorem mem_ex47_tangentSpace (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : β ∈ ex47_tangentSpace o α ↔ ⟪α, β⟫_ℝ = 0 := by
  simp [ex47_tangentSpace]

/-- Horizontal space `ℋ_α = ⟨α⟩⊥ ∩ ⟨*α⟩⊥` of `η_α(β) = ∫_M α ∧ β`. -/
def ex47_hor (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    Submodule ℝ (OneFormSpace o) :=
  ex47_tangentSpace o α ⊓ LinearMap.ker (omegaBilin o α).toLinearMap

@[simp] theorem mem_ex47_hor (o : Manifold.Orientation I M (Fin 2))
    (α β : OneFormSpace o) : β ∈ ex47_hor o α ↔ ⟪α, β⟫_ℝ = 0 ∧ omegaBilin o α β = 0 := by
  simp [ex47_hor]

/-- Vertical space `𝒱_α = ℝ ∙ (*α)` of `N = H⁻¹(c)` at `α`. -/
def ex47_ver (o : Manifold.Orientation I M (Fin 2)) (α : OneFormSpace o) :
    Submodule ℝ (OneFormSpace o) :=
  Submodule.span ℝ {hodgeStarL o α}

theorem ex47_hodgeStarL_mem_tangentSpace (o : Manifold.Orientation I M (Fin 2))
    (α : OneFormSpace o) : hodgeStarL o α ∈ ex47_tangentSpace o α := by
  rw [mem_ex47_tangentSpace]; exact inner_hodgeStarL_self o α

/-- Repaired projection `π_rep(β) = β - ((∫_M α ∧ β) / (α | α)) • (*α)` mapping `T_α N`
onto `ℋ_α = ⟨α⟩⊥ ∩ ⟨*α⟩⊥` with kernel `𝒱_α = ⟨*α⟩`. -/
def ex47_proj (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    OneFormSpace o :=
  β - (omegaBilin o α β / ⟪α, α⟫_ℝ) • hodgeStarL o α

theorem ex47_proj_mem_hor (o : Manifold.Orientation I M (Fin 2))
    {α : OneFormSpace o} (hα : α ≠ 0) {β : OneFormSpace o} (hβ : β ∈ ex47_tangentSpace o α) :
    ex47_proj o α β ∈ ex47_hor o α := by
  have hnorm : ⟪α, α⟫_ℝ ≠ 0 := fun h ↦ hα (inner_self_eq_zero.1 h)
  rw [mem_ex47_tangentSpace] at hβ
  rw [mem_ex47_hor]
  refine ⟨?_, ?_⟩
  · rw [ex47_proj, inner_sub_right, inner_smul_right, hβ, inner_hodgeStarL_self]; ring
  · rw [ex47_proj, map_sub, map_smul, smul_eq_mul, omegaBilin_hodgeStarL_right]
    field_simp [hnorm]; ring

theorem ex47_proj_eq_self_of_mem_hor (o : Manifold.Orientation I M (Fin 2))
    {α β : OneFormSpace o} (hβ : β ∈ ex47_hor o α) : ex47_proj o α β = β := by
  rw [mem_ex47_hor] at hβ
  rw [ex47_proj, hβ.2, zero_div, zero_smul, sub_zero]

theorem ex47_proj_eq_zero_iff (o : Manifold.Orientation I M (Fin 2))
    {α : OneFormSpace o} (hα : α ≠ 0) (β : OneFormSpace o) :
    ex47_proj o α β = 0 ↔ β ∈ ex47_ver o α := by
  have hnorm : ⟪α, α⟫_ℝ ≠ 0 := fun h ↦ hα (inner_self_eq_zero.1 h)
  rw [ex47_ver, Submodule.mem_span_singleton]
  constructor
  · intro h; exact ⟨omegaBilin o α β / ⟪α, α⟫_ℝ, (sub_eq_zero.1 h).symm⟩
  · rintro ⟨r, rfl⟩
    rw [ex47_proj, map_smul, smul_eq_mul, omegaBilin_hodgeStarL_right,
      mul_div_cancel_right₀ _ hnorm, sub_self]

/-- Pointwise contact splitting on `T_α N`: `ℋ_α ∩ 𝒱_α = {0}` and `ℋ_α + 𝒱_α = T_α N`. -/
theorem ex47_contact_splitting (o : Manifold.Orientation I M (Fin 2))
    {α : OneFormSpace o} (hα : α ≠ 0) :
    ex47_hor o α ⊓ ex47_ver o α = ⊥ ∧ ex47_hor o α ⊔ ex47_ver o α = ex47_tangentSpace o α := by
  have hnorm : ⟪α, α⟫_ℝ ≠ 0 := fun h ↦ hα (inner_self_eq_zero.1 h)
  constructor
  · rw [Submodule.eq_bot_iff]
    intro β ⟨hhor, hver⟩
    have hhor' : β ∈ ex47_hor o α := hhor
    have hver' : β ∈ ex47_ver o α := hver
    rw [mem_ex47_hor] at hhor'
    rw [ex47_ver, Submodule.mem_span_singleton] at hver'
    rcases hver' with ⟨r, rfl⟩
    have h0 := hhor'.2
    rw [map_smul, smul_eq_mul, omegaBilin_hodgeStarL_right] at h0
    simp [(mul_eq_zero.1 h0).resolve_right hnorm]
  · refine le_antisymm (sup_le inf_le_left ?_) (fun β hβ ↦ ?_)
    · rw [ex47_ver, Submodule.span_singleton_le_iff_mem]
      exact ex47_hodgeStarL_mem_tangentSpace o α
    · rw [show β = ex47_proj o α β + (omegaBilin o α β / ⟪α, α⟫_ℝ) • hodgeStarL o α by
        rw [ex47_proj, sub_add_cancel]]
      exact Submodule.add_mem_sup (ex47_proj_mem_hor o hα hβ)
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- Weak non-degeneracy of `ω` restricted to the horizontal space `ℋ_α`. -/
theorem ex47_omega_weaklyNondegenerate_hor (o : Manifold.Orientation I M (Fin 2))
    (α : OneFormSpace o) :
    ∀ β ∈ ex47_hor o α, (∀ γ ∈ ex47_hor o α, omegaBilin o β γ = 0) → β = 0 := by
  intro β hβ hnull
  rw [mem_ex47_hor] at hβ
  have hstar : hodgeStarL o β ∈ ex47_hor o α := by
    rw [mem_ex47_hor]
    refine ⟨?_, ?_⟩
    · rw [inner_hodgeStarL_right, ← omegaBilin_apply_eq_inner, hβ.2, neg_zero]
    · rw [omegaBilin_hodgeStarL_right, hβ.1]
  have h0 := hnull (hodgeStarL o β) hstar
  rw [omegaBilin_hodgeStarL_right] at h0
  exact inner_self_eq_zero.1 h0

/-- The projection formula printed in Example 4.7 of `arXiv:2512.15389`:
`π_paper(β) = β - (∫_M (*α) ∧ β) • α`. -/
def ex47_paperProj (o : Manifold.Orientation I M (Fin 2)) (α β : OneFormSpace o) :
    OneFormSpace o :=
  β - integralTopForm o (SmoothForm.wedge (hodgeStar2 o α.toForm) β.toForm).1 • α

/-- Counterexample (Erratum #1): On `T_α N = ⟨α⟩⊥`, `π_paper` equals the identity map;
in particular for any `α ≠ 0`, `π_paper(α, *α) = *α ≠ 0` and `*α ∉ ℋ_α`. -/
theorem ex47_paper_proj_counterexample (o : Manifold.Orientation I M (Fin 2))
    {α : OneFormSpace o} (hα : α ≠ 0) :
    (∀ β ∈ ex47_tangentSpace o α, ex47_paperProj o α β = β) ∧
      hodgeStarL o α ∈ ex47_tangentSpace o α ∧
      ex47_paperProj o α (hodgeStarL o α) = hodgeStarL o α ∧
      hodgeStarL o α ≠ 0 ∧
      hodgeStarL o α ∉ ex47_hor o α := by
  have h_id : ∀ β ∈ ex47_tangentSpace o α, ex47_paperProj o α β = β := by
    intro β hβ
    rw [mem_ex47_tangentSpace] at hβ
    rw [ex47_paperProj, integralTopForm_hodgeStar2_wedge, ← OneFormSpace.inner_eq, hβ,
      neg_zero, zero_smul, sub_zero]
  have hmem := ex47_hodgeStarL_mem_tangentSpace o α
  have hne : hodgeStarL o α ≠ 0 := fun h0 ↦ hα <| by
    have hsq := congrArg (hodgeStarL o) h0
    rwa [hodgeStarL_hodgeStarL, map_zero, neg_eq_zero] at hsq
  have hnot : hodgeStarL o α ∉ ex47_hor o α := fun hhor ↦ by
    rw [mem_ex47_hor, omegaBilin_hodgeStarL_right] at hhor
    exact hα (inner_self_eq_zero.1 hhor.2)
  exact ⟨h_id, hmem, h_id _ hmem, hne, hnot⟩

theorem ex47_paper_proj_counterexample_unit (o : Manifold.Orientation I M (Fin 2))
    {α : OneFormSpace o} (hH : ex47_H o α = 1) :
    (∀ β ∈ ex47_tangentSpace o α, ex47_paperProj o α β = β) ∧
      ex47_paperProj o α (hodgeStarL o α) = hodgeStarL o α ∧
      hodgeStarL o α ≠ 0 ∧ hodgeStarL o α ∉ ex47_hor o α := by
  have hα : α ≠ 0 := by rintro rfl; simp [ex47_H] at hH
  obtain ⟨h1, _, h3, h4, h5⟩ := ex47_paper_proj_counterexample o hα
  exact ⟨h1, h3, h4, h5⟩

/-! ### Section 4: Section 5.2 — Contact Hamiltonian System on `ℝ × Ω¹(M)` -/

/-- Section 5.2: The contact Hamiltonian `H(z, α) = κ z + (1/2)(α | α)` on `ℝ × Ω¹(M)`. -/
def sec52_H (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ) (p : ℝ × OneFormSpace o) : ℝ :=
  κ * p.1 + (1 / 2 : ℝ) * ⟪p.2, p.2⟫_ℝ

/-- Section 5.2: The contact Hamiltonian vector field
`X_H(z, α) = (-κ z, -*α - (κ/2) α)` on `ℝ × Ω¹(M)`. -/
def sec52_XH (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p : ℝ × OneFormSpace o) : ℝ × OneFormSpace o :=
  (-κ * p.1, -hodgeStarL o p.2 - (κ / 2) • p.2)

/-- Section 5.2: `η(X_H) = -H`. -/
theorem sec52_eta_XH (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p : ℝ × OneFormSpace o) :
    (ex42_contactForm o).1 p ![sec52_XH o κ p] = -sec52_H o κ p := by
  rcases p with ⟨z, α⟩
  simp only [sec52_XH, sec52_H, ex42_contactForm_apply, map_sub, map_neg, map_smul,
    omegaBilin_hodgeStarL_right, omegaBilin_self, smul_eq_mul, mul_zero, sub_zero]
  ring

theorem hasFDerivAt_sec52_H (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p : ℝ × OneFormSpace o) :
    HasFDerivAt (sec52_H o κ)
      (κ • ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o) +
        (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o))) p :=
  ((ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o)).hasFDerivAt.const_mul κ).add
    ((hasFDerivAt_ex47_H o p.2).comp p (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o)).hasFDerivAt)

theorem fderiv_sec52_H (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p v : ℝ × OneFormSpace o) : fderiv ℝ (sec52_H o κ) p v = κ * v.1 + ⟪p.2, v.2⟫_ℝ := by
  rw [(hasFDerivAt_sec52_H o κ p).fderiv]; simp

/-- Section 5.2: `R(H) = dH(∂/∂z) = κ`. -/
theorem sec52_reeb_H (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p : ℝ × OneFormSpace o) : fderiv ℝ (sec52_H o κ) p (ex42_reeb o p) = κ := by
  rw [fderiv_sec52_H]; simp [ex42_reeb]

/-- Section 5.2: `X_H` satisfies `♭(X_H) = dH - (R(H) + H) η` (Theorem 5.3). -/
theorem sec52_contactFlat_XH (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p v : ℝ × OneFormSpace o) :
    (ex42_contactForm o).contactFlat p (sec52_XH o κ p) v =
      fderiv ℝ (sec52_H o κ) p v -
        (fderiv ℝ (sec52_H o κ) p (ex42_reeb o p) + sec52_H o κ p) *
          (ex42_contactForm o).1 p ![v] := by
  rcases p with ⟨z, α⟩; rcases v with ⟨θ, γ⟩
  have hflat : (ex42_contactForm o).contactFlat (z, α) (sec52_XH o κ (z, α)) (θ, γ) =
      mextDeriv (ex42_contactForm o).1 (z, α) ![sec52_XH o κ (z, α), (θ, γ)] +
        (ex42_contactForm o).1 (z, α) ![sec52_XH o κ (z, α)] *
          (ex42_contactForm o).1 (z, α) ![(θ, γ)] :=
    SmoothForm.contactFlat_apply (ex42_contactForm o) (z, α) (sec52_XH o κ (z, α)) (θ, γ)
  rw [hflat, sec52_eta_XH, sec52_reeb_H, fderiv_sec52_H]
  simp only [sec52_XH, ex42_mextDeriv, ex42_contactForm_apply, map_sub, map_neg, map_smul,
    sub_apply, neg_apply, smul_apply, smul_eq_mul]
  have hneg : -omegaBilin o (hodgeStarL o α) γ = ⟪α, γ⟫_ℝ := by
    have h := omegaBilin_neg_hodgeStarL_left o α γ
    rwa [map_neg, neg_apply] at h
  linarith

/-- Section 5.2: `ℒ_{X_H} η = -κ η`. -/
theorem sec52_mlieDerivForm_XH (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ) :
    mlieDerivForm (I := 𝓘(ℝ, ℝ × OneFormSpace o)) (sec52_XH o κ) (ex42_contactForm o).1 =
      (-κ) • (ex42_contactForm o).1 := by
  let XCLM : (ℝ × OneFormSpace o) →L[ℝ] (ℝ × OneFormSpace o) :=
    ((-κ) • ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o)).prod
      ((-hodgeStarL o - (κ / 2) • ContinuousLinearMap.id ℝ (OneFormSpace o)).comp
        (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o)))
  have hXeq : sec52_XH o κ = XCLM := by
    funext ⟨z, α⟩; ext <;> simp [sec52_XH, XCLM, sub_eq_add_neg]
  have hXdiff : MDifferentiable 𝓘(ℝ, ℝ × OneFormSpace o) 𝓘(ℝ, ℝ × OneFormSpace o).tangent
      (fun y ↦ (TotalSpace.mk' (ℝ × OneFormSpace o) y (sec52_XH o κ y) :
        TangentBundle 𝓘(ℝ, ℝ × OneFormSpace o) (ℝ × OneFormSpace o))) := by
    rw [hXeq]
    intro x
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
      (V := fun y ↦ XCLM y)).2 XCLM.contDiff.contDiffAt).mdifferentiableAt one_ne_zero
  rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hXdiff]
  funext ⟨z, α⟩; ext v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  rcases (v 0 : ℝ × OneFormSpace o) with ⟨θ, γ⟩
  have hint : RoughForm.interior (sec52_XH o κ) (ex42_contactForm o).1 =
      RoughForm.ofFunction 𝓘(ℝ, ℝ × OneFormSpace o) (fun q ↦ -sec52_H o κ q) := by
    funext q; ext u
    rw [show u = ![] from Subsingleton.elim _ _, RoughForm.ofFunction_apply]
    erw [RoughForm.interior_apply]
    exact sec52_eta_XH o κ q
  change RoughForm.interior (sec52_XH o κ) (mextDeriv (ex42_contactForm o).1) (z, α) ![(θ, γ)] +
      mextDeriv (RoughForm.interior (sec52_XH o κ) (ex42_contactForm o).1) (z, α) ![(θ, γ)] =
    (-κ) * (ex42_contactForm o).1 (z, α) ![(θ, γ)]
  rw [hint]
  erw [RoughForm.interior_apply, mextDeriv_ofFunction_apply]
  have hmf : mfderiv 𝓘(ℝ, ℝ × OneFormSpace o) 𝓘(ℝ, ℝ) (fun q ↦ -sec52_H o κ q) (z, α) (θ, γ) =
      -fderiv ℝ (sec52_H o κ) (z, α) (θ, γ) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q ↦ -sec52_H o κ q) (z, α) (θ, γ) =
      -fderiv ℝ (sec52_H o κ) (z, α) (θ, γ)
    have hneg : HasFDerivAt (fun q ↦ -sec52_H o κ q)
        (-(κ • ContinuousLinearMap.fst ℝ ℝ (OneFormSpace o) +
          (innerSL ℝ α).comp (ContinuousLinearMap.snd ℝ ℝ (OneFormSpace o)))) (z, α) :=
      (hasFDerivAt_sec52_H o κ (z, α)).neg
    rw [hneg.fderiv, (hasFDerivAt_sec52_H o κ (z, α)).fderiv]; rfl
  rw [hmf, fderiv_sec52_H]
  change mextDeriv (ex42_contactForm o).1 (z, α) ![sec52_XH o κ (z, α), (θ, γ)] +
      -(κ * θ + ⟪α, γ⟫_ℝ) = (-κ) * (θ + (1 / 2 : ℝ) * omegaBilin o α γ)
  rw [sec52_XH, ex42_mextDeriv, map_sub, map_neg, map_smul, sub_apply,
    neg_apply, smul_apply, smul_eq_mul]
  have hneg : -omegaBilin o (hodgeStarL o α) γ = ⟪α, γ⟫_ℝ := by
    have h := omegaBilin_neg_hodgeStarL_left o α γ
    rwa [map_neg, neg_apply] at h
  linarith

/-! #### Global Contact Hamiltonian Flow on `ℝ × Ω¹(M)` -/

/-- The `z`-component `z(t) = z₀ e^{-κ t}` of the global contact Hamiltonian flow. -/
def sec52_flowZ (κ z₀ t : ℝ) : ℝ := z₀ * Real.exp (-κ * t)

/-- The 1-form component `α(t) = e^{-κ t / 2} (cos t • α₀ - sin t • *α₀)` of the global flow. -/
def sec52_flowAlpha (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (α₀ : OneFormSpace o) (t : ℝ) : OneFormSpace o :=
  Real.exp (-κ * t / 2) • (Real.cos t • α₀ - Real.sin t • hodgeStarL o α₀)

/-- The global flow `Φ_t(z₀, α₀) = (z(t), α(t))` of `X_H` on `ℝ × Ω¹(M)`. -/
def sec52_flow (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p₀ : ℝ × OneFormSpace o) (t : ℝ) : ℝ × OneFormSpace o :=
  (sec52_flowZ κ p₀.1 t, sec52_flowAlpha o κ p₀.2 t)

@[simp] theorem sec52_flow_zero (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p₀ : ℝ × OneFormSpace o) : sec52_flow o κ p₀ 0 = p₀ := by
  rcases p₀ with ⟨z₀, α₀⟩; simp [sec52_flow, sec52_flowZ, sec52_flowAlpha]

/-- Global flow theorem (Section 5.2): `t ↦ sec52_flow o κ p₀ t` solves `(z', α') = X_H(z, α)`. -/
theorem hasDerivAt_sec52_flow (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p₀ : ℝ × OneFormSpace o) (t : ℝ) :
    HasDerivAt (sec52_flow o κ p₀) (sec52_XH o κ (sec52_flow o κ p₀ t)) t := by
  have hz : HasDerivAt (sec52_flowZ κ p₀.1) (-κ * sec52_flowZ κ p₀.1 t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    refine (hlin.exp.const_mul p₀.1).congr_deriv ?_
    simp only [sec52_flowZ]; ring
  have hα : HasDerivAt (sec52_flowAlpha o κ p₀.2)
      (-hodgeStarL o (sec52_flowAlpha o κ p₀.2 t) - (κ / 2) • sec52_flowAlpha o κ p₀.2 t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s / 2) (-κ / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (-κ)).div_const 2
    have hu : HasDerivAt (fun s : ℝ ↦ Real.cos s • p₀.2 - Real.sin s • hodgeStarL o p₀.2)
        ((-Real.sin t) • p₀.2 - Real.cos t • hodgeStarL o p₀.2) t :=
      ((Real.hasDerivAt_cos t).smul_const p₀.2).sub
        ((Real.hasDerivAt_sin t).smul_const (hodgeStarL o p₀.2))
    refine (hlin.exp.smul hu).congr_deriv ?_
    simp only [sec52_flowAlpha, map_smul, map_sub, hodgeStarL_hodgeStarL, smul_neg, sub_neg_eq_add]
    module
  exact hz.prodMk hα

/-- Dissipation law along the flow (Section 5.2): `H(z(t), α(t)) = H(z₀, α₀) e^{-κ t}`. -/
theorem sec52_H_along_flow (o : Manifold.Orientation I M (Fin 2)) (κ : ℝ)
    (p₀ : ℝ × OneFormSpace o) (t : ℝ) :
    sec52_H o κ (sec52_flow o κ p₀ t) = sec52_H o κ p₀ * Real.exp (-κ * t) := by
  rcases p₀ with ⟨z₀, α₀⟩
  simp only [sec52_H, sec52_flow, sec52_flowZ, sec52_flowAlpha]
  have hcomm : ⟪hodgeStarL o α₀, α₀⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_hodgeStarL_self o α₀
  have hu : ⟪Real.cos t • α₀ - Real.sin t • hodgeStarL o α₀,
      Real.cos t • α₀ - Real.sin t • hodgeStarL o α₀⟫_ℝ = ⟪α₀, α₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      inner_hodgeStarL_self, hcomm, inner_hodgeStarL_hodgeStarL, mul_zero, sub_zero, zero_sub,
      mul_neg, sub_neg_eq_add]
    have hcs : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq t
    calc Real.cos t * (Real.cos t * ⟪α₀, α₀⟫_ℝ) + Real.sin t * (Real.sin t * ⟪α₀, α₀⟫_ℝ)
        = (Real.cos t * Real.cos t + Real.sin t * Real.sin t) * ⟪α₀, α₀⟫_ℝ := by ring
      _ = ⟪α₀, α₀⟫_ℝ := by rw [hcs, one_mul]
  rw [inner_smul_left, inner_smul_right, hu]
  simp only [conj_trivial]
  have hexp : Real.exp (-κ * t / 2) * Real.exp (-κ * t / 2) = Real.exp (-κ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc κ * (z₀ * Real.exp (-κ * t)) +
        (1 / 2 : ℝ) * (Real.exp (-κ * t / 2) * (Real.exp (-κ * t / 2) * ⟪α₀, α₀⟫_ℝ))
      = κ * (z₀ * Real.exp (-κ * t)) +
        (1 / 2 : ℝ) * ((Real.exp (-κ * t / 2) * Real.exp (-κ * t / 2)) * ⟪α₀, α₀⟫_ℝ) := by ring
    _ = (κ * z₀ + (1 / 2 : ℝ) * ⟪α₀, α₀⟫_ℝ) * Real.exp (-κ * t) := by rw [hexp]; ring

end NormedOneFormSpace

/-! ### Section 5: Local 2×2 Coordinate Matrix Analysis and Erratum #2 (Section 5.2) -/

section LocalCoordinateFlow

/-- The 2×2 local Hodge matrix `J_g = √(det g) [[g¹², -g¹¹], [g²², -g¹²]]` acting on covector
row coordinates `(α₁, α₂)` by postmultiplication (matching `α ↦ -*α` in Section 5.2). -/
def localHodgeMatrix (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt g.det • !![g⁻¹ 0 1, -g⁻¹ 0 0; g⁻¹ 1 1, -g⁻¹ 0 1]

/-- The 2×2 local ODE generator matrix `A_{g, κ} = J_g - (κ/2) I_2` of Section 5.2. -/
def localFlowMatrix (g : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  localHodgeMatrix g - (κ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Standard 2×2 rotation matrix `[[cos t, -sin t], [sin t, cos t]]`. -/
def localRotMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private theorem inv_entries_symm_fin_two {g : Matrix (Fin 2) (Fin 2) ℝ} (hsym : g.IsSymm) :
    g⁻¹ 0 0 = g 1 1 / g.det ∧ g⁻¹ 0 1 = -g 0 1 / g.det ∧
      g⁻¹ 1 0 = -g 0 1 / g.det ∧ g⁻¹ 1 1 = g 0 0 / g.det := by
  have h10 : g 1 0 = g 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have hinv : g⁻¹ = g.det⁻¹ • !![g 1 1, -g 0 1; -g 0 1, g 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, h10, Ring.inverse_eq_inv']
  rw [hinv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [div_eq_inv_mul]

/-- The local Hodge matrix satisfies `J_g ^ 2 = -I_2` for every symmetric `g` with `det g > 0`. -/
theorem localHodgeMatrix_sq {g : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : g.IsSymm) (hdet : 0 < g.det) :
    localHodgeMatrix g * localHodgeMatrix g = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨h00, h01, _, h11⟩ := inv_entries_symm_fin_two hsym
  have h10 : g 1 0 = g 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 * g 0 1 := by rw [Matrix.det_fin_two, h10]
  have hdet_ne : g.det ≠ 0 := hdet.ne'
  have hsq : Real.sqrt g.det * Real.sqrt g.det = g.det := Real.mul_self_sqrt hdet.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [localHodgeMatrix, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.neg_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      smul_eq_mul, h00, h01, h11, ite_true, ite_false, one_ne_zero, zero_ne_one]
  · calc Real.sqrt g.det * (-g 0 1 / g.det) * (Real.sqrt g.det * (-g 0 1 / g.det)) +
          Real.sqrt g.det * -(g 1 1 / g.det) * (Real.sqrt g.det * (g 0 0 / g.det))
        = (Real.sqrt g.det * Real.sqrt g.det) *
            (-(g 0 0 * g 1 1 - g 0 1 * g 0 1) / g.det ^ 2) := by ring
      _ = g.det * (-g.det / g.det ^ 2) := by rw [hsq, ← hdet_eq]
      _ = -1 := by field_simp [hdet_ne]
  · ring
  · ring
  · calc Real.sqrt g.det * (g 0 0 / g.det) * (Real.sqrt g.det * -(g 1 1 / g.det)) +
          Real.sqrt g.det * -(-g 0 1 / g.det) * (Real.sqrt g.det * -(-g 0 1 / g.det))
        = (Real.sqrt g.det * Real.sqrt g.det) *
            (-(g 0 0 * g 1 1 - g 0 1 * g 0 1) / g.det ^ 2) := by ring
      _ = g.det * (-g.det / g.det ^ 2) := by rw [hsq, ← hdet_eq]
      _ = -1 := by field_simp [hdet_ne]

/-- Trace of the local flow matrix: `tr(A_{g, κ}) = -κ`. -/
theorem localFlowMatrix_trace (g : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    (localFlowMatrix g κ).trace = -κ := by
  simp only [localFlowMatrix, localHodgeMatrix, Matrix.trace_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- Determinant of the local flow matrix (Section 5.2): `det(A_{g, κ}) = 1 + κ² / 4`. -/
theorem localFlowMatrix_det {g : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : g.IsSymm) (hdet : 0 < g.det) (κ : ℝ) :
    (localFlowMatrix g κ).det = 1 + κ ^ 2 / 4 := by
  obtain ⟨h00, h01, _, h11⟩ := inv_entries_symm_fin_two hsym
  have h10 : g 1 0 = g 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 * g 0 1 := by rw [Matrix.det_fin_two, h10]
  have hdet_ne : g.det ≠ 0 := hdet.ne'
  have hsq : Real.sqrt g.det * Real.sqrt g.det = g.det := Real.mul_self_sqrt hdet.le
  rw [Matrix.det_fin_two]
  simp only [localFlowMatrix, localHodgeMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one,
    h00, h01, h11]
  calc (Real.sqrt g.det * (-g 0 1 / g.det) - κ / 2 * 1) *
          (Real.sqrt g.det * -(-g 0 1 / g.det) - κ / 2 * 1) -
        (Real.sqrt g.det * -(g 1 1 / g.det) - κ / 2 * 0) *
          (Real.sqrt g.det * (g 0 0 / g.det) - κ / 2 * 0)
      = (Real.sqrt g.det * Real.sqrt g.det) *
          ((g 0 0 * g 1 1 - g 0 1 * g 0 1) / g.det ^ 2) + κ ^ 2 / 4 := by ring
    _ = g.det * (g.det / g.det ^ 2) + κ ^ 2 / 4 := by rw [hsq, ← hdet_eq]
    _ = 1 + κ ^ 2 / 4 := by field_simp [hdet_ne]

/-- Characteristic polynomial of `A_{g, κ}`: `χ(X) = X² + κ X + (1 + κ²/4)`. -/
theorem localFlowMatrix_charpoly {g : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : g.IsSymm) (hdet : 0 < g.det) (κ : ℝ) :
    (localFlowMatrix g κ).charpoly = X ^ 2 + C κ * X + C (1 + κ ^ 2 / 4) := by
  rw [Matrix.charpoly_fin_two, localFlowMatrix_trace, localFlowMatrix_det hsym hdet,
    map_neg, neg_mul, sub_neg_eq_add]

/-- Complex eigenvalues of `A_{g, κ}`: `λ = -κ/2 ± i`. -/
theorem localFlowMatrix_eigenvalues_iff (κ : ℝ) (lam : ℂ) :
    lam ^ 2 + (κ : ℂ) * lam + (1 + (κ : ℂ) ^ 2 / 4) = 0 ↔
      lam = -(κ : ℂ) / 2 + Complex.I ∨ lam = -(κ : ℂ) / 2 - Complex.I := by
  have hfac : lam ^ 2 + (κ : ℂ) * lam + (1 + (κ : ℂ) ^ 2 / 4) =
      (lam - (-(κ : ℂ) / 2 + Complex.I)) * (lam - (-(κ : ℂ) / 2 - Complex.I)) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hI
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- General-metric local ODE solution: `v(t) = e^{-κ t / 2} v₀ (cos t · I_2 + sin t · J_g)`. -/
def localFlowSol (g : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (v₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  Real.exp (-κ * t / 2) •
    (v₀ ᵥ* (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • localHodgeMatrix g))

/-- `localFlowSol` solves `v'(t) = v(t) A_{g, κ}` for every symmetric `g` with `det g > 0`. -/
theorem hasDerivAt_localFlowSol {g : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : g.IsSymm) (hdet : 0 < g.det) (κ : ℝ) (v₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (localFlowSol g κ v₀) (localFlowSol g κ v₀ t ᵥ* localFlowMatrix g κ) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s / 2) (-κ / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-κ)).div_const 2
  let u₀ : Fin 2 → ℝ := v₀ ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let u₁ : Fin 2 → ℝ := v₀ ᵥ* localHodgeMatrix g
  have hfun : localFlowSol g κ v₀ =
      fun s ↦ Real.exp (-κ * s / 2) • (Real.cos s • u₀ + Real.sin s • u₁) := by
    funext s; simp only [localFlowSol, u₀, u₁, Matrix.vecMul_add, Matrix.vecMul_smul]
  rw [hfun]
  have hu : HasDerivAt (fun s : ℝ ↦ Real.cos s • u₀ + Real.sin s • u₁)
      ((-Real.sin t) • u₀ + Real.cos t • u₁) t :=
    ((Real.hasDerivAt_cos t).smul_const u₀).add ((Real.hasDerivAt_sin t).smul_const u₁)
  convert hlin.exp.smul hu using 1
  have hJsq : (v₀ ᵥ* localHodgeMatrix g) ᵥ* localHodgeMatrix g = -v₀ := by
    rw [Matrix.vecMul_vecMul, localHodgeMatrix_sq hsym hdet, Matrix.vecMul_neg, Matrix.vecMul_one]
  simp only [localFlowMatrix, u₀, u₁, Matrix.vecMul_one, Matrix.smul_vecMul, Matrix.vecMul_sub,
    Matrix.add_vecMul, Matrix.vecMul_smul, hJsq]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Conformal / orthonormal specialization: when `g = λ I_2` (`λ > 0`),
`J_g = [[0, -1], [1, 0]]`. -/
theorem localHodgeMatrix_conformal {lam : ℝ} (hlam : 0 < lam) :
    localHodgeMatrix (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = !![0, -1; 1, 0] := by
  have hdet : (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 := by simp [sq]
  have hsym : (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨h00, h01, _, h11⟩ := inv_entries_symm_fin_two hsym
  have hlam_ne : lam ≠ 0 := hlam.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [localHodgeMatrix, h00, h01, h11, hdet, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, zero_ne_one, smul_eq_mul,
      mul_one, mul_zero, neg_zero, zero_div, Real.sqrt_sq hlam.le]
  · field_simp [hlam_ne]
  · field_simp [hlam_ne]

theorem localFlowSol_conformal {lam : ℝ} (hlam : 0 < lam) (κ : ℝ) (v₀ : Fin 2 → ℝ) (t : ℝ) :
    localFlowSol (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) κ v₀ t =
      Real.exp (-κ * t / 2) • (v₀ ᵥ* localRotMatrix t) := by
  rw [localFlowSol, localHodgeMatrix_conformal hlam]
  congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [localRotMatrix]

/-- Counterexample (Erratum #2): For `g = diag(4, 1)`, `κ = 0`, `v₀ = (1, 0)`, the Euclidean
rotation formula printed in Section 5.2 has derivative `(0, -1)` at `t = 0`, whereas
`v₀ A_{g, 0} = (0, -1/2) ≠ (0, -1)`. -/
theorem sec52_local_flow_counterexample :
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    let v₀ : Fin 2 → ℝ := ![1, 0]
    let w : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-(0 : ℝ) * t / 2) • (v₀ ᵥ* localRotMatrix t)
    g.IsSymm ∧ 0 < g.det ∧ HasDerivAt w ![0, -1] 0 ∧
      v₀ ᵥ* localFlowMatrix g 0 = ![0, -(1 / 2 : ℝ)] ∧
      (![0, -1] : Fin 2 → ℝ) ≠ v₀ ᵥ* localFlowMatrix g 0 := by
  intro g v₀ w
  have hsym : g.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [g]
  have hdet : g.det = 4 := by simp [g, Matrix.det_fin_two]
  have hdet_pos : 0 < g.det := by rw [hdet]; norm_num
  have hw_eq : w = fun t ↦ ![Real.cos t, -Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [w, v₀, localRotMatrix]
  have hderiv : HasDerivAt w ![0, -1] 0 := by
    rw [hw_eq, hasDerivAt_pi]
    intro i; fin_cases i
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h0 := Real.hasDerivAt_cos 0; rwa [Real.sin_zero, neg_zero] at h0
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 := (Real.hasDerivAt_sin 0).neg; rwa [Real.cos_zero] at h1
  have hrhs : v₀ ᵥ* localFlowMatrix g 0 = ![0, -(1 / 2 : ℝ)] := by
    obtain ⟨h00, h01, _, h11⟩ := inv_entries_symm_fin_two hsym
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i
    fin_cases i <;>
      simp [v₀, localFlowMatrix, localHodgeMatrix, h00, h01, h11, hdet, hsqrt4, g]
    norm_num
  have hne : (![0, -1] : Fin 2 → ℝ) ≠ v₀ ᵥ* localFlowMatrix g 0 := by
    rw [hrhs]; intro h; have h1 := congrFun h 1; norm_num at h1
  exact ⟨hsym, hdet_pos, hderiv, hrhs, hne⟩

end LocalCoordinateFlow

/-! ### Section 6: Remark 5.5 — 3D Damped Harmonic Oscillator on `ℝ × ℝ × ℝ` -/

section DampedHarmonicOscillator

private def rem55_etaStdFun : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let dz := ofSubsingletonAlt (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let dx := ofSubsingletonAlt
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let dy := ofSubsingletonAlt
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  fun p ↦ dz + ((1 / 2 : ℝ) * p.2.1) • dy - ((1 / 2 : ℝ) * p.2.2) • dx

private theorem contDiff_rem55_etaStdFun : ContDiff ℝ ∞ rem55_etaStdFun := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact (contDiff_const.add (hx.smul contDiff_const)).sub (hy.smul contDiff_const)

/-- Remark 5.5: The standard contact 1-form `η_std = dz + (1/2)(x dy - y dx)` on `ℝ × ℝ × ℝ`. -/
def rem55_etaStd : SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  smoothFormOfContDiff rem55_etaStdFun contDiff_rem55_etaStdFun

@[simp] theorem rem55_etaStd_apply (z x y ζ u v : ℝ) :
    rem55_etaStd.1 (z, x, y) ![(ζ, u, v)] = ζ + (1 / 2 : ℝ) * (x * v - y * u) := by
  change ζ + (1 / 2 : ℝ) * x * v - (1 / 2 : ℝ) * y * u = _; ring

theorem rem55_mextDeriv (z x y ζ₁ u₁ v₁ ζ₂ u₂ v₂ : ℝ) :
    mextDeriv rem55_etaStd.1 (z, x, y) ![(ζ₁, u₁, v₁), (ζ₂, u₂, v₂)] = u₁ * v₂ - v₁ * u₂ := by
  rw [rem55_etaStd, mextDeriv_smoothFormOfContDiff_pair]
  have hfd : ∀ w v : ℝ × ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ rem55_etaStdFun p (fun _ ↦ w)) (z, x, y) v =
        (1 / 2 : ℝ) * (v.2.1 * w.2.2 - v.2.2 * w.2.1) := by
    intro ⟨w0, w1, w2⟩ ⟨v0, v1, v2⟩
    let F : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      ((1 / 2 : ℝ) * w2) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      ((1 / 2 : ℝ) * w1) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hEq : (fun p : ℝ × ℝ × ℝ ↦ rem55_etaStdFun p (fun _ ↦ (w0, w1, w2))) =
        fun p ↦ w0 + F p := by
      funext ⟨pz, px, py⟩
      change w0 + (1 / 2 : ℝ) * px * w2 - (1 / 2 : ℝ) * py * w1 =
        w0 + ((1 / 2 : ℝ) * w2 * px - (1 / 2 : ℝ) * w1 * py); ring
    rw [hEq, (F.hasFDerivAt.const_add w0).fderiv]
    change (1 / 2 : ℝ) * w2 * v1 - (1 / 2 : ℝ) * w1 * v2 = _; ring
  rw [hfd (ζ₂, u₂, v₂) (ζ₁, u₁, v₁), hfd (ζ₁, u₁, v₁) (ζ₂, u₂, v₂)]; ring

/-- The Reeb vector field `R = (1, 0, 0)` of `η_std` on `ℝ × ℝ × ℝ`. -/
def rem55_reeb : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun _ ↦ (1, 0, 0)

/-- Remark 5.5: `(ℝ × ℝ × ℝ, η_std)` is a weakly contact manifold. -/
theorem rem55_isWeaklyContactForm : IsWeaklyContactForm rem55_etaStd where
  degenerate := by
    rw [isPointwiseDegenerate_iff]
    rintro ⟨z, x, y⟩
    refine ⟨((1, 0, 0) : ℝ × ℝ × ℝ), ?_, fun w ↦ ?_⟩
    · change ((1, 0, 0) : ℝ × ℝ × ℝ) ≠ (0, 0, 0); simp
    · rcases (w : ℝ × ℝ × ℝ) with ⟨ζ, u, v⟩
      erw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      rw [rem55_mextDeriv]; ring
  isContactForm := by
    rw [SmoothForm.isContactForm_iff]
    rintro ⟨z, x, y⟩
    refine ⟨⟨((1, 0, 0) : ℝ × ℝ × ℝ), by simp⟩, fun v hker hnull ↦ ?_⟩
    rcases (v : ℝ × ℝ × ℝ) with ⟨ζ, u, w⟩
    have hw0 : w = 0 := by
      let q : ℝ × ℝ × ℝ := ((1 / 2 : ℝ) * y, 1, 0)
      have h0 := hnull q (by simp [q])
      rw [rem55_mextDeriv] at h0; linarith
    have hu0 : u = 0 := by
      let q : ℝ × ℝ × ℝ := (-(1 / 2 : ℝ) * x, 0, 1)
      have h0 := hnull q (by simp [q])
      rw [rem55_mextDeriv] at h0; linarith
    subst hu0; subst hw0
    simp only [rem55_etaStd_apply, mul_zero, sub_self, add_zero] at hker
    subst hker; rfl

/-- Remark 5.5: The 3D damped harmonic oscillator Hamiltonian
`h(z, x, y) = κ z + (1/2)(x² + y²)`. -/
def rem55_h (κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  κ * p.1 + (1 / 2 : ℝ) * (p.2.1 ^ 2 + p.2.2 ^ 2)

/-- Remark 5.5: The contact Hamiltonian vector field
`X_h(z, x, y) = (-κ z, y - (κ/2) x, -x - (κ/2) y)`. -/
def rem55_Xh (κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-κ * p.1, p.2.2 - (κ / 2) * p.2.1, -p.2.1 - (κ / 2) * p.2.2)

theorem rem55_eta_Xh (κ : ℝ) (p : ℝ × ℝ × ℝ) :
    rem55_etaStd.1 p ![rem55_Xh κ p] = -rem55_h κ p := by
  rcases p with ⟨z, x, y⟩; simp only [rem55_Xh, rem55_h, rem55_etaStd_apply]; ring

theorem hasFDerivAt_rem55_h (κ : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (rem55_h κ)
      (κ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        p.2.1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        p.2.2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
  let fx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let fy : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hz := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p) |>.const_mul κ
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2.1 ^ 2) (p.2.1 • fx) p := by
    refine (((fx.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    rw [smul_smul]; congr 1
    change (1 / 2 : ℝ) * ((2 : ℕ) • p.2.1 ^ 1) = p.2.1
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2.2 ^ 2) (p.2.2 • fy) p := by
    refine (((fy.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    rw [smul_smul]; congr 1
    change (1 / 2 : ℝ) * ((2 : ℕ) • p.2.2 ^ 1) = p.2.2
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]; ring
  have hsum := (hz.add hx).add hy
  have hEq : (fun q : ℝ × ℝ × ℝ ↦
      κ * ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) q + (1 / 2 : ℝ) * q.2.1 ^ 2 +
        (1 / 2 : ℝ) * q.2.2 ^ 2) = rem55_h κ := by
    funext ⟨qz, qx, qy⟩
    change κ * qz + (1 / 2 : ℝ) * qx ^ 2 + (1 / 2 : ℝ) * qy ^ 2 =
      κ * qz + (1 / 2 : ℝ) * (qx ^ 2 + qy ^ 2)
    ring
  rw [← hEq]
  exact hsum

theorem fderiv_rem55_h (κ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (rem55_h κ) p v = κ * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 := by
  rw [(hasFDerivAt_rem55_h κ p).fderiv]; simp [add_assoc]

/-- Remark 5.5: `X_h` satisfies `♭(X_h) = dh - (R(h) + h) η_std`. -/
theorem rem55_contactFlat_Xh (κ : ℝ) (p v : ℝ × ℝ × ℝ) :
    rem55_etaStd.contactFlat p (rem55_Xh κ p) v =
      fderiv ℝ (rem55_h κ) p v -
        (fderiv ℝ (rem55_h κ) p (rem55_reeb p) + rem55_h κ p) * rem55_etaStd.1 p ![v] := by
  rcases p with ⟨z, x, y⟩; rcases v with ⟨ζ, u, w⟩
  have hflat : rem55_etaStd.contactFlat (z, x, y) (rem55_Xh κ (z, x, y)) (ζ, u, w) =
      mextDeriv rem55_etaStd.1 (z, x, y) ![rem55_Xh κ (z, x, y), (ζ, u, w)] +
        rem55_etaStd.1 (z, x, y) ![rem55_Xh κ (z, x, y)] * rem55_etaStd.1 (z, x, y) ![(ζ, u, w)] :=
    SmoothForm.contactFlat_apply rem55_etaStd (z, x, y) (rem55_Xh κ (z, x, y)) (ζ, u, w)
  rw [hflat, rem55_eta_Xh, fderiv_rem55_h, fderiv_rem55_h]
  simp only [rem55_Xh, rem55_h, rem55_reeb, rem55_mextDeriv, rem55_etaStd_apply]; ring

/-- Global flow of the 3D damped harmonic oscillator of Remark 5.5. -/
def rem55_flow (κ : ℝ) (p₀ : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (p₀.1 * Real.exp (-κ * t),
    Real.exp (-κ * t / 2) * (p₀.2.1 * Real.cos t + p₀.2.2 * Real.sin t),
    Real.exp (-κ * t / 2) * (-p₀.2.1 * Real.sin t + p₀.2.2 * Real.cos t))

theorem hasDerivAt_rem55_flow (κ : ℝ) (p₀ : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (rem55_flow κ p₀) (rem55_Xh κ (rem55_flow κ p₀ t)) t := by
  have hlin1 : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) t := by
    simpa using (hasDerivAt_id t).const_mul (-κ)
  have hlin2 : HasDerivAt (fun s : ℝ ↦ -κ * s / 2) (-κ / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-κ)).div_const 2
  have hz : HasDerivAt (fun s : ℝ ↦ p₀.1 * Real.exp (-κ * s))
      (-κ * (p₀.1 * Real.exp (-κ * t))) t := by
    refine (hlin1.exp.const_mul p₀.1).congr_deriv ?_; ring
  have hx : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-κ * s / 2) * (p₀.2.1 * Real.cos s + p₀.2.2 * Real.sin s))
      (Real.exp (-κ * t / 2) * (-p₀.2.1 * Real.sin t + p₀.2.2 * Real.cos t) -
        (κ / 2) * (Real.exp (-κ * t / 2) * (p₀.2.1 * Real.cos t + p₀.2.2 * Real.sin t))) t := by
    refine (hlin2.exp.mul (((Real.hasDerivAt_cos t).const_mul p₀.2.1).add
      ((Real.hasDerivAt_sin t).const_mul p₀.2.2))).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hy : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-κ * s / 2) * (-p₀.2.1 * Real.sin s + p₀.2.2 * Real.cos s))
      (-(Real.exp (-κ * t / 2) * (p₀.2.1 * Real.cos t + p₀.2.2 * Real.sin t)) -
        (κ / 2) * (Real.exp (-κ * t / 2) * (-p₀.2.1 * Real.sin t + p₀.2.2 * Real.cos t))) t := by
    refine (hlin2.exp.mul (((Real.hasDerivAt_sin t).const_mul (-p₀.2.1)).add
      ((Real.hasDerivAt_cos t).const_mul p₀.2.2))).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  exact hz.prodMk (hx.prodMk hy)

end DampedHarmonicOscillator

end Papers.arxiv_2512_15389
