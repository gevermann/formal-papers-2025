module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, "On the invariant trajectories
   of lightlike paths near central potential singularities in semi-Riemannian manifolds of index
   2", arXiv:2511.16267, https://arxiv.org/abs/2511.16267. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2511_16267.SubmanifoldGeometry

import Mathlib.LinearAlgebra.Trace
import Papers.arxiv_2511_16267.NullHelix3D
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Semi-Riemannian Submanifold Weingarten Formula and Covariant Derivatives

Formalization of Section 2 (Weingarten formula, shape operator, canonical covariant derivatives of
`secondFundamentalForm`, mean curvature, totally umbilical/geodesic/parallel-mean-curvature
submanifolds, Eqs. 2.6–2.13) of `arXiv:2511.16267`.

## Formalization notes

In `Special_Curves_in_Lightlike_Cone_5-Space.tex`
(`arXiv:2511.16267`), two benign source index typos occur in Section 2:
* Eq. (2.10) (`L324`): writes `\nabla_X X` instead of `\nabla_W X` in the first tensor
  subtraction term.
* Eq. (2.12) (`L342`): writes `B(E_i, E_j)` instead of `B(E_j, E_j)` inside the sum over `j`.
Both are formalized using the standard intended expressions (`\nabla_W X` and `B(E_j, E_j)`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold QuadraticForm Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_16267

section Helpers

private lemma contMDiff_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {f : M → M'}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    (hf : IsSemiRiemannianIsometricImmersion g g' f) : ContMDiff I I' ∞ f :=
  ((isSemiRiemannianIsometricImmersion_def g g' f).mp hf).1

private lemma contMDiffAt_add_section {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {ψ : ℝ → M'}
    {Z₁ Z₂ : ∀ r : ℝ, TangentSpace I' (ψ r)} {t₀ : ℝ}
    (hZ₁ : ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r)) t₀)
    (hZ₂ : ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₂ r)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r + Z₂ r)) t₀ := by
  let e' := trivializationAt E' (TangentSpace I') (ψ t₀)
  have ht₀ : ψ t₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h1 := (e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r))
    ((e'.coe_mem_source).2 ht₀)).mp hZ₁
  have h2 := (e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₂ r))
    ((e'.coe_mem_source).2 ht₀)).mp hZ₂
  rw [e'.contMDiffAt_iff (f := fun r ↦ TotalSpace.mk' E' (ψ r) (Z₁ r + Z₂ r))
    ((e'.coe_mem_source).2 ht₀)]
  refine ⟨h1.1, (h1.2.add h2.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [h1.1.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds ht₀)] with r hr
  simp only [Pi.add_apply, ← e'.continuousLinearMapAt_apply_of_mem (R := ℝ) hr, map_add]

private lemma contMDiffOn_mfderiv_alongCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {f : M → M'}
    (hf : ContMDiff I I' ∞ f) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    {V : ∀ r : ℝ, TangentSpace I (γ r)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (mfderiv I I' f (γ r) (V r))) s := fun r hr ↦
  ((hf.contMDiffAt.contMDiffAt_tangentMap (X := TotalSpace.mk' E (γ r) _) le_rfl).comp r
    ((hV r hr).contMDiffAt (hs.mem_nhds hr))).contMDiffWithinAt

end Helpers

/-! ### 1. Shape Operator, Normal Covariant Derivative, and Weingarten Formula -/

section WeingartenSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}

section ShapeDefs
variable (f) (g) (g')

/-- **Equation (2.7) (Shape operator)**: `g_x(A^ξ u, v) = g'_{f(x)}(B_x(u, v), ξ)`. -/
@[expose] def shapeOperator [FiniteDimensional ℝ E]
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (x : M) (ξ : TangentSpace I' (f x)) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := g.sharp x (((g' (f x)).toBilinForm.flip ξ).comp (B x u))
  map_add' _ _ := by rw [← map_add]; congr 1; ext v; simp
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext v; simp

/-- **Equation (2.7)**: `g_x(A^ξ u, v) = g'_{f(x)}(B_x(u, v), ξ)`. -/
theorem inner_shapeOperator_eq [FiniteDimensional ℝ E]
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (x : M) (ξ : TangentSpace I' (f x)) (u v : TangentSpace I x) :
    g x (shapeOperator f g g' B x ξ u) v = g' (f x) (B x u v) ξ := by
  simp only [shapeOperator, LinearMap.coe_mk, AddHom.coe_mk, g.apply_sharp_apply,
    LinearMap.comp_apply, LinearMap.BilinForm.flip_apply, ContinuousLinearMap.toBilinForm_apply]

/-- Additivity of `shapeOperator` in its normal vector argument `ξ`. -/
theorem shapeOperator_add [FiniteDimensional ℝ E]
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (x : M) (ξ₁ ξ₂ : TangentSpace I' (f x)) :
    shapeOperator f g g' B x (ξ₁ + ξ₂) =
      shapeOperator f g g' B x ξ₁ + shapeOperator f g g' B x ξ₂ := by
  ext u; apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (shapeOperator f g g' B x (ξ₁ + ξ₂) u -
    (shapeOperator f g g' B x ξ₁ u + shapeOperator f g g' B x ξ₂ u)) v = 0
  rw [map_sub, sub_apply, map_add, add_apply, inner_shapeOperator_eq, inner_shapeOperator_eq,
    inner_shapeOperator_eq, map_add, sub_self]

/-- Scalar homogeneity of `shapeOperator` in its normal vector argument `ξ`. -/
theorem shapeOperator_smul [FiniteDimensional ℝ E]
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (x : M) (c : ℝ) (ξ : TangentSpace I' (f x)) :
    shapeOperator f g g' B x (c • ξ) = c • shapeOperator f g g' B x ξ := by
  ext u; apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (shapeOperator f g g' B x (c • ξ) u - c • shapeOperator f g g' B x ξ u) v = 0
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    inner_shapeOperator_eq, inner_shapeOperator_eq, map_smul, smul_eq_mul, mul_comm]; ring

/-- Induced normal covariant derivative `∇^⊥_{γ'} ξ` along `γ : ℝ → M`. -/
@[expose] def normalAlongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (γ : ℝ → M) (ξ : ∀ t, TangentSpace I' (f (γ t))) (t : ℝ) : TangentSpace I' (f (γ t)) :=
  normalProj f g g' (γ t) (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t)

/-- Pointwise evaluation of `normalAlongCurve`. -/
@[simp] theorem normalAlongCurve_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (γ : ℝ → M) (ξ : ∀ t, TangentSpace I' (f (γ t))) (t : ℝ) :
    normalAlongCurve f g g' γ ξ t =
      normalProj f g g' (γ t) (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t) := rfl

end ShapeDefs

/-- Smoothness of `r ↦ shapeOperator f g g' B (γ r) (ξ r) (X r)` along `γ` on open `s`. -/
theorem contMDiffOn_shapeOperator_along [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {ξ : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (ξ r)) s) {X : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r)
      (shapeOperator f g g' (secondFundamentalForm f g g') (γ r) (ξ r) (X r))) s := by
  intro t₀ ht₀; refine ContMDiffAt.contMDiffWithinAt ?_
  have hγ_at := (hγ t₀ ht₀).contMDiffAt (hs.mem_nhds ht₀)
  simp_rw [shapeOperator]; refine contMDiffAt_sharp_of_basis_pairing g hγ_at fun i ↦ ?_
  let e := trivializationAt E (TangentSpace I) (γ t₀); let b := Module.finBasis ℝ E
  let s₀ : Set ℝ := s ∩ γ ⁻¹' e.baseSet
  have hs₀ : IsOpen s₀ := hγ.continuousOn.isOpen_inter_preimage hs e.open_baseSet
  have ht₀' : t₀ ∈ s₀ := ⟨ht₀, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  have hfr : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (e.localFrame (V := TangentSpace I) b i (γ r))) s₀ :=
    (e.contMDiffOn_localFrame_baseSet ∞ b i).comp (hγ.mono inter_subset_left) inter_subset_right
  have hB_at := ((contMDiffOn_secondFundamentalForm_alongCurve hf hs₀
    (hγ.mono inter_subset_left) (hX.mono inter_subset_left) hfr) t₀ ht₀').contMDiffAt
    (hs₀.mem_nhds ht₀')
  exact (contMDiffAt_metric_apply_along ((hξ t₀ ht₀).contMDiffAt (hs.mem_nhds ht₀))
    hB_at).congr_of_eventuallyEq (Filter.eventually_of_mem (hs₀.mem_nhds ht₀') fun r _ ↦
      g'.apply_comm (f (γ r)) _ _)

/-- Coordinate differentiability of `r ↦ shapeOperator f g g' B (γ r) (ξ r) (X r)` at `t ∈ s`. -/
theorem differentiableAt_sectionCoord_shapeOperator_along [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {ξ : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (ξ r)) s) {X : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun r ↦ shapeOperator f g g' (secondFundamentalForm f g g') (γ r) (ξ r) (X r)) (γ t)) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht
    (contMDiffOn_shapeOperator_along hf hs hγ hξ hX)

/-- `normalAlongCurve` takes values in `normalSpaceAt I f g' (γ t)`. -/
theorem normalAlongCurve_mem_normalSpaceAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSemiRiemannianIsometricImmersion g g' f)
    (γ : ℝ → M) (ξ : ∀ t, TangentSpace I' (f (γ t))) (t : ℝ) :
    normalAlongCurve f g g' γ ξ t ∈ normalSpaceAt I f g' (γ t) :=
  normalProj_mem_normalSpaceAt hf (γ t) _

/-- Smoothness of `normalAlongCurve f g g' γ ξ` along a `C^∞` curve `γ` on open `s`. -/
theorem contMDiffOn_normalAlongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {ξ : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (ξ r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (normalAlongCurve f g g' γ ξ r)) s :=
  contMDiffOn_normalProj_along (contMDiff_of_isometry hf) hs hγ
    (contMDiffOn_totalSpaceMk_alongCurve g' hs hξ)

/-- Coordinate differentiability of `normalAlongCurve f g g' γ ξ` at `t ∈ s`. -/
theorem differentiableAt_sectionCoord_normalAlongCurve [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {ξ : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (ξ r)) s) {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E') (f ∘ γ) (normalAlongCurve f g g' γ ξ) (f (γ t))) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht (contMDiffOn_normalAlongCurve hf hs hγ hξ)

/-- **Equation (2.6) (Weingarten formula along a local curve)**:
`∇̃_{(f∘γ)'} ξ = -df(A^ξ(γ')) + ∇^⊥_{γ'} ξ`. -/
theorem weingarten_alongCurveOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {ξ : ∀ r, TangentSpace I' (f (γ r))}
    (hξ_norm : ∀ r ∈ s, ξ r ∈ normalSpaceAt I f g' (γ r)) {t : ℝ} (ht : t ∈ s)
    (hξ_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ) ξ (f (γ t))) t) :
    alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t =
      -(mfderiv I I' f (γ t)
        (shapeOperator f g g' (secondFundamentalForm f g g') (γ t) (ξ t) (curveVelocity I γ t))) +
        normalAlongCurve f g g' γ ξ t := by
  have hf_sm := contMDiff_of_isometry hf
  have hfγ : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ (f ∘ γ) s := hf_sm.comp_contMDiffOn hγ
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hfγd : MDifferentiableAt 𝓘(ℝ, ℝ) I' (f ∘ γ) t :=
    ((hfγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have htan_eq : tangentialProj f g g' (γ t) (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t) =
      -(shapeOperator f g g' (secondFundamentalForm f g g')
        (γ t) (ξ t) (curveVelocity I γ t)) := by
    apply sub_eq_zero.mp; refine (g.nondegenerate (γ t)).1 _ fun u ↦ ?_
    change g (γ t) (tangentialProj f g g' (γ t) (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t) -
      -(shapeOperator f g g' (secondFundamentalForm f g g')
        (γ t) (ξ t) (curveVelocity I γ t))) u = 0
    rw [sub_neg_eq_add, map_add, add_apply, inner_tangentialProj_eq, inner_shapeOperator_eq]
    let e' := trivializationAt E' (TangentSpace I') (f (γ t))
    let W : ∀ r : ℝ, TangentSpace I' (f (γ r)) :=
      fun r ↦ localConstField (I := I') (f (γ t)) (mfderiv I I' f (γ t) u) (f (γ r))
    let U : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ tangentialProj f g g' (γ r) (W r)
    let s₀ : Set ℝ := s ∩ (f ∘ γ) ⁻¹' e'.baseSet
    have hs₀ : IsOpen s₀ := hfγ.continuousOn.isOpen_inter_preimage hs e'.open_baseSet
    have ht₀ : t ∈ s₀ := ⟨ht, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
    have hW_on : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
        (fun r ↦ TotalSpace.mk' E' (f (γ r)) (W r)) s₀ :=
      (contMDiffOn_localConstField (I := I') (f (γ t)) _).comp
        (hfγ.mono inter_subset_left) inter_subset_right
    have hU_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (U r)) s₀ :=
      contMDiffOn_tangentialProj_along hf_sm hs₀ (hγ.mono inter_subset_left) hW_on
    have hd :=
      g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.deriv_apply_alongCurve
        hfγd hξ_coord (differentiableAt_sectionCoord_of_contMDiffOn hs₀ ht₀
          (contMDiffOn_mfderiv_alongCurve hf_sm hs₀ hU_on))
    have hzero : (fun r ↦ g' ((f ∘ γ) r) (ξ r) (mfderiv I I' f (γ r) (U r))) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hs₀.mem_nhds ht₀) fun r hr ↦
      (mem_normalSpaceAt_iff I f g' (γ r) (ξ r)).mp (hξ_norm r hr.1) (U r)
    rw [hzero.deriv_eq, deriv_const,
      gauss_alongCurve_at hf hγd (differentiableAt_sectionCoord_of_contMDiffOn hs₀ ht₀ hU_on)] at hd
    have hUt : U t = u := by
      simp only [U, W, localConstField_self, tangentialProj_mfderiv hf (γ t) u]
    dsimp only [Function.comp_apply] at hd; rw [hUt, map_add] at hd
    rw [(mem_normalSpaceAt_iff I f g' (γ t) (ξ t)).mp (hξ_norm t ht) _,
      g'.apply_comm (f (γ t)) (ξ t) _] at hd; linarith
  have hdecomp := mfderiv_tangentialProj_add_normalProj f g g' (γ t)
    (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t)
  rw [htan_eq, map_neg, ← normalAlongCurve_apply] at hdecomp; exact hdecomp.symm

/-- **Equation (2.6) (Weingarten formula along a global curve)**:
`∇̃_{(f∘γ)'} ξ = -df(A^ξ(γ')) + ∇^⊥_{γ'} ξ`. -/
theorem weingarten_alongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {ξ : ∀ t, TangentSpace I' (f (γ t))} (hξ_norm : ∀ t, ξ t ∈ normalSpaceAt I f g' (γ t))
    (hξ_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ) ξ (f (γ t))) t)
    (t : ℝ) :
    alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t =
      -(mfderiv I I' f (γ t)
        (shapeOperator f g g' (secondFundamentalForm f g g') (γ t) (ξ t) (curveVelocity I γ t))) +
        normalAlongCurve f g g' γ ξ t :=
  weingarten_alongCurveOn hf isOpen_univ hγ.contMDiffOn (fun r _ ↦ hξ_norm r) (mem_univ t)
    (hξ_coord t)

end WeingartenSection

/-! ### 2. Canonical Covariant Derivatives of `B` and `A^N` and Umbilic/Geodesic Submanifolds -/

section SecondFFCovDerivs

section UmbilicGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- **Equation (2.12)**: Canonical basis-independent mean curvature vector
`H(x) = (1 / n) ∑_{j=1}^n B_x(b_j, b_j^*)`, where `{b_j^*}` is the `g_x`-dual basis to a basis
`{b_j}` of `T_x M`. -/
@[expose] def meanCurvature [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (f : M → M')
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M) : TangentSpace I' (f x) :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  let bDual := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  (1 / (Module.finrank ℝ E : ℝ)) •
    ∑ j : Fin (Module.finrank ℝ E), secondFundamentalForm f g g' x (b j) (bDual j)

/-- `meanCurvature` takes values in the normal space `T_x^⊥ M`. -/
theorem meanCurvature_mem_normalSpaceAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    (hf : IsSemiRiemannianIsometricImmersion g g' f) (x : M) :
    meanCurvature f g g' x ∈ normalSpaceAt I f g' x :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    secondFundamentalForm_mem_normalSpaceAt hf x _ _)

private lemma metric_trace_bilinear_basis [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] W)
    (ℓ : W →ₗ[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    ℓ (∑ j : ι, T (b j) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)) =
      LinearMap.trace ℝ (TangentSpace I x)
        { toFun := fun u ↦ g.sharp x (ℓ.comp (T.flip u))
          map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext v; simp
          map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext v; simp } := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦ g.sharp x (ℓ.comp (T.flip u))
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext v; simp
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext v; simp }
  let bDual := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [LinearMap.trace_eq_matrix_trace ℝ bDual L, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bDual,
    LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
    L, LinearMap.coe_mk, AddHom.coe_mk, g.apply_sharp_apply,
    LinearMap.comp_apply, LinearMap.flip_apply]

private lemma metric_trace_bilinear_eq [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] W)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℝ (TangentSpace I x))
    (b₂ : Module.Basis ι₂ ℝ (TangentSpace I x)) :
    ∑ j : ι₁, T (b₁ j) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b₁ j) =
      ∑ j : ι₂, T (b₂ j) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b₂ j) := by
  refine (Module.finBasis ℝ W).ext_elem fun α ↦ ?_
  simp only [← Module.Basis.coord_apply]
  exact (metric_trace_bilinear_basis g x T ((Module.finBasis ℝ W).coord α) b₁).trans
    (metric_trace_bilinear_basis g x T ((Module.finBasis ℝ W).coord α) b₂).symm

/-- **Equation (2.12)**: For any pseudo-orthonormal basis `frame` of `T_x M` with
`g_x(E_i, E_j) = ε_i δ_{ij}` and `ε_i² = 1`, `H(x) = (1 / n) ∑ j, ε_j • B_x(E_j, E_j)`. -/
theorem meanCurvature_eq_sum_pseudoOrthonormal [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hframe : ∀ i j, g x (frame i) (frame j) = if i = j then ε i else 0) :
    meanCurvature f g g' x =
      (1 / (Module.finrank ℝ E : ℝ)) •
        ∑ j : ι, ε j • secondFundamentalForm f g g' x (frame j) (frame j) := by
  have hdual : ⇑((g x).toBilinForm.dualBasis (g.nondegenerate x) frame) =
      fun i ↦ ε i • frame i := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [ContinuousLinearMap.toBilinForm_apply, map_smul, smul_apply, smul_eq_mul, hframe i j]
    by_cases hij : i = j
    · subst hij; simpa [sq] using hε i
    · simp [hij, Ne.symm hij]
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    Module.finBasis ℝ (TangentSpace I x)
  change (1 / (Module.finrank ℝ E : ℝ)) •
      ∑ j : Fin (Module.finrank ℝ E),
        secondFundamentalForm f g g' x (b j)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) = _
  rw [metric_trace_bilinear_eq g x (secondFundamentalForm f g g' x) b frame]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (g x).toBilinForm.dualBasis (g.nondegenerate x) frame j = ε j • frame j :=
    congrFun hdual j
  rw [hj, map_smul]

/-- **Equation (2.12) (vector-frame version)**: Any pseudo-orthonormal family
`frame : Fin (Module.finrank ℝ E) → T_x M` with `g_x(E_i, E_j) = ε_i δ_{ij}` (`ε_i² = 1`)
computes `meanCurvature f g g' x = (1 / n) ∑ j, ε_j • B_x(E_j, E_j)`. -/
theorem meanCurvature_eq_sum_pseudoOrthonormal_vectors
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {x : M}
    (frame : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (ε : Fin (Module.finrank ℝ E) → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hframe : ∀ i j, g x (frame i) (frame j) = if i = j then ε i else 0) :
    meanCurvature f g g' x =
      (1 / (Module.finrank ℝ E : ℝ)) •
        ∑ j : Fin (Module.finrank ℝ E),
          ε j • secondFundamentalForm f g g' x (frame j) (frame j) := by
  have hli : LinearIndependent ℝ frame := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 : g x (∑ j ∈ s, c j • frame j) (frame i) = 0 := by rw [hc, map_zero, zero_apply]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hframe] at h0
    have hsum : ∑ j ∈ s, c j * (if j = i then ε j else 0) = c i * ε i := by
      calc ∑ j ∈ s, c j * (if j = i then ε j else 0)
          = ∑ j ∈ s, (if j = i then c j * ε j else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        _ = c i * ε i := by rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rw [hsum] at h0
    have hεi : ε i ≠ 0 := fun h ↦ by have := hε i; rw [h] at this; norm_num at this
    exact (mul_eq_zero.mp h0).resolve_right hεi
  let bFrame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) frame hli (Fintype.card_fin _)
  have hbFrame : ∀ j, bFrame j = frame j := fun j ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) frame hli
      (Fintype.card_fin _)) j
  simpa only [hbFrame] using meanCurvature_eq_sum_pseudoOrthonormal bFrame ε hε
    (fun i j ↦ by simpa only [hbFrame] using hframe i j)

/-- For an umbilical point `B_x(u, v) = g_x(u, v) • H₀` in positive dimension, the canonical
mean curvature vector equals `H₀`. -/
theorem meanCurvature_eq_of_umbilical [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')} {x : M}
    {H₀ : TangentSpace I' (f x)} (hdim : 0 < Module.finrank ℝ E)
    (humb : ∀ u v : TangentSpace I x, secondFundamentalForm f g g' x u v = g x u v • H₀) :
    meanCurvature f g g' x = H₀ := by
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    Module.finBasis ℝ (TangentSpace I x)
  change (1 / (Module.finrank ℝ E : ℝ)) •
      ∑ j : Fin (Module.finrank ℝ E),
        secondFundamentalForm f g g' x (b j)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) = H₀
  have hsum : ∑ j : Fin (Module.finrank ℝ E),
      secondFundamentalForm f g g' x (b j) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j) =
      (Module.finrank ℝ E : ℝ) • H₀ := by
    calc ∑ j : Fin (Module.finrank ℝ E),
          secondFundamentalForm f g g' x (b j)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b j)
        = ∑ j : Fin (Module.finrank ℝ E), H₀ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [humb, ← ContinuousLinearMap.toBilinForm_apply (g x),
              LinearMap.BilinForm.apply_dualBasis_right (g.nondegenerate x) (g.symm x) b j j,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
      _ = (Module.finrank ℝ E : ℝ) • H₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hdim.ne'), one_smul]

/-- **Equation (2.13)**: `f` is *totally umbilical* if `B_x(u, v) = g_x(u, v) • H(x)` for the
canonical second fundamental form `B` and canonical mean curvature vector `H`. -/
@[expose] def IsTotallyUmbilical [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    secondFundamentalForm f g g' x u v = g x u v • meanCurvature f g g' x

/-- Definitional unfolding of `IsTotallyUmbilical`. -/
theorem isTotallyUmbilical_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) :
    IsTotallyUmbilical f g g' =
      ∀ (x : M) (u v : TangentSpace I x),
        secondFundamentalForm f g g' x u v = g x u v • meanCurvature f g g' x := rfl

/-- If `secondFundamentalForm f g g' x u v = g x u v • H₀ x` pointwise, then `f` is totally
umbilical. -/
theorem isTotallyUmbilical_of_eq_smul [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    {H₀ : ∀ x : M, TangentSpace I' (f x)}
    (hB : ∀ (x : M) (u v : TangentSpace I x),
      secondFundamentalForm f g g' x u v = g x u v • H₀ x) :
    IsTotallyUmbilical f g g' := by
  intro x u v
  by_cases hdim : 0 < Module.finrank ℝ E
  · rw [meanCurvature_eq_of_umbilical hdim (hB x), hB x u v]
  · have hzero : ∀ w : E, w = 0 := finrank_zero_iff_forall_zero.mp (Nat.eq_zero_of_not_pos hdim)
    have hu : u = 0 := hzero u
    have hv : v = 0 := hzero v
    simp [hu, hv]

/-- A submanifold/immersion is *totally geodesic* if `secondFundamentalForm f g g' x u v = 0`
for all `x, u, v`. -/
@[expose] def IsTotallyGeodesic [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), secondFundamentalForm f g g' x u v = 0

/-- Definitional unfolding of `IsTotallyGeodesic`. -/
theorem isTotallyGeodesic_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) :
    IsTotallyGeodesic f g g' =
      ∀ (x : M) (u v : TangentSpace I x), secondFundamentalForm f g g' x u v = 0 := rfl

/-- Every totally geodesic immersion is totally umbilical. -/
theorem isTotallyUmbilical_of_isTotallyGeodesic [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    (hg : IsTotallyGeodesic f g g') : IsTotallyUmbilical f g g' :=
  isTotallyUmbilical_of_eq_smul (H₀ := fun _ ↦ 0) fun x u v ↦ by
    rw [hg x u v, smul_zero]

end UmbilicGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : M → M'} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}

section CovDerivBDefs
variable (f) (g) (g')

/-- **Equation (2.9)**: Covariant derivative `(∇̃ B)_γ(X, Y, t)` along a curve `γ : ℝ → M`. -/
@[expose] def covDerivSecondFFAlongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (γ : ℝ → M) (X Y : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I' (f (γ t)) :=
  normalAlongCurve f g g' γ (fun r ↦ B (γ r) (X r) (Y r)) t -
    B (γ t) (alongCurve g.leviCivitaConnection γ X t) (Y t) -
    B (γ t) (X t) (alongCurve g.leviCivitaConnection γ Y t)

/-- Pointwise evaluation of `covDerivSecondFFAlongCurve`. -/
@[simp] theorem covDerivSecondFFAlongCurve_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (γ : ℝ → M) (X Y : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivSecondFFAlongCurve f g g' B γ X Y t =
      normalAlongCurve f g g' γ (fun r ↦ B (γ r) (X r) (Y r)) t -
        B (γ t) (alongCurve g.leviCivitaConnection γ X t) (Y t) -
        B (γ t) (X t) (alongCurve g.leviCivitaConnection γ Y t) := rfl

/-- **Equations (2.9)–(2.10) on `s`**: Pointwise multilinear covariant derivatives of `B`. -/
@[expose] def HasSecondFFCovDerivsOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)) (s : Set ℝ) : Prop :=
  (∀ (γ : ℝ → M) (X Y : ∀ t, TangentSpace I (γ t)), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s →
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s →
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s →
    ∀ t ∈ s, covDerivSecondFFAlongCurve f g g' B γ X Y t =
      DB (γ t) (X t) (Y t) (curveVelocity I γ t)) ∧
  (∀ (γ : ℝ → M) (X Y : ∀ t, TangentSpace I (γ t)), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s →
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s →
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s → ∀ t ∈ s,
      normalAlongCurve f g g' γ (fun r ↦ DB (γ r) (X r) (Y r) (curveVelocity I γ r)) t -
          DB (γ t) (alongCurve g.leviCivitaConnection γ X t) (Y t) (curveVelocity I γ t) -
          DB (γ t) (X t) (alongCurve g.leviCivitaConnection γ Y t) (curveVelocity I γ t) -
          DB (γ t) (X t) (Y t) (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) t) =
        D2B (γ t) (X t) (Y t) (curveVelocity I γ t) (curveVelocity I γ t))

/-- **Equations (2.9)–(2.10)**: Global multilinear covariant derivatives `DB` and `D2B` of `B`. -/
@[expose] def HasSecondFFCovDerivs [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (DB : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (D2B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x)) : Prop :=
  HasSecondFFCovDerivsOn f g g' B DB D2B Set.univ

/-- **Equation (2.11)**: Covariant derivative `(∇̃_{γ'} A^ξ)(Y)` of the shape operator along `γ`. -/
@[expose] def covDerivShapeOperatorAlongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (γ : ℝ → M) (ξ : ∀ t, TangentSpace I' (f (γ t))) (Y : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    TangentSpace I (γ t) :=
  alongCurve g.leviCivitaConnection γ (fun r ↦ shapeOperator f g g' B (γ r) (ξ r) (Y r)) t -
    shapeOperator f g g' B (γ t) (normalAlongCurve f g g' γ ξ t) (Y t) -
    shapeOperator f g g' B (γ t) (ξ t) (alongCurve g.leviCivitaConnection γ Y t)

/-- Pointwise evaluation of `covDerivShapeOperatorAlongCurve`. -/
@[simp] theorem covDerivShapeOperatorAlongCurve_apply [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E']
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x))
    (γ : ℝ → M) (ξ : ∀ t, TangentSpace I' (f (γ t))) (Y : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivShapeOperatorAlongCurve f g g' B γ ξ Y t =
      alongCurve g.leviCivitaConnection γ (fun r ↦ shapeOperator f g g' B (γ r) (ξ r) (Y r)) t -
        shapeOperator f g g' B (γ t) (normalAlongCurve f g g' γ ξ t) (Y t) -
        shapeOperator f g g' B (γ t) (ξ t) (alongCurve g.leviCivitaConnection γ Y t) := rfl

end CovDerivBDefs

/-- `f` has *parallel mean curvature* if `∇^⊥_{γ'} (H ∘ γ) = 0` along every smooth curve `γ`,
where `H = meanCurvature f g g'`. -/
@[expose] def IsParallelMeanCurvature [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) : Prop :=
  ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
    ∀ t : ℝ, normalAlongCurve f g g' γ (fun r ↦ meanCurvature f g g' (γ r)) t = 0

/-- Definitional unfolding of `IsParallelMeanCurvature`. -/
theorem isParallelMeanCurvature_def [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) :
    IsParallelMeanCurvature f g g' =
      ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
        ∀ t : ℝ, normalAlongCurve f g g' γ (fun r ↦ meanCurvature f g g' (γ r)) t = 0 := rfl

/-- Every totally geodesic immersion has parallel mean curvature. -/
theorem isParallelMeanCurvature_of_isTotallyGeodesic [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {f : M → M'}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
    (hg : IsTotallyGeodesic f g g') : IsParallelMeanCurvature f g g' := by
  intro γ _ t
  have hH : (fun r ↦ meanCurvature f g g' (γ r)) =
      fun r ↦ (0 : TangentSpace I' (f (γ r))) := funext fun r ↦ by
    dsimp only [meanCurvature]
    simp only [hg (γ r), Finset.sum_const_zero, smul_zero]
  rw [normalAlongCurve_apply, hH, alongCurve_zero, map_zero]

private def basisVec [FiniteDimensional ℝ E] (x : M) (i : Fin (Module.finrank ℝ E)) :
    TangentSpace I x :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ x (Module.finBasis ℝ E i)

private def basisField [FiniteDimensional ℝ E] (x : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x).localFrame (V := TangentSpace I) (Module.finBasis ℝ E) i y

private def fieldCoord [FiniteDimensional ℝ E] (x : M) (Y : ∀ y : M, TangentSpace I y)
    (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
  (Module.finBasis ℝ E).coord i
    ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y (Y y))

private def curveCoord [FiniteDimensional ℝ E] (γ : ℝ → M) (V : ∀ r : ℝ, TangentSpace I (γ r))
    (t : ℝ) (i : Fin (Module.finrank ℝ E)) (r : ℝ) : ℝ :=
  (Module.finBasis ℝ E).coord i (sectionCoord ℝ (F := E) γ V (γ t) r)

private lemma basisField_self [FiniteDimensional ℝ E] (x : M) (i : Fin (Module.finrank ℝ E)) :
    basisField (I := I) x i x = basisVec (I := I) x i :=
  (symmL_basis_eq_localFrame (Module.finBasis ℝ E)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x) i).symm

private lemma contMDiffOn_basisField [FiniteDimensional ℝ E] (x : M)
    (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I I.tangent ∞ (T% (basisField (I := I) x i))
      (trivializationAt E (TangentSpace I) x).baseSet :=
  (trivializationAt E (TangentSpace I) x).contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) i

private lemma mdiffAt_basisField [FiniteDimensional ℝ E] (x : M) (i : Fin (Module.finrank ℝ E)) :
    MDiffAt (T% (basisField (I := I) x i)) x :=
  ((contMDiffOn_basisField x i).contMDiffAt ((trivializationAt E (TangentSpace I)
    x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))).mdifferentiableAt
    (by simp)

private lemma basisField_coord_diff [FiniteDimensional ℝ E] {γ : ℝ → M} {t : ℝ}
    (hγ : ContinuousAt γ t) (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ basisField (I := I) (γ t) i (γ r)) (γ t)) t := by
  let e := trivializationAt E (TangentSpace I) (γ t); let b := Module.finBasis ℝ E
  refine (differentiableAt_const (b i)).congr_of_eventuallyEq ?_
  filter_upwards [hγ.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with r hr
  rw [sectionCoord_apply]; exact continuousLinearMapAt_localFrame b hr i

private lemma mdiffAt_fieldCoord [FiniteDimensional ℝ E] {Y : ∀ y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (i : Fin (Module.finrank ℝ E)) :
    MDifferentiableAt I 𝓘(ℝ) (fieldCoord (I := I) x Y i) x := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hY_t := ((e.mdifferentiableAt_totalSpace_iff I (f := T% Y)
    ((e.coe_mem_source).2 hx)).mp hY).2
  exact ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.mdifferentiableAt.comp x
    (hY_t.congr_of_eventuallyEq (Filter.Eventually.mono (e.open_baseSet.mem_nhds hx)
      fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy _))

private lemma diffAt_curveCoord [FiniteDimensional ℝ E] {γ : ℝ → M}
    {V : ∀ r : ℝ, TangentSpace I (γ r)} {t : ℝ}
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (curveCoord (I := I) γ V t i) t :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.differentiableAt.comp t hV

private lemma contDiffAt_curveCoord [FiniteDimensional ℝ E] {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {X : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (i : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (curveCoord (I := I) γ X t₀ i) t₀ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp t₀
    (((contDiffWithinAt_sectionCoord_iff γ X (hγ t₀ ht₀)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mpr (hX t₀ ht₀)).contDiffAt
      (hs.mem_nhds ht₀))

private lemma eventually_eq_sum_basisField_curve [FiniteDimensional ℝ E] {γ : ℝ → M}
    (V : ∀ r : ℝ, TangentSpace I (γ r)) {t : ℝ} (hγ : ContinuousAt γ t) :
    ∀ᶠ r in 𝓝 t, V r = ∑ i : Fin (Module.finrank ℝ E),
      curveCoord (I := I) γ V t i r • basisField (I := I) (γ t) i (γ r) := by
  let e := trivializationAt E (TangentSpace I) (γ t); let b := Module.finBasis ℝ E
  filter_upwards [hγ.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with r hr
  calc V r = e.symmL ℝ (γ r) (sectionCoord ℝ (F := E) γ V (γ t) r) := by
        rw [sectionCoord_apply, e.symmL_continuousLinearMapAt hr]
    _ = e.symmL ℝ (γ r) (∑ i, b.coord i (sectionCoord ℝ (F := E) γ V (γ t) r) • b i) := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ = ∑ i, curveCoord (I := I) γ V t i r • basisField (I := I) (γ t) i (γ r) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, symmL_basis_eq_localFrame b hr i]; rfl

private lemma eq_sum_basisVec_curve [FiniteDimensional ℝ E] {γ : ℝ → M}
    (V : ∀ r : ℝ, TangentSpace I (γ r)) {t : ℝ} (hγ : ContinuousAt γ t) :
    V t = ∑ i : Fin (Module.finrank ℝ E),
      curveCoord (I := I) γ V t i t • basisVec (I := I) (γ t) i := by
  simpa only [basisField_self] using (eventually_eq_sum_basisField_curve V hγ).self_of_nhds

private lemma eventually_eq_sum_basisField_field [FiniteDimensional ℝ E]
    (Y : ∀ y : M, TangentSpace I y) (x : M) :
    ∀ᶠ y in 𝓝 x, Y y = ∑ i : Fin (Module.finrank ℝ E),
      fieldCoord (I := I) x Y i y • basisField (I := I) x i y := by
  let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
  filter_upwards [e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)] with y hy
  calc Y y = e.symmL ℝ y (e.continuousLinearMapAt ℝ y (Y y)) :=
        (e.symmL_continuousLinearMapAt hy (Y y)).symm
    _ = e.symmL ℝ y (∑ i, b.coord i (e.continuousLinearMapAt ℝ y (Y y)) • b i) := by
        simp only [Module.Basis.coord_apply, b.sum_repr]
    _ = ∑ i, fieldCoord (I := I) x Y i y • basisField (I := I) x i y := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, symmL_basis_eq_localFrame b hy i]; rfl

private lemma eq_sum_basisVec_field [FiniteDimensional ℝ E]
    (Y : ∀ y : M, TangentSpace I y) (x : M) :
    Y x = ∑ i : Fin (Module.finrank ℝ E), fieldCoord (I := I) x Y i x • basisVec (I := I) x i := by
  simpa only [basisField_self] using (eventually_eq_sum_basisField_field Y x).self_of_nhds

private lemma alongCurve_eq_sum_basisField [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {γ : ℝ → M}
    {Z : ∀ r : ℝ, TangentSpace I (γ r)} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hZ : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Z (γ t)) t) :
    alongCurve g.leviCivitaConnection γ Z t = ∑ i : Fin (Module.finrank ℝ E),
      (deriv (curveCoord (I := I) γ Z t i) t • basisVec (I := I) (γ t) i +
        curveCoord (I := I) γ Z t i t •
          g.leviCivitaConnection (basisField (I := I) (γ t) i) (γ t) (curveVelocity I γ t)) := by
  rw [alongCurve_congr _ _ _ (eventually_eq_sum_basisField_curve Z hγ.continuousAt),
    alongCurve_sum _ _ Finset.univ _ fun i _ ↦ by
      rw [sectionCoord_fun_smul]
      exact (diffAt_curveCoord hZ i).smul (basisField_coord_diff hγ.continuousAt i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul _ _ _ _ (diffAt_curveCoord hZ i) (basisField_coord_diff hγ.continuousAt i),
    alongCurve_pullback _ _ _ (hasMFDerivAt_curveVelocity hγ) (mdiffAt_basisField (γ t) i),
    basisField_self]

private lemma leviCivitaConnection_eq_sum_basisField [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X : ∀ y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) (w : TangentSpace I x) :
    g.leviCivitaConnection X x w = ∑ i : Fin (Module.finrank ℝ E),
      (mvfderiv I (fieldCoord (I := I) x X i) x w • basisVec (I := I) x i +
        fieldCoord (I := I) x X i x •
          g.leviCivitaConnection (basisField (I := I) x i) x w) := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv
  have heq : ∀ᶠ y in 𝓝 x, X y = (∑ i, fieldCoord (I := I) x X i • basisField (I := I) x i) y :=
    (eventually_eq_sum_basisField_field X x).mono fun y hy ↦ by simpa [Finset.sum_apply] using hy
  have hterm : ∀ i, MDiffAt (T% (fieldCoord (I := I) x X i • basisField (I := I) x i)) x :=
    fun i ↦ (mdiffAt_fieldCoord hX i).smul_section (mdiffAt_basisField x i)
  have hsum : MDiffAt (T% (∑ i, fieldCoord (I := I) x X i • basisField (I := I) x i)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ fieldCoord (I := I) x X i • basisField (I := I) x i)
      (s := Finset.univ) fun i _ ↦ hterm i
  rw [hcov.congr_of_eventuallyEq hX hsum Filter.univ_mem heq,
    TauCeti.Manifold.covariantDerivative_sum hcov (mem_univ x) fun i _ ↦ hterm i]
  simp only [sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcov.leibniz (mdiffAt_basisField x i) (mdiffAt_fieldCoord hX i) (mem_univ x)]
  simp [ContinuousLinearMap.smulRight_apply, basisField_self, add_comm]

private lemma bilinear_sum_expand {V W ι : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b : ι → ℝ) (u v : ι → V) :
    T (∑ i, a i • u i) (∑ j, b j • v j) = ∑ i, ∑ j, (a i * b j) • T (u i) (v j) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

private lemma trilinear_sum_expand {V W ι : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b c : ι → ℝ) (u v w : ι → V) :
    T (∑ i, a i • u i) (∑ j, b j • v j) (∑ k, c k • w k) =
      ∑ i, ∑ j, ∑ k, (a i * b j * c k) • T (u i) (v j) (w k) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hswap : ∀ j, (∑ k, ∑ i, (c k * (b j * a i)) • T (u i) (v j) (w k)) =
      ∑ i, ∑ k, (a i * b j * c k) • T (u i) (v j) (w k) := fun j ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  simp_rw [hswap]; exact Finset.sum_comm

private lemma bilinear_leibniz_cancel {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (e wX wY : ι → V) (P : ι → ι → W) (c c' d d' : ι → ℝ) :
    (∑ i, ∑ j, ((c' i * d j + c i * d' j) • T (e i) (e j) + (c i * d j) • P i j)) -
      T (∑ i, (c' i • e i + c i • wX i)) (∑ j, d j • e j) -
      T (∑ i, c i • e i) (∑ j, (d' j • e j + d j • wY j)) =
      ∑ i, ∑ j, (c i * d j) • (P i j - T (wX i) (e j) - T (e i) (wY j)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, map_add, LinearMap.add_apply, map_add,
    bilinear_sum_expand T, bilinear_sum_expand T, bilinear_sum_expand T, bilinear_sum_expand T]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_smul, smul_sub]; abel

private lemma trilinear_leibniz_cancel {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι] (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (e wX wY wZ : ι → V) (P : ι → ι → ι → W) (a a' c c' d d' : ι → ℝ) :
    (∑ i, ∑ j, ∑ k,
        ((a' i * c j * d k + a i * c' j * d k + a i * c j * d' k) • T (e i) (e j) (e k) +
          (a i * c j * d k) • P i j k)) -
      T (∑ i, (a' i • e i + a i • wX i)) (∑ j, c j • e j) (∑ k, d k • e k) -
      T (∑ i, a i • e i) (∑ j, (c' j • e j + c j • wY j)) (∑ k, d k • e k) -
      T (∑ i, a i • e i) (∑ j, c j • e j) (∑ k, (d' k • e k + d k • wZ k)) =
      ∑ i, ∑ j, ∑ k, (a i * c j * d k) •
        (P i j k - T (wX i) (e j) (e k) - T (e i) (wY j) (e k) - T (e i) (e j) (wZ k)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
    trilinear_sum_expand T, trilinear_sum_expand T, trilinear_sum_expand T,
    trilinear_sum_expand T, trilinear_sum_expand T, trilinear_sum_expand T]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_smul, smul_sub]; abel

private lemma normalAlongCurve_sum_smul [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (f : M → M') (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    {ι : Type*} [Fintype ι] {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    {a : ι → ℝ → ℝ} (ha : ∀ p, DifferentiableAt ℝ (a p) t)
    {W : ι → ∀ y : M, TangentSpace I' (f y)}
    (hW_norm : ∀ p, W p (γ t) ∈ normalSpaceAt I f g' (γ t))
    (hW_md : ∀ p, MDiffAt (fun y ↦ TotalSpace.mk' E' (f y) (W p y)) (γ t))
    {Z : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hZ : ∀ᶠ r in 𝓝 t, Z r = ∑ p : ι, a p r • W p (γ r)) :
    normalAlongCurve f g g' γ Z t = ∑ p : ι,
      (deriv (a p) t • W p (γ t) +
        a p t • normalProj f g g' (γ t)
          (g'.leviCivitaConnection.alongMap I f (W p) (γ t) (curveVelocity I γ t))) := by
  have hWc : ∀ p, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E') (f ∘ γ) (fun r ↦ W p (γ r)) (f (γ t))) t := fun p ↦
    differentiableAt_sectionCoord (f ∘ γ) _ ((hW_md p).comp t hγ)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  simp only [normalAlongCurve_apply]
  rw [alongCurve_congr (γ := f ∘ γ) _ _ hZ,
    alongCurve_sum _ _ Finset.univ _ fun p _ ↦ by
      rw [sectionCoord_fun_smul]; exact (ha p).smul (hWc p), map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [alongCurve_smul _ _ _ _ (ha p) (hWc p), alongCurve_comp_eq_alongMap _ hγ (hW_md p),
    map_add, map_smul, map_smul, normalProj_of_mem_normalSpaceAt f g g' (γ t) (hW_norm p)]

/-- **Equation (2.9) (Canonical covariant derivative of `secondFundamentalForm`)**:
`(∇̃ B)_x(u, v, w) = ∇^⊥_w (B(X, Y)) - B_x(∇_w X, v) - B_x(u, ∇_w Y)`. -/
@[expose] def covDerivSecondFF [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (f : M → M')
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x
            ∑ i, ∑ j, (b.coord i (e.continuousLinearMapAt ℝ x u) *
              b.coord j (e.continuousLinearMapAt ℝ x v)) •
              (normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
                (fun y ↦ secondFundamentalForm f g g' y
                  (e.localFrame (V := TangentSpace I) b i y)
                  (e.localFrame (V := TangentSpace I) b j y)) x w) -
                secondFundamentalForm f g g' x
                  (g.leviCivitaConnection (e.localFrame (V := TangentSpace I) b i) x w)
                  (e.symmL ℝ x (b j)) -
                secondFundamentalForm f g g' x (e.symmL ℝ x (b i))
                  (g.leviCivitaConnection (e.localFrame (V := TangentSpace I) b j) x w))
          map_add' := fun w₁ w₂ ↦ by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_add]
            simp only [map_add, LinearMap.add_apply, smul_add, smul_sub]; abel
          map_smul' := fun c w ↦ by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul]
            simp only [map_smul, LinearMap.smul_apply, smul_sub]; simp_rw [smul_comm _ c] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, mul_add,
          add_smul, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply, Finset.smul_sum, smul_smul, mul_left_comm] }
  map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul, add_smul,
      Finset.sum_add_distrib]
  map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply, Finset.smul_sum, smul_smul, mul_assoc]

private lemma covDerivSecondFF_eq_sum [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (x : M) (u v w : TangentSpace I x) :
    covDerivSecondFF f g g' x u v w =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).coord i
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x u) *
          (Module.finBasis ℝ E).coord j
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v)) •
          (normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ secondFundamentalForm f g g' y
              (basisField (I := I) x i y) (basisField (I := I) x j y)) x w) -
            secondFundamentalForm f g g' x
              (g.leviCivitaConnection (basisField (I := I) x i) x w) (basisVec (I := I) x j) -
            secondFundamentalForm f g g' x
              (basisVec (I := I) x i) (g.leviCivitaConnection (basisField (I := I) x j) x w)) := by
  dsimp only [covDerivSecondFF, basisField, basisVec]; rfl

/-- `covDerivSecondFF` takes values in the normal space `T_x^⊥ M`. -/
theorem covDerivSecondFF_mem_normalSpaceAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) (x : M) (u v w : TangentSpace I x) :
    covDerivSecondFF f g g' x u v w ∈ normalSpaceAt I f g' x := by
  rw [covDerivSecondFF_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ((normalSpaceAt I f g' x).sub_mem
      ((normalSpaceAt I f g' x).sub_mem (normalProj_mem_normalSpaceAt hf x _)
        (secondFundamentalForm_mem_normalSpaceAt hf x _ _))
      (secondFundamentalForm_mem_normalSpaceAt hf x _ _))

/-- Evaluation of `covDerivSecondFF` on vector fields `X, Y` differentiable at `x`. -/
theorem covDerivSecondFF_apply_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {X Y : ∀ y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (w : TangentSpace I x) :
    covDerivSecondFF f g g' x (X x) (Y x) w =
      normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
        (fun y ↦ secondFundamentalForm f g g' y (X y) (Y y)) x w) -
        secondFundamentalForm f g g' x (g.leviCivitaConnection X x w) (Y x) -
        secondFundamentalForm f g g' x (X x) (g.leviCivitaConnection Y x w) := by
  let B := secondFundamentalForm f g g'; let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hBij : ∀ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      MDiffAt (fun y ↦ TotalSpace.mk' E' (f y)
        (B y (basisField (I := I) x p.1 y) (basisField (I := I) x p.2 y))) x := fun p ↦
    ((contMDiffOn_secondFundamentalForm hf e.open_baseSet (contMDiffOn_basisField x p.1)
      (contMDiffOn_basisField x p.2)).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hBij_coord : ∀ i j : Fin (Module.finrank ℝ E),
      MDifferentiableAt I 𝓘(ℝ, E') (sectionCoord ℝ (F := E') f
        (fun y ↦ B y (basisField (I := I) x i y) (basisField (I := I) x j y)) (f x)) x :=
    fun i j ↦ mdiffAt_sectionCoord_of_mdiffAt (hBij (i, j))
  have hmul_md : ∀ i j : Fin (Module.finrank ℝ E), MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ fieldCoord (I := I) x X i y * fieldCoord (I := I) x Y j y) x := fun i j ↦
    (mdiffAt_fieldCoord hX i).mul (mdiffAt_fieldCoord hY j)
  have hBXY_eq : ∀ᶠ y in 𝓝 x, B y (X y) (Y y) =
      ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        (fieldCoord (I := I) x X p.1 y * fieldCoord (I := I) x Y p.2 y) •
          B y (basisField (I := I) x p.1 y) (basisField (I := I) x p.2 y) := by
    filter_upwards [eventually_eq_sum_basisField_field X x,
      eventually_eq_sum_basisField_field Y x] with y hXy hYy
    rw [hXy, hYy, bilinear_sum_expand (B y), Fintype.sum_prod_type]
  have hP : normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
      (fun y ↦ B y (X y) (Y y)) x w) =
      ∑ i, ∑ j, ((mvfderiv I (fieldCoord (I := I) x X i) x w * fieldCoord (I := I) x Y j x +
          fieldCoord (I := I) x X i x * mvfderiv I (fieldCoord (I := I) x Y j) x w) •
        B x (basisVec (I := I) x i) (basisVec (I := I) x j) +
        (fieldCoord (I := I) x X i x * fieldCoord (I := I) x Y j x) •
          normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ B y (basisField (I := I) x i y) (basisField (I := I) x j y)) x w)) := by
    rw [alongMap_congr _ _ _ hBXY_eq,
      alongMap_fun_sum _ _ Finset.univ _ fun p _ ↦ by
        rw [sectionCoord_fun_smul]
        exact (hmul_md p.1 p.2).smul (hBij_coord p.1 p.2),
      sum_apply, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
    rw [alongMap_fun_smul _ _ _ _ (hmul_md i j) (hBij_coord i j),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, basisField_self,
      basisField_self, map_add, map_smul, map_smul,
      normalProj_of_mem_normalSpaceAt f g g' x (secondFundamentalForm_mem_normalSpaceAt hf x _ _)]
    have hm : mvfderiv I (fieldCoord (I := I) x X i * fieldCoord (I := I) x Y j) x w =
        mvfderiv I (fieldCoord (I := I) x X i) x w * fieldCoord (I := I) x Y j x +
          fieldCoord (I := I) x X i x * mvfderiv I (fieldCoord (I := I) x Y j) x w := by
      have h1 : mvfderiv I (fieldCoord (I := I) x X i * fieldCoord (I := I) x Y j) x w =
          fieldCoord (I := I) x X i x * mvfderiv I (fieldCoord (I := I) x Y j) x w +
            fieldCoord (I := I) x Y j x * mvfderiv I (fieldCoord (I := I) x X i) x w :=
        DFunLike.congr_fun
          ((mdiffAt_fieldCoord hX i).hasMFDerivAt.mul
            (mdiffAt_fieldCoord hY j).hasMFDerivAt).mfderiv w
      exact h1.trans ((add_comm _ _).trans (congrArg (· + _) (mul_comm _ _)))
    rw [show (fun y ↦ fieldCoord (I := I) x X i y * fieldCoord (I := I) x Y j y) =
        fieldCoord (I := I) x X i * fieldCoord (I := I) x Y j from rfl, hm, add_comm]
  rw [hP, leviCivitaConnection_eq_sum_basisField g hX w,
    leviCivitaConnection_eq_sum_basisField g hY w]
  nth_rw 2 [eq_sum_basisVec_field Y x]; nth_rw 2 [eq_sum_basisVec_field X x]
  rw [bilinear_leibniz_cancel (B x), covDerivSecondFF_eq_sum]; rfl

/-- Smoothness of `covDerivSecondFF` applied to `C^∞` vector fields on an open set `U ⊆ M`. -/
theorem contMDiffOn_covDerivSecondFF [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {U : Set M} (hU : IsOpen U)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    ContMDiffOn I (I'.prod 𝓘(ℝ, E')) ∞
      (fun x ↦ TotalSpace.mk' E' (f x) (covDerivSecondFF f g g' x (X x) (Y x) (Z x))) U := by
  have : g'.leviCivitaConnection.ContMDiffCovariantDerivative ∞ :=
    g'.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hf_sm := contMDiff_of_isometry hf
  have h1 := contMDiffOn_normalProj (g := g) (g' := g') hf_sm hU
    (contMDiffOn_alongMap g'.leviCivitaConnection
      hU hf_sm.contMDiffOn (contMDiffOn_secondFundamentalForm hf hU hX hY) hZ)
  have hDX : CMDiff[U] ∞ (T% (fun x ↦ g.leviCivitaConnection X x (Z x))) :=
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl hU hX).clm_bundle_apply hZ
  have hDY : CMDiff[U] ∞ (T% (fun x ↦ g.leviCivitaConnection Y x (Z x))) :=
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl hU hY).clm_bundle_apply hZ
  have h2 := contMDiffOn_secondFundamentalForm hf hU hDX hY
  have h3 := contMDiffOn_secondFundamentalForm hf hU hX hDY
  intro x hx; have hxU := hU.mem_nhds hx
  refine ((contMDiffAt_sub_section
    (contMDiffAt_sub_section ((h1 x hx).contMDiffAt hxU) ((h2 x hx).contMDiffAt hxU))
    ((h3 x hx).contMDiffAt hxU)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hxU fun y hy ↦ ?_)).contMDiffWithinAt
  have hyU := hU.mem_nhds hy
  rw [covDerivSecondFF_apply_eq hf (((hX y hy).contMDiffAt hyU).mdifferentiableAt (by simp))
    (((hY y hy).contMDiffAt hyU).mdifferentiableAt (by simp)) (Z y)]

/-- Smoothness of `r ↦ covDerivSecondFF f g g' (γ r) (X r) (Y r) (Z r)` along `γ` on open `s`. -/
theorem contMDiffOn_covDerivSecondFF_alongCurve [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {X Y Z : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r))
        (covDerivSecondFF f g g' (γ r) (X r) (Y r) (Z r))) s := by
  intro t₀ ht₀; refine ContMDiffAt.contMDiffWithinAt ?_
  have hx₀ : γ t₀ ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hγ_at := (hγ t₀ ht₀).contMDiffAt (hs.mem_nhds ht₀)
  refine contMDiffAt_sum_smul_alongCurve
    (ι := Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
    ((contMDiff_of_isometry hf).contMDiffAt.comp t₀ hγ_at)
    (a := fun p r ↦ curveCoord (I := I) γ X t₀ p.1 r *
      curveCoord (I := I) γ Y t₀ p.2.1 r * curveCoord (I := I) γ Z t₀ p.2.2 r)
    (W := fun p r ↦ covDerivSecondFF f g g' (γ r)
      (basisField (I := I) (γ t₀) p.1 (γ r)) (basisField (I := I) (γ t₀) p.2.1 (γ r))
      (basisField (I := I) (γ t₀) p.2.2 (γ r)))
    (fun p ↦ ((contDiffAt_curveCoord hs hγ hX ht₀ p.1).mul
      (contDiffAt_curveCoord hs hγ hY ht₀ p.2.1)).mul (contDiffAt_curveCoord hs hγ hZ ht₀ p.2.2))
    (fun p ↦ ((contMDiffOn_covDerivSecondFF hf
      (trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet
      (contMDiffOn_basisField (γ t₀) p.1) (contMDiffOn_basisField (γ t₀) p.2.1)
      (contMDiffOn_basisField (γ t₀) p.2.2)).contMDiffAt
      ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds hx₀)).comp t₀ hγ_at) ?_
  filter_upwards [eventually_eq_sum_basisField_curve X hγ_at.continuousAt,
    eventually_eq_sum_basisField_curve Y hγ_at.continuousAt,
    eventually_eq_sum_basisField_curve Z hγ_at.continuousAt] with r hXr hYr hZr
  rw [hXr, hYr, hZr, trilinear_sum_expand (covDerivSecondFF f g g' (γ r)), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type]

/-- Coordinate differentiability of `r ↦ covDerivSecondFF f g g' (γ r) (X r) (Y r) (Z r)`. -/
theorem differentiableAt_sectionCoord_covDerivSecondFF [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {X Y Z : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) s)
    {t : ℝ} (ht : t ∈ s) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E') (f ∘ γ)
      (fun r ↦ covDerivSecondFF f g g' (γ r) (X r) (Y r) (Z r)) (f (γ t))) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht
    (contMDiffOn_covDerivSecondFF_alongCurve hf hs hγ hX hY hZ)

/-- **Equation (2.9) along a curve**:
`covDerivSecondFFAlongCurve f g g' B γ X Y t = DB (γ t) (X t) (Y t) (curveVelocity I γ t)`. -/
theorem covDerivSecondFFAlongCurve_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M']
    (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {X Y : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    {t : ℝ} (ht : t ∈ s) :
    covDerivSecondFFAlongCurve f g g' (secondFundamentalForm f g g') γ X Y t =
      covDerivSecondFF f g g' (γ t) (X t) (Y t) (curveVelocity I γ t) := by
  let x := γ t; let B := secondFundamentalForm f g g'
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hX_c := differentiableAt_sectionCoord_of_contMDiffOn hs ht hX
  have hY_c := differentiableAt_sectionCoord_of_contMDiffOn hs ht hY
  have hBXY_eq : ∀ᶠ r in 𝓝 t, B (γ r) (X r) (Y r) =
      ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        (curveCoord (I := I) γ X t p.1 r * curveCoord (I := I) γ Y t p.2 r) •
          B (γ r) (basisField (I := I) x p.1 (γ r)) (basisField (I := I) x p.2 (γ r)) := by
    filter_upwards [eventually_eq_sum_basisField_curve X hγ_at.continuousAt,
      eventually_eq_sum_basisField_curve Y hγ_at.continuousAt] with r hXr hYr
    rw [hXr, hYr, bilinear_sum_expand (B (γ r)), Fintype.sum_prod_type]
  have hN := normalAlongCurve_sum_smul f g g' hγ_at
    (W := fun (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) y ↦
      B y (basisField (I := I) x p.1 y) (basisField (I := I) x p.2 y))
    (fun p ↦ (diffAt_curveCoord hX_c p.1).mul (diffAt_curveCoord hY_c p.2))
    (fun p ↦ secondFundamentalForm_mem_normalSpaceAt hf x _ _)
    (fun p ↦ ((contMDiffOn_secondFundamentalForm hf e.open_baseSet (contMDiffOn_basisField x p.1)
      (contMDiffOn_basisField x p.2)).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)) hBXY_eq
  rw [Fintype.sum_prod_type] at hN
  have hN' : normalAlongCurve f g g' γ (fun r ↦ B (γ r) (X r) (Y r)) t =
      ∑ i, ∑ j, ((deriv (curveCoord (I := I) γ X t i) t * curveCoord (I := I) γ Y t j t +
          curveCoord (I := I) γ X t i t * deriv (curveCoord (I := I) γ Y t j) t) •
        B x (basisVec (I := I) x i) (basisVec (I := I) x j) +
        (curveCoord (I := I) γ X t i t * curveCoord (I := I) γ Y t j t) •
          normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ B y (basisField (I := I) x i y) (basisField (I := I) x j y)) x
            (curveVelocity I γ t))) := by
    rw [hN]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
    have hdm : deriv (curveCoord (I := I) γ X t i * curveCoord (I := I) γ Y t j) t =
        deriv (curveCoord (I := I) γ X t i) t * curveCoord (I := I) γ Y t j t +
          curveCoord (I := I) γ X t i t * deriv (curveCoord (I := I) γ Y t j) t :=
      deriv_mul (diffAt_curveCoord hX_c i) (diffAt_curveCoord hY_c j)
    rw [hdm, basisField_self, basisField_self]; rfl
  rw [covDerivSecondFFAlongCurve_apply, hN',
    alongCurve_eq_sum_basisField g hγ_at hX_c, alongCurve_eq_sum_basisField g hγ_at hY_c]
  nth_rw 1 [eq_sum_basisVec_curve Y hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve X hγ_at.continuousAt]
  rw [bilinear_leibniz_cancel (B x), covDerivSecondFF_eq_sum]
  simp only [curveCoord, sectionCoord_apply]; rfl

/-- **Equation (2.11)**: Metric-adjointness of `(∇̃_{γ'} A^ξ)(Y)` along a curve `γ`:
`g((∇̃_{γ'} A^ξ)(Y), Z) = g'(DB(Y, Z, γ'), ξ)`. -/
theorem inner_covDerivShapeOperatorAlongCurve_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {ξ : ∀ r : ℝ, TangentSpace I' (f (γ r))}
    (hξ_norm : ∀ r ∈ s, ξ r ∈ normalSpaceAt I f g' (γ r))
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) (I'.prod 𝓘(ℝ, E')) ∞
      (fun r ↦ TotalSpace.mk' E' (f (γ r)) (ξ r)) s)
    {Y Z : ∀ r : ℝ, TangentSpace I (γ r)}
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) s)
    {t : ℝ} (ht : t ∈ s) :
    g (γ t) (covDerivShapeOperatorAlongCurve f g g' (secondFundamentalForm f g g') γ ξ Y t)
        (Z t) =
      g' (f (γ t))
        (covDerivSecondFF f g g' (γ t) (Y t) (Z t) (curveVelocity I γ t)) (ξ t) := by
  let B := secondFundamentalForm f g g'
  have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hfγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I' (f ∘ γ) t :=
    (contMDiff_of_isometry hf).contMDiffAt.mdifferentiableAt (by simp) |>.comp t hγ_at
  have hfun : (fun r ↦ g (γ r) (shapeOperator f g g' B (γ r) (ξ r) (Y r)) (Z r)) =
      fun r ↦ g' (f (γ r)) (B (γ r) (Y r) (Z r)) (ξ r) :=
    funext fun r ↦ inner_shapeOperator_eq f g g' B (γ r) (ξ r) (Y r) (Z r)
  have hd_lhs :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.deriv_apply_alongCurve hγ_at
      (differentiableAt_sectionCoord_shapeOperator_along hf hs hγ hξ hY ht)
      (differentiableAt_sectionCoord_of_contMDiffOn hs ht hZ)
  have hd_rhs :=
    g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.deriv_apply_alongCurve hfγ_at
      (differentiableAt_sectionCoord_secondFundamentalForm hf hs hγ hY hZ ht)
      (differentiableAt_sectionCoord_of_contMDiffOn hs ht hξ)
  have hderiv : deriv (fun r ↦ g (γ r) (shapeOperator f g g' B (γ r) (ξ r) (Y r)) (Z r)) t =
      deriv (fun r ↦ g' (f (γ r)) (B (γ r) (Y r) (Z r)) (ξ r)) t := by
    rw [hfun]
  rw [hd_lhs, inner_shapeOperator_eq] at hderiv
  dsimp only [Function.comp_apply] at hd_rhs
  rw [hd_rhs] at hderiv
  have h1 : g' (f (γ t)) (B (γ t) (Y t) (Z t)) (normalAlongCurve f g g' γ ξ t) =
      g' (f (γ t)) (B (γ t) (Y t) (Z t)) (alongCurve g'.leviCivitaConnection (f ∘ γ) ξ t) := by
    rw [g'.apply_comm, normalAlongCurve_apply, inner_normalProj_eq_of_mem_normalSpaceAt f g g' (γ t)
      _ (secondFundamentalForm_mem_normalSpaceAt hf (γ t) (Y t) (Z t)), g'.apply_comm]
  have h2 : g' (f (γ t)) (normalAlongCurve f g g' γ (fun r ↦ B (γ r) (Y r) (Z r)) t) (ξ t) =
      g' (f (γ t)) (alongCurve g'.leviCivitaConnection (f ∘ γ)
        (fun r ↦ B (γ r) (Y r) (Z r)) t) (ξ t) := by
    rw [normalAlongCurve_apply,
      inner_normalProj_eq_of_mem_normalSpaceAt f g g' (γ t) _ (hξ_norm t ht)]
  rw [covDerivShapeOperatorAlongCurve_apply, map_sub, sub_apply, map_sub, sub_apply,
    inner_shapeOperator_eq, inner_shapeOperator_eq, h1,
    ← covDerivSecondFFAlongCurve_eq hf hs hγ hY hZ ht, covDerivSecondFFAlongCurve_apply,
    map_sub, sub_apply, map_sub, sub_apply, h2]
  linarith

/-- **Equation (2.10) (Canonical second covariant derivative of `secondFundamentalForm`)**. -/
@[expose] def covDeriv2SecondFF [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (f : M → M')
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) :=
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x
  let P (i j k : Fin (Module.finrank ℝ E)) :
      TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) :=
    { toFun := fun w₂ ↦
        normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
          (fun y ↦ covDerivSecondFF f g g' y
            (e.localFrame (V := TangentSpace I) b i y)
            (e.localFrame (V := TangentSpace I) b j y)
            (e.localFrame (V := TangentSpace I) b k y)) x w₂) -
        covDerivSecondFF f g g' x
          (g.leviCivitaConnection (e.localFrame (V := TangentSpace I) b i) x w₂)
          (e.symmL ℝ x (b j)) (e.symmL ℝ x (b k)) -
        covDerivSecondFF f g g' x (e.symmL ℝ x (b i))
          (g.leviCivitaConnection (e.localFrame (V := TangentSpace I) b j) x w₂)
          (e.symmL ℝ x (b k)) -
        covDerivSecondFF f g g' x (e.symmL ℝ x (b i)) (e.symmL ℝ x (b j))
          (g.leviCivitaConnection (e.localFrame (V := TangentSpace I) b k) x w₂)
      map_add' := fun w₂ w₂' ↦ by
        simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun c w₂ ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_sub] }
  { toFun := fun u ↦
      { toFun := fun v ↦
          { toFun := fun w₁ ↦
              { toFun := fun w₂ ↦ ∑ i, ∑ j, ∑ k,
                  (b.coord i (e.continuousLinearMapAt ℝ x u) *
                    b.coord j (e.continuousLinearMapAt ℝ x v) *
                    b.coord k (e.continuousLinearMapAt ℝ x w₁)) • P i j k w₂
                map_add' := fun w₂ w₂' ↦ by
                  simp only [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                    Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [map_add, smul_add]
                map_smul' := fun c w₂ ↦ by
                  simp only [RingHom.id_apply, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                    Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [map_smul, smul_comm _ c] }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, mul_add,
                add_smul, Finset.sum_add_distrib]
            map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
                smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
              simp_rw [mul_left_comm (_ * _ : ℝ) c] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
            mul_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
            RingHom.id_apply, Finset.smul_sum, smul_smul]
          simp_rw [mul_left_comm (_ : ℝ) c, mul_assoc c] }
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul, add_smul,
        Finset.sum_add_distrib]
    map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
        RingHom.id_apply, Finset.smul_sum, smul_smul, mul_assoc] }

private lemma covDeriv2SecondFF_eq_sum [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (x : M) (u v w₁ w₂ : TangentSpace I x) :
    covDeriv2SecondFF f g g' x u v w₁ w₂ =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).coord i
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x u) *
          (Module.finBasis ℝ E).coord j
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v) *
          (Module.finBasis ℝ E).coord k
            ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w₁)) •
          (normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
            (fun y ↦ covDerivSecondFF f g g' y
              (basisField (I := I) x i y) (basisField (I := I) x j y)
              (basisField (I := I) x k y)) x w₂) -
            covDerivSecondFF f g g' x
              (g.leviCivitaConnection (basisField (I := I) x i) x w₂)
              (basisVec (I := I) x j) (basisVec (I := I) x k) -
            covDerivSecondFF f g g' x (basisVec (I := I) x i)
              (g.leviCivitaConnection (basisField (I := I) x j) x w₂)
              (basisVec (I := I) x k) -
            covDerivSecondFF f g g' x (basisVec (I := I) x i) (basisVec (I := I) x j)
              (g.leviCivitaConnection (basisField (I := I) x k) x w₂)) := by
  dsimp only [covDeriv2SecondFF, basisField, basisVec]; rfl

/-- **Equation (2.10) along a curve**:
`∇^⊥_{γ'} (DB(X, Y, Z)) - DB(∇_{γ'} X, Y, Z) - DB(X, ∇_{γ'} Y, Z) - DB(X, Y, ∇_{γ'} Z) =
  D2B(X, Y, Z, γ')`. -/
theorem covDeriv2SecondFFAlongCurve_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) {s : Set ℝ} (hs : IsOpen s)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) {X Y Z : ∀ r : ℝ, TangentSpace I (γ r)}
    (hX : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (X r)) s)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Y r)) s)
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) s)
    {t : ℝ} (ht : t ∈ s) :
    normalAlongCurve f g g' γ
        (fun r ↦ covDerivSecondFF f g g' (γ r) (X r) (Y r) (Z r)) t -
      covDerivSecondFF f g g' (γ t) (alongCurve g.leviCivitaConnection γ X t) (Y t) (Z t) -
      covDerivSecondFF f g g' (γ t) (X t) (alongCurve g.leviCivitaConnection γ Y t) (Z t) -
      covDerivSecondFF f g g' (γ t) (X t) (Y t) (alongCurve g.leviCivitaConnection γ Z t) =
    covDeriv2SecondFF f g g' (γ t) (X t) (Y t) (Z t) (curveVelocity I γ t) := by
  let x := γ t; let DB := covDerivSecondFF f g g'
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp)
  have hX_c := differentiableAt_sectionCoord_of_contMDiffOn hs ht hX
  have hY_c := differentiableAt_sectionCoord_of_contMDiffOn hs ht hY
  have hZ_c := differentiableAt_sectionCoord_of_contMDiffOn hs ht hZ
  let Idx := Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)
  have hDBXYZ_eq : ∀ᶠ r in 𝓝 t, DB (γ r) (X r) (Y r) (Z r) =
      ∑ p : Idx, (curveCoord (I := I) γ X t p.1 r * curveCoord (I := I) γ Y t p.2.1 r *
        curveCoord (I := I) γ Z t p.2.2 r) • DB (γ r) (basisField (I := I) x p.1 (γ r))
          (basisField (I := I) x p.2.1 (γ r)) (basisField (I := I) x p.2.2 (γ r)) := by
    filter_upwards [eventually_eq_sum_basisField_curve X hγ_at.continuousAt,
      eventually_eq_sum_basisField_curve Y hγ_at.continuousAt,
      eventually_eq_sum_basisField_curve Z hγ_at.continuousAt] with r hXr hYr hZr
    rw [hXr, hYr, hZr, trilinear_sum_expand (DB (γ r)), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type]
  have hN := normalAlongCurve_sum_smul f g g' hγ_at
    (W := fun (p : Idx) y ↦ DB y (basisField (I := I) x p.1 y)
      (basisField (I := I) x p.2.1 y) (basisField (I := I) x p.2.2 y))
    (fun p ↦ ((diffAt_curveCoord hX_c p.1).mul (diffAt_curveCoord hY_c p.2.1)).mul
      (diffAt_curveCoord hZ_c p.2.2))
    (fun p ↦ covDerivSecondFF_mem_normalSpaceAt hf x _ _ _)
    (fun p ↦ ((contMDiffOn_covDerivSecondFF hf e.open_baseSet (contMDiffOn_basisField x p.1)
      (contMDiffOn_basisField x p.2.1) (contMDiffOn_basisField x p.2.2)).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)) hDBXYZ_eq
  rw [Fintype.sum_prod_type] at hN
  have hN' : normalAlongCurve f g g' γ (fun r ↦ DB (γ r) (X r) (Y r) (Z r)) t =
      ∑ i, ∑ j, ∑ k,
        ((deriv (curveCoord (I := I) γ X t i) t * curveCoord (I := I) γ Y t j t *
            curveCoord (I := I) γ Z t k t +
          curveCoord (I := I) γ X t i t * deriv (curveCoord (I := I) γ Y t j) t *
            curveCoord (I := I) γ Z t k t +
          curveCoord (I := I) γ X t i t * curveCoord (I := I) γ Y t j t *
            deriv (curveCoord (I := I) γ Z t k) t) •
          DB x (basisVec (I := I) x i) (basisVec (I := I) x j) (basisVec (I := I) x k) +
          (curveCoord (I := I) γ X t i t * curveCoord (I := I) γ Y t j t *
            curveCoord (I := I) γ Z t k t) •
            normalProj f g g' x (g'.leviCivitaConnection.alongMap I f
              (fun y ↦ DB y (basisField (I := I) x i y) (basisField (I := I) x j y)
                (basisField (I := I) x k y)) x (curveVelocity I γ t))) := by
    rw [hN]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only
    have hda := diffAt_curveCoord hX_c i; have hdc := diffAt_curveCoord hY_c j
    have hdd := diffAt_curveCoord hZ_c k
    have hdm : deriv (curveCoord (I := I) γ X t i * curveCoord (I := I) γ Y t j *
        curveCoord (I := I) γ Z t k) t =
        (deriv (curveCoord (I := I) γ X t i) t * curveCoord (I := I) γ Y t j t +
          curveCoord (I := I) γ X t i t * deriv (curveCoord (I := I) γ Y t j) t) *
          curveCoord (I := I) γ Z t k t +
        curveCoord (I := I) γ X t i t * curveCoord (I := I) γ Y t j t *
          deriv (curveCoord (I := I) γ Z t k) t := by
      rw [deriv_mul (hda.mul hdc) hdd, deriv_mul hda hdc]; rfl
    rw [hdm, basisField_self, basisField_self, basisField_self]
    congr 1; congr 1; ring
  rw [hN', alongCurve_eq_sum_basisField g hγ_at hX_c,
    alongCurve_eq_sum_basisField g hγ_at hY_c, alongCurve_eq_sum_basisField g hγ_at hZ_c]
  nth_rw 1 [eq_sum_basisVec_curve Y hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve Z hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve X hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve Z hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve X hγ_at.continuousAt]
  nth_rw 1 [eq_sum_basisVec_curve Y hγ_at.continuousAt]
  rw [trilinear_leibniz_cancel (DB x), covDeriv2SecondFF_eq_sum]
  simp only [curveCoord, sectionCoord_apply]; rfl

/-- The canonical `covDerivSecondFF` and `covDeriv2SecondFF` satisfy `HasSecondFFCovDerivsOn`. -/
theorem hasSecondFFCovDerivsOn_secondFundamentalForm [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f)
    {s : Set ℝ} (hs : IsOpen s) :
    HasSecondFFCovDerivsOn f g g' (secondFundamentalForm f g g')
      (covDerivSecondFF f g g') (covDeriv2SecondFF f g g') s :=
  ⟨fun _ _ _ hγ hX hY _ ht ↦ covDerivSecondFFAlongCurve_eq hf hs hγ hX hY ht,
   fun _ _ _ hγ hX hY _ ht ↦ covDeriv2SecondFFAlongCurve_eq hf hs hγ hX hY
     (contMDiffOn_totalSpaceMk_curveVelocity hs hγ) ht⟩

/-- The canonical `covDerivSecondFF` and `covDeriv2SecondFF` satisfy `HasSecondFFCovDerivs`. -/
theorem hasSecondFFCovDerivs_secondFundamentalForm [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space M'] (hf : IsSemiRiemannianIsometricImmersion g g' f) :
    HasSecondFFCovDerivs f g g' (secondFundamentalForm f g g')
      (covDerivSecondFF f g g') (covDeriv2SecondFF f g g') :=
  hasSecondFFCovDerivsOn_secondFundamentalForm hf isOpen_univ

end SecondFFCovDerivs

end Papers.arxiv_2511_16267
