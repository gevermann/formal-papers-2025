module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Thuillier, "Meshing method to build a
   centrosymmetric matrix to solve partial differential equations on an irreducible domain
   including a planar symmetry", arXiv:2503.08227 (v1), https://arxiv.org/abs/2503.08227v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_08227.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Symmetry Meshing, Continuous PDE Equivariance, and Neighbor-Star FDM Centrosymmetry

Formalizes Sections 1, 2, and 4 of T. Thuillier (`arXiv:2503.08227v1`) atop
`Papers.arxiv_2503_08227.Defs`: planar reflection geometry, centrosymmetric mesh numbering
(including `dist_mesh_rev` and `angle_mesh_rev`), continuous PDE `\eqref{eq:partial}` and Neumann
BC equivariance, neighbor-star FDM stencil centrosymmetry and Good-decoupled linear system
solvability, and the `\eqref{eq:centrosym}` index counterexample and sharp repair.
-/

public section

namespace Papers.arxiv_2503_08227

open scoped EuclideanGeometry Matrix RealInnerProductSpace Topology

/-! ### 1. Planar reflection geometry and strict half-space separation -/

section PlanarSymmetry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- `planeReflection p₀ ν` is an involution: `σ_Π (σ_Π x) = x`. -/
@[simp]
theorem planeReflection_planeReflection [FiniteDimensional ℝ V] (p₀ : P) (ν : V) (x : P) :
    planeReflection p₀ ν (planeReflection p₀ ν x) = x := by
  let _ := nonempty_symmetryPlane p₀ ν
  rw [planeReflection_def]; exact EuclideanGeometry.reflection_reflection (symmetryPlane p₀ ν) x

/-- `planeReflection p₀ ν` is its own inverse. -/
@[simp]
theorem planeReflection_symm [FiniteDimensional ℝ V] (p₀ : P) (ν : V) :
    (planeReflection p₀ ν).symm = planeReflection p₀ ν := by
  let _ := nonempty_symmetryPlane p₀ ν
  rw [planeReflection_def]; exact EuclideanGeometry.reflection_symm (symmetryPlane p₀ ν)

/-- `planeReflection p₀ ν` is involutive as a function `P → P`. -/
theorem planeReflection_involutive [FiniteDimensional ℝ V] (p₀ : P) (ν : V) :
    Function.Involutive (planeReflection p₀ ν) :=
  planeReflection_planeReflection p₀ ν

/-- Fixed-point characterization of `planeReflection p₀ ν`: `σ_Π x = x ↔ x ∈ Π`. -/
theorem planeReflection_eq_self_iff [FiniteDimensional ℝ V] (p₀ : P) (ν : V) (x : P) :
    planeReflection p₀ ν x = x ↔ x ∈ symmetryPlane p₀ ν := by
  let _ := nonempty_symmetryPlane p₀ ν
  rw [planeReflection_def]; exact EuclideanGeometry.reflection_eq_self_iff x

/-- Reflecting across `symmetryPlane p₀ ν` negates the signed normal coordinate `⟪x -ᵥ p₀, ν⟫`. -/
theorem planeReflection_signed_coord [FiniteDimensional ℝ V] (p₀ : P) (ν : V) (x : P) :
    ⟪planeReflection p₀ ν x -ᵥ p₀, ν⟫ = -⟪x -ᵥ p₀, ν⟫ := by
  let _ := nonempty_symmetryPlane p₀ ν
  rw [planeReflection_def, EuclideanGeometry.reflection_apply_of_mem _ _
    (self_mem_symmetryPlane p₀ ν), vadd_vsub]
  have hdir : (symmetryPlane p₀ ν).direction = (Submodule.span ℝ {ν})ᗮ := by
    rw [symmetryPlane_def, AffineSubspace.direction_mk']
  rw [Submodule.reflection_apply, inner_sub_left, two_smul, inner_add_left]
  have hproj : ⟪(symmetryPlane p₀ ν).direction.starProjection (x -ᵥ p₀), ν⟫ = 0 := by
    have hmem : (symmetryPlane p₀ ν).direction.starProjection (x -ᵥ p₀) ∈
        (Submodule.span ℝ {ν})ᗮ := hdir ▸ Submodule.coe_mem _
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  rw [hproj]; ring

/-- Any two points strictly on the same open half-space `0 < ⟪· -ᵥ p₀, ν⟫` lie off `Π`
(`M_n ∩ Π = ∅`) and cannot coincide with reflected images (`M_n ≠ P_m`). -/
theorem strictHalfSpace_disjoint_plane_and_reflection [FiniteDimensional ℝ V] (p₀ : P) (ν : V)
    {x y : P} (hx : 0 < ⟪x -ᵥ p₀, ν⟫) (hy : 0 < ⟪y -ᵥ p₀, ν⟫) :
    x ∉ symmetryPlane p₀ ν ∧ x ≠ planeReflection p₀ ν y := by
  refine ⟨by rw [mem_symmetryPlane_iff]; exact hx.ne', fun hxy ↦ ?_⟩
  have h1 : 0 < ⟪x -ᵥ p₀, ν⟫ := hx
  rw [hxy, planeReflection_signed_coord] at h1; linarith

private lemma linearIsometryEquiv_involutive_of_pt (p₀ : P) (σ : P ≃ᵃⁱ[ℝ] P)
    (hσ : Function.Involutive σ) : Function.Involutive σ.linearIsometryEquiv := fun w ↦ by
  calc σ.linearIsometryEquiv (σ.linearIsometryEquiv w)
      = σ.linearIsometryEquiv (σ (w +ᵥ p₀) -ᵥ σ p₀) := by simp
    _ = σ (σ (w +ᵥ p₀)) -ᵥ σ (σ p₀) := by simp
    _ = (w +ᵥ p₀) -ᵥ p₀ := by rw [hσ (w +ᵥ p₀), hσ p₀]
    _ = w := vadd_vsub w p₀

/-- The linear part `(planeReflection p₀ ν).linearIsometryEquiv` is involutive on `V`. -/
theorem linearIsometryEquiv_planeReflection_involutive [FiniteDimensional ℝ V] (p₀ : P) (ν : V) :
    Function.Involutive (planeReflection p₀ ν).linearIsometryEquiv :=
  linearIsometryEquiv_involutive_of_pt p₀ (planeReflection p₀ ν)
    (planeReflection_involutive p₀ ν)

end PlanarSymmetry

/-! ### 2. Centrosymmetric mesh numbering and Euclidean invariant preservation -/

section CentrosymMesh

/-- Evaluation of `centrosymMesh` on the paired mirror index `(inl n).rev`, matching
Eq. `\eqref{eq:centrosym}` (`M'_{N'+1-n} = P_n` with `N' = 2N`). -/
theorem centrosymMesh_inr_rev {P : Type*} {N : ℕ} (σ : P → P) (half : Fin N → P) (n : Fin N) :
    centrosymMesh σ half (Matrix.evenBlockEquiv N (Sum.inl n)).rev = σ (half n) := by
  rw [Matrix.rev_evenBlockEquiv_inl, centrosymMesh_inr, Fin.rev_rev]

/-- Under an involutive symmetry `σ`, `centrosymMesh σ half` satisfies `M i.rev = σ (M i)`. -/
@[simp]
theorem centrosymMesh_rev {P : Type*} {N : ℕ} {σ : P → P} (hσ : Function.Involutive σ)
    (half : Fin N → P) (i : Fin (2 * N)) :
    centrosymMesh σ half i.rev = σ (centrosymMesh σ half i) := by
  obtain ⟨si, rfl⟩ := (Matrix.evenBlockEquiv N).surjective i
  rcases si with n | n
  · rw [centrosymMesh_inr_rev, centrosymMesh_inl]
  · rw [Matrix.rev_evenBlockEquiv_inr, centrosymMesh_inl, centrosymMesh_inr]
    exact (hσ (half n.rev)).symm

/-- If `half : Fin N → P` is injective and lies strictly on one side of `symmetryPlane p₀ ν`,
then `centrosymMesh (planeReflection p₀ ν) half` is injective (`2N` distinct mesh nodes). -/
theorem centrosymMesh_injective {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P] {N : ℕ}
    (p₀ : P) (ν : V) {half : Fin N → P} (hinj : Function.Injective half)
    (hside : ∀ n : Fin N, 0 < ⟪half n -ᵥ p₀, ν⟫) :
    Function.Injective (centrosymMesh (planeReflection p₀ ν) half) := by
  intro i j hij
  obtain ⟨si, rfl⟩ := (Matrix.evenBlockEquiv N).surjective i
  obtain ⟨sj, rfl⟩ := (Matrix.evenBlockEquiv N).surjective j
  rcases si with a | a <;> rcases sj with b | b
  · simp only [centrosymMesh_inl] at hij; rw [hinj hij]
  · simp only [centrosymMesh_inl, centrosymMesh_inr] at hij
    exact False.elim
      ((strictHalfSpace_disjoint_plane_and_reflection p₀ ν (hside a) (hside b.rev)).2 hij)
  · simp only [centrosymMesh_inl, centrosymMesh_inr] at hij
    exact False.elim
      ((strictHalfSpace_disjoint_plane_and_reflection p₀ ν (hside b) (hside a.rev)).2 hij.symm)
  · simp only [centrosymMesh_inr] at hij
    rw [Fin.rev_inj.mp (hinj ((planeReflection p₀ ν).injective hij))]

/-- **Section 4 Condition (v) Necessity**: if `half n ∈ symmetryPlane p₀ ν`, then
`centrosymMesh (planeReflection p₀ ν) half` collides at `n` and its mirror index. -/
theorem not_centrosymMesh_injective_of_mem_symmetryPlane {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (p₀ : P) (ν : V) {half : Fin N → P} {n : Fin N}
    (hon : half n ∈ symmetryPlane p₀ ν) :
    ¬ Function.Injective (centrosymMesh (planeReflection p₀ ν) half) := by
  intro hinj
  have hEq : centrosymMesh (planeReflection p₀ ν) half (Matrix.evenBlockEquiv N (Sum.inl n)) =
      centrosymMesh (planeReflection p₀ ν) half (Matrix.evenBlockEquiv N (Sum.inl n)).rev := by
    rw [centrosymMesh_inl, centrosymMesh_inr_rev, (planeReflection_eq_self_iff p₀ ν _).mpr hon]
  have hIdx := hinj hEq; rw [Matrix.rev_evenBlockEquiv_inl] at hIdx
  exact Sum.inl_ne_inr ((Matrix.evenBlockEquiv N).injective hIdx)

/-- **Section 4 Condition (v)**: if every half-mesh node lies strictly in the open half-space
`0 < ⟪half n -ᵥ p₀, ν⟫`, then no node of `centrosymMesh (planeReflection p₀ ν) half` lies on
`symmetryPlane p₀ ν` (`M_i ∉ Π`). -/
theorem centrosymMesh_notMem_symmetryPlane {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (p₀ : P) (ν : V) {half : Fin N → P}
    (hside : ∀ n : Fin N, 0 < ⟪half n -ᵥ p₀, ν⟫) (i : Fin (2 * N)) :
    centrosymMesh (planeReflection p₀ ν) half i ∉ symmetryPlane p₀ ν := by
  obtain ⟨si, rfl⟩ := (Matrix.evenBlockEquiv N).surjective i
  rcases si with n | n
  · rw [centrosymMesh_inl, mem_symmetryPlane_iff]
    exact (hside n).ne'
  · rw [centrosymMesh_inr, mem_symmetryPlane_iff, planeReflection_signed_coord]
    exact neg_ne_zero.mpr (hside n.rev).ne'

section Conservation

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- An affine-isometry-equivariant mesh preserves pairwise Euclidean distances under `Fin.rev`. -/
theorem dist_mesh_rev {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P) {M : Fin (2 * N) → P}
    (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i)) (i j : Fin (2 * N)) :
    dist (M i.rev) (M j.rev) = dist (M i) (M j) := by rw [hM i, hM j, σ.dist_map]

/-- An affine-isometry-equivariant mesh preserves unoriented Euclidean angles under `Fin.rev`. -/
theorem angle_mesh_rev {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P) {M : Fin (2 * N) → P}
    (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i)) (i j k : Fin (2 * N)) :
    ∠ (M i.rev) (M j.rev) (M k.rev) = ∠ (M i) (M j) (M k) := by
  rw [hM i, hM j, hM k]; exact σ.toAffineIsometry.angle_map (M i) (M j) (M k)

/-- An affine-isometry-equivariant mesh preserves difference-vector inner products under
`Fin.rev`. -/
theorem inner_vsub_mesh_rev {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P) {M : Fin (2 * N) → P}
    (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i)) (i j k l : Fin (2 * N)) :
    ⟪M i.rev -ᵥ M j.rev, M k.rev -ᵥ M l.rev⟫ = ⟪M i -ᵥ M j, M k -ᵥ M l⟫ := by
  have hv : ∀ a b : P, σ a -ᵥ σ b = σ.linearIsometryEquiv (a -ᵥ b) := fun a b ↦ by simp
  rw [hM i, hM j, hM k, hM l, hv, hv]; exact σ.linearIsometryEquiv.inner_map_map _ _

end Conservation

end CentrosymMesh

/-! ### 3. Continuous PDE `\eqref{eq:partial}` & Neumann BC equivariance -/

section ContinuousPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_affineIsometryEquiv (σ : E ≃ᵃⁱ[ℝ] E) (x : E) :
    HasFDerivAt (fun y ↦ σ y)
      σ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  let L := σ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hadd := (ContinuousLinearMap.hasFDerivAt (f := L) (x := x)).add_const (σ 0)
  convert hadd using 1
  ext y
  simpa [L] using σ.map_vadd 0 y

/-- Gradient chain rule for an involutive affine isometry `σ : E ≃ᵃⁱ[ℝ] E`: if `f` has gradient
`g` at `σ x`, then `f ∘ σ` has gradient `σ.linearIsometryEquiv g` at `x`. -/
theorem hasGradientAt_comp_affineIsometryEquiv (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {f : E → ℝ} {g : E} {x : E}
    (hf : HasGradientAt f g (σ x)) :
    HasGradientAt (fun y ↦ f (σ y)) (σ.linearIsometryEquiv g) x := by
  have hcomp : HasFDerivAt (fun y ↦ f (σ y))
      ((InnerProductSpace.toDual ℝ E g).comp
        σ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    HasFDerivAt.comp x hf.hasFDerivAt (hasFDerivAt_affineIsometryEquiv σ x)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Function.comp_apply]
  have hlin_inv := linearIsometryEquiv_involutive_of_pt 0 σ hσ
  calc ⟪σ.linearIsometryEquiv g, v⟫
      = ⟪σ.linearIsometryEquiv (σ.linearIsometryEquiv g), σ.linearIsometryEquiv v⟫ :=
        (σ.linearIsometryEquiv.inner_map_map _ _).symm
    _ = ⟪g, σ.linearIsometryEquiv v⟫ := by rw [hlin_inv g]

/-- Equivalence between `coordSecondOrderPDE` (`\eqref{eq:partial}`) in an orthonormal basis `b`
and the basis-free trace operator `pdeSecondOrderOp`. -/
theorem coordSecondOrderPDE_eq_pdeSecondOrderOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (a : E → E →ₗ[ℝ] E) (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x) :
    coordSecondOrderPDE b a f x = pdeSecondOrderOp a f x := by
  classical
  have hf_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg_eq : gradient f = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) := by
    ext1 y; apply (InnerProductSpace.toDual ℝ E).injective; ext v
    rw [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      inner_gradient_left]
  have hg_diff : DifferentiableAt ℝ (gradient f) x :=
    hg_eq ▸ (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x
      hf_fderiv
  have hderiv : ∀ i j : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) x (b i) = ⟪fderiv ℝ (gradient f) x (b i), b j⟫ := by
    intro i j
    have heq : (fun y ↦ fderiv ℝ f y (b j)) =
        fun y ↦ (InnerProductSpace.toDual ℝ E (b j)) (gradient f y) :=
      funext fun y ↦ by rw [← inner_gradient_left, real_inner_comm]; rfl
    have hcomp := (ContinuousLinearMap.hasFDerivAt (f := InnerProductSpace.toDual ℝ E (b j))).comp
      x hg_diff.hasFDerivAt
    have hfderiv : fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) x =
        (InnerProductSpace.toDual ℝ E (b j)).comp (fderiv ℝ (gradient f) x) := by
      rw [heq]; exact hcomp.fderiv
    rw [hfderiv]; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  change (∑ i : ι, ∑ j : ι, ⟪a x (b j), b i⟫ * fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) x (b i)) =
    LinearMap.trace ℝ E ((a x).comp (fderiv ℝ (gradient f) x).toLinearMap)
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    Function.comp_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  have hrepr : fderiv ℝ (gradient f) x (b i) =
      ∑ j : ι, ⟪b j, fderiv ℝ (gradient f) x (b i)⟫ • b j :=
    (b.sum_repr' (fderiv ℝ (gradient f) x (b i))).symm
  conv_lhs => rw [hrepr, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, hderiv i j, real_inner_comm (b i) (a x (b j)),
    real_inner_comm (b j) (fderiv ℝ (gradient f) x (b i)), mul_comm]

/-- Reflection equivariance of `pdeSecondOrderOp`: if `σ` is an involutive affine isometry and
`a` is `σ`-equivariant, then `pdeSecondOrderOp a (f ∘ σ) x = pdeSecondOrderOp a f (σ x)`. -/
theorem pdeSecondOrderOp_comp_affineIsometryEquiv (σ : E ≃ᵃⁱ[ℝ] E) (hσ : Function.Involutive σ)
    {a : E → E →ₗ[ℝ] E}
    (ha : ∀ y v, a (σ y) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a y v))
    {f : E → ℝ} {x : E} (hf : ∀ᶠ y in 𝓝 (σ x), DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) (σ x)) :
    pdeSecondOrderOp a (fun y ↦ f (σ y)) x = pdeSecondOrderOp a f (σ x) := by
  let L := σ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_inv : Function.Involutive σ.linearIsometryEquiv :=
    linearIsometryEquiv_involutive_of_pt 0 σ hσ
  have hf_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (σ y) := σ.continuous.continuousAt.tendsto hf
  have hg_comp_ev : gradient (fun z ↦ f (σ z)) =ᶠ[𝓝 x] fun y ↦ L (gradient f (σ y)) :=
    hf_x.mono fun y hy ↦ (hasGradientAt_comp_affineIsometryEquiv σ hσ hy.hasGradientAt).gradient
  have hL_fderiv : fderiv ℝ (fun y ↦ L (gradient f (σ y))) x =
      L.comp ((fderiv ℝ (gradient f) (σ x)).comp L) :=
    ((ContinuousLinearMap.hasFDerivAt (f := L)).comp x
      (HasFDerivAt.comp x hg.hasFDerivAt (hasFDerivAt_affineIsometryEquiv σ x))).fderiv
  have ha_conj : (a x).comp (fderiv ℝ (gradient (fun y ↦ f (σ y))) x).toLinearMap =
      σ.linearIsometryEquiv.toLinearEquiv.conj
        ((a (σ x)).comp (fderiv ℝ (gradient f) (σ x)).toLinearMap) := by
    ext v
    rw [hg_comp_ev.fderiv_eq, hL_fderiv]
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    have hsymm : σ.linearIsometryEquiv.symm v = σ.linearIsometryEquiv v :=
      σ.linearIsometryEquiv.symm_apply_eq.mpr (hL_inv v).symm
    change a x (L (fderiv ℝ (gradient f) (σ x) (L v))) =
      σ.linearIsometryEquiv (a (σ x) (fderiv ℝ (gradient f) (σ x) (σ.linearIsometryEquiv.symm v)))
    rw [hsymm]
    let w := fderiv ℝ (gradient f) (σ x) (σ.linearIsometryEquiv v)
    calc a x (L w) = σ.linearIsometryEquiv (σ.linearIsometryEquiv (a x (L w))) := (hL_inv _).symm
      _ = σ.linearIsometryEquiv (a (σ x) (σ.linearIsometryEquiv (L w))) :=
          congrArg σ.linearIsometryEquiv (ha x (L w)).symm
      _ = σ.linearIsometryEquiv (a (σ x) w) := by
        rw [show σ.linearIsometryEquiv (L w) = w from hL_inv w]
  change LinearMap.trace ℝ E ((a x).comp (fderiv ℝ (gradient (fun y ↦ f (σ y))) x).toLinearMap) =
    LinearMap.trace ℝ E ((a (σ x)).comp (fderiv ℝ (gradient f) (σ x)).toLinearMap)
  rw [ha_conj, LinearMap.trace_conj']

/-- Reflection equivariance of `neumannBCOp`: if `n` is `σ`-equivariant and `f` is
differentiable at `σ x`, then `neumannBCOp n (fun y ↦ f (σ y)) x = neumannBCOp n f (σ x)`. -/
theorem neumannBCOp_comp_affineIsometryEquiv (σ : E ≃ᵃⁱ[ℝ] E) (hσ : Function.Involutive σ)
    {n : E → E} (hn : ∀ y, n (σ y) = σ.linearIsometryEquiv (n y))
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f (σ x)) :
    neumannBCOp n (fun y ↦ f (σ y)) x = neumannBCOp n f (σ x) := by
  have hgrad : gradient (fun y ↦ f (σ y)) x = σ.linearIsometryEquiv (gradient f (σ x)) :=
    (hasGradientAt_comp_affineIsometryEquiv σ hσ hf.hasGradientAt).gradient
  have hlin_inv := linearIsometryEquiv_involutive_of_pt 0 σ hσ
  have hn_x : n x = σ.linearIsometryEquiv (n (σ x)) := by rw [hn x, hlin_inv (n x)]
  change ⟪gradient (fun y ↦ f (σ y)) x, n x⟫ = ⟪gradient f (σ x), n (σ x)⟫
  rw [hgrad, hn_x, σ.linearIsometryEquiv.inner_map_map]

/-- Full reflection equivariance of the continuous BVP (`pdeSecondOrderOp a f = g` on `Ω`,
`f = c` on `Γ_D`, `neumannBCOp n f = q` on `Γ_N`) vs `f ∘ σ` with `(g ∘ σ, c ∘ σ, q ∘ σ)`. -/
theorem pde_reflection_solution_equivariance (σ : E ≃ᵃⁱ[ℝ] E) (hσ : Function.Involutive σ)
    {Ω Γ_D Γ_N : Set E} (hΩ : σ '' Ω = Ω) (hΓD : σ '' Γ_D = Γ_D) (hΓN : σ '' Γ_N = Γ_N)
    {a : E → E →ₗ[ℝ] E}
    (ha : ∀ y v, a (σ y) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a y v))
    {n : E → E} (hn : ∀ y, n (σ y) = σ.linearIsometryEquiv (n y))
    {f g c q : E → ℝ}
    (hf_pde : ∀ x ∈ Ω, (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hf_N : ∀ x ∈ Γ_N, DifferentiableAt ℝ f x) :
    ((∀ x ∈ Ω, pdeSecondOrderOp a f x = g x) ∧
      (∀ x ∈ Γ_D, f x = c x) ∧ (∀ x ∈ Γ_N, neumannBCOp n f x = q x)) ↔
    ((∀ x ∈ Ω, pdeSecondOrderOp a (fun y ↦ f (σ y)) x = g (σ x)) ∧
      (∀ x ∈ Γ_D, f (σ x) = c (σ x)) ∧
      (∀ x ∈ Γ_N, neumannBCOp n (fun y ↦ f (σ y)) x = q (σ x))) := by
  have hmem : ∀ {S : Set E}, σ '' S = S → ∀ x, σ x ∈ S ↔ x ∈ S := fun {S} hS x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ hS ▸ ⟨x, hx, rfl⟩⟩
    have hx' : σ (σ x) ∈ σ '' S := ⟨σ x, hx, rfl⟩
    rwa [hσ x, hS] at hx'
  have hmemΩ := hmem hΩ; have hmemD := hmem hΓD; have hmemN := hmem hΓN
  constructor
  · rintro ⟨hpde, hD, hN⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ hD (σ x) ((hmemD x).mpr hx), fun x hx ↦ ?_⟩
    · have hsx := (hmemΩ x).mpr hx
      rw [pdeSecondOrderOp_comp_affineIsometryEquiv σ hσ ha (hf_pde _ hsx).1 (hf_pde _ hsx).2]
      exact hpde (σ x) hsx
    · have hsx := (hmemN x).mpr hx
      rw [neumannBCOp_comp_affineIsometryEquiv σ hσ hn (hf_N _ hsx)]
      exact hN (σ x) hsx
  · rintro ⟨hpde, hD, hN⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hcomp := hpde (σ x) ((hmemΩ x).mpr hx)
      have h1 : ∀ᶠ y in 𝓝 (σ (σ x)), DifferentiableAt ℝ f y := by simpa [hσ x] using (hf_pde x hx).1
      have h2 : DifferentiableAt ℝ (gradient f) (σ (σ x)) := by simpa [hσ x] using (hf_pde x hx).2
      rw [pdeSecondOrderOp_comp_affineIsometryEquiv σ hσ ha h1 h2, hσ x] at hcomp; exact hcomp
    · have h := hD (σ x) ((hmemD x).mpr hx); rwa [hσ x] at h
    · have h := hN (σ x) ((hmemN x).mpr hx)
      have hdiff : DifferentiableAt ℝ f (σ (σ x)) := by rw [hσ x]; exact hf_N x hx
      rw [neumannBCOp_comp_affineIsometryEquiv σ hσ hn hdiff, hσ x] at h; exact h

end ContinuousPDE

/-! ### 4. Neighbor-star FDM stencil centrosymmetry and linear system decoupling -/

section NeighborStarFDM

private lemma erase_map_rev {N : ℕ} {s t : Finset (Fin (2 * N))} (i : Fin (2 * N))
    (hs : s = t.map Fin.revPerm.toEmbedding) :
    s.erase i.rev = (t.erase i).map Fin.revPerm.toEmbedding := by
  ext k
  simp only [hs, Finset.mem_erase, ne_eq, Finset.mem_map, Fin.revPerm_apply,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hki, m, hm, rfl⟩
    exact ⟨m, ⟨fun hmi ↦ hki (congrArg Fin.rev hmi), hm⟩, rfl⟩
  · rintro ⟨m, ⟨hmi, hm⟩, rfl⟩
    exact ⟨Fin.rev_inj.ne.mpr hmi, m, hm, rfl⟩

/-- **Section 2 Lemma (Neighbor-star off-diagonal invariance)**:
Under `σ`-equivariant `(M, a, n)` and `Fin.rev`-equivariant `nbr`, `neighborStarOffDiag`
satisfies `(i.rev, j.rev) = (i, j)`. -/
theorem neighborStarOffDiag_rev {V P R : Type*} [Zero R]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P) {M : Fin (2 * N) → P}
    (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i))
    {nbr : Fin (2 * N) → Finset (Fin (2 * N))}
    (hnbr : ∀ i : Fin (2 * N), nbr i.rev = (nbr i).map Fin.revPerm.toEmbedding)
    {a : P → V →ₗ[ℝ] V}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {n : P → V} (hn : ∀ x, n (σ x) = σ.linearIsometryEquiv (n x))
    (φ : ℝ → ℝ → ℝ → ℝ → R) (i j : Fin (2 * N)) :
    neighborStarOffDiag M nbr a n φ i.rev j.rev = neighborStarOffDiag M nbr a n φ i j := by
  have herase : (nbr i.rev).erase i.rev = ((nbr i).erase i).map Fin.revPerm.toEmbedding :=
    erase_map_rev i (hnbr i)
  have hmem : j.rev ∈ (nbr i.rev).erase i.rev ↔ j ∈ (nbr i).erase i := by
    rw [herase]
    simp only [Finset.mem_map, Fin.revPerm_apply, Equiv.toEmbedding_apply, Fin.rev_inj,
      exists_eq_right]
  change (if j.rev ∈ (nbr i.rev).erase i.rev then
      φ (dist (M i.rev) (M j.rev)) ⟪a (M i.rev) (M j.rev -ᵥ M i.rev), M j.rev -ᵥ M i.rev⟫
        ⟪M j.rev -ᵥ M i.rev, n (M i.rev)⟫ (∑ k ∈ (nbr i.rev).erase i.rev,
          ∠ (M j.rev) (M i.rev) (M k))
    else 0) =
    if j ∈ (nbr i).erase i then
      φ (dist (M i) (M j)) ⟪a (M i) (M j -ᵥ M i), M j -ᵥ M i⟫ ⟪M j -ᵥ M i, n (M i)⟫
        (∑ k ∈ (nbr i).erase i, ∠ (M j) (M i) (M k))
    else 0
  by_cases hj : j ∈ (nbr i).erase i
  · have hjrev : j.rev ∈ (nbr i.rev).erase i.rev := hmem.mpr hj
    simp only [hj, hjrev, ↓reduceIte]
    have hv : M j.rev -ᵥ M i.rev = σ.linearIsometryEquiv (M j -ᵥ M i) := by
      rw [hM j, hM i]; simp
    have ha_inner :
        ⟪a (M i.rev) (M j.rev -ᵥ M i.rev), M j.rev -ᵥ M i.rev⟫ =
          ⟪a (M i) (M j -ᵥ M i), M j -ᵥ M i⟫ := by
      rw [hv, hM i, ha (M i) (M j -ᵥ M i), σ.linearIsometryEquiv.inner_map_map]
    have hn_inner : ⟪M j.rev -ᵥ M i.rev, n (M i.rev)⟫ = ⟪M j -ᵥ M i, n (M i)⟫ := by
      rw [hv, hM i, hn (M i), σ.linearIsometryEquiv.inner_map_map]
    have hsum :
        ∑ k ∈ (nbr i.rev).erase i.rev, ∠ (M j.rev) (M i.rev) (M k) =
          ∑ k ∈ (nbr i).erase i, ∠ (M j) (M i) (M k) := by
      rw [herase, Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ ↦ angle_mesh_rev σ hM j i k
    rw [dist_mesh_rev σ hM i j, ha_inner, hn_inner, hsum]
  · have hjrev : j.rev ∉ (nbr i.rev).erase i.rev := fun h ↦ hj (hmem.mp h)
    simp [hj, hjrev]

/-- **Section 2 Theorem (Neighbor-star FDM stencil centrosymmetry)**:
Under `σ`-equivariant `(M, nbr, a, n)` and `IsSymmetricBCType τ`, the discretization matrix
`neighborStarStencilMatrix M τ nbr a n φ diagInv` is centrosymmetric. -/
theorem neighborStarStencilMatrix_isCentrosymmetric {V P R : Type*} [Ring R]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P) {M : Fin (2 * N) → P}
    (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i))
    {τ : Fin (2 * N) → BoundaryCondType} (hτ : IsSymmetricBCType τ)
    {nbr : Fin (2 * N) → Finset (Fin (2 * N))}
    (hnbr : ∀ i : Fin (2 * N), nbr i.rev = (nbr i).map Fin.revPerm.toEmbedding)
    {a : P → V →ₗ[ℝ] V}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {n : P → V} (hn : ∀ x, n (σ x) = σ.linearIsometryEquiv (n x))
    (φ : ℝ → ℝ → ℝ → ℝ → R) (diagInv : ℝ → ℝ → ℝ → BoundaryCondType → R) :
    (neighborStarStencilMatrix M τ nbr a n φ diagInv).IsCentrosymmetric := by
  rw [isSymmetricBCType_def] at hτ
  intro i j
  change (if τ i = BoundaryCondType.dirichlet then if i = j then 1 else 0
    else if i = j then
      diagInv (LinearMap.trace ℝ V (a (M i))) ⟪a (M i) (n (M i)), n (M i)⟫ ‖n (M i)‖ (τ i) -
        ∑ k ∈ (nbr i).erase i, neighborStarOffDiag M nbr a n φ i k
    else neighborStarOffDiag M nbr a n φ i j) =
    if τ i.rev = BoundaryCondType.dirichlet then if i.rev = j.rev then 1 else 0
    else if i.rev = j.rev then
      diagInv (LinearMap.trace ℝ V (a (M i.rev))) ⟪a (M i.rev) (n (M i.rev)), n (M i.rev)⟫
        ‖n (M i.rev)‖ (τ i.rev) -
        ∑ k ∈ (nbr i.rev).erase i.rev, neighborStarOffDiag M nbr a n φ i.rev k
    else neighborStarOffDiag M nbr a n φ i.rev j.rev
  simp only [hτ i, Fin.rev_inj]
  by_cases hdir : τ i = BoundaryCondType.dirichlet
  · simp [hdir]
  · simp only [hdir, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have htr : LinearMap.trace ℝ V (a (M i.rev)) = LinearMap.trace ℝ V (a (M i)) := by
        have hconj : a (M i.rev) = σ.linearIsometryEquiv.toLinearEquiv.conj (a (M i)) := by
          ext v; rw [hM i]; simp only [LinearEquiv.conj_apply]
          calc a (σ (M i)) v
              = a (σ (M i)) (σ.linearIsometryEquiv (σ.linearIsometryEquiv.symm v)) := by simp
            _ = σ.linearIsometryEquiv (a (M i) (σ.linearIsometryEquiv.symm v)) := ha _ _
        rw [hconj, LinearMap.trace_conj']
      have hnn : ⟪a (M i.rev) (n (M i.rev)), n (M i.rev)⟫ = ⟪a (M i) (n (M i)), n (M i)⟫ := by
        rw [hM i, hn (M i), ha (M i) (n (M i)), σ.linearIsometryEquiv.inner_map_map]
      have hnorm : ‖n (M i.rev)‖ = ‖n (M i)‖ := by
        rw [hM i, hn (M i), σ.linearIsometryEquiv.norm_map]
      have hsum : ∑ k ∈ (nbr i.rev).erase i.rev, neighborStarOffDiag M nbr a n φ i.rev k =
          ∑ k ∈ (nbr i).erase i, neighborStarOffDiag M nbr a n φ i k := by
        rw [erase_map_rev i (hnbr i), Finset.sum_map]
        exact Finset.sum_congr rfl fun k _ ↦ neighborStarOffDiag_rev σ hM hnbr ha hn φ i k
      rw [htr, hnn, hnorm, hsum]
    · simp only [hij, ↓reduceIte]; exact (neighborStarOffDiag_rev σ hM hnbr ha hn φ i j).symm

/-- **Sections 1–2 Theorem (Neighbor-star PDE linear system `A X = b` with arbitrary RHS)**:
Over `[Field K]` (`(2 : K) ≠ 0`), when `A = neighborStarStencilMatrix M τ nbr a n φ diagInv`
is invertible and `(M, τ, nbr, a, n)` are `σ`-symmetric, for arbitrary `(c, q, g, neumannRHS)`:
(1) `A` and `A⁻¹` are centrosymmetric, (2) `A *ᵥ X = b` has unique solution `X = A⁻¹ *ᵥ b`, and
(3) `A *ᵥ X = b` decouples equivalently into half-size `N × N` systems in `B + C` and
`B - C`. -/
theorem neighborStarStencilMatrix_system_arbitrary_rhs {V P K : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Field K] (h2 : (2 : K) ≠ 0) {N : ℕ} (σ : P ≃ᵃⁱ[ℝ] P)
    {M : Fin (2 * N) → P} (hM : ∀ i : Fin (2 * N), M i.rev = σ (M i))
    {τ : Fin (2 * N) → BoundaryCondType} (hτ : IsSymmetricBCType τ)
    {nbr : Fin (2 * N) → Finset (Fin (2 * N))}
    (hnbr : ∀ i : Fin (2 * N), nbr i.rev = (nbr i).map Fin.revPerm.toEmbedding)
    {a : P → V →ₗ[ℝ] V}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {n : P → V} (hn : ∀ x, n (σ x) = σ.linearIsometryEquiv (n x))
    (φ : ℝ → ℝ → ℝ → ℝ → K) (diagInv : ℝ → ℝ → ℝ → BoundaryCondType → K)
    (hUnit : IsUnit (neighborStarStencilMatrix M τ nbr a n φ diagInv))
    (c q : Fin (2 * N) → K) (g : P → K) (neumannRHS : K → K → K) :
    let A := neighborStarStencilMatrix M τ nbr a n φ diagInv
    let b := pdeLinearSystemRHS M τ c q g neumannRHS
    let B := centrosymBlockB A
    let C := centrosymBlockC A
    A.IsCentrosymmetric ∧ A⁻¹.IsCentrosymmetric ∧ (∃! X : Fin (2 * N) → K, A *ᵥ X = b) ∧
      (∀ X : Fin (2 * N) → K, A *ᵥ X = b ↔
        (B + C) *ᵥ (Matrix.evenVecTop X + Matrix.evenVecBotRev X) =
            Matrix.evenVecTop b + Matrix.evenVecBotRev b ∧
          (B - C) *ᵥ (Matrix.evenVecTop X - Matrix.evenVecBotRev X) =
            Matrix.evenVecTop b - Matrix.evenVecBotRev b) := by
  intro A b B C
  have hCent : A.IsCentrosymmetric :=
    neighborStarStencilMatrix_isCentrosymmetric σ hM hτ hnbr ha hn φ diagInv
  have hRep : A = Matrix.goodBlockMatrix B C := Matrix.goodBlockMatrix_toBlocks hCent
  have hUnitDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  refine ⟨hCent, Matrix.isCentrosymmetric_inv hCent, ⟨A⁻¹ *ᵥ b, ?_, fun Y hY ↦ ?_⟩, fun X ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hUnitDet, Matrix.one_mulVec]
  · calc Y = (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) K) *ᵥ Y := (Matrix.one_mulVec Y).symm
      _ = (A⁻¹ * A) *ᵥ Y := by rw [Matrix.nonsing_inv_mul A hUnitDet]
      _ = A⁻¹ *ᵥ (A *ᵥ Y) := (Matrix.mulVec_mulVec Y A⁻¹ A).symm
      _ = A⁻¹ *ᵥ b := by rw [hY]
  · conv_lhs => rw [hRep]
    exact @Matrix.goodBlockMatrix_mulVec_iff N K _ (invertibleOfNonzero h2) B C X b

end NeighborStarFDM

/-! ### 5. Eq. `\eqref{eq:centrosym}` counterexample and sharp repair -/

section EqCentrosymAndWitness

/-- **Source note 1 — counterexample and sharp repair for `\eqref{eq:centrosym}` (line 189)**:
on `N = 2` (`Fin 4`) with `σ x = -x` and `half = ![1, 2]`:
(a) requiring both `M n = half n` and `M (N - 1 - n) = σ (half n)` is inconsistent;
(b) the overwritten mesh placing `σ (half (N - 1 - idx))` in `0..N-1` fails both
`M i.rev = σ (M i)` and injectivity; and
(c) `centrosymMesh σ half` satisfies `M (inl n) = half n`, `M (inl n).rev = σ (half n)`,
`Function.Injective M`, and `∀ i, M i.rev = σ (M i)`. -/
theorem eq_centrosym_printed_index_counterexample :
    let σ : ℝ → ℝ := fun x ↦ -x
    let half : Fin 2 → ℝ := ![1, 2]
    let M_printed : Fin 4 → ℝ := fun idx ↦
      if h : (idx : ℕ) < 2 then σ (half (Fin.rev ⟨idx, h⟩)) else 0
    let M_repaired := centrosymMesh σ half
    (¬ ∃ M : Fin 4 → ℝ,
        (∀ n : Fin 2, M (Fin.castAdd 2 n) = half n) ∧
          (∀ n : Fin 2, M (Fin.castAdd 2 n.rev) = σ (half n))) ∧
      ((∃ i : Fin 4, M_printed i.rev ≠ σ (M_printed i)) ∧ ¬ Function.Injective M_printed) ∧
      ((∀ n : Fin 2, M_repaired (Matrix.evenBlockEquiv 2 (Sum.inl n)) = half n) ∧
        (∀ n : Fin 2, M_repaired (Matrix.evenBlockEquiv 2 (Sum.inl n)).rev = σ (half n)) ∧
        Function.Injective M_repaired ∧
        (∀ i : Fin 4, M_repaired i.rev = σ (M_repaired i))) := by
  intro σ half M_printed M_repaired
  refine ⟨?_, ⟨⟨0, ?_⟩, ?_⟩, fun n ↦ centrosymMesh_inl σ half n,
    fun n ↦ centrosymMesh_inr_rev σ half n, ?_,
    fun i ↦ centrosymMesh_rev (fun x ↦ neg_neg x) half i⟩
  · rintro ⟨M, h1, h2⟩
    have ha := h1 0; have hb := h2 1
    have hidx : (Fin.castAdd 2 (1 : Fin 2).rev : Fin 4) = Fin.castAdd 2 (0 : Fin 2) := by decide
    rw [hidx, ha] at hb; norm_num [half, σ] at hb
  · simp [M_printed, σ, half]
  · intro hinj
    have h23 : M_printed 2 = M_printed 3 := by simp [M_printed]
    exact absurd (hinj h23) (by decide)
  · intro i j hij
    have h0 : M_repaired 0 = 1 := centrosymMesh_inl σ half 0
    have h1 : M_repaired 1 = 2 := centrosymMesh_inl σ half 1
    have h2 : M_repaired 2 = -2 := by
      dsimp only [M_repaired]
      rw [show (2 : Fin 4) = Matrix.evenBlockEquiv 2 (Sum.inr 0) by decide, centrosymMesh_inr]
      simp [σ, half]
    have h3 : M_repaired 3 = -1 := by
      dsimp only [M_repaired]
      rw [show (3 : Fin 4) = Matrix.evenBlockEquiv 2 (Sum.inr 1) by decide, centrosymMesh_inr]
      simp [σ, half]
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp only [Fin.reduceFinMk] at hij; linarith)

end EqCentrosymAndWitness

end Papers.arxiv_2503_08227
