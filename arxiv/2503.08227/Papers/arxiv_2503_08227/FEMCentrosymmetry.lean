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

public import Papers.arxiv_2503_08227.SymmetryMeshing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite Element Centrosymmetry, Elementwise Assembly, and 3D Non-Vacuity Witness

Formalizes the finite-element (FEM) centrosymmetry theorems, elementwise mesh assembly across
symmetric element partitions, `Π`-overlapping symmetric prisms in 3D Euclidean space, and an
unconditional non-degenerate joint PDE/FDM/FEM non-vacuity witness for T. Thuillier
(`arXiv:2503.08227v1`).
-/

public section

namespace Papers.arxiv_2503_08227

open scoped EuclideanGeometry Matrix RealInnerProductSpace
open MeasureTheory

/-! ### 1. FEM mass, stiffness, Dirichlet, and reaction-diffusion centrosymmetry -/

section FEMCentrosymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma femMassMatrix_image_rev {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E) {ψ : Fin (2 * N) → E → ℝ}
    (hψ : ∀ i x, ψ i.rev x = ψ i (σ x)) (S : Set E) (i j : Fin (2 * N)) :
    femMassMatrix (σ '' S) ψ i j = femMassMatrix S ψ i.rev j.rev := by
  have hmp : MeasurePreserving σ volume volume := AffineIsometryEquiv.measurePreserving σ
  have hemb : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  change (∫ y in σ '' S, ψ j y * ψ i y) = ∫ x in S, ψ j.rev x * ψ i.rev x
  rw [hmp.setIntegral_image_emb hemb (fun y ↦ ψ j y * ψ i y) S]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hψ j x, hψ i x]

/-- **Section 2 Theorem (FEM mass matrix centrosymmetry)**:
If `σ` is an involutive affine isometry preserving `Ω` (`σ '' Ω = Ω`) and the basis functions
satisfy `ψ i.rev x = ψ i (σ x)`, then `femMassMatrix Ω ψ` is centrosymmetric. -/
theorem femMassMatrix_isCentrosymmetric {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {Ω : Set E} (hΩ : σ '' Ω = Ω)
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x)) :
    (femMassMatrix Ω ψ).IsCentrosymmetric := by
  intro i j
  have hmem : σ ⁻¹' Ω = Ω := by
    ext x
    rw [Set.mem_preimage]
    constructor
    · intro hx
      have hx' : σ (σ x) ∈ σ '' Ω := ⟨σ x, hx, rfl⟩
      rwa [hσ x, hΩ] at hx'
    · intro hx
      rw [← hΩ]
      exact ⟨x, hx, rfl⟩
  have hmp : MeasurePreserving σ volume volume := AffineIsometryEquiv.measurePreserving σ
  have hemb : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  change (∫ x in Ω, ψ j x * ψ i x) = ∫ x in Ω, ψ j.rev x * ψ i.rev x
  simp_rw [hψ j, hψ i]
  rw [← hmp.setIntegral_preimage_emb hemb (fun y ↦ ψ j y * ψ i y) Ω, hmem]

private lemma femStiffnessMatrix_image_rev {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x)) (S : Set E)
    (hdiff : ∀ i, ∀ᵐ y ∂(volume.restrict (σ '' S)), DifferentiableAt ℝ (ψ i) y)
    (i j : Fin (2 * N)) :
    femStiffnessMatrix (σ '' S) a ψ i j = femStiffnessMatrix S a ψ i.rev j.rev := by
  have hmp : MeasurePreserving σ volume volume := AffineIsometryEquiv.measurePreserving σ
  have hemb : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  have hmpS : MeasurePreserving σ (volume.restrict S) (volume.restrict (σ '' S)) :=
    hmp.restrict_image_emb hemb S
  have hdi : ∀ᵐ x ∂(volume.restrict S), DifferentiableAt ℝ (ψ i) (σ x) :=
    hmpS.quasiMeasurePreserving.ae (hdiff i)
  have hdj : ∀ᵐ x ∂(volume.restrict S), DifferentiableAt ℝ (ψ j) (σ x) :=
    hmpS.quasiMeasurePreserving.ae (hdiff j)
  have hψ_rev : ∀ k : Fin (2 * N), ψ k.rev = fun y ↦ ψ k (σ y) := fun k ↦ funext (hψ k)
  change (∫ y in σ '' S, ⟪a y (gradient (ψ j) y), gradient (ψ i) y⟫) =
    ∫ x in S, ⟪a x (gradient (ψ j.rev) x), gradient (ψ i.rev) x⟫
  rw [hmp.setIntegral_image_emb hemb (fun y ↦ ⟪a y (gradient (ψ j) y), gradient (ψ i) y⟫) S]
  refine integral_congr_ae ?_
  filter_upwards [hdi, hdj] with x hxi hxj
  have hgi : gradient (ψ i.rev) x = σ.linearIsometryEquiv (gradient (ψ i) (σ x)) := by
    rw [hψ_rev i]
    exact (hasGradientAt_comp_affineIsometryEquiv σ hσ hxi.hasGradientAt).gradient
  have hgj : gradient (ψ j.rev) x = σ.linearIsometryEquiv (gradient (ψ j) (σ x)) := by
    rw [hψ_rev j]
    exact (hasGradientAt_comp_affineIsometryEquiv σ hσ hxj.hasGradientAt).gradient
  have hax :
      a x (σ.linearIsometryEquiv (gradient (ψ j) (σ x))) =
        σ.linearIsometryEquiv (a (σ x) (gradient (ψ j) (σ x))) := by
    have h := ha (σ x) (gradient (ψ j) (σ x))
    rwa [hσ x] at h
  rw [hgi, hgj, hax, σ.linearIsometryEquiv.inner_map_map]

/-- **Section 2 Theorem (FEM stiffness matrix centrosymmetry)**:
Under `σ`-invariant `Ω`, `σ`-equivariant diffusion tensor `a`, and `σ`-paired differentiable basis
functions `ψ`, the FEM stiffness matrix `femStiffnessMatrix Ω a ψ` is centrosymmetric. -/
theorem femStiffnessMatrix_isCentrosymmetric {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {Ω : Set E} (hΩ : σ '' Ω = Ω) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x))
    (hdiff : ∀ i, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (ψ i) x) :
    (femStiffnessMatrix Ω a ψ).IsCentrosymmetric := by
  intro i j
  have hdiff' : ∀ k, ∀ᵐ y ∂(volume.restrict (σ '' Ω)), DifferentiableAt ℝ (ψ k) y := by
    simpa [hΩ] using hdiff
  have h := femStiffnessMatrix_image_rev σ hσ ha hψ Ω hdiff' i j
  simpa [hΩ] using h

/-- **Section 2 Theorem (Dirichlet-constrained FEM stiffness matrix centrosymmetry)**:
If additionally the node BC types satisfy `IsSymmetricBCType τ`, then
`femDirichletMatrix Ω a ψ τ` is centrosymmetric. -/
theorem femDirichletMatrix_isCentrosymmetric {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {Ω : Set E} (hΩ : σ '' Ω = Ω) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x))
    (hdiff : ∀ i, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (ψ i) x)
    {τ : Fin (2 * N) → BoundaryCondType} (hτ : IsSymmetricBCType τ) :
    (femDirichletMatrix Ω a ψ τ).IsCentrosymmetric := by
  have hStiff := femStiffnessMatrix_isCentrosymmetric σ hσ hΩ ha hψ hdiff
  rw [isSymmetricBCType_def] at hτ
  intro i j
  change (if τ i = BoundaryCondType.dirichlet then if i = j then 1 else 0
      else ∫ x in Ω, ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫) =
    if τ i.rev = BoundaryCondType.dirichlet then if i.rev = j.rev then 1 else 0
    else ∫ x in Ω, ⟪a x (gradient (ψ j.rev) x), gradient (ψ i.rev) x⟫
  simp only [hτ i, Fin.rev_inj]
  by_cases hdir : τ i = BoundaryCondType.dirichlet
  · simp [hdir]
  · simp only [hdir, ↓reduceIte]
    exact hStiff i j

/-- **Section 2 Corollary (Reaction-diffusion FEM matrix centrosymmetry)**:
Any real linear combination `α • femMassMatrix Ω ψ + β • femStiffnessMatrix Ω a ψ` is
centrosymmetric under the planar symmetry hypotheses. -/
theorem femReactionDiffusionMatrix_isCentrosymmetric {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {Ω : Set E} (hΩ : σ '' Ω = Ω) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x))
    (hdiff : ∀ i, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (ψ i) x) (α β : ℝ) :
    (α • femMassMatrix Ω ψ + β • femStiffnessMatrix Ω a ψ).IsCentrosymmetric :=
  ((femMassMatrix_isCentrosymmetric σ hσ hΩ hψ).smul α).add
    ((femStiffnessMatrix_isCentrosymmetric σ hσ hΩ ha hψ hdiff).smul β)

/-- **Sections 1–2 Theorem (FEM Dirichlet linear system `A X = b` with arbitrary RHS)**:
When `A = femDirichletMatrix Ω a ψ τ` is invertible and the planar symmetry hypotheses hold,
for arbitrary `(c, q, g)`: `A` and `A⁻¹` are centrosymmetric, `A *ᵥ X = b` has a unique solution,
and `A *ᵥ X = b` decouples equivalently into half-size `N × N` systems in `B ± C`. -/
theorem femDirichletMatrix_system_arbitrary_rhs {N : ℕ} (σ : E ≃ᵃⁱ[ℝ] E)
    (hσ : Function.Involutive σ) {Ω : Set E} (hΩ : σ '' Ω = Ω) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x))
    (hdiff : ∀ i, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (ψ i) x)
    {τ : Fin (2 * N) → BoundaryCondType} (hτ : IsSymmetricBCType τ)
    (hUnit : IsUnit (femDirichletMatrix Ω a ψ τ))
    (c q : Fin (2 * N) → ℝ) (g : E → ℝ) :
    let A := femDirichletMatrix Ω a ψ τ
    let b := femSystemRHS Ω τ c q g ψ
    let B := centrosymBlockB A
    let C := centrosymBlockC A
    A.IsCentrosymmetric ∧ A⁻¹.IsCentrosymmetric ∧ (∃! X : Fin (2 * N) → ℝ, A *ᵥ X = b) ∧
      (∀ X : Fin (2 * N) → ℝ, A *ᵥ X = b ↔
        (B + C) *ᵥ (Matrix.evenVecTop X + Matrix.evenVecBotRev X) =
            Matrix.evenVecTop b + Matrix.evenVecBotRev b ∧
          (B - C) *ᵥ (Matrix.evenVecTop X - Matrix.evenVecBotRev X) =
            Matrix.evenVecTop b - Matrix.evenVecBotRev b) := by
  intro A b B C
  have hCent : A.IsCentrosymmetric :=
    femDirichletMatrix_isCentrosymmetric σ hσ hΩ ha hψ hdiff hτ
  have hRep : A = Matrix.goodBlockMatrix B C := Matrix.goodBlockMatrix_toBlocks hCent
  have hUnitDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  refine ⟨hCent, Matrix.isCentrosymmetric_inv hCent, ⟨A⁻¹ *ᵥ b, ?_, fun Y hY ↦ ?_⟩, fun X ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hUnitDet, Matrix.one_mulVec]
  · calc Y = (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) *ᵥ Y := (Matrix.one_mulVec Y).symm
      _ = (A⁻¹ * A) *ᵥ Y := by rw [Matrix.nonsing_inv_mul A hUnitDet]
      _ = A⁻¹ *ᵥ (A *ᵥ Y) := (Matrix.mulVec_mulVec Y A⁻¹ A).symm
      _ = A⁻¹ *ᵥ b := by rw [hY]
  · conv_lhs => rw [hRep]
    exact @Matrix.goodBlockMatrix_mulVec_iff N ℝ _
      (invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)) B C X b

end FEMCentrosymmetry

/-! ### 2. Elementwise FEM assembly over symmetric meshes -/

section FEMElementAssembly

/-- **Section 2 / Section 4 Condition (vi)**:
If `σ` permutes the mesh elements `elem : Fin K → Set E` via `τe : Equiv.Perm (Fin K)`, then the
domain union `⋃ e : Fin K, elem e` is `σ`-invariant. -/
theorem femElementMesh_union_invariant {E : Type*} {K : ℕ} (σ : E → E)
    {elem : Fin K → Set E} (τe : Equiv.Perm (Fin K)) (hperm : ∀ e, σ '' elem e = elem (τe e)) :
    σ '' (⋃ e : Fin K, elem e) = ⋃ e : Fin K, elem e := by
  rw [Set.image_iUnion]
  simp_rw [hperm]
  exact τe.surjective.iUnion_comp elem

/-- **Section 2 / Section 4 (vi) (Elementwise mass-matrix assembly centrosymmetry)**:
Summing local FEM mass matrices over a `σ`-permuted mesh `elem : Fin K → Set E` yields a
centrosymmetric assembled mass matrix. -/
theorem femMassMatrix_sum_elements_isCentrosymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N K : ℕ} (σ : E ≃ᵃⁱ[ℝ] E) {elem : Fin K → Set E} (τe : Equiv.Perm (Fin K))
    (hperm : ∀ e, σ '' elem e = elem (τe e)) {ψ : Fin (2 * N) → E → ℝ}
    (hψ : ∀ i x, ψ i.rev x = ψ i (σ x)) :
    (∑ e : Fin K, femMassMatrix (elem e) ψ).IsCentrosymmetric := by
  intro i j
  simp only [Matrix.sum_apply]
  have hterm : ∀ e : Fin K,
      femMassMatrix (elem e) ψ i.rev j.rev = femMassMatrix (elem (τe e)) ψ i j := fun e ↦ by
    rw [← hperm e]
    exact (femMassMatrix_image_rev σ hψ (elem e) i j).symm
  rw [← Equiv.sum_comp τe fun e ↦ femMassMatrix (elem e) ψ i j]
  exact Finset.sum_congr rfl fun e _ ↦ (hterm e).symm

/-- **Section 2 / Section 4 (vi) (Elementwise stiffness-matrix assembly centrosymmetry)**:
Summing local FEM stiffness matrices over a `σ`-permuted mesh `elem : Fin K → Set E` yields a
centrosymmetric assembled stiffness matrix. -/
theorem femStiffnessMatrix_sum_elements_isCentrosymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N K : ℕ} (σ : E ≃ᵃⁱ[ℝ] E) (hσ : Function.Involutive σ) {elem : Fin K → Set E}
    (τe : Equiv.Perm (Fin K)) (hperm : ∀ e, σ '' elem e = elem (τe e)) {a : E → E →ₗ[ℝ] E}
    (ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v))
    {ψ : Fin (2 * N) → E → ℝ} (hψ : ∀ i x, ψ i.rev x = ψ i (σ x))
    (hdiff : ∀ i e, ∀ᵐ x ∂(volume.restrict (elem e)), DifferentiableAt ℝ (ψ i) x) :
    (∑ e : Fin K, femStiffnessMatrix (elem e) a ψ).IsCentrosymmetric := by
  intro i j
  simp only [Matrix.sum_apply]
  have hterm : ∀ e : Fin K,
      femStiffnessMatrix (elem e) a ψ i.rev j.rev =
        femStiffnessMatrix (elem (τe e)) a ψ i j := fun e ↦ by
    have hdiff_img :
        ∀ k, ∀ᵐ y ∂(volume.restrict (σ '' elem e)), DifferentiableAt ℝ (ψ k) y := fun k ↦ by
      simpa [hperm e] using hdiff k (τe e)
    rw [← hperm e]
    exact (femStiffnessMatrix_image_rev σ hσ ha hψ (elem e) hdiff_img i j).symm
  rw [← Equiv.sum_comp τe fun e ↦ femStiffnessMatrix (elem e) a ψ i j]
  exact Finset.sum_congr rfl fun e _ ↦ (hterm e).symm

/-- Elementwise additivity of `femMassMatrix` over an `a.e.`-disjoint measurable element cover. -/
theorem femMassMatrix_union_eq_sum_elements {E : Type*} [MeasureSpace E] {N K : ℕ}
    (elem : Fin K → Set E) (hmeas : ∀ e, MeasurableSet (elem e))
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) elem))
    (ψ : Fin (2 * N) → E → ℝ)
    (hint : ∀ i j e, IntegrableOn (fun x ↦ ψ j x * ψ i x) (elem e)) :
    femMassMatrix (⋃ e : Fin K, elem e) ψ = ∑ e : Fin K, femMassMatrix (elem e) ψ := by
  ext i j
  have hUnion :
      IntegrableOn (fun x ↦ ψ j x * ψ i x) (⋃ e : Fin K, elem e) := by
    have hfin : (⋃ e : Fin K, elem e) = ⋃ e ∈ (Finset.univ : Finset (Fin K)), elem e := by simp
    rw [hfin, integrableOn_finset_iUnion]
    exact fun e _ ↦ hint i j e
  change (∫ x in ⋃ e : Fin K, elem e, ψ j x * ψ i x) =
    (∑ e : Fin K, femMassMatrix (elem e) ψ) i j
  rw [integral_iUnion_ae (fun e ↦ (hmeas e).nullMeasurableSet) hdisj hUnion, tsum_fintype,
    Matrix.sum_apply]
  rfl

/-- Elementwise additivity of `femStiffnessMatrix` over an `a.e.`-disjoint measurable element
cover. -/
theorem femStiffnessMatrix_union_eq_sum_elements {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    {N K : ℕ} (elem : Fin K → Set E) (hmeas : ∀ e, MeasurableSet (elem e))
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) elem))
    (a : E → E →ₗ[ℝ] E) (ψ : Fin (2 * N) → E → ℝ)
    (hint : ∀ i j e, IntegrableOn (fun x ↦ ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫) (elem e)) :
    femStiffnessMatrix (⋃ e : Fin K, elem e) a ψ =
      ∑ e : Fin K, femStiffnessMatrix (elem e) a ψ := by
  ext i j
  have hUnion :
      IntegrableOn (fun x ↦ ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫)
        (⋃ e : Fin K, elem e) := by
    have hfin : (⋃ e : Fin K, elem e) = ⋃ e ∈ (Finset.univ : Finset (Fin K)), elem e := by simp
    rw [hfin, integrableOn_finset_iUnion]
    exact fun e _ ↦ hint i j e
  change (∫ x in ⋃ e : Fin K, elem e, ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫) =
    (∑ e : Fin K, femStiffnessMatrix (elem e) a ψ) i j
  rw [integral_iUnion_ae (fun e ↦ (hmeas e).nullMeasurableSet) hdisj hUnion, tsum_fintype,
    Matrix.sum_apply]
  rfl

end FEMElementAssembly

/-! ### 3. Concrete `Π`-overlapping symmetric prisms and 3D reflection helper -/

section SymmetricPrisms

private noncomputable def zAxisUnit : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]

private lemma zAxisUnit_apply (i : Fin 3) :
    zAxisUnit i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

private lemma inner_zAxisUnit (x : EuclideanSpace ℝ (Fin 3)) : ⟪x, zAxisUnit⟫ = x 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, zAxisUnit_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

private lemma planeReflection_zAxis_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planeReflection (0 : EuclideanSpace ℝ (Fin 3)) zAxisUnit x =
      x - (2 * x 2) • zAxisUnit := by
  let _ := nonempty_symmetryPlane (0 : EuclideanSpace ℝ (Fin 3)) zAxisUnit
  rw [planeReflection_def, EuclideanGeometry.reflection_apply_of_mem _ _
    (self_mem_symmetryPlane _ _)]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  have hdir : (symmetryPlane (0 : EuclideanSpace ℝ (Fin 3)) zAxisUnit).direction =
      (Submodule.span ℝ {zAxisUnit})ᗮ := by
    rw [symmetryPlane_def, AffineSubspace.direction_mk']
  rw [Submodule.reflection_apply, hdir, Submodule.starProjection_orthogonal_val]
  have hproj : (Submodule.span ℝ {zAxisUnit}).starProjection x = (x 2) • zAxisUnit := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
        inner_zAxisUnit, inner_zAxisUnit]
      have hz2 : zAxisUnit 2 = 1 := rfl
      rw [hz2]; simp
  rw [hproj, two_smul]
  module

private lemma planeReflection_zAxis_coord (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (planeReflection (0 : EuclideanSpace ℝ (Fin 3)) zAxisUnit x) i =
      if i = 2 then -x 2 else x i := by
  rw [planeReflection_zAxis_apply]
  fin_cases i <;> simp [zAxisUnit_apply]
  ring

/-- **Section 2 L193 Rectangular-base `Π`-overlapping prism**: `[-1, 1]³` in 3D Euclidean space. -/
@[expose] def rectPrismOverlap : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, |x i| ≤ 1}

theorem rectPrismOverlap_def :
    rectPrismOverlap = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} := rfl

@[simp]
theorem mem_rectPrismOverlap {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ rectPrismOverlap ↔ ∀ i : Fin 3, |x i| ≤ 1 := Iff.rfl

/-- **Section 2 L193**: `rectPrismOverlap` is invariant under reflection across `Π : z = 0` and
contains points with `z = 1/2`, `z = -1/2`, and `z = 0 ∈ Π`. -/
theorem rectPrismOverlap_invariant :
    let p₀ : EuclideanSpace ℝ (Fin 3) := 0
    let ν : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
    let σ := planeReflection p₀ ν
    σ '' rectPrismOverlap = rectPrismOverlap ∧
      (∃ x ∈ rectPrismOverlap, x 2 = (1 / 2 : ℝ)) ∧
      (∃ x ∈ rectPrismOverlap, x 2 = -(1 / 2 : ℝ)) ∧
      (∃ x ∈ rectPrismOverlap, x ∈ symmetryPlane p₀ ν ∧ x 2 = 0) := by
  intro p₀ ν σ
  have hσ_mem : ∀ x, σ x ∈ rectPrismOverlap ↔ x ∈ rectPrismOverlap := fun x ↦ by
    simp only [mem_rectPrismOverlap]
    constructor <;> intro h i
    · have hi := h i
      change |planeReflection 0 zAxisUnit x i| ≤ 1 at hi
      rw [planeReflection_zAxis_coord] at hi
      fin_cases i <;> simpa using hi
    · change |planeReflection 0 zAxisUnit x i| ≤ 1
      rw [planeReflection_zAxis_coord]
      fin_cases i <;> simpa using h _
  refine ⟨?_, ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1 / 2], ?_, rfl⟩,
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, -(1 / 2)], ?_, rfl⟩,
    ⟨0, ?_, self_mem_symmetryPlane p₀ ν, rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hσ_mem x).mpr hx
    · intro hy; refine ⟨σ y, (hσ_mem y).mpr hy, planeReflection_planeReflection p₀ ν y⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; simp

/-- **Section 2 L193 Triangular-base `Π`-overlapping prism**:
`{x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}` in 3D Euclidean space. -/
@[expose] def triPrismOverlap : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1}

theorem triPrismOverlap_def :
    triPrismOverlap =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1} := rfl

@[simp]
theorem mem_triPrismOverlap {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triPrismOverlap ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1 := Iff.rfl

/-- **Section 2 L193**: `triPrismOverlap` is invariant under reflection across `Π : z = 0` and
contains points with `z = 1/2`, `z = -1/2`, and `z = 0 ∈ Π`. -/
theorem triPrismOverlap_invariant :
    let p₀ : EuclideanSpace ℝ (Fin 3) := 0
    let ν : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
    let σ := planeReflection p₀ ν
    σ '' triPrismOverlap = triPrismOverlap ∧
      (∃ x ∈ triPrismOverlap, x 2 = (1 / 2 : ℝ)) ∧
      (∃ x ∈ triPrismOverlap, x 2 = -(1 / 2 : ℝ)) ∧
      (∃ x ∈ triPrismOverlap, x ∈ symmetryPlane p₀ ν ∧ x 2 = 0) := by
  intro p₀ ν σ
  have hσ_mem : ∀ x, σ x ∈ triPrismOverlap ↔ x ∈ triPrismOverlap := fun x ↦ by
    simp only [mem_triPrismOverlap]
    change (0 ≤ (planeReflection 0 zAxisUnit x) 0 ∧ 0 ≤ (planeReflection 0 zAxisUnit x) 1 ∧
        (planeReflection 0 zAxisUnit x) 0 + (planeReflection 0 zAxisUnit x) 1 ≤ 1 ∧
        |(planeReflection 0 zAxisUnit x) 2| ≤ 1) ↔
      (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ |x 2| ≤ 1)
    simp [planeReflection_zAxis_coord]
  refine ⟨?_, ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1 / 2], ?_, rfl⟩,
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, -(1 / 2)], ?_, rfl⟩,
    ⟨0, ?_, self_mem_symmetryPlane p₀ ν, rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hσ_mem x).mpr hx
    · intro hy; refine ⟨σ y, (hσ_mem y).mpr hy, planeReflection_planeReflection p₀ ν y⟩
  · norm_num
  · norm_num
  · norm_num

end SymmetricPrisms

/-! ### 4. Unconditional 3D PDE / FDM / FEM joint non-vacuity witness -/

section NonVacuityWitness

private lemma hasGradientAt_linear_inner (w x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) w x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) w).hasFDerivAt

private noncomputable def witnessCoordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

private lemma witnessCoordProj_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    witnessCoordProj k x = x k := rfl

private lemma witness_toDual_basisFun (k : Fin 3) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      witnessCoordProj k := by
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.basisFun_inner]
  rfl

private lemma witness_f_contDiff :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 3 + x 1 * x 2 + x 2 ^ 3) := by
  change ContDiff ℝ 2 (fun x ↦
    (witnessCoordProj 0 x) ^ 3 + witnessCoordProj 1 x * witnessCoordProj 2 x +
      (witnessCoordProj 2 x) ^ 3)
  exact (((witnessCoordProj 0).contDiff.pow 3).add
    ((witnessCoordProj 1).contDiff.mul (witnessCoordProj 2).contDiff)).add
    ((witnessCoordProj 2).contDiff.pow 3)

private lemma witness_f_hasGradientAt (x : EuclideanSpace ℝ (Fin 3)) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3)
      ((3 * x 0 ^ 2) • e 0 + x 2 • e 1 + (x 1 + 3 * x 2 ^ 2) • e 2) x := by
  intro e
  have h0_df : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) (witnessCoordProj 0) x :=
    (witnessCoordProj 0).hasFDerivAt
  have h1_df : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) (witnessCoordProj 1) x :=
    (witnessCoordProj 1).hasFDerivAt
  have h2_df : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) (witnessCoordProj 2) x :=
    (witnessCoordProj 2).hasFDerivAt
  have hsum :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3)
        (((3 : ℝ) * x 0 ^ 2) • witnessCoordProj 0 +
          (x 1 • witnessCoordProj 2 + x 2 • witnessCoordProj 1) +
          ((3 : ℝ) * x 2 ^ 2) • witnessCoordProj 2) x :=
    (((h0_df.pow 3).add (h1_df.mul h2_df)).add (h2_df.pow 3)).congr_fderiv
      (by ext v; simp [witnessCoordProj_apply])
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          ((3 * x 0 ^ 2) • e 0 + x 2 • e 1 + (x 1 + 3 * x 2 ^ 2) • e 2) =
        (((3 : ℝ) * x 0 ^ 2) • witnessCoordProj 0 +
          (x 1 • witnessCoordProj 2 + x 2 • witnessCoordProj 1)) +
          ((3 : ℝ) * x 2 ^ 2) • witnessCoordProj 2 := by
    ext v
    dsimp only [e]
    simp only [map_add, map_smul, witness_toDual_basisFun, add_apply, smul_apply, smul_eq_mul,
      witnessCoordProj_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact hsum

private lemma witness_f_pdeSecondOrderOp (x : EuclideanSpace ℝ (Fin 3)) :
    pdeSecondOrderOp (fun _ ↦ LinearMap.id)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3) x =
      6 * x 0 + 6 * x 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hg :
      gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3) =
        fun y ↦ (3 * y 0 ^ 2) • e 0 + y 2 • e 1 + (y 1 + 3 * y 2 ^ 2) • e 2 :=
    funext fun y ↦ (witness_f_hasGradientAt y).gradient
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (3 * y 0 ^ 2) • e 0)
      (((6 * x 0) • witnessCoordProj 0).smulRight (e 0)) x := by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 3 * y 0 ^ 2)
        ((6 * x 0) • witnessCoordProj 0) x :=
      ((((witnessCoordProj 0).hasFDerivAt (x := x)).pow 2).const_mul (3 : ℝ)).congr_fderiv
        (by ext v; simp [witnessCoordProj_apply]; ring)
    exact hp.smul_const (e 0)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 • e 1)
      ((witnessCoordProj 2).smulRight (e 1)) x :=
    ((witnessCoordProj 2).hasFDerivAt (x := x)).smul_const (e 1)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1 + 3 * y 2 ^ 2) • e 2)
      ((witnessCoordProj 1 + (6 * x 2) • witnessCoordProj 2).smulRight (e 2)) x := by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 + 3 * y 2 ^ 2)
        (witnessCoordProj 1 + (6 * x 2) • witnessCoordProj 2) x :=
      (((witnessCoordProj 1).hasFDerivAt (x := x)).add
        ((((witnessCoordProj 2).hasFDerivAt (x := x)).pow 2).const_mul (3 : ℝ))).congr_fderiv
        (by ext v; simp [witnessCoordProj_apply]; ring)
    exact hp.smul_const (e 2)
  have hfd :
      fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3)) x =
        ((6 * x 0) • witnessCoordProj 0).smulRight (e 0) +
          (witnessCoordProj 2).smulRight (e 1) +
          (witnessCoordProj 1 + (6 * x 2) • witnessCoordProj 2).smulRight (e 2) := by
    rw [hg]
    exact ((h0.add h1).add h2).fderiv
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    (LinearMap.id.comp (fderiv ℝ _ x).toLinearMap) = 6 * x 0 + 6 * x 2
  rw [LinearMap.id_comp, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, hfd]
  have he_self : ∀ k : Fin 3, ⟪e k, e k⟫ = 1 := fun k ↦ by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
  have he_ne : ∀ {i j : Fin 3}, i ≠ j → ⟪e i, e j⟫ = 0 := fun h ↦ e.orthonormal.2 h
  have hc : ∀ i j : Fin 3, (e j) i = ⟪e i, e j⟫ := fun i j ↦
    (EuclideanSpace.basisFun_inner (Fin 3) ℝ (e j) i).symm
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis, Fin.sum_univ_three, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, witnessCoordProj_apply, hc,
    inner_add_right, inner_smul_right, he_self 0, he_self 1, he_self 2,
    he_ne (by decide : (0 : Fin 3) ≠ 1), he_ne (by decide : (0 : Fin 3) ≠ 2),
    he_ne (by decide : (1 : Fin 3) ≠ 0), he_ne (by decide : (1 : Fin 3) ≠ 2),
    he_ne (by decide : (2 : Fin 3) ≠ 0), he_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma witness_f_gradient_diff (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3))
      x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hg :
      gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 3 + y 1 * y 2 + y 2 ^ 3) =
        fun y ↦ (3 * y 0 ^ 2) • e 0 + y 2 • e 1 + (y 1 + 3 * y 2 ^ 2) • e 2 :=
    funext fun y ↦ (witness_f_hasGradientAt y).gradient
  rw [hg]
  exact ((((((witnessCoordProj 0).differentiableAt.pow 2).const_mul 3).smul_const (e 0)).add
    ((witnessCoordProj 2).differentiableAt.smul_const (e 1))).add
    (((witnessCoordProj 1).differentiableAt.add
      (((witnessCoordProj 2).differentiableAt.pow 2).const_mul 3)).smul_const (e 2)))

private lemma witness_openBox_volume_pos :
    0 < volume.real {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x k ∈ Set.Ioo (-1 : ℝ) 1} := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ k : Fin 3, x k ∈ Set.Ioo (-1 : ℝ) 1}
  have hΩ_eq : Ω =
      ⋂ k : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp [Ω]
  have hOpen : IsOpen Ω := by
    rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)
  have hPos : 0 < volume Ω := hOpen.measure_pos volume ⟨0, fun _ ↦ by norm_num⟩
  have hSub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin 3, ‖x k‖ ^ 2 < 9 := by
      have hk : ∀ k : Fin 3, ‖x k‖ ^ 2 < 1 := fun k ↦ by
        have habs : |x k| < 1 := abs_lt.mpr (hx k)
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x k)]
      calc ∑ k : Fin 3, ‖x k‖ ^ 2
          = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by simp [Fin.sum_univ_three]
        _ < 1 + 1 + 1 := by linarith [hk 0, hk 1, hk 2]
        _ < 9 := by norm_num
    calc √(∑ k : Fin 3, ‖x k‖ ^ 2) < √9 := Real.sqrt_lt_sqrt (by positivity) hsum
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hLtTop : volume Ω < ⊤ := (measure_mono hSub).trans_lt measure_ball_lt_top
  exact ENNReal.toReal_pos hPos.ne' hLtTop.ne

/-- **Unconditional non-degenerate joint PDE / FDM / FEM non-vacuity witness** (`N = 2`,
`2 * N = 4` in `EuclideanSpace ℝ (Fin 3)`, `Π : z = 0`):
jointly inhabits:
1. centrosymmetric 4-node mesh injectivity and off-plane property (`centrosymMesh_injective`,
   `centrosymMesh_notMem_symmetryPlane`),
2. coordinate vs trace PDE equivalence and solution equivariance on a non-constant `ContDiff ℝ 2`
   function (`coordSecondOrderPDE_eq_pdeSecondOrderOp`, `pde_reflection_solution_equivariance`),
3. invertible centrosymmetric 4-node neighbor-star FDM matrix and decoupled arbitrary-RHS system
   (`neighborStarStencilMatrix_isCentrosymmetric`,
   `neighborStarStencilMatrix_system_arbitrary_rhs`),
4. elementwise 3-element FEM assembly (1 `Π`-overlapping prism + 2 mirrored off-plane elements)
   and invertible Dirichlet-constrained FEM matrix on the open symmetric box `(-1, 1)³` with
   linearly independent gradients `(0, 1, 2)` and `(0, 1, -2)` at the non-Dirichlet nodes
   (`femMassMatrix_sum_elements_isCentrosymmetric`,
   `femStiffnessMatrix_sum_elements_isCentrosymmetric`, `femDirichletMatrix_isCentrosymmetric`,
   `femDirichletMatrix_system_arbitrary_rhs`). -/
theorem euclidean3D_pde_fdm_fem_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 3)
    let p₀ : E := 0
    let ν : E := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
    let σ := planeReflection p₀ ν
    let half : Fin 2 → E :=
      ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1],
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 2]]
    let M := centrosymMesh σ half
    let a : E → E →ₗ[ℝ] E := fun _ ↦ LinearMap.id
    let f : E → ℝ := fun x ↦ x 0 ^ 3 + x 1 * x 2 + x 2 ^ 3
    let Ω_pde : Set E := Set.univ
    let Γ_D : Set E := {x | x 0 = 1}
    let Γ_N : Set E := {x | x 1 = 1}
    let n_pde : E → E := fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 0]
    let c_pde : E → ℝ := fun x ↦ 1 + x 1 * x 2 + x 2 ^ 3
    let g_pde : E → ℝ := fun x ↦ 6 * x 0 + 6 * x 2
    let q_pde : E → ℝ := fun x ↦ x 2
    let τ : Fin 4 → BoundaryCondType := ![.dirichlet, .neumann, .neumann, .dirichlet]
    let nbr : Fin 4 → Finset (Fin 4) := ![{1}, {0}, {3}, {2}]
    let φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ -1
    let diagInv : ℝ → ℝ → ℝ → BoundaryCondType → ℝ := fun _ _ _ _ ↦ 1
    let c_rhs : Fin 4 → ℝ := ![1, 2, 3, 4]
    let q_rhs : Fin 4 → ℝ := ![5, 6, 7, 8]
    let elem : Fin 3 → Set E :=
      ![{x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 / 2},
        {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 1 / 2 < x 2 ∧ x 2 ≤ 1},
        {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 < -(1 / 2)}]
    let Ω_fem : Set E := {x | ∀ k : Fin 3, x k ∈ Set.Ioo (-1 : ℝ) 1}
    let ψ : Fin 4 → E → ℝ :=
      ![fun x ↦ x 2, fun x ↦ x 1 + 2 * x 2, fun x ↦ x 1 - 2 * x 2, fun x ↦ -x 2]
    let A_fdm := neighborStarStencilMatrix (N := 2) M τ nbr a n_pde φ diagInv
    let A_fem := femDirichletMatrix (N := 2) Ω_fem a ψ τ
    (Function.Injective M ∧ (∀ i : Fin 4, M i ∉ symmetryPlane p₀ ν)) ∧
      (ContDiff ℝ 2 f ∧ f (0 : E) ≠ f ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) ∧
        (∀ x : E, coordSecondOrderPDE (EuclideanSpace.basisFun (Fin 3) ℝ) a f x =
          pdeSecondOrderOp a f x) ∧
        (((∀ x ∈ Ω_pde, pdeSecondOrderOp a f x = g_pde x) ∧
            (∀ x ∈ Γ_D, f x = c_pde x) ∧ (∀ x ∈ Γ_N, neumannBCOp n_pde f x = q_pde x)) ∧
          ((∀ x ∈ Ω_pde, pdeSecondOrderOp a (fun y ↦ f (σ y)) x = g_pde (σ x)) ∧
            (∀ x ∈ Γ_D, f (σ x) = c_pde (σ x)) ∧
            (∀ x ∈ Γ_N, neumannBCOp n_pde (fun y ↦ f (σ y)) x = q_pde (σ x))))) ∧
      (A_fdm.IsCentrosymmetric ∧ IsUnit A_fdm ∧
        (A_fdm⁻¹.IsCentrosymmetric ∧
          (∃! X : Fin 4 → ℝ,
            A_fdm *ᵥ X = pdeLinearSystemRHS (N := 2) M τ c_rhs q_rhs g_pde (· + ·)))) ∧
      ((∑ e : Fin 3, femMassMatrix (N := 2) (elem e) ψ).IsCentrosymmetric ∧
        (∑ e : Fin 3, femStiffnessMatrix (N := 2) (elem e) a ψ).IsCentrosymmetric ∧
        (⋃ e : Fin 3, elem e) = rectPrismOverlap ∧
        LinearIndependent ℝ ![gradient (ψ 1) (0 : E), gradient (ψ 2) (0 : E)] ∧
        gradient (ψ 1) (0 : E) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 2] ∧
        gradient (ψ 2) (0 : E) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, -2] ∧
        A_fem.IsCentrosymmetric ∧ IsUnit A_fem ∧
        (A_fem⁻¹.IsCentrosymmetric ∧
          (∃! X : Fin 4 → ℝ, A_fem *ᵥ X = femSystemRHS (N := 2) Ω_fem τ c_rhs q_rhs g_pde ψ))) := by
  intro E p₀ ν σ half M a f Ω_pde Γ_D Γ_N n_pde c_pde g_pde q_pde τ nbr φ diagInv c_rhs q_rhs
    elem Ω_fem ψ A_fdm A_fem
  have hσ_inv : Function.Involutive σ := planeReflection_involutive p₀ ν
  have hν_eq : ν = zAxisUnit := rfl
  have hσ_apply : ∀ x, σ x = x - (2 * x 2) • zAxisUnit := fun x ↦ by
    dsimp only [σ, p₀]; rw [hν_eq, planeReflection_zAxis_apply]
  have hσ_coord : ∀ x i, (σ x) i = if i = 2 then -x 2 else x i := fun x i ↦ by
    dsimp only [σ, p₀]; rw [hν_eq, planeReflection_zAxis_coord]
  have ha : ∀ x v, a (σ x) (σ.linearIsometryEquiv v) = σ.linearIsometryEquiv (a x v) :=
    fun _ _ ↦ rfl
  have hn : ∀ x, n_pde (σ x) = σ.linearIsometryEquiv (n_pde x) := fun _ ↦ by
    have h0 : σ 0 = 0 := by rw [hσ_apply]; simp
    have hlin : σ.linearIsometryEquiv (n_pde 0) = σ (n_pde 0) := by
      simpa [h0] using (σ.map_vadd 0 (n_pde 0)).symm
    ext i
    change n_pde 0 i = (σ.linearIsometryEquiv (n_pde 0)) i
    rw [hlin, hσ_coord]
    fin_cases i <;> simp [n_pde]
  -- 1. Mesh injectivity & off-plane property
  have h_half_inj : Function.Injective half := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have h2 := congrArg (fun v : E ↦ v 2) hij; norm_num [half] at h2)
  have h_half_side : ∀ n : Fin 2, 0 < ⟪half n -ᵥ p₀, ν⟫ := fun n ↦ by
    dsimp only [p₀]
    rw [vsub_eq_sub, sub_zero, hν_eq, inner_zAxisUnit]
    fin_cases n <;> norm_num [half]
  have h_mesh : Function.Injective M ∧ (∀ i : Fin 4, M i ∉ symmetryPlane p₀ ν) :=
    ⟨centrosymMesh_injective p₀ ν h_half_inj h_half_side,
      centrosymMesh_notMem_symmetryPlane p₀ ν h_half_side⟩
  -- 2. Continuous PDE equivalence & equivariance
  have h_f_diff : ∀ x : E, DifferentiableAt ℝ f x := fun x ↦
    witness_f_contDiff.differentiable (by norm_num) x
  have h_pde_lhs :
      (∀ x ∈ Ω_pde, pdeSecondOrderOp a f x = g_pde x) ∧
        (∀ x ∈ Γ_D, f x = c_pde x) ∧ (∀ x ∈ Γ_N, neumannBCOp n_pde f x = q_pde x) := by
    refine ⟨fun x _ ↦ witness_f_pdeSecondOrderOp x, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · have hx0 : x 0 = 1 := hx
      simp [f, c_pde, hx0]
    · change ⟪gradient f x, n_pde x⟫ = x 2
      rw [(witness_f_hasGradientAt x).gradient]
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      have hn_e : n_pde x = e 1 := by
        ext i; fin_cases i <;> simp [n_pde, e, EuclideanSpace.basisFun_apply]
      rw [hn_e, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
        e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
        show ⟪e 1, e 1⟫ = 1 by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 1, one_pow],
        e.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
      simp
  have hΓD : σ '' Γ_D = Γ_D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; change (σ x) 0 = 1; rw [hσ_coord]; exact hx
    · intro hy; refine ⟨σ y, ?_, hσ_inv y⟩; change (σ y) 0 = 1; rw [hσ_coord]; exact hy
  have hΓN : σ '' Γ_N = Γ_N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; change (σ x) 1 = 1; rw [hσ_coord]; exact hx
    · intro hy; refine ⟨σ y, ?_, hσ_inv y⟩; change (σ y) 1 = 1; rw [hσ_coord]; exact hy
  have h_pde_equiv :=
    (pde_reflection_solution_equivariance σ hσ_inv (Set.image_univ_of_surjective hσ_inv.surjective)
      hΓD hΓN ha hn (fun x _ ↦ ⟨Filter.Eventually.of_forall h_f_diff, witness_f_gradient_diff x⟩)
      (fun x _ ↦ h_f_diff x)).mp h_pde_lhs
  have h_pde_part :
      ContDiff ℝ 2 f ∧ f (0 : E) ≠ f ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) ∧
        (∀ x : E, coordSecondOrderPDE (EuclideanSpace.basisFun (Fin 3) ℝ) a f x =
          pdeSecondOrderOp a f x) ∧
        (((∀ x ∈ Ω_pde, pdeSecondOrderOp a f x = g_pde x) ∧
            (∀ x ∈ Γ_D, f x = c_pde x) ∧ (∀ x ∈ Γ_N, neumannBCOp n_pde f x = q_pde x)) ∧
          ((∀ x ∈ Ω_pde, pdeSecondOrderOp a (fun y ↦ f (σ y)) x = g_pde (σ x)) ∧
            (∀ x ∈ Γ_D, f (σ x) = c_pde (σ x)) ∧
            (∀ x ∈ Γ_N, neumannBCOp n_pde (fun y ↦ f (σ y)) x = q_pde (σ x)))) :=
    ⟨witness_f_contDiff, by norm_num [f], fun x ↦
      coordSecondOrderPDE_eq_pdeSecondOrderOp (EuclideanSpace.basisFun (Fin 3) ℝ) a f x
        witness_f_contDiff.contDiffAt,
      h_pde_lhs, h_pde_equiv⟩
  -- 3. Neighbor-star FDM invertibility & arbitrary-RHS decoupling
  have hM_rev : ∀ i : Fin 4, M i.rev = σ (M i) := centrosymMesh_rev hσ_inv half
  have hτ : IsSymmetricBCType (N := 2) τ := by
    rw [isSymmetricBCType_def]
    intro i
    fin_cases i <;> rfl
  have hnbr : ∀ i : Fin 4, nbr i.rev = (nbr i).map Fin.revPerm.toEmbedding := fun i ↦ by
    fin_cases i <;> decide
  have h_fdm_cent : A_fdm.IsCentrosymmetric :=
    neighborStarStencilMatrix_isCentrosymmetric σ hM_rev hτ hnbr ha hn φ diagInv
  have hsum4 : ∀ w : Fin (2 * 2) → ℝ, (∑ k : Fin (2 * 2), w k) = w 0 + w 1 + w 2 + w 3 :=
    fun w ↦ by simp [Fin.sum_univ_succ]; ring
  have h_fdm_unit : IsUnit A_fdm := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hzero : A_fdm *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have r0 := congrFun hzero 0
    have r1 := congrFun hzero 1
    have r2 := congrFun hzero 2
    have r3 := congrFun hzero 3
    have hA0 : ∀ j : Fin 4, A_fdm 0 j = if (0 : Fin 4) = j then 1 else 0 := fun _ ↦ rfl
    have hA3 : ∀ j : Fin 4, A_fdm 3 j = if (3 : Fin 4) = j then 1 else 0 := fun _ ↦ rfl
    have hA10 : A_fdm 1 0 = -1 := by
      change (if (0 : Fin 4) ∈ ({0} : Finset (Fin 4)).erase 1 then (-1 : ℝ) else 0) = -1; simp
    have hA11 : A_fdm 1 1 = 2 := by
      change (1 : ℝ) - ∑ k ∈ ({0} : Finset (Fin 4)).erase 1,
        (if k ∈ ({0} : Finset (Fin 4)).erase 1 then (-1 : ℝ) else 0) = 2
      simp; norm_num
    have hA12 : A_fdm 1 2 = 0 := by
      change (if (2 : Fin 4) ∈ ({0} : Finset (Fin 4)).erase 1 then (-1 : ℝ) else 0) = 0; simp
    have hA13 : A_fdm 1 3 = 0 := by
      change (if (3 : Fin 4) ∈ ({0} : Finset (Fin 4)).erase 1 then (-1 : ℝ) else 0) = 0; simp
    have hA20 : A_fdm 2 0 = 0 := by
      change (if (0 : Fin 4) ∈ ({3} : Finset (Fin 4)).erase 2 then (-1 : ℝ) else 0) = 0; simp
    have hA21 : A_fdm 2 1 = 0 := by
      change (if (1 : Fin 4) ∈ ({3} : Finset (Fin 4)).erase 2 then (-1 : ℝ) else 0) = 0; simp
    have hA22 : A_fdm 2 2 = 2 := by
      change (1 : ℝ) - ∑ k ∈ ({3} : Finset (Fin 4)).erase 2,
        (if k ∈ ({3} : Finset (Fin 4)).erase 2 then (-1 : ℝ) else 0) = 2
      simp; norm_num
    have hA23 : A_fdm 2 3 = -1 := by
      change (if (3 : Fin 4) ∈ ({3} : Finset (Fin 4)).erase 2 then (-1 : ℝ) else 0) = -1; simp
    rw [Matrix.mulVec, Pi.zero_apply] at r0 r1 r2 r3
    simp only [dotProduct, hsum4, hA0, hA3, hA10, hA11, hA12, hA13, hA20, hA21, hA22, hA23,
      Pi.sub_apply] at r0 r1 r2 r3
    norm_num at r0 r1 r2 r3
    have hx0 : u 0 = v 0 := by linarith
    have hx1 : u 1 = v 1 := by linarith
    have hx3 : u 3 = v 3 := by linarith
    have hx2 : u 2 = v 2 := by linarith
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have h_fdm_sys := neighborStarStencilMatrix_system_arbitrary_rhs (by norm_num : (2 : ℝ) ≠ 0)
    σ hM_rev hτ hnbr ha hn φ diagInv h_fdm_unit c_rhs q_rhs g_pde (· + ·)
  -- 4. Elementwise 3-element FEM assembly & invertible Dirichlet FEM system
  let τe : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hperm : ∀ e : Fin 3, σ '' elem e = elem (τe e) := fun e ↦ by
    have hmem_elem : ∀ e' : Fin 3, ∀ x : E, σ x ∈ elem e' ↔ x ∈ elem (τe e') := fun e' x ↦ by
      fin_cases e'
      · change (|σ x 0| ≤ 1 ∧ |σ x 1| ≤ 1 ∧ |σ x 2| ≤ 1 / 2) ↔
            (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 / 2)
        simp [hσ_coord]
      · change (|σ x 0| ≤ 1 ∧ |σ x 1| ≤ 1 ∧ 1 / 2 < σ x 2 ∧ σ x 2 ≤ 1) ↔
            (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 < -(1 / 2))
        simp only [hσ_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact ⟨fun ⟨h0, h1, h2a, h2b⟩ ↦ ⟨h0, h1, by linarith, by linarith⟩,
          fun ⟨h0, h1, h2a, h2b⟩ ↦ ⟨h0, h1, by linarith, by linarith⟩⟩
      · change (|σ x 0| ≤ 1 ∧ |σ x 1| ≤ 1 ∧ -1 ≤ σ x 2 ∧ σ x 2 < -(1 / 2)) ↔
            (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 1 / 2 < x 2 ∧ x 2 ≤ 1)
        simp only [hσ_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact ⟨fun ⟨h0, h1, h2a, h2b⟩ ↦ ⟨h0, h1, by linarith, by linarith⟩,
          fun ⟨h0, h1, h2a, h2b⟩ ↦ ⟨h0, h1, by linarith, by linarith⟩⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hmem_elem (τe e) x]; simpa [τe] using hx
    · intro hy; exact ⟨σ y, (hmem_elem e y).mpr hy, hσ_inv y⟩
  have hψ : ∀ i : Fin 4, ∀ x, ψ i.rev x = ψ i (σ x) := fun i x ↦ by
    fin_cases i <;> simp [ψ, hσ_coord]; ring
  let gvec : Fin 4 → E :=
    ![(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1],
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 2],
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, -2],
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, -1]]
  have hψ_grad : ∀ i x, HasGradientAt (ψ i) (gvec i) x := fun i x ↦ by
    have heq : ψ i = fun y : E ↦ ⟪gvec i, y⟫ := by
      ext y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [ψ, gvec] <;> ring
    rw [heq]
    exact hasGradientAt_linear_inner (gvec i) x
  have hψ_diff : ∀ i x, DifferentiableAt ℝ (ψ i) x := fun i x ↦ (hψ_grad i x).differentiableAt
  have hΩ_fem_inv : σ '' Ω_fem = Ω_fem := by
    have hmem : ∀ x : E, σ x ∈ Ω_fem ↔ x ∈ Ω_fem := fun x ↦ by
      simp only [Ω_fem, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor <;> intro h k <;> fin_cases k
      · have hk := h 0; rw [hσ_coord] at hk
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hk; exact hk
      · have hk := h 1; rw [hσ_coord] at hk
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hk; exact hk
      · have hk := h 2; rw [hσ_coord] at hk
        simp only [Fin.isValue, ↓reduceIte, neg_lt_neg_iff] at hk
        have hgoal : -1 < x 2 ∧ x 2 < 1 := ⟨by linarith, by linarith⟩
        exact hgoal
      · rw [hσ_coord]; simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact h 0
      · rw [hσ_coord]; simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact h 1
      · rw [hσ_coord]; simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, neg_lt_neg_iff]
        have hk := h 2; exact ⟨by linarith, by linarith⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmem x).mpr hx
    · intro hy; exact ⟨σ y, (hmem y).mpr hy, hσ_inv y⟩
  have h_fem_mass_sum := femMassMatrix_sum_elements_isCentrosymmetric (N := 2) σ τe hperm hψ
  have h_fem_stiff_sum :=
    femStiffnessMatrix_sum_elements_isCentrosymmetric (N := 2) σ hσ_inv τe hperm ha hψ
      (fun i e ↦ Filter.Eventually.of_forall (hψ_diff i))
  have h_elem_union : (⋃ e : Fin 3, elem e) = rectPrismOverlap := by
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    rw [mem_rectPrismOverlap]
    constructor
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2a, h2b⟩ | ⟨h0, h1, h2a, h2b⟩) <;> intro k <;> fin_cases k
      · exact h0
      · exact h1
      · exact h2.trans (by norm_num)
      · exact h0
      · exact h1
      · have h2 : |x 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact h2
      · exact h0
      · exact h1
      · have h2 : |x 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact h2
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      rcases abs_le.mp h2 with ⟨hm1, hp1⟩
      by_cases hlow : x 2 < -(1 / 2)
      · right; right; exact ⟨h0, h1, hm1, hlow⟩
      · by_cases hhigh : 1 / 2 < x 2
        · right; left; exact ⟨h0, h1, hhigh, hp1⟩
        · left; exact ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h_grad1 : gradient (ψ 1) (0 : E) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 2] :=
    (hψ_grad 1 0).gradient
  have h_grad2 : gradient (ψ 2) (0 : E) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, -2] :=
    (hψ_grad 2 0).gradient
  have h_lin_indep : LinearIndependent ℝ ![gradient (ψ 1) (0 : E), gradient (ψ 2) (0 : E)] := by
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef i
    have h1 := congrArg (fun v : E ↦ v 1) hcoef
    have h2 := congrArg (fun v : E ↦ v 2) hcoef
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply,
      h_grad1, h_grad2] at h1 h2
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul] at h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    norm_num at h1 h2
    have hc0 : coef 0 = 0 := by linarith
    have hc1 : coef 1 = 0 := by linarith
    fin_cases i
    · exact hc0
    · exact hc1
  have h_fem_unit : IsUnit A_fem := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    have hzero : A_fem *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hgrad_all : ∀ k x, gradient (ψ k) x = gvec k := fun k x ↦ (hψ_grad k x).gradient
    have hentry : ∀ i j : Fin 4, i = 1 ∨ i = 2 →
        A_fem i j = volume.real Ω_fem * ⟪gvec j, gvec i⟫ := fun i j hi ↦ by
      have hnot : τ i ≠ BoundaryCondType.dirichlet := by rcases hi with rfl | rfl <;> decide
      change (if τ i = BoundaryCondType.dirichlet then if i = j then 1 else 0
        else ∫ x in Ω_fem, ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp_rw [hgrad_all j, hgrad_all i, a, LinearMap.id_apply, setIntegral_const, smul_eq_mul]
    have hF0 : ∀ j : Fin 4, A_fem 0 j = if (0 : Fin 4) = j then 1 else 0 := fun _ ↦ rfl
    have hF3 : ∀ j : Fin 4, A_fem 3 j = if (3 : Fin 4) = j then 1 else 0 := fun _ ↦ rfl
    have r0 := congrFun hzero 0
    have r1 := congrFun hzero 1
    have r2 := congrFun hzero 2
    have r3 := congrFun hzero 3
    have hx0 : (u - v) 0 = 0 := by
      rw [Matrix.mulVec, Pi.zero_apply] at r0
      simp only [dotProduct, hsum4, hF0] at r0
      norm_num at r0; exact r0
    have hx3 : (u - v) 3 = 0 := by
      rw [Matrix.mulVec, Pi.zero_apply] at r3
      simp only [dotProduct, hsum4, hF3] at r3
      norm_num at r3; exact r3
    have hr1 : volume.real Ω_fem * (5 * (u - v) 1 + (-3) * (u - v) 2) = 0 := by
      have h11 : ⟪gvec 1, gvec 1⟫ = 5 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [gvec]
      have h21 : ⟪gvec 2, gvec 1⟫ = -3 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [gvec]
      rw [Matrix.mulVec, Pi.zero_apply] at r1
      simp only [dotProduct, hsum4] at r1
      rw [hentry 1 0 (Or.inl rfl), hentry 1 1 (Or.inl rfl), hentry 1 2 (Or.inl rfl),
        hentry 1 3 (Or.inl rfl), hx0, hx3, h11, h21] at r1
      linarith
    have hr2 : volume.real Ω_fem * ((-3) * (u - v) 1 + 5 * (u - v) 2) = 0 := by
      have h12 : ⟪gvec 1, gvec 2⟫ = -3 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [gvec]
      have h22 : ⟪gvec 2, gvec 2⟫ = 5 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [gvec]
      rw [Matrix.mulVec, Pi.zero_apply] at r2
      simp only [dotProduct, hsum4] at r2
      rw [hentry 2 0 (Or.inr rfl), hentry 2 1 (Or.inr rfl), hentry 2 2 (Or.inr rfl),
        hentry 2 3 (Or.inr rfl), hx0, hx3, h12, h22] at r2
      linarith
    have hvol_ne : volume.real Ω_fem ≠ 0 := witness_openBox_volume_pos.ne'
    have hlin1 : 5 * (u - v) 1 + (-3) * (u - v) 2 = 0 :=
      (mul_eq_zero.mp hr1).resolve_left hvol_ne
    have hlin2 : (-3) * (u - v) 1 + 5 * (u - v) 2 = 0 :=
      (mul_eq_zero.mp hr2).resolve_left hvol_ne
    simp only [Pi.sub_apply] at hx0 hx3 hlin1 hlin2
    have hu0 : u 0 = v 0 := sub_eq_zero.mp hx0
    have hu1 : u 1 = v 1 := by linarith
    have hu2 : u 2 = v 2 := by linarith
    have hu3 : u 3 = v 3 := sub_eq_zero.mp hx3
    ext k
    fin_cases k
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have h_fem_sys := femDirichletMatrix_system_arbitrary_rhs (N := 2) σ hσ_inv hΩ_fem_inv ha hψ
    (fun i ↦ Filter.Eventually.of_forall (hψ_diff i)) hτ h_fem_unit c_rhs q_rhs g_pde
  exact ⟨h_mesh, h_pde_part, ⟨h_fdm_cent, h_fdm_unit, h_fdm_sys.2.1, h_fdm_sys.2.2.1⟩,
    ⟨h_fem_mass_sum, h_fem_stiff_sum, h_elem_union, h_lin_indep, h_grad1, h_grad2,
      h_fem_sys.1, h_fem_unit, h_fem_sys.2.1, h_fem_sys.2.2.1⟩⟩

end NonVacuityWitness

end Papers.arxiv_2503_08227
