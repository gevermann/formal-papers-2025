module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2509_15512.EitWeakForm
public import Papers.arxiv_2509_15512.ForwardSpotlight
public import Papers.arxiv_2509_15512.SpotlightRecovery

import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Complete Electrode Model (CEM) Galerkin Discretization and Collar Spotlighting

Formalization of the finite-element Galerkin matrix assembly, product-basis block decomposition,
and collar-elimination spotlight recovery from Section 4.1 (lines 726–800) of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

All declarations live in `namespace Papers.«arxiv-2509.15512»` under standard Lean axioms.

## Main declarations

- **Galerkin stiffness (`GalerkinStiffness`)**: `cemGalerkinStiffness` (`_def`, `_apply`),
  `isSymm_cemGalerkinStiffness`, `isHermitian_cemGalerkinStiffness`,
  `mulVec_cemGalerkinStiffness_apply`, `dotProduct_mulVec_cemGalerkinStiffness`,
  `dotProduct_mulVec_cemGalerkinStiffness_pos`, `isUnit_cemGalerkinStiffness`,
  `cemGalerkin_weak_iff_mulVec`, `posDef_cemGalerkinStiffness`.
- **FEM product basis (`ProductBasisDef`, `ProductBasis`)**: `cemProductBasis` (`_def`, `_inl`,
  `_inr`), `linearIndependent_cemProductBasis`, `cemGalerkinStiffness_productBasis_eq_fromBlocks`,
  `cemGalerkinStiffness_productBasis_block21_eq_transpose`,
  `isUnit_cemGalerkinStiffness_productBasis`, `posDef_cemGalerkinStiffness_productBasis`,
  `cemCurrentFunctional_productBasis_eq`, `cemCurrentFunctional_productBasis_eq_of_orthonormal`.
- **Collar spotlighting (`CollarSpotlight`)**: `cemCollarEquiv` (`_inl_inl`, `_inl_inr`, `_inr`),
  `cemSpotlightCols` (`_def`, `_apply`), `cemCollarCols` (`_def`, `_apply`),
  `mulVec_injective_cemCollar_spotlightProj_mul`, `rank_cemCollar_spotlightProj_mul`,
  `cem_spotlight_recovery_of_isUnit`, `cem_spotlight_recovery_of_coercive`,
  `cem_galerkin_spotlight_recovery_of_coercive`.
- **Sobolev FEM instantiation (`SobolevFEM`)**: `isUnit_cemSobolevGalerkinStiffness`,
  `posDef_cemSobolevGalerkinStiffness`, `rank_cemSobolev_spotlightProj_mul`,
  `cemSobolev_spotlight_recovery`, `cemSobolev_galerkin_spotlight_recovery`.
- **Witnesses (`Witness`)**: `cem_fem_spotlight_two_node_witness`,
  `cemSobolev_unitBall_galerkin_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix RealInnerProductSpace

/-! ### 1. Galerkin Stiffness Matrix of a Continuous Bilinear Form -/

section GalerkinStiffness

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Galerkin stiffness matrix `A_{ij} = B (φ j) (φ i)` of a continuous bilinear form `B` with
respect to an indexed family `φ : ι → H`. -/
def cemGalerkinStiffness (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ B (φ j) (φ i)

/-- Definitional formula for `cemGalerkinStiffness`. -/
theorem cemGalerkinStiffness_def (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) :
    cemGalerkinStiffness B φ = Matrix.of fun i j ↦ B (φ j) (φ i) := rfl

/-- Entry formula `(cemGalerkinStiffness B φ) i j = B (φ j) (φ i)`. -/
@[simp, grind =]
theorem cemGalerkinStiffness_apply (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) (i j : ι) :
    cemGalerkinStiffness B φ i j = B (φ j) (φ i) := rfl

/-- Symmetry of `cemGalerkinStiffness` when `B` is symmetric. -/
theorem isSymm_cemGalerkinStiffness {B : H →L[ℝ] H →L[ℝ] ℝ} (φ : ι → H)
    (hsym : ∀ u v, B u v = B v u) : (cemGalerkinStiffness B φ).IsSymm :=
  IsSymm.ext fun i j ↦ hsym (φ i) (φ j)

/-- Hermiticity of `cemGalerkinStiffness` when `B` is symmetric. -/
theorem isHermitian_cemGalerkinStiffness {B : H →L[ℝ] H →L[ℝ] ℝ} (φ : ι → H)
    (hsym : ∀ u v, B u v = B v u) : (cemGalerkinStiffness B φ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_cemGalerkinStiffness φ hsym)

section Fintype

variable [Fintype ι]

/-- Row-wise matrix-vector action `(cemGalerkinStiffness B φ *ᵥ x) i = B (∑ j, x j • φ j) (φ i)`.
-/
theorem mulVec_cemGalerkinStiffness_apply (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) (x : ι → ℝ)
    (i : ι) : (cemGalerkinStiffness B φ *ᵥ x) i = B (∑ j, x j • φ j) (φ i) := by
  simp only [mulVec, dotProduct, cemGalerkinStiffness_apply, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Quadratic-form identity
`x ⬝ᵥ (cemGalerkinStiffness B φ *ᵥ x) = B (∑ j, x j • φ j) (∑ j, x j • φ j)`. -/
theorem dotProduct_mulVec_cemGalerkinStiffness (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) (x : ι → ℝ) :
    x ⬝ᵥ (cemGalerkinStiffness B φ *ᵥ x) = B (∑ j, x j • φ j) (∑ j, x j • φ j) := by
  simp only [dotProduct, mulVec_cemGalerkinStiffness_apply, map_sum, map_smul, smul_eq_mul]

/-- Strict positivity of the Galerkin quadratic form for coercive `B` and linearly independent
`φ`. -/
theorem dotProduct_mulVec_cemGalerkinStiffness_pos {B : H →L[ℝ] H →L[ℝ] ℝ} {φ : ι → H}
    (hB : IsCoercive B) (hφ : LinearIndependent ℝ φ) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (cemGalerkinStiffness B φ *ᵥ x) := by
  rw [dotProduct_mulVec_cemGalerkinStiffness]
  exact hB.apply_self_pos fun h0 ↦ hx (funext fun j ↦ Fintype.linearIndependent_iff.mp hφ x h0 j)

/-- Invertibility (`IsUnit`) of `cemGalerkinStiffness B φ` for any coercive bilinear form `B` and
linearly independent family `φ`. -/
theorem isUnit_cemGalerkinStiffness [DecidableEq ι] {B : H →L[ℝ] H →L[ℝ] ℝ} {φ : ι → H}
    (hB : IsCoercive B) (hφ : LinearIndependent ℝ φ) : IsUnit (cemGalerkinStiffness B φ) := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hpos := dotProduct_mulVec_cemGalerkinStiffness_pos hB hφ (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Equivalence between the Galerkin weak equations `∀ k, B (∑ j, x j • φ j) (φ k) = ℓ (φ k)`
and `cemGalerkinStiffness B φ *ᵥ x = fun k ↦ ℓ (φ k)`. -/
theorem cemGalerkin_weak_iff_mulVec (B : H →L[ℝ] H →L[ℝ] ℝ) (φ : ι → H) (ℓ : H → ℝ) (x : ι → ℝ) :
    (∀ k, B (∑ j, x j • φ j) (φ k) = ℓ (φ k)) ↔
      cemGalerkinStiffness B φ *ᵥ x = fun k ↦ ℓ (φ k) :=
  ⟨fun h ↦ funext fun k ↦ by rw [mulVec_cemGalerkinStiffness_apply, h k],
   fun h k ↦ by rw [← mulVec_cemGalerkinStiffness_apply, h]⟩

end Fintype

/-- Symmetric positive definiteness of `cemGalerkinStiffness B φ` when `B` is coercive and
symmetric and `φ` is linearly independent. -/
theorem posDef_cemGalerkinStiffness [Finite ι] {B : H →L[ℝ] H →L[ℝ] ℝ} {φ : ι → H}
    (hB : IsCoercive B) (hsym : ∀ u v, B u v = B v u) (hφ : LinearIndependent ℝ φ) :
    (cemGalerkinStiffness B φ).PosDef := by
  have := Fintype.ofFinite ι
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_cemGalerkinStiffness φ hsym) fun x hx ↦ ?_
  simpa only [star_trivial] using dotProduct_mulVec_cemGalerkinStiffness_pos hB hφ hx

end GalerkinStiffness

/-! ### 2. CEM Finite-Element Product Basis and Block Stiffness Matrix -/

section ProductBasisDef

variable {V : Type*} {L n_v k : ℕ} [Zero V]

/-- Combined FEM product basis `{(ψ_j, 0)}_{j < n_v} ∪ {(0, E_ℓ)}_{ℓ < k}` in
`WithLp 2 (V × ↥(groundedSpace L))`. -/
noncomputable def cemProductBasis (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L)) :
    Fin n_v ⊕ Fin k → WithLp 2 (V × ↥(groundedSpace L)) :=
  Sum.elim (fun j ↦ WithLp.toLp 2 (ψ j, 0)) (fun ℓ ↦ WithLp.toLp 2 (0, E ℓ))

/-- Definitional formula for `cemProductBasis`. -/
theorem cemProductBasis_def (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L)) :
    cemProductBasis ψ E =
      Sum.elim (fun j ↦ WithLp.toLp 2 (ψ j, 0)) (fun ℓ ↦ WithLp.toLp 2 (0, E ℓ)) := rfl

/-- Evaluation of `cemProductBasis` on a potential basis index `Sum.inl j`. -/
@[simp, grind =]
theorem cemProductBasis_inl (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L))
    (j : Fin n_v) : cemProductBasis ψ E (Sum.inl j) = WithLp.toLp 2 (ψ j, 0) := rfl

/-- Evaluation of `cemProductBasis` on an electrode basis index `Sum.inr ℓ`. -/
@[simp, grind =]
theorem cemProductBasis_inr (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L))
    (ℓ : Fin k) : cemProductBasis ψ E (Sum.inr ℓ) = WithLp.toLp 2 (0, E ℓ) := rfl

end ProductBasisDef

section ProductBasis

variable {V : Type*} {L n_v k : ℕ} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear independence of `cemProductBasis ψ E` whenever `ψ` and `E` are linearly independent. -/
theorem linearIndependent_cemProductBasis {ψ : Fin n_v → V}
    {E : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE : LinearIndependent ℝ E) :
    LinearIndependent ℝ (cemProductBasis ψ E) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum := congrArg WithLp.ofLp hc; rw [Fintype.sum_sum_type] at hsum
  have h1 : ∑ j : Fin n_v, c (Sum.inl j) • ψ j = 0 := by
    simpa [cemProductBasis_inl, cemProductBasis_inr, Prod.fst_sum] using congrArg Prod.fst hsum
  have h2 : ∑ ℓ : Fin k, c (Sum.inr ℓ) • E ℓ = 0 := by
    simpa [cemProductBasis_inl, cemProductBasis_inr, Prod.snd_sum] using congrArg Prod.snd hsum
  rintro (j | ℓ)
  · exact Fintype.linearIndependent_iff.mp hψ (fun j ↦ c (Sum.inl j)) h1 j
  · exact Fintype.linearIndependent_iff.mp hE (fun ℓ ↦ c (Sum.inr ℓ)) h2 ℓ

/-- Block decomposition `A = fromBlocks A¹¹ A¹² A²¹ A²²` with respect to `cemProductBasis ψ E`. -/
theorem cemGalerkinStiffness_productBasis_eq_fromBlocks
    (B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ)
    (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L)) :
    cemGalerkinStiffness B (cemProductBasis ψ E) =
      fromBlocks
        (Matrix.of fun j j' ↦ B (WithLp.toLp 2 (ψ j', 0)) (WithLp.toLp 2 (ψ j, 0)))
        (Matrix.of fun j ℓ ↦ B (WithLp.toLp 2 (0, E ℓ)) (WithLp.toLp 2 (ψ j, 0)))
        (Matrix.of fun ℓ j ↦ B (WithLp.toLp 2 (ψ j, 0)) (WithLp.toLp 2 (0, E ℓ)))
        (Matrix.of fun ℓ ℓ' ↦ B (WithLp.toLp 2 (0, E ℓ')) (WithLp.toLp 2 (0, E ℓ))) := by
  ext s t; rcases s with j | ℓ <;> rcases t with j' | ℓ' <;> rfl

/-- Off-diagonal transpose relation `A²¹ = (A¹²)ᵀ` when `B` is symmetric. -/
theorem cemGalerkinStiffness_productBasis_block21_eq_transpose
    {B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ}
    (hsym : ∀ w₁ w₂, B w₁ w₂ = B w₂ w₁)
    (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L)) :
    (Matrix.of fun ℓ j ↦ B (WithLp.toLp 2 (ψ j, 0)) (WithLp.toLp 2 (0, E ℓ))) =
      (Matrix.of fun j ℓ ↦ B (WithLp.toLp 2 (0, E ℓ)) (WithLp.toLp 2 (ψ j, 0)))ᵀ :=
  Matrix.ext fun _ _ ↦ hsym _ _

/-- Invertibility of the block CEM stiffness matrix for coercive `B` and independent `ψ`, `E`. -/
theorem isUnit_cemGalerkinStiffness_productBasis
    {B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ}
    {ψ : Fin n_v → V} {E : Fin k → ↥(groundedSpace L)}
    (hB : IsCoercive B) (hψ : LinearIndependent ℝ ψ) (hE : LinearIndependent ℝ E) :
    IsUnit (cemGalerkinStiffness B (cemProductBasis ψ E)) :=
  isUnit_cemGalerkinStiffness hB (linearIndependent_cemProductBasis hψ hE)

/-- Positive definiteness of the block CEM stiffness matrix for coercive symmetric `B` and
linearly independent `ψ`, `E`. -/
theorem posDef_cemGalerkinStiffness_productBasis
    {B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ}
    {ψ : Fin n_v → V} {E : Fin k → ↥(groundedSpace L)}
    (hB : IsCoercive B) (hsym : ∀ w₁ w₂, B w₁ w₂ = B w₂ w₁)
    (hψ : LinearIndependent ℝ ψ) (hE : LinearIndependent ℝ E) :
    (cemGalerkinStiffness B (cemProductBasis ψ E)).PosDef :=
  posDef_cemGalerkinStiffness hB hsym (linearIndependent_cemProductBasis hψ hE)

end ProductBasis

section ProductBasisCurrent

variable {V : Type*} {L n_v k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Galerkin right-hand side for `I = ∑ ℓ, β ℓ • E ℓ`: evaluating `cemCurrentFunctional V I`
on `cemProductBasis ψ E` gives `Sum.elim 0 (G *ᵥ β)` with Gram matrix `G_{r, ℓ} = ⟪E r, E ℓ⟫`. -/
theorem cemCurrentFunctional_productBasis_eq
    (ψ : Fin n_v → V) (E : Fin k → ↥(groundedSpace L)) (β : Fin k → ℝ) :
    (fun s ↦ cemCurrentFunctional V (∑ ℓ, β ℓ • E ℓ) (cemProductBasis ψ E s)) =
      Sum.elim (0 : Fin n_v → ℝ) ((Matrix.of fun r ℓ ↦ ⟪E r, E ℓ⟫) *ᵥ β) := by
  ext (j | r)
  · simp
  · rw [cemCurrentFunctional_apply_eq_inner]
    simp only [cemProductBasis_inr, WithLp.ofLp_toLp, Sum.elim_inr, mulVec, dotProduct,
      Matrix.of_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm, mul_comm]

/-- When `E` is orthonormal, the Galerkin right-hand side for `I = ∑ ℓ, β ℓ • E ℓ` simplifies to
`Sum.elim 0 β = [0; β]`. -/
theorem cemCurrentFunctional_productBasis_eq_of_orthonormal
    (ψ : Fin n_v → V) {E : Fin k → ↥(groundedSpace L)}
    (hE : Orthonormal ℝ E) (β : Fin k → ℝ) :
    (fun s ↦ cemCurrentFunctional V (∑ ℓ, β ℓ • E ℓ) (cemProductBasis ψ E s)) =
      Sum.elim (0 : Fin n_v → ℝ) β := by
  rw [cemCurrentFunctional_productBasis_eq ψ E β]
  have hG : (Matrix.of fun r ℓ ↦ ⟪E r, E ℓ⟫) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext r ℓ; simp [Matrix.one_apply, orthonormal_iff_ite.mp hE]
  rw [hG, one_mulVec]

end ProductBasisCurrent

/-! ### 3. Collar/Interior Partition and Spotlight Recovery -/

section CollarSpotlight

variable {n_v k : ℕ} (inInterior : Fin n_v → Prop) [DecidablePred inInterior]

/-- Partition equivalence grouping interior vertices `{ j // inInterior j }` with electrode
indices `Fin k` into the spotlight index set `J₁`, and collar vertices
`{ j // ¬ inInterior j }` into `J₂`. -/
def cemCollarEquiv :
    ({ j : Fin n_v // inInterior j } ⊕ Fin k) ⊕ { j : Fin n_v // ¬ inInterior j } ≃
      Fin n_v ⊕ Fin k where
  toFun
    | Sum.inl (Sum.inl j) => Sum.inl j.1
    | Sum.inl (Sum.inr ℓ) => Sum.inr ℓ
    | Sum.inr j => Sum.inl j.1
  invFun
    | Sum.inl j => if hj : inInterior j then Sum.inl (Sum.inl ⟨j, hj⟩) else Sum.inr ⟨j, hj⟩
    | Sum.inr ℓ => Sum.inl (Sum.inr ℓ)
  left_inv s := by
    rcases s with (⟨j, hj⟩ | ℓ) | ⟨j, hj⟩
    · simp [hj]
    · rfl
    · simp [hj]
  right_inv s := by
    rcases s with j | ℓ
    · by_cases hj : inInterior j <;> simp [hj]
    · rfl

/-- Evaluation of `cemCollarEquiv` on an interior vertex index. -/
@[simp, grind =]
theorem cemCollarEquiv_inl_inl (j : { j : Fin n_v // inInterior j }) :
    cemCollarEquiv (k := k) inInterior (Sum.inl (Sum.inl j)) = Sum.inl j.1 := rfl

/-- Evaluation of `cemCollarEquiv` on an electrode index. -/
@[simp, grind =]
theorem cemCollarEquiv_inl_inr (ℓ : Fin k) :
    cemCollarEquiv (k := k) inInterior (Sum.inl (Sum.inr ℓ)) = Sum.inr ℓ := rfl

/-- Evaluation of `cemCollarEquiv` on a collar vertex index. -/
@[simp, grind =]
theorem cemCollarEquiv_inr (j : { j : Fin n_v // ¬ inInterior j }) :
    cemCollarEquiv (k := k) inInterior (Sum.inr j) = Sum.inl j.1 := rfl

/-- Spotlight column block `A₁ = A(:, J₁)` extracting interior-vertex and electrode columns. -/
def cemSpotlightCols (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ) :
    Matrix (Fin n_v ⊕ Fin k) ({ j : Fin n_v // inInterior j } ⊕ Fin k) ℝ :=
  A.submatrix id (fun s ↦ cemCollarEquiv inInterior (Sum.inl s))

/-- Definitional formula for `cemSpotlightCols`. -/
theorem cemSpotlightCols_def (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ) :
    cemSpotlightCols inInterior A =
      A.submatrix id (fun s ↦ cemCollarEquiv inInterior (Sum.inl s)) := rfl

/-- Entry formula for `cemSpotlightCols`. -/
@[simp, grind =]
theorem cemSpotlightCols_apply (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ)
    (i : Fin n_v ⊕ Fin k) (s : { j : Fin n_v // inInterior j } ⊕ Fin k) :
    cemSpotlightCols inInterior A i s = A i (cemCollarEquiv inInterior (Sum.inl s)) := rfl

/-- Collar column block `A₂ = A(:, J_out)` extracting exterior-collar vertex columns. -/
def cemCollarCols (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ) :
    Matrix (Fin n_v ⊕ Fin k) { j : Fin n_v // ¬ inInterior j } ℝ :=
  A.submatrix id (fun j ↦ cemCollarEquiv inInterior (Sum.inr j))

/-- Definitional formula for `cemCollarCols`. -/
theorem cemCollarCols_def (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ) :
    cemCollarCols inInterior A =
      A.submatrix id (fun j ↦ cemCollarEquiv inInterior (Sum.inr j)) := rfl

/-- Entry formula for `cemCollarCols`. -/
@[simp, grind =]
theorem cemCollarCols_apply (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ)
    (i : Fin n_v ⊕ Fin k) (j : { j : Fin n_v // ¬ inInterior j }) :
    cemCollarCols inInterior A i j = A i (Sum.inl j.1) := rfl

private lemma submatrix_cemCollarEquiv_eq_fromCols
    (A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ) :
    A.submatrix id (cemCollarEquiv inInterior) =
      fromCols (cemSpotlightCols inInterior A) (cemCollarCols inInterior A) := by
  ext i (s₁ | s₂) <;> rfl

private lemma mulVec_injective_fromCols_cemCollar
    {A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ} (hA : IsUnit A) :
    Function.Injective
      (fromCols (cemSpotlightCols inInterior A) (cemCollarCols inInterior A)).mulVec := by
  rw [← submatrix_cemCollarEquiv_eq_fromCols]
  have hAinj := mulVec_injective_iff_isUnit.mpr hA
  intro v w hvw
  have hfn := hAinj (by simpa only [submatrix_mulVec_equiv, id_eq, Function.comp_id] using hvw :
    A *ᵥ (v ∘ (cemCollarEquiv inInterior).symm) = A *ᵥ (w ∘ (cemCollarEquiv inInterior).symm))
  ext s; simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    congrFun hfn (cemCollarEquiv inInterior s)

/-- For invertible `A`,
`spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A` has injective
`mulVec`. -/
theorem mulVec_injective_cemCollar_spotlightProj_mul
    {A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ} (hA : IsUnit A) :
    Function.Injective
      (spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A).mulVec :=
  mulVec_injective_spotlightProj_mul_of_fromCols_injective
    (mulVec_injective_fromCols_cemCollar inInterior hA)

/-- For invertible `A`,
`spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A` has full column rank
`Fintype.card ({ j : Fin n_v // inInterior j } ⊕ Fin k)`. -/
theorem rank_cemCollar_spotlightProj_mul
    {A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ} (hA : IsUnit A) :
    (spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A).rank =
      Fintype.card ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
  rank_spotlightProj_mul_of_fromCols_injective
    (mulVec_injective_fromCols_cemCollar inInterior hA)

/-- **Exact CEM collar elimination and spotlight recovery** for invertible `A`: if `A *ᵥ x = b`,
then `x₁ = x ∘ (fun s ↦ cemCollarEquiv inInterior (Sum.inl s))` is uniquely recovered from
`A₁' z = b'`. -/
theorem cem_spotlight_recovery_of_isUnit
    {A : Matrix (Fin n_v ⊕ Fin k) (Fin n_v ⊕ Fin k) ℝ} (hA : IsUnit A)
    {x b : Fin n_v ⊕ Fin k → ℝ} (hAx : A *ᵥ x = b) :
    let A₁ := cemSpotlightCols inInterior A
    let A₂ := cemCollarCols inInterior A
    let A₁' := spotlightProj A₂ * A₁
    let b' := (spotlightProj A₂).toEuclideanLin (WithLp.toLp 2 b)
    let x₁ : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
      WithLp.toLp 2 (fun s ↦ x (cemCollarEquiv inInterior (Sum.inl s)))
    (∃! z : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k),
        A₁'.toEuclideanLin z = b') ∧
      (∃! z : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k),
        A₁'.IsLeastSquaresSol b' z) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧
      x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' := by
  intro A₁ A₂ A₁' b' x₁
  let y : EuclideanSpace ℝ
      (({ j : Fin n_v // inInterior j } ⊕ Fin k) ⊕ { j : Fin n_v // ¬ inInterior j }) :=
    WithLp.toLp 2 (x ∘ cemCollarEquiv inInterior)
  have hy_fst : (EuclideanSpace.sumEquivProd y).1 = x₁ := by ext s; rfl
  have hy_eq : (fromCols A₁ A₂).toEuclideanLin y = WithLp.toLp 2 b := by
    ext i
    have hmul : fromCols A₁ A₂ *ᵥ WithLp.ofLp y = A *ᵥ x := by
      rw [← submatrix_cemCollarEquiv_eq_fromCols inInterior A, submatrix_mulVec_equiv,
        Function.comp_id]
      congr 1; ext j; simp [y]
    simpa only [toLpLin_apply, WithLp.ofLp_toLp] using congrFun (hmul.trans hAx) i
  simpa only [hy_fst] using eq_pinv_spotlightProj_mul_of_fromCols_injective
    (mulVec_injective_fromCols_cemCollar inInterior hA) hy_eq

/-- **End-to-end CEM Galerkin spotlight recovery** for coercive `B` on `V × ℝ^L_0` and linearly
independent bases `ψ`, `E`. -/
theorem cem_spotlight_recovery_of_coercive {V : Type*} {L : ℕ}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ}
    {ψ : Fin n_v → V} {E : Fin k → ↥(groundedSpace L)}
    (hB : IsCoercive B) (hψ : LinearIndependent ℝ ψ) (hE : LinearIndependent ℝ E)
    {x b : Fin n_v ⊕ Fin k → ℝ}
    (hAx : cemGalerkinStiffness B (cemProductBasis ψ E) *ᵥ x = b) :
    let A := cemGalerkinStiffness B (cemProductBasis ψ E)
    let A₁' := spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A
    let b' := (spotlightProj (cemCollarCols inInterior A)).toEuclideanLin (WithLp.toLp 2 b)
    let x₁ : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
      WithLp.toLp 2 (fun s ↦ x (cemCollarEquiv inInterior (Sum.inl s)))
    (∃! z : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k),
        A₁'.toEuclideanLin z = b') ∧
      (∃! z : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k),
        A₁'.IsLeastSquaresSol b' z) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧ x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' :=
  cem_spotlight_recovery_of_isUnit inInterior
    (isUnit_cemGalerkinStiffness_productBasis hB hψ hE) hAx

/-- **Galerkin weak-form spotlight recovery** for coercive symmetric `B` on `V × ℝ^L_0`: a pair
`(u, U) = (∑ j, uCoeff j • ψ j, ∑ ℓ, α ℓ • E ℓ)` solving the weak Galerkin system for
`I = ∑ ℓ, β ℓ • E ℓ` yields a `PosDef` invertible stiffness matrix and unique spotlight recovery
of `(uCoeff|_{J_in}, α)`. -/
theorem cem_galerkin_spotlight_recovery_of_coercive {V : Type*} {L : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ}
    {ψ : Fin n_v → V} {E : Fin k → ↥(groundedSpace L)}
    (hB : IsCoercive B) (hsym : ∀ w₁ w₂, B w₁ w₂ = B w₂ w₁)
    (hψ : LinearIndependent ℝ ψ) (hE : LinearIndependent ℝ E)
    {uCoeff : Fin n_v → ℝ} {α β : Fin k → ℝ}
    (hw : ∀ s : Fin n_v ⊕ Fin k,
      B (WithLp.toLp 2 (∑ j, uCoeff j • ψ j, ∑ ℓ, α ℓ • E ℓ)) (cemProductBasis ψ E s) =
        cemCurrentFunctional V (∑ ℓ, β ℓ • E ℓ) (cemProductBasis ψ E s)) :
    let A := cemGalerkinStiffness B (cemProductBasis ψ E)
    let A₂ := cemCollarCols inInterior A
    let A₁' := spotlightProj A₂ * cemSpotlightCols inInterior A
    let b' := (spotlightProj A₂).toEuclideanLin (WithLp.toLp 2
      (Sum.elim (0 : Fin n_v → ℝ) ((Matrix.of fun r ℓ ↦ ⟪E r, E ℓ⟫) *ᵥ β)))
    let x₁ : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
      WithLp.toLp 2 (Sum.elim (fun j : { j : Fin n_v // inInterior j } ↦ uCoeff j.1) α)
    A.PosDef ∧ IsUnit A ∧
      (∃! w, A₁'.toEuclideanLin w = b') ∧ (∃! w, A₁'.IsLeastSquaresSol b' w) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧ x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' := by
  intro A A₂ A₁' b' x₁
  have hof_sum : ∀ (s : Finset (Fin n_v ⊕ Fin k))
      (f : Fin n_v ⊕ Fin k → WithLp 2 (V × ↥(groundedSpace L))),
      WithLp.ofLp (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.ofLp (f i) := fun s f ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  have hsum : (∑ s : Fin n_v ⊕ Fin k, Sum.elim uCoeff α s • cemProductBasis ψ E s) =
      WithLp.toLp 2 (∑ j, uCoeff j • ψ j, ∑ ℓ, α ℓ • E ℓ) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, hof_sum, Fintype.sum_sum_type]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have hAx : A *ᵥ Sum.elim uCoeff α =
      Sum.elim (0 : Fin n_v → ℝ) ((Matrix.of fun r ℓ ↦ ⟪E r, E ℓ⟫) *ᵥ β) := by
    rw [← cemCurrentFunctional_productBasis_eq ψ E β]
    exact (cemGalerkin_weak_iff_mulVec B (cemProductBasis ψ E)
      (cemCurrentFunctional V (∑ ℓ, β ℓ • E ℓ)) (Sum.elim uCoeff α)).mp
      fun s ↦ by rw [hsum]; exact hw s
  have hx₁ : x₁ =
      WithLp.toLp 2 (fun s ↦ Sum.elim uCoeff α (cemCollarEquiv inInterior (Sum.inl s))) := by
    apply WithLp.ofLp_injective 2; ext (j | ℓ) <;> rfl
  rcases cem_spotlight_recovery_of_coercive inInterior hB hψ hE hAx with ⟨h1, h2, h3, h4⟩
  exact ⟨posDef_cemGalerkinStiffness_productBasis hB hsym hψ hE,
    isUnit_cemGalerkinStiffness_productBasis hB hψ hE, h1, h2, hx₁.trans h3, hx₁.trans h4⟩

end CollarSpotlight

/-! ### 4. Infinite-Dimensional Sobolev CEM Galerkin Instantiation -/

section SobolevFEM

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (σ : EuclideanSpace ℝ (Fin d) → ℝ) {σ_min σ_max : ℝ}
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hσ_min : 0 < σ_min)
  (hσ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    σ_min ≤ σ x ∧ σ x ≤ σ_max)
  {L : ℕ} (hL : 1 ≤ L) (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
  (hE : ∀ ℓ, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E ℓ))
  (z : Fin L → ℝ) (hz : ∀ ℓ, 0 < z ℓ)
include hd hΩ hconn hσ_meas hσ_min hσ_bd hL hE hz

/-- Invertibility (`IsUnit`) of the Sobolev CEM Galerkin stiffness matrix for linearly independent
`ψ : Fin n_v → W1p volume Ω 2` and `E_basis : Fin k → ↥(groundedSpace L)`. -/
theorem isUnit_cemSobolevGalerkinStiffness
    {n_v k : ℕ} {ψ : Fin n_v → W1p volume Ω 2} {E_basis : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE_basis : LinearIndependent ℝ E_basis) :
    IsUnit (cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis)) :=
  isUnit_cemGalerkinStiffness_productBasis
    (isCoercive_cemSobolevBilin hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz) hψ hE_basis

/-- Symmetric positive definiteness (`PosDef`) of the Sobolev CEM Galerkin stiffness matrix on
`W^{1,2}(Ω) × ℝ^L_0` for linearly independent `ψ` and `E_basis`. -/
theorem posDef_cemSobolevGalerkinStiffness
    {n_v k : ℕ} {ψ : Fin n_v → W1p volume Ω 2} {E_basis : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE_basis : LinearIndependent ℝ E_basis) :
    (cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis)).PosDef :=
  posDef_cemGalerkinStiffness_productBasis
    (isCoercive_cemSobolevBilin hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz)
    (cemSobolevBilin_symm hd hΩ σ hσ_meas hσ_bd E z) hψ hE_basis

/-- Full column rank of the collar-projected Sobolev CEM Galerkin matrix `spotlightProj A₂ * A₁`.
-/
theorem rank_cemSobolev_spotlightProj_mul
    {n_v k : ℕ} (inInterior : Fin n_v → Prop) [DecidablePred inInterior]
    {ψ : Fin n_v → W1p volume Ω 2} {E_basis : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE_basis : LinearIndependent ℝ E_basis) :
    let A := cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis)
    (spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A).rank =
      Fintype.card ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
  rank_cemCollar_spotlightProj_mul inInterior
    (isUnit_cemSobolevGalerkinStiffness hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz hψ
      hE_basis)

/-- **Sobolev CEM collar spotlight recovery**: for any solution `A *ᵥ x = b` of the Sobolev CEM
Galerkin system, `A` is `PosDef` and `IsUnit` and the interior potential and electrode
coefficients `x₁` are uniquely recovered from `A₁' w = b'`. -/
theorem cemSobolev_spotlight_recovery
    {n_v k : ℕ} (inInterior : Fin n_v → Prop) [DecidablePred inInterior]
    {ψ : Fin n_v → W1p volume Ω 2} {E_basis : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE_basis : LinearIndependent ℝ E_basis)
    {x b : Fin n_v ⊕ Fin k → ℝ}
    (hAx : cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis) *ᵥ x = b) :
    let A := cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis)
    let A₂ := cemCollarCols inInterior A
    let A₁' := spotlightProj A₂ * cemSpotlightCols inInterior A
    let b' := (spotlightProj A₂).toEuclideanLin (WithLp.toLp 2 b)
    let x₁ : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
      WithLp.toLp 2 (fun s ↦ x (cemCollarEquiv inInterior (Sum.inl s)))
    A.PosDef ∧ IsUnit A ∧
      (∃! w, A₁'.toEuclideanLin w = b') ∧ (∃! w, A₁'.IsLeastSquaresSol b' w) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧ x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' :=
  ⟨posDef_cemSobolevGalerkinStiffness hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz hψ
      hE_basis,
    isUnit_cemSobolevGalerkinStiffness hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz hψ
      hE_basis,
    cem_spotlight_recovery_of_coercive inInterior
      (isCoercive_cemSobolevBilin hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz)
      hψ hE_basis hAx⟩

/-- **Sobolev CEM Galerkin weak-form spotlight recovery**: a Galerkin pair `(u, U)` solving the
weak form of `cemSobolevBilin` for Kirchhoff current `I = ∑ ℓ, β ℓ • E_basis ℓ` has a `PosDef`,
invertible stiffness matrix and unique collar-spotlight recovery of `(uCoeff|_{J_in}, α)`. -/
theorem cemSobolev_galerkin_spotlight_recovery
    {n_v k : ℕ} (inInterior : Fin n_v → Prop) [DecidablePred inInterior]
    {ψ : Fin n_v → W1p volume Ω 2} {E_basis : Fin k → ↥(groundedSpace L)}
    (hψ : LinearIndependent ℝ ψ) (hE_basis : LinearIndependent ℝ E_basis)
    {uCoeff : Fin n_v → ℝ} {α β : Fin k → ℝ}
    (hw : ∀ s : Fin n_v ⊕ Fin k,
      cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z
        (WithLp.toLp 2 (∑ j, uCoeff j • ψ j, ∑ ℓ, α ℓ • E_basis ℓ))
        (cemProductBasis ψ E_basis s) =
        cemCurrentFunctional (W1p volume Ω 2) (∑ ℓ, β ℓ • E_basis ℓ)
          (cemProductBasis ψ E_basis s)) :
    let A := cemGalerkinStiffness (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z)
      (cemProductBasis ψ E_basis)
    let A₂ := cemCollarCols inInterior A
    let A₁' := spotlightProj A₂ * cemSpotlightCols inInterior A
    let b' := (spotlightProj A₂).toEuclideanLin (WithLp.toLp 2
      (Sum.elim (0 : Fin n_v → ℝ) ((Matrix.of fun r ℓ ↦ ⟪E_basis r, E_basis ℓ⟫) *ᵥ β)))
    let x₁ : EuclideanSpace ℝ ({ j : Fin n_v // inInterior j } ⊕ Fin k) :=
      WithLp.toLp 2 (Sum.elim (fun j : { j : Fin n_v // inInterior j } ↦ uCoeff j.1) α)
    A.PosDef ∧ IsUnit A ∧
      (∃! w, A₁'.toEuclideanLin w = b') ∧ (∃! w, A₁'.IsLeastSquaresSol b' w) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧ x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' :=
  cem_galerkin_spotlight_recovery_of_coercive inInterior
    (isCoercive_cemSobolevBilin hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz)
    (cemSobolevBilin_symm hd hΩ σ hσ_meas hσ_bd E z) hψ hE_basis hw

end SobolevFEM

/-! ### 5. Concrete Nontrivial CEM FEM Spotlight Witnesses -/

section Witness

/-- Concrete two-node, two-electrode CEM FEM witness (`n_v = 2`, `L = 2`, `k = 1`): proves
coercivity of `cemBilin`, positive definiteness and invertibility of the `3 × 3` stiffness matrix,
full column rank `2` of `A₁'`, and exact spotlight recovery of `(u₀, α)`. -/
theorem cem_fem_spotlight_two_node_witness :
    ∃ (B_Ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (T : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (ψ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (E : Fin 1 → ↥(groundedSpace 2)),
      let B := cemBilin B_Ω (fun _ ↦ (1 : ℝ)) T (fun _ ↦ (1 : ℝ))
      let A := cemGalerkinStiffness B (cemProductBasis ψ E)
      let inInterior : Fin 2 → Prop := fun j ↦ j = 0
      let A₁ := cemSpotlightCols inInterior A
      let A₂ := cemCollarCols inInterior A
      let b : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim 0 ![1]
      IsCoercive B ∧ A.PosDef ∧ IsUnit A ∧ (spotlightProj A₂ * A₁).rank = 2 ∧
        ∃ x : Fin 2 ⊕ Fin 1 → ℝ, A *ᵥ x = b ∧
          WithLp.toLp 2 (fun s ↦ x (cemCollarEquiv inInterior (Sum.inl s))) =
            (spotlightProj A₂ * A₁).pinv.toEuclideanLin
              ((spotlightProj A₂).toEuclideanLin (WithLp.toLp 2 b)) := by
  let diff := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let B_Ω := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp diff diff
  let T : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun ℓ ↦ EuclideanSpace.proj (𝕜 := ℝ) ℓ
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let E : Fin 1 → ↥(groundedSpace 2) :=
    fun _ ↦ ⟨WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ), mem_groundedSpace_fin_two_witness⟩
  refine ⟨B_Ω, T, ψ, E, ?_⟩
  intro B A inInterior A₁ A₂ b
  have hB_Ω_symm : ∀ u v, B_Ω u v = B_Ω v u := fun u v ↦ mul_comm (u 1 - u 0) (v 1 - v 0)
  have hB_Ω_nonneg : ∀ u, 0 ≤ B_Ω u u := fun u ↦ mul_self_nonneg _
  have hconst : ∀ u, B_Ω u u = 0 → ∃ α : ℝ, ∀ ℓ : Fin 2, T ℓ u = α • (1 : ℝ) := fun u hu ↦ by
    have h10 : u 1 - u 0 = 0 := mul_self_eq_zero.mp hu
    exact ⟨u 0, fun ℓ ↦ by fin_cases ℓ <;> simp [T, sub_eq_zero.mp h10]⟩
  have hzero : ∀ u, B_Ω u u = 0 → (∀ ℓ : Fin 2, T ℓ u = 0) → u = 0 := fun u _ hT ↦ by
    ext ℓ; exact hT ℓ
  have hcoer : IsCoercive B := isCoercive_cemBilin_of_finiteDimensional
    (by omega) (fun _ ↦ one_pos) (fun _ ↦ one_ne_zero) hB_Ω_nonneg hconst hzero
  have hψ : LinearIndependent ℝ ψ := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hj := congrFun (congrArg WithLp.ofLp hc) j
    fin_cases j <;> simpa [ψ, Fin.sum_univ_two] using hj
  have hE : LinearIndependent ℝ E := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    fin_cases i
    simpa [E] using congrFun (congrArg (fun v : ↥(groundedSpace 2) ↦ WithLp.ofLp v.1) hc) 0
  have hPosDef : A.PosDef := posDef_cemGalerkinStiffness_productBasis hcoer
    (cemBilin_symm _ T _ hB_Ω_symm) hψ hE
  have hUnit : IsUnit A := isUnit_cemGalerkinStiffness_productBasis hcoer hψ hE
  obtain ⟨x, hx⟩ := (mulVec_surjective_iff_isUnit.mpr hUnit) b
  exact ⟨hcoer, hPosDef, hUnit,
    (rank_cemCollar_spotlightProj_mul inInterior hUnit).trans (by simp [inInterior]), x, hx,
    (cem_spotlight_recovery_of_isUnit inInterior hUnit hx).2.2.1⟩

private lemma linearIndependent_unitBall_const_coord :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    LinearIndependent ℝ (fun j : Fin 2 ↦
      if j = 0 then constW1p (Ω := Ω) measure_ball_lt_top 1 else coordW1pBall (d := 2) 1 0) := by
  intro Ω; rw [Fintype.linearIndependent_iff]; intro c hc
  set u₀ := constW1p (Ω := Ω) measure_ball_lt_top 1
  set u₁ := coordW1pBall (d := 2) 1 0
  have hval0 : W1p.value (∑ j : Fin 2, c j • (if j = 0 then u₀ else u₁)) = 0 := by
    rw [hc, ← W1p.valueL_apply, map_zero]
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c 0 + c 1 * x 0) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] 0 := by
    filter_upwards [W1p.value_finsetSum_ae Finset.univ (fun j : Fin 2 ↦
        c j • (if j = 0 then u₀ else u₁)),
      W1p.value_smul_ae (c 0) u₀, W1p.value_smul_ae (c 1) u₁,
      value_constW1p_ae (Ω := Ω) measure_ball_lt_top 1,
      value_coordW1pBall_ae (d := 2) 1 0,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with
      x hsum hs0 hs1 hc0 hc1 hz
    have h0x : W1p.value (∑ j : Fin 2, c j • (if j = 0 then u₀ else u₁)) x = 0 := by
      rw [hval0, hz, Pi.zero_apply]
    rw [hsum, Fin.sum_univ_two] at h0x
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [ite_true, h10, ite_false] at h0x
    rw [hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hc0, hc1,
      mul_one] at h0x
    rw [Pi.zero_apply]; exact h0x
  have hex : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen S → S.Nonempty →
      S ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → ∃ x ∈ S, c 0 + c 1 * x 0 = 0 :=
    fun {S} hS hne hsub ↦ by
      by_contra hnone; push Not at hnone
      have h0 : ∀ᵐ x ∂volume.restrict S, False :=
        ((ae_restrict_mem hS.measurableSet).and
          (ae_restrict_of_ae_restrict_of_subset hsub hae)).mono fun x hx ↦ (hnone x hx.1) hx.2
      exact (hS.measure_pos volume hne).ne'
        (by simpa [Measure.restrict_apply_univ] using ae_iff.mp h0)
  have hnorm : ∀ a : ℝ, |a| = 1 / 2 → ‖WithLp.toLp 2 (![a, 0] : Fin 2 → ℝ)‖ < 1 := fun a ha ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine (Real.sqrt_lt' one_pos).mpr ?_; simp [Real.norm_eq_abs, ha]; norm_num
  have hc0_cont : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
  obtain ⟨x₀, hx₀, heq₀⟩ := hex (isOpen_ball.inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) hc0_cont))
    ⟨WithLp.toLp 2 ![-1 / 2, 0],
      ⟨mem_ball_zero_iff.mpr (hnorm (-1 / 2) (by norm_num)),
       show (-1 / 2 : ℝ) < 0 by norm_num⟩⟩
    Set.inter_subset_left
  obtain ⟨x₁, hx₁, heq₁⟩ := hex (isOpen_ball.inter
      (isOpen_lt hc0_cont (PiLp.continuous_apply 2 _ 0)))
    ⟨WithLp.toLp 2 ![1 / 2, 0],
      ⟨mem_ball_zero_iff.mpr (hnorm (1 / 2) (by norm_num)),
       show (0 : ℝ) < 1 / 2 by norm_num⟩⟩
    Set.inter_subset_left
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linarith [heq₀, heq₁] : c 1 * (x₁ 0 - x₀ 0) = 0)).resolve_right
      (by linarith [show x₀ 0 < 0 from hx₀.2, show (0 : ℝ) < x₁ 0 from hx₁.2])
  have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at heq₀; exact heq₀
  intro j; fin_cases j <;> assumption

/-- Concrete infinite-dimensional Sobolev FEM witness on `Ω = B(0, 1) ⊆ ℝ²` with antipodal
semicircle electrodes, `σ ≡ 1`, `z ≡ 1`, linearly independent `W^{1,2}(Ω)` basis
`{constW1p 1, coordW1pBall 1 0}`, and grounded electrode basis `(1, -1)`: the `3 × 3` Sobolev
CEM Galerkin stiffness matrix is `PosDef` and `IsUnit`, and collar spotlighting has rank `2`. -/
theorem cemSobolev_unitBall_galerkin_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
        one_pos 0).isBoundedLipschitzDomain
    let E : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun ℓ ↦ if ℓ = 0 then {x | 0 < x 0} else {x | x 0 < 0}
    let ψ : Fin 2 → W1p volume Ω 2 := fun j ↦
      if j = 0 then constW1p measure_ball_lt_top 1 else coordW1pBall (d := 2) 1 0
    let E_basis : Fin 1 → ↥(groundedSpace 2) :=
      fun _ ↦ ⟨WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ), mem_groundedSpace_fin_two_witness⟩
    let A := cemGalerkinStiffness (cemSobolevBilin zero_lt_two hLip (fun _ ↦ 1)
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) E (fun _ ↦ 1))
      (cemProductBasis ψ E_basis)
    let inInterior : Fin 2 → Prop := fun j ↦ j = 0
    A.PosDef ∧ IsUnit A ∧
      (spotlightProj (cemCollarCols inInterior A) * cemSpotlightCols inInterior A).rank = 2 := by
  intro Ω hLip E ψ E_basis A inInterior
  have hconn := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have hE_pos := cemSobolev_unitBall_witness.1
  have hψ : LinearIndependent ℝ ψ := linearIndependent_unitBall_const_coord
  have hE_basis : LinearIndependent ℝ E_basis := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    fin_cases i
    simpa [E_basis] using congrFun (congrArg (fun v : ↥(groundedSpace 2) ↦ WithLp.ofLp v.1) hc) 0
  refine ⟨posDef_cemSobolevGalerkinStiffness zero_lt_two hLip hconn _ aestronglyMeasurable_const
      one_pos (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) (by omega) E hE_pos _ (fun _ ↦ one_pos)
      hψ hE_basis,
    isUnit_cemSobolevGalerkinStiffness zero_lt_two hLip hconn _ aestronglyMeasurable_const
      one_pos (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) (by omega) E hE_pos _ (fun _ ↦ one_pos)
      hψ hE_basis,
    (rank_cemSobolev_spotlightProj_mul zero_lt_two hLip hconn _ aestronglyMeasurable_const
      one_pos (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) (by omega) E hE_pos _ (fun _ ↦ one_pos)
      inInterior hψ hE_basis).trans (by simp [inInterior])⟩

end Witness

end Papers.arxiv_2509_15512
