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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2509_15512.ForwardSpotlight

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spotlight Direct-Sum Splitting and Exact Recovery

Formalization of column-block injectivity, direct-sum splitting, full column rank of the
projected forward operator $A_1' = P^\perp A_1$, exact spotlight least-squares recovery,
square-matrix specialization, and sharpness witnesses from Section 2 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Direct-sum splitting, full column rank, and exact spotlight recovery**:
  - `mulVec_injective_toCols₁_of_fromCols`, `mulVec_injective_toCols₂_of_fromCols`,
    `disjoint_range_toEuclideanLin_of_fromCols_injective`,
    `isCompl_range_toEuclideanLin_of_fromCols_bijective`:
    linear independence of column blocks and direct-sum splitting
    $\mathbb{R}^m = \mathcal{R}(A_1) \oplus \mathcal{R}(A_2)$.
  - `mulVec_injective_spotlightProj_mul_of_fromCols_injective`,
    `rank_spotlightProj_mul_of_fromCols_injective`,
    `isUnit_conjTranspose_mul_spotlightProj_mul_of_fromCols_injective`,
    `conjTranspose_spotlightProj_mul_self`,
    `spotlightProj_mul_pinv_eq_of_fromCols_injective`,
    `existsUnique_isLeastSquaresSol_of_mulVec_injective`,
    `existsUnique_isLeastSquaresSol_spotlight_of_fromCols_injective`,
    `eq_pinv_spotlightProj_mul_of_fromCols_injective`.
  - Square `Fin n` invertible specialization (`hk : k ≤ n`):
    `finrank_range_submatrix_finLeft_of_isUnit`,
    `finrank_range_submatrix_finRight_of_isUnit`,
    `isCompl_range_submatrix_fin_of_isUnit`,
    `rank_spotlightProj_mul_submatrix_fin_of_isUnit`,
    `nontrivial_orthogonal_range_finRight_of_pos`,
    `take_eq_pinv_spotlightProj_mul_of_isUnit`.
- **Concrete witnesses**:
  - `spotlight_recovery_fin_two_witness`,
    `not_mulVec_injective_spotlightProj_mul_singular_witness`,
    `orthogonal_range_toEuclideanLin_one_fin_two_eq_bot`.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Section 2, lines 191–286 (`\label{sec:forward}`, `\label{full}`, `\label{projected}`):
    `isCompl_range_toEuclideanLin_of_fromCols_bijective`,
    `mulVec_injective_spotlightProj_mul_of_fromCols_injective`,
    `eq_pinv_spotlightProj_mul_of_fromCols_injective`,
    `take_eq_pinv_spotlightProj_mul_of_isUnit`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

section ColsInjective

variable {𝕜 m n₁ n₂ : Type*} [Semiring 𝕜] [Fintype n₁] [Fintype n₂]

/-- If `(fromCols A₁ A₂).mulVec` is injective, then `A₁.mulVec` is injective. -/
theorem mulVec_injective_toCols₁_of_fromCols {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    Function.Injective A₁.mulVec := by
  intro v₁ v₁' hv
  have hsum : fromCols A₁ A₂ *ᵥ Sum.elim v₁ 0 = fromCols A₁ A₂ *ᵥ Sum.elim v₁' 0 := by
    rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, hv]
  have heq := congrFun (hA hsum)
  ext i
  exact heq (Sum.inl i)

/-- If `(fromCols A₁ A₂).mulVec` is injective, then `A₂.mulVec` is injective. -/
theorem mulVec_injective_toCols₂_of_fromCols {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    Function.Injective A₂.mulVec := by
  intro v₂ v₂' hv
  have hsum : fromCols A₁ A₂ *ᵥ Sum.elim 0 v₂ = fromCols A₁ A₂ *ᵥ Sum.elim 0 v₂' := by
    rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, hv]
  have heq := congrFun (hA hsum)
  ext j
  exact heq (Sum.inr j)

end ColsInjective

section Recovery

variable {𝕜 m n₁ n₂ : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- Bridge between injectivity of `A.toEuclideanLin` and injectivity of `A.mulVec`. -/
private lemma toEuclideanLin_injective_iff_mulVec_injective {m₀ n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m₀ n 𝕜) :
    Function.Injective A.toEuclideanLin ↔ Function.Injective A.mulVec := by
  constructor
  · intro h v₁ v₂ hv
    have heq : A.toEuclideanLin (WithLp.toLp 2 v₁) = A.toEuclideanLin (WithLp.toLp 2 v₂) := by
      ext i
      simpa only [toLpLin_apply, WithLp.ofLp_toLp] using congrFun hv i
    exact congrArg WithLp.ofLp (h heq)
  · intro h x y hxy
    ext i
    have hv : A *ᵥ x.ofLp = A *ᵥ y.ofLp := by
      ext j
      simpa only [toLpLin_apply, WithLp.ofLp_toLp] using
        congrArg (fun z : EuclideanSpace 𝕜 m₀ ↦ z j) hxy
    exact congrFun (h hv) i

omit [Fintype m] [DecidableEq m] in
/-- If `(fromCols A₁ A₂).mulVec` is injective, then `\mathrm{range}(A_1)` and
`\mathrm{range}(A_2)` have trivial intersection. -/
theorem disjoint_range_toEuclideanLin_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    Disjoint (LinearMap.range A₁.toEuclideanLin) (LinearMap.range A₂.toEuclideanLin) := by
  rw [Submodule.disjoint_def]
  rintro z ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
  have hzero :
      (fromCols A₁ A₂).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, -x₂)) = 0 := by
    rw [fromCols_toEuclideanLin_sumEquivProd_symm, map_neg, hx₂, add_neg_cancel]
  have hinj : Function.Injective (fromCols A₁ A₂).toEuclideanLin :=
    (toEuclideanLin_injective_iff_mulVec_injective _).mpr hA
  have hpair : EuclideanSpace.sumEquivProd.symm (x₁, -x₂) = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  have hx12 := congrArg EuclideanSpace.sumEquivProd hpair
  rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at hx12
  have hx1 : x₁ = 0 := congrArg Prod.fst hx12
  rw [hx1, map_zero]

omit [Fintype m] [DecidableEq m] in
/-- If `(fromCols A₁ A₂).mulVec` is bijective, then the ambient space splits as the direct sum
`\mathrm{range}(A_1) \oplus \mathrm{range}(A_2)`. -/
theorem isCompl_range_toEuclideanLin_of_fromCols_bijective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Bijective (fromCols A₁ A₂).mulVec) :
    IsCompl (LinearMap.range A₁.toEuclideanLin) (LinearMap.range A₂.toEuclideanLin) := by
  refine ⟨disjoint_range_toEuclideanLin_of_fromCols_injective hA.1, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro y _
  obtain ⟨v, hv⟩ := hA.2 y.ofLp
  let x : EuclideanSpace 𝕜 (n₁ ⊕ n₂) := WithLp.toLp 2 v
  have hxy : (fromCols A₁ A₂).toEuclideanLin x = y := by
    ext i
    simpa only [x, toLpLin_apply, WithLp.ofLp_toLp] using congrFun hv i
  rw [← hxy, fromCols_toEuclideanLin_apply]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

omit [DecidableEq n₁] in
/-- **Full column rank of the projected operator `A₁' = P^\perp A₁`**:
if `(fromCols A₁ A₂).mulVec` is injective, then `(spotlightProj A₂ * A₁).mulVec` is
injective. -/
theorem mulVec_injective_spotlightProj_mul_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    Function.Injective (spotlightProj A₂ * A₁).mulVec := by
  classical
  rw [← toEuclideanLin_injective_iff_mulVec_injective, injective_iff_map_eq_zero]
  intro z hz
  rw [toLpLin_mul_same, LinearMap.comp_apply] at hz
  have hker : A₁.toEuclideanLin z ∈ LinearMap.ker (spotlightProj A₂).toEuclideanLin := hz
  rw [ker_toEuclideanLin_spotlightProj] at hker
  have hdisj := disjoint_range_toEuclideanLin_of_fromCols_injective hA
  have hzero : A₁.toEuclideanLin z = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ (LinearMap.mem_range_self _ z) hker
  have hA₁ : Function.Injective A₁.toEuclideanLin :=
    (toEuclideanLin_injective_iff_mulVec_injective A₁).mpr
      (mulVec_injective_toCols₁_of_fromCols hA)
  exact hA₁ (hzero.trans (map_zero _).symm)

omit [DecidableEq n₁] in
/-- If `(fromCols A₁ A₂).mulVec` is injective, then `(spotlightProj A₂ * A₁).rank = card n₁`. -/
theorem rank_spotlightProj_mul_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    (spotlightProj A₂ * A₁).rank = Fintype.card n₁ :=
  (Matrix.rank_eq_card_iff_mulVec_injective _).mpr
    (mulVec_injective_spotlightProj_mul_of_fromCols_injective hA)

/-- If `(fromCols A₁ A₂).mulVec` is injective, the normal matrix `(A₁')^* A₁'` is invertible. -/
theorem isUnit_conjTranspose_mul_spotlightProj_mul_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    IsUnit ((spotlightProj A₂ * A₁)ᴴ * (spotlightProj A₂ * A₁)) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr
    (mulVec_injective_spotlightProj_mul_of_fromCols_injective hA)

omit [Fintype n₁] [DecidableEq n₁] in
/-- Algebraic simplification `(P^\perp A₁)^* (P^\perp A₁) = A₁^* P^\perp A₁`. -/
theorem conjTranspose_spotlightProj_mul_self (A₁ : Matrix m n₁ 𝕜) (A₂ : Matrix m n₂ 𝕜) :
    (spotlightProj A₂ * A₁)ᴴ * (spotlightProj A₂ * A₁) = A₁ᴴ * spotlightProj A₂ * A₁ := by
  rw [Matrix.conjTranspose_mul, (isHermitian_spotlightProj A₂).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spotlightProj A₂), (isIdempotentElem_spotlightProj A₂).eq,
    ← Matrix.mul_assoc]

/-- Under injectivity of `(fromCols A₁ A₂).mulVec`, the pseudoinverse of `A₁' = P^\perp A₁`
equals `((A₁')^* A₁')⁻¹ (A₁')^*`. -/
theorem spotlightProj_mul_pinv_eq_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) :
    (spotlightProj A₂ * A₁).pinv =
      ((spotlightProj A₂ * A₁)ᴴ * (spotlightProj A₂ * A₁))⁻¹ * (spotlightProj A₂ * A₁)ᴴ :=
  Matrix.pinv_eq_of_mulVec_injective
    (mulVec_injective_spotlightProj_mul_of_fromCols_injective hA)

omit [DecidableEq m] in
/-- Uniqueness of the least-squares solution for any matrix with injective `mulVec`. -/
theorem existsUnique_isLeastSquaresSol_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix m n 𝕜} (hB : Function.Injective B.mulVec) (b : EuclideanSpace 𝕜 m) :
    ∃! x : EuclideanSpace 𝕜 n, B.IsLeastSquaresSol b x := by
  classical
  refine ⟨B.pinv.toEuclideanLin b, B.isLeastSquaresSol_pinv b, fun x hx ↦ ?_⟩
  dsimp only at hx
  rw [isLeastSquaresSol_iff_toEuclideanLin_eq] at hx
  have hpinv : B.toEuclideanLin (B.pinv.toEuclideanLin b) = (B * B.pinv).toEuclideanLin b :=
    isLeastSquaresSol_iff_toEuclideanLin_eq.mp (B.isLeastSquaresSol_pinv b)
  have hlinj : Function.Injective B.toEuclideanLin :=
    (toEuclideanLin_injective_iff_mulVec_injective B).mpr hB
  exact hlinj (hx.trans hpinv.symm)

/-- Under injectivity of `(fromCols A₁ A₂).mulVec`, the projected least-squares problem for
`A₁' = spotlightProj A₂ * A₁` and `b'` has a unique solution, equal to `(A₁')^\dagger b'`. -/
theorem existsUnique_isLeastSquaresSol_spotlight_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec) (b' : EuclideanSpace 𝕜 m) :
    ∃! x₁' : EuclideanSpace 𝕜 n₁, (spotlightProj A₂ * A₁).IsLeastSquaresSol b' x₁' :=
  existsUnique_isLeastSquaresSol_of_mulVec_injective
    (mulVec_injective_spotlightProj_mul_of_fromCols_injective hA) b'

/-- **Exact spotlight recovery** for a partitioned linear system `(fromCols A₁ A₂) x = b`:
if `(fromCols A₁ A₂).mulVec` is injective, then `x₁ = (EuclideanSpace.sumEquivProd x).1` is the
unique exact solution to `A₁' z = b'`, the unique least-squares solution to `A₁' z = b'`, and
satisfies `x₁ = (A₁')^\dagger b' = ((A₁')^* A₁')⁻¹ (A₁')^* b'`. -/
theorem eq_pinv_spotlightProj_mul_of_fromCols_injective
    {A₁ : Matrix m n₁ 𝕜} {A₂ : Matrix m n₂ 𝕜}
    (hA : Function.Injective (fromCols A₁ A₂).mulVec)
    {x : EuclideanSpace 𝕜 (n₁ ⊕ n₂)} {b : EuclideanSpace 𝕜 m}
    (hb : (fromCols A₁ A₂).toEuclideanLin x = b) :
    let x₁ := (EuclideanSpace.sumEquivProd x).1
    let A₁' := spotlightProj A₂ * A₁
    let b' := (spotlightProj A₂).toEuclideanLin b
    (∃! z : EuclideanSpace 𝕜 n₁, A₁'.toEuclideanLin z = b') ∧
      (∃! z : EuclideanSpace 𝕜 n₁, A₁'.IsLeastSquaresSol b' z) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧
      x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' := by
  intro x₁ A₁' b'
  have hproj : A₁'.toEuclideanLin x₁ = b' := by
    have hf :=
      spotlight_forward_fromCols_eq A₁ A₂ (ε := 0) (by simpa only [add_zero] using hb.symm)
    simpa only [A₁', b', x₁, map_zero, add_zero] using hf.symm
  have hA₁' : Function.Injective A₁'.mulVec :=
    mulVec_injective_spotlightProj_mul_of_fromCols_injective hA
  have hlinj : Function.Injective A₁'.toEuclideanLin :=
    (toEuclideanLin_injective_iff_mulVec_injective A₁').mpr hA₁'
  have hls : A₁'.IsLeastSquaresSol b' x₁ := by
    rw [Matrix.isLeastSquaresSol_iff]
    intro y
    rw [hproj, sub_self, norm_zero]
    exact norm_nonneg _
  have hls_uniq := existsUnique_isLeastSquaresSol_of_mulVec_injective hA₁' b'
  have hpinv : x₁ = A₁'.pinv.toEuclideanLin b' :=
    hls_uniq.unique hls (A₁'.isLeastSquaresSol_pinv b')
  have hgram : x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' := by
    rw [hpinv, spotlightProj_mul_pinv_eq_of_fromCols_injective hA]
  exact ⟨⟨x₁, hproj, fun z hz ↦ hlinj (hz.trans hproj.symm)⟩,
    ⟨x₁, hls, fun z hz ↦ hls_uniq.unique hz hls⟩, hpinv, hgram⟩

end Recovery

section FinSquare

/-- Equivalence splitting `Fin k ⊕ Fin (n - k) ≃ Fin n` for `k ≤ n`. -/
private def finPartitionEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private lemma finPartitionEquiv_inl {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    finPartitionEquiv hk (Sum.inl i) = Fin.castLE hk i := by
  ext
  simp [finPartitionEquiv]

private lemma finPartitionEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) :
    finPartitionEquiv hk (Sum.inr j) = ⟨k + j.1, by omega⟩ := by
  ext
  simp [finPartitionEquiv]

private lemma submatrix_finPartitionEquiv_eq_fromCols {α : Type*} {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) α) (hk : k ≤ n) :
    A.submatrix id (finPartitionEquiv hk) =
      fromCols (A.submatrix id (Fin.castLE hk))
        (A.submatrix id (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))) := by
  ext i s
  rcases s with i₁ | i₂
  · simp [finPartitionEquiv_inl]
  · simp [finPartitionEquiv_inr]

private lemma mulVec_injective_submatrix_finPartitionEquiv {K : Type*} [Field K] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hk : k ≤ n) :
    Function.Injective (A.submatrix id (finPartitionEquiv hk)).mulVec := by
  have hAinj : Function.Injective A.mulVec := mulVec_injective_iff_isUnit.mpr hA
  intro v w hvw
  have hcomp : A *ᵥ (v ∘ (finPartitionEquiv hk).symm) =
      A *ᵥ (w ∘ (finPartitionEquiv hk).symm) := by
    simpa only [submatrix_mulVec_equiv, id_eq, Function.comp_id] using hvw
  have hfn := hAinj hcomp
  ext s
  have := congrFun hfn (finPartitionEquiv hk s)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this

private lemma mulVec_bijective_submatrix_finPartitionEquiv {K : Type*} [Field K] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A) (hk : k ≤ n) :
    Function.Bijective (A.submatrix id (finPartitionEquiv hk)).mulVec := by
  refine ⟨mulVec_injective_submatrix_finPartitionEquiv hA hk, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.mpr hA) y
  refine ⟨u ∘ finPartitionEquiv hk, ?_⟩
  have hsub : (A.submatrix id (finPartitionEquiv hk)) *ᵥ (u ∘ finPartitionEquiv hk) =
      A *ᵥ ((u ∘ finPartitionEquiv hk) ∘ (finPartitionEquiv hk).symm) := by
    rw [submatrix_mulVec_equiv]
    rfl
  rw [hsub]
  have hid : (u ∘ finPartitionEquiv hk) ∘ (finPartitionEquiv hk).symm = u := by
    ext j; simp
  rw [hid, hu]

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- For an invertible square matrix `A` partitioned as `[A₁ A₂]` with `A₁` having `k ≤ n`
columns, the range of `A₁` has dimension `k`. -/
theorem finrank_range_submatrix_finLeft_of_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hk : k ≤ n) :
    Module.finrank 𝕜
        (LinearMap.range (A.submatrix id (Fin.castLE hk)).toEuclideanLin) = k := by
  have hsub := mulVec_injective_submatrix_finPartitionEquiv hA hk
  rw [submatrix_finPartitionEquiv_eq_fromCols] at hsub
  have h1 := mulVec_injective_toCols₁_of_fromCols hsub
  rw [← rank_eq_finrank_range_toEuclideanLin,
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr h1, Fintype.card_fin]

/-- For an invertible square matrix `A` partitioned as `[A₁ A₂]` with `A₂` having `n - k`
columns, the range of `A₂` has dimension `n - k`. -/
theorem finrank_range_submatrix_finRight_of_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hk : k ≤ n) :
    Module.finrank 𝕜
        (LinearMap.range
          (A.submatrix id
            (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))).toEuclideanLin) =
      n - k := by
  have hsub := mulVec_injective_submatrix_finPartitionEquiv hA hk
  rw [submatrix_finPartitionEquiv_eq_fromCols] at hsub
  have h2 := mulVec_injective_toCols₂_of_fromCols hsub
  rw [← rank_eq_finrank_range_toEuclideanLin,
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr h2, Fintype.card_fin]

/-- For an invertible square matrix `A` partitioned as `[A₁ A₂]` at index `k ≤ n`,
`EuclideanSpace 𝕜 (Fin n)` decomposes as the direct sum
`\mathrm{range}(A_1) \oplus \mathrm{range}(A_2)`. -/
theorem isCompl_range_submatrix_fin_of_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hk : k ≤ n) :
    IsCompl
      (LinearMap.range (A.submatrix id (Fin.castLE hk)).toEuclideanLin)
      (LinearMap.range
        (A.submatrix id
          (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))).toEuclideanLin) := by
  have hbij := mulVec_bijective_submatrix_finPartitionEquiv hA hk
  rw [submatrix_finPartitionEquiv_eq_fromCols] at hbij
  exact isCompl_range_toEuclideanLin_of_fromCols_bijective hbij

/-- For an invertible square matrix `A` partitioned as `[A₁ A₂]` at index `k ≤ n`, the
projected matrix `A₁' = spotlightProj A₂ * A₁` has injective `mulVec` and rank `k`. -/
theorem rank_spotlightProj_mul_submatrix_fin_of_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hk : k ≤ n) :
    let A₁ := A.submatrix id (Fin.castLE hk)
    let A₂ := A.submatrix id (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))
    Function.Injective (spotlightProj A₂ * A₁).mulVec ∧
      (spotlightProj A₂ * A₁).rank = k := by
  intro A₁ A₂
  have hsub := mulVec_injective_submatrix_finPartitionEquiv hA hk
  rw [submatrix_finPartitionEquiv_eq_fromCols] at hsub
  refine ⟨mulVec_injective_spotlightProj_mul_of_fromCols_injective hsub, ?_⟩
  simpa only [Fintype.card_fin] using rank_spotlightProj_mul_of_fromCols_injective hsub

/-- When `0 < k ≤ n`, the spotlight subspace `\mathrm{range}(A_2)^\perp` for the trailing
`n - k` columns is nontrivial. -/
theorem nontrivial_orthogonal_range_finRight_of_pos (A : Matrix (Fin n) (Fin n) 𝕜)
    {hk : k ≤ n} (hk0 : 0 < k) :
    let A₂ := A.submatrix id (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))
    Nontrivial (LinearMap.range A₂.toEuclideanLin)ᗮ := by
  refine nontrivial_orthogonal_range_toEuclideanLin_of_card_lt _ ?_
  simp only [Fintype.card_fin]
  omega

/-- **Square-matrix spotlight recovery** for an invertible matrix `A` partitioned as `[A₁ A₂]`
at `k ≤ n`: if `A x = b`, then the first `k` entries `x₁ = EuclideanSpace.take hk x` are the
unique exact solution and unique least-squares solution to the projected system `A₁' z = b'`,
and satisfy `x₁ = (A₁')^\dagger b' = ((A₁')^* A₁')⁻¹ (A₁')^* b'`. -/
theorem take_eq_pinv_spotlightProj_mul_of_isUnit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) (hk : k ≤ n) {x b : EuclideanSpace 𝕜 (Fin n)}
    (hb : A.toEuclideanLin x = b) :
    let A₁ := A.submatrix id (Fin.castLE hk)
    let A₂ := A.submatrix id (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))
    let A₁' := spotlightProj A₂ * A₁
    let b' := (spotlightProj A₂).toEuclideanLin b
    let x₁ := EuclideanSpace.take hk x
    (∃! z : EuclideanSpace 𝕜 (Fin k), A₁'.toEuclideanLin z = b') ∧
      (∃! z : EuclideanSpace 𝕜 (Fin k), A₁'.IsLeastSquaresSol b' z) ∧
      x₁ = A₁'.pinv.toEuclideanLin b' ∧
      x₁ = ((A₁'ᴴ * A₁')⁻¹ * A₁'ᴴ).toEuclideanLin b' := by
  intro A₁ A₂ A₁' b' x₁
  have hsub := mulVec_injective_submatrix_finPartitionEquiv hA hk
  rw [submatrix_finPartitionEquiv_eq_fromCols] at hsub
  let y : EuclideanSpace 𝕜 (Fin k ⊕ Fin (n - k)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finPartitionEquiv hk).symm x
  have hy_fst : (EuclideanSpace.sumEquivProd y).1 = x₁ := by
    ext i
    simp [y, x₁, EuclideanSpace.take_apply, Equiv.piCongrLeft'_apply, finPartitionEquiv_inl]
  have hy_eq : (fromCols A₁ A₂).toEuclideanLin y = b := by
    rw [← hb]
    ext i
    have hmul : (fromCols A₁ A₂) *ᵥ y.ofLp = A *ᵥ x.ofLp := by
      rw [← submatrix_finPartitionEquiv_eq_fromCols A hk, submatrix_mulVec_equiv,
        Function.comp_id]
      congr 1
      ext j
      simp [y, Equiv.piCongrLeft'_apply]
    simpa only [toLpLin_apply, WithLp.ofLp_toLp] using congrFun hmul i
  have hrec := eq_pinv_spotlightProj_mul_of_fromCols_injective hsub hy_eq
  simpa only [hy_fst] using hrec

end FinSquare

section Witnesses

/-- Concrete `2 × 2` non-orthogonal invertible witness verifying `clutterProj`, `spotlightProj`,
full column rank of `A₁'`, and exact recovery `x₁ = (A₁')^\dagger b'`. Here
`A = !![1, 1; 0, 1]`, `x = (3, 5)`, `b = (8, 5)`, and `P^\perp b = (3/2, -3/2)`. -/
theorem spotlight_recovery_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      EuclideanSpace.sumEquivProd.symm (WithLp.toLp 2 ![3], WithLp.toLp 2 ![5])
    let b : EuclideanSpace ℝ (Fin 2) := (fromCols A₁ A₂).toEuclideanLin x
    clutterProj A₂ = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]] ∧
      spotlightProj A₂ = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] ∧
      spotlightProj A₂ * A₁ = Matrix.of ![![1 / 2], ![-1 / 2]] ∧
      (spotlightProj A₂ * A₁).rank = 1 ∧
      ((spotlightProj A₂ * A₁).pinv.toEuclideanLin ((spotlightProj A₂).toEuclideanLin b)) =
        WithLp.toLp 2 ![3] := by
  intro A₁ A₂ x b
  have hA₂ : Function.Injective A₂.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0
    ext j
    fin_cases j
    simpa [A₂, Matrix.mulVec, dotProduct] using h0
  have hA₂g : A₂ᴴ * A₂ = Matrix.of ![![(2 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [A₂, Matrix.mul_apply]
    norm_num
  have hA₂inv : (A₂ᴴ * A₂)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    rw [hA₂g, Matrix.inv_def, Matrix.det_fin_one_of]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.adjugate_fin_one]
  have hP : clutterProj A₂ = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    rw [clutterProj_eq_of_mulVec_injective hA₂, hA₂inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.mul_apply]
  have hPperp : spotlightProj A₂ = Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [spotlightProj_eq_one_sub_clutterProj, hP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hA₁' : spotlightProj A₂ * A₁ = Matrix.of ![![(1 / 2 : ℝ)], ![-1 / 2]] := by
    rw [hPperp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : Function.Injective (fromCols A₁ A₂).mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp [A₁, A₂, Matrix.mulVec, dotProduct] at h0 h1
    ext s
    rcases s with i | j
    · fin_cases i; dsimp; linarith
    · fin_cases j; dsimp; linarith
  have hrec := eq_pinv_spotlightProj_mul_of_fromCols_injective hA (b := b) rfl
  have hrank : (spotlightProj A₂ * A₁).rank = 1 :=
    rank_spotlightProj_mul_of_fromCols_injective hA
  have hfst : (EuclideanSpace.sumEquivProd x).1 = WithLp.toLp 2 ![3] := by
    simp [x]
  refine ⟨hP, hPperp, hA₁', hrank, ?_⟩
  rw [← hfst]
  exact hrec.2.2.1.symm

/-- Sharpness witness for `mulVec_injective_spotlightProj_mul_of_fromCols_injective`:
when `A₁ = A₂ = !![1; 0]`, `fromCols A₁ A₂` is singular (`mulVec` not injective), and
`spotlightProj A₂ * A₁ = 0` fails to have full column rank. -/
theorem not_mulVec_injective_spotlightProj_mul_singular_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    ¬ Function.Injective (fromCols A₁ A₂).mulVec ∧
      spotlightProj A₂ * A₁ = 0 ∧
      ¬ Function.Injective (spotlightProj A₂ * A₁).mulVec := by
  intro A₁ A₂
  have hnotA : ¬ Function.Injective (fromCols A₁ A₂).mulVec := by
    intro hinj
    have heq : fromCols A₁ A₂ *ᵥ Sum.elim ![1] ![-1] = fromCols A₁ A₂ *ᵥ 0 := by
      ext i
      fin_cases i <;> simp [A₁, A₂, Matrix.mulVec, dotProduct]
    have h0 := congrFun (hinj heq) (Sum.inl 0)
    simp at h0
  have hzero : spotlightProj A₂ * A₁ = 0 := by
    have heq : A₁ = A₂ := rfl
    rw [heq, spotlightProj_mul]
  have hnotA₁' : ¬ Function.Injective (spotlightProj A₂ * A₁).mulVec := by
    rw [hzero]
    intro hinj
    have h0 := congrFun (hinj (by simp : (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![1] = 0 *ᵥ ![0])) 0
    simp at h0
  exact ⟨hnotA, hzero, hnotA₁'⟩

/-- Sharpness witness for `nontrivial_orthogonal_range_toEuclideanLin_of_card_lt`: when
`m = n₂ = 2` and `A₂ = 1`, `\mathrm{range}(A_2)^\perp = \bot`. -/
theorem orthogonal_range_toEuclideanLin_one_fin_two_eq_bot :
    (LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)ᗮ = ⊥ := by
  have hrange : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = ⊤ := by
    rw [toLpLin_one]
    exact LinearMap.range_id
  rw [hrange, Submodule.top_orthogonal_eq_bot]

end Witnesses

end Papers.arxiv_2509_15512
