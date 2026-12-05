module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octave Mestoudjian, Pablo Arrighi, "A
   self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von
   Neumann algebras", arXiv:2507.08856, https://arxiv.org/abs/2507.08856. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08856.EqualRankCorners
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-Factor Tensor-Product Decomposition of Connected Blocks

Formalization (in Lean with standard axioms) of the tensor-product isomorphism for a connected
block of a finite-dimensional concrete von Neumann algebra: equal-rank corner projections induce a
unitary equivalence `V : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`
taking each `Q i` to `tensorProj p q i`, the off-diagonal corners of `V B V^*` factor as
`|i⟩⟨j| ⊗ B_{ij}` with `B_{ij} B_{ij}^* = B_{ij}^* B_{ij} = r • 1`, a block-diagonal gauge
unitary `W` aligns all matrix units simultaneously, and the composite unitary `U = V.trans W`
identifies `B` with `B(ℂ^p) ⊗ 1_{ℂ^q}`.

## Main declarations

* `Papers.arxiv_2507_08856.ket`, `Papers.arxiv_2507_08856.tensorProj`,
  `Papers.arxiv_2507_08856.ketEmbed`, `Papers.arxiv_2507_08856.tensorBlock`: standard ket basis
  vectors, tensor-factor projectors `|i⟩⟨i| ⊗ 1`, factor embeddings `y ↦ |i⟩ ⊗ y`, and
  `(i, j)`-block extraction on `EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`.
* `Papers.arxiv_2507_08856.equalRankTensorEquiv`,
  `Papers.arxiv_2507_08856.equalRankTensorEquiv_conj_proj`,
  `Papers.arxiv_2507_08856.local_unitary_block`: construction of `V` and the repaired
  cross-corner tensor factorization `B_{ij} B_{ij}^* = B_{ij}^* B_{ij} = r • 1` with `r ≥ 0`.
* `Papers.arxiv_2507_08856.localunitary_zero_counterexample`: counterexample on `ℂ²` showing
  that `P_i = c • (M * star M)` fails when `M = 0` (`A = 0`).
* `Papers.arxiv_2507_08856.factorGaugeEquiv`,
  `Papers.arxiv_2507_08856.factorGaugeEquiv_conj_tensorProj`: block-diagonal gauge unitary `W`
  commuting with every `tensorProj p q j`.
* `Papers.arxiv_2507_08856.factorTensorEquiv`,
  `Papers.arxiv_2507_08856.factorTensorEquiv_conj_corner_scalar`,
  `Papers.arxiv_2507_08856.factor_conjStarAlgEquiv_image_eq`,
  `Papers.arxiv_2507_08856.exists_factorTensorEquiv_of_cross_corner_ne_zero`: composite unitary
  equivalence `U = V.trans W` and single-factor Artin-Wedderburn isomorphism
  `U B U^* = B(ℂ^p) ⊗ 1`.

## Source correspondence

* Source file: `AW.tex` (`arXiv:2507.08856`, lines 223–273).
* Tensor-product transport and block factorization (`\textsc{Fifth}` and Eq. (7),
  lines 223–242): `equalRankTensorEquiv`, `equalRankTensorEquiv_conj_proj`,
  `local_unitary_block`.
* Block-diagonal gauge unitary (`\textsc{Sixth}`, lines 244–257): `factorGaugeEquiv`,
  `factorGaugeEquiv_conj_tensorProj`.
* Single-factor identification (`\textsc{Finally}`, lines 259–273): `factorTensorEquiv`,
  `factorTensorEquiv_conj_corner_scalar`, `factor_conjStarAlgEquiv_image_eq`,
  `exists_factorTensorEquiv_of_cross_corner_ne_zero`.

## Formalization notes

* At line 237 of `AW.tex` (`arXiv:2507.08856`), the derivation of
  Eq. (7) writes `\tilde{P}_i = \lambda M M^\dagger` and
  `\tilde{P}_j = \lambda M^\dagger M` for `M = \tilde{P}_i B \tilde{P}_j`, placing the scalar
  on the `M M^\dagger` side. When `B = 0` (`A = 0 ∈ \mathcal{A}`), `M = 0` while
  `\tilde{P}_i ≠ 0`, so no complex scalar `\lambda` satisfies `\tilde{P}_i = \lambda M M^\dagger`
  (see `localunitary_zero_counterexample`). The formalization proves the repaired equation
  `B_{ij} B_{ij}^* = r • 1` and `B_{ij}^* B_{ij} = r • 1` with `0 ≤ r` and `0 < r ↔ B_{ij} ≠ 0`
  in `local_unitary_block`.
* At lines 268–269 of `AW.tex` (`arXiv:2507.08856`), the displayed
  calculation writes `U A U^\dagger` in place of `V A V^\dagger` inside
  `\tilde{P}_1 B \tilde{P}_i (\cdot) \tilde{P}_j B^\dagger \tilde{P}_1`; the formalization
  uses `V.conjStarAlgEquiv A` as required by `W (\tilde{P}_i V A V^\dagger \tilde{P}_j) W^\dagger`.
-/

open scoped TensorProduct InnerProductSpace

@[expose] public section

namespace Papers.arxiv_2507_08856

section TensorBlockInfrastructure

/-- The `i`-th standard basis unit vector `EuclideanSpace.single i (1 : ℂ)` in
`EuclideanSpace ℂ (Fin p)`. -/
noncomputable abbrev ket (p : ℕ) (i : Fin p) : EuclideanSpace ℂ (Fin p) :=
  EuclideanSpace.single i (1 : ℂ)

private lemma ket_norm_eq_one {p : ℕ} (i : Fin p) : ‖ket p i‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 i

private lemma ket_ne_zero {p : ℕ} (i : Fin p) : ket p i ≠ 0 := by
  intro h0
  have hnorm := ket_norm_eq_one i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma inner_ket_left {p : ℕ} (i : Fin p) (x : EuclideanSpace ℂ (Fin p)) :
    ⟪ket p i, x⟫_ℂ = x i := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma inner_ket_ket {p : ℕ} (i j : Fin p) :
    ⟪ket p i, ket p j⟫_ℂ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single) i j

private lemma rankOne_ket_mul_rankOne_ket_self {p : ℕ} (i j k : Fin p) :
    InnerProductSpace.rankOne ℂ (ket p i) (ket p j) *
        InnerProductSpace.rankOne ℂ (ket p j) (ket p k) =
      InnerProductSpace.rankOne ℂ (ket p i) (ket p k) := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, inner_ket_ket]
  simp

private lemma rankOne_ket_mul_rankOne_ket_of_ne {p : ℕ} (i j k l : Fin p) (hjk : j ≠ k) :
    InnerProductSpace.rankOne ℂ (ket p i) (ket p j) *
        InnerProductSpace.rankOne ℂ (ket p k) (ket p l) = 0 := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, inner_ket_ket]
  simp [hjk]

private lemma sum_rankOne_ket_eq_one (p : ℕ) :
    (∑ i : Fin p, InnerProductSpace.rankOne ℂ (ket p i) (ket p i)) = 1 := by
  simpa [ket, ContinuousLinearMap.one_def] using
    (EuclideanSpace.basisFun (Fin p) ℂ).sum_rankOne_eq_id

private lemma rTensor_sum {ι : Type*} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (s : Finset ι) (f : ι → (E →L[ℂ] E)) :
    (∑ x ∈ s, f x).rTensor F = ∑ x ∈ s, (f x).rTensor F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.rTensor_add, ih]

private lemma conjStarAlgEquiv_map_mul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) (x y : E →L[ℂ] E) :
    e.conjStarAlgEquiv (x * y) = e.conjStarAlgEquiv x * e.conjStarAlgEquiv y :=
  map_mul e.conjStarAlgEquiv x y

private lemma conjStarAlgEquiv_map_star {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) (x : E →L[ℂ] E) :
    e.conjStarAlgEquiv (star x) = star (e.conjStarAlgEquiv x) :=
  map_star e.conjStarAlgEquiv x

private lemma conjStarAlgEquiv_map_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) (c : ℂ) (x : E →L[ℂ] E) :
    e.conjStarAlgEquiv (c • x) = c • e.conjStarAlgEquiv x :=
  map_smul e.conjStarAlgEquiv c x

private lemma conjStarAlgEquiv_map_sum {ι E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (e : E ≃ₗᵢ[ℂ] F) (s : Finset ι) (f : ι → (E →L[ℂ] E)) :
    e.conjStarAlgEquiv (∑ x ∈ s, f x) = ∑ x ∈ s, e.conjStarAlgEquiv (f x) :=
  map_sum e.conjStarAlgEquiv f s

/-- The rank-one projector `|i⟩⟨i| ⊗ 1` on
`EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`. -/
noncomputable def tensorProj (p q : ℕ) (i : Fin p) :
    (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
  (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single i (1 : ℂ))).rTensor (EuclideanSpace ℂ (Fin q))

/-- Definitional unfolding of `tensorProj`. -/
theorem tensorProj_def (p q : ℕ) (i : Fin p) :
    tensorProj p q i =
      (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single i (1 : ℂ))).rTensor (EuclideanSpace ℂ (Fin q)) :=
  rfl

/-- Action of `tensorProj p q i` on a pure tensor `x ⊗ₜ[ℂ] y`. -/
@[simp, grind =]
theorem tensorProj_tmul (p q : ℕ) (i : Fin p) (x : EuclideanSpace ℂ (Fin p))
    (y : EuclideanSpace ℂ (Fin q)) :
    tensorProj p q i (x ⊗ₜ[ℂ] y) = x i • (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] y) := by
  rw [tensorProj_def, ContinuousLinearMap.rTensor_tmul, InnerProductSpace.rankOne_apply,
    ← ket, inner_ket_left, TensorProduct.smul_tmul']

private lemma tensorProj_eq_mapL (p q : ℕ) (i : Fin p) :
    tensorProj p q i =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
        (1 : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q)) := by
  rw [tensorProj_def, ContinuousLinearMap.rTensor_eq_mapL, ContinuousLinearMap.one_def]

/-- Each `tensorProj p q i` is a star projection. -/
theorem tensorProj_isStarProjection (p q : ℕ) (i : Fin p) :
    IsStarProjection (tensorProj p q i) := by
  have hi : IsStarProjection (InnerProductSpace.rankOne ℂ (ket p i) (ket p i)) :=
    InnerProductSpace.isStarProjection_rankOne_self (ket_norm_eq_one i)
  refine ⟨?_, ?_⟩
  · change tensorProj p q i * tensorProj p q i = tensorProj p q i
    rw [tensorProj_def, ← ContinuousLinearMap.rTensor_mul, ← ket, hi.isIdempotentElem.eq]
  · change star (tensorProj p q i) = tensorProj p q i
    rw [tensorProj_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor,
      ← ContinuousLinearMap.star_eq_adjoint, ← ket, hi.isSelfAdjoint.star_eq]

/-- Distinct projectors `tensorProj p q i` and `tensorProj p q j` have zero product. -/
theorem tensorProj_mul_eq_zero (p q : ℕ) {i j : Fin p} (hij : i ≠ j) :
    tensorProj p q i * tensorProj p q j = 0 := by
  rw [tensorProj_def, tensorProj_def, ← ContinuousLinearMap.rTensor_mul, ← ket,
    rankOne_ket_mul_rankOne_ket_of_ne i i j j hij, ContinuousLinearMap.rTensor_zero]

/-- The projectors `tensorProj p q i` sum to the identity operator `1`. -/
theorem sum_tensorProj_eq_one (p q : ℕ) :
    ∑ i : Fin p, tensorProj p q i = 1 := by
  have hr : (∑ i : Fin p, tensorProj p q i) =
      (∑ i : Fin p, InnerProductSpace.rankOne ℂ (ket p i) (ket p i)).rTensor
        (EuclideanSpace ℂ (Fin q)) := by
    simp only [tensorProj_def, rTensor_sum, ket]
  rw [hr, sum_rankOne_ket_eq_one, ContinuousLinearMap.rTensor_one]

/-- Isometric embedding `y ↦ EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] y` of `EuclideanSpace ℂ (Fin q)`
into `EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`. -/
noncomputable def ketEmbed (p q : ℕ) (i : Fin p) :
    EuclideanSpace ℂ (Fin q) →ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) where
  toLinearMap :=
    TensorProduct.mk ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin q))
      (EuclideanSpace.single i (1 : ℂ))
  norm_map' y := by
    change ‖EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] y‖ = ‖y‖
    rw [TensorProduct.norm_tmul, ← ket, ket_norm_eq_one i, one_mul]

/-- Pointwise evaluation of `ketEmbed`. -/
@[simp, grind =]
theorem ketEmbed_apply (p q : ℕ) (i : Fin p) (y : EuclideanSpace ℂ (Fin q)) :
    ketEmbed p q i y = EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] y :=
  rfl

/-- Adjoint of `ketEmbed p q i` evaluated on a pure tensor `x ⊗ₜ[ℂ] y`. -/
@[simp, grind =]
theorem adjoint_ketEmbed_tmul (p q : ℕ) (i : Fin p) (x : EuclideanSpace ℂ (Fin p))
    (y : EuclideanSpace ℂ (Fin q)) :
    (ketEmbed p q i).toContinuousLinearMap.adjoint (x ⊗ₜ[ℂ] y) = x i • y := by
  refine ext_inner_left ℂ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    ketEmbed_apply, TensorProduct.inner_tmul, ← ket, inner_ket_left, inner_smul_right]

/-- Composing `ketEmbed p q i` with its adjoint recovers `tensorProj p q i`. -/
theorem ketEmbed_comp_adjoint_eq_tensorProj (p q : ℕ) (i : Fin p) :
    (ketEmbed p q i).toContinuousLinearMap ∘L
        (ketEmbed p q i).toContinuousLinearMap.adjoint =
      tensorProj p q i := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y ↦ ?_)
  change ketEmbed p q i ((ketEmbed p q i).toContinuousLinearMap.adjoint (x ⊗ₜ[ℂ] y)) =
    tensorProj p q i (x ⊗ₜ[ℂ] y)
  rw [adjoint_ketEmbed_tmul, ketEmbed_apply, TensorProduct.tmul_smul, tensorProj_tmul]

/-- The `(i, j)` block extraction `(ketEmbed p q i)† ∘L T ∘L ketEmbed p q j` of an operator `T`
on `EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`. -/
noncomputable def tensorBlock (p q : ℕ) (i j : Fin p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
  (ketEmbed p q i).toContinuousLinearMap.adjoint ∘L T ∘L
    (ketEmbed p q j).toContinuousLinearMap

/-- Definitional unfolding of `tensorBlock`. -/
theorem tensorBlock_def (p q : ℕ) (i j : Fin p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    tensorBlock p q i j T =
      (ketEmbed p q i).toContinuousLinearMap.adjoint ∘L T ∘L
        (ketEmbed p q j).toContinuousLinearMap :=
  rfl

/-- Taking the adjoint (star) swaps the block indices `(i, j)`. -/
theorem tensorBlock_star (p q : ℕ) (i j : Fin p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    star (tensorBlock p q i j T) = tensorBlock p q j i (star T) := by
  simp only [tensorBlock_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Block composition across an intermediate projector `tensorProj p q j`. -/
theorem tensorBlock_mul_tensorProj_mul (p q : ℕ) (i j k : Fin p)
    (S T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    tensorBlock p q i k (S * tensorProj p q j * T) =
      tensorBlock p q i j S * tensorBlock p q j k T := by
  simp only [tensorBlock_def, ← ketEmbed_comp_adjoint_eq_tensorProj,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

/-- The `(i, j)` corner `tensorProj p q i * T * tensorProj p q j` factors as
`|i⟩⟨j| ⊗ tensorBlock`. -/
theorem tensorProj_mul_mul_tensorProj_eq_mapL (p q : ℕ) (i j : Fin p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    tensorProj p q i * T * tensorProj p q j =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j))
        (tensorBlock p q i j T) := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y ↦ ?_)
  change (tensorProj p q i * T * tensorProj p q j) (x ⊗ₜ[ℂ] y) =
    TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j))
      (tensorBlock p q i j T) (x ⊗ₜ[ℂ] y)
  have hL : (tensorProj p q i * T * tensorProj p q j) (x ⊗ₜ[ℂ] y) =
      ketEmbed p q i (tensorBlock p q i j T (x j • y)) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ketEmbed_comp_adjoint_eq_tensorProj p q i,
      ← ketEmbed_comp_adjoint_eq_tensorProj p q j]
    simp only [ContinuousLinearMap.comp_apply, adjoint_ketEmbed_tmul, tensorBlock_def,
      LinearIsometry.coe_toContinuousLinearMap]
  rw [hL, map_smul, ketEmbed_apply, TensorProduct.tmul_smul, TensorProduct.mapL_tmul,
    InnerProductSpace.rankOne_apply, inner_ket_left, TensorProduct.smul_tmul']

/-- `TensorProduct.mapL (rankOne ℂ x₀ y₀)` is injective when `x₀ ≠ 0` and `y₀ ≠ 0`. -/
theorem mapL_rankOne_injective {E F₁ F₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℂ F₂] {x₀ y₀ : E} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) :
    Function.Injective fun B : F₁ →L[ℂ] F₂ ↦
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ x₀ y₀) B := by
  intro B₁ B₂ hB
  have hx_ne : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx₀
  have hy_ne : ⟪y₀, y₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hy₀
  ext y
  refine ext_inner_left ℂ fun w ↦ ?_
  have hval := congrArg (fun L ↦ ⟪x₀ ⊗ₜ[ℂ] w, L (y₀ ⊗ₜ[ℂ] y)⟫_ℂ) hB
  simp only [TensorProduct.mapL_tmul, InnerProductSpace.rankOne_apply, TensorProduct.inner_tmul,
    inner_smul_right, mul_assoc] at hval
  exact mul_left_cancel₀ hx_ne (mul_left_cancel₀ hy_ne hval)

/-- `TensorProduct.mapL (rankOne ℂ x₀ y₀) B = 0 ↔ B = 0` when `x₀ ≠ 0` and `y₀ ≠ 0`. -/
theorem mapL_rankOne_eq_zero_iff {E F₁ F₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℂ F₂] {x₀ y₀ : E} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (B : F₁ →L[ℂ] F₂) :
    TensorProduct.mapL (InnerProductSpace.rankOne ℂ x₀ y₀) B = 0 ↔ B = 0 := by
  have h0 : (0 : (E ⊗[ℂ] F₁) →L[ℂ] (E ⊗[ℂ] F₂)) =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ x₀ y₀) (0 : F₁ →L[ℂ] F₂) := by
    rw [TensorProduct.mapL_zero_right]
  rw [h0]
  exact (mapL_rankOne_injective hx₀ hy₀).eq_iff

private lemma tensorBlock_tensorProj_mul_mul_tensorProj (p q : ℕ) (i j : Fin p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    tensorBlock p q i j (tensorProj p q i * T * tensorProj p q j) = tensorBlock p q i j T := by
  apply mapL_rankOne_injective (ket_ne_zero i) (ket_ne_zero j)
  dsimp only
  rw [← tensorProj_mul_mul_tensorProj_eq_mapL, ← tensorProj_mul_mul_tensorProj_eq_mapL]
  calc tensorProj p q i * (tensorProj p q i * T * tensorProj p q j) * tensorProj p q j
      = (tensorProj p q i * tensorProj p q i) * T * (tensorProj p q j * tensorProj p q j) := by
          simp only [mul_assoc]
    _ = tensorProj p q i * T * tensorProj p q j := by
          rw [(tensorProj_isStarProjection p q i).isIdempotentElem.eq,
            (tensorProj_isStarProjection p q j).isIdempotentElem.eq]

private lemma tensorBlock_mapL_rankOne (p q : ℕ) (i j : Fin p)
    (B : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q)) :
    tensorBlock p q i j (TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)) B) =
      B := by
  apply mapL_rankOne_injective (ket_ne_zero i) (ket_ne_zero j)
  dsimp only
  rw [← tensorProj_mul_mul_tensorProj_eq_mapL, tensorProj_eq_mapL, tensorProj_eq_mapL,
    ← TensorProduct.mapL_mul, ← TensorProduct.mapL_mul,
    rankOne_ket_mul_rankOne_ket_self, rankOne_ket_mul_rankOne_ket_self, one_mul, mul_one]

private lemma tensorBlock_smul_one_eq (p q : ℕ) (i : Fin p) (c : ℂ) :
    tensorBlock p q i i (c • tensorProj p q i) = c • 1 := by
  have h1 : c • tensorProj p q i =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
        (c • (1 : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q))) := by
    rw [tensorProj_eq_mapL, TensorProduct.mapL_smul_right]
  rw [h1, tensorBlock_mapL_rankOne]

end TensorBlockInfrastructure

section EqualRankTensorEquiv

/-- The corner subspaces `VonNeumannAlgebra.cornerSubspace (Q i)` of a maximal orthogonal projector
family form a pairwise orthogonal family. -/
theorem orthogonalFamily_cornerSubspace {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {B : VonNeumannAlgebra K} {p : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q) :
    OrthogonalFamily ℂ (fun i ↦ VonNeumannAlgebra.cornerSubspace (Q i))
      (fun i ↦ (VonNeumannAlgebra.cornerSubspace (Q i)).subtypeₗᵢ) := by
  intro i j hij v w
  change ⟪(v : K), (w : K)⟫_ℂ = 0
  have hv : Q i (v : K) = v := VonNeumannAlgebra.mem_cornerSubspace_iff.mp v.2
  have hw : Q j (w : K) = w := VonNeumannAlgebra.mem_cornerSubspace_iff.mp w.2
  rw [← hv, ← hw, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,
    (hQ.isOrthogonalProjFamily.isStarProjection i).isSelfAdjoint.star_eq,
    ← mul_apply_eq_comp, hQ.isOrthogonalProjFamily.mul_eq_zero hij,
    zero_apply, inner_zero_right]

/-- The corner subspaces `VonNeumannAlgebra.cornerSubspace (Q i)` of a maximal orthogonal projector
family form an internal direct sum decomposition of `K`. -/
theorem isInternal_cornerSubspace {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {B : VonNeumannAlgebra K} {p : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q) :
    DirectSum.IsInternal (fun i ↦ VonNeumannAlgebra.cornerSubspace (Q i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (orthogonalFamily_cornerSubspace hQ).independent ?_
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin p, Q i x := by
    have h1 := DFunLike.congr_fun hQ.sum_eq_one x
    simpa [one_apply_eq_self] using h1.symm
  rw [hx]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
  rw [VonNeumannAlgebra.mem_cornerSubspace_iff, ← mul_apply_eq_comp,
    (hQ.isOrthogonalProjFamily.isStarProjection i).isIdempotentElem.eq]

/-- Linear isometry equivalence
`V : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)`
constructed from a maximal orthogonal projector family `Q` whose corner subspaces all have
dimension `q`. -/
noncomputable def equalRankTensorEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q) :
    K ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
  let bCorner : ∀ i : Fin p, OrthonormalBasis (Fin q) ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) :=
    fun i ↦
      let h := exists_orthonormalBasis ℂ (VonNeumannAlgebra.cornerSubspace (Q i))
      let b₀ := h.choose_spec.choose
      b₀.reindex (Fintype.equivFinOfCardEq
        ((Module.finrank_eq_card_basis b₀.toBasis).symm.trans (hq i)))
  let bK : OrthonormalBasis ((_ : Fin p) × Fin q) ℂ K :=
    (isInternal_cornerSubspace hQ).collectedOrthonormalBasis
      (orthogonalFamily_cornerSubspace hQ) bCorner
  let bTensor : OrthonormalBasis (Fin p × Fin q) ℂ
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
    (EuclideanSpace.basisFun (Fin p) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin q) ℂ)
  bK.equiv bTensor (Equiv.sigmaEquivProd (Fin p) (Fin q))

/-- Conjugation by `equalRankTensorEquiv hQ hq` sends each projector `Q i` to `tensorProj p q i`. -/
theorem equalRankTensorEquiv_conj_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (i : Fin p) :
    (equalRankTensorEquiv hQ hq).conjStarAlgEquiv (Q i) = tensorProj p q i := by
  let bCorner : ∀ k : Fin p, OrthonormalBasis (Fin q) ℂ (VonNeumannAlgebra.cornerSubspace (Q k)) :=
    fun k ↦
      let h := exists_orthonormalBasis ℂ (VonNeumannAlgebra.cornerSubspace (Q k))
      let b₀ := h.choose_spec.choose
      b₀.reindex (Fintype.equivFinOfCardEq
        ((Module.finrank_eq_card_basis b₀.toBasis).symm.trans (hq k)))
  let bK : OrthonormalBasis ((_ : Fin p) × Fin q) ℂ K :=
    (isInternal_cornerSubspace hQ).collectedOrthonormalBasis
      (orthogonalFamily_cornerSubspace hQ) bCorner
  let bTensor : OrthonormalBasis (Fin p × Fin q) ℂ
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
    (EuclideanSpace.basisFun (Fin p) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin q) ℂ)
  let e : ((_ : Fin p) × Fin q) ≃ (Fin p × Fin q) := Equiv.sigmaEquivProd (Fin p) (Fin q)
  have hV : equalRankTensorEquiv hQ hq = bK.equiv bTensor e := rfl
  refine ContinuousLinearMap.coe_injective (bTensor.toBasis.ext fun x ↦ ?_)
  rcases x with ⟨k, l⟩
  change (equalRankTensorEquiv hQ hq).conjStarAlgEquiv (Q i) (bTensor.toBasis (k, l)) =
    tensorProj p q i (bTensor.toBasis (k, l))
  rw [OrthonormalBasis.coe_toBasis]
  have hsymm : (equalRankTensorEquiv hQ hq).symm (bTensor (k, l)) = bK ⟨k, l⟩ := by
    rw [hV, OrthonormalBasis.equiv_symm]
    exact (bTensor.equiv_apply_basis bK e.symm (k, l))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hsymm]
  have hmem : bK ⟨k, l⟩ ∈ VonNeumannAlgebra.cornerSubspace (Q k) :=
    (isInternal_cornerSubspace hQ).collectedOrthonormalBasis_mem
      (orthogonalFamily_cornerSubspace hQ) bCorner ⟨k, l⟩
  have hQk : Q k (bK ⟨k, l⟩) = bK ⟨k, l⟩ := VonNeumannAlgebra.mem_cornerSubspace_iff.mp hmem
  have hbt : bTensor (k, l) =
      EuclideanSpace.single k (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single l (1 : ℂ) := by
    simp [bTensor]
  rw [hbt, tensorProj_tmul]
  by_cases hik : i = k
  · subst hik
    rw [hQk, hV, bK.equiv_apply_basis bTensor e ⟨i, l⟩]
    change bTensor (i, l) = (EuclideanSpace.single i (1 : ℂ) i) •
      (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single l (1 : ℂ))
    rw [hbt]
    simp
  · have hQik : Q i (bK ⟨k, l⟩) = 0 := by
      calc Q i (bK ⟨k, l⟩) = (Q i * Q k) (bK ⟨k, l⟩) := by rw [mul_apply_eq_comp, hQk]
        _ = 0 := by rw [hQ.isOrthogonalProjFamily.mul_eq_zero hik, zero_apply]
    rw [hQik, map_zero, PiLp.single_apply]
    simp [hik]

/-- Repaired local cross-corner block decomposition: for `A ∈ B`, `T := V.conjStarAlgEquiv A`,
and `B_{ij} := tensorBlock p q i j T`, the `(i, j)` corner of `T` equals `|i⟩⟨j| ⊗ B_{ij}` and
`B_{ij} * star B_{ij} = r • 1 = star B_{ij} * B_{ij}` for a scalar `r ≥ 0` with
`0 < r ↔ B_{ij} ≠ 0`. -/
theorem local_unitary_block {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    {A : K →L[ℂ] K} (hA : A ∈ B) (i j : Fin p) :
    let V := equalRankTensorEquiv hQ hq
    let T := V.conjStarAlgEquiv A
    let Bij := tensorBlock p q i j T
    tensorProj p q i * T * tensorProj p q j =
      TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        Bij ∧
      ∃ r : ℝ, 0 ≤ r ∧ Bij * star Bij = (r : ℂ) • 1 ∧ star Bij * Bij = (r : ℂ) • 1 ∧
        (0 < r ↔ Bij ≠ 0) := by
  intro V T Bij
  have hfact : tensorProj p q i * T * tensorProj p q j =
      TensorProduct.mapL
        (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        Bij :=
    tensorProj_mul_mul_tensorProj_eq_mapL p q i j T
  refine ⟨hfact, ?_⟩
  obtain ⟨r, hr_nn, hSM, hMS, hpos_iff⟩ := cross_corner_adjoint_mul_eq_real hQ i j hA
  let M : K →L[ℂ] K := Q i * A * Q j
  have hVQ (k : Fin p) : V.conjStarAlgEquiv (Q k) = tensorProj p q k :=
    equalRankTensorEquiv_conj_proj hQ hq k
  have hVM : V.conjStarAlgEquiv M = tensorProj p q i * T * tensorProj p q j := by
    simp only [M, T, conjStarAlgEquiv_map_mul, hVQ]
  have hVM_mapL : V.conjStarAlgEquiv M =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)) Bij :=
    hVM.trans hfact
  have hstar_mapL : star (V.conjStarAlgEquiv M) =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p i)) (star Bij) := by
    rw [hVM_mapL, ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      InnerProductSpace.adjoint_rankOne]
    rfl
  have hBBs : Bij * star Bij = (r : ℂ) • 1 := by
    apply mapL_rankOne_injective (ket_ne_zero i) (ket_ne_zero i)
    dsimp only
    have hconj := congrArg V.conjStarAlgEquiv hMS
    change V.conjStarAlgEquiv (M * star M) = V.conjStarAlgEquiv ((r : ℂ) • Q i) at hconj
    rw [conjStarAlgEquiv_map_mul, conjStarAlgEquiv_map_star, conjStarAlgEquiv_map_smul,
      hVQ i, hstar_mapL, hVM_mapL, ← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_self,
      tensorProj_eq_mapL, ← TensorProduct.mapL_smul_right] at hconj
    exact hconj
  have hBsB : star Bij * Bij = (r : ℂ) • 1 := by
    apply mapL_rankOne_injective (ket_ne_zero j) (ket_ne_zero j)
    dsimp only
    have hconj := congrArg V.conjStarAlgEquiv hSM
    change V.conjStarAlgEquiv (star M * M) = V.conjStarAlgEquiv ((r : ℂ) • Q j) at hconj
    rw [conjStarAlgEquiv_map_mul, conjStarAlgEquiv_map_star, conjStarAlgEquiv_map_smul,
      hVQ j, hstar_mapL, hVM_mapL, ← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_self,
      tensorProj_eq_mapL, ← TensorProduct.mapL_smul_right] at hconj
    exact hconj
  have hne_iff : M ≠ 0 ↔ Bij ≠ 0 := by
    have hzero : M = 0 ↔ Bij = 0 := by
      calc M = 0 ↔ V.conjStarAlgEquiv M = 0 :=
              (map_eq_zero_iff V.conjStarAlgEquiv (EquivLike.injective V.conjStarAlgEquiv)).symm
        _ ↔ TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)) Bij = 0 := by
              rw [hVM_mapL]
        _ ↔ Bij = 0 := mapL_rankOne_eq_zero_iff (ket_ne_zero i) (ket_ne_zero j) Bij
    exact not_congr hzero
  exact ⟨r, hr_nn, hBBs, hBsB, hpos_iff.trans hne_iff⟩

end EqualRankTensorEquiv

section SourceErrataCounterexample

/-- Counterexample on `ℂ²` showing that for `A = ⊤`, `P = ![|e₀⟩⟨e₀|, |e₁⟩⟨e₁|]`, and `T = 0`
(`= V.conjStarAlgEquiv 0` with `0 ∈ A`), the cross-corner
`M = tensorProj 2 1 0 * T * tensorProj 2 1 1` vanishes and no scalar `c : ℂ` can satisfy
`tensorProj 2 1 0 = c • (M * star M)` and `tensorProj 2 1 1 = c • (star M * M)`. -/
theorem localunitary_zero_counterexample :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let A : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ![InnerProductSpace.rankOne ℂ e₀ e₀, InnerProductSpace.rankOne ℂ e₁ e₁]
    IsMaximalOrthogonalProjFamily A P ∧
      (∀ i j : Fin 2, ∃ X ∈ A, P i * X * P j ≠ 0) ∧
      (∀ i : Fin 2, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (P i)) = 1) ∧
      ∀ (hP : IsMaximalOrthogonalProjFamily A P)
        (hq : ∀ i : Fin 2, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (P i)) = 1),
        let V := equalRankTensorEquiv hP hq
        let T := V.conjStarAlgEquiv 0
        let M := tensorProj 2 1 0 * T * tensorProj 2 1 1
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∈ A ∧
          M = 0 ∧
          ¬ ∃ c : ℂ,
            tensorProj 2 1 0 = c • (M * star M) ∧
            tensorProj 2 1 1 = c • (star M * M) := by
  intro e₀ e₁ A P
  obtain ⟨hP_max, hcross, _, _⟩ := sympropto_swapped_counterexample
  have hfin : ∀ i : Fin 2, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (P i)) = 1 := by
    intro i
    let v : EuclideanSpace ℂ (Fin 2) := ket 2 i
    have hv_norm : ‖v‖ = 1 := ket_norm_eq_one i
    have hv_ne : v ≠ 0 := ket_ne_zero i
    have hPi : P i = InnerProductSpace.rankOne ℂ v v := by
      fin_cases i <;> rfl
    have hsub : VonNeumannAlgebra.cornerSubspace (P i) = Submodule.span ℂ {v} := by
      ext x
      rw [VonNeumannAlgebra.mem_cornerSubspace_iff, hPi, InnerProductSpace.rankOne_apply,
        Submodule.mem_span_singleton]
      refine ⟨fun hx ↦ ⟨⟪v, x⟫_ℂ, hx⟩, ?_⟩
      rintro ⟨c, rfl⟩
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    rw [hsub, finrank_span_singleton hv_ne]
  refine ⟨hP_max, hcross, hfin, fun hP hq ↦ ?_⟩
  intro V T M
  have hT0 : T = 0 := map_zero V.conjStarAlgEquiv
  have hM0 : M = 0 := by
    simp only [M, hT0, mul_zero, zero_mul]
  refine ⟨zero_mem A, hM0, ?_⟩
  rintro ⟨c, hc0, _⟩
  rw [hM0, star_zero, mul_zero, smul_zero] at hc0
  have hval := congrArg
    (fun L : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 1)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 1)) ↦
      L (ket 2 0 ⊗ₜ[ℂ] ket 1 0)) hc0
  rw [tensorProj_tmul, zero_apply] at hval
  have h1 : (ket 2 0 0) = (1 : ℂ) := by
    simp [ket]
  rw [h1, one_smul] at hval
  have hnorm : ‖ket 2 0 ⊗ₜ[ℂ] ket 1 0‖ = 1 := by
    rw [TensorProduct.norm_tmul, ket_norm_eq_one 0, ket_norm_eq_one 0, mul_one]
  rw [hval, norm_zero] at hnorm
  exact zero_ne_one hnorm

end SourceErrataCounterexample

section GaugeAndFactorEquiv

/-- Existence of a rescaled element `A ∈ B` whose `(0, i)` tensor block is unitary. -/
theorem exists_unitary_corner_mem {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (i : Fin p) :
    ∃ A ∈ B,
      let Bij := tensorBlock p q ⟨0, hp⟩ i ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv A)
      Bij * star Bij = 1 ∧ star Bij * Bij = 1 := by
  let i₀ : Fin p := ⟨0, hp⟩
  let V := equalRankTensorEquiv hQ hq
  obtain ⟨A₀, hA₀, hne⟩ := hneq i₀ i
  obtain ⟨hblock, r, _, hBBs, hBsB, hpos_iff⟩ := local_unitary_block hQ hq hA₀ i₀ i
  have hne_conj : tensorProj p q i₀ * V.conjStarAlgEquiv A₀ * tensorProj p q i ≠ 0 := by
    intro h0
    apply hne
    apply (EquivLike.injective V.conjStarAlgEquiv)
    rw [conjStarAlgEquiv_map_mul, conjStarAlgEquiv_map_mul, map_zero,
      equalRankTensorEquiv_conj_proj hQ hq, equalRankTensorEquiv_conj_proj hQ hq]
    exact h0
  have hBij0_ne : tensorBlock p q i₀ i (V.conjStarAlgEquiv A₀) ≠ 0 := by
    intro h0
    apply hne_conj
    rw [hblock]
    exact (mapL_rankOne_eq_zero_iff (ket_ne_zero i₀) (ket_ne_zero i) _).mpr h0
  have hr_pos : 0 < r := hpos_iff.mpr hBij0_ne
  let c : ℝ := (Real.sqrt r)⁻¹
  let A : K →L[ℂ] K := (c : ℂ) • A₀
  have hA_mem : A ∈ B := SMulMemClass.smul_mem (c : ℂ) hA₀
  have hc_sq : c * c * r = 1 := by
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    calc c * c * r = (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
          rw [hsq]
      _ = ((Real.sqrt r)⁻¹ * Real.sqrt r) * ((Real.sqrt r)⁻¹ * Real.sqrt r) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
  have hBij : tensorBlock p q i₀ i (V.conjStarAlgEquiv A) =
      (c : ℂ) • tensorBlock p q i₀ i (V.conjStarAlgEquiv A₀) := by
    simp only [A, conjStarAlgEquiv_map_smul, tensorBlock_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
  have hstar_c : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  refine ⟨A, hA_mem, ?_, ?_⟩
  · change tensorBlock p q i₀ i (V.conjStarAlgEquiv A) *
        star (tensorBlock p q i₀ i (V.conjStarAlgEquiv A)) = 1
    rw [hBij, star_smul, hstar_c, smul_mul_smul_comm, hBBs, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hc_sq, Complex.ofReal_one, one_smul]
  · change star (tensorBlock p q i₀ i (V.conjStarAlgEquiv A)) *
        tensorBlock p q i₀ i (V.conjStarAlgEquiv A) = 1
    rw [hBij, star_smul, hstar_c, smul_mul_smul_comm, hBsB, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hc_sq, Complex.ofReal_one, one_smul]

/-- Gauge operator `∑ i, Q 0 * A^{(i)} * Q i` in `B` whose `(0, i)` tensor blocks are unitary. -/
noncomputable def gaugeSumElem {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    K →L[ℂ] K :=
  ∑ i : Fin p, Q ⟨0, hp⟩ * (exists_unitary_corner_mem hQ hq hneq hp i).choose * Q i

/-- Definitional unfolding of `gaugeSumElem`. -/
theorem gaugeSumElem_def {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    gaugeSumElem hQ hq hneq hp =
      ∑ i : Fin p, Q ⟨0, hp⟩ * (exists_unitary_corner_mem hQ hq hneq hp i).choose * Q i :=
  rfl

/-- Membership of `gaugeSumElem` in `B`. -/
theorem gaugeSumElem_mem {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    gaugeSumElem hQ hq hneq hp ∈ B :=
  sum_mem fun i _ ↦
    mul_mem (mul_mem (hQ.isOrthogonalProjFamily.mem ⟨0, hp⟩)
      (exists_unitary_corner_mem hQ hq hneq hp i).choose_spec.1)
      (hQ.isOrthogonalProjFamily.mem i)

private lemma tensorBlock_gaugeSumElem_unitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (j : Fin p) :
    let V := equalRankTensorEquiv hQ hq
    let Bj := tensorBlock p q ⟨0, hp⟩ j (V.conjStarAlgEquiv (gaugeSumElem hQ hq hneq hp))
    Bj * star Bj = 1 ∧ star Bj * Bj = 1 := by
  intro V
  let i₀ : Fin p := ⟨0, hp⟩
  let A_ch : Fin p → (K →L[ℂ] K) := fun i ↦ (exists_unitary_corner_mem hQ hq hneq hp i).choose
  have hQ_corner : Q i₀ * gaugeSumElem hQ hq hneq hp * Q j = Q i₀ * A_ch j * Q j := by
    rw [gaugeSumElem, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single j]
    · change Q i₀ * (Q i₀ * A_ch j * Q j) * Q j = Q i₀ * A_ch j * Q j
      calc Q i₀ * (Q i₀ * A_ch j * Q j) * Q j
          = (Q i₀ * Q i₀) * A_ch j * (Q j * Q j) := by simp only [mul_assoc]
        _ = Q i₀ * A_ch j * Q j := by
            rw [(hQ.isOrthogonalProjFamily.isStarProjection i₀).isIdempotentElem.eq,
              (hQ.isOrthogonalProjFamily.isStarProjection j).isIdempotentElem.eq]
    · intro i _ hij
      change Q i₀ * (Q i₀ * A_ch i * Q i) * Q j = 0
      calc Q i₀ * (Q i₀ * A_ch i * Q i) * Q j
          = Q i₀ * (Q i₀ * A_ch i) * (Q i * Q j) := by simp only [mul_assoc]
        _ = 0 := by rw [hQ.isOrthogonalProjFamily.mul_eq_zero hij, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hB_eq : tensorBlock p q i₀ j (V.conjStarAlgEquiv (gaugeSumElem hQ hq hneq hp)) =
      tensorBlock p q i₀ j (V.conjStarAlgEquiv (A_ch j)) := by
    have hVQ (k : Fin p) : V.conjStarAlgEquiv (Q k) = tensorProj p q k :=
      equalRankTensorEquiv_conj_proj hQ hq k
    have hV_corner := congrArg V.conjStarAlgEquiv hQ_corner
    change V.conjStarAlgEquiv (Q i₀ * gaugeSumElem hQ hq hneq hp * Q j) =
      V.conjStarAlgEquiv (Q i₀ * A_ch j * Q j) at hV_corner
    simp only [conjStarAlgEquiv_map_mul, hVQ] at hV_corner
    rw [← tensorBlock_tensorProj_mul_mul_tensorProj p q i₀ j, hV_corner,
      tensorBlock_tensorProj_mul_mul_tensorProj]
  rw [hB_eq]
  exact (exists_unitary_corner_mem hQ hq hneq hp j).choose_spec.2

/-- Underlying operator `∑ i, |i⟩⟨i| ⊗ B_{0, i}` of the gauge-aligning unitary
`factorGaugeEquiv`. -/
noncomputable def gaugeUnitaryOp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
  ∑ i : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
    (tensorBlock p q ⟨0, hp⟩ i ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv
      (gaugeSumElem hQ hq hneq hp)))

/-- Definitional unfolding of `gaugeUnitaryOp`. -/
theorem gaugeUnitaryOp_def {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    gaugeUnitaryOp hQ hq hneq hp =
      ∑ i : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
        (tensorBlock p q ⟨0, hp⟩ i ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv
          (gaugeSumElem hQ hq hneq hp))) :=
  rfl

/-- `gaugeUnitaryOp` belongs to the unitary group of `B(ℂ^p ⊗ ℂ^q)`. -/
theorem gaugeUnitaryOp_mem_unitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    gaugeUnitaryOp hQ hq hneq hp ∈
      unitary ((EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
        (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) := by
  let V := equalRankTensorEquiv hQ hq
  let Bg := V.conjStarAlgEquiv (gaugeSumElem hQ hq hneq hp)
  let Bunit : Fin p → (EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q)) :=
    fun i ↦ tensorBlock p q ⟨0, hp⟩ i Bg
  have hstar : star (gaugeUnitaryOp hQ hq hneq hp) =
      ∑ i : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
        (star (Bunit i)) := by
    rw [gaugeUnitaryOp, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      InnerProductSpace.adjoint_rankOne]
    rfl
  rw [Unitary.mem_iff]
  constructor
  · rw [hstar, gaugeUnitaryOp, Finset.sum_mul]
    calc ∑ j : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
            (star (Bunit j)) *
          ∑ i : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
            (Bunit i)
        = ∑ j : Fin p, ∑ i : Fin p,
            TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (ket p j) (ket p j) *
                InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
              (star (Bunit j) * Bunit i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← TensorProduct.mapL_mul]
      _ = ∑ j : Fin p, tensorProj p q j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · rw [rankOne_ket_mul_rankOne_ket_self,
              (tensorBlock_gaugeSumElem_unitary hQ hq hneq hp j).2, tensorProj_eq_mapL]
          · intro i _ hij
            rw [rankOne_ket_mul_rankOne_ket_of_ne j j i i hij.symm, TensorProduct.mapL_zero_left]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = 1 := sum_tensorProj_eq_one p q
  · rw [hstar, gaugeUnitaryOp, Finset.sum_mul]
    calc ∑ i : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
            (Bunit i) *
          ∑ j : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
            (star (Bunit j))
        = ∑ i : Fin p, ∑ j : Fin p,
            TensorProduct.mapL
              (InnerProductSpace.rankOne ℂ (ket p i) (ket p i) *
                InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
              (Bunit i * star (Bunit j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← TensorProduct.mapL_mul]
      _ = ∑ i : Fin p, tensorProj p q i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [rankOne_ket_mul_rankOne_ket_self,
              (tensorBlock_gaugeSumElem_unitary hQ hq hneq hp i).1, tensorProj_eq_mapL]
          · intro j _ hji
            rw [rankOne_ket_mul_rankOne_ket_of_ne i i j j hji.symm, TensorProduct.mapL_zero_left]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
      _ = 1 := sum_tensorProj_eq_one p q

/-- Gauge-aligning unitary equivalence `W` on
`EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)` defined as `∑ i, |i⟩⟨i| ⊗ B_{0, i}`. -/
noncomputable def factorGaugeEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
  Unitary.linearIsometryEquiv
    ⟨gaugeUnitaryOp hQ hq hneq hp, gaugeUnitaryOp_mem_unitary hQ hq hneq hp⟩

private lemma factorGaugeEquiv_conj_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p)
    (T : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
      (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))) :
    (factorGaugeEquiv hQ hq hneq hp).conjStarAlgEquiv T =
      gaugeUnitaryOp hQ hq hneq hp * T * star (gaugeUnitaryOp hQ hq hneq hp) := by
  have h1 : ((factorGaugeEquiv hQ hq hneq hp : _ ≃ₗᵢ[ℂ] _) : _ →L[ℂ] _) =
      gaugeUnitaryOp hQ hq hneq hp := rfl
  have h2 : ((factorGaugeEquiv hQ hq hneq hp).symm : _ →L[ℂ] _) =
      star (gaugeUnitaryOp hQ hq hneq hp) := by
    rw [← LinearIsometryEquiv.star_eq_symm, h1]
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, h1, h2, mul_assoc]

private lemma gaugeUnitaryOp_mul_tensorProj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (j : Fin p) :
    gaugeUnitaryOp hQ hq hneq hp * tensorProj p q j =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
        (tensorBlock p q ⟨0, hp⟩ j ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv
          (gaugeSumElem hQ hq hneq hp))) := by
  rw [gaugeUnitaryOp, Finset.sum_mul, tensorProj_eq_mapL]
  rw [Finset.sum_eq_single j]
  · rw [← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_self, mul_one]
  · intro i _ hij
    rw [← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_of_ne i i j j hij,
      TensorProduct.mapL_zero_left]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma tensorProj_mul_gaugeUnitaryOp_star {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (j : Fin p) :
    tensorProj p q j * star (gaugeUnitaryOp hQ hq hneq hp) =
      TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
        (star (tensorBlock p q ⟨0, hp⟩ j ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv
          (gaugeSumElem hQ hq hneq hp)))) := by
  have hstar : tensorProj p q j * star (gaugeUnitaryOp hQ hq hneq hp) =
      star (gaugeUnitaryOp hQ hq hneq hp * tensorProj p q j) := by
    rw [star_mul, (tensorProj_isStarProjection p q j).isSelfAdjoint.star_eq]
  rw [hstar, gaugeUnitaryOp_mul_tensorProj hQ hq hneq hp j,
    ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
    InnerProductSpace.adjoint_rankOne]
  rfl

/-- Conjugation by `factorGaugeEquiv` fixes every projector `tensorProj p q j`. -/
theorem factorGaugeEquiv_conj_tensorProj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (j : Fin p) :
    (factorGaugeEquiv hQ hq hneq hp).conjStarAlgEquiv (tensorProj p q j) = tensorProj p q j := by
  rw [factorGaugeEquiv_conj_eq, gaugeUnitaryOp_mul_tensorProj hQ hq hneq hp j,
    show star (gaugeUnitaryOp hQ hq hneq hp) =
      (∑ l : Fin p, TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p l) (ket p l))
        (star (tensorBlock p q ⟨0, hp⟩ l ((equalRankTensorEquiv hQ hq).conjStarAlgEquiv
          (gaugeSumElem hQ hq hneq hp))))) by
      rw [gaugeUnitaryOp, star_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
        InnerProductSpace.adjoint_rankOne]
      rfl,
    Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_self,
      (tensorBlock_gaugeSumElem_unitary hQ hq hneq hp j).1, tensorProj_eq_mapL]
  · intro l _ hlj
    rw [← TensorProduct.mapL_mul, rankOne_ket_mul_rankOne_ket_of_ne j j l l hlj.symm,
      TensorProduct.mapL_zero_left]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Composite linear isometry equivalence `U = V.trans W` mapping `K` onto
`EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)` and bringing `B` into `B(ℂ^p) ⊗ 1`. -/
noncomputable def factorTensorEquiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    K ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) :=
  (equalRankTensorEquiv hQ hq).trans (factorGaugeEquiv hQ hq hneq hp)

/-- Definitional unfolding of `factorTensorEquiv`. -/
theorem factorTensorEquiv_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    factorTensorEquiv hQ hq hneq hp =
      (equalRankTensorEquiv hQ hq).trans (factorGaugeEquiv hQ hq hneq hp) :=
  rfl

/-- Conjugation by `factorTensorEquiv` maps each `Q i` to `tensorProj p q i`. -/
theorem factorTensorEquiv_conj_proj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] {B : VonNeumannAlgebra K} {p q : ℕ}
    {Q : Fin p → (K →L[ℂ] K)} (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) (i : Fin p) :
    (factorTensorEquiv hQ hq hneq hp).conjStarAlgEquiv (Q i) = tensorProj p q i := by
  rw [factorTensorEquiv_def, LinearIsometryEquiv.conjStarAlgEquiv_trans,
    StarAlgEquiv.trans_apply, equalRankTensorEquiv_conj_proj hQ hq i,
    factorGaugeEquiv_conj_tensorProj hQ hq hneq hp i]

/-- Every `(i, j)` corner of `(factorTensorEquiv hQ hq hneq hp).conjStarAlgEquiv A` for `A ∈ B` is
a scalar multiple of `|i⟩⟨j| ⊗ 1`. -/
theorem factorTensorEquiv_conj_corner_scalar {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p)
    {A : K →L[ℂ] K} (hA : A ∈ B) (i j : Fin p) :
    ∃ c : ℂ,
      tensorProj p q i * (factorTensorEquiv hQ hq hneq hp).conjStarAlgEquiv A * tensorProj p q j =
        c • (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)).rTensor (EuclideanSpace ℂ (Fin q)) := by
  let i₀ : Fin p := ⟨0, hp⟩
  let V := equalRankTensorEquiv hQ hq
  let W := factorGaugeEquiv hQ hq hneq hp
  let A_g := gaugeSumElem hQ hq hneq hp
  let B_g := V.conjStarAlgEquiv A_g
  let T_V := V.conjStarAlgEquiv A
  have hX_mem : A_g * Q i * A * Q j * star A_g ∈ B :=
    mul_mem (mul_mem (mul_mem (mul_mem (gaugeSumElem_mem hQ hq hneq hp)
      (hQ.isOrthogonalProjFamily.mem i)) hA) (hQ.isOrthogonalProjFamily.mem j))
      (star_mem (gaugeSumElem_mem hQ hq hneq hp))
  obtain ⟨c, hc⟩ := hQ.corner_eq_scalars i₀ hX_mem
  have hc_conj :
      tensorProj p q i₀ * B_g * tensorProj p q i * T_V * tensorProj p q j * star B_g *
          tensorProj p q i₀ =
        c • tensorProj p q i₀ := by
    have hV_c := congrArg V.conjStarAlgEquiv hc
    change V.conjStarAlgEquiv (Q i₀ * (A_g * Q i * A * Q j * star A_g) * Q i₀) =
      V.conjStarAlgEquiv (c • Q i₀) at hV_c
    simp only [conjStarAlgEquiv_map_mul, conjStarAlgEquiv_map_star, conjStarAlgEquiv_map_smul,
      mul_assoc] at hV_c
    have hVQ (k : Fin p) : V.conjStarAlgEquiv (Q k) = tensorProj p q k :=
      equalRankTensorEquiv_conj_proj hQ hq k
    rw [hVQ i₀, hVQ i, hVQ j] at hV_c
    simpa only [mul_assoc] using hV_c
  have hblock_c :
      tensorBlock p q i₀ i B_g * tensorBlock p q i j T_V * star (tensorBlock p q i₀ j B_g) =
        c • 1 := by
    rw [tensorBlock_star, ← tensorBlock_mul_tensorProj_mul, ← tensorBlock_mul_tensorProj_mul]
    have hassoc : (B_g * tensorProj p q i * T_V) * tensorProj p q j * star B_g =
        B_g * tensorProj p q i * T_V * tensorProj p q j * star B_g := by
      simp only [mul_assoc]
    rw [hassoc, ← tensorBlock_tensorProj_mul_mul_tensorProj p q i₀ i₀]
    have hmid : tensorProj p q i₀ * (B_g * tensorProj p q i * T_V * tensorProj p q j * star B_g) *
          tensorProj p q i₀ =
        tensorProj p q i₀ * B_g * tensorProj p q i * T_V * tensorProj p q j * star B_g *
          tensorProj p q i₀ := by
      simp only [mul_assoc]
    rw [hmid, hc_conj, tensorBlock_smul_one_eq]
  have hPi : tensorProj p q i * tensorProj p q i = tensorProj p q i :=
    (tensorProj_isStarProjection p q i).isIdempotentElem.eq
  have hPj : tensorProj p q j * tensorProj p q j = tensorProj p q j :=
    (tensorProj_isStarProjection p q j).isIdempotentElem.eq
  refine ⟨c, ?_⟩
  calc tensorProj p q i * (factorTensorEquiv hQ hq hneq hp).conjStarAlgEquiv A * tensorProj p q j
      = W.conjStarAlgEquiv (tensorProj p q i) * W.conjStarAlgEquiv T_V *
          W.conjStarAlgEquiv (tensorProj p q j) := by
        rw [factorTensorEquiv_def, LinearIsometryEquiv.conjStarAlgEquiv_trans,
          StarAlgEquiv.trans_apply, factorGaugeEquiv_conj_tensorProj hQ hq hneq hp i,
          factorGaugeEquiv_conj_tensorProj hQ hq hneq hp j]
    _ = W.conjStarAlgEquiv (tensorProj p q i * T_V * tensorProj p q j) := by
        rw [← conjStarAlgEquiv_map_mul, ← conjStarAlgEquiv_map_mul]
    _ = (gaugeUnitaryOp hQ hq hneq hp * tensorProj p q i) * T_V *
          (tensorProj p q j * star (gaugeUnitaryOp hQ hq hneq hp)) := by
        rw [factorGaugeEquiv_conj_eq]
        simp only [mul_assoc]
    _ = (gaugeUnitaryOp hQ hq hneq hp * tensorProj p q i) *
          (tensorProj p q i * T_V * tensorProj p q j) *
          (tensorProj p q j * star (gaugeUnitaryOp hQ hq hneq hp)) := by
        calc (gaugeUnitaryOp hQ hq hneq hp * tensorProj p q i) * T_V *
              (tensorProj p q j * star (gaugeUnitaryOp hQ hq hneq hp))
            = (gaugeUnitaryOp hQ hq hneq hp * (tensorProj p q i * tensorProj p q i)) * T_V *
                ((tensorProj p q j * tensorProj p q j) *
                  star (gaugeUnitaryOp hQ hq hneq hp)) := by
              rw [hPi, hPj]
          _ = _ := by simp only [mul_assoc]
    _ = TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p i))
            (tensorBlock p q i₀ i B_g) *
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j))
            (tensorBlock p q i j T_V) *
          TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p j) (ket p j))
            (star (tensorBlock p q i₀ j B_g)) := by
        rw [gaugeUnitaryOp_mul_tensorProj hQ hq hneq hp i,
          tensorProj_mul_gaugeUnitaryOp_star hQ hq hneq hp j,
          tensorProj_mul_mul_tensorProj_eq_mapL]
    _ = TensorProduct.mapL (InnerProductSpace.rankOne ℂ (ket p i) (ket p j))
          (tensorBlock p q i₀ i B_g * tensorBlock p q i j T_V *
            star (tensorBlock p q i₀ j B_g)) := by
        rw [← TensorProduct.mapL_mul, ← TensorProduct.mapL_mul,
          rankOne_ket_mul_rankOne_ket_self, rankOne_ket_mul_rankOne_ket_self]
    _ = c • (InnerProductSpace.rankOne ℂ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)).rTensor (EuclideanSpace ℂ (Fin q)) := by
        rw [hblock_c, TensorProduct.mapL_smul_right, ContinuousLinearMap.rTensor_eq_mapL,
          ContinuousLinearMap.one_def]

/-- Single-factor Artin-Wedderburn theorem: under the nonvanishing cross-corner condition,
conjugation by `factorTensorEquiv hQ hq hneq hp` carries `B` onto `{X ⊗ 1 | X ∈ B(ℂ^p)}`. -/
theorem factor_conjStarAlgEquiv_image_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p q : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hq : ∀ i : Fin p, Module.finrank ℂ (VonNeumannAlgebra.cornerSubspace (Q i)) = q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    {T | ∃ A ∈ B, T = (factorTensorEquiv hQ hq hneq hp).conjStarAlgEquiv A} =
      {T | ∃ X : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p),
        T = X.rTensor (EuclideanSpace ℂ (Fin q))} := by
  let U := factorTensorEquiv hQ hq hneq hp
  ext T
  constructor
  · rintro ⟨A, hA, rfl⟩
    choose c hc using fun i j : Fin p ↦ factorTensorEquiv_conj_corner_scalar hQ hq hneq hp hA i j
    refine ⟨∑ i : Fin p, ∑ j : Fin p,
        c i j • InnerProductSpace.rankOne ℂ (ket p i) (ket p j), ?_⟩
    rw [rTensor_sum]
    simp_rw [rTensor_sum, ContinuousLinearMap.rTensor_smul]
    calc U.conjStarAlgEquiv A
        = (∑ i : Fin p, tensorProj p q i) * U.conjStarAlgEquiv A *
            (∑ j : Fin p, tensorProj p q j) := by
          rw [sum_tensorProj_eq_one, one_mul, mul_one]
      _ = ∑ i : Fin p, ∑ j : Fin p, tensorProj p q i * U.conjStarAlgEquiv A * tensorProj p q j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin p,
            c i j • (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)).rTensor
              (EuclideanSpace ℂ (Fin q)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hc i j
  · rintro ⟨X, rfl⟩
    have hunit : ∀ i j : Fin p, ∃ E ∈ B,
        U.conjStarAlgEquiv E =
          (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)).rTensor
            (EuclideanSpace ℂ (Fin q)) := by
      intro i j
      obtain ⟨A₀, hA₀, hne⟩ := hneq i j
      let E₀ : K →L[ℂ] K := Q i * A₀ * Q j
      have hE₀_mem : E₀ ∈ B :=
        mul_mem (mul_mem (hQ.isOrthogonalProjFamily.mem i) hA₀) (hQ.isOrthogonalProjFamily.mem j)
      obtain ⟨c, hc⟩ := factorTensorEquiv_conj_corner_scalar hQ hq hneq hp hA₀ i j
      have hUE₀ : U.conjStarAlgEquiv E₀ =
          c • (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)).rTensor
            (EuclideanSpace ℂ (Fin q)) := by
        simpa only [E₀, U, conjStarAlgEquiv_map_mul, factorTensorEquiv_conj_proj hQ hq hneq hp]
          using hc
      have hUE₀_ne : U.conjStarAlgEquiv E₀ ≠ 0 := by
        intro h0
        exact hne
          ((map_eq_zero_iff U.conjStarAlgEquiv (EquivLike.injective U.conjStarAlgEquiv)).mp h0)
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hUE₀
        exact hUE₀_ne hUE₀
      refine ⟨c⁻¹ • E₀, SMulMemClass.smul_mem c⁻¹ hE₀_mem, ?_⟩
      rw [conjStarAlgEquiv_map_smul, hUE₀, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    choose E hE_mem hUE using hunit
    let A : K →L[ℂ] K := ∑ i : Fin p, ∑ j : Fin p, ⟪ket p i, X (ket p j)⟫_ℂ • E i j
    have hA_mem : A ∈ B :=
      sum_mem fun i _ ↦ sum_mem fun j _ ↦ SMulMemClass.smul_mem _ (hE_mem i j)
    have hX_expand : X = ∑ i : Fin p, ∑ j : Fin p,
        ⟪ket p i, X (ket p j)⟫_ℂ • InnerProductSpace.rankOne ℂ (ket p i) (ket p j) := by
      calc X = (∑ i : Fin p, InnerProductSpace.rankOne ℂ (ket p i) (ket p i)) * X *
                (∑ j : Fin p, InnerProductSpace.rankOne ℂ (ket p j) (ket p j)) := by
              rw [sum_rankOne_ket_eq_one, one_mul, mul_one]
        _ = ∑ i : Fin p, ∑ j : Fin p,
              InnerProductSpace.rankOne ℂ (ket p i) (ket p i) * X *
                InnerProductSpace.rankOne ℂ (ket p j) (ket p j) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ i : Fin p, ∑ j : Fin p,
              ⟪ket p i, X (ket p j)⟫_ℂ • InnerProductSpace.rankOne ℂ (ket p i) (ket p j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              refine ContinuousLinearMap.ext fun v ↦ ?_
              simp only [mul_apply_eq_comp, smul_apply,
                InnerProductSpace.rankOne_apply, map_smul, smul_smul]
              rw [mul_comm]
    refine ⟨A, hA_mem, ?_⟩
    conv_lhs => rw [hX_expand]
    rw [rTensor_sum]
    simp_rw [rTensor_sum, ContinuousLinearMap.rTensor_smul]
    have hUA : U.conjStarAlgEquiv A =
        ∑ i : Fin p, ∑ j : Fin p,
          ⟪ket p i, X (ket p j)⟫_ℂ • (InnerProductSpace.rankOne ℂ (ket p i) (ket p j)).rTensor
            (EuclideanSpace ℂ (Fin q)) := by
      simp only [A, conjStarAlgEquiv_map_sum, conjStarAlgEquiv_map_smul, hUE]
    exact hUA.symm

/-- Existence of a positive multiplicity `q` and unitary equivalence `U : K ≃ₗᵢ[ℂ] ℂ^p ⊗ ℂ^q`
identifying `B` with `{X ⊗ 1 | X ∈ B(ℂ^p)}` whenever `Q` is a nonempty maximal orthogonal
projector family with all cross-corners nonzero. -/
theorem exists_factorTensorEquiv_of_cross_corner_ne_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    {B : VonNeumannAlgebra K} {p : ℕ} {Q : Fin p → (K →L[ℂ] K)}
    (hQ : IsMaximalOrthogonalProjFamily B Q)
    (hneq : ∀ i j : Fin p, ∃ A ∈ B, Q i * A * Q j ≠ 0) (hp : 0 < p) :
    ∃ (q : ℕ), 0 < q ∧
      ∃ U : K ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)),
        {T | ∃ A ∈ B, T = U.conjStarAlgEquiv A} =
          {T | ∃ X : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p),
            T = X.rTensor (EuclideanSpace ℂ (Fin q))} := by
  obtain ⟨q, hq_pos, hq⟩ := exists_equal_finrank_corners hQ hneq hp
  exact ⟨q, hq_pos, factorTensorEquiv hQ hq hneq hp,
    factor_conjStarAlgEquiv_image_eq hQ hq hneq hp⟩

end GaugeAndFactorEquiv

end Papers.arxiv_2507_08856
