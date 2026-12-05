module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Rob H. Bisseling, Sven-Bodo
   Scholz, "Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms",
   arXiv:2510.00979, https://arxiv.org/abs/2510.00979. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
public import Papers.arxiv_2510_00979.LinearBSP

/-!
# Tensor Product of Linear Bulk Synchronous Parallel Algorithms

This module formalizes the tensor-product construction for linear Bulk Synchronous Parallel (BSP)
algorithms in Lean with standard axioms, proving that linear BSP algorithms sharing a superstep
schedule combine factorwise into a higher-dimensional linear BSP algorithm for the indexed tensor
product of their global linear maps:

1. **Distributivity of Indexed Tensor Products over Direct Sums and Naturality**: Establishes
   naturality of `PiTensorProduct.ofDirectSumEquiv` with respect to processor-indexed families of
   linear maps (`ofDirectSumEquiv_naturality`) and constructs the local-free-module isomorphism
   `tensorDirectSumFreeEquiv` between `⨂[R] l, ⨁ s_l, (Iloc l s_l →₀ R)` and
   `⨁ s, (((l : ι) → Iloc l (s l)) →₀ R)` with no `DecidableEq` hypotheses.
2. **Tensor Product of Data Distributions**: Constructs the index-reassociation equivalence
   `piSigmaEquiv`, defines `Distribution.piTensor`, proves commutativity of all squares and the
   outer rectangle of the tensor-distribution diagram, and specializes to the `d`-dimensional
   cyclic distribution `rankDCyclicDistribution`.
3. **Tensor Product of Computation Supersteps**: Defines `ComputationSuperstep.piTensor` by local
   application of indexed tensor products across `freePiTensorEquiv`, proving functoriality,
   compatibility with finite-array maps `ComputationSuperstep.ofArrayMaps`, and commutativity with
   `tensorDirectSumFreeEquiv`.
4. **Tensor Product of Communication Supersteps**: Defines `CommunicationSuperstep.piTensor` by
   conjugating factorwise permutations along `piSigmaEquiv`, proving the coordinate routing formula,
   the local transfer laws for arrays and free modules, and both the free-module and direct-sum
   commutativity diagrams.
5. **Tensor Product of Linear BSP Algorithms**: Defines `SuperstepSeq.piTensor` and
   `LinearBSPAlgorithm.piTensor`, proves that `LinearBSPAlgorithm.piTensor` computes the indexed
   tensor product of global free-module and finite-array linear maps, establishes compatibility
   with sequential composition `LinearBSPAlgorithm.seqComp` and schedule padding
   `LinearBSPAlgorithm.padScheduleTo`, specializes to `Fin d` processor grids (`rankDTensorBSP`),
   and instantiates a multi-dimensional cyclic benchmark (`rankDCyclicScaleTransposeBSP`).

## Main declarations

- `Papers.arxiv_2510_00979.ofDirectSumEquiv_naturality`,
  `Papers.arxiv_2510_00979.tensorDirectSumFreeEquiv`.
- `Papers.arxiv_2510_00979.piSigmaEquiv`,
  `Papers.arxiv_2510_00979.Distribution.piTensor`,
  `Papers.arxiv_2510_00979.Distribution.piTensor_directSumEquiv_tensorDirectSumFreeEquiv`,
  `Papers.arxiv_2510_00979.rankDCyclicDistribution`.
- `Papers.arxiv_2510_00979.ComputationSuperstep.piTensor`,
  `Papers.arxiv_2510_00979.ComputationSuperstep.piTensor_ofArrayMaps`,
  `Papers.arxiv_2510_00979.ComputationSuperstep.directSumMap_piTensor`.
- `Papers.arxiv_2510_00979.CommunicationSuperstep.piTensor`,
  `Papers.arxiv_2510_00979.CommunicationSuperstep.piTensor_evalLocalArray_target`,
  `Papers.arxiv_2510_00979.CommunicationSuperstep.directSumEquiv_piTensor`.
- `Papers.arxiv_2510_00979.SuperstepSeq.piTensor`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensor`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensor_globalLinearMap`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensor_computes`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensor_computesOnArrays`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensor_seqComp`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensorPadded`,
  `Papers.arxiv_2510_00979.LinearBSPAlgorithm.piTensorPadded_computes`,
  `Papers.arxiv_2510_00979.rankDTensorBSP`,
  `Papers.arxiv_2510_00979.rankDCyclicScaleTransposeBSP`.

## Source correspondence

- Section 4, Theorem 1: `Distribution.piTensor_compMap`,
  `ComputationSuperstep.piTensor`, `CommunicationSuperstep.piTensor_evalLocalArray_target`,
  `CommunicationSuperstep.piTensor_evalLocal_target`, `LinearBSPAlgorithm.piTensor`,
  `LinearBSPAlgorithm.piTensor_globalLinearMap`, `LinearBSPAlgorithm.piTensor_computes`,
  `LinearBSPAlgorithm.piTensor_computesOnArrays`, `rankDTensorBSP`.
- Section 4, schedule-padding note (line 584): `SuperstepSeq.piTensor_padScheduleTo`,
  `LinearBSPAlgorithm.piTensorPadded`, `LinearBSPAlgorithm.piTensorPadded_computes`,
  `LinearBSPAlgorithm.piTensorPadded_computesOnArrays`.
- Section 4, Eq. (4.1): `ofDirectSumEquiv_naturality`,
  `ofDirectSumEquiv_comp_map`, `tensorDirectSumFreeEquiv`, `tensorDirectSumFreeEquiv_tprod_lof`,
  `tensorDirectSumFreeEquiv_tprod_apply`.
- Section 4.1 & Figure 4.1: `piSigmaEquiv`,
  `Distribution.piTensor`, `Distribution.piTensor_leftSquare`,
  `Distribution.piTensor_middleSquare`, `Distribution.piTensor_rightSquare`,
  `Distribution.piTensor_directSumEquiv_tensorDirectSumFreeEquiv`,
  `Distribution.piTensor_directSumEquiv_symm_freePiTensorEquiv`, `rankDCyclicDistribution`.
- Section 4.2 & Figure 4.2: `ComputationSuperstep.piTensor`,
  `ComputationSuperstep.piTensor_id`, `ComputationSuperstep.piTensor_comp`,
  `ComputationSuperstep.piTensor_ofArrayMaps`, `ComputationSuperstep.directSumMap_piTensor`.
- Section 4.3 & Figure 4.3, element chase (lines 674–681):
  `CommunicationSuperstep.piTensor`, `CommunicationSuperstep.piTensor_targetProc`,
  `CommunicationSuperstep.piTensor_targetIdx`, `CommunicationSuperstep.piTensor_perm_apply`,
  `CommunicationSuperstep.piTensor_perm_chase`,
  `CommunicationSuperstep.freePiTensorEquiv_map_freeEquiv`,
  `CommunicationSuperstep.piTensor_freeEquiv_domLCongr_piSigmaEquiv`,
  `CommunicationSuperstep.piTensor_freeEquiv_freePiTensorEquiv`,
  `CommunicationSuperstep.directSumEquiv_piTensor`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00979

open scoped DirectSum TensorProduct

universe u

/-! ### Functoriality helpers for indexed tensor products -/

private theorem piTensorMap_id {R : Type*} [CommSemiring R] {ι : Type*}
    {M : ι → Type*} [∀ l, AddCommMonoid (M l)] [∀ l, Module R (M l)] :
    PiTensorProduct.map (fun l : ι ↦ (LinearMap.id : M l →ₗ[R] M l)) = LinearMap.id := by
  ext x; simp

private theorem piTensorMap_comp {R : Type*} [CommSemiring R] {ι : Type*}
    {M₁ M₂ M₃ : ι → Type*} [∀ l, AddCommMonoid (M₁ l)] [∀ l, Module R (M₁ l)]
    [∀ l, AddCommMonoid (M₂ l)] [∀ l, Module R (M₂ l)]
    [∀ l, AddCommMonoid (M₃ l)] [∀ l, Module R (M₃ l)]
    (g : (l : ι) → M₂ l →ₗ[R] M₃ l) (f : (l : ι) → M₁ l →ₗ[R] M₂ l) :
    PiTensorProduct.map (fun l ↦ g l ∘ₗ f l) = PiTensorProduct.map g ∘ₗ PiTensorProduct.map f := by
  ext x; simp

private theorem piTensorMap_comp_apply {R : Type*} [CommSemiring R] {ι : Type*}
    {M₁ M₂ M₃ : ι → Type*} [∀ l, AddCommMonoid (M₁ l)] [∀ l, Module R (M₁ l)]
    [∀ l, AddCommMonoid (M₂ l)] [∀ l, Module R (M₂ l)]
    [∀ l, AddCommMonoid (M₃ l)] [∀ l, Module R (M₃ l)]
    (g : (l : ι) → M₂ l →ₗ[R] M₃ l) (f : (l : ι) → M₁ l →ₗ[R] M₂ l) (z : ⨂[R] l : ι, M₁ l) :
    PiTensorProduct.map g (PiTensorProduct.map f z) =
      PiTensorProduct.map (fun l ↦ g l ∘ₗ f l) z :=
  (LinearMap.congr_fun (piTensorMap_comp g f) z).symm

/-! ### Distributivity of tensor product over direct sum and naturality -/

/-- Naturality of `PiTensorProduct.ofDirectSumEquiv` as an equality of `R`-linear maps for any
factorwise family of processor-indexed linear maps `f l s_l : M₁ l s_l →ₗ[R] M₂ l s_l`. -/
theorem ofDirectSumEquiv_comp_map {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι]
    {P : ι → Type*} {M₁ M₂ : (l : ι) → P l → Type*}
    [∀ l s_l, AddCommMonoid (M₁ l s_l)] [∀ l s_l, Module R (M₁ l s_l)]
    [∀ l s_l, AddCommMonoid (M₂ l s_l)] [∀ l s_l, Module R (M₂ l s_l)]
    (f : (l : ι) → (s_l : P l) → M₁ l s_l →ₗ[R] M₂ l s_l) :
    (PiTensorProduct.ofDirectSumEquiv :
        (⨂[R] l : ι, ⨁ s_l : P l, M₂ l s_l) ≃ₗ[R]
          ⨁ s : (l : ι) → P l, ⨂[R] l : ι, M₂ l (s l)).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ DirectSum.lmap (f l)) =
      DirectSum.lmap (fun s ↦ PiTensorProduct.map (fun l ↦ f l (s l))) ∘ₗ
        (PiTensorProduct.ofDirectSumEquiv :
          (⨂[R] l : ι, ⨁ s_l : P l, M₁ l s_l) ≃ₗ[R]
            ⨁ s : (l : ι) → P l, ⨂[R] l : ι, M₁ l (s l)).toLinearMap := by
  ext x s; simp

/-- Pointwise naturality of `PiTensorProduct.ofDirectSumEquiv`: mapping each factor by
`DirectSum.lmap (f l)` before distributing commutes with mapping each `s`-summand by
`PiTensorProduct.map (fun l ↦ f l (s l))`. -/
theorem ofDirectSumEquiv_naturality {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι]
    {P : ι → Type*} {M₁ M₂ : (l : ι) → P l → Type*}
    [∀ l s_l, AddCommMonoid (M₁ l s_l)] [∀ l s_l, Module R (M₁ l s_l)]
    [∀ l s_l, AddCommMonoid (M₂ l s_l)] [∀ l s_l, Module R (M₂ l s_l)]
    (f : (l : ι) → (s_l : P l) → M₁ l s_l →ₗ[R] M₂ l s_l)
    (z : ⨂[R] l : ι, ⨁ s_l : P l, M₁ l s_l) :
    PiTensorProduct.ofDirectSumEquiv (PiTensorProduct.map (fun l ↦ DirectSum.lmap (f l)) z) =
      DirectSum.lmap (fun s ↦ PiTensorProduct.map (fun l ↦ f l (s l)))
        (PiTensorProduct.ofDirectSumEquiv z) :=
  LinearMap.congr_fun (ofDirectSumEquiv_comp_map f) z

/-- Naturality of `PiTensorProduct.ofDirectSumEquiv.symm` with respect to factorwise families of
linear maps `f l s_l : M₁ l s_l →ₗ[R] M₂ l s_l`. -/
theorem ofDirectSumEquiv_symm_naturality {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι]
    {P : ι → Type*} {M₁ M₂ : (l : ι) → P l → Type*}
    [∀ l s_l, AddCommMonoid (M₁ l s_l)] [∀ l s_l, Module R (M₁ l s_l)]
    [∀ l s_l, AddCommMonoid (M₂ l s_l)] [∀ l s_l, Module R (M₂ l s_l)]
    (f : (l : ι) → (s_l : P l) → M₁ l s_l →ₗ[R] M₂ l s_l)
    (w : ⨁ s : (l : ι) → P l, ⨂[R] l : ι, M₁ l (s l)) :
    PiTensorProduct.ofDirectSumEquiv.symm
        (DirectSum.lmap (fun s ↦ PiTensorProduct.map (fun l ↦ f l (s l))) w) =
      PiTensorProduct.map (fun l ↦ DirectSum.lmap (f l))
        (PiTensorProduct.ofDirectSumEquiv.symm w) := by
  apply PiTensorProduct.ofDirectSumEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ofDirectSumEquiv_naturality, LinearEquiv.apply_symm_apply]

/-- Canonical `R`-linear equivalence distributing an indexed tensor product over processor-indexed
direct sums of local free modules and identifying each summand with the free module on the product
local index set `(l : ι) → Iloc l (s l)`, requiring no `DecidableEq` instances. -/
noncomputable def tensorDirectSumFreeEquiv (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} (Iloc : (l : ι) → P l → Type u) :
    (⨂[R] l : ι, ⨁ s_l : P l, (Iloc l s_l →₀ R)) ≃ₗ[R]
      (⨁ s : (l : ι) → P l, (((l : ι) → Iloc l (s l)) →₀ R)) :=
  PiTensorProduct.ofDirectSumEquiv.trans
    (DirectSum.congrLinearEquiv fun s ↦ freePiTensorEquiv R (fun l ↦ Iloc l (s l)))

/-- Unfolding identity for `tensorDirectSumFreeEquiv`. -/
theorem tensorDirectSumFreeEquiv_def (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} (Iloc : (l : ι) → P l → Type u) :
    tensorDirectSumFreeEquiv R Iloc =
      PiTensorProduct.ofDirectSumEquiv.trans
        (DirectSum.congrLinearEquiv fun s ↦ freePiTensorEquiv R (fun l ↦ Iloc l (s l))) := rfl

/-- Evaluating `tensorDirectSumFreeEquiv R Iloc z` at processor tuple `s` applies
`freePiTensorEquiv` to the `s`-component of `PiTensorProduct.ofDirectSumEquiv z`. -/
theorem tensorDirectSumFreeEquiv_apply_proc {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (Iloc l s_l →₀ R)) (s : (l : ι) → P l) :
    tensorDirectSumFreeEquiv R Iloc z s =
      freePiTensorEquiv R (fun l ↦ Iloc l (s l)) (PiTensorProduct.ofDirectSumEquiv z s) := rfl

/-- Coordinate lookup of `tensorDirectSumFreeEquiv` on a pure tensor `⨂ₜ[R] l, x l` at processor
tuple `s` and local index tuple `k` equals `∏ l, x l (s l) (k l)`. -/
@[simp, grind =]
theorem tensorDirectSumFreeEquiv_tprod_apply {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    (x : (l : ι) → ⨁ s_l : P l, (Iloc l s_l →₀ R))
    (s : (l : ι) → P l) (k : (l : ι) → Iloc l (s l)) :
    tensorDirectSumFreeEquiv R Iloc (⨂ₜ[R] l, x l) s k = ∏ l, x l (s l) (k l) := by
  rw [tensorDirectSumFreeEquiv_apply_proc, PiTensorProduct.ofDirectSumEquiv_tprod_apply,
    freePiTensorEquiv_tprod_apply]

/-- Action of `tensorDirectSumFreeEquiv` on a pure tensor of `DirectSum.lof` summands. -/
@[simp]
theorem tensorDirectSumFreeEquiv_tprod_lof {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} [∀ l, DecidableEq (P l)] [DecidableEq ((l : ι) → P l)]
    {Iloc : (l : ι) → P l → Type u} (s : (l : ι) → P l) (x : (l : ι) → (Iloc l (s l) →₀ R)) :
    tensorDirectSumFreeEquiv R Iloc
        (⨂ₜ[R] l, DirectSum.lof R (P l) (fun s_l ↦ Iloc l s_l →₀ R) (s l) (x l)) =
      DirectSum.lof R ((l : ι) → P l) (fun s' ↦ ((l : ι) → Iloc l (s' l)) →₀ R) s
        (freePiTensorEquiv R (fun l ↦ Iloc l (s l)) (⨂ₜ[R] l, x l)) := by
  rw [tensorDirectSumFreeEquiv_def, LinearEquiv.trans_apply,
    PiTensorProduct.ofDirectSumEquiv_tprod_lof, ← LinearEquiv.coe_toLinearMap,
    DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof, LinearEquiv.coe_coe]
  convert rfl

/-- Action of `tensorDirectSumFreeEquiv` on a pure tensor of `DirectSum.lof` of `Finsupp.single`.
-/
theorem tensorDirectSumFreeEquiv_tprod_lof_single {R : Type u} [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} [∀ l, DecidableEq (P l)] [DecidableEq ((l : ι) → P l)]
    {Iloc : (l : ι) → P l → Type u} (s : (l : ι) → P l) (k : (l : ι) → Iloc l (s l))
    (r : ι → R) :
    tensorDirectSumFreeEquiv R Iloc
        (⨂ₜ[R] l,
          DirectSum.lof R (P l) (fun s_l ↦ Iloc l s_l →₀ R) (s l) (Finsupp.single (k l) (r l))) =
      DirectSum.lof R ((l : ι) → P l) (fun s' ↦ ((l : ι) → Iloc l (s' l)) →₀ R) s
        (Finsupp.single k (∏ l, r l)) := by
  rw [tensorDirectSumFreeEquiv_tprod_lof, freePiTensorEquiv_tprod_single]

/-- Action of `(tensorDirectSumFreeEquiv R Iloc).symm` on `DirectSum.lof` of `Finsupp.single`. -/
@[simp]
theorem tensorDirectSumFreeEquiv_symm_lof_single {R : Type u} [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} [∀ l, DecidableEq (P l)] [DecidableEq ((l : ι) → P l)]
    {Iloc : (l : ι) → P l → Type u} (s : (l : ι) → P l) (k : (l : ι) → Iloc l (s l)) (c : R) :
    (tensorDirectSumFreeEquiv R Iloc).symm
        (DirectSum.lof R ((l : ι) → P l) (fun s' ↦ ((l : ι) → Iloc l (s' l)) →₀ R) s
          (Finsupp.single k c)) =
      c • (⨂ₜ[R] l,
        DirectSum.lof R (P l) (fun s_l ↦ Iloc l s_l →₀ R) (s l)
          (Finsupp.single (k l) (1 : R))) := by
  apply (tensorDirectSumFreeEquiv R Iloc).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, tensorDirectSumFreeEquiv_tprod_lof_single,
    Finset.prod_const_one, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ### Tensor product of distributions -/

/-- Constructive equivalence reassociating a product of dependent pairs
`(l : ι) → Σ s_l, Iloc l s_l` into `Σ s : (l : ι) → P l, (l : ι) → Iloc l (s l)`. -/
def piSigmaEquiv {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u} :
    ((l : ι) → Σ s_l : P l, Iloc l s_l) ≃ (Σ s : (l : ι) → P l, (l : ι) → Iloc l (s l)) where
  toFun f := ⟨fun l ↦ (f l).1, fun l ↦ (f l).2⟩
  invFun sk l := ⟨sk.1 l, sk.2 l⟩
  left_inv f := funext fun l ↦ Sigma.eta (f l)
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Forward evaluation of `piSigmaEquiv` into processor and local-index tuples. -/
@[simp, grind =]
theorem piSigmaEquiv_apply {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    (f : (l : ι) → Σ s_l : P l, Iloc l s_l) :
    piSigmaEquiv f = ⟨fun l ↦ (f l).1, fun l ↦ (f l).2⟩ := rfl

/-- Inverse evaluation of `piSigmaEquiv` at factor `l : ι`. -/
@[simp, grind =]
theorem piSigmaEquiv_symm_apply {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    (sk : Σ s : (l : ι) → P l, (l : ι) → Iloc l (s l)) (l : ι) :
    piSigmaEquiv.symm sk l = ⟨sk.1 l, sk.2 l⟩ := rfl

/-- Bridge intertwining `sigmaFreeEquivDirectSum` along `piSigmaEquiv` with
`tensorDirectSumFreeEquiv`. -/
theorem sigmaFreeEquivDirectSum_domLCongr_piSigmaEquiv {R : Type u} [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    (z : ⨂[R] l : ι, ((Σ s_l : P l, Iloc l s_l) →₀ R)) :
    sigmaFreeEquivDirectSum R (fun s : (l : ι) → P l ↦ (l : ι) → Iloc l (s l))
        (Finsupp.domLCongr (R := R) piSigmaEquiv
          (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, Iloc l s_l) z)) =
      tensorDirectSumFreeEquiv R Iloc
        (PiTensorProduct.map (fun l ↦ (sigmaFreeEquivDirectSum R (Iloc l)).toLinearMap) z) := by
  have hMap :
      (sigmaFreeEquivDirectSum R (fun s : (l : ι) → P l ↦ (l : ι) → Iloc l (s l))).toLinearMap ∘ₗ
          (Finsupp.domLCongr (R := R) piSigmaEquiv).toLinearMap ∘ₗ
          (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, Iloc l s_l)).toLinearMap =
        (tensorDirectSumFreeEquiv R Iloc).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ (sigmaFreeEquivDirectSum R (Iloc l)).toLinearMap) := by
    ext x s k
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, sigmaFreeEquivDirectSum_apply, PiTensorProduct.map_tprod]
    rw [tensorDirectSumFreeEquiv_tprod_apply]
    change (Finsupp.equivMapDomain piSigmaEquiv
      (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, Iloc l s_l) (⨂ₜ[R] l, x l))) ⟨s, k⟩ = _
    simp
  exact LinearMap.congr_fun hMap z

namespace Distribution

/-- Indexed tensor product of a family of data distributions `φ l`, distributing global indices
`(l : ι) → I l` across the product processor grid `(l : ι) → P l` with local index sets
`(l : ι) → Iloc l (s l)`. -/
def piTensor {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l)) :
    Distribution ((l : ι) → P l) (fun s ↦ (l : ι) → Iloc l (s l)) ((l : ι) → I l) where
  toEquiv := piSigmaEquiv.symm.trans (Equiv.piCongrRight fun l ↦ (φ l).toEquiv)

/-- Underlying bijection of `Distribution.piTensor`. -/
theorem piTensor_toEquiv {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    {I : ι → Type u} (φ : (l : ι) → Distribution (P l) (Iloc l) (I l)) :
    (Distribution.piTensor φ).toEquiv =
      piSigmaEquiv.symm.trans (Equiv.piCongrRight fun l ↦ (φ l).toEquiv) := rfl

/-- Component map of `Distribution.piTensor` acts factorwise as
`fun l ↦ (φ l).compMap (s l) (k l)`. -/
@[simp, grind =]
theorem piTensor_compMap {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    {I : ι → Type u} (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (s : (l : ι) → P l) (k : (l : ι) → Iloc l (s l)) :
    (Distribution.piTensor φ).compMap s k = fun l ↦ (φ l).compMap (s l) (k l) := by
  ext l; rw [compMap_def, compMap_def]; rfl

/-- Inverse of `(Distribution.piTensor φ).toEquiv` decomposes a global multi-index `i` into its
factorwise processor coordinates and local slot coordinates. -/
@[simp, grind =]
theorem piTensor_toEquiv_symm {ι : Type u} {P : ι → Type u} {Iloc : (l : ι) → P l → Type u}
    {I : ι → Type u} (φ : (l : ι) → Distribution (P l) (Iloc l) (I l)) (i : (l : ι) → I l) :
    (Distribution.piTensor φ).toEquiv.symm i =
      ⟨fun l ↦ ((φ l).toEquiv.symm (i l)).1, fun l ↦ ((φ l).toEquiv.symm (i l)).2⟩ := rfl

/-- Local view of a global array `X` under `Distribution.piTensor` evaluates `X` at the factorwise
component map `fun l ↦ (φ l).compMap (s l) (k l)`. -/
theorem piTensor_localView {α : Type*} {ι : Type u} {P : ι → Type u}
    {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (X : ((l : ι) → I l) → α) (s : (l : ι) → P l) (k : (l : ι) → Iloc l (s l)) :
    (Distribution.piTensor φ).localView X s k = X (fun l ↦ (φ l).compMap (s l) (k l)) := by
  simp

/-- Global view of local arrays `L` under `Distribution.piTensor` evaluates `L` at the factorwise
inverse processor and local-index coordinates. -/
theorem piTensor_globalView {α : Type*} {ι : Type u} {P : ι → Type u}
    {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (L : (s : (l : ι) → P l) → ((l : ι) → Iloc l (s l)) → α) (i : (l : ι) → I l) :
    (Distribution.piTensor φ).globalView L i =
      L (fun l ↦ ((φ l).toEquiv.symm (i l)).1) (fun l ↦ ((φ l).toEquiv.symm (i l)).2) := by
  simp

/-- Outer commutativity of the tensor-distribution diagram: `(piTensor φ).directSumEquiv R` after
`tensorDirectSumFreeEquiv` equals `freePiTensorEquiv` after the tensor product of
`(φ l).directSumEquiv R`. -/
theorem piTensor_directSumEquiv_tensorDirectSumFreeEquiv (R : Type u) [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (Iloc l s_l →₀ R)) :
    (Distribution.piTensor φ).directSumEquiv R (tensorDirectSumFreeEquiv R Iloc z) =
      freePiTensorEquiv R I
        (PiTensorProduct.map (fun l ↦ ((φ l).directSumEquiv R).toLinearMap) z) := by
  have hMap :
      ((Distribution.piTensor φ).directSumEquiv R).toLinearMap ∘ₗ
          (tensorDirectSumFreeEquiv R Iloc).toLinearMap =
        (freePiTensorEquiv R I).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ ((φ l).directSumEquiv R).toLinearMap) := by
    ext y i
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, directSumEquiv_apply, piTensor_toEquiv_symm, PiTensorProduct.map_tprod,
      freePiTensorEquiv_tprod_apply]
    exact tensorDirectSumFreeEquiv_tprod_apply y _ _
  exact LinearMap.congr_fun hMap z

/-- Inverse form of tensor-distribution commutativity: `((piTensor φ).directSumEquiv R).symm` on
`freePiTensorEquiv R I w` equals `tensorDirectSumFreeEquiv` applied to the tensor product of
`((φ l).directSumEquiv R).symm`. -/
theorem piTensor_directSumEquiv_symm_freePiTensorEquiv (R : Type u) [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l)) (w : ⨂[R] l : ι, (I l →₀ R)) :
    ((Distribution.piTensor φ).directSumEquiv R).symm (freePiTensorEquiv R I w) =
      tensorDirectSumFreeEquiv R Iloc
        (PiTensorProduct.map (fun l ↦ ((φ l).directSumEquiv R).symm.toLinearMap) w) := by
  apply ((Distribution.piTensor φ).directSumEquiv R).injective
  rw [LinearEquiv.apply_symm_apply, piTensor_directSumEquiv_tensorDirectSumFreeEquiv,
    piTensorMap_comp_apply]
  have hId : (fun l ↦ ((φ l).directSumEquiv R).toLinearMap ∘ₗ
        ((φ l).directSumEquiv R).symm.toLinearMap) =
      fun l ↦ (LinearMap.id : (I l →₀ R) →ₗ[R] (I l →₀ R)) := by ext l x; simp
  rw [hId, piTensorMap_id, LinearMap.id_apply]

/-- Middle square of the tensor-distribution diagram: `(Distribution.piTensor φ).directSumEquiv R`
after `DirectSum.congrLinearEquiv` of `freePiTensorEquiv` agrees with `freePiTensorEquiv` after
`DirectSum.toModule` of the factorwise tensor maps `⨂ V φ^{s_l}`. -/
theorem piTensor_middleSquare (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} [DecidableEq ((l : ι) → P l)] {Iloc : (l : ι) → P l → Type u}
    {I : ι → Type u} (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (w : ⨁ s : (l : ι) → P l, ⨂[R] l : ι, (Iloc l (s l) →₀ R)) :
    (Distribution.piTensor φ).directSumEquiv R
        (DirectSum.congrLinearEquiv (fun s ↦ freePiTensorEquiv R (fun l ↦ Iloc l (s l))) w) =
      freePiTensorEquiv R I
        (DirectSum.toModule R ((l : ι) → P l) (⨂[R] l : ι, (I l →₀ R))
          (fun s ↦ PiTensorProduct.map (fun l ↦ Finsupp.lmapDomain R R ((φ l).compMap (s l))))
          w) := by
  have hMap :
      ((Distribution.piTensor φ).directSumEquiv R).toLinearMap ∘ₗ
          (DirectSum.congrLinearEquiv
            (fun s ↦ freePiTensorEquiv R (fun l ↦ Iloc l (s l)))).toLinearMap =
        (freePiTensorEquiv R I).toLinearMap ∘ₗ
          DirectSum.toModule R ((l : ι) → P l) (⨂[R] l : ι, (I l →₀ R))
            (fun s ↦
              PiTensorProduct.map (fun l ↦ Finsupp.lmapDomain R R ((φ l).compMap (s l)))) := by
    refine DirectSum.linearMap_ext R fun s ↦ ?_
    ext x i
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof, LinearEquiv.coe_coe,
      directSumEquiv_lof, DirectSum.toModule_lof]
    exact DFunLike.congr_fun
      (freePiTensorEquiv_map_lmapDomain (fun l ↦ (φ l).compMap (s l)) (⨂ₜ[R] l, x l)).symm i
  exact LinearMap.congr_fun hMap w

/-- Left square of the tensor-distribution diagram: `DirectSum.toModule` of the factorwise tensor
maps `⨂ V φ^{s_l}` composed with `PiTensorProduct.ofDirectSumEquiv` equals the tensor product of
`(φ l).directSumEquiv R`. -/
theorem piTensor_leftSquare (R : Type u) [CommRing R] {ι : Type u} [Finite ι]
    {P : ι → Type u} [DecidableEq ((l : ι) → P l)] {Iloc : (l : ι) → P l → Type u}
    {I : ι → Type u} (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (Iloc l s_l →₀ R)) :
    DirectSum.toModule R ((l : ι) → P l) (⨂[R] l : ι, (I l →₀ R))
        (fun s ↦ PiTensorProduct.map (fun l ↦ Finsupp.lmapDomain R R ((φ l).compMap (s l))))
        (PiTensorProduct.ofDirectSumEquiv z) =
      PiTensorProduct.map (fun l ↦ ((φ l).directSumEquiv R).toLinearMap) z := by
  cases nonempty_fintype ι
  apply (freePiTensorEquiv R I).injective
  rw [← piTensor_middleSquare, ← piTensor_directSumEquiv_tensorDirectSumFreeEquiv]
  rfl

/-- Right square of the tensor-distribution diagram: `(Distribution.piTensor φ).freeEquiv R` after
`(sigmaFreeEquivDirectSum R _).symm` equals `(Distribution.piTensor φ).directSumEquiv R`. -/
theorem piTensor_rightSquare (R : Type u) [CommRing R] {ι : Type u} {P : ι → Type u}
    {Iloc : (l : ι) → P l → Type u} {I : ι → Type u}
    (φ : (l : ι) → Distribution (P l) (Iloc l) (I l))
    (u : ⨁ s : (l : ι) → P l, (((l : ι) → Iloc l (s l)) →₀ R)) :
    (Distribution.piTensor φ).freeEquiv R
        ((sigmaFreeEquivDirectSum R (fun s : (l : ι) → P l ↦ (l : ι) → Iloc l (s l))).symm u) =
      (Distribution.piTensor φ).directSumEquiv R u := by
  rw [directSumEquiv_def, LinearEquiv.trans_apply]

end Distribution

/-- Multi-dimensional cyclic distribution of `(l : Fin d) → Fin (n l)` across a `d`-dimensional
processor grid `(l : Fin d) → Fin (p l)` with local array shape `(l : Fin d) → Fin (n l / p l)`. -/
def rankDCyclicDistribution {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    Distribution ((l : Fin d) → Fin (p l)) (fun _ ↦ (l : Fin d) → Fin (n l / p l))
      ((l : Fin d) → Fin (n l)) :=
  Distribution.piTensor (fun l ↦ cyclicDistribution (n l) (p l) (hp l) (hdvd l))

/-- Unfolding identity for `rankDCyclicDistribution`. -/
theorem rankDCyclicDistribution_def {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) :
    rankDCyclicDistribution n p hp hdvd =
      Distribution.piTensor (fun l ↦ cyclicDistribution (n l) (p l) (hp l) (hdvd l)) := rfl

/-- Component map of `rankDCyclicDistribution` sends processor tuple `s` and local index tuple `k`
to `l ↦ s l + k l * p l`. -/
@[simp, grind =]
theorem rankDCyclicDistribution_compMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (n l / p l)) :
    (rankDCyclicDistribution n p hp hdvd).compMap s k =
      fun l ↦ ⟨(s l).val + (k l).val * p l, cyclic_index_lt (s l).isLt (k l).isLt (hdvd l)⟩ := by
  simp [rankDCyclicDistribution_def]

/-- Coordinate value in `ℕ` of `(rankDCyclicDistribution n p hp hdvd).compMap s k l`. -/
theorem val_rankDCyclicDistribution_compMap {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (s : (l : Fin d) → Fin (p l))
    (k : (l : Fin d) → Fin (n l / p l)) (l : Fin d) :
    ((rankDCyclicDistribution n p hp hdvd).compMap s k l).val = (s l).val + (k l).val * p l := by
  simp

/-- Inverse bijection of `rankDCyclicDistribution` decomposes `j` into `l ↦ j l % p l` and
`l ↦ j l / p l`. -/
@[simp, grind =]
theorem rankDCyclicDistribution_toEquiv_symm {d : ℕ} (n p : Fin d → ℕ) (hp : ∀ l, 0 < p l)
    (hdvd : ∀ l, p l ∣ n l) (j : (l : Fin d) → Fin (n l)) :
    (rankDCyclicDistribution n p hp hdvd).toEquiv.symm j =
      ⟨fun l ↦ ⟨(j l).val % p l, Nat.mod_lt (j l).val (hp l)⟩,
        fun l ↦
          ⟨(j l).val / p l,
            (Nat.div_lt_iff_lt_mul (hp l)).mpr
              (by rw [Nat.div_mul_cancel (hdvd l)]; exact (j l).isLt)⟩⟩ := by
  simp [rankDCyclicDistribution_def]

/-- Multi-dimensional cyclic local view formula `X^{(s)}[k] = f(l ↦ s_l + k_l * p_l)`. -/
theorem rankDCyclicDistribution_localView_init {α : Type*} {d : ℕ} (n p : Fin d → ℕ)
    (hp : ∀ l, 0 < p l) (hdvd : ∀ l, p l ∣ n l) (f : (Fin d → ℕ) → α)
    (s : (l : Fin d) → Fin (p l)) (k : (l : Fin d) → Fin (n l / p l)) :
    (rankDCyclicDistribution n p hp hdvd).localView (fun j ↦ f (fun l ↦ (j l).val)) s k =
      f (fun l ↦ (s l).val + (k l).val * p l) := by
  simp

/-! ### Tensor product of computation supersteps -/

namespace ComputationSuperstep

/-- Indexed tensor product of a family of computation supersteps `step l`, executing on each
processor tuple `s` the indexed tensor product of `(step l).localMap (s l)` transported across
`freePiTensorEquiv`. -/
noncomputable def piTensor {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l)) :
    ComputationSuperstep R ((l : ι) → P l) (fun s ↦ (l : ι) → I₁ l (s l))
      (fun s ↦ (l : ι) → I₂ l (s l)) where
  localMap s :=
    (freePiTensorEquiv R (fun l ↦ I₂ l (s l))).toLinearMap ∘ₗ
      PiTensorProduct.map (fun l ↦ (step l).localMap (s l)) ∘ₗ
      (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).symm.toLinearMap

/-- Unfolding formula for the processor-local map of `ComputationSuperstep.piTensor`. -/
theorem piTensor_localMap_def {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l)) (s : (l : ι) → P l) :
    (ComputationSuperstep.piTensor step).localMap s =
      (freePiTensorEquiv R (fun l ↦ I₂ l (s l))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ (step l).localMap (s l)) ∘ₗ
        (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).symm.toLinearMap := rfl

/-- Action of `(ComputationSuperstep.piTensor step).localMap s` on an element in the image of
`freePiTensorEquiv`. -/
@[simp]
theorem piTensor_localMap_freePiTensorEquiv {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l))
    (s : (l : ι) → P l) (z : ⨂[R] l : ι, (I₁ l (s l) →₀ R)) :
    (ComputationSuperstep.piTensor step).localMap s
        (freePiTensorEquiv R (fun l ↦ I₁ l (s l)) z) =
      freePiTensorEquiv R (fun l ↦ I₂ l (s l))
        (PiTensorProduct.map (fun l ↦ (step l).localMap (s l)) z) := by
  simp [piTensor_localMap_def]

/-- Action of `(ComputationSuperstep.piTensor step).localMap s` on `freePiTensorEquiv` of a pure
tensor `⨂ₜ[R] l, x l`. -/
theorem piTensor_localMap_freePiTensorEquiv_tprod {R : Type u} [CommRing R] {ι : Type u}
    [Fintype ι] {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l))
    (s : (l : ι) → P l) (x : (l : ι) → (I₁ l (s l) →₀ R)) :
    (ComputationSuperstep.piTensor step).localMap s
        (freePiTensorEquiv R (fun l ↦ I₁ l (s l)) (⨂ₜ[R] l, x l)) =
      freePiTensorEquiv R (fun l ↦ I₂ l (s l)) (⨂ₜ[R] l, (step l).localMap (s l) (x l)) := by
  simp

/-- Action of `(ComputationSuperstep.piTensor step).localMap s` on a basis element
`Finsupp.single k c`. -/
@[simp]
theorem piTensor_localMap_single {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l))
    (s : (l : ι) → P l) (k : (l : ι) → I₁ l (s l)) (c : R) :
    (ComputationSuperstep.piTensor step).localMap s (Finsupp.single k c) =
      c • freePiTensorEquiv R (fun l ↦ I₂ l (s l))
        (⨂ₜ[R] l, (step l).localMap (s l) (Finsupp.single (k l) 1)) := by
  simp [piTensor_localMap_def]

/-- `ComputationSuperstep.piTensor` of identity computation supersteps is the identity computation
superstep. -/
@[simp]
theorem piTensor_id {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ : (l : ι) → P l → Type u} :
    ComputationSuperstep.piTensor
        (fun l : ι ↦ (ComputationSuperstep.id : ComputationSuperstep R (P l) (I₁ l) (I₁ l))) =
      ComputationSuperstep.id := by
  refine ComputationSuperstep.ext (funext fun s ↦ LinearMap.ext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).surjective y
  simp

/-- Functoriality of `ComputationSuperstep.piTensor` under processor-wise composition. -/
theorem piTensor_comp {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ I₃ : (l : ι) → P l → Type u}
    (step₂ : (l : ι) → ComputationSuperstep R (P l) (I₂ l) (I₃ l))
    (step₁ : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l)) :
    ComputationSuperstep.piTensor (fun l ↦ (step₂ l).comp (step₁ l)) =
      (ComputationSuperstep.piTensor step₂).comp (ComputationSuperstep.piTensor step₁) := by
  refine ComputationSuperstep.ext (funext fun s ↦ LinearMap.ext fun x ↦ ?_)
  obtain ⟨z, rfl⟩ := (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).surjective x
  simp [piTensorMap_comp_apply]

/-- Compatibility of `ComputationSuperstep.piTensor` with `ComputationSuperstep.ofArrayMaps` on
finite local index sets via `PiTensorProduct.piFunEquiv`. -/
theorem piTensor_ofArrayMaps {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    [∀ l s_l, Finite (I₁ l s_l)] [∀ l s_l, Finite (I₂ l s_l)]
    (g : (l : ι) → (s_l : P l) → (I₁ l s_l → R) →ₗ[R] (I₂ l s_l → R)) :
    ComputationSuperstep.piTensor (fun l ↦ ComputationSuperstep.ofArrayMaps (g l)) =
      ComputationSuperstep.ofArrayMaps (fun s ↦
        (PiTensorProduct.piFunEquiv (fun l ↦ I₂ l (s l))).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ g l (s l)) ∘ₗ
          (PiTensorProduct.piFunEquiv (fun l ↦ I₁ l (s l))).symm.toLinearMap) := by
  refine ComputationSuperstep.ext (funext fun s ↦ ?_)
  have hMap :
      (freeToArrayEquiv R ((l : ι) → I₂ l (s l))).toLinearMap ∘ₗ
          (ComputationSuperstep.piTensor
            (fun l ↦ ComputationSuperstep.ofArrayMaps (g l))).localMap s ∘ₗ
          (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).toLinearMap =
        (freeToArrayEquiv R ((l : ι) → I₂ l (s l))).toLinearMap ∘ₗ
          (ComputationSuperstep.ofArrayMaps (fun s' : (l : ι) → P l ↦
            (PiTensorProduct.piFunEquiv (fun l ↦ I₂ l (s' l))).toLinearMap ∘ₗ
              PiTensorProduct.map (fun l ↦ g l (s' l)) ∘ₗ
              (PiTensorProduct.piFunEquiv (fun l ↦ I₁ l (s' l))).symm.toLinearMap)).localMap s ∘ₗ
          (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).toLinearMap := by
    ext x k
    simp [ofArrayMaps_localMap, freeToArrayEquiv_freePiTensorEquiv]
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := (freePiTensorEquiv R (fun l ↦ I₁ l (s l))).surjective y
  exact (freeToArrayEquiv R ((l : ι) → I₂ l (s l))).injective (LinearMap.congr_fun hMap z)

/-- Commutativity of the tensor-computation-superstep diagram: `(piTensor step).directSumMap`
intertwines with `PiTensorProduct.map (fun l ↦ (step l).directSumMap)` across
`tensorDirectSumFreeEquiv`. -/
theorem directSumMap_piTensor {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l))
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (I₁ l s_l →₀ R)) :
    (ComputationSuperstep.piTensor step).directSumMap (tensorDirectSumFreeEquiv R I₁ z) =
      tensorDirectSumFreeEquiv R I₂ (PiTensorProduct.map (fun l ↦ (step l).directSumMap) z) := by
  have hStep : (fun l ↦ (step l).directSumMap) = fun l ↦ DirectSum.lmap ((step l).localMap) :=
    funext fun l ↦ (step l).directSumMap_def
  ext s k
  rw [directSumMap_apply, tensorDirectSumFreeEquiv_apply_proc, piTensor_localMap_freePiTensorEquiv,
    hStep, tensorDirectSumFreeEquiv_apply_proc, ofDirectSumEquiv_naturality, DirectSum.lmap_apply]

end ComputationSuperstep

/-! ### Tensor product of communication supersteps -/

namespace CommunicationSuperstep

/-- Indexed tensor product of a family of communication supersteps `step l`, conjugating the
factorwise product of permutations `(step l).perm` by `piSigmaEquiv`. -/
def piTensor {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l)) :
    CommunicationSuperstep ((l : ι) → P l) (fun s ↦ (l : ι) → I l (s l)) where
  perm := piSigmaEquiv.symm.trans ((Equiv.piCongrRight fun l ↦ (step l).perm).trans piSigmaEquiv)

/-- Underlying permutation of `CommunicationSuperstep.piTensor`. -/
theorem piTensor_perm_def {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l)) :
    (CommunicationSuperstep.piTensor step).perm =
      piSigmaEquiv.symm.trans
        ((Equiv.piCongrRight fun l ↦ (step l).perm).trans piSigmaEquiv) := rfl

/-- Destination processor tuple of `CommunicationSuperstep.piTensor` is given factorwise by
`fun l ↦ (step l).targetProc (s l) (k l)`. -/
@[simp, grind =]
theorem piTensor_targetProc {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    (CommunicationSuperstep.piTensor step).targetProc s k =
      fun l ↦ (step l).targetProc (s l) (k l) := rfl

/-- Destination local-index tuple of `CommunicationSuperstep.piTensor` is given factorwise by
`fun l ↦ (step l).targetIdx (s l) (k l)`. -/
@[simp, grind =]
theorem piTensor_targetIdx {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    (CommunicationSuperstep.piTensor step).targetIdx s k =
      fun l ↦ (step l).targetIdx (s l) (k l) := rfl

/-- Explicit action of `(CommunicationSuperstep.piTensor step).perm` on `⟨s, k⟩`. -/
@[simp]
theorem piTensor_perm_apply {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    (CommunicationSuperstep.piTensor step).perm ⟨s, k⟩ =
      ⟨fun l ↦ (step l).targetProc (s l) (k l), fun l ↦ (step l).targetIdx (s l) (k l)⟩ := rfl

/-- Inverse action of `(CommunicationSuperstep.piTensor step).perm.symm` on `⟨s', k'⟩`. -/
@[simp]
theorem piTensor_perm_symm_apply {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (s' : (l : ι) → P l) (k' : (l : ι) → I l (s' l)) :
    (CommunicationSuperstep.piTensor step).perm.symm ⟨s', k'⟩ =
      ⟨fun l ↦ ((step l).perm.symm ⟨s' l, k' l⟩).1,
        fun l ↦ ((step l).perm.symm ⟨s' l, k' l⟩).2⟩ := rfl

/-- Explicit three-step element chase of `(CommunicationSuperstep.piTensor step).perm ⟨s, k⟩`
through `piSigmaEquiv.symm`, `Equiv.piCongrRight`, and `piSigmaEquiv`. -/
theorem piTensor_perm_chase {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    piSigmaEquiv.symm ⟨s, k⟩ = (fun l ↦ (⟨s l, k l⟩ : Σ s_l : P l, I l s_l)) ∧
      (Equiv.piCongrRight fun l ↦ (step l).perm) (fun l ↦ ⟨s l, k l⟩) =
        (fun l ↦ ⟨(step l).targetProc (s l) (k l), (step l).targetIdx (s l) (k l)⟩) ∧
      piSigmaEquiv
          (fun l ↦ (⟨(step l).targetProc (s l) (k l), (step l).targetIdx (s l) (k l)⟩ :
            Σ s_l : P l, I l s_l)) =
        (CommunicationSuperstep.piTensor step).perm ⟨s, k⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Local array transfer law for `CommunicationSuperstep.piTensor`:
`Z^{((ψ₁ × ⋯ × ψ_d)(s, k))}[(ρ₁ × ⋯ × ρ_d)(s, k)] = X^{(s)}[k]`. -/
theorem piTensor_evalLocalArray_target {α : Type*} {ι : Type u} {P : ι → Type u}
    {I : (l : ι) → P l → Type u} (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (X : (s : (l : ι) → P l) → ((l : ι) → I l (s l)) → α)
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    (CommunicationSuperstep.piTensor step).evalLocalArray X
        (fun l ↦ (step l).targetProc (s l) (k l))
        (fun l ↦ (step l).targetIdx (s l) (k l)) =
      X s k :=
  (CommunicationSuperstep.piTensor step).evalLocalArray_target X s k

/-- Local free-module transfer law for `CommunicationSuperstep.piTensor` over a finite product
processor grid. -/
theorem piTensor_evalLocal_target (R : Type u) [CommRing R] {ι : Type u} {P : ι → Type u}
    [Fintype ((l : ι) → P l)] {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (X : (s : (l : ι) → P l) → (((l : ι) → I l (s l)) →₀ R))
    (s : (l : ι) → P l) (k : (l : ι) → I l (s l)) :
    (CommunicationSuperstep.piTensor step).evalLocal R X
        (fun l ↦ (step l).targetProc (s l) (k l))
        (fun l ↦ (step l).targetIdx (s l) (k l)) =
      X s k :=
  (CommunicationSuperstep.piTensor step).evalLocal_target R X s k

/-- `CommunicationSuperstep.piTensor` of identity communication supersteps is the identity
communication superstep. -/
@[simp]
theorem piTensor_id {ι : Type u} {P : ι → Type u} {I : (l : ι) → P l → Type u} :
    CommunicationSuperstep.piTensor
        (fun l : ι ↦ (CommunicationSuperstep.id : CommunicationSuperstep (P l) (I l))) =
      CommunicationSuperstep.id := by
  ext ⟨s, k⟩ : 2; rfl

/-- Left square of the tensor-communication diagram: `freePiTensorEquiv` intertwines the tensor
product of `(step l).freeEquiv R` with `Finsupp.domLCongr` of the product permutation. -/
theorem freePiTensorEquiv_map_freeEquiv (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (z : ⨂[R] l : ι, ((Σ s_l : P l, I l s_l) →₀ R)) :
    freePiTensorEquiv R (fun l ↦ Σ s_l : P l, I l s_l)
        (PiTensorProduct.map (fun l ↦ ((step l).freeEquiv R).toLinearMap) z) =
      Finsupp.domLCongr (R := R) (Equiv.piCongrRight fun l ↦ (step l).perm)
        (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, I l s_l) z) := by
  have hFree :
      (fun l ↦ ((step l).freeEquiv R).toLinearMap) =
        fun l ↦ Finsupp.lmapDomain R R (step l).perm := by
    funext l; rw [freeEquiv_def]; ext p; simp
  rw [hFree, freePiTensorEquiv_map_lmapDomain]
  have hDom :
      Finsupp.lmapDomain R R (fun k l ↦ (step l).perm (k l)) =
        (Finsupp.domLCongr (R := R) (Equiv.piCongrRight fun l ↦ (step l).perm)).toLinearMap := by
    ext k; simp; rfl
  exact DFunLike.congr_fun hDom _

/-- Right square of the tensor-communication diagram: `(piTensor step).freeEquiv R` intertwines
with `Finsupp.domLCongr` of the product permutation across `Finsupp.domLCongr piSigmaEquiv`. -/
theorem piTensor_freeEquiv_domLCongr_piSigmaEquiv (R : Type u) [CommRing R] {ι : Type u}
    {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (x : ((l : ι) → Σ s_l : P l, I l s_l) →₀ R) :
    (CommunicationSuperstep.piTensor step).freeEquiv R (Finsupp.domLCongr (R := R) piSigmaEquiv x) =
      Finsupp.domLCongr (R := R) piSigmaEquiv
        (Finsupp.domLCongr (R := R) (Equiv.piCongrRight fun l ↦ (step l).perm) x) := by
  rw [freeEquiv_def, piTensor_perm_def, ← Finsupp.domLCongr_trans, ← Finsupp.domLCongr_trans,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← Finsupp.domLCongr_symm,
    LinearEquiv.symm_apply_apply]

/-- Outer free-module commutativity of the tensor-communication diagram: conjugating the tensor
product of `(step l).freeEquiv R` by `freePiTensorEquiv` and `Finsupp.domLCongr piSigmaEquiv`
yields `(CommunicationSuperstep.piTensor step).freeEquiv R`. -/
theorem piTensor_freeEquiv_freePiTensorEquiv (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (z : ⨂[R] l : ι, ((Σ s_l : P l, I l s_l) →₀ R)) :
    (CommunicationSuperstep.piTensor step).freeEquiv R
        (Finsupp.domLCongr (R := R) piSigmaEquiv
          (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, I l s_l) z)) =
      Finsupp.domLCongr (R := R) piSigmaEquiv
        (freePiTensorEquiv R (fun l ↦ Σ s_l : P l, I l s_l)
          (PiTensorProduct.map (fun l ↦ ((step l).freeEquiv R).toLinearMap) z)) := by
  rw [piTensor_freeEquiv_domLCongr_piSigmaEquiv, freePiTensorEquiv_map_freeEquiv]

/-- Direct-sum commutativity of `CommunicationSuperstep.piTensor`:
`((CommunicationSuperstep.piTensor step).directSumEquiv R)` intertwines with the tensor product of
`((step l).directSumEquiv R)` across `tensorDirectSumFreeEquiv`. -/
theorem directSumEquiv_piTensor (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {I : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I l))
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (I l s_l →₀ R)) :
    (CommunicationSuperstep.piTensor step).directSumEquiv R (tensorDirectSumFreeEquiv R I z) =
      tensorDirectSumFreeEquiv R I
        (PiTensorProduct.map (fun l ↦ ((step l).directSumEquiv R).toLinearMap) z) := by
  have hMap :
      ((CommunicationSuperstep.piTensor step).directSumEquiv R).toLinearMap ∘ₗ
          (tensorDirectSumFreeEquiv R I).toLinearMap =
        (tensorDirectSumFreeEquiv R I).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ ((step l).directSumEquiv R).toLinearMap) := by
    ext y s' k'
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, directSumEquiv_apply, PiTensorProduct.map_tprod,
      tensorDirectSumFreeEquiv_tprod_apply]
    rfl
  exact LinearMap.congr_fun hMap z

end CommunicationSuperstep

/-! ### Tensor product of superstep sequences and linear BSP algorithms -/

namespace SuperstepSeq

/-- Equality of input and output index families extracted from an empty `SuperstepSeq`. -/
theorem nilIndexEq {R : Type u} [CommRing R] {P : Type u} {I₁ I₂ : P → Type u} :
    SuperstepSeq R P [] I₁ I₂ → I₁ = I₂
  | .nil => rfl

private theorem nil_eq {R : Type u} [CommRing R] {P : Type u} {I : P → Type u} :
    (seq : SuperstepSeq R P [] I I) → seq = .nil
  | .nil => rfl

/-- Intermediate local index family of a `.computation :: ks` superstep sequence. -/
def compMid {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₃ : P → Type u} : SuperstepSeq R P (.computation :: ks) I₁ I₃ → (P → Type u)
  | .comp (I₂ := I₂) _ _ => I₂

/-- Leading computation superstep of a `.computation :: ks` superstep sequence. -/
def compHead {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₃ : P → Type u} :
    (seq : SuperstepSeq R P (.computation :: ks) I₁ I₃) →
      ComputationSuperstep R P I₁ (compMid seq)
  | .comp step _ => step

/-- Remaining superstep sequence after the leading computation superstep. -/
def compTail {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₃ : P → Type u} :
    (seq : SuperstepSeq R P (.computation :: ks) I₁ I₃) →
      SuperstepSeq R P ks (compMid seq) I₃
  | .comp _ rest => rest

private theorem comp_eta {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₃ : P → Type u} :
    (seq : SuperstepSeq R P (.computation :: ks) I₁ I₃) →
      seq = .comp (compHead seq) (compTail seq)
  | .comp _ _ => rfl

/-- Leading communication superstep of a `.communication :: ks` superstep sequence. -/
def commHead {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₂ : P → Type u} :
    SuperstepSeq R P (.communication :: ks) I₁ I₂ → CommunicationSuperstep P I₁
  | .comm step _ => step

/-- Remaining superstep sequence after the leading communication superstep. -/
def commTail {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₂ : P → Type u} :
    SuperstepSeq R P (.communication :: ks) I₁ I₂ → SuperstepSeq R P ks I₁ I₂
  | .comm _ rest => rest

private theorem comm_eta {R : Type u} [CommRing R] {P : Type u} {ks : List SuperstepKind}
    {I₁ I₂ : P → Type u} :
    (seq : SuperstepSeq R P (.communication :: ks) I₁ I₂) →
      seq = .comm (commHead seq) (commTail seq)
  | .comm _ _ => rfl

/-- Indexed tensor product of a family of superstep sequences sharing the schedule `ks`, combining
computation supersteps via `ComputationSuperstep.piTensor` and communication supersteps via
`CommunicationSuperstep.piTensor`. -/
noncomputable def piTensor {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u} :
    {ks : List SuperstepKind} → {Iin Iout : (l : ι) → P l → Type u} →
      ((l : ι) → SuperstepSeq R (P l) ks (Iin l) (Iout l)) →
      SuperstepSeq R ((l : ι) → P l) ks (fun s ↦ (l : ι) → Iin l (s l))
        (fun s ↦ (l : ι) → Iout l (s l))
  | [], Iin, Iout, seq =>
    have hEq : (fun s : (l : ι) → P l ↦ (l : ι) → Iin l (s l)) =
        (fun s ↦ (l : ι) → Iout l (s l)) := by
      have h : Iin = Iout := funext fun l ↦ nilIndexEq (seq l)
      rw [h]
    hEq ▸ .nil
  | .computation :: _, _, _, seq =>
    .comp (ComputationSuperstep.piTensor fun l ↦ compHead (seq l))
      (piTensor fun l ↦ compTail (seq l))
  | .communication :: _, _, _, seq =>
    .comm (CommunicationSuperstep.piTensor fun l ↦ commHead (seq l))
      (piTensor fun l ↦ commTail (seq l))

/-- `SuperstepSeq.piTensor` of empty superstep sequences is `SuperstepSeq.nil`. -/
@[simp]
theorem piTensor_nil {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {I : (l : ι) → P l → Type u} :
    SuperstepSeq.piTensor (fun l : ι ↦ (SuperstepSeq.nil : SuperstepSeq R (P l) [] (I l) (I l))) =
      SuperstepSeq.nil := by
  dsimp [piTensor]

/-- `SuperstepSeq.piTensor` on `.comp` steps combines the head computation supersteps and
recursively tensors the remaining sequences. -/
@[simp]
theorem piTensor_comp {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {ks : List SuperstepKind} {I₁ I₂ I₃ : (l : ι) → P l → Type u}
    (step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (I₂ l))
    (rest : (l : ι) → SuperstepSeq R (P l) ks (I₂ l) (I₃ l)) :
    SuperstepSeq.piTensor (fun l ↦ SuperstepSeq.comp (step l) (rest l)) =
      SuperstepSeq.comp (ComputationSuperstep.piTensor step) (SuperstepSeq.piTensor rest) := rfl

/-- `SuperstepSeq.piTensor` on `.comm` steps combines the head communication supersteps and
recursively tensors the remaining sequences. -/
@[simp]
theorem piTensor_comm {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {ks : List SuperstepKind} {I₁ I₂ : (l : ι) → P l → Type u}
    (step : (l : ι) → CommunicationSuperstep (P l) (I₁ l))
    (rest : (l : ι) → SuperstepSeq R (P l) ks (I₁ l) (I₂ l)) :
    SuperstepSeq.piTensor (fun l ↦ SuperstepSeq.comm (step l) (rest l)) =
      SuperstepSeq.comm (CommunicationSuperstep.piTensor step) (SuperstepSeq.piTensor rest) := rfl

/-- `SuperstepSeq.piTensor` commutes with sequential concatenation `SuperstepSeq.append`. -/
theorem piTensor_append {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {ks₁ ks₂ : List SuperstepKind} {I₁ I₂ I₃ : (l : ι) → P l → Type u}
    (seq₁ : (l : ι) → SuperstepSeq R (P l) ks₁ (I₁ l) (I₂ l))
    (seq₂ : (l : ι) → SuperstepSeq R (P l) ks₂ (I₂ l) (I₃ l)) :
    SuperstepSeq.piTensor (fun l ↦ (seq₁ l).append (seq₂ l)) =
      (SuperstepSeq.piTensor seq₁).append (SuperstepSeq.piTensor seq₂) := by
  induction ks₁ generalizing I₁ with
  | nil =>
    have hI : I₁ = I₂ := funext fun l ↦ nilIndexEq (seq₁ l)
    subst hI
    have hSeq : seq₁ = fun _ ↦ .nil := funext fun l ↦ nil_eq (seq₁ l)
    subst hSeq; simp
  | cons k ks ih =>
    cases k with
    | computation =>
      let Imid : (l : ι) → P l → Type u := fun l ↦ compMid (seq₁ l)
      let step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (Imid l) := fun l ↦ compHead (seq₁ l)
      let rest : (l : ι) → SuperstepSeq R (P l) ks (Imid l) (I₂ l) := fun l ↦ compTail (seq₁ l)
      have hSeq : seq₁ = fun l ↦ .comp (step l) (rest l) := funext fun l ↦ comp_eta (seq₁ l)
      rw [hSeq]; exact congrArg (SuperstepSeq.comp (ComputationSuperstep.piTensor step)) (ih rest)
    | communication =>
      let step : (l : ι) → CommunicationSuperstep (P l) (I₁ l) := fun l ↦ commHead (seq₁ l)
      let rest : (l : ι) → SuperstepSeq R (P l) ks (I₁ l) (I₂ l) := fun l ↦ commTail (seq₁ l)
      have hSeq : seq₁ = fun l ↦ .comm (step l) (rest l) := funext fun l ↦ comm_eta (seq₁ l)
      rw [hSeq]; exact congrArg (SuperstepSeq.comm (CommunicationSuperstep.piTensor step)) (ih rest)

/-- `SuperstepSeq.piTensor` commutes with uniform schedule padding `SuperstepSeq.padScheduleTo`. -/
theorem piTensor_padScheduleTo {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {ks ks' : List SuperstepKind} {I₁ I₂ : (l : ι) → P l → Type u}
    (emb : ScheduleEmbedding ks ks')
    (seq : (l : ι) → SuperstepSeq R (P l) ks (I₁ l) (I₂ l)) :
    SuperstepSeq.piTensor (fun l ↦ (seq l).padScheduleTo emb) =
      (SuperstepSeq.piTensor seq).padScheduleTo emb := by
  induction emb generalizing I₁ with
  | nil =>
    have hI : I₁ = I₂ := funext fun l ↦ nilIndexEq (seq l)
    subst hI
    have hSeq : seq = fun _ ↦ .nil := funext fun l ↦ nil_eq (seq l)
    subst hSeq
    have hPad :
        (fun l : ι ↦ (SuperstepSeq.nil : SuperstepSeq R (P l) [] (I₁ l) (I₁ l)).padScheduleTo
          .nil) = fun l ↦ SuperstepSeq.nil := rfl
    rw [hPad, piTensor_nil]; rfl
  | skip k emb' ih =>
    cases k with
    | computation =>
      have hSkip : (fun l ↦ (seq l).padScheduleTo (.skip .computation emb')) =
          fun l ↦ SuperstepSeq.comp ComputationSuperstep.id ((seq l).padScheduleTo emb') := rfl
      rw [hSkip, piTensor_comp, ComputationSuperstep.piTensor_id, ih]; rfl
    | communication =>
      have hSkip : (fun l ↦ (seq l).padScheduleTo (.skip .communication emb')) =
          fun l ↦ SuperstepSeq.comm CommunicationSuperstep.id ((seq l).padScheduleTo emb') := rfl
      rw [hSkip, piTensor_comm, CommunicationSuperstep.piTensor_id, ih]; rfl
  | keep k emb' ih =>
    cases k with
    | computation =>
      let Imid : (l : ι) → P l → Type u := fun l ↦ compMid (seq l)
      let step : (l : ι) → ComputationSuperstep R (P l) (I₁ l) (Imid l) := fun l ↦ compHead (seq l)
      let rest : (l : ι) → SuperstepSeq R (P l) _ (Imid l) (I₂ l) := fun l ↦ compTail (seq l)
      have hSeq : seq = fun l ↦ .comp (step l) (rest l) := funext fun l ↦ comp_eta (seq l)
      rw [hSeq]
      have hKeep :
          (fun l ↦ (SuperstepSeq.comp (step l) (rest l)).padScheduleTo (.keep .computation emb')) =
            fun l ↦ SuperstepSeq.comp (step l) ((rest l).padScheduleTo emb') := rfl
      rw [hKeep, piTensor_comp, piTensor_comp, ih]; rfl
    | communication =>
      let step : (l : ι) → CommunicationSuperstep (P l) (I₁ l) := fun l ↦ commHead (seq l)
      let rest : (l : ι) → SuperstepSeq R (P l) _ (I₁ l) (I₂ l) := fun l ↦ commTail (seq l)
      have hSeq : seq = fun l ↦ .comm (step l) (rest l) := funext fun l ↦ comm_eta (seq l)
      rw [hSeq]
      have hKeep : (fun l ↦
            (SuperstepSeq.comm (step l) (rest l)).padScheduleTo (.keep .communication emb')) =
          fun l ↦ SuperstepSeq.comm (step l) ((rest l).padScheduleTo emb') := rfl
      rw [hKeep, piTensor_comm, piTensor_comm, ih]; rfl

/-- Direct-sum commutativity of `SuperstepSeq.piTensor`: executing `(piTensor seq).directSumMap`
after `tensorDirectSumFreeEquiv` equals applying
`PiTensorProduct.map (fun l ↦ (seq l).directSumMap)` before `tensorDirectSumFreeEquiv`. -/
theorem directSumMap_piTensor {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] {P : ι → Type u}
    {ks : List SuperstepKind} {Iin Iout : (l : ι) → P l → Type u}
    (seq : (l : ι) → SuperstepSeq R (P l) ks (Iin l) (Iout l))
    (z : ⨂[R] l : ι, ⨁ s_l : P l, (Iin l s_l →₀ R)) :
    (SuperstepSeq.piTensor seq).directSumMap (tensorDirectSumFreeEquiv R Iin z) =
      tensorDirectSumFreeEquiv R Iout (PiTensorProduct.map (fun l ↦ (seq l).directSumMap) z) := by
  induction ks generalizing Iin with
  | nil =>
    have hI : Iin = Iout := funext fun l ↦ nilIndexEq (seq l)
    subst hI
    have hSeq : seq = fun _ ↦ .nil := funext fun l ↦ nil_eq (seq l)
    subst hSeq
    rw [piTensor_nil, directSumMap_nil, LinearMap.id_apply]
    have hNil :
        (fun l : ι ↦
            (SuperstepSeq.nil : SuperstepSeq R (P l) [] (Iin l) (Iin l)).directSumMap) =
          fun _ ↦ LinearMap.id := rfl
    rw [hNil, piTensorMap_id, LinearMap.id_apply]
  | cons k ks ih =>
    cases k with
    | computation =>
      let Imid : (l : ι) → P l → Type u := fun l ↦ compMid (seq l)
      let step : (l : ι) → ComputationSuperstep R (P l) (Iin l) (Imid l) := fun l ↦ compHead (seq l)
      let rest : (l : ι) → SuperstepSeq R (P l) ks (Imid l) (Iout l) := fun l ↦ compTail (seq l)
      have hSeq : seq = fun l ↦ .comp (step l) (rest l) := funext fun l ↦ comp_eta (seq l)
      rw [hSeq, piTensor_comp, directSumMap_comp, LinearMap.comp_apply,
        ComputationSuperstep.directSumMap_piTensor, ih]
      simp [piTensorMap_comp_apply]
    | communication =>
      let step : (l : ι) → CommunicationSuperstep (P l) (Iin l) := fun l ↦ commHead (seq l)
      let rest : (l : ι) → SuperstepSeq R (P l) ks (Iin l) (Iout l) := fun l ↦ commTail (seq l)
      have hSeq : seq = fun l ↦ .comm (step l) (rest l) := funext fun l ↦ comm_eta (seq l)
      rw [hSeq, piTensor_comm, directSumMap_comm, LinearMap.comp_apply, LinearEquiv.coe_coe,
        CommunicationSuperstep.directSumEquiv_piTensor R, ih]
      simp [piTensorMap_comp_apply]

end SuperstepSeq

namespace LinearBSPAlgorithm

/-- Indexed tensor product of a family of linear BSP algorithms `A l` sharing a superstep schedule
`ks`, combining input/output distributions via `Distribution.piTensor` and superstep sequences via
`SuperstepSeq.piTensor` over the product processor grid `(l : ι) → P l`. -/
noncomputable def piTensor {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    LinearBSPAlgorithm R ((l : ι) → P l) ks ((l : ι) → Ix l) ((l : ι) → Iy l) where
  Iin s := (l : ι) → (A l).Iin (s l)
  Iout s := (l : ι) → (A l).Iout (s l)
  inDistr := Distribution.piTensor (fun l ↦ (A l).inDistr)
  outDistr := Distribution.piTensor (fun l ↦ (A l).outDistr)
  steps := SuperstepSeq.piTensor (fun l ↦ (A l).steps)

/-- Input local index family of `LinearBSPAlgorithm.piTensor`. -/
@[simp]
theorem piTensor_Iin {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) (s : (l : ι) → P l) :
    (LinearBSPAlgorithm.piTensor A).Iin s = ((l : ι) → (A l).Iin (s l)) := rfl

/-- Output local index family of `LinearBSPAlgorithm.piTensor`. -/
@[simp]
theorem piTensor_Iout {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) (s : (l : ι) → P l) :
    (LinearBSPAlgorithm.piTensor A).Iout s = ((l : ι) → (A l).Iout (s l)) := rfl

/-- Input distribution of `LinearBSPAlgorithm.piTensor`. -/
@[simp]
theorem piTensor_inDistr {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensor A).inDistr = Distribution.piTensor (fun l ↦ (A l).inDistr) := rfl

/-- Output distribution of `LinearBSPAlgorithm.piTensor`. -/
@[simp]
theorem piTensor_outDistr {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensor A).outDistr = Distribution.piTensor (fun l ↦ (A l).outDistr) := rfl

/-- Superstep sequence of `LinearBSPAlgorithm.piTensor`. -/
@[simp]
theorem piTensor_steps {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensor A).steps = SuperstepSeq.piTensor (fun l ↦ (A l).steps) := rfl

/-- Global `R`-linear map of `LinearBSPAlgorithm.piTensor A` equals the indexed tensor product of
`(A l).globalLinearMap` transported across `freePiTensorEquiv`. -/
theorem piTensor_globalLinearMap {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensor A).globalLinearMap =
      (freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ (A l).globalLinearMap) ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := (freePiTensorEquiv R Ix).surjective x
  rw [globalLinearMap_def]
  change ((Distribution.piTensor fun l ↦ (A l).outDistr).directSumEquiv R)
      ((SuperstepSeq.piTensor fun l ↦ (A l).steps).directSumMap
        (((Distribution.piTensor fun l ↦ (A l).inDistr).directSumEquiv R).symm
          (freePiTensorEquiv R Ix w))) = _
  rw [Distribution.piTensor_directSumEquiv_symm_freePiTensorEquiv,
    SuperstepSeq.directSumMap_piTensor,
    Distribution.piTensor_directSumEquiv_tensorDirectSumFreeEquiv,
    piTensorMap_comp_apply, piTensorMap_comp_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.comp_assoc]
  have hGlobal :
      (fun l ↦ ((A l).outDistr.directSumEquiv R).toLinearMap ∘ₗ
          ((A l).steps.directSumMap ∘ₗ ((A l).inDistr.directSumEquiv R).symm.toLinearMap)) =
        fun l ↦ (A l).globalLinearMap :=
    funext fun l ↦ (A l).globalLinearMap_def.symm
  rw [hGlobal]

/-- Concrete processor-wise execution `(LinearBSPAlgorithm.piTensor A).runGlobal` on
`freePiTensorEquiv R Ix w` equals `freePiTensorEquiv R Iy` of the tensor product of
`(A l).globalLinearMap`. -/
theorem piTensor_runGlobal_freePiTensorEquiv {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} [Fintype ((l : ι) → P l)] {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l))
    (w : ⨂[R] l : ι, (Ix l →₀ R)) :
    (LinearBSPAlgorithm.piTensor A).runGlobal (freePiTensorEquiv R Ix w) =
      freePiTensorEquiv R Iy (PiTensorProduct.map (fun l ↦ (A l).globalLinearMap) w) := by
  rw [runGlobal_eq_globalLinearMap, piTensor_globalLinearMap]
  simp

/-- If each linear BSP algorithm `A l` computes `f l`, then `LinearBSPAlgorithm.piTensor A`
computes the indexed tensor product of `f` transported across `freePiTensorEquiv`. -/
theorem piTensor_computes {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    {A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)}
    {f : (l : ι) → (Ix l →₀ R) →ₗ[R] (Iy l →₀ R)}
    (hf : ∀ l, (A l).Computes (f l)) :
    (LinearBSPAlgorithm.piTensor A).Computes
      ((freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map f ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap) := by
  rw [computes_iff, piTensor_globalLinearMap]
  have hEq : (fun l ↦ (A l).globalLinearMap) = f :=
    funext fun l ↦ (computes_iff (A l) (f l)).mp (hf l)
  rw [hEq]

/-- On finite factor index sets, `LinearBSPAlgorithm.piTensor A` induces on finite arrays the
indexed tensor product of `(A l).globalArrayLinearMap` transported across
`PiTensorProduct.piFunEquiv`. -/
theorem piTensor_globalArrayLinearMap {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    [∀ l, Finite (Ix l)] [∀ l, Finite (Iy l)]
    (A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensor A).globalArrayLinearMap =
      (PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ (A l).globalArrayLinearMap) ∘ₗ
        (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap := by
  have hMap :
      (LinearBSPAlgorithm.piTensor A).globalArrayLinearMap ∘ₗ
          (freeToArrayEquiv R ((l : ι) → Ix l)).toLinearMap ∘ₗ
          (freePiTensorEquiv R Ix).toLinearMap =
        ((PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ (A l).globalArrayLinearMap) ∘ₗ
          (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap) ∘ₗ
          (freeToArrayEquiv R ((l : ι) → Ix l)).toLinearMap ∘ₗ
          (freePiTensorEquiv R Ix).toLinearMap := by
    ext x k
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, globalArrayLinearMap_freeToArrayEquiv]
    rw [piTensor_globalLinearMap]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      PiTensorProduct.map_tprod, freeToArrayEquiv_freePiTensorEquiv, PiTensorProduct.congr_tprod,
      LinearEquiv.symm_apply_apply, globalArrayLinearMap_freeToArrayEquiv]
  refine LinearMap.ext fun X ↦ ?_
  obtain ⟨y, rfl⟩ := (freeToArrayEquiv R ((l : ι) → Ix l)).surjective X
  obtain ⟨z, rfl⟩ := (freePiTensorEquiv R Ix).surjective y
  exact LinearMap.congr_fun hMap z

/-- If each linear BSP algorithm `A l` computes the array linear map `F l` on finite factor index
sets, then `LinearBSPAlgorithm.piTensor A` computes the indexed tensor product of `F` transported
across `PiTensorProduct.piFunEquiv`. -/
theorem piTensor_computesOnArrays {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : List SuperstepKind} {Ix Iy : ι → Type u}
    [∀ l, Finite (Ix l)] [∀ l, Finite (Iy l)]
    {A : (l : ι) → LinearBSPAlgorithm R (P l) ks (Ix l) (Iy l)}
    {F : (l : ι) → (Ix l → R) →ₗ[R] (Iy l → R)}
    (hF : ∀ l, (A l).ComputesOnArrays (F l)) :
    (LinearBSPAlgorithm.piTensor A).ComputesOnArrays
      ((PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
        PiTensorProduct.map F ∘ₗ
        (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap) := by
  rw [computesOnArrays_iff, piTensor_globalArrayLinearMap]
  have hEq : (fun l ↦ (A l).globalArrayLinearMap) = F :=
    funext fun l ↦ (computesOnArrays_iff (A l) (F l)).mp (hF l)
  rw [hEq]

/-- Compatibility of intermediate local index families for `LinearBSPAlgorithm.piTensor` under
sequential composition. -/
theorem piTensor_seqComp_Iout_eq_Iin {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : ι → Type u}
    {A₁ : (l : ι) → LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l)}
    {A₂ : (l : ι) → LinearBSPAlgorithm R (P l) ks₂ (Iy l) (Iz l)}
    (hI : ∀ l, (A₁ l).Iout = (A₂ l).Iin) :
    (LinearBSPAlgorithm.piTensor A₁).Iout = (LinearBSPAlgorithm.piTensor A₂).Iin :=
  funext fun s ↦ congrArg (fun F : (l : ι) → P l → Type u ↦ (l : ι) → F l (s l)) (funext hI)

private theorem piTensor_seqComp_distr_aux {ι : Type u} {P : ι → Type u} {Iy : ι → Type u}
    {Iout₁ Iin₂ : (l : ι) → P l → Type u}
    {outD₁ : (l : ι) → Distribution (P l) (Iout₁ l) (Iy l)}
    {inD₂ : (l : ι) → Distribution (P l) (Iin₂ l) (Iy l)}
    (hI : ∀ l, Iout₁ l = Iin₂ l)
    (hD : ∀ l, hI l ▸ outD₁ l = inD₂ l)
    (hPi : (fun s : (l : ι) → P l ↦ (l : ι) → Iout₁ l (s l)) =
      fun s ↦ (l : ι) → Iin₂ l (s l)) :
    hPi ▸ Distribution.piTensor outD₁ = Distribution.piTensor inD₂ := by
  have hI_eq : Iout₁ = Iin₂ := funext hI
  subst hI_eq
  have hD_eq : outD₁ = inD₂ := by
    funext l
    have hl : hI l = rfl := Subsingleton.elim _ _
    simpa [hl] using hD l
  subst hD_eq
  have hPi_rfl : hPi = rfl := Subsingleton.elim _ _
  rw [hPi_rfl]

/-- Compatibility of intermediate distributions for `LinearBSPAlgorithm.piTensor` under sequential
composition. -/
theorem piTensor_seqComp_outDistr_eq_inDistr {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : ι → Type u}
    {A₁ : (l : ι) → LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l)}
    {A₂ : (l : ι) → LinearBSPAlgorithm R (P l) ks₂ (Iy l) (Iz l)}
    (hI : ∀ l, (A₁ l).Iout = (A₂ l).Iin)
    (hD : ∀ l, hI l ▸ (A₁ l).outDistr = (A₂ l).inDistr) :
    piTensor_seqComp_Iout_eq_Iin hI ▸ (LinearBSPAlgorithm.piTensor A₁).outDistr =
      (LinearBSPAlgorithm.piTensor A₂).inDistr :=
  piTensor_seqComp_distr_aux hI hD (piTensor_seqComp_Iout_eq_Iin hI)

private theorem piTensor_seqComp_aux {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : ι → Type u}
    (Iin₁ Iout₁ Iin₂ Iout₂ : (l : ι) → P l → Type u)
    (inD₁ : (l : ι) → Distribution (P l) (Iin₁ l) (Ix l))
    (outD₁ : (l : ι) → Distribution (P l) (Iout₁ l) (Iy l))
    (inD₂ : (l : ι) → Distribution (P l) (Iin₂ l) (Iy l))
    (outD₂ : (l : ι) → Distribution (P l) (Iout₂ l) (Iz l))
    (steps₁ : (l : ι) → SuperstepSeq R (P l) ks₁ (Iin₁ l) (Iout₁ l))
    (steps₂ : (l : ι) → SuperstepSeq R (P l) ks₂ (Iin₂ l) (Iout₂ l))
    (hI : ∀ l, Iout₁ l = Iin₂ l)
    (hD : ∀ l, hI l ▸ outD₁ l = inD₂ l)
    (hPi : (fun s : (l : ι) → P l ↦ (l : ι) → Iout₁ l (s l)) =
      fun s ↦ (l : ι) → Iin₂ l (s l))
    (hDPi : hPi ▸ Distribution.piTensor outD₁ = Distribution.piTensor inD₂) :
    LinearBSPAlgorithm.piTensor
        (fun l ↦ (⟨Iin₁ l, Iout₁ l, inD₁ l, outD₁ l, steps₁ l⟩ :
          LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l)).seqComp
          ⟨Iin₂ l, Iout₂ l, inD₂ l, outD₂ l, steps₂ l⟩ (hI l) (hD l)) =
      (LinearBSPAlgorithm.piTensor (fun l ↦ ⟨Iin₁ l, Iout₁ l, inD₁ l, outD₁ l, steps₁ l⟩)).seqComp
        (LinearBSPAlgorithm.piTensor (fun l ↦ ⟨Iin₂ l, Iout₂ l, inD₂ l, outD₂ l, steps₂ l⟩))
        hPi hDPi := by
  have hI_eq : Iout₁ = Iin₂ := funext hI
  subst hI_eq
  have hD_eq : outD₁ = inD₂ := by
    funext l
    have hl : hI l = rfl := Subsingleton.elim _ _
    simpa [hl] using hD l
  subst hD_eq
  have hI_rfl : ∀ l, hI l = rfl := fun _ ↦ Subsingleton.elim _ _
  have hPi_rfl : hPi = rfl := Subsingleton.elim _ _
  have hSeqEq :
      (fun l ↦ (⟨Iin₁ l, Iout₁ l, inD₁ l, outD₁ l, steps₁ l⟩ :
          LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l)).seqComp
          ⟨Iout₁ l, Iout₂ l, outD₁ l, outD₂ l, steps₂ l⟩ (hI l) (hD l)) =
        fun l ↦ ⟨Iin₁ l, Iout₂ l, inD₁ l, outD₂ l, (steps₁ l).append (steps₂ l)⟩ := by
    funext l; rw [hI_rfl l]; rfl
  rw [hSeqEq]
  subst hPi_rfl
  exact congrArg (LinearBSPAlgorithm.mk _ _ _ _) (SuperstepSeq.piTensor_append steps₁ steps₂)

/-- `LinearBSPAlgorithm.piTensor` commutes with sequential composition `LinearBSPAlgorithm.seqComp`.
-/
theorem piTensor_seqComp {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : ι → Type u}
    (A₁ : (l : ι) → LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l))
    (A₂ : (l : ι) → LinearBSPAlgorithm R (P l) ks₂ (Iy l) (Iz l))
    (hI : ∀ l, (A₁ l).Iout = (A₂ l).Iin)
    (hD : ∀ l, hI l ▸ (A₁ l).outDistr = (A₂ l).inDistr) :
    LinearBSPAlgorithm.piTensor (fun l ↦ (A₁ l).seqComp (A₂ l) (hI l) (hD l)) =
      (LinearBSPAlgorithm.piTensor A₁).seqComp (LinearBSPAlgorithm.piTensor A₂)
        (piTensor_seqComp_Iout_eq_Iin hI) (piTensor_seqComp_outDistr_eq_inDistr hI hD) :=
  piTensor_seqComp_aux (fun l ↦ (A₁ l).Iin) (fun l ↦ (A₁ l).Iout)
    (fun l ↦ (A₂ l).Iin) (fun l ↦ (A₂ l).Iout) (fun l ↦ (A₁ l).inDistr)
    (fun l ↦ (A₁ l).outDistr) (fun l ↦ (A₂ l).inDistr) (fun l ↦ (A₂ l).outDistr)
    (fun l ↦ (A₁ l).steps) (fun l ↦ (A₂ l).steps) hI hD
    (piTensor_seqComp_Iout_eq_Iin hI) (piTensor_seqComp_outDistr_eq_inDistr hI hD)

/-- Global linear map of `LinearBSPAlgorithm.piTensor` of sequentially composed algorithms equals
the sequential composition of their tensor-product global linear maps. -/
theorem piTensor_seqComp_globalLinearMap {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : ι → Type u}
    (A₁ : (l : ι) → LinearBSPAlgorithm R (P l) ks₁ (Ix l) (Iy l))
    (A₂ : (l : ι) → LinearBSPAlgorithm R (P l) ks₂ (Iy l) (Iz l))
    (hI : ∀ l, (A₁ l).Iout = (A₂ l).Iin)
    (hD : ∀ l, hI l ▸ (A₁ l).outDistr = (A₂ l).inDistr) :
    (LinearBSPAlgorithm.piTensor (fun l ↦ (A₁ l).seqComp (A₂ l) (hI l) (hD l))).globalLinearMap =
      (LinearBSPAlgorithm.piTensor A₂).globalLinearMap ∘ₗ
        (LinearBSPAlgorithm.piTensor A₁).globalLinearMap := by
  rw [piTensor_seqComp, seqComp_globalLinearMap]

/-- Indexed tensor product of linear BSP algorithms `A l` having heterogeneous schedules `ks l`
embedded into a common schedule `ksCommon` via `emb l : ScheduleEmbedding (ks l) ksCommon`. -/
noncomputable def piTensorPadded {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : ι → List SuperstepKind} {ksCommon : List SuperstepKind}
    {Ix Iy : ι → Type u} (emb : (l : ι) → ScheduleEmbedding (ks l) ksCommon)
    (A : (l : ι) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l)) :
    LinearBSPAlgorithm R ((l : ι) → P l) ksCommon ((l : ι) → Ix l) ((l : ι) → Iy l) :=
  LinearBSPAlgorithm.piTensor (fun l ↦ (A l).padScheduleTo (emb l))

/-- Unfolding identity for `LinearBSPAlgorithm.piTensorPadded`. -/
theorem piTensorPadded_def {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : ι → List SuperstepKind} {ksCommon : List SuperstepKind}
    {Ix Iy : ι → Type u} (emb : (l : ι) → ScheduleEmbedding (ks l) ksCommon)
    (A : (l : ι) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l)) :
    LinearBSPAlgorithm.piTensorPadded emb A =
      LinearBSPAlgorithm.piTensor (fun l ↦ (A l).padScheduleTo (emb l)) := rfl

/-- Global linear map of `LinearBSPAlgorithm.piTensorPadded emb A` equals the indexed tensor
product of `(A l).globalLinearMap`, independent of the schedule embeddings `emb l`. -/
theorem piTensorPadded_globalLinearMap {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : ι → List SuperstepKind} {ksCommon : List SuperstepKind}
    {Ix Iy : ι → Type u} (emb : (l : ι) → ScheduleEmbedding (ks l) ksCommon)
    (A : (l : ι) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l)) :
    (LinearBSPAlgorithm.piTensorPadded emb A).globalLinearMap =
      (freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ (A l).globalLinearMap) ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap := by
  rw [piTensorPadded_def, piTensor_globalLinearMap]; simp

/-- Heterogeneous-schedule tensor theorem: if each `A l` on schedule `ks l` computes `f l` and
`emb l` embeds `ks l` into `ksCommon`, then `LinearBSPAlgorithm.piTensorPadded emb A` computes the
indexed tensor product of `f`. -/
theorem piTensorPadded_computes {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : ι → List SuperstepKind} {ksCommon : List SuperstepKind}
    {Ix Iy : ι → Type u} (emb : (l : ι) → ScheduleEmbedding (ks l) ksCommon)
    {A : (l : ι) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l)}
    {f : (l : ι) → (Ix l →₀ R) →ₗ[R] (Iy l →₀ R)} (hf : ∀ l, (A l).Computes (f l)) :
    (LinearBSPAlgorithm.piTensorPadded emb A).Computes
      ((freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map f ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap) :=
  piTensor_computes fun l ↦ ((A l).padScheduleTo_computes (emb l) (f l)).mpr (hf l)

/-- Heterogeneous-schedule tensor theorem on finite arrays: if each `A l` on schedule `ks l`
computes `F l` on arrays and `emb l` embeds `ks l` into `ksCommon`, then
`LinearBSPAlgorithm.piTensorPadded emb A` computes the indexed tensor product of `F` on arrays. -/
theorem piTensorPadded_computesOnArrays {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {P : ι → Type u} {ks : ι → List SuperstepKind} {ksCommon : List SuperstepKind}
    {Ix Iy : ι → Type u} [∀ l, Finite (Ix l)] [∀ l, Finite (Iy l)]
    (emb : (l : ι) → ScheduleEmbedding (ks l) ksCommon)
    {A : (l : ι) → LinearBSPAlgorithm R (P l) (ks l) (Ix l) (Iy l)}
    {F : (l : ι) → (Ix l → R) →ₗ[R] (Iy l → R)} (hF : ∀ l, (A l).ComputesOnArrays (F l)) :
    (LinearBSPAlgorithm.piTensorPadded emb A).ComputesOnArrays
      ((PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
        PiTensorProduct.map F ∘ₗ
        (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap) :=
  piTensor_computesOnArrays fun l ↦ ((A l).padScheduleTo_computesOnArrays (emb l) (F l)).mpr (hF l)
end LinearBSPAlgorithm

/-! ### Rank-`d` processor-grid specialization and multi-dimensional cyclic benchmark -/

/-- Specialization of `LinearBSPAlgorithm.piTensor` to `d` linear BSP algorithms over `Fin (p l)`
processors, producing a linear BSP algorithm over the `d`-dimensional processor grid
`(l : Fin d) → Fin (p l)`. -/
noncomputable def rankDTensorBSP {R : Type} [CommRing R] {d : ℕ} {p : Fin d → ℕ}
    {ks : List SuperstepKind} {Ix Iy : Fin d → Type}
    (A : (l : Fin d) → LinearBSPAlgorithm R (Fin (p l)) ks (Ix l) (Iy l)) :
    LinearBSPAlgorithm R ((l : Fin d) → Fin (p l)) ks ((l : Fin d) → Ix l)
      ((l : Fin d) → Iy l) :=
  LinearBSPAlgorithm.piTensor A

/-- Unfolding identity for `rankDTensorBSP`. -/
theorem rankDTensorBSP_def {R : Type} [CommRing R] {d : ℕ} {p : Fin d → ℕ}
    {ks : List SuperstepKind} {Ix Iy : Fin d → Type}
    (A : (l : Fin d) → LinearBSPAlgorithm R (Fin (p l)) ks (Ix l) (Iy l)) :
    rankDTensorBSP A = LinearBSPAlgorithm.piTensor A := rfl

/-- Global free-module linear map computed by `rankDTensorBSP`. -/
theorem rankDTensorBSP_globalLinearMap {R : Type} [CommRing R] {d : ℕ} {p : Fin d → ℕ}
    {ks : List SuperstepKind} {Ix Iy : Fin d → Type}
    (A : (l : Fin d) → LinearBSPAlgorithm R (Fin (p l)) ks (Ix l) (Iy l)) :
    (rankDTensorBSP A).globalLinearMap =
      (freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map (fun l ↦ (A l).globalLinearMap) ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap :=
  LinearBSPAlgorithm.piTensor_globalLinearMap A

/-- Free-module correctness of `rankDTensorBSP` when each factor `A l` computes `f l`. -/
theorem rankDTensorBSP_computes {R : Type} [CommRing R] {d : ℕ} {p : Fin d → ℕ}
    {ks : List SuperstepKind} {Ix Iy : Fin d → Type}
    {A : (l : Fin d) → LinearBSPAlgorithm R (Fin (p l)) ks (Ix l) (Iy l)}
    {f : (l : Fin d) → (Ix l →₀ R) →ₗ[R] (Iy l →₀ R)} (hf : ∀ l, (A l).Computes (f l)) :
    (rankDTensorBSP A).Computes
      ((freePiTensorEquiv R Iy).toLinearMap ∘ₗ
        PiTensorProduct.map f ∘ₗ
        (freePiTensorEquiv R Ix).symm.toLinearMap) :=
  LinearBSPAlgorithm.piTensor_computes hf

/-- Finite-array correctness of `rankDTensorBSP` when each factor `A l` computes `F l`. -/
theorem rankDTensorBSP_computesOnArrays {R : Type} [CommRing R] {d : ℕ} {p : Fin d → ℕ}
    {ks : List SuperstepKind} {Ix Iy : Fin d → Type} [∀ l, Finite (Ix l)] [∀ l, Finite (Iy l)]
    {A : (l : Fin d) → LinearBSPAlgorithm R (Fin (p l)) ks (Ix l) (Iy l)}
    {F : (l : Fin d) → (Ix l → R) →ₗ[R] (Iy l → R)} (hF : ∀ l, (A l).ComputesOnArrays (F l)) :
    (rankDTensorBSP A).ComputesOnArrays
      ((PiTensorProduct.piFunEquiv Iy).toLinearMap ∘ₗ
        PiTensorProduct.map F ∘ₗ
        (PiTensorProduct.piFunEquiv Ix).symm.toLinearMap) :=
  LinearBSPAlgorithm.piTensor_computesOnArrays hF

/-- Concrete `d`-dimensional linear BSP algorithm obtained as `rankDTensorBSP` of
`cyclicScaleTransposeBSP` across a `d`-dimensional processor grid `(l : Fin d) → Fin (p l)` with
`rankDCyclicDistribution`. -/
noncomputable def rankDCyclicScaleTransposeBSP (R : Type) [CommRing R] {d : ℕ}
    (p : Fin d → ℕ) (hp : ∀ l, 0 < p l) (α : (l : Fin d) → Fin (p l) → R) :
    LinearBSPAlgorithm R ((l : Fin d) → Fin (p l)) [.computation, .communication]
      ((l : Fin d) → Fin (p l * p l)) ((l : Fin d) → Fin (p l * p l)) :=
  rankDTensorBSP (fun l ↦ cyclicScaleTransposeBSP R (p l) (hp l) (α l))

/-- Input and output distributions of `rankDCyclicScaleTransposeBSP` coincide with
`rankDCyclicDistribution`. -/
theorem rankDCyclicScaleTransposeBSP_distr (R : Type) [CommRing R] {d : ℕ}
    (p : Fin d → ℕ) (hp : ∀ l, 0 < p l) (α : (l : Fin d) → Fin (p l) → R) :
    (rankDCyclicScaleTransposeBSP R p hp α).inDistr =
        rankDCyclicDistribution (fun l ↦ p l * p l) p hp (fun l ↦ ⟨p l, rfl⟩) ∧
      (rankDCyclicScaleTransposeBSP R p hp α).outDistr =
        rankDCyclicDistribution (fun l ↦ p l * p l) p hp (fun l ↦ ⟨p l, rfl⟩) :=
  ⟨rfl, rfl⟩

/-- Explicit global basis action of `rankDCyclicScaleTransposeBSP`: each global basis vector
indexed by `l ↦ φ_l(s_l, k_l)` is scaled by `∏ l, α l (s l)` and routed to the transposed cyclic
slot `l ↦ φ_l(k_l, s_l)`. -/
theorem rankDCyclicScaleTransposeBSP_globalLinearMap_single (R : Type) [CommRing R] {d : ℕ}
    (p : Fin d → ℕ) (hp : ∀ l, 0 < p l) (α : (l : Fin d) → Fin (p l) → R)
    (s : (l : Fin d) → Fin (p l)) (k : (l : Fin d) → Fin (p l * p l / p l)) :
    let φ := rankDCyclicDistribution (fun l ↦ p l * p l) p hp (fun l ↦ ⟨p l, rfl⟩)
    let heq : ∀ l, p l * p l / p l = p l := fun l ↦ Nat.mul_div_cancel (p l) (hp l)
    (rankDCyclicScaleTransposeBSP R p hp α).globalLinearMap (Finsupp.single (φ.compMap s k) 1) =
      Finsupp.single
        (φ.compMap (fun l ↦ finCongr (heq l) (k l)) (fun l ↦ (finCongr (heq l)).symm (s l)))
        (∏ l, α l (s l)) := by
  intro φ heq
  change (rankDTensorBSP (fun l ↦ cyclicScaleTransposeBSP R (p l) (hp l) (α l))).globalLinearMap
      (Finsupp.single (φ.compMap s k) 1) = _
  rw [rankDTensorBSP_globalLinearMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, freePiTensorEquiv_symm_single, one_smul,
    PiTensorProduct.map_tprod]
  have hFactor :
      (fun l ↦ (cyclicScaleTransposeBSP R (p l) (hp l) (α l)).globalLinearMap
          (Finsupp.single (φ.compMap s k l) 1)) =
        fun l ↦ Finsupp.single
          ((cyclicDistribution (p l * p l) (p l) (hp l) ⟨p l, rfl⟩).compMap
            (finCongr (heq l) (k l)) ((finCongr (heq l)).symm (s l)))
          (α l (s l)) := by
    ext l : 1
    have hComp : φ.compMap s k l =
        (cyclicDistribution (p l * p l) (p l) (hp l) ⟨p l, rfl⟩).compMap (s l) (k l) := by
      simp [φ, rankDCyclicDistribution_def]
    rw [hComp]
    exact cyclicScaleTransposeBSP_globalLinearMap_single R (p l) (hp l) (α l) (s l) (k l)
  rw [hFactor, freePiTensorEquiv_tprod_single]
  congr 1

end Papers.arxiv_2510_00979
