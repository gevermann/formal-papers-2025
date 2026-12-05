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

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Finsupp.Sigma
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# Linear Bulk Synchronous Parallel Algorithms: Categorical and Algebraic Foundations

This module formalizes the categorical and linear-algebraic foundations of linear Bulk Synchronous
Parallel (BSP) algorithms in Lean with standard axioms, connecting distributed array computations to
free modules, direct sums, products, and indexed tensor products:

1. **Arrays as Vectors and Free-Forgetful Bridges**: Connects `ModuleCat.free R`,
   `CategoryTheory.forget (ModuleCat.{u} R)`, and `ModuleCat.adj R` to `I →₀ R`, finite arrays
   `I → R` (`freeToArrayEquiv`), indexed tensor products `freePiTensorEquiv`, coproduct splittings
   `sigmaFreeEquivDirectSum`, and direct-sum-to-product bridges `directSumEquivPiFree`.
2. **Distributions and Cyclic Distribution**: Formalizes `Distribution P Iloc I` as bijections
   `(Σ s : P, Iloc s) ≃ I`, proves commutativity of the distribution diagram, and constructs
   `cyclicDistribution` with sequential-versus-parallel initialization equivalence (`n = 9, p = 3`).
3. **Computation and Communication Supersteps**: Formalizes `ComputationSuperstep R P I₁ I₂` and
   `CommunicationSuperstep P I`, proving their categorical and product-versus-direct-sum bridges and
   the transfer law `Z^{(ψ(s, k))}[ρ(s, k)] = X^{(s)}[k]`.
4. **Linear BSP Algorithms, Composition, and Padding**: Defines `SuperstepKind`, `SuperstepSeq`,
   `LinearBSPAlgorithm`, `globalLinearMap`, `runGlobal`, `Computes`, `ComputesOnArrays`,
   `seqComp`, `ScheduleEmbedding`, and `padScheduleTo`, plus a concrete `cyclicDistribution`
   instantiation (`cyclicScaleTransposeBSP`).

## Main declarations

- `Papers.arxiv_2510_00979.freeToArrayEquiv`, `Papers.arxiv_2510_00979.freePiTensorEquiv`,
  `Papers.arxiv_2510_00979.sigmaFreeEquivDirectSum`,
  `Papers.arxiv_2510_00979.directSumEquivPiFree`.
- `Papers.arxiv_2510_00979.Distribution`, `Papers.arxiv_2510_00979.cyclicDistribution`.
- `Papers.arxiv_2510_00979.ComputationSuperstep`,
  `Papers.arxiv_2510_00979.CommunicationSuperstep`.
- `Papers.arxiv_2510_00979.SuperstepKind`, `Papers.arxiv_2510_00979.SuperstepSeq`,
  `Papers.arxiv_2510_00979.ScheduleEmbedding`, `Papers.arxiv_2510_00979.LinearBSPAlgorithm`.

## Source correspondence

- Section 1.2: `Distribution.localView`,
  `Distribution.globalView`, `Distribution.globalView_compMap`, `cyclicDistribution`,
  `cyclicDistribution_localView_init`, `cyclicDistribution_nine_three_blocks`.
- Section 3.1: `forget_free_obj`, `forget_free_map_apply`, `free_adj_forget_homEquiv`,
  `finsupp_eq_sum_freeMk`, `freeToArrayEquiv`, `freePiTensorEquiv`,
  `freeToArrayEquiv_freePiTensorEquiv`.
- Section 3.2: `sigmaFreeEquivDirectSum`,
  `sigmaFreeEquivDirectSum_symm_lof_single`, `directSumEquivPiFree`, `Distribution`,
  `Distribution.compMap_apply`, `Distribution.directSumEquiv_sigmaFreeEquivDirectSum`,
  `Distribution.piFreeEquiv_directSumEquivPiFree`.
- Section 3.3: `ComputationSuperstep`, `ComputationSuperstep.evalLocal`,
  `ComputationSuperstep.directSumEquivPiFree_directSumMap`.
- Section 3.4: `CommunicationSuperstep`,
  `CommunicationSuperstep.forget_free_map_eq_freeEquiv`,
  `CommunicationSuperstep.directSumEquiv_target`, `CommunicationSuperstep.evalLocal_target`.
- Section 3.5 & Section 4 padding note: `SuperstepKind`, `SuperstepSeq`,
  `LinearBSPAlgorithm`, `LinearBSPAlgorithm.runGlobal_eq_globalLinearMap`,
  `LinearBSPAlgorithm.seqComp`, `ScheduleEmbedding`, `LinearBSPAlgorithm.padScheduleTo`,
  `LinearBSPAlgorithm.padCompHead_computes`, `LinearBSPAlgorithm.padCommHead_computes`,
  `LinearBSPAlgorithm.padScheduleTo_computes`,
  `LinearBSPAlgorithm.padScheduleTo_computesOnArrays`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00979

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

/-! ### Section 3.1: Categorical and array–vector bridges -/

/-- `(forget (ModuleCat.{u} R)).obj ((ModuleCat.free R).obj I)` is definitionally `I →₀ R`. -/
theorem forget_free_obj (R : Type u) [CommRing R] (I : Type u) :
    (CategoryTheory.forget (ModuleCat.{u} R)).obj ((ModuleCat.free R).obj I) = (I →₀ R) := rfl

/-- `U ∘ V` applied to `g : I₁ → I₂` acts on `x : I₁ →₀ R` as `Finsupp.lmapDomain R R g x`. -/
theorem forget_free_map_apply (R : Type u) [CommRing R] {I₁ I₂ : Type u} (g : I₁ → I₂)
    (x : I₁ →₀ R) :
    ((CategoryTheory.forget (ModuleCat.{u} R)).map
      ((ModuleCat.free R).map (TypeCat.ofHom g))) x = Finsupp.lmapDomain R R g x := rfl

/-- Hom-set equivalence of `ModuleCat.adj R` restricts to `ModuleCat.freeHomEquiv`. -/
theorem free_adj_forget_homEquiv (R : Type u) [CommRing R] (I : Type u) (M : ModuleCat.{u} R) :
    (ModuleCat.adj R).homEquiv I M = ModuleCat.freeHomEquiv :=
  ModuleCat.adj_homEquiv R I M

/-- Every `x : I →₀ R` expands in the canonical free basis `ModuleCat.freeMk`. -/
theorem finsupp_eq_sum_freeMk (R : Type u) [CommRing R] {I : Type u} (x : I →₀ R) :
    x = x.sum fun j c ↦ c • (ModuleCat.freeMk (R := R) j : I →₀ R) := by
  change x = x.sum fun j c ↦ c • Finsupp.single j (1 : R)
  simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (Finsupp.sum_single x).symm

/-- Over `[Fintype I]`, every `x : I →₀ R` expands as `∑ j : I, x j • freeMk j`. -/
theorem finsupp_eq_finset_sum_freeMk (R : Type u) [CommRing R] {I : Type u} [Fintype I]
    (x : I →₀ R) : x = ∑ j : I, x j • (ModuleCat.freeMk (R := R) j : I →₀ R) :=
  (finsupp_eq_sum_freeMk R x).trans <|
    Finsupp.sum_fintype x (fun j c ↦ c • (ModuleCat.freeMk (R := R) j : I →₀ R))
      (fun _ ↦ zero_smul R _)

/-- Canonical `R`-linear equivalence `(I →₀ R) ≃ₗ[R] (I → R)` on a finite index set `I`. -/
noncomputable def freeToArrayEquiv (R : Type u) [CommRing R] (I : Type u) [Finite I] :
    (I →₀ R) ≃ₗ[R] (I → R) := Finsupp.linearEquivFunOnFinite R R I

/-- Unfolding identity for `freeToArrayEquiv`. -/
theorem freeToArrayEquiv_def (R : Type u) [CommRing R] (I : Type u) [Finite I] :
    freeToArrayEquiv R I = Finsupp.linearEquivFunOnFinite R R I := rfl

/-- Coordinate evaluation of `freeToArrayEquiv R I x` at `i : I`. -/
@[simp, grind =]
theorem freeToArrayEquiv_apply {R : Type u} [CommRing R] {I : Type u} [Finite I]
    (x : I →₀ R) (i : I) : freeToArrayEquiv R I x i = x i := rfl

/-- Coordinate evaluation of `(freeToArrayEquiv R I).symm X` at `i : I`. -/
@[simp, grind =]
theorem freeToArrayEquiv_symm_apply {R : Type u} [CommRing R] {I : Type u} [Finite I]
    (X : I → R) (i : I) : (freeToArrayEquiv R I).symm X i = X i := rfl

/-- Action of `freeToArrayEquiv` on `Finsupp.single i c`. -/
@[simp]
theorem freeToArrayEquiv_single {R : Type u} [CommRing R] {I : Type u} [Finite I] [DecidableEq I]
    (i : I) (c : R) : freeToArrayEquiv R I (Finsupp.single i c) = Pi.single i c :=
  Finsupp.linearEquivFunOnFinite_single R R I i c

/-- Action of `(freeToArrayEquiv R I).symm` on `Pi.single i c`. -/
@[simp]
theorem freeToArrayEquiv_symm_single {R : Type u} [CommRing R] {I : Type u} [Finite I]
    [DecidableEq I] (i : I) (c : R) :
    (freeToArrayEquiv R I).symm (Pi.single i c) = Finsupp.single i c :=
  Finsupp.linearEquivFunOnFinite_symm_single R R I i c

/-- Canonical `R`-linear equivalence `(⨂[R] l : ι, (I l →₀ R)) ≃ₗ[R] (((l : ι) → I l) →₀ R)`
with no `DecidableEq` hypotheses. -/
noncomputable def freePiTensorEquiv (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    (I : ι → Type u) : (⨂[R] l : ι, (I l →₀ R)) ≃ₗ[R] (((l : ι) → I l) →₀ R) :=
  @PiTensorProduct.ofFinsuppEquiv' R ι I _ _ (Classical.typeDecidableEq ι)
    (fun l ↦ Classical.typeDecidableEq (I l)) (Classical.typeDecidableEq R)

/-- Unfolding identity for `freePiTensorEquiv`. -/
theorem freePiTensorEquiv_def (R : Type u) [CommRing R] {ι : Type u} [Fintype ι]
    (I : ι → Type u) :
    freePiTensorEquiv R I =
      @PiTensorProduct.ofFinsuppEquiv' R ι I _ _ (Classical.typeDecidableEq ι)
        (fun l ↦ Classical.typeDecidableEq (I l)) (Classical.typeDecidableEq R) := rfl

/-- `freePiTensorEquiv` maps `⨂ₜ[R] l, single (k l) (r l)` to `single k (∏ l, r l)`. -/
@[simp]
theorem freePiTensorEquiv_tprod_single {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {I : ι → Type u} (k : (l : ι) → I l) (r : ι → R) :
    freePiTensorEquiv R I (⨂ₜ[R] l, Finsupp.single (k l) (r l)) = Finsupp.single k (∏ l, r l) := by
  let _ := Classical.typeDecidableEq ι
  let _ := fun l ↦ Classical.typeDecidableEq (I l)
  let _ := Classical.typeDecidableEq R
  exact PiTensorProduct.ofFinsuppEquiv'_tprod_single k r

/-- Coordinate formula for `freePiTensorEquiv` on a pure tensor `⨂ₜ[R] l, x l`. -/
@[simp, grind =]
theorem freePiTensorEquiv_tprod_apply {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {I : ι → Type u} (x : (l : ι) → (I l →₀ R)) (k : (l : ι) → I l) :
    freePiTensorEquiv R I (⨂ₜ[R] l, x l) k = ∏ l, x l (k l) := by
  let _ := Classical.typeDecidableEq ι
  let _ := fun l ↦ Classical.typeDecidableEq (I l)
  let _ := Classical.typeDecidableEq R
  exact PiTensorProduct.ofFinsuppEquiv'_apply_apply x k

/-- `(freePiTensorEquiv R I).symm` maps `Finsupp.single k c` to `c • ⨂ₜ[R] l, single (k l) 1`. -/
@[simp, grind =]
theorem freePiTensorEquiv_symm_single {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {I : ι → Type u} (k : (l : ι) → I l) (c : R) :
    (freePiTensorEquiv R I).symm (Finsupp.single k c) =
      c • (⨂ₜ[R] l, Finsupp.single (k l) (1 : R)) := by
  apply (freePiTensorEquiv R I).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, freePiTensorEquiv_tprod_single,
    Finset.prod_const_one, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Compatibility of `freePiTensorEquiv` with factorwise free maps `Finsupp.lmapDomain`. -/
theorem freePiTensorEquiv_map_lmapDomain {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {I₁ I₂ : ι → Type u} (f : (l : ι) → I₁ l → I₂ l) (z : ⨂[R] l : ι, (I₁ l →₀ R)) :
    freePiTensorEquiv R I₂ (PiTensorProduct.map (fun l ↦ Finsupp.lmapDomain R R (f l)) z) =
      Finsupp.lmapDomain R R (fun k l ↦ f l (k l)) (freePiTensorEquiv R I₁ z) := by
  have hMap :
      (freePiTensorEquiv R I₂).toLinearMap ∘ₗ
          PiTensorProduct.map (fun l ↦ Finsupp.lmapDomain R R (f l)) ∘ₗ
          (freePiTensorEquiv R I₁).symm.toLinearMap =
        Finsupp.lmapDomain R R (fun k l ↦ f l (k l)) := by ext k; simp [PiTensorProduct.map_tprod]
  simpa using LinearMap.congr_fun hMap (freePiTensorEquiv R I₁ z)

/-- On finite factor index sets, `freePiTensorEquiv` followed by `freeToArrayEquiv` agrees with
transporting factors along `freeToArrayEquiv` and applying `PiTensorProduct.piFunEquiv`. -/
theorem freeToArrayEquiv_freePiTensorEquiv {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    {I : ι → Type u} [∀ l, Finite (I l)] (z : ⨂[R] l : ι, (I l →₀ R)) :
    freeToArrayEquiv R ((l : ι) → I l) (freePiTensorEquiv R I z) =
      PiTensorProduct.piFunEquiv I
        (PiTensorProduct.congr (fun l ↦ freeToArrayEquiv R (I l)) z) := by
  have hMap :
      (freeToArrayEquiv R ((l : ι) → I l)).toLinearMap ∘ₗ (freePiTensorEquiv R I).toLinearMap =
        (PiTensorProduct.piFunEquiv I).toLinearMap ∘ₗ
          (PiTensorProduct.congr (fun l ↦ freeToArrayEquiv R (I l))).toLinearMap := by ext x k; simp
  exact LinearMap.congr_fun hMap z

/-- Canonical `R`-linear equivalence `((Σ s : P, Iloc s) →₀ R) ≃ₗ[R] (⨁ s : P, (Iloc s →₀ R))`. -/
noncomputable def sigmaFreeEquivDirectSum (R : Type u) [CommRing R] {P : Type u}
    (Iloc : P → Type u) : ((Σ s : P, Iloc s) →₀ R) ≃ₗ[R] (⨁ s : P, (Iloc s →₀ R)) :=
  sigmaFinsuppLequivDFinsupp R

/-- Unfolding identity for `sigmaFreeEquivDirectSum`. -/
theorem sigmaFreeEquivDirectSum_def (R : Type u) [CommRing R] {P : Type u} (Iloc : P → Type u) :
    sigmaFreeEquivDirectSum R Iloc = sigmaFinsuppLequivDFinsupp R := rfl

/-- Coordinate formula for `sigmaFreeEquivDirectSum R Iloc x` at `(s, k)`. -/
@[simp, grind =]
theorem sigmaFreeEquivDirectSum_apply {R : Type u} [CommRing R] {P : Type u} {Iloc : P → Type u}
    (x : (Σ s : P, Iloc s) →₀ R) (s : P) (k : Iloc s) :
    sigmaFreeEquivDirectSum R Iloc x s k = x ⟨s, k⟩ := by
  change (sigmaFinsuppLequivDFinsupp R x : ∀ s, Iloc s →₀ R) s k = x ⟨s, k⟩
  simp [Finsupp.split_apply]

/-- Coordinate formula for `(sigmaFreeEquivDirectSum R Iloc).symm y` at `p : Σ s : P, Iloc s`. -/
@[simp, grind =]
theorem sigmaFreeEquivDirectSum_symm_apply {R : Type u} [CommRing R] {P : Type u}
    {Iloc : P → Type u} (y : ⨁ s : P, (Iloc s →₀ R)) (p : Σ s : P, Iloc s) :
    (sigmaFreeEquivDirectSum R Iloc).symm y p = y p.1 p.2 := by
  change (sigmaFinsuppLequivDFinsupp R).symm (y : Π₀ s, Iloc s →₀ R) p = y p.1 p.2; rfl

/-- `sigmaFreeEquivDirectSum` sends `Finsupp.single ⟨s, k⟩ c` to
`DirectSum.lof R P _ s (Finsupp.single k c)`. -/
@[simp]
theorem sigmaFreeEquivDirectSum_single {R : Type u} [CommRing R] {P : Type u} [DecidableEq P]
    {Iloc : P → Type u} (s : P) (k : Iloc s) (c : R) :
    sigmaFreeEquivDirectSum R Iloc (Finsupp.single ⟨s, k⟩ c) =
      DirectSum.lof R P (fun s ↦ Iloc s →₀ R) s (Finsupp.single k c) := by
  change sigmaFinsuppEquivDFinsupp (Finsupp.single ⟨s, k⟩ c) =
    DFinsupp.single s (Finsupp.single k c)
  exact sigmaFinsuppEquivDFinsupp_single ⟨s, k⟩ c

/-- `(sigmaFreeEquivDirectSum R Iloc).symm` sends `DirectSum.lof R P _ s (Finsupp.single k c)` to
`Finsupp.single ⟨s, k⟩ c`. -/
theorem sigmaFreeEquivDirectSum_symm_lof_single {R : Type u} [CommRing R] {P : Type u}
    [DecidableEq P] {Iloc : P → Type u} (s : P) (k : Iloc s) (c : R) :
    (sigmaFreeEquivDirectSum R Iloc).symm
        (DirectSum.lof R P (fun s ↦ Iloc s →₀ R) s (Finsupp.single k c)) =
      Finsupp.single ⟨s, k⟩ c := by apply (sigmaFreeEquivDirectSum R Iloc).injective; simp

/-- `(sigmaFreeEquivDirectSum R Iloc).symm` on `DirectSum.lof` equals `Finsupp.embSigma`. -/
@[simp]
theorem sigmaFreeEquivDirectSum_symm_lof {R : Type u} [CommRing R] {P : Type u} [DecidableEq P]
    {Iloc : P → Type u} (s : P) (x : Iloc s →₀ R) :
    (sigmaFreeEquivDirectSum R Iloc).symm (DirectSum.lof R P (fun s ↦ Iloc s →₀ R) s x) =
      Finsupp.embSigma x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, Finsupp.embSigma_add, hu, hv]
  | single k c => simp [sigmaFreeEquivDirectSum_symm_lof_single]

/-- Canonical `R`-linear equivalence `(⨁ s : P, M s) ≃ₗ[R] ((s : P) → M s)` over `[Fintype P]`
with no `DecidableEq` assumptions. -/
noncomputable def directSumEquivPiFree (R : Type u) [CommRing R] {P : Type u} [Fintype P]
    (M : P → Type u) [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)] :
    (⨁ s : P, M s) ≃ₗ[R] ((s : P) → M s) :=
  let _ := Classical.typeDecidableEq P; DirectSum.linearEquivFunOnFintype R P M

/-- Unfolding identity for `directSumEquivPiFree`. -/
theorem directSumEquivPiFree_def (R : Type u) [CommRing R] {P : Type u} [Fintype P]
    (M : P → Type u) [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)] :
    directSumEquivPiFree R M =
      (let _ := Classical.typeDecidableEq P; DirectSum.linearEquivFunOnFintype R P M) := rfl

/-- Evaluating `directSumEquivPiFree R M y` at `s : P` returns `y s`. -/
@[simp, grind =]
theorem directSumEquivPiFree_apply {R : Type u} [CommRing R] {P : Type u} [Fintype P]
    {M : P → Type u} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)]
    (y : ⨁ s : P, M s) (s : P) : directSumEquivPiFree R M y s = y s := by
  let _ := Classical.typeDecidableEq P
  exact DirectSum.linearEquivFunOnFintype_apply R P M y s

/-- Evaluating `(directSumEquivPiFree R M).symm f` at `s : P` returns `f s`. -/
@[simp, grind =]
theorem directSumEquivPiFree_symm_apply {R : Type u} [CommRing R] {P : Type u} [Fintype P]
    {M : P → Type u} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)]
    (f : (s : P) → M s) (s : P) : (directSumEquivPiFree R M).symm f s = f s := by
  let _ := Classical.typeDecidableEq P
  exact DFunLike.congr_fun (DFinsupp.linearEquivFunOnFintype_symm_apply f) s

/-- `directSumEquivPiFree` sends `DirectSum.lof R P M s m` to `Pi.single s m`. -/
@[simp]
theorem directSumEquivPiFree_lof {R : Type u} [CommRing R] {P : Type u} [Fintype P]
    [DecidableEq P] {M : P → Type u} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)]
    (s : P) (m : M s) :
    directSumEquivPiFree R M (DirectSum.lof R P M s m) = Pi.single s m := by
  ext s'; rw [directSumEquivPiFree_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
  split_ifs with h
  · subst h; simp
  · exact (Pi.single_eq_of_ne (Ne.symm h) m).symm

/-- `(directSumEquivPiFree R M).symm` sends `Pi.single s m` to `DirectSum.lof R P M s m`. -/
@[simp]
theorem directSumEquivPiFree_symm_single {R : Type u} [CommRing R] {P : Type u} [Fintype P]
    [DecidableEq P] {M : P → Type u} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)]
    (s : P) (m : M s) :
    (directSumEquivPiFree R M).symm (Pi.single s m) = DirectSum.lof R P M s m := by
  apply (directSumEquivPiFree R M).injective; simp

/-! ### Section 3.2 & Section 1.2: Distributions and cyclic distribution -/

/-- A data distribution of a global index set `I` over processor type `P` with local index sets
`Iloc : P → Type u`, represented by a bijection `(Σ s : P, Iloc s) ≃ I`. -/
@[ext]
structure Distribution (P : Type u) (Iloc : P → Type u) (I : Type u) where
  /-- Bijection from processor-tagged local indices `⟨s, k⟩` to global indices in `I`. -/
  toEquiv : (Σ s : P, Iloc s) ≃ I

namespace Distribution

variable {P : Type u} {Iloc : P → Type u} {I : Type u}

/-- Component map `φ^s : Iloc s → I` sending local index `k` on `s` to `φ.toEquiv ⟨s, k⟩`. -/
def compMap (φ : Distribution P Iloc I) (s : P) (k : Iloc s) : I := φ.toEquiv ⟨s, k⟩

/-- Unfolding identity for `Distribution.compMap`. -/
theorem compMap_def (φ : Distribution P Iloc I) (s : P) (k : Iloc s) :
    φ.compMap s k = φ.toEquiv ⟨s, k⟩ := rfl

/-- Evaluation rule for `Distribution.compMap`. -/
@[grind =]
theorem compMap_apply (φ : Distribution P Iloc I) (s : P) (k : Iloc s) :
    φ.compMap s k = φ.toEquiv ⟨s, k⟩ := rfl

/-- Uncurrying `φ.compMap` recovers `φ.toEquiv`. -/
@[simp]
theorem sigmaUncurry_compMap (φ : Distribution P Iloc I) :
    Sigma.uncurry φ.compMap = φ.toEquiv := rfl

/-- For any distribution `φ`, `Sigma.uncurry φ.compMap` is bijective. -/
theorem bijective_sigmaUncurry (φ : Distribution P Iloc I) :
    Function.Bijective (Sigma.uncurry φ.compMap) := φ.toEquiv.bijective

/-- Each processor's component map `φ.compMap s` is injective. -/
theorem compMap_injective (φ : Distribution P Iloc I) (s : P) :
    Function.Injective (φ.compMap s) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (φ.toEquiv.injective h)).2

/-- Construct a `Distribution` from component functions `f` whose coproduct is bijective. -/
noncomputable def ofComponents (f : (s : P) → Iloc s → I)
    (hf : Function.Bijective (Sigma.uncurry f)) : Distribution P Iloc I :=
  ⟨Equiv.ofBijective (Sigma.uncurry f) hf⟩

/-- Component map of `Distribution.ofComponents f hf` recovers `f`. -/
@[simp, grind =]
theorem ofComponents_compMap (f : (s : P) → Iloc s → I)
    (hf : Function.Bijective (Sigma.uncurry f)) (s : P) (k : Iloc s) :
    (ofComponents f hf).compMap s k = f s k := rfl

/-- Local view `X^{(s)}[k] = X[φ^s(k)]` of a global array `X : I → α` under distribution `φ`. -/
def localView {α : Type*} (φ : Distribution P Iloc I) (X : I → α) (s : P) (k : Iloc s) : α :=
  X (φ.compMap s k)

/-- Unfolding identity for `Distribution.localView`. -/
theorem localView_def {α : Type*} (φ : Distribution P Iloc I) (X : I → α) :
    φ.localView X = fun s k ↦ X (φ.compMap s k) := rfl

/-- Pointwise evaluation of `Distribution.localView`. -/
@[simp, grind =]
theorem localView_apply {α : Type*} (φ : Distribution P Iloc I) (X : I → α) (s : P) (k : Iloc s) :
    φ.localView X s k = X (φ.compMap s k) := rfl

/-- Global view reconstructed from local arrays `L : (s : P) → Iloc s → α` under `φ`. -/
def globalView {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α) (i : I) : α :=
  L (φ.toEquiv.symm i).1 (φ.toEquiv.symm i).2

/-- Unfolding identity for `Distribution.globalView`. -/
theorem globalView_def {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α) :
    φ.globalView L = fun i ↦ L (φ.toEquiv.symm i).1 (φ.toEquiv.symm i).2 := rfl

/-- Pointwise evaluation of `Distribution.globalView`. -/
@[simp, grind =]
theorem globalView_apply {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α)
    (i : I) : φ.globalView L i = L (φ.toEquiv.symm i).1 (φ.toEquiv.symm i).2 := rfl

/-- Evaluating `φ.globalView L` at `φ.compMap s k` recovers `L s k`. -/
@[grind =]
theorem globalView_compMap {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α)
    (s : P) (k : Iloc s) : φ.globalView L (φ.compMap s k) = L s k := by
  change Sigma.uncurry L (φ.toEquiv.symm (φ.toEquiv ⟨s, k⟩)) = L s k
  rw [φ.toEquiv.symm_apply_apply]; rfl

/-- `localView` is a left inverse to `globalView`. -/
@[simp]
theorem localView_globalView {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α) :
    φ.localView (φ.globalView L) = L := by ext s k; exact φ.globalView_compMap L s k

/-- `globalView` is a left inverse to `localView`. -/
@[simp]
theorem globalView_localView {α : Type*} (φ : Distribution P Iloc I) (X : I → α) :
    φ.globalView (φ.localView X) = X := by ext i; simp [localView, globalView, compMap]

/-- Equivalence `(I → α) ≃ ((s : P) → Iloc s → α)` between the global and local array views. -/
def viewEquiv {α : Type*} (φ : Distribution P Iloc I) : (I → α) ≃ ((s : P) → Iloc s → α) :=
  ⟨φ.localView, φ.globalView, φ.globalView_localView, φ.localView_globalView⟩

/-- Forward direction of `Distribution.viewEquiv` is `localView`. -/
@[simp]
theorem viewEquiv_apply {α : Type*} (φ : Distribution P Iloc I) (X : I → α) :
    φ.viewEquiv X = φ.localView X := rfl

/-- Inverse direction of `Distribution.viewEquiv` is `globalView`. -/
@[simp]
theorem viewEquiv_symm_apply {α : Type*} (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → α) :
    φ.viewEquiv.symm L = φ.globalView L := rfl

/-- Free-module isomorphism `((Σ s : P, Iloc s) →₀ R) ≃ₗ[R] (I →₀ R)` induced by `φ`. -/
noncomputable def freeEquiv (R : Type u) [CommRing R] (φ : Distribution P Iloc I) :
    ((Σ s : P, Iloc s) →₀ R) ≃ₗ[R] (I →₀ R) := Finsupp.domLCongr φ.toEquiv

/-- Unfolding identity for `Distribution.freeEquiv`. -/
theorem freeEquiv_def (R : Type u) [CommRing R] (φ : Distribution P Iloc I) :
    φ.freeEquiv R = Finsupp.domLCongr φ.toEquiv := rfl

/-- `φ.freeEquiv R` maps `Finsupp.single ⟨s, k⟩ c` to `Finsupp.single (φ.compMap s k) c`. -/
@[simp]
theorem freeEquiv_single (R : Type u) [CommRing R] (φ : Distribution P Iloc I) (s : P) (k : Iloc s)
    (c : R) : φ.freeEquiv R (Finsupp.single ⟨s, k⟩ c) = Finsupp.single (φ.compMap s k) c := by
  simp [freeEquiv, compMap]

/-- `(φ.freeEquiv R).symm` maps `Finsupp.single i c` to `Finsupp.single (φ.toEquiv.symm i) c`. -/
@[simp]
theorem freeEquiv_symm_single (R : Type u) [CommRing R] (φ : Distribution P Iloc I) (i : I)
    (c : R) : (φ.freeEquiv R).symm (Finsupp.single i c) = Finsupp.single (φ.toEquiv.symm i) c := by
  simp [freeEquiv]

/-- Coordinate evaluation of `φ.freeEquiv R z` at `i : I`. -/
@[simp]
theorem freeEquiv_apply (R : Type u) [CommRing R] (φ : Distribution P Iloc I)
    (z : (Σ s : P, Iloc s) →₀ R) (i : I) : φ.freeEquiv R z i = z (φ.toEquiv.symm i) := by
  change Finsupp.equivMapDomain φ.toEquiv z i = z (φ.toEquiv.symm i); simp

/-- Coordinate evaluation of `(φ.freeEquiv R).symm x` at `⟨s, k⟩`. -/
@[simp]
theorem freeEquiv_symm_apply (R : Type u) [CommRing R] (φ : Distribution P Iloc I) (x : I →₀ R)
    (s : P) (k : Iloc s) : (φ.freeEquiv R).symm x ⟨s, k⟩ = x (φ.compMap s k) := by
  change Finsupp.equivMapDomain φ.toEquiv.symm x ⟨s, k⟩ = x (φ.compMap s k); simp [compMap]

/-- `φ.freeEquiv R` agrees with the categorical action `U(V[φ^s | s ∈ P])`. -/
theorem forget_free_map_eq_freeEquiv (R : Type u) [CommRing R] (φ : Distribution P Iloc I)
    (z : (Σ s : P, Iloc s) →₀ R) :
    ((CategoryTheory.forget (ModuleCat.{u} R)).map
      ((ModuleCat.free R).map (TypeCat.ofHom (φ.toEquiv : (Σ s : P, Iloc s) → I)))) z =
      φ.freeEquiv R z :=
  (Finsupp.equivMapDomain_eq_mapDomain φ.toEquiv z).symm

/-- Direct-sum isomorphism `(⨁ s : P, (Iloc s →₀ R)) ≃ₗ[R] (I →₀ R)` induced by `φ`. -/
noncomputable def directSumEquiv (R : Type u) [CommRing R] (φ : Distribution P Iloc I) :
    (⨁ s : P, (Iloc s →₀ R)) ≃ₗ[R] (I →₀ R) :=
  (sigmaFreeEquivDirectSum R Iloc).symm.trans (φ.freeEquiv R)

/-- Unfolding identity for `Distribution.directSumEquiv`. -/
theorem directSumEquiv_def (R : Type u) [CommRing R] (φ : Distribution P Iloc I) :
    φ.directSumEquiv R = (sigmaFreeEquivDirectSum R Iloc).symm.trans (φ.freeEquiv R) := rfl

/-- Left square of the distribution diagram: `φ.directSumEquiv R` composed with
`sigmaFreeEquivDirectSum R Iloc` equals `φ.freeEquiv R`. -/
@[simp]
theorem directSumEquiv_sigmaFreeEquivDirectSum (R : Type u) [CommRing R]
    (φ : Distribution P Iloc I) (z : (Σ s : P, Iloc s) →₀ R) :
    φ.directSumEquiv R (sigmaFreeEquivDirectSum R Iloc z) = φ.freeEquiv R z := by
  simp [directSumEquiv]

/-- On `DirectSum.lof`, `φ.directSumEquiv R` acts as `Finsupp.lmapDomain R R (φ.compMap s)`. -/
@[simp]
theorem directSumEquiv_lof (R : Type u) [CommRing R] [DecidableEq P] (φ : Distribution P Iloc I)
    (s : P) (x : Iloc s →₀ R) :
    φ.directSumEquiv R (DirectSum.lof R P (fun s ↦ Iloc s →₀ R) s x) =
      Finsupp.lmapDomain R R (φ.compMap s) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single k c =>
    rw [directSumEquiv, LinearEquiv.trans_apply, sigmaFreeEquivDirectSum_symm_lof_single,
      freeEquiv_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, compMap_apply]

/-- `(φ.directSumEquiv R).toLinearMap` coincides with `DirectSum.toModule` of `φ.compMap`. -/
theorem toLinearMap_directSumEquiv_eq_toModule (R : Type u) [CommRing R] [DecidableEq P]
    (φ : Distribution P Iloc I) :
    (φ.directSumEquiv R).toLinearMap =
      DirectSum.toModule R P (I →₀ R) (fun s ↦ Finsupp.lmapDomain R R (φ.compMap s)) := by
  refine DirectSum.linearMap_ext R fun s ↦ ?_; ext k : 2; simp

/-- `(φ.directSumEquiv R).symm` maps `Finsupp.single (φ.compMap s k) c` to `DirectSum.lof`. -/
@[simp]
theorem directSumEquiv_symm_single_compMap (R : Type u) [CommRing R] [DecidableEq P]
    (φ : Distribution P Iloc I) (s : P) (k : Iloc s) (c : R) :
    (φ.directSumEquiv R).symm (Finsupp.single (φ.compMap s k) c) =
      DirectSum.lof R P (fun s ↦ Iloc s →₀ R) s (Finsupp.single k c) := by
  apply (φ.directSumEquiv R).injective
  rw [LinearEquiv.apply_symm_apply, directSumEquiv_lof, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- Coordinate evaluation of `φ.directSumEquiv R y` at `i : I`. -/
theorem directSumEquiv_apply (R : Type u) [CommRing R] (φ : Distribution P Iloc I)
    (y : ⨁ s : P, (Iloc s →₀ R)) (i : I) :
    φ.directSumEquiv R y i = y (φ.toEquiv.symm i).1 (φ.toEquiv.symm i).2 := by simp [directSumEquiv]

/-- Coordinate evaluation of `(φ.directSumEquiv R).symm x` at `(s, k)`. -/
@[simp, grind =]
theorem directSumEquiv_symm_apply (R : Type u) [CommRing R] (φ : Distribution P Iloc I)
    (x : I →₀ R) (s : P) (k : Iloc s) :
    (φ.directSumEquiv R).symm x s k = x (φ.compMap s k) := by simp [directSumEquiv]

/-- Product-of-local-free-modules isomorphism `((s : P) → (Iloc s →₀ R)) ≃ₗ[R] (I →₀ R)`. -/
noncomputable def piFreeEquiv (R : Type u) [CommRing R] [Fintype P] (φ : Distribution P Iloc I) :
    ((s : P) → (Iloc s →₀ R)) ≃ₗ[R] (I →₀ R) :=
  (directSumEquivPiFree R (fun s ↦ Iloc s →₀ R)).symm.trans (φ.directSumEquiv R)

/-- Unfolding identity for `Distribution.piFreeEquiv`. -/
theorem piFreeEquiv_def (R : Type u) [CommRing R] [Fintype P] (φ : Distribution P Iloc I) :
    φ.piFreeEquiv R =
      (directSumEquivPiFree R (fun s ↦ Iloc s →₀ R)).symm.trans (φ.directSumEquiv R) := rfl

/-- Right square of the distribution diagram: `φ.piFreeEquiv R` composed with
`directSumEquivPiFree R _` equals `φ.directSumEquiv R`. -/
@[simp]
theorem piFreeEquiv_directSumEquivPiFree (R : Type u) [CommRing R] [Fintype P]
    (φ : Distribution P Iloc I) (y : ⨁ s : P, (Iloc s →₀ R)) :
    φ.piFreeEquiv R (directSumEquivPiFree R (fun s ↦ Iloc s →₀ R) y) = φ.directSumEquiv R y := by
  simp [piFreeEquiv]

/-- Coordinate evaluation of `φ.piFreeEquiv R L` at any global index `i : I`. -/
theorem piFreeEquiv_apply (R : Type u) [CommRing R] [Fintype P] (φ : Distribution P Iloc I)
    (L : (s : P) → (Iloc s →₀ R)) (i : I) :
    φ.piFreeEquiv R L i = L (φ.toEquiv.symm i).1 (φ.toEquiv.symm i).2 := by
  simp [piFreeEquiv, directSumEquiv_apply]

/-- Local-from-global coordinate law for `(φ.piFreeEquiv R).symm`. -/
@[simp, grind =]
theorem piFreeEquiv_symm_apply (R : Type u) [CommRing R] [Fintype P] (φ : Distribution P Iloc I)
    (x : I →₀ R) (s : P) (k : Iloc s) :
    (φ.piFreeEquiv R).symm x s k = x (φ.compMap s k) := by simp [piFreeEquiv]

/-- Global-from-local coordinate law for `φ.piFreeEquiv R` at `φ.compMap s k`. -/
@[simp, grind =]
theorem piFreeEquiv_compMap (R : Type u) [CommRing R] [Fintype P] (φ : Distribution P Iloc I)
    (L : (s : P) → (Iloc s →₀ R)) (s : P) (k : Iloc s) :
    φ.piFreeEquiv R L (φ.compMap s k) = L s k := by
  rw [piFreeEquiv_apply]; exact φ.globalView_compMap (fun s' k' ↦ L s' k') s k

/-- Linear equivalence `((s : P) → Iloc s → R) ≃ₗ[R] (I → R)` on finite arrays. -/
noncomputable def piArrayEquiv (R : Type u) [CommRing R] [Fintype P] [∀ s, Finite (Iloc s)]
    [Finite I] (φ : Distribution P Iloc I) : ((s : P) → Iloc s → R) ≃ₗ[R] (I → R) :=
  (LinearEquiv.piCongrRight fun s ↦ (freeToArrayEquiv R (Iloc s)).symm).trans
    ((φ.piFreeEquiv R).trans (freeToArrayEquiv R I))

/-- Unfolding identity for `Distribution.piArrayEquiv`. -/
theorem piArrayEquiv_def (R : Type u) [CommRing R] [Fintype P] [∀ s, Finite (Iloc s)] [Finite I]
    (φ : Distribution P Iloc I) :
    φ.piArrayEquiv R =
      (LinearEquiv.piCongrRight fun s ↦ (freeToArrayEquiv R (Iloc s)).symm).trans
        ((φ.piFreeEquiv R).trans (freeToArrayEquiv R I)) := rfl

/-- `(φ.piArrayEquiv R).symm X` coincides pointwise with `φ.localView X`. -/
@[simp, grind =]
theorem piArrayEquiv_symm_apply (R : Type u) [CommRing R] [Fintype P] [∀ s, Finite (Iloc s)]
    [Finite I] (φ : Distribution P Iloc I) (X : I → R) (s : P) (k : Iloc s) :
    (φ.piArrayEquiv R).symm X s k = X (φ.compMap s k) := by simp [piArrayEquiv]

/-- `φ.piArrayEquiv R L` coincides as a function with `φ.globalView L`. -/
theorem piArrayEquiv_eq_globalView (R : Type u) [CommRing R] [Fintype P] [∀ s, Finite (Iloc s)]
    [Finite I] (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → R) :
    φ.piArrayEquiv R L = φ.globalView L := by
  ext i; simp [piArrayEquiv, piFreeEquiv_apply, globalView]

/-- `φ.piArrayEquiv R L` evaluated at `φ.compMap s k` recovers `L s k`. -/
@[simp, grind =]
theorem piArrayEquiv_compMap (R : Type u) [CommRing R] [Fintype P] [∀ s, Finite (Iloc s)]
    [Finite I] (φ : Distribution P Iloc I) (L : (s : P) → Iloc s → R) (s : P) (k : Iloc s) :
    φ.piArrayEquiv R L (φ.compMap s k) = L s k := by
  rw [piArrayEquiv_eq_globalView, globalView_compMap]

end Distribution

/-- Index bound `s + k * p < n` for cyclic distribution when `s < p`, `k < n / p`, and `p ∣ n`. -/
theorem cyclic_index_lt {n p s k : ℕ} (hs : s < p) (hk : k < n / p) (hdvd : p ∣ n) :
    s + k * p < n := by
  have h1 : s + k * p < p + k * p := Nat.add_lt_add_right hs (k * p)
  have h2 : p + k * p = (k + 1) * p := by ring
  have h3 : (k + 1) * p ≤ (n / p) * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk)
  have h4 : (n / p) * p = n := Nat.div_mul_cancel hdvd
  omega

/-- Constructive cyclic distribution of `Fin n` across `Fin p` processors (`0 < p`, `p ∣ n`),
mapping `(s, k)` to `s + k * p : Fin n` with inverse `j ↦ ⟨j % p, j / p⟩`. -/
def cyclicDistribution (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) :
    Distribution (Fin p) (fun _ ↦ Fin (n / p)) (Fin n) where
  toEquiv :=
    { toFun := fun ⟨s, k⟩ ↦ ⟨s.val + k.val * p, cyclic_index_lt s.isLt k.isLt hdvd⟩
      invFun := fun j ↦
        ⟨⟨j.val % p, Nat.mod_lt j.val hp⟩,
          ⟨j.val / p,
            (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.div_mul_cancel hdvd]; exact j.isLt)⟩⟩
      left_inv := fun ⟨s, k⟩ ↦ by
        refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_)) <;> dsimp
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
        · rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt s.isLt, zero_add]
      right_inv := fun j ↦ by
        ext; dsimp; rw [Nat.mul_comm (j.val / p) p]; exact Nat.mod_add_div j.val p }

/-- Global index assigned to `(s, k)` under `cyclicDistribution`. -/
@[simp, grind =]
theorem cyclicDistribution_compMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (k : Fin (n / p)) :
    (cyclicDistribution n p hp hdvd).compMap s k =
      ⟨s.val + k.val * p, cyclic_index_lt s.isLt k.isLt hdvd⟩ := rfl

/-- Value in `ℕ` of `(cyclicDistribution n p hp hdvd).compMap s k`. -/
@[simp]
theorem val_cyclicDistribution_compMap (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (s : Fin p) (k : Fin (n / p)) :
    ((cyclicDistribution n p hp hdvd).compMap s k).val = s.val + k.val * p := rfl

/-- Inverse of `cyclicDistribution` sends `j : Fin n` to processor `j % p` and slot `j / p`. -/
@[simp, grind =]
theorem cyclicDistribution_toEquiv_symm (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n) (j : Fin n) :
    (cyclicDistribution n p hp hdvd).toEquiv.symm j =
      ⟨⟨j.val % p, Nat.mod_lt j.val hp⟩,
        ⟨j.val / p,
          (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.div_mul_cancel hdvd]; exact j.isLt)⟩⟩ := rfl

/-- Equivalence of sequential initialization `X[j] = f(j)` and distributed cyclic initialization
`X^{(s)}[k] = f(s + k * p)`. -/
theorem cyclicDistribution_localView_init {α : Type*} (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (f : ℕ → α) (s : Fin p) (k : Fin (n / p)) :
    (cyclicDistribution n p hp hdvd).localView (fun j : Fin n ↦ f j.val) s k =
      f (s.val + k.val * p) := rfl

/-- Global reconstruction from cyclically initialized local arrays `X^{(s)}[k] = f(s + k * p)`. -/
theorem cyclicDistribution_globalView_init {α : Type*} (n p : ℕ) (hp : 0 < p) (hdvd : p ∣ n)
    (f : ℕ → α) (j : Fin n) :
    (cyclicDistribution n p hp hdvd).globalView
        (fun (s : Fin p) (k : Fin (n / p)) ↦ f (s.val + k.val * p)) j = f j.val :=
  congrFun ((cyclicDistribution n p hp hdvd).globalView_localView (fun i : Fin n ↦ f i.val)) j

/-- Concrete verification of `cyclicDistribution` for `n = 9, p = 3`: `P(0)` holds `[0, 3, 6]`,
`P(1)` holds `[1, 4, 7]`, and `P(2)` holds `[2, 5, 8]`. -/
theorem cyclicDistribution_nine_three_blocks :
    let φ := cyclicDistribution 9 3 (by omega) (by decide)
    List.ofFn (fun k : Fin (9 / 3) ↦ (φ.compMap 0 k).val) = [0, 3, 6] ∧
      List.ofFn (fun k : Fin (9 / 3) ↦ (φ.compMap 1 k).val) = [1, 4, 7] ∧
      List.ofFn (fun k : Fin (9 / 3) ↦ (φ.compMap 2 k).val) = [2, 5, 8] := by decide

/-! ### Section 3.3: Computation supersteps -/

/-- A linear BSP computation superstep over processor type `P`, assigning to each processor `s : P`
an `R`-linear map `(I₁ s →₀ R) →ₗ[R] (I₂ s →₀ R)`. -/
@[ext]
structure ComputationSuperstep (R : Type u) [CommRing R] (P : Type u) (I₁ I₂ : P → Type u) where
  /-- Processor-local `R`-linear transformation executed on processor `s`. -/
  localMap : (s : P) → (I₁ s →₀ R) →ₗ[R] (I₂ s →₀ R)

namespace ComputationSuperstep

variable {R : Type u} [CommRing R] {P : Type u} {I₁ I₂ I₃ : P → Type u}

/-- Identity computation superstep performing `LinearMap.id` on every processor. -/
noncomputable def id : ComputationSuperstep R P I₁ I₁ := ⟨fun _ ↦ LinearMap.id⟩

/-- Local map of `ComputationSuperstep.id` is `LinearMap.id`. -/
@[simp]
theorem id_localMap (s : P) : (id : ComputationSuperstep R P I₁ I₁).localMap s = LinearMap.id := rfl

/-- Processor-wise composition of two computation supersteps. -/
noncomputable def comp (step₂ : ComputationSuperstep R P I₂ I₃)
    (step₁ : ComputationSuperstep R P I₁ I₂) : ComputationSuperstep R P I₁ I₃ :=
  ⟨fun s ↦ step₂.localMap s ∘ₗ step₁.localMap s⟩

/-- Local map of `ComputationSuperstep.comp`. -/
@[simp]
theorem comp_localMap (step₂ : ComputationSuperstep R P I₂ I₃)
    (step₁ : ComputationSuperstep R P I₁ I₂) (s : P) :
    (step₂.comp step₁).localMap s = step₂.localMap s ∘ₗ step₁.localMap s := rfl

/-- Construct a `ComputationSuperstep` from finite-array linear maps. -/
noncomputable def ofArrayMaps [∀ s, Finite (I₁ s)] [∀ s, Finite (I₂ s)]
    (g : (s : P) → (I₁ s → R) →ₗ[R] (I₂ s → R)) : ComputationSuperstep R P I₁ I₂ :=
  ⟨fun s ↦
    (freeToArrayEquiv R (I₂ s)).symm.toLinearMap ∘ₗ g s ∘ₗ (freeToArrayEquiv R (I₁ s)).toLinearMap⟩

/-- Unfolding formula for `(ofArrayMaps g).localMap s`. -/
theorem ofArrayMaps_localMap [∀ s, Finite (I₁ s)] [∀ s, Finite (I₂ s)]
    (g : (s : P) → (I₁ s → R) →ₗ[R] (I₂ s → R)) (s : P) :
    (ofArrayMaps g).localMap s =
      (freeToArrayEquiv R (I₂ s)).symm.toLinearMap ∘ₗ g s ∘ₗ
        (freeToArrayEquiv R (I₁ s)).toLinearMap := rfl

/-- Compatibility of `ComputationSuperstep.ofArrayMaps` with `freeToArrayEquiv`. -/
@[simp]
theorem freeToArrayEquiv_ofArrayMaps_localMap [∀ s, Finite (I₁ s)] [∀ s, Finite (I₂ s)]
    (g : (s : P) → (I₁ s → R) →ₗ[R] (I₂ s → R)) (s : P) (x : I₁ s →₀ R) :
    freeToArrayEquiv R (I₂ s) ((ofArrayMaps g).localMap s x) =
      g s (freeToArrayEquiv R (I₁ s) x) := by simp [ofArrayMaps]

/-- Processor-local execution `∏ s, U f^{(s)}` of a computation superstep. -/
def evalLocal (step : ComputationSuperstep R P I₁ I₂) (X : (s : P) → (I₁ s →₀ R)) (s : P) :
    I₂ s →₀ R := step.localMap s (X s)

/-- Unfolding identity for `ComputationSuperstep.evalLocal`. -/
theorem evalLocal_def (step : ComputationSuperstep R P I₁ I₂) (X : (s : P) → (I₁ s →₀ R)) :
    step.evalLocal X = fun s ↦ step.localMap s (X s) := rfl

/-- Pointwise evaluation of `step.evalLocal X` at processor `s`. -/
@[simp, grind =]
theorem evalLocal_apply (step : ComputationSuperstep R P I₁ I₂) (X : (s : P) → (I₁ s →₀ R))
    (s : P) : step.evalLocal X s = step.localMap s (X s) := rfl

/-- `ComputationSuperstep.id` acts as the identity under `evalLocal`. -/
@[simp]
theorem evalLocal_id (X : (s : P) → (I₁ s →₀ R)) :
    (id : ComputationSuperstep R P I₁ I₁).evalLocal X = X := rfl

/-- Direct-sum linear map `⨁ s, f^{(s)}` induced by a computation superstep. -/
noncomputable def directSumMap (step : ComputationSuperstep R P I₁ I₂) :
    (⨁ s : P, (I₁ s →₀ R)) →ₗ[R] (⨁ s : P, (I₂ s →₀ R)) := DirectSum.lmap step.localMap

/-- Unfolding identity for `ComputationSuperstep.directSumMap`. -/
theorem directSumMap_def (step : ComputationSuperstep R P I₁ I₂) :
    step.directSumMap = DirectSum.lmap step.localMap := rfl

/-- Coordinate evaluation of `step.directSumMap y` at processor `s`. -/
@[simp, grind =]
theorem directSumMap_apply (step : ComputationSuperstep R P I₁ I₂) (y : ⨁ s : P, (I₁ s →₀ R))
    (s : P) : step.directSumMap y s = step.localMap s (y s) := rfl

/-- Action of `step.directSumMap` on `DirectSum.lof R P _ s x`. -/
@[simp]
theorem directSumMap_lof [DecidableEq P] (step : ComputationSuperstep R P I₁ I₂) (s : P)
    (x : I₁ s →₀ R) :
    step.directSumMap (DirectSum.lof R P (fun s ↦ I₁ s →₀ R) s x) =
      DirectSum.lof R P (fun s ↦ I₂ s →₀ R) s (step.localMap s x) :=
  DirectSum.lmap_lof step.localMap s x

/-- `ComputationSuperstep.id` induces `LinearMap.id` on the direct sum. -/
@[simp]
theorem directSumMap_id : (id : ComputationSuperstep R P I₁ I₁).directSumMap = LinearMap.id :=
  DirectSum.lmap_id

/-- Commutativity of the computation-superstep diagram over `[Fintype P]`. -/
theorem directSumEquivPiFree_directSumMap [Fintype P] (step : ComputationSuperstep R P I₁ I₂)
    (y : ⨁ s : P, (I₁ s →₀ R)) :
    directSumEquivPiFree R (fun s ↦ I₂ s →₀ R) (step.directSumMap y) =
      step.evalLocal (directSumEquivPiFree R (fun s ↦ I₁ s →₀ R) y) := by ext s k; simp

/-- Symmetric form of computation-superstep commutativity. -/
theorem directSumMap_directSumEquivPiFree_symm [Fintype P] (step : ComputationSuperstep R P I₁ I₂)
    (X : (s : P) → (I₁ s →₀ R)) :
    step.directSumMap ((directSumEquivPiFree R (fun s ↦ I₁ s →₀ R)).symm X) =
      (directSumEquivPiFree R (fun s ↦ I₂ s →₀ R)).symm (step.evalLocal X) := by ext s k; simp

end ComputationSuperstep

/-! ### Section 3.4: Communication supersteps -/

/-- A linear BSP communication superstep over processor type `P` and local index sets
`I : P → Type u`, represented as a bijection on `Σ s : P, I s`. -/
@[ext]
structure CommunicationSuperstep (P : Type u) (I : P → Type u) where
  /-- Index-redistribution bijection on `Σ s : P, I s`. -/
  perm : (Σ s : P, I s) ≃ (Σ s : P, I s)

namespace CommunicationSuperstep

variable {P : Type u} {I : P → Type u}

/-- Identity communication superstep (`Equiv.refl _`). -/
def id : CommunicationSuperstep P I := ⟨Equiv.refl _⟩

/-- Underlying permutation of `CommunicationSuperstep.id` is `Equiv.refl _`. -/
@[simp]
theorem id_perm : (id : CommunicationSuperstep P I).perm = Equiv.refl _ := rfl

/-- Construct a `CommunicationSuperstep` from routing maps whose coproduct is bijective. -/
noncomputable def ofComponents (r : (s : P) → I s → Σ s' : P, I s')
    (hr : Function.Bijective (Sigma.uncurry r)) : CommunicationSuperstep P I :=
  ⟨Equiv.ofBijective (Sigma.uncurry r) hr⟩

/-- Evaluation of `(ofComponents r hr).perm` at `⟨s, k⟩`. -/
@[simp]
theorem ofComponents_perm_apply (r : (s : P) → I s → Σ s' : P, I s')
    (hr : Function.Bijective (Sigma.uncurry r)) (s : P) (k : I s) :
    (ofComponents r hr).perm ⟨s, k⟩ = r s k := rfl

/-- Destination processor `ψ(s, k)` to which `(s, k)` is sent by `step`. -/
def targetProc (step : CommunicationSuperstep P I) (s : P) (k : I s) : P := (step.perm ⟨s, k⟩).1

/-- Unfolding identity for `CommunicationSuperstep.targetProc`. -/
theorem targetProc_def (step : CommunicationSuperstep P I) (s : P) (k : I s) :
    step.targetProc s k = (step.perm ⟨s, k⟩).1 := rfl

/-- Destination local index `ρ(s, k)` on `step.targetProc s k` to which `(s, k)` is sent. -/
def targetIdx (step : CommunicationSuperstep P I) (s : P) (k : I s) : I (step.targetProc s k) :=
  (step.perm ⟨s, k⟩).2

/-- Unfolding identity for `CommunicationSuperstep.targetIdx`. -/
theorem targetIdx_def (step : CommunicationSuperstep P I) (s : P) (k : I s) :
    step.targetIdx s k = (step.perm ⟨s, k⟩).2 := rfl

/-- Reassembling `⟨step.targetProc s k, step.targetIdx s k⟩` recovers `step.perm ⟨s, k⟩`. -/
@[simp]
theorem sigma_targetProc_targetIdx (step : CommunicationSuperstep P I) (s : P) (k : I s) :
    (⟨step.targetProc s k, step.targetIdx s k⟩ : Σ s' : P, I s') = step.perm ⟨s, k⟩ := rfl

/-- Target processor of `CommunicationSuperstep.id` is `s`. -/
@[simp]
theorem id_targetProc (s : P) (k : I s) :
    (id : CommunicationSuperstep P I).targetProc s k = s := rfl

/-- Target local index of `CommunicationSuperstep.id` is `k`. -/
@[simp]
theorem id_targetIdx (s : P) (k : I s) :
    (id : CommunicationSuperstep P I).targetIdx s k = k := rfl

/-- Free-module automorphism on `(Σ s : P, I s) →₀ R` induced by `step`. -/
noncomputable def freeEquiv (R : Type u) [CommRing R] (step : CommunicationSuperstep P I) :
    ((Σ s : P, I s) →₀ R) ≃ₗ[R] ((Σ s : P, I s) →₀ R) := Finsupp.domLCongr step.perm

/-- Unfolding identity for `CommunicationSuperstep.freeEquiv`. -/
theorem freeEquiv_def (R : Type u) [CommRing R] (step : CommunicationSuperstep P I) :
    step.freeEquiv R = Finsupp.domLCongr step.perm := rfl

/-- `step.freeEquiv R` maps `Finsupp.single ⟨s, k⟩ c` to its target `(ψ(s, k), ρ(s, k))`. -/
@[simp]
theorem freeEquiv_single (R : Type u) [CommRing R] (step : CommunicationSuperstep P I) (s : P)
    (k : I s) (c : R) :
    step.freeEquiv R (Finsupp.single ⟨s, k⟩ c) =
      Finsupp.single ⟨step.targetProc s k, step.targetIdx s k⟩ c := by
  simp [freeEquiv, targetProc, targetIdx]

/-- Coordinate evaluation of `step.freeEquiv R z` at `p : Σ s : P, I s`. -/
@[simp]
theorem freeEquiv_apply (R : Type u) [CommRing R] (step : CommunicationSuperstep P I)
    (z : (Σ s : P, I s) →₀ R) (p : Σ s : P, I s) :
    step.freeEquiv R z p = z (step.perm.symm p) := by
  change Finsupp.equivMapDomain step.perm z p = z (step.perm.symm p); simp

/-- `CommunicationSuperstep.id` induces `LinearEquiv.refl` on `(Σ s : P, I s) →₀ R`. -/
@[simp]
theorem freeEquiv_id (R : Type u) [CommRing R] :
    (id : CommunicationSuperstep P I).freeEquiv R = LinearEquiv.refl R ((Σ s : P, I s) →₀ R) :=
  Finsupp.domLCongr_refl

/-- Categorical bridge: `step.freeEquiv R` coincides with `U(V[r_s | s ∈ P])`. -/
theorem forget_free_map_eq_freeEquiv (R : Type u) [CommRing R] (step : CommunicationSuperstep P I)
    (z : (Σ s : P, I s) →₀ R) :
    ((CategoryTheory.forget (ModuleCat.{u} R)).map
      ((ModuleCat.free R).map
        (TypeCat.ofHom (step.perm : (Σ s : P, I s) → (Σ s : P, I s))))) z =
      step.freeEquiv R z :=
  (Finsupp.equivMapDomain_eq_mapDomain step.perm z).symm

/-- Direct-sum automorphism on `⨁ s : P, (I s →₀ R)` induced by `step`. -/
noncomputable def directSumEquiv (R : Type u) [CommRing R] (step : CommunicationSuperstep P I) :
    (⨁ s : P, (I s →₀ R)) ≃ₗ[R] (⨁ s : P, (I s →₀ R)) :=
  (sigmaFreeEquivDirectSum R I).symm.trans ((step.freeEquiv R).trans (sigmaFreeEquivDirectSum R I))

/-- Unfolding identity for `CommunicationSuperstep.directSumEquiv`. -/
theorem directSumEquiv_def (R : Type u) [CommRing R] (step : CommunicationSuperstep P I) :
    step.directSumEquiv R =
      (sigmaFreeEquivDirectSum R I).symm.trans
        ((step.freeEquiv R).trans (sigmaFreeEquivDirectSum R I)) := rfl

/-- `step.directSumEquiv R` sends `DirectSum.lof R P _ s (Finsupp.single k c)` to
`DirectSum.lof R P _ (step.targetProc s k) (Finsupp.single (step.targetIdx s k) c)`. -/
@[simp]
theorem directSumEquiv_lof_single (R : Type u) [CommRing R] [DecidableEq P]
    (step : CommunicationSuperstep P I) (s : P) (k : I s) (c : R) :
    step.directSumEquiv R (DirectSum.lof R P (fun s ↦ I s →₀ R) s (Finsupp.single k c)) =
      DirectSum.lof R P (fun s ↦ I s →₀ R) (step.targetProc s k)
        (Finsupp.single (step.targetIdx s k) c) := by
  rw [directSumEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    sigmaFreeEquivDirectSum_symm_lof_single, freeEquiv_single, sigmaFreeEquivDirectSum_single]

/-- Coordinate formula for `step.directSumEquiv R y` at `(s', k')`. -/
@[simp]
theorem directSumEquiv_apply (R : Type u) [CommRing R] (step : CommunicationSuperstep P I)
    (y : ⨁ s : P, (I s →₀ R)) (s' : P) (k' : I s') :
    step.directSumEquiv R y s' k' =
      y (step.perm.symm ⟨s', k'⟩).1 (step.perm.symm ⟨s', k'⟩).2 := by simp [directSumEquiv]

/-- Evaluating `step.directSumEquiv R y` at `(step.targetProc s k, step.targetIdx s k)` yields
`y s k`. -/
theorem directSumEquiv_target (R : Type u) [CommRing R] (step : CommunicationSuperstep P I)
    (y : ⨁ s : P, (I s →₀ R)) (s : P) (k : I s) :
    step.directSumEquiv R y (step.targetProc s k) (step.targetIdx s k) = y s k := by
  rw [directSumEquiv_apply]
  change Sigma.uncurry (fun s₀ k₀ ↦ y s₀ k₀) (step.perm.symm (step.perm ⟨s, k⟩)) = y s k
  rw [step.perm.symm_apply_apply]; rfl

/-- `CommunicationSuperstep.id` induces `LinearEquiv.refl` on `⨁ s : P, (I s →₀ R)`. -/
@[simp]
theorem directSumEquiv_id (R : Type u) [CommRing R] :
    (id : CommunicationSuperstep P I).directSumEquiv R =
      LinearEquiv.refl R (⨁ s : P, (I s →₀ R)) := by ext y s k; simp [directSumEquiv]

/-- Array-level local execution of a communication superstep for arbitrary processor and value
types. -/
def evalLocalArray {α : Type*} (step : CommunicationSuperstep P I) (X : (s : P) → I s → α)
    (s' : P) (k' : I s') : α := X (step.perm.symm ⟨s', k'⟩).1 (step.perm.symm ⟨s', k'⟩).2

/-- Unfolding identity for `CommunicationSuperstep.evalLocalArray`. -/
theorem evalLocalArray_def {α : Type*} (step : CommunicationSuperstep P I)
    (X : (s : P) → I s → α) :
    step.evalLocalArray X = fun s' k' ↦ X (step.perm.symm ⟨s', k'⟩).1 (step.perm.symm ⟨s', k'⟩).2 :=
  rfl

/-- Target-index transfer law `Z^{(ψ(s, k))}[ρ(s, k)] = X^{(s)}[k]` for `evalLocalArray`. -/
@[simp, grind =]
theorem evalLocalArray_target {α : Type*} (step : CommunicationSuperstep P I)
    (X : (s : P) → I s → α) (s : P) (k : I s) :
    step.evalLocalArray X (step.targetProc s k) (step.targetIdx s k) = X s k := by
  change Sigma.uncurry X (step.perm.symm (step.perm ⟨s, k⟩)) = X s k
  rw [step.perm.symm_apply_apply]; rfl

/-- `CommunicationSuperstep.id` acts as the identity under `evalLocalArray`. -/
@[simp]
theorem evalLocalArray_id {α : Type*} (X : (s : P) → I s → α) :
    (id : CommunicationSuperstep P I).evalLocalArray X = X := rfl

/-- Processor-local free-module execution of a communication superstep over `[Fintype P]`. -/
noncomputable def evalLocal (R : Type u) [CommRing R] [Fintype P]
    (step : CommunicationSuperstep P I) (X : (s : P) → (I s →₀ R)) : (s : P) → (I s →₀ R) :=
  directSumEquivPiFree R (fun s ↦ I s →₀ R)
    (step.directSumEquiv R ((directSumEquivPiFree R (fun s ↦ I s →₀ R)).symm X))

/-- Unfolding identity for `CommunicationSuperstep.evalLocal`. -/
theorem evalLocal_def (R : Type u) [CommRing R] [Fintype P] (step : CommunicationSuperstep P I)
    (X : (s : P) → (I s →₀ R)) :
    step.evalLocal R X =
      directSumEquivPiFree R (fun s ↦ I s →₀ R)
        (step.directSumEquiv R ((directSumEquivPiFree R (fun s ↦ I s →₀ R)).symm X)) := rfl

/-- Pointwise evaluation of `step.evalLocal R X` agrees with `step.evalLocalArray`. -/
theorem evalLocal_apply_eq_evalLocalArray (R : Type u) [CommRing R] [Fintype P]
    (step : CommunicationSuperstep P I) (X : (s : P) → (I s →₀ R)) (s' : P) (k' : I s') :
    step.evalLocal R X s' k' = step.evalLocalArray (fun s k ↦ X s k) s' k' := by
  simp [evalLocal, evalLocalArray]

/-- Target-index transfer law `Z^{(ψ(s, k))}[ρ(s, k)] = X^{(s)}[k]` for `evalLocal`. -/
@[simp, grind =]
theorem evalLocal_target (R : Type u) [CommRing R] [Fintype P] (step : CommunicationSuperstep P I)
    (X : (s : P) → (I s →₀ R)) (s : P) (k : I s) :
    step.evalLocal R X (step.targetProc s k) (step.targetIdx s k) = X s k := by
  rw [evalLocal_apply_eq_evalLocalArray, evalLocalArray_target]

/-- `CommunicationSuperstep.id` acts as the identity under `evalLocal`. -/
@[simp]
theorem evalLocal_id (R : Type u) [CommRing R] [Fintype P] (X : (s : P) → (I s →₀ R)) :
    (id : CommunicationSuperstep P I).evalLocal R X = X := by ext s k; simp [evalLocal]

/-- Commutativity between `step.directSumEquiv R` and `step.evalLocal R` under
`directSumEquivPiFree`. -/
theorem directSumEquivPiFree_directSumEquiv (R : Type u) [CommRing R] [Fintype P]
    (step : CommunicationSuperstep P I) (y : ⨁ s : P, (I s →₀ R)) :
    directSumEquivPiFree R (fun s ↦ I s →₀ R) (step.directSumEquiv R y) =
      step.evalLocal R (directSumEquivPiFree R (fun s ↦ I s →₀ R) y) := by simp [evalLocal]

end CommunicationSuperstep

/-! ### Section 3.5: Superstep schedules, linear BSP algorithms, and schedule padding -/

/-- Tag distinguishing the two kinds of supersteps in a BSP schedule. -/
inductive SuperstepKind : Type
  | computation
  | communication
  deriving DecidableEq, Repr

/-- Typed sequence of computation and communication supersteps over processor type `P`. -/
inductive SuperstepSeq (R : Type u) [CommRing R] (P : Type u) :
    List SuperstepKind → (P → Type u) → (P → Type u) → Type (u + 1)
  | nil {I : P → Type u} : SuperstepSeq R P [] I I
  | comp {ks : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
      (step : ComputationSuperstep R P I₁ I₂) (rest : SuperstepSeq R P ks I₂ I₃) :
      SuperstepSeq R P (.computation :: ks) I₁ I₃
  | comm {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
      (step : CommunicationSuperstep P I₁) (rest : SuperstepSeq R P ks I₁ I₂) :
      SuperstepSeq R P (.communication :: ks) I₁ I₂

/-- Witness that a superstep schedule `ks` embeds into `ks'` by inserting identity supersteps. -/
inductive ScheduleEmbedding : List SuperstepKind → List SuperstepKind → Type
  | nil : ScheduleEmbedding [] []
  | skip {ks ks' : List SuperstepKind} (k : SuperstepKind) (emb : ScheduleEmbedding ks ks') :
      ScheduleEmbedding ks (k :: ks')
  | keep {ks ks' : List SuperstepKind} (k : SuperstepKind) (emb : ScheduleEmbedding ks ks') :
      ScheduleEmbedding (k :: ks) (k :: ks')

namespace ScheduleEmbedding

/-- Reflexive schedule embedding inserting zero supersteps. -/
def refl : (ks : List SuperstepKind) → ScheduleEmbedding ks ks
  | [] => .nil
  | k :: ks => .keep k (refl ks)

/-- Embedding `ks` into `ksPre ++ ks` by prepending `ksPre` as skipped identity slots. -/
def ofPrefix : (ksPre ks : List SuperstepKind) → ScheduleEmbedding ks (ksPre ++ ks)
  | [], ks => refl ks
  | k :: ksPre, ks => .skip k (ofPrefix ksPre ks)

/-- Embedding `ks` into `ks ++ ksPost` by appending `ksPost` as skipped identity slots. -/
def ofSuffix : (ks ksPost : List SuperstepKind) → ScheduleEmbedding ks (ks ++ ksPost)
  | [], [] => .nil
  | [], k :: ksPost => .skip k (ofSuffix [] ksPost)
  | k :: ks, ksPost => .keep k (ofSuffix ks ksPost)

/-- Every sublist relation `List.Sublist ks ks'` admits a `ScheduleEmbedding ks ks'`. -/
theorem nonempty_of_sublist {ks ks' : List SuperstepKind} (h : List.Sublist ks ks') :
    Nonempty (ScheduleEmbedding ks ks') := by
  induction h with
  | slnil => exact ⟨.nil⟩
  | cons a _ ih => obtain ⟨emb⟩ := ih; exact ⟨.skip a emb⟩
  | cons_cons a _ ih => obtain ⟨emb⟩ := ih; exact ⟨.keep a emb⟩

end ScheduleEmbedding

namespace SuperstepSeq

variable {R : Type u} [CommRing R] {P : Type u}

/-- Sequential concatenation of two superstep sequences `seq₁` and `seq₂`. -/
def append {ks₁ ks₂ : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
    (seq₁ : SuperstepSeq R P ks₁ I₁ I₂) (seq₂ : SuperstepSeq R P ks₂ I₂ I₃) :
    SuperstepSeq R P (ks₁ ++ ks₂) I₁ I₃ :=
  match seq₁ with
  | .nil => seq₂
  | .comp step rest => .comp step (rest.append seq₂)
  | .comm step rest => .comm step (rest.append seq₂)

/-- Appending `seq` after `.nil` returns `seq`. -/
@[simp] theorem nil_append {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (seq : SuperstepSeq R P ks I₁ I₂) : (nil : SuperstepSeq R P [] I₁ I₁).append seq = seq := rfl

/-- Direct-sum `R`-linear map `(⨁ s : P, (Iin s →₀ R)) →ₗ[R] (⨁ s : P, (Iout s →₀ R))` of `seq`. -/
noncomputable def directSumMap {ks : List SuperstepKind} {Iin Iout : P → Type u}
    (seq : SuperstepSeq R P ks Iin Iout) :
    (⨁ s : P, (Iin s →₀ R)) →ₗ[R] (⨁ s : P, (Iout s →₀ R)) :=
  match seq with
  | .nil => LinearMap.id
  | .comp step rest => rest.directSumMap ∘ₗ step.directSumMap
  | .comm step rest => rest.directSumMap ∘ₗ (step.directSumEquiv R).toLinearMap

/-- `SuperstepSeq.nil` induces `LinearMap.id` on the direct sum. -/
@[simp] theorem directSumMap_nil {I : P → Type u} :
    (nil : SuperstepSeq R P [] I I).directSumMap = LinearMap.id := rfl

/-- `SuperstepSeq.comp step rest` composes `step.directSumMap` followed by `rest.directSumMap`. -/
@[simp] theorem directSumMap_comp {ks : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
    (step : ComputationSuperstep R P I₁ I₂) (rest : SuperstepSeq R P ks I₂ I₃) :
    (comp step rest).directSumMap = rest.directSumMap ∘ₗ step.directSumMap := rfl

/-- `SuperstepSeq.comm` composes `step.directSumEquiv R` followed by `rest.directSumMap`. -/
@[simp] theorem directSumMap_comm {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (step : CommunicationSuperstep P I₁) (rest : SuperstepSeq R P ks I₁ I₂) :
    (comm step rest).directSumMap = rest.directSumMap ∘ₗ (step.directSumEquiv R).toLinearMap := rfl

/-- `directSumMap` sends `append` to `seq₂.directSumMap ∘ₗ seq₁.directSumMap`. -/
@[simp] theorem directSumMap_append {ks₁ ks₂ : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
    (seq₁ : SuperstepSeq R P ks₁ I₁ I₂) (seq₂ : SuperstepSeq R P ks₂ I₂ I₃) :
    (seq₁.append seq₂).directSumMap = seq₂.directSumMap ∘ₗ seq₁.directSumMap := by
  induction seq₁ with
  | nil => simp
  | comp step rest ih => simp [append, ih, LinearMap.comp_assoc]
  | comm step rest ih => simp [append, ih, LinearMap.comp_assoc]

/-- Processor-local execution of a superstep sequence over `[Fintype P]`. -/
noncomputable def evalLocal [Fintype P] {ks : List SuperstepKind} {Iin Iout : P → Type u}
    (seq : SuperstepSeq R P ks Iin Iout) (X : (s : P) → (Iin s →₀ R)) : (s : P) → (Iout s →₀ R) :=
  match seq with
  | .nil => X
  | .comp step rest => rest.evalLocal (step.evalLocal X)
  | .comm step rest => rest.evalLocal (step.evalLocal R X)

/-- `SuperstepSeq.nil` acts as the identity under `evalLocal`. -/
@[simp] theorem evalLocal_nil [Fintype P] {I : P → Type u} (X : (s : P) → (I s →₀ R)) :
    (nil : SuperstepSeq R P [] I I).evalLocal X = X := rfl

/-- `SuperstepSeq.comp` executes `step.evalLocal` followed by `rest.evalLocal`. -/
@[simp] theorem evalLocal_comp [Fintype P] {ks : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
    (step : ComputationSuperstep R P I₁ I₂) (rest : SuperstepSeq R P ks I₂ I₃)
    (X : (s : P) → (I₁ s →₀ R)) :
    (comp step rest).evalLocal X = rest.evalLocal (step.evalLocal X) := rfl

/-- `SuperstepSeq.comm` executes `step.evalLocal R` followed by `rest.evalLocal`. -/
@[simp] theorem evalLocal_comm [Fintype P] {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (step : CommunicationSuperstep P I₁) (rest : SuperstepSeq R P ks I₁ I₂)
    (X : (s : P) → (I₁ s →₀ R)) :
    (comm step rest).evalLocal X = rest.evalLocal (step.evalLocal R X) := rfl

/-- `evalLocal` of `seq₁.append seq₂` runs `seq₁.evalLocal` followed by `seq₂.evalLocal`. -/
@[simp] theorem evalLocal_append [Fintype P] {ks₁ ks₂ : List SuperstepKind} {I₁ I₂ I₃ : P → Type u}
    (seq₁ : SuperstepSeq R P ks₁ I₁ I₂) (seq₂ : SuperstepSeq R P ks₂ I₂ I₃)
    (X : (s : P) → (I₁ s →₀ R)) :
    (seq₁.append seq₂).evalLocal X = seq₂.evalLocal (seq₁.evalLocal X) := by
  induction seq₁ with
  | nil => rfl
  | comp step rest ih => exact ih seq₂ (step.evalLocal X)
  | comm step rest ih => exact ih seq₂ (step.evalLocal R X)

/-- Commutativity between `seq.directSumMap` and `seq.evalLocal` across `directSumEquivPiFree`. -/
theorem directSumEquivPiFree_directSumMap [Fintype P] {ks : List SuperstepKind}
    {Iin Iout : P → Type u} (seq : SuperstepSeq R P ks Iin Iout) (y : ⨁ s : P, (Iin s →₀ R)) :
    directSumEquivPiFree R (fun s ↦ Iout s →₀ R) (seq.directSumMap y) =
      seq.evalLocal (directSumEquivPiFree R (fun s ↦ Iin s →₀ R) y) := by
  induction seq with
  | nil => rfl
  | comp step rest ih => simp [ih, ComputationSuperstep.directSumEquivPiFree_directSumMap]
  | comm step rest ih => simp [ih, CommunicationSuperstep.directSumEquivPiFree_directSumEquiv]

/-- Symmetric form of `directSumEquivPiFree_directSumMap` on local state `X`. -/
theorem directSumMap_directSumEquivPiFree_symm [Fintype P] {ks : List SuperstepKind}
    {Iin Iout : P → Type u} (seq : SuperstepSeq R P ks Iin Iout) (X : (s : P) → (Iin s →₀ R)) :
    seq.directSumMap ((directSumEquivPiFree R (fun s ↦ Iin s →₀ R)).symm X) =
      (directSumEquivPiFree R (fun s ↦ Iout s →₀ R)).symm (seq.evalLocal X) := by
  apply (directSumEquivPiFree R (fun s ↦ Iout s →₀ R)).injective
  rw [directSumEquivPiFree_directSumMap, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (R P) in
/-- Sequence of identity supersteps matching an arbitrary schedule `ks`. -/
noncomputable def idSeq :
    (ks : List SuperstepKind) → (I : P → Type u) → SuperstepSeq R P ks I I
  | [], _ => .nil
  | .computation :: ks, I => .comp ComputationSuperstep.id (idSeq ks I)
  | .communication :: ks, I => .comm CommunicationSuperstep.id (idSeq ks I)

/-- `SuperstepSeq.idSeq` induces `LinearMap.id` on the direct sum. -/
@[simp] theorem directSumMap_idSeq (ks : List SuperstepKind) (I : P → Type u) :
    (idSeq R P ks I).directSumMap = LinearMap.id := by
  induction ks with | nil => rfl | cons k ks ih => cases k <;> simp [idSeq, ih]

/-- `SuperstepSeq.idSeq` acts as the identity under `evalLocal`. -/
@[simp] theorem evalLocal_idSeq [Fintype P] (ks : List SuperstepKind) (I : P → Type u)
    (X : (s : P) → (I s →₀ R)) : (idSeq R P ks I).evalLocal X = X := by
  induction ks with | nil => rfl | cons k ks ih => cases k <;> simp [idSeq, ih]

/-- Prepend a single identity computation superstep to `seq`. -/
noncomputable def padCompHead {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (seq : SuperstepSeq R P ks I₁ I₂) : SuperstepSeq R P (.computation :: ks) I₁ I₂ :=
  .comp ComputationSuperstep.id seq

/-- Prepend a single identity communication superstep to `seq`. -/
def padCommHead {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (seq : SuperstepSeq R P ks I₁ I₂) : SuperstepSeq R P (.communication :: ks) I₁ I₂ :=
  .comm CommunicationSuperstep.id seq

/-- Pad `seq` into a larger schedule `ks'` along `ScheduleEmbedding ks ks'`. -/
noncomputable def padScheduleTo {ks ks' : List SuperstepKind} {I₁ I₂ : P → Type u}
    (emb : ScheduleEmbedding ks ks') (seq : SuperstepSeq R P ks I₁ I₂) :
    SuperstepSeq R P ks' I₁ I₂ :=
  match emb, seq with
  | .nil, .nil => .nil
  | .skip .computation emb', s => .comp ComputationSuperstep.id (padScheduleTo emb' s)
  | .skip .communication emb', s => .comm CommunicationSuperstep.id (padScheduleTo emb' s)
  | .keep .computation emb', .comp step rest => .comp step (padScheduleTo emb' rest)
  | .keep .communication emb', .comm step rest => .comm step (padScheduleTo emb' rest)

/-- `padCompHead` preserves `directSumMap`. -/
@[simp] theorem directSumMap_padCompHead {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (seq : SuperstepSeq R P ks I₁ I₂) : seq.padCompHead.directSumMap = seq.directSumMap := by
  simp [padCompHead]

/-- `padCommHead` preserves `directSumMap`. -/
@[simp] theorem directSumMap_padCommHead {ks : List SuperstepKind} {I₁ I₂ : P → Type u}
    (seq : SuperstepSeq R P ks I₁ I₂) : seq.padCommHead.directSumMap = seq.directSumMap := by
  simp [padCommHead]

/-- `padScheduleTo` preserves `directSumMap` for every schedule embedding. -/
@[simp] theorem directSumMap_padScheduleTo {ks ks' : List SuperstepKind} {I₁ I₂ : P → Type u}
    (emb : ScheduleEmbedding ks ks') (seq : SuperstepSeq R P ks I₁ I₂) :
    (seq.padScheduleTo emb).directSumMap = seq.directSumMap := by
  induction emb generalizing I₁ with
  | nil => cases seq; rfl
  | skip k emb' ih => cases k <;> simp [padScheduleTo, ih]
  | keep k emb' ih =>
    cases seq with
    | comp step rest => simp [padScheduleTo, ih]
    | comm step rest => simp [padScheduleTo, ih]

end SuperstepSeq

/-- A linear Bulk Synchronous Parallel (BSP) algorithm over commutative ring `R`, processor type
`P`, superstep schedule `ks : List SuperstepKind`, and global input/output index sets `Ix, Iy`. -/
structure LinearBSPAlgorithm (R : Type u) [CommRing R] (P : Type u) (ks : List SuperstepKind)
    (Ix Iy : Type u) : Type (u + 1) where
  /-- Processor-local input index family. -/
  Iin : P → Type u
  /-- Processor-local output index family. -/
  Iout : P → Type u
  /-- Input data distribution from `Iin` to `Ix`. -/
  inDistr : Distribution P Iin Ix
  /-- Output data distribution from `Iout` to `Iy`. -/
  outDistr : Distribution P Iout Iy
  /-- Sequence of linear computation and index-permuting communication supersteps. -/
  steps : SuperstepSeq R P ks Iin Iout

namespace LinearBSPAlgorithm

variable {R : Type u} [CommRing R] {P : Type u}

/-- Global `R`-linear map `(Ix →₀ R) →ₗ[R] (Iy →₀ R)` computed by `A` via its direct-sum
factorization. -/
noncomputable def globalLinearMap {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : (Ix →₀ R) →ₗ[R] (Iy →₀ R) :=
  (A.outDistr.directSumEquiv R).toLinearMap ∘ₗ A.steps.directSumMap ∘ₗ
    (A.inDistr.directSumEquiv R).symm.toLinearMap

/-- Unfolding identity for `LinearBSPAlgorithm.globalLinearMap`. -/
theorem globalLinearMap_def {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) :
    A.globalLinearMap =
      (A.outDistr.directSumEquiv R).toLinearMap ∘ₗ A.steps.directSumMap ∘ₗ
        (A.inDistr.directSumEquiv R).symm.toLinearMap := rfl

/-- Concrete processor-wise execution of `A` on `x : Ix →₀ R` over `[Fintype P]`. -/
noncomputable def runGlobal [Fintype P] {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (x : Ix →₀ R) : Iy →₀ R :=
  A.outDistr.piFreeEquiv R (A.steps.evalLocal ((A.inDistr.piFreeEquiv R).symm x))

/-- Unfolding identity for `LinearBSPAlgorithm.runGlobal`. -/
theorem runGlobal_def [Fintype P] {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (x : Ix →₀ R) :
    A.runGlobal x =
      A.outDistr.piFreeEquiv R (A.steps.evalLocal ((A.inDistr.piFreeEquiv R).symm x)) := rfl

/-- Processor-wise execution `A.runGlobal x` equals `A.globalLinearMap x`. -/
@[simp]
theorem runGlobal_eq_globalLinearMap [Fintype P] {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (x : Ix →₀ R) :
    A.runGlobal x = A.globalLinearMap x := by
  have hIn : (A.inDistr.piFreeEquiv R).symm x =
      directSumEquivPiFree R (fun s ↦ A.Iin s →₀ R) ((A.inDistr.directSumEquiv R).symm x) := by
    simp [Distribution.piFreeEquiv]
  rw [runGlobal, hIn, ← SuperstepSeq.directSumEquivPiFree_directSumMap,
    Distribution.piFreeEquiv_directSumEquivPiFree, globalLinearMap]; rfl

/-- Global `R`-linear map `(Ix → R) →ₗ[R] (Iy → R)` on finite arrays induced by `A`. -/
noncomputable def globalArrayLinearMap {ks : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (A : LinearBSPAlgorithm R P ks Ix Iy) : (Ix → R) →ₗ[R] (Iy → R) :=
  (freeToArrayEquiv R Iy).toLinearMap ∘ₗ A.globalLinearMap ∘ₗ
    (freeToArrayEquiv R Ix).symm.toLinearMap

/-- Unfolding identity for `LinearBSPAlgorithm.globalArrayLinearMap`. -/
theorem globalArrayLinearMap_def {ks : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (A : LinearBSPAlgorithm R P ks Ix Iy) :
    A.globalArrayLinearMap =
      (freeToArrayEquiv R Iy).toLinearMap ∘ₗ A.globalLinearMap ∘ₗ
        (freeToArrayEquiv R Ix).symm.toLinearMap := rfl

/-- Evaluating `A.globalArrayLinearMap` on `freeToArrayEquiv R Ix x` matches
`freeToArrayEquiv R Iy (A.globalLinearMap x)`. -/
@[simp]
theorem globalArrayLinearMap_freeToArrayEquiv {ks : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (A : LinearBSPAlgorithm R P ks Ix Iy) (x : Ix →₀ R) :
    A.globalArrayLinearMap (freeToArrayEquiv R Ix x) =
      freeToArrayEquiv R Iy (A.globalLinearMap x) := by simp [globalArrayLinearMap]

/-- Predicate asserting that `A` computes the free-module linear map `f`. -/
def Computes {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) : Prop :=
  A.globalLinearMap = f

/-- Unfolding identity for `LinearBSPAlgorithm.Computes`. -/
theorem computes_def {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) :
    A.Computes f = (A.globalLinearMap = f) := rfl

/-- Characterization of `A.Computes f` as `A.globalLinearMap = f`. -/
@[simp, grind =]
theorem computes_iff {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) :
    A.Computes f ↔ A.globalLinearMap = f := Iff.rfl

/-- Predicate asserting that `A` computes the array linear map `F : (Ix → R) →ₗ[R] (Iy → R)`. -/
def ComputesOnArrays {ks : List SuperstepKind} {Ix Iy : Type u} [Finite Ix] [Finite Iy]
    (A : LinearBSPAlgorithm R P ks Ix Iy) (F : (Ix → R) →ₗ[R] (Iy → R)) : Prop :=
  A.globalArrayLinearMap = F

/-- Unfolding identity for `LinearBSPAlgorithm.ComputesOnArrays`. -/
theorem computesOnArrays_def {ks : List SuperstepKind} {Ix Iy : Type u} [Finite Ix] [Finite Iy]
    (A : LinearBSPAlgorithm R P ks Ix Iy) (F : (Ix → R) →ₗ[R] (Iy → R)) :
    A.ComputesOnArrays F = (A.globalArrayLinearMap = F) := rfl

/-- Characterization of `A.ComputesOnArrays F` as `A.globalArrayLinearMap = F`. -/
@[simp, grind =]
theorem computesOnArrays_iff {ks : List SuperstepKind} {Ix Iy : Type u} [Finite Ix] [Finite Iy]
    (A : LinearBSPAlgorithm R P ks Ix Iy) (F : (Ix → R) →ₗ[R] (Iy → R)) :
    A.ComputesOnArrays F ↔ A.globalArrayLinearMap = F := Iff.rfl

/-- Equivalence between `A.ComputesOnArrays F` and `A.Computes` of the transported linear map. -/
theorem computesOnArrays_iff_computes {ks : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (A : LinearBSPAlgorithm R P ks Ix Iy)
    (F : (Ix → R) →ₗ[R] (Iy → R)) :
    A.ComputesOnArrays F ↔
      A.Computes
        ((freeToArrayEquiv R Iy).symm.toLinearMap ∘ₗ F ∘ₗ (freeToArrayEquiv R Ix).toLinearMap) := by
  simp only [computesOnArrays_iff, computes_iff, globalArrayLinearMap]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; ext x i; simp
  · rw [h]; ext X i; simp

/-- Sequential composition of two linear BSP algorithms `A₁` and `A₂` sharing their intermediate
local index family and distribution. -/
def seqComp {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : Type u}
    (A₁ : LinearBSPAlgorithm R P ks₁ Ix Iy) (A₂ : LinearBSPAlgorithm R P ks₂ Iy Iz)
    (hI : A₁.Iout = A₂.Iin := by rfl) (_hD : hI ▸ A₁.outDistr = A₂.inDistr := by rfl) :
    LinearBSPAlgorithm R P (ks₁ ++ ks₂) Ix Iz :=
  ⟨A₁.Iin, A₂.Iout, A₁.inDistr, A₂.outDistr, A₁.steps.append (hI ▸ A₂.steps)⟩

/-- Sequential composition `A₁.seqComp A₂` computes `A₂.globalLinearMap ∘ₗ A₁.globalLinearMap`. -/
@[simp]
theorem seqComp_globalLinearMap {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : Type u}
    (A₁ : LinearBSPAlgorithm R P ks₁ Ix Iy) (A₂ : LinearBSPAlgorithm R P ks₂ Iy Iz)
    (hI : A₁.Iout = A₂.Iin) (hD : hI ▸ A₁.outDistr = A₂.inDistr) :
    (A₁.seqComp A₂ hI hD).globalLinearMap = A₂.globalLinearMap ∘ₗ A₁.globalLinearMap := by
  obtain ⟨Iin₁, Iout₁, inD₁, outD₁, steps₁⟩ := A₁; obtain ⟨Iin₂, Iout₂, inD₂, outD₂, steps₂⟩ := A₂
  dsimp at hI hD; subst hI; dsimp at hD; subst hD; apply LinearMap.ext; intro x
  simp only [seqComp, globalLinearMap, SuperstepSeq.directSumMap_append, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl

/-- Sequential composition `A₁.seqComp A₂` computes
`A₂.globalArrayLinearMap ∘ₗ A₁.globalArrayLinearMap` on finite arrays. -/
@[simp]
theorem seqComp_globalArrayLinearMap {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : Type u}
    [Finite Ix] [Finite Iy] [Finite Iz]
    (A₁ : LinearBSPAlgorithm R P ks₁ Ix Iy) (A₂ : LinearBSPAlgorithm R P ks₂ Iy Iz)
    (hI : A₁.Iout = A₂.Iin) (hD : hI ▸ A₁.outDistr = A₂.inDistr) :
    (A₁.seqComp A₂ hI hD).globalArrayLinearMap =
      A₂.globalArrayLinearMap ∘ₗ A₁.globalArrayLinearMap := by
  apply LinearMap.ext; intro X; simp [globalArrayLinearMap, seqComp_globalLinearMap]

/-- If `A₁` computes `f₁` and `A₂` computes `f₂`, then `A₁.seqComp A₂` computes `f₂ ∘ₗ f₁`. -/
theorem seqComp_computes {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : Type u}
    {A₁ : LinearBSPAlgorithm R P ks₁ Ix Iy} {A₂ : LinearBSPAlgorithm R P ks₂ Iy Iz}
    {f₁ : (Ix →₀ R) →ₗ[R] (Iy →₀ R)} {f₂ : (Iy →₀ R) →ₗ[R] (Iz →₀ R)}
    (h₁ : A₁.Computes f₁) (h₂ : A₂.Computes f₂)
    (hI : A₁.Iout = A₂.Iin := by rfl) (hD : hI ▸ A₁.outDistr = A₂.inDistr := by rfl) :
    (A₁.seqComp A₂ hI hD).Computes (f₂ ∘ₗ f₁) := by
  rw [computes_iff, seqComp_globalLinearMap, h₁, h₂]

/-- If `A₁` computes `F₁` on arrays and `A₂` computes `F₂` on arrays, then `A₁.seqComp A₂` computes
`F₂ ∘ₗ F₁` on arrays. -/
theorem seqComp_computesOnArrays {ks₁ ks₂ : List SuperstepKind} {Ix Iy Iz : Type u}
    [Finite Ix] [Finite Iy] [Finite Iz]
    {A₁ : LinearBSPAlgorithm R P ks₁ Ix Iy} {A₂ : LinearBSPAlgorithm R P ks₂ Iy Iz}
    {F₁ : (Ix → R) →ₗ[R] (Iy → R)} {F₂ : (Iy → R) →ₗ[R] (Iz → R)}
    (h₁ : A₁.ComputesOnArrays F₁) (h₂ : A₂.ComputesOnArrays F₂)
    (hI : A₁.Iout = A₂.Iin := by rfl) (hD : hI ▸ A₁.outDistr = A₂.inDistr := by rfl) :
    (A₁.seqComp A₂ hI hD).ComputesOnArrays (F₂ ∘ₗ F₁) := by
  rw [computesOnArrays_iff, seqComp_globalArrayLinearMap, h₁, h₂]

/-- Prepend a single identity computation superstep to `A`. -/
noncomputable def padCompHead {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : LinearBSPAlgorithm R P (.computation :: ks) Ix Iy :=
  ⟨A.Iin, A.Iout, A.inDistr, A.outDistr, A.steps.padCompHead⟩

/-- Prepend a single identity communication superstep to `A`. -/
def padCommHead {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : LinearBSPAlgorithm R P (.communication :: ks) Ix Iy :=
  ⟨A.Iin, A.Iout, A.inDistr, A.outDistr, A.steps.padCommHead⟩

/-- Pad `A` to a larger schedule `ks'` along `emb : ScheduleEmbedding ks ks'`. -/
noncomputable def padScheduleTo {ks ks' : List SuperstepKind} {Ix Iy : Type u}
    (emb : ScheduleEmbedding ks ks') (A : LinearBSPAlgorithm R P ks Ix Iy) :
    LinearBSPAlgorithm R P ks' Ix Iy :=
  ⟨A.Iin, A.Iout, A.inDistr, A.outDistr, A.steps.padScheduleTo emb⟩

/-- Pad `A` on the left with identity supersteps matching `ksPre`. -/
noncomputable def padLeft (ksPre : List SuperstepKind) {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : LinearBSPAlgorithm R P (ksPre ++ ks) Ix Iy :=
  A.padScheduleTo (ScheduleEmbedding.ofPrefix ksPre ks)

/-- Pad `A` on the right with identity supersteps matching `ksPost`. -/
noncomputable def padRight (ksPost : List SuperstepKind) {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : LinearBSPAlgorithm R P (ks ++ ksPost) Ix Iy :=
  A.padScheduleTo (ScheduleEmbedding.ofSuffix ks ksPost)

/-- `padCompHead` preserves `globalLinearMap`. -/
@[simp] theorem padCompHead_globalLinearMap {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : A.padCompHead.globalLinearMap = A.globalLinearMap := by
  dsimp [padCompHead, globalLinearMap]; rw [SuperstepSeq.directSumMap_padCompHead]

/-- `padCommHead` preserves `globalLinearMap`. -/
@[simp] theorem padCommHead_globalLinearMap {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) : A.padCommHead.globalLinearMap = A.globalLinearMap := by
  dsimp [padCommHead, globalLinearMap]; rw [SuperstepSeq.directSumMap_padCommHead]

/-- `padScheduleTo` preserves `globalLinearMap` for every schedule embedding. -/
@[simp] theorem padScheduleTo_globalLinearMap {ks ks' : List SuperstepKind} {Ix Iy : Type u}
    (emb : ScheduleEmbedding ks ks') (A : LinearBSPAlgorithm R P ks Ix Iy) :
    (A.padScheduleTo emb).globalLinearMap = A.globalLinearMap := by
  dsimp [padScheduleTo, globalLinearMap]; rw [SuperstepSeq.directSumMap_padScheduleTo]

/-- `padLeft` preserves `globalLinearMap`. -/
@[simp] theorem padLeft_globalLinearMap (ksPre : List SuperstepKind) {ks : List SuperstepKind}
    {Ix Iy : Type u} (A : LinearBSPAlgorithm R P ks Ix Iy) :
    (A.padLeft ksPre).globalLinearMap = A.globalLinearMap :=
  A.padScheduleTo_globalLinearMap (ScheduleEmbedding.ofPrefix ksPre ks)

/-- `padRight` preserves `globalLinearMap`. -/
@[simp] theorem padRight_globalLinearMap (ksPost : List SuperstepKind) {ks : List SuperstepKind}
    {Ix Iy : Type u} (A : LinearBSPAlgorithm R P ks Ix Iy) :
    (A.padRight ksPost).globalLinearMap = A.globalLinearMap :=
  A.padScheduleTo_globalLinearMap (ScheduleEmbedding.ofSuffix ks ksPost)

/-- `padScheduleTo` preserves `globalArrayLinearMap`. -/
@[simp] theorem padScheduleTo_globalArrayLinearMap {ks ks' : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (emb : ScheduleEmbedding ks ks')
    (A : LinearBSPAlgorithm R P ks Ix Iy) :
    (A.padScheduleTo emb).globalArrayLinearMap = A.globalArrayLinearMap := by
  simp [globalArrayLinearMap]

/-- `padCompHead` preserves `Computes`. -/
theorem padCompHead_computes {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) :
    A.padCompHead.Computes f ↔ A.Computes f := by simp

/-- `padCommHead` preserves `Computes`. -/
theorem padCommHead_computes {ks : List SuperstepKind} {Ix Iy : Type u}
    (A : LinearBSPAlgorithm R P ks Ix Iy) (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) :
    A.padCommHead.Computes f ↔ A.Computes f := by simp

/-- `padScheduleTo` preserves `Computes`. -/
theorem padScheduleTo_computes {ks ks' : List SuperstepKind} {Ix Iy : Type u}
    (emb : ScheduleEmbedding ks ks') (A : LinearBSPAlgorithm R P ks Ix Iy)
    (f : (Ix →₀ R) →ₗ[R] (Iy →₀ R)) : (A.padScheduleTo emb).Computes f ↔ A.Computes f := by simp

/-- `padScheduleTo` preserves `ComputesOnArrays`. -/
theorem padScheduleTo_computesOnArrays {ks ks' : List SuperstepKind} {Ix Iy : Type u}
    [Finite Ix] [Finite Iy] (emb : ScheduleEmbedding ks ks')
    (A : LinearBSPAlgorithm R P ks Ix Iy) (F : (Ix → R) →ₗ[R] (Iy → R)) :
    (A.padScheduleTo emb).ComputesOnArrays F ↔ A.ComputesOnArrays F := by simp

end LinearBSPAlgorithm

/-- Concrete non-degenerate `LinearBSPAlgorithm` on `cyclicDistribution (p * p) p hp ⟨p, rfl⟩`
combining a processor-indexed scalar-multiplication computation superstep and a transpose
communication superstep `⟨s, k⟩ ↦ ⟨k, s⟩` across `p` processors. -/
noncomputable def cyclicScaleTransposeBSP (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p)
    (α : Fin p → R) :
    LinearBSPAlgorithm R (Fin p) [.computation, .communication] (Fin (p * p)) (Fin (p * p)) :=
  let heq : p * p / p = p := Nat.mul_div_cancel p hp
  let φ := cyclicDistribution (p * p) p hp ⟨p, rfl⟩
  let compStep : ComputationSuperstep R (Fin p) (fun _ ↦ Fin (p * p / p))
      (fun _ ↦ Fin (p * p / p)) := ⟨fun s ↦ α s • LinearMap.id⟩
  let commEquiv : (Σ _ : Fin p, Fin (p * p / p)) ≃ (Σ _ : Fin p, Fin (p * p / p)) :=
    (Equiv.sigmaCongrRight fun _ ↦ finCongr heq).trans <|
      (Equiv.sigmaEquivProd (Fin p) (Fin p)).trans <| (Equiv.prodComm (Fin p) (Fin p)).trans <|
        (Equiv.sigmaEquivProd (Fin p) (Fin p)).symm.trans <|
          Equiv.sigmaCongrRight fun _ ↦ (finCongr heq).symm
  ⟨_, _, φ, φ, .comp compStep (.comm ⟨commEquiv⟩ .nil)⟩

/-- `cyclicScaleTransposeBSP` maps each global basis element `single (φ.compMap s k) 1` to
`single (φ.compMap (finCongr heq k) ((finCongr heq).symm s)) (α s)`. -/
theorem cyclicScaleTransposeBSP_globalLinearMap_single (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p)
    (α : Fin p → R) (s : Fin p) (k : Fin (p * p / p)) :
    let φ := cyclicDistribution (p * p) p hp ⟨p, rfl⟩
    let heq : p * p / p = p := Nat.mul_div_cancel p hp
    (cyclicScaleTransposeBSP R p hp α).globalLinearMap (Finsupp.single (φ.compMap s k) 1) =
      Finsupp.single (φ.compMap (finCongr heq k) ((finCongr heq).symm s)) (α s) := by
  dsimp only [cyclicScaleTransposeBSP, LinearBSPAlgorithm.globalLinearMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Distribution.directSumEquiv_symm_single_compMap, SuperstepSeq.directSumMap_comp,
    SuperstepSeq.directSumMap_comm, SuperstepSeq.directSumMap_nil, LinearMap.id_comp,
    ComputationSuperstep.directSumMap_lof, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one, CommunicationSuperstep.directSumEquiv_lof_single,
    Distribution.directSumEquiv_lof, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl

end Papers.arxiv_2510_00979
