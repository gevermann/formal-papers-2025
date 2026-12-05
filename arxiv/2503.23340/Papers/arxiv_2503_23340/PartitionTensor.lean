module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.KSubmodular
public import Papers.arxiv_2503_23340.InformationDistances

/-!
# $k$-Subpartition Tensorized Markov Chains and Tensorization Identities

This module formalizes $k$-subpartition coordinate groupings, tensorized marginal distributions,
tensorized keep-$S_j$-in and factorized Markov transition kernels, finite-product tensorization of
Markov entropy rate and Markov Kullback–Leibler divergence, and the four $k$-subpartition
information-theoretic objectives together with their exact additive and entropy-rate decompositions,
complement-set forms, nonnegativity, definiteness, and $k = 1$ reductions under standard Lean
axioms:

1. **Coordinate grouping and finite-product tensorization**: `subpartitionCoordEquiv` identifying
   $\mathcal{X}^{(\mathrm{supp}(\mathbf{S}))}$ with $\prod_{j=1}^k \mathcal{X}^{(S_j)}$, reindexing
   invariance `markovEntropyRate_reindex`, and product tensorization
   `markovEntropyRate_coordTensorMatrix` and `markovKLDiv_coordTensorMatrix`.
2. **Tensorized marginals and projected Markov kernels**: `kMarginalTensorDist`,
   `kKeepInTensorMatrix`, `kStationaryTensorMatrix`, and `kFullFactorMatrix`, together with
   probability-distribution, full-support, row-stochasticity, stationarity, stationary-projection,
   and support-domination theorems.
3. **Four $k$-subpartition objectives and $k = 1$ reductions**: `kKeepInEntropyRate`,
   `kDistToFact`, `kDistToIndep`, and `kDistToStat`, with exact tensorization and entropy-rate
   decompositions, complement-set identities on `KSubpartition.complIn`, vanishing at `⊥`,
   nonnegativity, definiteness, and $k = 1$ reductions along `KSubpartition.finOneOrderIso`. In
   accordance with Section 2.1 of the paper, entropy rate and Markov KL divergences of the product
   chain $\bigotimes_{j=1}^k P_\pi^{(S_j)}$ on $\prod_{j=1}^k \mathcal{X}^{(S_j)}$ are evaluated at
   its stationary distribution $\bigotimes_{j=1}^k \pi^{(S_j)}$ (`kMarginalTensorDist π S`), giving
   exact additive decompositions for all full-support $\pi$ and row-stochastic $P$.

## Main declarations

- `subpartitionCoordEquiv`, `subpartitionCoordEquiv_apply`, `subpartitionCoordEquiv_restrict`,
  `subpartitionCoordEquiv_symm_apply_of_mem`, `restrict_subpartitionCoordEquiv_symm`: canonical
  coordinate-grouping equivalence on `KSubpartition` supports.
- `markovEntropyRate_reindex`, `markovEntropyRate_coordTensorMatrix`,
  `markovKLDiv_coordTensorMatrix`: reindexing invariance and finite-product tensorization of Markov
  entropy rate and Markov KL divergence.
- `kMarginalTensorDist`, `isProbDist_kMarginalTensorDist`,
  `isFullSupportProbDist_kMarginalTensorDist`, `kKeepInTensorMatrix`, `kStationaryTensorMatrix`,
  `kFullFactorMatrix`, `isStochasticMatrix_kKeepInTensorMatrix`,
  `isStochasticMatrix_kStationaryTensorMatrix`, `isStochasticMatrix_kFullFactorMatrix`,
  `isStationaryMeasure_kKeepInTensorMatrix`, `kStationaryTensorMatrix_eq_stationaryProj`,
  `kFullFactorMatrix_dom`: tensorized marginal distributions and projected transition matrices.
- `kKeepInEntropyRate`, `kKeepInEntropyRate_bot`, `kKeepInEntropyRate_nonneg`,
  `kKeepInEntropyRate_eq_sum`, `kKeepInEntropyRate_eq_sum_keepInEdgeEntropy_sub`,
  `kKeepInEntropyRate_eq_sub_of_isProductProbDist`, `kKeepInEntropyRate_fin_one`: tensorized
  entropy rate and its edge-entropy and product-distribution decompositions.
- `kDistToFact`, `kDistToFact_bot`, `kDistToFact_nonneg`, `kDistToFact_eq_zero_iff`,
  `kDistToFact_eq_entropyRate`, `kDistToFact_fin_one`: tensorized distance to factorizability and
  its entropy-rate expansion.
- `kDistToIndep`, `kDistToIndep_bot`, `kDistToIndep_nonneg`, `kDistToIndep_eq_zero_iff`,
  `keepInCoord_kKeepInTensorMatrix_eq`, `kDistToIndep_eq_sum`, `kDistToIndep_complIn_eq_sum`,
  `kDistToIndep_fin_one`: tensorized distance to independence and its additive decomposition.
- `kDistToStat`, `kDistToStat_bot`, `kDistToStat_nonneg`, `kDistToStat_eq_zero_iff`,
  `kDistToStat_eq_sum`, `kDistToStat_complIn_eq_sum`, `kDistToStat_fin_one`: tensorized distance to
  stationarity and its additive decomposition.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{map:gen_entropy_rate}`: `kKeepInEntropyRate`, `kKeepInEntropyRate_bot`,
  `kKeepInEntropyRate_nonneg`, `kKeepInEntropyRate_eq_sum`,
  `kKeepInEntropyRate_eq_sum_keepInEdgeEntropy_sub`,
  `kKeepInEntropyRate_eq_sub_of_isProductProbDist`, `kKeepInEntropyRate_fin_one`.
- `\label{eq:map_generalized_dist2fact}`: `kFullFactorMatrix`, `kFullFactorMatrix_dom`,
  `kDistToFact`, `kDistToFact_bot`, `kDistToFact_nonneg`, `kDistToFact_eq_zero_iff`,
  `kDistToFact_eq_entropyRate`, `kDistToFact_fin_one`.
- `\label{eq:generalized_dist2indep}`,
  `\label{eq:map_gen_dist2indp_c}`: `kDistToIndep`, `kDistToIndep_bot`, `kDistToIndep_nonneg`,
  `kDistToIndep_eq_zero_iff`, `keepInCoord_kKeepInTensorMatrix_eq`, `kDistToIndep_eq_sum`,
  `kDistToIndep_complIn_eq_sum`, `kDistToIndep_fin_one`.
- `\label{eq:map_gen_dist2sta}`, `\label{eq:map_gen_dist2sta_c}`: `kStationaryTensorMatrix`,
  `kStationaryTensorMatrix_eq_stationaryProj`, `kDistToStat`, `kDistToStat_bot`,
  `kDistToStat_nonneg`, `kDistToStat_eq_zero_iff`, `kDistToStat_eq_sum`,
  `kDistToStat_complIn_eq_sum`, `kDistToStat_fin_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23340

open Optimization Finset Matrix ProbabilityTheory InformationTheory MeasureTheory
open scoped BigOperators

/-! ### 1. Coordinate-Grouping Equivalence and Product-Chain Tensorization -/

section CoordGroupingAndTensorHelpers

/-- Canonical coordinate-grouping equivalence
$\mathcal{X}^{(\mathrm{supp}(\mathbf{S}))} \simeq \prod_{j=1}^k \mathcal{X}^{(S_j)}$
for a $k$-subpartition $\mathbf{S}$ with pairwise-disjoint parts. -/
noncomputable def subpartitionCoordEquiv {k : ℕ} {I : Type*} [DecidableEq I] {X : I → Type*}
    (S : KSubpartition k I) :
    SubCoordSpace X S.supp ≃ ∀ j : Fin k, SubCoordSpace X (S.parts j) where
  toFun x j i := x ⟨i.1, S.subset_supp j i.2⟩
  invFun y i :=
    let hEx := KSubpartition.mem_supp_iff.mp i.2
    y (Classical.choose hEx) ⟨i.1, Classical.choose_spec hEx⟩
  left_inv _ := rfl
  right_inv y := by
    ext j ⟨i, hi⟩
    have hEx := KSubpartition.mem_supp_iff.mp (S.subset_supp j hi)
    have hj : Classical.choose hEx = j := S.eq_of_mem_parts (Classical.choose_spec hEx) hi
    change y (Classical.choose hEx) ⟨i, Classical.choose_spec hEx⟩ = y j ⟨i, hi⟩
    cases hj; rfl

@[simp, grind =] lemma subpartitionCoordEquiv_apply {k : ℕ} {I : Type*} [DecidableEq I]
    {X : I → Type*} (S : KSubpartition k I) (x : SubCoordSpace X S.supp) (j : Fin k)
    (i : ↥(S.parts j)) :
    subpartitionCoordEquiv S x j i = x ⟨i.1, S.subset_supp j i.2⟩ := by rfl

@[simp, grind =] lemma subpartitionCoordEquiv_restrict {k : ℕ} {I : Type*} [DecidableEq I]
    {X : I → Type*} (S : KSubpartition k I) (x : CoordSpace X) (j : Fin k) :
    subpartitionCoordEquiv S (S.supp.restrict x) j = (S.parts j).restrict x := by rfl

/-- Evaluating `(subpartitionCoordEquiv S).symm y` at a coordinate `i` lying in `S.parts j`
recovers `y j ⟨i.1, hi⟩`. -/
lemma subpartitionCoordEquiv_symm_apply_of_mem {k : ℕ} {I : Type*} [DecidableEq I] {X : I → Type*}
    (S : KSubpartition k I) (y : ∀ j : Fin k, SubCoordSpace X (S.parts j))
    (i : ↥S.supp) {j : Fin k} (hi : i.1 ∈ S.parts j) :
    (subpartitionCoordEquiv S).symm y i = y j ⟨i.1, hi⟩ := by
  have hEx := KSubpartition.mem_supp_iff.mp i.2
  have hj : Classical.choose hEx = j := S.eq_of_mem_parts (Classical.choose_spec hEx) hi
  change y (Classical.choose hEx) ⟨i.1, Classical.choose_spec hEx⟩ = y j ⟨i.1, hi⟩
  cases hj; rfl

/-- Compatibility of `(subpartitionCoordEquiv S).symm` with `Finset.restrict`. -/
lemma restrict_subpartitionCoordEquiv_symm {k : ℕ} {I : Type*} [DecidableEq I] {X : I → Type*}
    (S : KSubpartition k I) (x : CoordSpace X) :
    (subpartitionCoordEquiv S).symm (fun j ↦ (S.parts j).restrict x) = S.supp.restrict x := by
  apply (subpartitionCoordEquiv S).injective; rw [(subpartitionCoordEquiv S).apply_symm_apply]
  ext j i; rw [subpartitionCoordEquiv_restrict]

private def finSuccPiEquiv {n : ℕ} (Y : Fin (n + 1) → Type*) :
    (∀ j : Fin (n + 1), Y j) ≃ Y 0 × (∀ j : Fin n, Y j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private def piSplitAtEquiv {k : ℕ} {Z : Fin k → Type*} (j : Fin k) :
    (∀ l : Fin k, Z l) ≃ Z j × (∀ l : {l : Fin k // l ≠ j}, Z l.1) where
  toFun z := (z j, fun l ↦ z l.1)
  invFun p l := if h : l = j then h ▸ p.1 else p.2 ⟨l, h⟩
  left_inv z := funext fun l ↦ by
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨l, hl⟩ ↦ by simp [hl])

private lemma prod_piSplitAtEquiv {k : ℕ} {Z : Fin k → Type*} (j : Fin k)
    (f : ∀ l : Fin k, Z l → ℝ) (z : Z j) (zrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1) :
    (∏ l : Fin k, f l ((piSplitAtEquiv j).symm (z, zrest) l)) =
      f j z * ∏ l : {l : Fin k // l ≠ j}, f l.1 (zrest l) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp [piSplitAtEquiv]
  · rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
    refine Finset.prod_bij (fun l _ ↦ ⟨l.1, (Finset.mem_erase.mp l.2).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab))
      (fun l _ ↦ ⟨⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun l _ ↦ by
        have hne : l.1 ≠ j := (Finset.mem_erase.mp l.2).1
        simp [piSplitAtEquiv, hne])

private lemma sum_prod_filter_piSplitAt {k : ℕ} {Z : Fin k → Type*} [∀ l, Fintype (Z l)]
    (j : Fin k) {ν : ∀ l : Fin k, Z l → ℝ} (hν : ∀ l, IsProbDist (ν l))
    (p : Z j → Prop) [DecidablePred p] :
    (∑ z : ∀ l : Fin k, Z l, if p (z j) then ∏ l : Fin k, ν l (z l) else 0) =
      ∑ z : Z j, if p z then ν j z else 0 := by
  rw [← Equiv.sum_comp (piSplitAtEquiv (Z := Z) j).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hrest_sum : (∑ zrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
      ∏ l : {l : Fin k // l ≠ j}, ν l.1 (zrest l)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun l _ ↦ (hν l.1).sum_eq_one
  have hrow : ∀ zrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
      (if p ((piSplitAtEquiv (Z := Z) j).symm (z, zrest) j)
        then ∏ l : Fin k, ν l ((piSplitAtEquiv (Z := Z) j).symm (z, zrest) l) else 0) =
      if p z then ν j z * ∏ l : {l : Fin k // l ≠ j}, ν l.1 (zrest l) else 0 := fun zrest ↦ by
    have hzj : (piSplitAtEquiv (Z := Z) j).symm (z, zrest) j = z := by simp [piSplitAtEquiv]
    rw [hzj, prod_piSplitAtEquiv j (fun l w ↦ ν l w) z zrest]
  simp_rw [hrow]
  by_cases hp : p z
  · simp only [hp, ↓reduceIte, ← Finset.mul_sum, hrest_sum, mul_one]
  · simp [hp]

private lemma sum_sum_prod_filter_piSplitAt {k : ℕ} {Z : Fin k → Type*} [∀ l, Fintype (Z l)]
    (j : Fin k) {ν : ∀ l : Fin k, Z l → ℝ} (hν : ∀ l, IsProbDist (ν l))
    {M : ∀ l : Fin k, Matrix (Z l) (Z l) ℝ} (hM : ∀ l, IsStochasticMatrix (M l))
    (p q : Z j → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ x : ∀ l : Fin k, Z l, if p (x j) then
        ∑ y : ∀ l : Fin k, Z l, if q (y j) then
          (∏ l : Fin k, ν l (x l)) * ∏ l : Fin k, M l (x l) (y l)
        else 0 else 0) =
      ∑ x : Z j, if p x then ∑ y : Z j, if q y then ν j x * M j x y else 0 else 0 := by
  rw [← Equiv.sum_comp (piSplitAtEquiv (Z := Z) j).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrest_marg : (∑ xrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
      ∏ l : {l : Fin k // l ≠ j}, ν l.1 (xrest l)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun l _ ↦ (hν l.1).sum_eq_one
  have hinner : ∀ xrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
      (∑ y : ∀ l : Fin k, Z l, if q (y j) then
          (∏ l : Fin k, ν l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l)) *
            ∏ l : Fin k, M l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l) (y l)
        else 0) =
      (∏ l : {l : Fin k // l ≠ j}, ν l.1 (xrest l)) *
        ∑ y : Z j, if q y then ν j x * M j x y else 0 := fun xrest ↦ by
    rw [← Equiv.sum_comp (piSplitAtEquiv (Z := Z) j).symm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrow : ∀ yrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
        (if q ((piSplitAtEquiv (Z := Z) j).symm (y, yrest) j) then
            (∏ l : Fin k, ν l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l)) *
              ∏ l : Fin k, M l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l)
                ((piSplitAtEquiv (Z := Z) j).symm (y, yrest) l)
          else 0) =
        if q y then (∏ l : {l : Fin k // l ≠ j}, ν l.1 (xrest l)) * (ν j x * M j x y) *
          ∏ l : {l : Fin k // l ≠ j}, M l.1 (xrest l) (yrest l) else 0 := fun yrest ↦ by
      have hxj : (piSplitAtEquiv (Z := Z) j).symm (x, xrest) j = x := by simp [piSplitAtEquiv]
      have hyj : (piSplitAtEquiv (Z := Z) j).symm (y, yrest) j = y := by simp [piSplitAtEquiv]
      have hMsplit : (∏ l : Fin k,
            M l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l)
              ((piSplitAtEquiv (Z := Z) j).symm (y, yrest) l)) =
          M j x y * ∏ l : {l : Fin k // l ≠ j}, M l.1 (xrest l) (yrest l) := by
        rw [prod_piSplitAtEquiv j
          (fun l w ↦ M l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l) w) y yrest, hxj]
        exact congrArg (M j x y * ·)
          (Finset.prod_congr rfl fun ⟨l, hl⟩ _ ↦ by simp [piSplitAtEquiv, hl])
      rw [hyj, prod_piSplitAtEquiv j (fun l w ↦ ν l w) x xrest, hMsplit]
      by_cases hqy : q y
      · simp only [hqy, ↓reduceIte]; ring
      · simp [hqy]
    simp_rw [hrow]
    by_cases hqy : q y
    · have hrest_M : (∑ yrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
          ∏ l : {l : Fin k // l ≠ j}, M l.1 (xrest l) (yrest l)) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun l _ ↦ (hM l.1).row_sum (xrest l)
      simp only [hqy, ↓reduceIte, ← Finset.mul_sum, hrest_M, mul_one]
    · simp [hqy]
  have houter : ∀ xrest : ∀ l : {l : Fin k // l ≠ j}, Z l.1,
      (if p ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) j) then
          ∑ y : ∀ l : Fin k, Z l, if q (y j) then
            (∏ l : Fin k, ν l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l)) *
              ∏ l : Fin k, M l ((piSplitAtEquiv (Z := Z) j).symm (x, xrest) l) (y l)
          else 0 else 0) =
      if p x then (∏ l : {l : Fin k // l ≠ j}, ν l.1 (xrest l)) *
        ∑ y : Z j, if q y then ν j x * M j x y else 0 else 0 := fun xrest ↦ by
    have hxj : (piSplitAtEquiv (Z := Z) j).symm (x, xrest) j = x := by simp [piSplitAtEquiv]
    rw [hxj, hinner xrest]
  simp_rw [houter]
  by_cases hpx : p x
  · simp only [hpx, ↓reduceIte, ← Finset.sum_mul, hrest_marg, one_mul]
  · simp [hpx]

private lemma prod_finSuccPiEquiv {n : ℕ} {Y : Fin (n + 1) → Type*}
    (ν : ∀ j : Fin (n + 1), Y j → ℝ) :
    (fun y : CoordSpace Y ↦ ∏ j, ν j (y j)) =
      tensorDist (ν 0) (fun y' : CoordSpace (fun j : Fin n ↦ Y j.succ) ↦ ∏ j, ν j.succ (y' j)) ∘
        finSuccPiEquiv Y := by
  ext y; simp only [Function.comp_apply, tensorDist_apply, Fin.prod_univ_succ]; rfl

private lemma coordTensorMatrix_finSuccPiEquiv {n : ℕ} {Y : Fin (n + 1) → Type*}
    (M : ∀ j : Fin (n + 1), Matrix (Y j) (Y j) ℝ) :
    coordTensorMatrix M =
      Matrix.reindex (finSuccPiEquiv Y).symm (finSuccPiEquiv Y).symm
        (tensorMatrix (M 0) (coordTensorMatrix fun j : Fin n ↦ M j.succ)) := by
  ext x y
  simp only [coordTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, tensorMatrix_apply, Fin.prod_univ_succ]; rfl

private lemma prod_piCongrLeft' {J K : Type*} [Fintype J] [Fintype K] {Y : J → Type*}
    (e : J ≃ K) (ν : ∀ j : J, Y j → ℝ) :
    (fun y : CoordSpace Y ↦ ∏ j, ν j (y j)) =
      (fun z : CoordSpace (fun l ↦ Y (e.symm l)) ↦ ∏ l, ν (e.symm l) (z l)) ∘
        Equiv.piCongrLeft' Y e := by
  ext y
  simpa only [Function.comp_apply, Equiv.piCongrLeft'_apply] using
    (Equiv.prod_comp e.symm fun j ↦ ν j (y j)).symm

private lemma coordTensorMatrix_piCongrLeft' {J K : Type*} [Fintype J] [Fintype K]
    {Y : J → Type*} (e : J ≃ K) (M : ∀ j : J, Matrix (Y j) (Y j) ℝ) :
    coordTensorMatrix M =
      Matrix.reindex (Equiv.piCongrLeft' Y e).symm (Equiv.piCongrLeft' Y e).symm
        (coordTensorMatrix fun l ↦ M (e.symm l)) := by
  ext x y
  simpa only [coordTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.piCongrLeft'_apply] using
    (Equiv.prod_comp e.symm fun j ↦ M j (x j) (y j)).symm

private lemma singleton_restrict_eq_symm_iff {A : Type*} {Z : A → Type*}
    (a : A) (z : CoordSpace Z) (w : Z a) :
    (({a} : Finset A).restrict z = (subCoordSingletonEquiv a).symm w) ↔ z a = w :=
  ⟨fun h ↦ (congr_fun h ⟨a, Finset.mem_singleton_self a⟩).trans
      ((subCoordSingletonEquiv a).apply_symm_apply w),
    fun h ↦ by ext ⟨b, hb⟩; obtain rfl := Finset.mem_singleton.mp hb; exact h⟩

/-- Reindexing invariance of `markovEntropyRate` along a state-space equivalence `e : α ≃ β`. -/
theorem markovEntropyRate_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (π : β → ℝ) (Q : Matrix β β ℝ) :
    markovEntropyRate (π ∘ e) (Matrix.reindex e.symm e.symm Q) = markovEntropyRate π Q := by
  rw [markovEntropyRate_def, markovEntropyRate_def]; congr 1
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Function.comp_apply, e.apply_symm_apply]
  rw [← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun b' _ ↦ by simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma markovEntropyRate_coordTensorMatrix_fin {k : ℕ} {Y : Fin k → Type*}
    [∀ j, Fintype (Y j)] {ν : ∀ j : Fin k, Y j → ℝ} (hν : ∀ j, IsProbDist (ν j))
    {M : ∀ j : Fin k, Matrix (Y j) (Y j) ℝ} (hM : ∀ j, IsStochasticMatrix (M j)) :
    markovEntropyRate (fun y : CoordSpace Y ↦ ∏ j, ν j (y j)) (coordTensorMatrix M) =
      ∑ j : Fin k, markovEntropyRate (ν j) (M j) := by
  induction k with
  | zero =>
    rw [markovEntropyRate_def, Fin.sum_univ_zero, neg_eq_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [coordTensorMatrix_apply]
  | succ n ih =>
    rw [prod_finSuccPiEquiv ν, coordTensorMatrix_finSuccPiEquiv M,
      markovEntropyRate_reindex (finSuccPiEquiv Y),
      markovEntropyRate_tensorMatrix (hν 0) (isProbDist_coordProd fun j ↦ hν j.succ) (hM 0)
        (isStochasticMatrix_coordTensorMatrix fun j ↦ hM j.succ),
      ih (fun j ↦ hν j.succ) (fun j ↦ hM j.succ), Fin.sum_univ_succ]

/-- Tensorization of Markov entropy rate across a finite coordinate product of row-stochastic
matrices: $H_{\bigotimes_j \nu_j}(\bigotimes_j M_j) = \sum_j H_{\nu_j}(M_j)$. -/
theorem markovEntropyRate_coordTensorMatrix {J : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)] {ν : ∀ j : J, Y j → ℝ} (hν : ∀ j, IsProbDist (ν j))
    {M : ∀ j : J, Matrix (Y j) (Y j) ℝ} (hM : ∀ j, IsStochasticMatrix (M j)) :
    markovEntropyRate (fun y : CoordSpace Y ↦ ∏ j, ν j (y j)) (coordTensorMatrix M) =
      ∑ j : J, markovEntropyRate (ν j) (M j) := by
  let eJ := Fintype.equivFin J
  rw [prod_piCongrLeft' eJ ν, coordTensorMatrix_piCongrLeft' eJ M,
    markovEntropyRate_reindex (Equiv.piCongrLeft' Y eJ),
    markovEntropyRate_coordTensorMatrix_fin (fun l ↦ hν (eJ.symm l)) (fun l ↦ hM (eJ.symm l))]
  exact Equiv.sum_comp eJ.symm fun j ↦ markovEntropyRate (ν j) (M j)

private lemma markovKLDiv_coordTensorMatrix_fin {k : ℕ} {Y : Fin k → Type*} [∀ j, Fintype (Y j)]
    {ν : ∀ j : Fin k, Y j → ℝ} (hν : ∀ j, IsProbDist (ν j))
    {M L : ∀ j : Fin k, Matrix (Y j) (Y j) ℝ} (hM : ∀ j, IsStochasticMatrix (M j))
    (hdom : ∀ j u v, L j u v = 0 → M j u v = 0) :
    markovKLDiv (fun y : CoordSpace Y ↦ ∏ j, ν j (y j))
        (coordTensorMatrix M) (coordTensorMatrix L) =
      ∑ j : Fin k, markovKLDiv (ν j) (M j) (L j) := by
  induction k with
  | zero =>
    rw [markovKLDiv_def, Fin.sum_univ_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [coordTensorMatrix_apply]
  | succ n ih =>
    have hdom' : ∀ x' y' : CoordSpace (fun j : Fin n ↦ Y j.succ),
        coordTensorMatrix (fun j : Fin n ↦ L j.succ) x' y' = 0 →
        coordTensorMatrix (fun j : Fin n ↦ M j.succ) x' y' = 0 := fun x' y' hL0 ↦ by
      rw [coordTensorMatrix_apply] at hL0 ⊢
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hL0
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hdom j.succ (x' j) (y' j) hj)
    rw [prod_finSuccPiEquiv ν, coordTensorMatrix_finSuccPiEquiv M,
      coordTensorMatrix_finSuccPiEquiv L, markovKLDiv_reindex (finSuccPiEquiv Y),
      markovKLDiv_tensorMatrix (hν 0) (isProbDist_coordProd fun j ↦ hν j.succ) (hM 0)
        (isStochasticMatrix_coordTensorMatrix fun j ↦ hM j.succ) (hdom 0) hdom',
      ih (fun j ↦ hν j.succ) (fun j ↦ hM j.succ) (fun j ↦ hdom j.succ), Fin.sum_univ_succ]

/-- Tensorization of Markov KL divergence across a finite coordinate product of stochastic matrices
under componentwise support domination:
$D_{\mathrm{KL}}^{\bigotimes_j \nu_j}(\bigotimes_j M_j \Vert \bigotimes_j L_j) =
\sum_j D_{\mathrm{KL}}^{\nu_j}(M_j \Vert L_j)$. -/
theorem markovKLDiv_coordTensorMatrix {J : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)] {ν : ∀ j : J, Y j → ℝ} (hν : ∀ j, IsProbDist (ν j))
    {M L : ∀ j : J, Matrix (Y j) (Y j) ℝ} (hM : ∀ j, IsStochasticMatrix (M j))
    (hdom : ∀ j u v, L j u v = 0 → M j u v = 0) :
    markovKLDiv (fun y : CoordSpace Y ↦ ∏ j, ν j (y j))
        (coordTensorMatrix M) (coordTensorMatrix L) =
      ∑ j : J, markovKLDiv (ν j) (M j) (L j) := by
  let eJ := Fintype.equivFin J
  rw [prod_piCongrLeft' eJ ν, coordTensorMatrix_piCongrLeft' eJ M,
    coordTensorMatrix_piCongrLeft' eJ L, markovKLDiv_reindex (Equiv.piCongrLeft' Y eJ),
    markovKLDiv_coordTensorMatrix_fin (fun l ↦ hν (eJ.symm l)) (fun l ↦ hM (eJ.symm l))
      (fun l ↦ hdom (eJ.symm l))]
  exact Equiv.sum_comp eJ.symm fun j ↦ markovKLDiv (ν j) (M j) (L j)

private lemma distToIndep_subCoordCongr {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {S₁ S₂ : Finset I} (h : S₁ = S₂)
    (μ : SubCoordSpace X S₂ → ℝ) (Q : Matrix (SubCoordSpace X S₂) (SubCoordSpace X S₂) ℝ) :
    distToIndep (μ ∘ subCoordCongr h)
        (Matrix.reindex (subCoordCongr h).symm (subCoordCongr h).symm Q) =
      distToIndep μ Q := by
  subst h
  rfl

end CoordGroupingAndTensorHelpers

/-! ### 2. Tensorized Marginal Distributions and Keep-$S_j$-In Markov Kernels -/

noncomputable section TensorizedKernels

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Tensorized marginal distribution $\bigotimes_{j=1}^k \pi^{(S_j)}$ on
`SubCoordSpace X S.supp`. -/
def kMarginalTensorDist (π : CoordSpace X → ℝ) (S : KSubpartition k I) :
    SubCoordSpace X S.supp → ℝ :=
  fun x ↦ ∏ j : Fin k, marginalDist π (S.parts j) (subpartitionCoordEquiv S x j)

lemma kMarginalTensorDist_def (π : CoordSpace X → ℝ) (S : KSubpartition k I) :
    kMarginalTensorDist π S =
      fun x ↦ ∏ j : Fin k, marginalDist π (S.parts j) (subpartitionCoordEquiv S x j) := by rfl

@[simp, grind =]
lemma kMarginalTensorDist_apply (π : CoordSpace X → ℝ) (S : KSubpartition k I)
    (x : SubCoordSpace X S.supp) :
    kMarginalTensorDist π S x =
      ∏ j : Fin k, marginalDist π (S.parts j) (subpartitionCoordEquiv S x j) := by rfl

/-- Tensorized keep-$S_j$-in transition matrix $\bigotimes_{j=1}^k P_\pi^{(S_j)}$ on
`SubCoordSpace X S.supp`. -/
def kKeepInTensorMatrix (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    Matrix (SubCoordSpace X S.supp) (SubCoordSpace X S.supp) ℝ :=
  Matrix.of fun x y ↦
    ∏ j : Fin k,
      keepInMatrix π P (S.parts j)
        (subpartitionCoordEquiv S x j) (subpartitionCoordEquiv S y j)

lemma kKeepInTensorMatrix_def (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition k I) :
    kKeepInTensorMatrix π P S = Matrix.of fun x y ↦
      ∏ j : Fin k,
        keepInMatrix π P (S.parts j)
          (subpartitionCoordEquiv S x j) (subpartitionCoordEquiv S y j) := by rfl

@[simp, grind =]
lemma kKeepInTensorMatrix_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition k I)
    (x y : SubCoordSpace X S.supp) :
    kKeepInTensorMatrix π P S x y =
      ∏ j : Fin k,
        keepInMatrix π P (S.parts j)
          (subpartitionCoordEquiv S x j) (subpartitionCoordEquiv S y j) := by rfl

/-- Tensorized stationary projection $\bigotimes_{j=1}^k \Pi^{(S_j)}$ on
`SubCoordSpace X S.supp`. -/
def kStationaryTensorMatrix (π : CoordSpace X → ℝ) (S : KSubpartition k I) :
    Matrix (SubCoordSpace X S.supp) (SubCoordSpace X S.supp) ℝ :=
  kKeepInTensorMatrix π (stationaryProj π) S

lemma kStationaryTensorMatrix_def (π : CoordSpace X → ℝ) (S : KSubpartition k I) :
    kStationaryTensorMatrix π S = kKeepInTensorMatrix π (stationaryProj π) S := by rfl

@[simp, grind =]
lemma kStationaryTensorMatrix_apply (π : CoordSpace X → ℝ) (S : KSubpartition k I)
    (x y : SubCoordSpace X S.supp) :
    kStationaryTensorMatrix π S x y =
      ∏ j : Fin k,
        keepInMatrix π (stationaryProj π) (S.parts j)
          (subpartitionCoordEquiv S x j) (subpartitionCoordEquiv S y j) := by rfl

/-- Full bipartite factorized transition matrix
$P_\pi^{(S_1)} \otimes \dots \otimes P_\pi^{(S_k)} \otimes P_\pi^{(-\mathrm{supp}(\mathbf{S}))}$
on `CoordSpace X`. -/
def kFullFactorMatrix (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) : Matrix (CoordSpace X) (CoordSpace X) ℝ :=
  bipartiteTensorMatrix S.supp (kKeepInTensorMatrix π P S) (leaveOutMatrix π P S.supp)

lemma kFullFactorMatrix_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    kFullFactorMatrix π P S =
      bipartiteTensorMatrix S.supp (kKeepInTensorMatrix π P S) (leaveOutMatrix π P S.supp) := by
  rfl

@[simp, grind =]
lemma kFullFactorMatrix_apply (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) (x y : CoordSpace X) :
    kFullFactorMatrix π P S x y =
      kKeepInTensorMatrix π P S (S.supp.restrict x) (S.supp.restrict y) *
        leaveOutMatrix π P S.supp ((Finset.univ \ S.supp).restrict x)
          ((Finset.univ \ S.supp).restrict y) := by rfl

private lemma kMarginalTensorDist_eq_comp (π : CoordSpace X → ℝ) (S : KSubpartition k I) :
    kMarginalTensorDist π S =
      (fun y : ∀ j : Fin k, SubCoordSpace X (S.parts j) ↦
        ∏ j : Fin k, marginalDist π (S.parts j) (y j)) ∘ subpartitionCoordEquiv S := rfl

private lemma kKeepInTensorMatrix_eq_reindex (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : KSubpartition k I) :
    kKeepInTensorMatrix π P S =
      Matrix.reindex (subpartitionCoordEquiv S).symm (subpartitionCoordEquiv S).symm
        (coordTensorMatrix fun j : Fin k ↦ keepInMatrix π P (S.parts j)) := by
  ext x y
  simp only [kKeepInTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, coordTensorMatrix_apply]

/-- `kMarginalTensorDist π S` is a probability distribution whenever `π` is. -/
theorem isProbDist_kMarginalTensorDist {π : CoordSpace X → ℝ} (hπ : IsProbDist π)
    (S : KSubpartition k I) : IsProbDist (kMarginalTensorDist π S) := by
  rw [kMarginalTensorDist_eq_comp]
  exact (isProbDist_coordProd fun j ↦ isProbDist_marginalDist hπ (S.parts j)).comp_equiv
    (subpartitionCoordEquiv S)

/-- `kMarginalTensorDist π S` has full support whenever `π` has full support. -/
theorem isFullSupportProbDist_kMarginalTensorDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (S : KSubpartition k I) :
    IsFullSupportProbDist (kMarginalTensorDist π S) := by
  rw [kMarginalTensorDist_eq_comp]
  exact (isFullSupportProbDist_coordProd fun j ↦ hπ.marginalDist (S.parts j)).comp_equiv
    (subpartitionCoordEquiv S)

/-- `kKeepInTensorMatrix π P S` is row-stochastic whenever `π` has full support and `P` is
row-stochastic. -/
theorem isStochasticMatrix_kKeepInTensorMatrix {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : KSubpartition k I) :
    IsStochasticMatrix (kKeepInTensorMatrix π P S) := by
  rw [kKeepInTensorMatrix_eq_reindex]
  exact isStochasticMatrix_reindex (subpartitionCoordEquiv S).symm
    (isStochasticMatrix_coordTensorMatrix fun j ↦ isStochasticMatrix_keepInMatrix hπ hP (S.parts j))

/-- `kFullFactorMatrix π P S` is row-stochastic on `CoordSpace X` whenever `π` has full support
and `P` is row-stochastic. -/
theorem isStochasticMatrix_kFullFactorMatrix {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : KSubpartition k I) :
    IsStochasticMatrix (kFullFactorMatrix π P S) := by
  rw [kFullFactorMatrix_def]
  exact isStochasticMatrix_bipartiteTensorMatrix S.supp
    (isStochasticMatrix_kKeepInTensorMatrix hπ hP S)
    (isStochasticMatrix_leaveOutMatrix hπ hP S.supp)

/-- `kMarginalTensorDist π S` is stationary for `kKeepInTensorMatrix π P S` whenever `π` has
full support and is stationary for `P`. -/
theorem isStationaryMeasure_kKeepInTensorMatrix {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hstat : IsStationaryMeasure P π) (S : KSubpartition k I) :
    IsStationaryMeasure (kKeepInTensorMatrix π P S) (kMarginalTensorDist π S) := by
  rw [kKeepInTensorMatrix_eq_reindex, kMarginalTensorDist_eq_comp]
  have hstatProd := isStationaryMeasure_coordTensorMatrix (M := fun j : Fin k ↦
      keepInMatrix π P (S.parts j)) (ν := fun j : Fin k ↦ marginalDist π (S.parts j))
    fun j ↦ isStationaryMeasure_keepInMatrix hπ hstat (S.parts j)
  simpa only [Equiv.symm_symm] using
    isStationaryMeasure_reindex (subpartitionCoordEquiv S).symm hstatProd

/-- The tensorized stationary matrix `kStationaryTensorMatrix π S` equals the rank-one projection
`stationaryProj (kMarginalTensorDist π S)` for every full-support `π`. -/
@[grind =]
theorem kStationaryTensorMatrix_eq_stationaryProj {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (S : KSubpartition k I) :
    kStationaryTensorMatrix π S = stationaryProj (kMarginalTensorDist π S) := by
  ext x y
  rw [kStationaryTensorMatrix_apply, stationaryProj_apply, kMarginalTensorDist_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [keepInMatrix_stationaryProj hπ (S.parts j), stationaryProj_apply]

/-- `kStationaryTensorMatrix π S` is row-stochastic whenever `π` has full support. -/
theorem isStochasticMatrix_kStationaryTensorMatrix {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (S : KSubpartition k I) :
    IsStochasticMatrix (kStationaryTensorMatrix π S) := by
  rw [kStationaryTensorMatrix_eq_stationaryProj hπ S, isStochasticMatrix_iff]
  have hprob := isProbDist_kMarginalTensorDist hπ.isProbDist S
  exact ⟨fun _ y ↦ hprob.nonneg y, fun _ ↦ hprob.sum_eq_one⟩

/-- Support domination: `kFullFactorMatrix π P S x y = 0` implies `P x y = 0`. -/
theorem kFullFactorMatrix_dom {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) (x y : CoordSpace X)
    (h0 : kFullFactorMatrix π P S x y = 0) : P x y = 0 := by
  by_contra hPne
  have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPne)
  have hkeep : 0 < kKeepInTensorMatrix π P S (S.supp.restrict x) (S.supp.restrict y) := by
    rw [kKeepInTensorMatrix_apply]
    refine Finset.prod_pos fun j _ ↦ ?_
    rw [subpartitionCoordEquiv_restrict, subpartitionCoordEquiv_restrict]
    exact keepInMatrix_pos_of_pos hπ hP (S.parts j) hPpos
  have hleave : 0 < leaveOutMatrix π P S.supp ((Finset.univ \ S.supp).restrict x)
      ((Finset.univ \ S.supp).restrict y) := by
    rw [leaveOutMatrix_apply]
    exact keepInMatrix_pos_of_pos hπ hP (Finset.univ \ S.supp) hPpos
  rw [kFullFactorMatrix_apply] at h0
  exact (mul_pos hkeep hleave).ne' h0

/-! ### 3. Tensorized Keep-$S_j$-In Objectives and Exact Tensorization Identities -/

/-! #### 3.1 Tensorized Entropy Rate -/

/-- Tensorized entropy rate $H(\bigotimes_{j=1}^k P_\pi^{(S_j)})$ evaluated at the tensorized
marginal distribution `kMarginalTensorDist π S`. -/
def kKeepInEntropyRate (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) : ℝ :=
  markovEntropyRate (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S)

lemma kKeepInEntropyRate_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    kKeepInEntropyRate π P S =
      markovEntropyRate (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S) := by rfl

/-- Additive tensorization of projected entropy rate:
$H(\bigotimes_{j=1}^k P_\pi^{(S_j)}) = \sum_{j=1}^k H_{\pi^{(S_j)}}(P_\pi^{(S_j)})$. -/
theorem kKeepInEntropyRate_eq_sum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kKeepInEntropyRate π P S = ∑ j : Fin k, keepInEntropyRate π P (S.parts j) := by
  rw [kKeepInEntropyRate_def, kMarginalTensorDist_eq_comp, kKeepInTensorMatrix_eq_reindex,
    markovEntropyRate_reindex (subpartitionCoordEquiv S),
    markovEntropyRate_coordTensorMatrix (fun j ↦ isProbDist_marginalDist hπ.isProbDist (S.parts j))
      (fun j ↦ isStochasticMatrix_keepInMatrix hπ hP (S.parts j))]
  exact Finset.sum_congr rfl fun j _ ↦ (keepInEntropyRate_def π P (S.parts j)).symm

/-- Tensorized entropy rate vanishes on the empty $k$-subpartition `⊥`. -/
@[grind =]
theorem kKeepInEntropyRate_bot {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    kKeepInEntropyRate π P (⊥ : KSubpartition k I) = 0 := by
  rw [kKeepInEntropyRate_eq_sum hπ hP]
  simp [keepInEntropyRate_empty hπ hP]

/-- Tensorized entropy rate is nonnegative. -/
theorem kKeepInEntropyRate_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) : 0 ≤ kKeepInEntropyRate π P S := by
  rw [kKeepInEntropyRate_eq_sum hπ hP]
  exact Finset.sum_nonneg fun j _ ↦ keepInEntropyRate_nonneg hπ hP (S.parts j)

/-- Difference identity decomposing `kKeepInEntropyRate π P S` into projected edge entropies minus
projected marginal entropies. -/
theorem kKeepInEntropyRate_eq_sum_keepInEdgeEntropy_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : KSubpartition k I) :
    kKeepInEntropyRate π P S =
      (∑ j : Fin k, keepInEdgeEntropy π P (S.parts j)) -
        ∑ j : Fin k, finiteShannonEntropy (marginalDist π (S.parts j)) := by
  rw [kKeepInEntropyRate_eq_sum hπ hP, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ keepInEntropyRate_eq_keepInEdgeEntropy_sub hπ hP (S.parts j)

/-- When $\pi$ has product form, `kKeepInEntropyRate π P S` splits as the difference of the
projected edge-entropy sum and the coordinate-entropy sum
$\sum_{j=1}^k \sum_{i \in S_j} H(\pi^{(\{i\})})$. -/
theorem kKeepInEntropyRate_eq_sub_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kKeepInEntropyRate π P S =
      (∑ j : Fin k, keepInEdgeEntropy π P (S.parts j)) -
        ∑ j : Fin k, ∑ i ∈ S.parts j, finiteShannonEntropy (marginalDist π {i}) := by
  rw [kKeepInEntropyRate_eq_sum_keepInEdgeEntropy_sub hπ hP S]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    finiteShannonEntropy_marginalDist_of_isProductProbDist hprod (S.parts j)

/-! #### 3.2 Tensorized Distance to Factorizability -/

/-- Tensorized distance to factorizability
$D_{\mathrm{KL}}^\pi(P \Vert P_\pi^{(S_1)} \otimes \dots \otimes P_\pi^{(S_k)} \otimes
P_\pi^{(-\mathrm{supp}(\mathbf{S}))})$. -/
def kDistToFact (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) : ℝ :=
  markovKLDiv π P (kFullFactorMatrix π P S)

lemma kDistToFact_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    kDistToFact π P S = markovKLDiv π P (kFullFactorMatrix π P S) := by rfl

private lemma sum_weighted_log_keepInMatrix {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (T : Finset I) :
    (∑ x : CoordSpace X, ∑ y : CoordSpace X, π x * (P x y *
        Real.log (keepInMatrix π P T (T.restrict x) (T.restrict y)))) =
      -keepInEntropyRate π P T := by
  rw [keepInEntropyRate_def, markovEntropyRate_def, neg_neg]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (CoordSpace X)) T.restrict]
  refine Finset.sum_congr rfl fun xT _ ↦ ?_
  have hfib : ∀ x ∈ Finset.univ.filter (fun x : CoordSpace X ↦ T.restrict x = xT),
      (∑ y : CoordSpace X, π x * (P x y *
        Real.log (keepInMatrix π P T (T.restrict x) (T.restrict y)))) =
      ∑ yT : SubCoordSpace X T, (∑ y : CoordSpace X with T.restrict y = yT, π x * P x y) *
        Real.log (keepInMatrix π P T xT yT) := fun x hx ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (CoordSpace X)) T.restrict]
    refine Finset.sum_congr rfl fun yT _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun yT _ ↦ ?_
  have hmul : (∑ x : CoordSpace X with T.restrict x = xT,
      ∑ y : CoordSpace X with T.restrict y = yT, π x * P x y) =
      marginalDist π T xT * keepInMatrix π P T xT yT := by
    rw [keepInMatrix_apply, mul_div_cancel₀ _ ((hπ.marginalDist T).ne_zero xT)]
  rw [← Finset.sum_mul, hmul, mul_assoc]

/-- Entropy-rate identity for tensorized distance to factorizability:
$D_{\mathrm{KL}}^\pi(P \Vert P_\pi^{(S_1)} \otimes \dots \otimes P_\pi^{(S_k)} \otimes
P_\pi^{(-\mathrm{supp}(\mathbf{S}))}) =
\sum_{j=1}^k H_{\pi^{(S_j)}}(P_\pi^{(S_j)}) +
H_{\pi^{(-\mathrm{supp}(\mathbf{S}))}}(P_\pi^{(-\mathrm{supp}(\mathbf{S}))}) - H_\pi(P)$. -/
theorem kDistToFact_eq_entropyRate {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kDistToFact π P S =
      (∑ j : Fin k, keepInEntropyRate π P (S.parts j)) +
        keepInEntropyRate π P (Finset.univ \ S.supp) -
        markovEntropyRate π P := by
  rw [kDistToFact_def, markovKLDiv_def, markovEntropyRate_def]
  have hlog : ∀ x y : CoordSpace X,
      P x y * Real.log (P x y / kFullFactorMatrix π P S x y) =
        P x y * Real.log (P x y) -
          (∑ j : Fin k, P x y *
            Real.log (keepInMatrix π P (S.parts j)
              ((S.parts j).restrict x) ((S.parts j).restrict y))) -
          P x y * Real.log (leaveOutMatrix π P S.supp
            ((Finset.univ \ S.supp).restrict x) ((Finset.univ \ S.supp).restrict y)) := by
    intro x y
    by_cases hPxy : P x y = 0
    · simp [hPxy]
    · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
      have hj_ne : ∀ j : Fin k,
          keepInMatrix π P (S.parts j) ((S.parts j).restrict x) ((S.parts j).restrict y) ≠ 0 :=
        fun j ↦ (keepInMatrix_pos_of_pos hπ hP (S.parts j) hPpos).ne'
      have hprod_ne : (∏ j : Fin k, keepInMatrix π P (S.parts j)
          ((S.parts j).restrict x) ((S.parts j).restrict y)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hj_ne j
      have hc_ne : leaveOutMatrix π P S.supp ((Finset.univ \ S.supp).restrict x)
          ((Finset.univ \ S.supp).restrict y) ≠ 0 := by
        rw [leaveOutMatrix_apply]
        exact (keepInMatrix_pos_of_pos hπ hP (Finset.univ \ S.supp) hPpos).ne'
      rw [kFullFactorMatrix_apply, kKeepInTensorMatrix_apply]
      simp only [subpartitionCoordEquiv_restrict]
      rw [Real.log_div hPxy (mul_ne_zero hprod_ne hc_ne),
        Real.log_mul hprod_ne hc_ne,
        Real.log_prod fun j _ ↦ hj_ne j,
        mul_sub, mul_add, Finset.mul_sum]
      ring
  simp_rw [hlog, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsum_parts : (∑ x : CoordSpace X, ∑ y : CoordSpace X, ∑ j : Fin k,
      π x * (P x y * Real.log (keepInMatrix π P (S.parts j)
        ((S.parts j).restrict x) ((S.parts j).restrict y)))) =
      -∑ j : Fin k, keepInEntropyRate π P (S.parts j) := by
    have hswap : ∀ x : CoordSpace X,
        (∑ y : CoordSpace X, ∑ j : Fin k,
          π x * (P x y * Real.log (keepInMatrix π P (S.parts j)
            ((S.parts j).restrict x) ((S.parts j).restrict y)))) =
        ∑ j : Fin k, ∑ y : CoordSpace X,
          π x * (P x y * Real.log (keepInMatrix π P (S.parts j)
            ((S.parts j).restrict x) ((S.parts j).restrict y))) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ sum_weighted_log_keepInMatrix hπ P (S.parts j)
  have hsum_compl : (∑ x : CoordSpace X, ∑ y : CoordSpace X, π x * (P x y *
      Real.log (leaveOutMatrix π P S.supp ((Finset.univ \ S.supp).restrict x)
        ((Finset.univ \ S.supp).restrict y)))) =
      -keepInEntropyRate π P (Finset.univ \ S.supp) := by
    simp_rw [leaveOutMatrix_apply]
    exact sum_weighted_log_keepInMatrix hπ P (Finset.univ \ S.supp)
  rw [hsum_parts, hsum_compl]
  ring_nf

/-- Tensorized distance to factorizability vanishes on the empty $k$-subpartition `⊥`. -/
@[grind =]
theorem kDistToFact_bot {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    kDistToFact π P (⊥ : KSubpartition k I) = 0 := by
  rw [kDistToFact_eq_entropyRate hπ hP ⊥, KSubpartition.supp_bot, Finset.sdiff_empty,
    keepInEntropyRate_univ hπ P]
  simp [keepInEntropyRate_empty hπ hP]

/-- Tensorized distance to factorizability is nonnegative. -/
theorem kDistToFact_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) : 0 ≤ kDistToFact π P S :=
  markovKLDiv_nonneg hπ.isProbDist hP (isStochasticMatrix_kFullFactorMatrix hπ hP S)
    (kFullFactorMatrix_dom hπ hP S)

/-- Tensorized distance to factorizability vanishes if and only if `P = kFullFactorMatrix π P S`. -/
theorem kDistToFact_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) : kDistToFact π P S = 0 ↔ P = kFullFactorMatrix π P S :=
  markovKLDiv_eq_zero_iff hπ hP (isStochasticMatrix_kFullFactorMatrix hπ hP S)
    (kFullFactorMatrix_dom hπ hP S)

/-! #### 3.3 Tensorized Distance to Independence -/

/-- Tensorized distance to independence $\mathbb{I}(\bigotimes_{j=1}^k P_\pi^{(S_j)})$
evaluated on `SubCoordSpace X S.supp` with respect to `kMarginalTensorDist π S`. -/
def kDistToIndep (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) : ℝ :=
  distToIndep (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S)

lemma kDistToIndep_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    kDistToIndep π P S = distToIndep (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S) := by
  rfl

private lemma keepInMatrix_congr_eq (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {S₁ S₂ : Finset I} (h : S₁ = S₂) :
    keepInMatrix π P S₂ =
      Matrix.reindex (subCoordCongr h) (subCoordCongr h) (keepInMatrix π P S₁) := by
  subst h
  rfl

private lemma keepInCoord_marginalDist_part {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {T : Finset I} (r : ↥T) :
    keepInCoord (marginalDist π T) (keepInMatrix π P T) r = keepInCoord π P r.1 := by
  let S' : Finset ↥T := Finset.univ.filter fun t : ↥T ↦ t.1 ∈ ({r.1} : Finset I)
  have hS' : S' = {r} := by
    ext ⟨t, ht⟩
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subtype.ext_iff]
  have hsub : ({r.1} : Finset I) ⊆ T := Finset.singleton_subset_iff.mpr r.2
  have htw := keepInMatrix_tower hπ P hsub
  have harg : ∀ w : X r.1,
      subCoordTowerEquiv hsub ((subCoordCongr hS').symm
        ((subCoordSingletonEquiv (X := fun t : ↥T ↦ X t.1) r).symm w)) =
        (subCoordSingletonEquiv r.1).symm w := fun w ↦ by
    ext ⟨a, ha⟩
    obtain rfl := Finset.mem_singleton.mp ha
    rfl
  ext u v
  rw [keepInCoord_apply, keepInCoord_apply]
  have hcell := congr_fun (congr_fun htw
    ((subCoordCongr hS').symm ((subCoordSingletonEquiv (X := fun t : ↥T ↦ X t.1) r).symm u)))
    ((subCoordCongr hS').symm ((subCoordSingletonEquiv (X := fun t : ↥T ↦ X t.1) r).symm v))
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, harg u, harg v] at hcell
  have hcong := congr_fun (congr_fun
    (keepInMatrix_congr_eq (X := fun t : ↥T ↦ X t.1)
      (marginalDist π T) (keepInMatrix π P T) hS')
    ((subCoordSingletonEquiv (X := fun t : ↥T ↦ X t.1) r).symm u))
    ((subCoordSingletonEquiv (X := fun t : ↥T ↦ X t.1) r).symm v)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hcong
  exact hcong.trans hcell

/-- Single-coordinate keep-in projection of `kKeepInTensorMatrix π P S` under
`kMarginalTensorDist π S` at `i : ↥S.supp` equals `keepInCoord π P i.1`. -/
theorem keepInCoord_kKeepInTensorMatrix_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) (i : ↥S.supp) :
    keepInCoord (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S) i = keepInCoord π P i.1 := by
  have hEx := KSubpartition.mem_supp_iff.mp i.2
  let j : Fin k := Classical.choose hEx
  have hj : i.1 ∈ S.parts j := Classical.choose_spec hEx
  let r : ↥(S.parts j) := ⟨i.1, hj⟩
  suffices hpart : keepInCoord (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S) i =
      keepInCoord (marginalDist π (S.parts j)) (keepInMatrix π P (S.parts j)) r by
    exact hpart.trans (keepInCoord_marginalDist_part hπ P r)
  ext u v
  rw [keepInCoord_apply, keepInCoord_apply, keepInMatrix_apply, keepInMatrix_apply]
  have hden : marginalDist (kMarginalTensorDist π S) {i}
      ((subCoordSingletonEquiv (X := fun a : ↥S.supp ↦ X a.1) i).symm u) =
      marginalDist (marginalDist π (S.parts j)) {r}
        ((subCoordSingletonEquiv (X := fun a : ↥(S.parts j) ↦ X a.1) r).symm u) := by
    rw [marginalDist_apply, marginalDist_apply]
    simp_rw [Finset.sum_filter, singleton_restrict_eq_symm_iff]
    rw [← Equiv.sum_comp (subpartitionCoordEquiv S).symm]
    have hrew : ∀ z : ∀ l : Fin k, SubCoordSpace X (S.parts l),
        (if (subpartitionCoordEquiv S).symm z i = u then
            kMarginalTensorDist π S ((subpartitionCoordEquiv S).symm z) else 0) =
        if z j r = u then ∏ l : Fin k, marginalDist π (S.parts l) (z l) else 0 := fun z ↦ by
      rw [subpartitionCoordEquiv_symm_apply_of_mem S z i hj, kMarginalTensorDist_apply]
      simp only [(subpartitionCoordEquiv S).apply_symm_apply]
      rfl
    simp_rw [hrew]
    exact sum_prod_filter_piSplitAt j (fun l ↦ isProbDist_marginalDist hπ.isProbDist (S.parts l))
      (fun w ↦ w r = u)
  have hnum : (∑ xS : SubCoordSpace X S.supp with
        ({i} : Finset ↥S.supp).restrict xS =
          (subCoordSingletonEquiv (X := fun a : ↥S.supp ↦ X a.1) i).symm u,
      ∑ yS : SubCoordSpace X S.supp with
        ({i} : Finset ↥S.supp).restrict yS =
          (subCoordSingletonEquiv (X := fun a : ↥S.supp ↦ X a.1) i).symm v,
      kMarginalTensorDist π S xS * kKeepInTensorMatrix π P S xS yS) =
      ∑ x : SubCoordSpace X (S.parts j) with
        ({r} : Finset ↥(S.parts j)).restrict x =
          (subCoordSingletonEquiv (X := fun a : ↥(S.parts j) ↦ X a.1) r).symm u,
      ∑ y : SubCoordSpace X (S.parts j) with
        ({r} : Finset ↥(S.parts j)).restrict y =
          (subCoordSingletonEquiv (X := fun a : ↥(S.parts j) ↦ X a.1) r).symm v,
      marginalDist π (S.parts j) x * keepInMatrix π P (S.parts j) x y := by
    simp_rw [Finset.sum_filter, singleton_restrict_eq_symm_iff]
    rw [← Equiv.sum_comp (subpartitionCoordEquiv S).symm]
    have hrew : ∀ x : ∀ l : Fin k, SubCoordSpace X (S.parts l),
        (if (subpartitionCoordEquiv S).symm x i = u then
            ∑ yS : SubCoordSpace X S.supp,
              if yS i = v then
                kMarginalTensorDist π S ((subpartitionCoordEquiv S).symm x) *
                  kKeepInTensorMatrix π P S ((subpartitionCoordEquiv S).symm x) yS
              else 0
          else 0) =
        if x j r = u then
          ∑ y : ∀ l : Fin k, SubCoordSpace X (S.parts l),
            if y j r = v then
              (∏ l : Fin k, marginalDist π (S.parts l) (x l)) *
                ∏ l : Fin k, keepInMatrix π P (S.parts l) (x l) (y l)
            else 0
        else 0 := fun x ↦ by
      rw [subpartitionCoordEquiv_symm_apply_of_mem S x i hj]
      change (if x j r = u then _ else 0) = if x j r = u then _ else 0
      by_cases hxu : x j r = u
      · simp only [hxu, ↓reduceIte]
        rw [← Equiv.sum_comp (subpartitionCoordEquiv S).symm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [subpartitionCoordEquiv_symm_apply_of_mem S y i hj]
        change (if y j r = v then _ else 0) = if y j r = v then _ else 0
        rw [kMarginalTensorDist_apply, kKeepInTensorMatrix_apply]
        simp only [(subpartitionCoordEquiv S).apply_symm_apply]
      · simp [hxu]
    simp_rw [hrew]
    exact sum_sum_prod_filter_piSplitAt j
      (fun l ↦ isProbDist_marginalDist hπ.isProbDist (S.parts l))
      (fun l ↦ isStochasticMatrix_keepInMatrix hπ hP (S.parts l))
      (fun w ↦ w r = u) (fun w ↦ w r = v)
  rw [hnum, hden]

/-- Additive tensorization of distance to independence:
$\mathbb{I}(\bigotimes_{j=1}^k P_\pi^{(S_j)}) =
\sum_{j=1}^k \mathbb{I}^{\pi^{(S_j)}}(P_\pi^{(S_j)})$. -/
theorem kDistToIndep_eq_sum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kDistToIndep π P S = ∑ j : Fin k, subsetDistToIndep π P (S.parts j) := by
  rw [kDistToIndep_def, distToIndep_def]
  have hkeepCoord : coordTensorMatrix
      (keepInCoord (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S)) =
      coordTensorMatrix fun i : ↥S.supp ↦ keepInCoord π P i.1 := by
    ext x y
    rw [coordTensorMatrix_apply, coordTensorMatrix_apply]
    exact Finset.prod_congr rfl fun i _ ↦
      congr_fun (congr_fun (keepInCoord_kKeepInTensorMatrix_eq hπ hP S i) (x i)) (y i)
  have hprod_target : coordTensorMatrix (fun i : ↥S.supp ↦ keepInCoord π P i.1) =
      Matrix.reindex (subpartitionCoordEquiv S).symm (subpartitionCoordEquiv S).symm
        (coordTensorMatrix fun j : Fin k ↦
          coordTensorMatrix fun r : ↥(S.parts j) ↦ keepInCoord π P r.1) := by
    ext x y
    rw [coordTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      coordTensorMatrix_apply]
    have heq_sum : (∏ i : ↥S.supp, keepInCoord π P i.1 (x i) (y i)) =
        ∏ i ∈ S.supp,
          if hi : i ∈ S.supp then keepInCoord π P i (x ⟨i, hi⟩) (y ⟨i, hi⟩) else 1 := by
      rw [← Finset.prod_coe_sort S.supp]
      exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
    rw [heq_sum]
    trans (∏ i ∈ Finset.univ.biUnion S.parts,
        if hi : i ∈ S.supp then keepInCoord π P i (x ⟨i, hi⟩) (y ⟨i, hi⟩) else 1)
    · exact Finset.prod_congr S.supp_def fun _ _ ↦ rfl
    rw [Finset.prod_biUnion fun _ _ _ _ hij ↦ S.disjoint_parts_of_ne hij]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [coordTensorMatrix_apply, ← Finset.prod_coe_sort (S.parts j)]
    exact Finset.prod_congr rfl fun ⟨r, hr⟩ _ ↦ by
      simp [S.subset_supp j hr, subpartitionCoordEquiv_apply]
  rw [hkeepCoord, hprod_target, kMarginalTensorDist_eq_comp, kKeepInTensorMatrix_eq_reindex,
    markovKLDiv_reindex (subpartitionCoordEquiv S),
    markovKLDiv_coordTensorMatrix (fun j ↦ isProbDist_marginalDist hπ.isProbDist (S.parts j))
      (fun j ↦ isStochasticMatrix_keepInMatrix hπ hP (S.parts j))
      (fun j ↦ coordTensorMatrix_sub_keepInCoord_dom hπ hP (S.parts j))]
  exact Finset.sum_congr rfl fun j _ ↦ (subsetDistToIndep_eq_markovKLDiv hπ P (S.parts j)).symm

/-- Complement-set tensorization of distance to independence:
$\mathbb{I}(\bigotimes_{j=1}^k P_\pi^{(V_j \setminus S_j)}) =
\sum_{j=1}^k \mathbb{I}^{\pi^{(V_j \setminus S_j)}}(P_\pi^{(V_j \setminus S_j)})$. -/
theorem kDistToIndep_complIn_eq_sum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V S : KSubpartition k I) :
    kDistToIndep π P (V.complIn S) =
      ∑ j : Fin k, subsetDistToIndep π P (V.parts j \ S.parts j) := by
  rw [kDistToIndep_eq_sum hπ hP (V.complIn S)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [KSubpartition.complIn_parts]

/-- Tensorized distance to independence vanishes on the empty $k$-subpartition `⊥`. -/
@[grind =]
theorem kDistToIndep_bot {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    kDistToIndep π P (⊥ : KSubpartition k I) = 0 := by
  rw [kDistToIndep_eq_sum hπ hP]; simp [subsetDistToIndep_empty hπ hP]

/-- Tensorized distance to independence is nonnegative. -/
theorem kDistToIndep_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) : 0 ≤ kDistToIndep π P S := by
  rw [kDistToIndep_eq_sum hπ hP]
  exact Finset.sum_nonneg fun j _ ↦ subsetDistToIndep_nonneg hπ hP (S.parts j)

/-- Exact definiteness characterization of `kDistToIndep π P S = 0`. -/
theorem kDistToIndep_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kDistToIndep π P S = 0 ↔
      kKeepInTensorMatrix π P S =
        coordTensorMatrix (keepInCoord (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S)) :=
  distToIndep_eq_zero_iff (isFullSupportProbDist_kMarginalTensorDist hπ S)
    (isStochasticMatrix_kKeepInTensorMatrix hπ hP S)

/-! #### 3.4 Tensorized Distance to Stationarity -/

/-- Tensorized distance to stationarity
$D_{\mathrm{KL}}(\bigotimes_{j=1}^k P_\pi^{(S_j)} \Vert \bigotimes_{j=1}^k \Pi^{(S_j)})$
weighted by `kMarginalTensorDist π S`. -/
def kDistToStat (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) : ℝ :=
  markovKLDiv (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S) (kStationaryTensorMatrix π S)

lemma kDistToStat_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : KSubpartition k I) :
    kDistToStat π P S = markovKLDiv (kMarginalTensorDist π S) (kKeepInTensorMatrix π P S)
      (kStationaryTensorMatrix π S) := by rfl

/-- Additive tensorization of distance to stationarity:
$D_{\mathrm{KL}}(\bigotimes_{j=1}^k P_\pi^{(S_j)} \Vert \bigotimes_{j=1}^k \Pi^{(S_j)}) =
\sum_{j=1}^k D_{\mathrm{KL}}^{\pi^{(S_j)}}(P_\pi^{(S_j)} \Vert \Pi^{(S_j)})$. -/
theorem kDistToStat_eq_sum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kDistToStat π P S = ∑ j : Fin k, distToStat π P (S.parts j) := by
  rw [kDistToStat_def]
  have hstatMat : kStationaryTensorMatrix π S =
      Matrix.reindex (subpartitionCoordEquiv S).symm (subpartitionCoordEquiv S).symm
        (coordTensorMatrix fun j : Fin k ↦ stationaryProj (marginalDist π (S.parts j))) := by
    ext x y
    rw [kStationaryTensorMatrix_eq_stationaryProj hπ S, stationaryProj_apply,
      kMarginalTensorDist_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      coordTensorMatrix_apply]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  rw [hstatMat, kMarginalTensorDist_eq_comp, kKeepInTensorMatrix_eq_reindex,
    markovKLDiv_reindex (subpartitionCoordEquiv S),
    markovKLDiv_coordTensorMatrix (fun j ↦ isProbDist_marginalDist hπ.isProbDist (S.parts j))
      (fun j ↦ isStochasticMatrix_keepInMatrix hπ hP (S.parts j))
      (fun j ↦ stationaryProj_marginalDist_dom hπ P (S.parts j))]
  exact Finset.sum_congr rfl fun j _ ↦ (distToStat_def π P (S.parts j)).symm

/-- Complement-set tensorization of distance to stationarity:
$D_{\mathrm{KL}}(\bigotimes_{j=1}^k P_\pi^{(V_j \setminus S_j)} \Vert
\bigotimes_{j=1}^k \Pi^{(V_j \setminus S_j)}) =
\sum_{j=1}^k D_{\mathrm{KL}}^{\pi^{(V_j \setminus S_j)}}(P_\pi^{(V_j \setminus S_j)} \Vert
\Pi^{(V_j \setminus S_j)})$. -/
theorem kDistToStat_complIn_eq_sum {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (V S : KSubpartition k I) :
    kDistToStat π P (V.complIn S) = ∑ j : Fin k, distToStat π P (V.parts j \ S.parts j) := by
  rw [kDistToStat_eq_sum hπ hP (V.complIn S)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [KSubpartition.complIn_parts]

/-- Tensorized distance to stationarity vanishes on the empty $k$-subpartition `⊥`. -/
@[grind =]
theorem kDistToStat_bot {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    kDistToStat π P (⊥ : KSubpartition k I) = 0 := by
  rw [kDistToStat_eq_sum hπ hP]; simp [distToStat_empty hπ hP]

/-- Tensorized distance to stationarity is nonnegative. -/
theorem kDistToStat_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) : 0 ≤ kDistToStat π P S := by
  rw [kDistToStat_eq_sum hπ hP]
  exact Finset.sum_nonneg fun j _ ↦ distToStat_nonneg hπ hP (S.parts j)

/-- Exact definiteness characterization of `kDistToStat π P S = 0`. -/
theorem kDistToStat_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (S : KSubpartition k I) :
    kDistToStat π P S = 0 ↔ kKeepInTensorMatrix π P S = kStationaryTensorMatrix π S := by
  rw [kDistToStat_def]
  exact markovKLDiv_eq_zero_iff (isFullSupportProbDist_kMarginalTensorDist hπ S)
    (isStochasticMatrix_kKeepInTensorMatrix hπ hP S)
    (isStochasticMatrix_kStationaryTensorMatrix hπ S) fun _ y h0 ↦ by
      rw [kStationaryTensorMatrix_eq_stationaryProj hπ S, stationaryProj_apply] at h0
      exact False.elim ((isFullSupportProbDist_kMarginalTensorDist hπ S).ne_zero y h0)

/-! ### 4. Reductions at $k = 1$ along `KSubpartition.finOneOrderIso` -/

private lemma kMarginalTensorDist_fin_one (π : CoordSpace X → ℝ) (A : Finset I) :
    kMarginalTensorDist π (KSubpartition.finOneOrderIso.symm A) =
      marginalDist π A ∘ subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A) := by
  ext x; rw [kMarginalTensorDist_apply, Fin.prod_univ_one]; rfl

private lemma kKeepInTensorMatrix_fin_one (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (A : Finset I) :
    kKeepInTensorMatrix π P (KSubpartition.finOneOrderIso.symm A) =
      Matrix.reindex (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)).symm
        (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)).symm (keepInMatrix π P A) := by
  ext x y; rw [kKeepInTensorMatrix_apply, Fin.prod_univ_one]; rfl

/-- At $k = 1$, `kKeepInEntropyRate` recovers `keepInEntropyRate` along
`KSubpartition.finOneOrderIso.symm`. -/
theorem kKeepInEntropyRate_fin_one (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (A : Finset I) :
    kKeepInEntropyRate π P (KSubpartition.finOneOrderIso.symm A) = keepInEntropyRate π P A := by
  rw [kKeepInEntropyRate_def, kMarginalTensorDist_fin_one, kKeepInTensorMatrix_fin_one,
    markovEntropyRate_reindex (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)),
    keepInEntropyRate_def]

/-- At $k = 1$, `kDistToFact` recovers `distToFact` along `KSubpartition.finOneOrderIso.symm`. -/
theorem kDistToFact_fin_one (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (A : Finset I) :
    kDistToFact π P (KSubpartition.finOneOrderIso.symm A) = distToFact π P A := by
  rw [kDistToFact_def, distToFact_def]; congr 1; ext x y
  rw [kFullFactorMatrix_apply, kKeepInTensorMatrix_fin_one, bipartiteTensorMatrix_apply]
  have h1 : (Matrix.reindex (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)).symm
        (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)).symm (keepInMatrix π P A))
      ((KSubpartition.finOneOrderIso.symm A).supp.restrict x)
      ((KSubpartition.finOneOrderIso.symm A).supp.restrict y) =
      keepInMatrix π P A (A.restrict x) (A.restrict y) := rfl
  have h2 : leaveOutMatrix π P (KSubpartition.finOneOrderIso.symm A).supp
      ((Finset.univ \ (KSubpartition.finOneOrderIso.symm A).supp).restrict x)
      ((Finset.univ \ (KSubpartition.finOneOrderIso.symm A).supp).restrict y) =
      leaveOutMatrix π P A ((Finset.univ \ A).restrict x) ((Finset.univ \ A).restrict y) := by
    have hsupp := KSubpartition.supp_finOneOrderIso_symm A
    rw [leaveOutMatrix_apply, leaveOutMatrix_apply]
    generalize (KSubpartition.finOneOrderIso.symm A).supp = B at hsupp ⊢
    subst hsupp; rfl
  rw [h1, h2]

/-- At $k = 1$, `kDistToIndep` recovers `subsetDistToIndep` along
`KSubpartition.finOneOrderIso.symm`. -/
theorem kDistToIndep_fin_one (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (A : Finset I) :
    kDistToIndep π P (KSubpartition.finOneOrderIso.symm A) = subsetDistToIndep π P A := by
  rw [kDistToIndep_def, kMarginalTensorDist_fin_one, kKeepInTensorMatrix_fin_one,
    distToIndep_subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A), subsetDistToIndep_def]

/-- At $k = 1$, `kDistToStat` recovers `distToStat` along `KSubpartition.finOneOrderIso.symm`. -/
theorem kDistToStat_fin_one {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (A : Finset I) :
    kDistToStat π P (KSubpartition.finOneOrderIso.symm A) = distToStat π P A := by
  rw [kDistToStat_def, kMarginalTensorDist_fin_one, kKeepInTensorMatrix_fin_one,
    kStationaryTensorMatrix_def, kKeepInTensorMatrix_fin_one, keepInMatrix_stationaryProj hπ A,
    markovKLDiv_reindex (subCoordCongr (KSubpartition.supp_finOneOrderIso_symm A)), distToStat_def]

end TensorizedKernels

end Papers.arxiv_2503_23340
