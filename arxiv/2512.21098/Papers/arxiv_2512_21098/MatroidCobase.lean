/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Matroid Rank Construction, Separation, Contraction, and Cobase Restriction

Formalization of the matroid-theoretic preliminaries from Section 5 (`sec:prelimmatroid`,
lines 832–996) of Alexander Guterman and Andrey Yurkov, *"Linear varieties and matroids with
applications to the Cullis' determinant"* (`arXiv:2512.21098`,
`LinearSpacesCullistoArXiV.tex`), built directly on Mathlib's
`Matroid α` and `PaperLib.Combinatorics.Matroid.Rank`.

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

- `matroidOfRank`, `matroidOfRank_ground`, `instFiniteMatroidOfRank`,
  `matroidOfRank_indep_iff`, `matroidOfRank_rk_eq`,
  `matroidOfRank_rk_eq'`, `matroidOfRank_rank_eq`:
  construction of a finite matroid from a submodular, monotone rank function bounded by
  cardinality, together with its ground-set, independence, and rank characterizations.
- `exists_isBase_isCobase_disjoint`:
  separation of disjoint independent and coindependent sets by a disjoint base–cobase pair.
- `contract_indep_sdiff_iff_of_subset`:
  independence of `X ⊇ T` in `M` in terms of independence of `X \ T` in `M ／ T`.
- `coindep_sdiff_union_of_restrict_cobase`,
  `dual_rank_restrict_add_ncard_le`, `dual_rank_restrict_le_sub`:
  lifting a cobase of a restriction `M ↾ S` together with `I' \ S` to a coindependent set of `M`,
  and the resulting corank bound for restrictions.
- `coindep_sdiff_union_of_contract_restrict_cobase`,
  `dual_rank_contract_restrict_add_ncard_le`,
  `dual_rank_contract_restrict_le_sub`:
  lifting a cobase of a contraction-restriction `(M ／ T) ↾ S` together with `(I' \ T) \ S` to a
  coindependent set of `M`, and the resulting corank bound.

## Source correspondence

In `LinearSpacesCullistoArXiV.tex`, Section
`\label{sec:prelimmatroid}` (lines 832–996):

- `\label{lem:matroidRankProp}` (rank axioms `(R1)`–`(R3)`): provided by
  `Matroid.rk_le_ncard`, `Matroid.rk_mono`, and `Matroid.rk_inter_add_rk_union_le` in
  `PaperLib.Combinatorics.Matroid.Rank`.
- `\label{lem:RankPropImplyMatroid}`: `matroidOfRank`, `matroidOfRank_ground`,
  `instFiniteMatroidOfRank`, `matroidOfRank_indep_iff`,
  `matroidOfRank_rk_eq`, `matroidOfRank_rk_eq'`,
  `matroidOfRank_rank_eq`.
- `\label{lem:DualMatroidRank}`: provided by `Matroid.dual_rk_add_rank` in
  `PaperLib.Combinatorics.Matroid.Rank`.
- `\label{lem:MatroidIndepCoindepSep}`: `exists_isBase_isCobase_disjoint`
  (generalized without finiteness).
- `\label{lem:ContractionRank}`: provided by `Matroid.contract_rk_add_rk` and
  `Matroid.contract_rk_add_rk_eq` in `PaperLib.Combinatorics.Matroid.Rank`.
- `\label{cor:ContractionIndependent}`: `contract_indep_sdiff_iff_of_subset`
  (generalized without finiteness).
- `\label{lem:MatroidCobaseRestriction}`: `coindep_sdiff_union_of_restrict_cobase`
  (generalized without finiteness), `dual_rank_restrict_add_ncard_le`,
  `dual_rank_restrict_le_sub`.
- `\label{lem:MatroidCobaseContractionRestriction}`:
  `coindep_sdiff_union_of_contract_restrict_cobase` (generalized without finiteness and
  without requiring `T ⊆ M.E`), `dual_rank_contract_restrict_add_ncard_le`,
  `dual_rank_contract_restrict_le_sub` (generalized without requiring `T ⊆ M.E`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open Set
open scoped Matroid

/-! ### 1. Finite Matroids from Rank Axioms -/

section RankConstruction

open Matroid

variable {α : Type*}

private lemma rankProp_empty {E : Set α} {r : Set α → ℕ}
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard) : r ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((hr1 ∅ (empty_subset E)).trans_eq (ncard_empty α))

private lemma rankProp_sdiff_le {E : Set α} {r : Set α → ℕ}
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    {I J : Set α} (hIJ : I ⊆ J) (hJE : J ⊆ E) :
    r J ≤ r I + (J \ I).ncard := by
  have hsub := hr3 I (J \ I) (hIJ.trans hJE) (sdiff_subset.trans hJE)
  rw [union_sdiff_cancel hIJ] at hsub
  have hcard := hr1 (J \ I) (sdiff_subset.trans hJE)
  omega

private lemma rankProp_insert_le {E : Set α} {r : Set α → ℕ}
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    {X : Set α} (hXE : X ⊆ E) {e : α} (he : e ∈ E) :
    r (insert e X) ≤ r X + 1 := by
  have hsub := hr3 X {e} hXE (singleton_subset_iff.mpr he)
  rw [union_singleton] at hsub
  have hcard : r {e} ≤ 1 := (hr1 {e} (singleton_subset_iff.mpr he)).trans_eq (ncard_singleton e)
  omega

private lemma rankProp_union_eq_of_forall_insert_eq {E : Set α} (hE : E.Finite)
    {r : Set α → ℕ}
    (hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y)
    (hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    {I S : Set α} (hIE : I ⊆ E) (hSE : S ⊆ E)
    (hins : ∀ e ∈ S, r (insert e I) = r I) : r (I ∪ S) = r I := by
  have hSfin : S.Finite := hE.subset hSE
  induction S, hSfin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have hsE : s ⊆ E := (subset_insert a s).trans hSE
    have haE : a ∈ E := hSE (mem_insert a s)
    have h_ih : r (I ∪ s) = r I := ih hsE fun e he ↦ hins e (mem_insert_of_mem a he)
    have ha_eq : r (insert a I) = r I := hins a (mem_insert a s)
    have hIsE : I ∪ s ⊆ E := union_subset hIE hsE
    have hsub := hr3 (I ∪ s) (insert a I) hIsE (insert_subset haE hIE)
    have h_inter_ge : r I ≤ r ((I ∪ s) ∩ insert a I) :=
      hr2 I ((I ∪ s) ∩ insert a I) (subset_inter subset_union_left (subset_insert a I))
        (inter_subset_left.trans hIsE)
    have h_union_eq : (I ∪ s) ∪ insert a I = I ∪ insert a s := by
      ext z; simp only [mem_union, mem_insert_iff]; tauto
    rw [h_union_eq] at hsub
    have h_union_ge : r I ≤ r (I ∪ insert a s) :=
      hr2 I (I ∪ insert a s) subset_union_left (union_subset hIE hSE)
    omega

/-- Construct the finite matroid on `E` determined by a function `r : Set α → ℕ` satisfying
cardinality boundedness (`r X ≤ X.ncard`), monotonicity on subsets of `E`, and submodularity on
subsets of `E`. Its independent sets are `{I ⊆ E | r I = I.ncard}` and its subset rank agrees
with `r` on `E`. -/
def matroidOfRank {E : Set α} (hE : E.Finite) (r : Set α → ℕ)
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y)
    (hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) : Matroid α :=
  (IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ r I = I.ncard)
    ⟨empty_subset E, by rw [rankProp_empty hr1, ncard_empty]⟩
    (fun {I J} ⟨hJE, hJeq⟩ hIJ ↦ by
      have hIE : I ⊆ E := hIJ.trans hJE
      have hJfin : J.Finite := hE.subset hJE
      have h_le := hr1 I hIE
      have h_sdiff := rankProp_sdiff_le hr1 hr3 hIJ hJE
      have h_card := ncard_sdiff_add_ncard_of_subset hIJ hJfin
      exact ⟨hIE, by omega⟩)
    (fun {I J} ⟨hIE, hIeq⟩ ⟨hJE, hJeq⟩ hlt ↦ by
      by_contra! hno
      have hins : ∀ e ∈ J, r (insert e I) = r I := fun e heJ ↦ by
        by_cases heI : e ∈ I
        · rw [insert_eq_of_mem heI]
        · have heE : e ∈ E := hJE heJ
          have h_not_eq := hno e heJ heI (insert_subset heE hIE)
          rw [ncard_insert_of_notMem heI (hE.subset hIE)] at h_not_eq
          have h₁ : r I ≤ r (insert e I) :=
            hr2 I (insert e I) (subset_insert e I) (insert_subset heE hIE)
          have h₂ : r (insert e I) ≤ r I + 1 := rankProp_insert_le hr1 hr3 hIE heE
          omega
      have hunion := rankProp_union_eq_of_forall_insert_eq hE hr2 hr3 hIE hJE hins
      have hJ_le : r J ≤ r (I ∪ J) := hr2 J (I ∪ J) subset_union_right (union_subset hIE hJE)
      omega)
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `matroidOfRank hE r hr1 hr2 hr3` is `E`. -/
@[simp, grind =]
theorem matroidOfRank_ground {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
    {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
    {hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y}
    {hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y} :
    (matroidOfRank hE r hr1 hr2 hr3).E = E := rfl

/-- The matroid `matroidOfRank hE r hr1 hr2 hr3` has finite ground set. -/
instance instFiniteMatroidOfRank {E : Set α} (hE : E.Finite) (r : Set α → ℕ)
    (hr1 : ∀ X ⊆ E, r X ≤ X.ncard)
    (hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y)
    (hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) :
    (matroidOfRank hE r hr1 hr2 hr3).Finite := ⟨hE⟩

/-- A set `I` is independent in `matroidOfRank hE r hr1 hr2 hr3` if and only if `I ⊆ E` and
`r I = I.ncard`. -/
@[simp, grind =]
theorem matroidOfRank_indep_iff {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
    {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
    {hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y}
    {hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y}
    {I : Set α} :
    (matroidOfRank hE r hr1 hr2 hr3).Indep I ↔ I ⊆ E ∧ r I = I.ncard := Iff.rfl

/-- The natural-number subset rank of `matroidOfRank hE r hr1 hr2 hr3` agrees with `r` on every
subset `X ⊆ E`. -/
@[simp]
theorem matroidOfRank_rk_eq {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
    {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
    {hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y}
    {hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y}
    {X : Set α} (hX : X ⊆ E) :
    (matroidOfRank hE r hr1 hr2 hr3).rk X = r X := by
  let M := matroidOfRank hE r hr1 hr2 hr3
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  obtain ⟨hIE, hIeq⟩ := matroidOfRank_indep_iff.mp hI.indep
  have hins : ∀ e ∈ X, r (insert e I) = r I := fun e heX ↦ by
    by_cases heI : e ∈ I
    · rw [insert_eq_of_mem heI]
    · have hnot_indep : ¬ M.Indep (insert e I) := fun hind ↦
        heI (hI.mem_of_insert_indep heX hind)
      rw [matroidOfRank_indep_iff, and_iff_right (insert_subset (hX heX) hIE),
        ncard_insert_of_notMem heI (hE.subset hIE)] at hnot_indep
      have h₁ : r I ≤ r (insert e I) :=
        hr2 I (insert e I) (subset_insert e I) (insert_subset (hX heX) hIE)
      have h₂ : r (insert e I) ≤ r I + 1 := rankProp_insert_le hr1 hr3 hIE (hX heX)
      omega
  have hunion := rankProp_union_eq_of_forall_insert_eq hE hr2 hr3 hIE hX hins
  rw [union_eq_self_of_subset_left hI.subset] at hunion
  rw [hI.rk_eq_ncard, ← hIeq, ← hunion]

/-- For an arbitrary set `X : Set α`, `(matroidOfRank hE r hr1 hr2 hr3).rk X = r (X ∩ E)`. -/
theorem matroidOfRank_rk_eq' {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
    {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
    {hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y}
    {hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y}
    (X : Set α) :
    (matroidOfRank hE r hr1 hr2 hr3).rk X = r (X ∩ E) := by
  rw [← rk_inter_ground, matroidOfRank_ground, matroidOfRank_rk_eq inter_subset_right]

/-- The ambient natural-number rank of `matroidOfRank hE r hr1 hr2 hr3` equals `r E`. -/
@[simp]
theorem matroidOfRank_rank_eq {E : Set α} {hE : E.Finite} {r : Set α → ℕ}
    {hr1 : ∀ X ⊆ E, r X ≤ X.ncard}
    {hr2 : ∀ X Y, X ⊆ Y → Y ⊆ E → r X ≤ r Y}
    {hr3 : ∀ X Y, X ⊆ E → Y ⊆ E → r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y} :
    (matroidOfRank hE r hr1 hr2 hr3).rank = r E := by
  rw [← rk_ground, matroidOfRank_ground, matroidOfRank_rk_eq Subset.rfl]

end RankConstruction

/-! ### 2. Separation of Independent and Coindependent Sets, and Contraction Independence -/

section SeparationAndContraction

variable {α : Type*} {M : Matroid α}

/-- Any disjoint independent set `I` and coindependent set `I'` of a matroid `M` extend
simultaneously to a disjoint base `B` and cobasis `B'` of `M`. -/
theorem exists_isBase_isCobase_disjoint {I I' : Set α} (hI : M.Indep I) (hI' : M.Coindep I')
    (hdj : Disjoint I I') :
    ∃ B B', M.IsBase B ∧ M✶.IsBase B' ∧ Disjoint B B' ∧ I ⊆ B ∧ I' ⊆ B' := by
  obtain ⟨B₀, hB₀, hB₀sub⟩ := hI'.exists_isBase_subset_compl
  obtain ⟨B, hB, hIB, hBsub⟩ := hI.exists_isBase_subset_union_isBase hB₀
  refine ⟨B, M.E \ B, hB, hB.compl_isBase_dual, disjoint_sdiff_right, hIB, fun x hxI' ↦ ?_⟩
  refine ⟨hI'.subset_ground hxI', fun hxB ↦ ?_⟩
  rcases hBsub hxB with hxI | hxB₀
  · exact disjoint_left.mp hdj hxI hxI'
  · exact (hB₀sub hxB₀).2 hxI'

/-- If `T` is independent in `M` and `T ⊆ X`, then `X` is independent in `M` if and only if
`X \ T` is independent in the contraction `M ／ T`. -/
theorem contract_indep_sdiff_iff_of_subset {T X : Set α} (hT : M.Indep T) (hTX : T ⊆ X) :
    M.Indep X ↔ (M ／ T).Indep (X \ T) := by
  rw [← hT.union_indep_iff_contract_indep, union_eq_self_of_subset_left hTX]

end SeparationAndContraction

/-! ### 3. Cobases and Corank under Restriction and Contraction -/

section CobaseRestriction

variable {α : Type*} {M : Matroid α}

/-- If `S ⊆ M.E`, `I'` is coindependent in `M`, and `B'` is a cobasis of `M ↾ S`, then
`(I' \ S) ∪ B'` is coindependent in `M`. -/
theorem coindep_sdiff_union_of_restrict_cobase {S I' B' : Set α}
    (hS : S ⊆ M.E) (hI' : M.Coindep I') (hB' : (M ↾ S)✶.IsBase B') :
    M.Coindep ((I' \ S) ∪ B') := by
  have hB'S : B' ⊆ S := hB'.subset_ground
  have hB_base : (M ↾ S).IsBase (S \ B') := hB'.compl_isBase_of_dual
  have hB_indep : M.Indep (S \ B') := hB_base.indep.of_restrict
  have hI'S : M.Coindep (I' \ S) := hI'.indep.sdiff S
  have hdj : Disjoint (S \ B') (I' \ S) :=
    disjoint_sdiff_right.mono_left sdiff_subset
  obtain ⟨B₀, B₀', hB₀, hB₀', hdj₀, hBB₀, hI'B₀'⟩ :=
    exists_isBase_isCobase_disjoint hB_indep hI'S hdj
  have hB₀_eq : B₀ ∩ S = S \ B' := by
    refine (hB_base.eq_of_subset_indep ?_ (subset_inter hBB₀ sdiff_subset)).symm
    exact Matroid.restrict_indep_iff.mpr ⟨hB₀.indep.inter_right S, inter_subset_right⟩
  have hB₀'_eq : B₀' = M.E \ B₀ := by
    have hcomp := hB₀.eq_of_subset_isBase hB₀'.compl_isBase_of_dual
      (subset_sdiff.mpr ⟨hB₀.subset_ground, hdj₀⟩)
    rw [hcomp, sdiff_sdiff_cancel_left (Matroid.dual_ground ▸ hB₀'.subset_ground)]
  have hB'sub : B' ⊆ B₀' := by
    intro x hxB'
    have hxS : x ∈ S := hB'S hxB'
    rw [hB₀'_eq]
    refine ⟨hS hxS, fun hxB₀ ↦ ?_⟩
    have hx_diff : x ∈ S \ B' := hB₀_eq ▸ ⟨hxB₀, hxS⟩
    exact hx_diff.2 hxB'
  exact hB₀'.indep.subset (union_subset hI'B₀' hB'sub)

/-- Corank inequality for a restriction of a finite matroid `M` (subtraction-free form):
for `S ⊆ M.E` and coindependent `I'`, `(M ↾ S)✶.rank + (I' \ S).ncard ≤ M✶.rank`. -/
theorem dual_rank_restrict_add_ncard_le [M.Finite] {S I' : Set α}
    (hS : S ⊆ M.E) (hI' : M.Coindep I') :
    (M ↾ S)✶.rank + (I' \ S).ncard ≤ M✶.rank := by
  obtain ⟨B', hB'⟩ := (M ↾ S)✶.exists_isBase
  have hcoind : M.Coindep ((I' \ S) ∪ B') :=
    coindep_sdiff_union_of_restrict_cobase hS hI' hB'
  have hdj : Disjoint (I' \ S) B' :=
    disjoint_sdiff_left.mono_right hB'.subset_ground
  have hI'S_fin : (I' \ S).Finite := (M.set_finite I' hI'.subset_ground).sdiff
  have hB'_fin : B'.Finite := (M.set_finite S hS).subset hB'.subset_ground
  have hcard : ((I' \ S) ∪ B').ncard = (I' \ S).ncard + B'.ncard :=
    ncard_union_eq hdj hI'S_fin hB'_fin
  have hrk : ((I' \ S) ∪ B').ncard ≤ M✶.rank := by
    rw [← hcoind.indep.rk_eq_ncard]
    exact M✶.rk_le_rank _
  rw [← hB'.ncard_eq_rank]
  omega

/-- Corank inequality for a restriction of a finite matroid `M`: for `S ⊆ M.E` and coindependent
`I'`, `(M ↾ S)✶.rank ≤ M✶.rank - (I' \ S).ncard`. -/
theorem dual_rank_restrict_le_sub [M.Finite] {S I' : Set α}
    (hS : S ⊆ M.E) (hI' : M.Coindep I') :
    (M ↾ S)✶.rank ≤ M✶.rank - (I' \ S).ncard :=
  Nat.le_sub_of_add_le (dual_rank_restrict_add_ncard_le hS hI')

/-- If `S ⊆ M.E \ T`, `I'` is coindependent in `M`, and `B'` is a cobasis of `(M ／ T) ↾ S`,
then `((I' \ T) \ S) ∪ B'` is coindependent in `M`. -/
theorem coindep_sdiff_union_of_contract_restrict_cobase {T S I' B' : Set α}
    (hS : S ⊆ M.E \ T) (hI' : M.Coindep I') (hB' : ((M ／ T) ↾ S)✶.IsBase B') :
    M.Coindep (((I' \ T) \ S) ∪ B') := by
  have hI'T : (M ／ T).Coindep (I' \ T) :=
    Matroid.coindep_contract_iff.mpr ⟨hI'.indep.sdiff T, disjoint_sdiff_left⟩
  have hcon := coindep_sdiff_union_of_restrict_cobase (M := M ／ T) hS hI'T hB'
  exact (Matroid.coindep_contract_iff.mp hcon).1

/-- Corank inequality for a restriction of a contraction of a finite matroid `M` (subtraction-free
form): for `S ⊆ M.E \ T` and coindependent `I'`,
`((M ／ T) ↾ S)✶.rank + ((I' \ T) \ S).ncard ≤ M✶.rank`. -/
theorem dual_rank_contract_restrict_add_ncard_le [M.Finite] {T S I' : Set α}
    (hS : S ⊆ M.E \ T) (hI' : M.Coindep I') :
    ((M ／ T) ↾ S)✶.rank + ((I' \ T) \ S).ncard ≤ M✶.rank := by
  have hI'T : (M ／ T).Coindep (I' \ T) :=
    Matroid.coindep_contract_iff.mpr ⟨hI'.indep.sdiff T, disjoint_sdiff_left⟩
  have h1 := dual_rank_restrict_add_ncard_le (M := M ／ T) hS hI'T
  have h2 : (M ／ T)✶.rank ≤ M✶.rank := by
    obtain ⟨B, hB⟩ := (M ／ T)✶.exists_isBase
    have hBind : M✶.Indep B := by
      rw [Matroid.dual_contract] at hB
      exact hB.indep.of_delete
    rw [← hB.ncard_eq_rank, ← hBind.rk_eq_ncard]
    exact M✶.rk_le_rank B
  omega

/-- Corank inequality for a restriction of a contraction of a finite matroid `M`: for
`S ⊆ M.E \ T` and coindependent `I'`,
`((M ／ T) ↾ S)✶.rank ≤ M✶.rank - ((I' \ T) \ S).ncard`. -/
theorem dual_rank_contract_restrict_le_sub [M.Finite] {T S I' : Set α}
    (hS : S ⊆ M.E \ T) (hI' : M.Coindep I') :
    ((M ／ T) ↾ S)✶.rank ≤ M✶.rank - ((I' \ T) \ S).ncard :=
  Nat.le_sub_of_add_le (dual_rank_contract_restrict_add_ncard_le hS hI')

end CobaseRestriction

end Papers.arxiv_2512_21098
