module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2504_12196.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Second Moment Method for Ordered Loose Paths (`arXiv:2504.12196` Section 5)

Combinatorial overlap analysis, reusable second-moment geometric-sum variance bound, and the
almost-sure lower bound in the regime
$\Omega((\log n)^{r - 1} / n^{r - 1}) = p \ll 1 / n^{(r - 1) / 2}$
for Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*, `arXiv:2504.12196`,
rev. 2026-04-02).

## Main declarations

- `Papers.arxiv_2504_12196.pathEdgeSet`, `pathAdjCount`, `pathEdgePreimage`,
  `card_biUnion_vertexPathEdge`, `card_biUnion_id_eq_mul_sub`: vertex-union cardinality
  $|V(I)| = a r - b$ for overlapping edge subcollections of a loose path.
- `Papers.arxiv_2504_12196.pathSubsetFamily`, `card_pathSubsetFamily_eq`,
  `card_pathSubsetFamily_le`, `overlapPairCount`, `overlapPairCount_le_real`: run-counting
  combinatorial bound on $n_{a, b}$.
- `Papers.arxiv_2504_12196.variance_orderedLoosePathCount_le_geometric_sum`,
  `hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le`: reusable second-moment variance
  and Chebyshev tail bounds.
- `Papers.arxiv_2504_12196.sec5PathLength`,
  `holdsAAS_sec5PathLength_le_maxOrderedLoosePathLength`,
  `exists_const_holdsAAS_le_maxOrderedLoosePathLength_sec5`: a.a.s. lower bound for
  $\Omega((\log n)^{r - 1} / n^{r - 1}) = p \ll 1 / n^{(r - 1) / 2}$.

## Source correspondence

- `LongOrderedPaths_rev_4_1_2026.tex`, Section 5 (`\label{sec:second_moment}`, L619–715):
  - L643–661: `card_biUnion_id_eq_mul_sub`, `card_pathSubsetFamily_eq`,
    `card_pathSubsetFamily_le`.
  - L664–670: `overlapPairCount`, `overlapPairCount_le_real`.
  - L672–691: `variance_orderedLoosePathCount_le_geometric_sum`,
    `hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le`.
  - L693–714: `sec5PathLength`, `holdsAAS_sec5PathLength_le_maxOrderedLoosePathLength`,
    `exists_const_holdsAAS_le_maxOrderedLoosePathLength_sec5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12196

open Finset MeasureTheory ProbabilityTheory

/-! ### Path edge sets, adjacency counts, and vertex-union cardinality -/

section OverlapCombinatorics

variable {r ℓ : ℕ} {V : Type*} [LinearOrder V]

/-- The finite set of hyperedges in the unique ordered loose path of length `ℓ` along `S`. -/
def pathEdgeSet (r ℓ : ℕ) (S : Finset V) : Finset (Finset V) :=
  (vertexPathEdges r ℓ S).toFinset

/-- Definitional unfolding of `pathEdgeSet`. -/
lemma pathEdgeSet_def (r ℓ : ℕ) (S : Finset V) :
    pathEdgeSet r ℓ S = (vertexPathEdges r ℓ S).toFinset := by rfl

/-- Membership characterization for `pathEdgeSet`. -/
@[simp]
lemma mem_pathEdgeSet_iff {r ℓ : ℕ} {S e : Finset V} :
    e ∈ pathEdgeSet r ℓ S ↔ e ∈ vertexPathEdges r ℓ S := by
  rw [pathEdgeSet_def, List.mem_toFinset]

/-- Cardinality of `pathEdgeSet r ℓ S` when `#S = ℓ * (r - 1) + 1` and `2 ≤ r`. -/
lemma card_pathEdgeSet {S : Finset V} (hS : #S = ℓ * (r - 1) + 1) (hr : 2 ≤ r) :
    #(pathEdgeSet r ℓ S) = ℓ := by
  rw [pathEdgeSet_def, List.toFinset_card_of_nodup (nodup_vertexPathEdges r ℓ S),
    length_vertexPathEdges hS hr]

/-- Every edge in `pathEdgeSet r ℓ S` has cardinality `r`. -/
lemma card_mem_pathEdgeSet {S e : Finset V} (he : e ∈ pathEdgeSet r ℓ S) : #e = r :=
  card_mem_vertexPathEdges (mem_pathEdgeSet_iff.mp he)

/-- Every edge in `pathEdgeSet r ℓ S` is a subset of `S`. -/
lemma subset_of_mem_pathEdgeSet {S e : Finset V} (he : e ∈ pathEdgeSet r ℓ S) : e ⊆ S := by
  rw [mem_pathEdgeSet_iff] at he
  by_cases h : #S = ℓ * (r - 1) + 1 ∧ 2 ≤ r
  · rw [vertexPathEdges_of_pos h.1 h.2, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩
    exact vertexPathEdge_subset r ℓ S h.1 k
  · simp [vertexPathEdges_of_not h] at he

/-- For `2 ≤ r`, the indexed edge map `vertexPathEdge r ℓ S hS : Fin ℓ → Finset V` is
injective. -/
lemma vertexPathEdge_injective (hr : 2 ≤ r) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1) :
    Function.Injective (vertexPathEdge r ℓ S hS) := by
  intro k₁ k₂ heq
  have hm := congrArg
    (fun s : Finset V ↦ if hn : s.Nonempty then some (s.min' hn) else none) heq
  simp only [vertexPathEdge_nonempty r ℓ S hS (by omega), ↓reduceDIte, Option.some.injEq,
    vertexPathEdge_min' r ℓ S hS (by omega)] at hm
  have hv := congrArg Fin.val ((S.orderEmbOfFin hS).injective hm)
  dsimp only at hv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hv)

/-- Representation of `pathEdgeSet r ℓ S` as the image of `Finset.univ : Finset (Fin ℓ)`. -/
lemma pathEdgeSet_eq_image (hr : 2 ≤ r) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1) :
    pathEdgeSet r ℓ S = (univ : Finset (Fin ℓ)).image (vertexPathEdge r ℓ S hS) := by
  ext e
  simp only [mem_pathEdgeSet_iff, vertexPathEdges_of_pos hS hr, List.mem_map, List.mem_finRange,
    true_and, mem_image, mem_univ]

private lemma vertexPathEdge_inter_succ (hr : 2 ≤ r) {S : Finset V}
    (hS : #S = ℓ * (r - 1) + 1) {k₁ k₂ : Fin ℓ} (hk : k₁.1 + 1 = k₂.1) :
    vertexPathEdge r ℓ S hS k₁ ∩ vertexPathEdge r ℓ S hS k₂ =
      singleton ((vertexPathEdge r ℓ S hS k₂).min'
        (vertexPathEdge_nonempty r ℓ S hS (by omega) k₂)) := by
  have h1 := vertexPathEdge_nonempty r ℓ S hS (by omega) k₁
  have h2 := vertexPathEdge_nonempty r ℓ S hS (by omega) k₂
  have hm : (vertexPathEdge r ℓ S hS k₁).max' h1 = (vertexPathEdge r ℓ S hS k₂).min' h2 := by
    rw [vertexPathEdge_max' r ℓ S hS (by omega) k₁, vertexPathEdge_min' r ℓ S hS (by omega) k₂]
    congr 1; ext; dsimp; rw [hk]
  rw [← hm]
  exact inter_eq_singleton_of_max'_eq_min' hm

private lemma vertexPathEdge_disjoint_of_succ_lt (hr : 2 ≤ r) {S : Finset V}
    (hS : #S = ℓ * (r - 1) + 1) {k₁ k₂ : Fin ℓ} (hk : k₁.1 + 1 < k₂.1) :
    Disjoint (vertexPathEdge r ℓ S hS k₁) (vertexPathEdge r ℓ S hS k₂) := by
  have h1 := vertexPathEdge_nonempty r ℓ S hS (by omega) k₁
  have h2 := vertexPathEdge_nonempty r ℓ S hS (by omega) k₂
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hlt_idx : (k₁.1 + 1) * (r - 1) < k₂.1 * (r - 1) :=
    Nat.mul_lt_mul_of_pos_right hk (by omega)
  have hlt : (vertexPathEdge r ℓ S hS k₁).max' h1 < (vertexPathEdge r ℓ S hS k₂).min' h2 := by
    rw [vertexPathEdge_max' r ℓ S hS (by omega) k₁, vertexPathEdge_min' r ℓ S hS (by omega) k₂]
    exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr hlt_idx)
  exact absurd ((le_max' _ x hx₁).trans_lt (hlt.trans_le (min'_le _ x hx₂))) (lt_irrefl x)

/-- Number of adjacent consecutive index pairs `{k, k + 1} ⊆ J` in `J : Finset (Fin ℓ)`. -/
def pathAdjCount {ℓ : ℕ} (J : Finset (Fin ℓ)) : ℕ :=
  #((univ : Finset (Fin ℓ)).filter
    (fun k ↦ k ∈ J ∧ ∃ h : k.1 + 1 < ℓ, ⟨k.1 + 1, h⟩ ∈ J))

/-- Definitional unfolding of `pathAdjCount`. -/
lemma pathAdjCount_def {ℓ : ℕ} (J : Finset (Fin ℓ)) :
    pathAdjCount J =
      #((univ : Finset (Fin ℓ)).filter
        (fun k ↦ k ∈ J ∧ ∃ h : k.1 + 1 < ℓ, ⟨k.1 + 1, h⟩ ∈ J)) := by rfl

/-- The empty index subset has zero adjacent pairs. -/
@[simp]
lemma pathAdjCount_empty {ℓ : ℕ} : pathAdjCount (∅ : Finset (Fin ℓ)) = 0 := by
  simp [pathAdjCount_def]

/-- Every index subset `J` has `pathAdjCount J ≤ #J`. -/
lemma pathAdjCount_le_card {ℓ : ℕ} (J : Finset (Fin ℓ)) : pathAdjCount J ≤ #J := by
  rw [pathAdjCount_def]
  exact card_le_card fun k hk ↦ (mem_filter.mp hk).2.1

/-- Every nonempty index subset `J` has `pathAdjCount J ≤ #J - 1`. -/
theorem pathAdjCount_le_pred {ℓ : ℕ} {J : Finset (Fin ℓ)} (hJ : J.Nonempty) :
    pathAdjCount J ≤ #J - 1 := by
  rw [pathAdjCount_def, ← card_erase_of_mem (max'_mem J hJ)]
  refine card_le_card fun k hk ↦ ?_
  rcases mem_filter.mp hk with ⟨_, hkJ, hlt, hk1⟩
  refine mem_erase.mpr ⟨?_, hkJ⟩
  intro hmax
  have hle : (⟨k.1 + 1, hlt⟩ : Fin ℓ) ≤ J.max' hJ := le_max' J _ hk1
  have : k.1 + 1 ≤ k.1 := by simpa [hmax] using Fin.le_def.mp hle
  omega

/-- Index preimage of `I : Finset (Finset V)` inside `Fin ℓ` along `vertexPathEdge r ℓ S hS`. -/
def pathEdgePreimage (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (I : Finset (Finset V)) : Finset (Fin ℓ) :=
  (univ : Finset (Fin ℓ)).filter (fun k ↦ vertexPathEdge r ℓ S hS k ∈ I)

/-- Definitional unfolding of `pathEdgePreimage`. -/
lemma pathEdgePreimage_def (r ℓ : ℕ) (S : Finset V) (hS : #S = ℓ * (r - 1) + 1)
    (I : Finset (Finset V)) :
    pathEdgePreimage r ℓ S hS I =
      (univ : Finset (Fin ℓ)).filter (fun k ↦ vertexPathEdge r ℓ S hS k ∈ I) := by rfl

/-- Membership characterization for `pathEdgePreimage`. -/
@[simp]
lemma mem_pathEdgePreimage_iff {r ℓ : ℕ} {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    {I : Finset (Finset V)} {k : Fin ℓ} :
    k ∈ pathEdgePreimage r ℓ S hS I ↔ vertexPathEdge r ℓ S hS k ∈ I := by
  simp [pathEdgePreimage_def]

/-- For `I ⊆ pathEdgeSet r ℓ S`, its image under `vertexPathEdge` recovers `I`. -/
lemma image_pathEdgePreimage (hr : 2 ≤ r) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    {I : Finset (Finset V)} (hI : I ⊆ pathEdgeSet r ℓ S) :
    (pathEdgePreimage r ℓ S hS I).image (vertexPathEdge r ℓ S hS) = I := by
  ext e
  simp only [mem_image, mem_pathEdgePreimage_iff]
  refine ⟨fun ⟨_, hk, he⟩ ↦ he ▸ hk, fun heI ↦ ?_⟩
  rcases mem_image.mp ((pathEdgeSet_eq_image hr hS) ▸ hI heI) with ⟨k, _, rfl⟩
  exact ⟨k, heI, rfl⟩

/-- For `2 ≤ r` and `I ⊆ pathEdgeSet r ℓ S`, `#(pathEdgePreimage r ℓ S hS I) = #I`. -/
lemma card_pathEdgePreimage (hr : 2 ≤ r) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    {I : Finset (Finset V)} (hI : I ⊆ pathEdgeSet r ℓ S) :
    #(pathEdgePreimage r ℓ S hS I) = #I := by
  calc #(pathEdgePreimage r ℓ S hS I)
      = #((pathEdgePreimage r ℓ S hS I).image (vertexPathEdge r ℓ S hS)) :=
        (card_image_of_injective _ (vertexPathEdge_injective hr S hS)).symm
    _ = #I := by rw [image_pathEdgePreimage hr hS hI]

private lemma pathAdjCount_insert_max' {ℓ : ℕ} {J : Finset (Fin ℓ)} (hJ : J.Nonempty) :
    pathAdjCount J =
      if ∃ h0 : 0 < (J.max' hJ).1, ⟨(J.max' hJ).1 - 1, by omega⟩ ∈ J
      then pathAdjCount (J.erase (J.max' hJ)) + 1
      else pathAdjCount (J.erase (J.max' hJ)) := by
  set kMax := J.max' hJ
  set J' := J.erase kMax
  split_ifs with hprev
  · rcases hprev with ⟨h0, hkPrev⟩
    let kPrev : Fin ℓ := ⟨kMax.1 - 1, by omega⟩
    have hfilt : (univ : Finset (Fin ℓ)).filter
        (fun k ↦ k ∈ J ∧ ∃ h : k.1 + 1 < ℓ, ⟨k.1 + 1, h⟩ ∈ J) =
        insert kPrev ((univ : Finset (Fin ℓ)).filter
          (fun k ↦ k ∈ J' ∧ ∃ h : k.1 + 1 < ℓ, ⟨k.1 + 1, h⟩ ∈ J')) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun ⟨hkJ, hlt, hk1⟩ ↦ ?_, fun hk ↦ ?_⟩
      · by_cases hkp : k = kPrev
        · exact Or.inl hkp
        · have hk_ne : k ≠ kMax := fun hmax ↦ by
            have : (⟨k.1 + 1, hlt⟩ : Fin ℓ) ≤ kMax := le_max' J _ hk1
            have : k.1 + 1 ≤ k.1 := by simpa [hmax] using Fin.le_def.mp this
            omega
          have hk1_ne : (⟨k.1 + 1, hlt⟩ : Fin ℓ) ≠ kMax := fun hmax ↦ hkp (Fin.ext (by
            have : k.1 + 1 = kMax.1 := by simpa using congrArg Fin.val hmax
            simp [kPrev]; omega))
          exact Or.inr ⟨mem_erase.mpr ⟨hk_ne, hkJ⟩, hlt, mem_erase.mpr ⟨hk1_ne, hk1⟩⟩
      · rcases hk with rfl | ⟨hk_J', hlt, hk1_J'⟩
        · have hk1 : (⟨kPrev.1 + 1, by simp [kPrev]; omega⟩ : Fin ℓ) = J.max' hJ :=
            Fin.ext (by simp [kPrev, kMax]; omega)
          exact ⟨hkPrev, by simp [kPrev]; omega, hk1 ▸ max'_mem J hJ⟩
        · exact ⟨mem_of_mem_erase hk_J', hlt, mem_of_mem_erase hk1_J'⟩
    have hnot : kPrev ∉ (univ : Finset (Fin ℓ)).filter
        (fun k ↦ k ∈ J' ∧ ∃ h : k.1 + 1 < ℓ, ⟨k.1 + 1, h⟩ ∈ J') := by
      simp only [mem_filter, mem_univ, true_and, not_and]
      intro _ ⟨hlt, hk1⟩
      have heq : (⟨kPrev.1 + 1, hlt⟩ : Fin ℓ) = kMax := Fin.ext (by simp [kPrev]; omega)
      rw [heq] at hk1
      exact notMem_erase kMax J hk1
    rw [pathAdjCount_def, hfilt, card_insert_of_notMem hnot, pathAdjCount_def]
  · rw [pathAdjCount_def, pathAdjCount_def]
    congr 1; ext k
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hkJ, hlt, hk1⟩ ↦ ?_,
      fun ⟨hk_J', hlt, hk1_J'⟩ ↦ ⟨mem_of_mem_erase hk_J', hlt, mem_of_mem_erase hk1_J'⟩⟩
    have hk_ne : k ≠ kMax := fun hmax ↦ by
      have : (⟨k.1 + 1, hlt⟩ : Fin ℓ) ≤ kMax := le_max' J _ hk1
      have : k.1 + 1 ≤ k.1 := by simpa [hmax] using Fin.le_def.mp this
      omega
    have hk1_ne : (⟨k.1 + 1, hlt⟩ : Fin ℓ) ≠ kMax := fun hmax ↦ hprev ⟨by
      have : k.1 + 1 = kMax.1 := by simpa using congrArg Fin.val hmax
      omega, by
      have : k.1 + 1 = kMax.1 := by simpa using congrArg Fin.val hmax
      convert hkJ using 1; ext; dsimp; omega⟩
    exact ⟨mem_erase.mpr ⟨hk_ne, hkJ⟩, hlt, mem_erase.mpr ⟨hk1_ne, hk1⟩⟩

/-- For `2 ≤ r`, the vertex union of `J.image (vertexPathEdge r ℓ S hS)` has cardinality
`#J * r - pathAdjCount J`. -/
theorem card_biUnion_vertexPathEdge (hr : 2 ≤ r) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    (J : Finset (Fin ℓ)) :
    #(J.biUnion (vertexPathEdge r ℓ S hS)) = #J * r - pathAdjCount J := by
  induction hn : #J using Nat.strong_induction_on generalizing J with
  | ind m ih =>
    cases m with
    | zero => rw [card_eq_zero.mp hn]; simp
    | succ m =>
      have hJ : J.Nonempty := card_pos.mp (by omega)
      set kMax := J.max' hJ
      set J' := J.erase kMax
      have hJ'_card : #J' = m := by rw [card_erase_of_mem (max'_mem J hJ), hn]; simp
      have hbi : J.biUnion (vertexPathEdge r ℓ S hS) =
          vertexPathEdge r ℓ S hS kMax ∪ J'.biUnion (vertexPathEdge r ℓ S hS) := by
        conv_lhs => rw [← insert_erase (max'_mem J hJ), biUnion_insert]
      have hcard_sum := card_union_add_card_inter
        (vertexPathEdge r ℓ S hS kMax) (J'.biUnion (vertexPathEdge r ℓ S hS))
      rw [← hbi, card_vertexPathEdge, ih m (Nat.lt_succ_self m) J' hJ'_card] at hcard_sum
      have hadj_le : pathAdjCount J' ≤ m * r :=
        (pathAdjCount_le_card J').trans (hJ'_card ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < r))
      have hj_lt : ∀ j ∈ J', j < kMax := fun j hj ↦
        lt_of_le_of_ne (le_max' J j (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
      rw [pathAdjCount_insert_max' hJ]
      split_ifs with hprev
      · rcases hprev with ⟨h0, hkPrev⟩
        let kPrev : Fin ℓ := ⟨kMax.1 - 1, by omega⟩
        have hkPrev_lt : kPrev < kMax := Fin.lt_def.mpr (by
          change kMax.1 - 1 < kMax.1; exact Nat.sub_lt h0 Nat.one_pos)
        have hkPrev_J' : kPrev ∈ J' := mem_erase.mpr ⟨Fin.ne_of_lt hkPrev_lt, hkPrev⟩
        let vMin := (vertexPathEdge r ℓ S hS kMax).min'
          (vertexPathEdge_nonempty r ℓ S hS (by omega) kMax)
        have hinter : vertexPathEdge r ℓ S hS kMax ∩ J'.biUnion (vertexPathEdge r ℓ S hS) =
            singleton vMin := by
          ext x
          simp only [mem_inter, mem_biUnion, mem_singleton]
          refine ⟨fun ⟨hx1, j, hj, hxj⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp (hj_lt j hj))) with hEq | hLt
            · have hmem : x ∈ vertexPathEdge r ℓ S hS j ∩ vertexPathEdge r ℓ S hS kMax :=
                mem_inter.mpr ⟨hxj, hx1⟩
              rw [vertexPathEdge_inter_succ hr hS hEq, mem_singleton] at hmem
              exact hmem
            · exact absurd
                (disjoint_left.mp (vertexPathEdge_disjoint_of_succ_lt hr hS hLt) hxj hx1) id
          · refine ⟨hx ▸ min'_mem _ _, kPrev, hkPrev_J', ?_⟩
            have hEq : kPrev.1 + 1 = kMax.1 := by simp [kPrev]; omega
            have hmem : x ∈ singleton vMin := mem_singleton.mpr hx
            rw [← vertexPathEdge_inter_succ hr hS hEq, mem_inter] at hmem
            exact hmem.1
        rw [hinter, card_singleton] at hcard_sum
        rw [Nat.succ_mul]
        dsimp only [J', kMax] at hadj_le hcard_sum ⊢
        omega
      · have hinter : vertexPathEdge r ℓ S hS kMax ∩ J'.biUnion (vertexPathEdge r ℓ S hS) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
          rcases mem_inter.mp hx with ⟨hx1, hx2⟩
          rcases mem_biUnion.mp hx2 with ⟨j, hj, hxj⟩
          have hne_succ : j.1 + 1 ≠ kMax.1 := fun hEq ↦ hprev ⟨by omega, by
            convert mem_of_mem_erase hj using 1; ext; dsimp; omega⟩
          have hlt : j.1 + 1 < kMax.1 := by have := Fin.lt_def.mp (hj_lt j hj); omega
          exact disjoint_left.mp (vertexPathEdge_disjoint_of_succ_lt hr hS hlt) hxj hx1
        rw [hinter, card_empty, add_zero] at hcard_sum
        rw [Nat.succ_mul]
        dsimp only [J', kMax] at hadj_le hcard_sum ⊢
        omega

/-- For `2 ≤ r` and any edge subcollection `I ⊆ pathEdgeSet r ℓ S`, the vertex union
`I.biUnion id` has cardinality `#I * r - pathAdjCount (pathEdgePreimage r ℓ S hS I)`. -/
theorem card_biUnion_id_eq_mul_sub (hr : 2 ≤ r) {S : Finset V} (hS : #S = ℓ * (r - 1) + 1)
    {I : Finset (Finset V)} (hI : I ⊆ pathEdgeSet r ℓ S) :
    #(I.biUnion id) = #I * r - pathAdjCount (pathEdgePreimage r ℓ S hS I) := by
  have hbi : I.biUnion id = (pathEdgePreimage r ℓ S hS I).biUnion (vertexPathEdge r ℓ S hS) := by
    ext x
    simp only [mem_biUnion, id_eq, mem_pathEdgePreimage_iff]
    refine ⟨fun ⟨e, he, hx⟩ ↦ ?_, fun ⟨k, hk, hx⟩ ↦ ⟨_, hk, hx⟩⟩
    rcases mem_image.mp ((pathEdgeSet_eq_image hr hS) ▸ hI he) with ⟨k, _, rfl⟩
    exact ⟨k, he, hx⟩
  rw [hbi, card_biUnion_vertexPathEdge hr hS, card_pathEdgePreimage hr hS hI]

end OverlapCombinatorics

/-! ### Run-counting and `n_{a, b}` bounds -/

section OverlapPairBound

/-- Family of subsets `J : Finset (Fin ℓ)` with `#J = a` and `pathAdjCount J = b`. -/
def pathSubsetFamily (ℓ a b : ℕ) : Finset (Finset (Fin ℓ)) :=
  (univ : Finset (Finset (Fin ℓ))).filter (fun J ↦ #J = a ∧ pathAdjCount J = b)

/-- Definitional unfolding of `pathSubsetFamily`. -/
lemma pathSubsetFamily_def (ℓ a b : ℕ) :
    pathSubsetFamily ℓ a b =
      (univ : Finset (Finset (Fin ℓ))).filter (fun J ↦ #J = a ∧ pathAdjCount J = b) := by rfl

private lemma choose_succ_add_choose (n k : ℕ) (hk : 1 ≤ k) :
    n.choose k + n.choose (k - 1) = (n + 1).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_comm, Nat.add_sub_cancel]
  exact (Nat.choose_succ_succ' n m).symm

private lemma pathAdjCount_singleton {ℓ : ℕ} (x : Fin ℓ) :
    pathAdjCount ({x} : Finset (Fin ℓ)) = 0 := by
  rw [pathAdjCount_def, card_eq_zero, filter_eq_empty_iff]
  intro k _ ⟨hk, hlt, hk1⟩
  have h1 : k = x := mem_singleton.mp hk
  have h2 : (⟨k.1 + 1, hlt⟩ : Fin ℓ) = x := mem_singleton.mp hk1
  have h := congrArg Fin.val (h1.trans h2.symm)
  dsimp at h; omega

private lemma pathAdjCount_map_castSucc {ℓ : ℕ} (J : Finset (Fin ℓ)) :
    pathAdjCount (J.map Fin.castSuccEmb) = pathAdjCount J := by
  rw [pathAdjCount_def, pathAdjCount_def, eq_comm]
  refine card_bij (fun k _ ↦ Fin.castSucc k) ?_ ?_ ?_
  · intro k hk
    rcases mem_filter.mp hk with ⟨_, hkJ, hlt, hk1⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨k, hkJ, rfl⟩, Nat.lt_succ_of_lt hlt,
      mem_map.mpr ⟨⟨k.1 + 1, hlt⟩, hk1, rfl⟩⟩
  · intro k₁ _ k₂ _ h; exact Fin.castSucc_injective ℓ h
  · intro k hk
    rcases mem_filter.mp hk with ⟨_, hkJ, hlt, hk1⟩
    rcases mem_map.mp hkJ with ⟨j, hj, rfl⟩
    rcases mem_map.mp hk1 with ⟨j1, hj1, hj1_eq⟩
    have hj1_val : j1.1 = j.1 + 1 := by simpa using congrArg Fin.val hj1_eq
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hj1_val ▸ j1.2, ?_⟩, rfl⟩
    convert hj1 using 1; exact Fin.ext hj1_val.symm

private lemma pathAdjCount_insert_last_map_castSucc {ℓ : ℕ} (J : Finset (Fin (ℓ + 1))) :
    pathAdjCount (insert (Fin.last (ℓ + 1)) (J.map Fin.castSuccEmb)) =
      if Fin.last ℓ ∈ J then pathAdjCount J + 1 else pathAdjCount J := by
  let J' := insert (Fin.last (ℓ + 1)) (J.map Fin.castSuccEmb)
  let pJ : Fin (ℓ + 2) → Prop := fun k ↦ k ∈ J' ∧ ∃ h : k.1 + 1 < ℓ + 2, ⟨k.1 + 1, h⟩ ∈ J'
  let p0 : Fin (ℓ + 2) → Prop := fun k ↦
    k ∈ J.map Fin.castSuccEmb ∧ ∃ h : k.1 + 1 < ℓ + 2, ⟨k.1 + 1, h⟩ ∈ J.map Fin.castSuccEmb
  have hsub : ∀ k : Fin (ℓ + 2), k ≠ Fin.castSucc (Fin.last ℓ) → (pJ k ↔ p0 k) := fun k hk ↦ by
    refine ⟨fun ⟨hkJ', hlt, hk1⟩ ↦ ?_, fun ⟨hkJ, hlt, hk1⟩ ↦
      ⟨mem_insert_of_mem hkJ, hlt, mem_insert_of_mem hk1⟩⟩
    have hk_ne : k ≠ Fin.last (ℓ + 1) := fun h ↦ by
      have : k.1 = ℓ + 1 := by simpa using congrArg Fin.val h
      omega
    have hk1_ne : (⟨k.1 + 1, hlt⟩ : Fin (ℓ + 2)) ≠ Fin.last (ℓ + 1) := fun h ↦ hk (Fin.ext (by
      have : k.1 + 1 = ℓ + 1 := by simpa using congrArg Fin.val h
      simp; omega))
    exact ⟨(mem_insert.mp hkJ').resolve_left hk_ne, hlt, (mem_insert.mp hk1).resolve_left hk1_ne⟩
  have hnot : Fin.castSucc (Fin.last ℓ) ∉ (univ : Finset (Fin (ℓ + 2))).filter p0 := by
    simp only [mem_filter, mem_univ, true_and, p0, not_and]
    rintro _ ⟨_, hk1⟩
    rcases mem_map.mp hk1 with ⟨j, _, hj⟩
    have : j.1 = ℓ + 1 := by simpa using congrArg Fin.val hj
    omega
  rw [pathAdjCount_def, ← pathAdjCount_map_castSucc J, pathAdjCount_def]
  split_ifs with hlast
  · have hfilt : (univ : Finset (Fin (ℓ + 2))).filter pJ =
        insert (Fin.castSucc (Fin.last ℓ)) ((univ : Finset (Fin (ℓ + 2))).filter p0) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hk : k = Fin.castSucc (Fin.last ℓ)
      · subst hk; simp only [true_or, iff_true]
        refine ⟨mem_insert_of_mem (mem_map.mpr ⟨Fin.last ℓ, hlast, rfl⟩), by simp, ?_⟩
        convert mem_insert_self (Fin.last (ℓ + 1)) (J.map Fin.castSuccEmb) using 1; ext; simp
      · simp only [hk, false_or]; exact hsub k hk
    rw [hfilt, card_insert_of_notMem hnot]
  · have hfilt : (univ : Finset (Fin (ℓ + 2))).filter pJ =
        (univ : Finset (Fin (ℓ + 2))).filter p0 := by
      ext k; simp only [mem_filter, mem_univ, true_and]
      by_cases hk : k = Fin.castSucc (Fin.last ℓ)
      · subst hk; simp only [pJ, p0]
        refine ⟨fun ⟨hkJ', _⟩ ↦ ?_, fun ⟨hkJ, _⟩ ↦ ?_⟩
        · have hk_ne := Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last ℓ))
          rcases mem_map.mp ((mem_insert.mp hkJ').resolve_left hk_ne) with ⟨j, hj, hj_eq⟩
          exact absurd (Fin.castSucc_injective _ hj_eq ▸ hj) hlast
        · rcases mem_map.mp hkJ with ⟨j, hj, hj_eq⟩
          exact absurd (Fin.castSucc_injective _ hj_eq ▸ hj) hlast
      · exact hsub k hk
    rw [hfilt]

private lemma map_preimage_castSucc_of_notMem {ℓ : ℕ} {J : Finset (Fin (ℓ + 1))}
    (hnot : Fin.last ℓ ∉ J) :
    (J.preimage Fin.castSucc (Fin.castSucc_injective _).injOn).map Fin.castSuccEmb = J := by
  ext k; simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
  refine ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hk ↦ ?_⟩
  have hne : k ≠ Fin.last ℓ := fun h ↦ hnot (h ▸ hk)
  have hk_lt : k.1 < ℓ := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hne (Fin.ext h))
  exact ⟨⟨k.1, hk_lt⟩, by simpa using hk, rfl⟩

private lemma insert_last_map_preimage_of_mem {ℓ : ℕ} {J : Finset (Fin (ℓ + 1))}
    (hmem : Fin.last ℓ ∈ J) :
    insert (Fin.last ℓ) (((J.erase (Fin.last ℓ)).preimage Fin.castSucc
      (Fin.castSucc_injective _).injOn).map Fin.castSuccEmb) = J := by
  ext k; simp only [mem_insert, mem_map, mem_preimage, mem_erase, Fin.castSuccEmb_apply]
  refine ⟨fun h ↦ h.elim (fun he ↦ he ▸ hmem) (fun ⟨_, ⟨_, hj⟩, he⟩ ↦ he ▸ hj), fun hk ↦ ?_⟩
  by_cases hk_last : k = Fin.last ℓ
  · exact Or.inl hk_last
  · have hk_lt : k.1 < ℓ := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hk_last (Fin.ext h))
    exact Or.inr ⟨⟨k.1, hk_lt⟩, ⟨hk_last, by simpa using hk⟩, rfl⟩

private def countOmitLast (ℓ a c : ℕ) : ℕ :=
  #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
    (fun J ↦ #J = a ∧ a - pathAdjCount J = c ∧ Fin.last ℓ ∉ J))

private def countMemLast (ℓ a c : ℕ) : ℕ :=
  #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
    (fun J ↦ #J = a ∧ a - pathAdjCount J = c ∧ Fin.last ℓ ∈ J))

private lemma card_filter_eq_countOmitLast_add_countMemLast (ℓ a c : ℕ) :
    #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
        (fun J ↦ #J = a ∧ a - pathAdjCount J = c)) =
      countOmitLast ℓ a c + countMemLast ℓ a c := by
  rw [countOmitLast, countMemLast,
    ← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2.2 h2.2.2)]
  congr 1; ext J; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto

private lemma countMemLast_one (ℓ c : ℕ) (hc1 : 1 ≤ c) :
    countMemLast ℓ 1 c = if c = 1 then 1 else 0 := by
  rw [countMemLast]
  split_ifs with hc
  · subst hc
    have hset : (univ : Finset (Finset (Fin (ℓ + 1)))).filter
        (fun J ↦ #J = 1 ∧ 1 - pathAdjCount J = 1 ∧ Fin.last ℓ ∈ J) =
        {({Fin.last ℓ} : Finset (Fin (ℓ + 1)))} := by
      ext J; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨hJ1, _, hmem⟩ ↦
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by simp [hJ1])).symm, ?_⟩
      rintro rfl
      exact ⟨by simp, by rw [pathAdjCount_singleton], mem_singleton_self _⟩
    rw [hset, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro J _ ⟨hJ1, hc_eq, _⟩
    have := pathAdjCount_le_pred (card_pos.mp (by omega : 0 < #J))
    omega

private lemma countOmitLast_succ (ℓ a c : ℕ) :
    countOmitLast (ℓ + 1) a c =
      #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
        (fun J' ↦ #J' = a ∧ a - pathAdjCount J' = c)) := by
  rw [countOmitLast]
  refine card_bij (fun J _ ↦ J.preimage Fin.castSucc (Fin.castSucc_injective _).injOn) ?_ ?_ ?_
  · intro J hJ
    rcases mem_filter.mp hJ with ⟨_, hJa, hJc, hnot⟩
    have himg := map_preimage_castSucc_of_notMem hnot
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · conv_rhs => rw [← hJa, ← himg, card_map]
    · conv_rhs => rw [← hJc, ← himg, pathAdjCount_map_castSucc]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [← map_preimage_castSucc_of_notMem (mem_filter.mp hJ₁).2.2.2,
      ← map_preimage_castSucc_of_notMem (mem_filter.mp hJ₂).2.2.2, heq]
  · intro J' hJ'
    rcases mem_filter.mp hJ' with ⟨_, hJ'a, hJ'c⟩
    refine ⟨J'.map Fin.castSuccEmb, mem_filter.mpr ⟨mem_univ _, by simp [hJ'a],
      by simp [pathAdjCount_map_castSucc, hJ'c], ?_⟩, ?_⟩
    · simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ h; exact absurd (congrArg Fin.val h) (by simp; omega)
    · ext j; simp

private lemma countMemLast_succ (ℓ a c : ℕ) (ha2 : 2 ≤ a) :
    countMemLast (ℓ + 1) a c =
      #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
        (fun J' ↦ #J' = a - 1 ∧
          a - (if Fin.last ℓ ∈ J' then pathAdjCount J' + 1 else pathAdjCount J') = c)) := by
  rw [countMemLast]
  refine card_bij (fun J _ ↦ (J.erase (Fin.last (ℓ + 1))).preimage
      Fin.castSucc (Fin.castSucc_injective _).injOn) ?_ ?_ ?_
  · intro J hJ
    rcases mem_filter.mp hJ with ⟨_, hJa, hJc, hmem⟩
    have himg := insert_last_map_preimage_of_mem hmem
    have hnot : Fin.last (ℓ + 1) ∉ (((J.erase (Fin.last (ℓ + 1))).preimage Fin.castSucc
        (Fin.castSucc_injective _).injOn).map Fin.castSuccEmb) := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ h; exact absurd (congrArg Fin.val h) (by simp; omega)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · have hcard := congrArg Finset.card himg
      rw [card_insert_of_notMem hnot, card_map, hJa] at hcard; omega
    · conv_rhs => rw [← hJc]
      congr 1
      conv_rhs => rw [← himg, pathAdjCount_insert_last_map_castSucc]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [← insert_last_map_preimage_of_mem (mem_filter.mp hJ₁).2.2.2,
      ← insert_last_map_preimage_of_mem (mem_filter.mp hJ₂).2.2.2, heq]
  · intro J' hJ'
    rcases mem_filter.mp hJ' with ⟨_, hJ'a, hJ'c⟩
    have hnot : Fin.last (ℓ + 1) ∉ J'.map Fin.castSuccEmb := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ h; exact absurd (congrArg Fin.val h) (by simp; omega)
    refine ⟨insert (Fin.last (ℓ + 1)) (J'.map Fin.castSuccEmb),
      mem_filter.mpr ⟨mem_univ _, by simp [card_insert_of_notMem hnot, hJ'a]; omega,
        by rw [← hJ'c, pathAdjCount_insert_last_map_castSucc], mem_insert_self _ _⟩, ?_⟩
    ext j
    simp only [mem_preimage, mem_erase, mem_insert, mem_map, Fin.castSuccEmb_apply]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ absurd h' (Fin.ne_of_lt (Fin.castSucc_lt_last _)))
        (fun ⟨k, hk, he⟩ ↦ (Fin.castSucc_injective _ he) ▸ hk),
      fun hj ↦ ⟨Fin.ne_of_lt (Fin.castSucc_lt_last _), Or.inr ⟨j, hj, rfl⟩⟩⟩

private lemma countOmitLast_and_countMemLast_eq (ℓ : ℕ) :
    ∀ a c, 1 ≤ a → a ≤ ℓ + 1 → 1 ≤ c →
      countOmitLast ℓ a c = (a - 1).choose (c - 1) * (ℓ + 1 - a).choose c ∧
      countMemLast ℓ a c = (a - 1).choose (c - 1) * (ℓ + 1 - a).choose (c - 1) := by
  induction ℓ with
  | zero =>
    intro a c ha1 haℓ hc1
    have ha : a = 1 := by omega
    rcases ha with rfl
    refine ⟨?_, ?_⟩
    · have h0 : countOmitLast 0 1 c = 0 := by
        rw [countOmitLast, card_eq_zero, filter_eq_empty_iff]
        intro J _ ⟨hJ1, _, hnot⟩
        have hJ_empty : J = ∅ := eq_empty_of_forall_notMem fun x hx ↦
          hnot ((Fin.ext (by omega) : x = Fin.last 0) ▸ hx)
        simp [hJ_empty] at hJ1
      rw [h0]; simp [Nat.choose_eq_zero_of_lt (by omega : 0 < c)]
    · rw [countMemLast_one 0 c hc1]
      split_ifs with hc
      · subst hc; simp
      · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < c - 1)]
  | succ ℓ ih =>
    intro a c ha1 haℓ hc1
    have h_omit : countOmitLast (ℓ + 1) a c =
        (a - 1).choose (c - 1) * (ℓ + 2 - a).choose c := by
      rw [countOmitLast_succ]
      by_cases ha_top : a = ℓ + 2
      · have h0 : #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
            (fun J' ↦ #J' = a ∧ a - pathAdjCount J' = c)) = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro J' _ ⟨hJ'a, _⟩
          have : #J' ≤ ℓ + 1 := by simpa using card_le_univ J'
          omega
        rw [h0, ha_top, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < c), mul_zero]
      · have ih_a := ih a c ha1 (by omega) hc1
        rw [card_filter_eq_countOmitLast_add_countMemLast, ih_a.1, ih_a.2, ← mul_add,
          show ℓ + 2 - a = (ℓ + 1 - a) + 1 by omega, choose_succ_add_choose (ℓ + 1 - a) c hc1]
    have h_mem : countMemLast (ℓ + 1) a c =
        (a - 1).choose (c - 1) * (ℓ + 2 - a).choose (c - 1) := by
      by_cases ha1_eq : a = 1
      · rcases ha1_eq with rfl
        rw [countMemLast_one (ℓ + 1) c hc1]
        split_ifs with hc
        · subst hc; simp
        · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < c - 1)]
      · have ha2 : 2 ≤ a := by omega
        have ha'_le : a - 1 ≤ ℓ + 1 := by omega
        rw [countMemLast_succ ℓ a c ha2]
        by_cases hc1_eq : c = 1
        · rcases hc1_eq with rfl
          have hpart : #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
              (fun J' ↦ #J' = a - 1 ∧
                a - (if Fin.last ℓ ∈ J' then pathAdjCount J' + 1 else pathAdjCount J') = 1)) =
              countMemLast ℓ (a - 1) 1 := by
            rw [countMemLast]; congr 1; ext J'
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨fun ⟨hJ'a, hif⟩ ↦ ?_, fun ⟨hJ'a, hsub, hmem⟩ ↦ ?_⟩
            · by_cases hmem : Fin.last ℓ ∈ J'
              · simp only [hmem, ↓reduceIte] at hif; exact ⟨hJ'a, by omega, hmem⟩
              · simp only [hmem, ↓reduceIte] at hif
                have := pathAdjCount_le_pred (card_pos.mp (by omega : 0 < #J'))
                omega
            · simp only [hmem, ↓reduceIte]; exact ⟨hJ'a, by omega⟩
          have ih_1 := ih (a - 1) 1 (by omega) ha'_le le_rfl
          rw [hpart, ih_1.2]; simp [show ℓ + 1 - (a - 1) = ℓ + 2 - a by omega]
        · have hpart : #((univ : Finset (Finset (Fin (ℓ + 1)))).filter
              (fun J' ↦ #J' = a - 1 ∧
                a - (if Fin.last ℓ ∈ J' then pathAdjCount J' + 1 else pathAdjCount J') = c)) =
              countOmitLast ℓ (a - 1) (c - 1) + countMemLast ℓ (a - 1) c := by
            rw [countOmitLast, countMemLast, ← card_union_of_disjoint
              (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2.2 h2.2.2)]
            congr 1; ext J'; simp only [mem_filter, mem_univ, true_and, mem_union]
            refine ⟨fun ⟨hJ'a, hif⟩ ↦ ?_, fun h ↦ ?_⟩
            · have := pathAdjCount_le_pred (card_pos.mp (by omega : 0 < #J'))
              by_cases hmem : Fin.last ℓ ∈ J'
              · simp only [hmem, ↓reduceIte] at hif; exact Or.inr ⟨hJ'a, by omega, hmem⟩
              · simp only [hmem, ↓reduceIte] at hif; exact Or.inl ⟨hJ'a, by omega, hmem⟩
            · rcases h with ⟨hJ'a, _, hnot⟩ | ⟨hJ'a, _, hmem⟩
              · have := pathAdjCount_le_pred (card_pos.mp (by omega : 0 < #J'))
                simp only [hnot, ↓reduceIte]; exact ⟨hJ'a, by omega⟩
              · simp only [hmem, ↓reduceIte]; exact ⟨hJ'a, by omega⟩
          have ih_o := ih (a - 1) (c - 1) (by omega) ha'_le (by omega)
          have ih_m := ih (a - 1) c (by omega) ha'_le hc1
          rw [hpart, ih_o.1, ih_m.2, show ℓ + 1 - (a - 1) = ℓ + 2 - a by omega,
            show a - 1 - 1 = a - 2 by omega, ← add_mul]
          congr 1
          rw [add_comm ((a - 2).choose (c - 1 - 1)),
            choose_succ_add_choose (a - 2) (c - 1) (by omega), show a - 2 + 1 = a - 1 by omega]
    exact ⟨h_omit, h_mem⟩

/-- Exact stars-and-bars formula for `#(pathSubsetFamily ℓ a b)` when `1 ≤ a ≤ ℓ` and `b < a`. -/
theorem card_pathSubsetFamily_eq {ℓ a b : ℕ} (ha1 : 1 ≤ a) (haℓ : a ≤ ℓ) (hb : b < a) :
    #(pathSubsetFamily ℓ a b) = (a - 1).choose (a - b - 1) * (ℓ - a + 1).choose (a - b) := by
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' (ha1.trans haℓ)
  set c := a - b
  have hc1 : 1 ≤ c := by omega
  have hpart : #(pathSubsetFamily (ℓ' + 1) a b) =
      countOmitLast ℓ' a c + countMemLast ℓ' a c := by
    rw [← card_filter_eq_countOmitLast_add_countMemLast, pathSubsetFamily_def]
    congr 1; ext J; simp only [mem_filter, mem_univ, true_and]
    have := pathAdjCount_le_card J
    exact ⟨fun ⟨hJa, hJb⟩ ↦ ⟨hJa, by omega⟩, fun ⟨hJa, hJc⟩ ↦ ⟨hJa, by omega⟩⟩
  have hpair := countOmitLast_and_countMemLast_eq ℓ' a c ha1 haℓ hc1
  rw [hpart, hpair.1, hpair.2, ← mul_add, show ℓ' + 1 - a + 1 = (ℓ' + 1 - a) + 1 by omega,
    choose_succ_add_choose (ℓ' + 1 - a) c hc1]

/-- Exponential upper bound `#(pathSubsetFamily ℓ a b) ≤ 2 ^ a * ℓ ^ (a - b)`. -/
theorem card_pathSubsetFamily_le {ℓ a b : ℕ} (ha1 : 1 ≤ a) (haℓ : a ≤ ℓ) (hb : b < a) :
    #(pathSubsetFamily ℓ a b) ≤ 2 ^ a * ℓ ^ (a - b) := by
  rw [card_pathSubsetFamily_eq ha1 haℓ hb]
  refine Nat.mul_le_mul ?_ ?_
  · calc (a - 1).choose (a - b - 1)
        ≤ ∑ i ∈ range (a - 1 + 1), (a - 1).choose i :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ (a - 1) := Nat.sum_range_choose (a - 1)
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc (ℓ - a + 1).choose (a - b)
        ≤ (ℓ - a + 1) ^ (a - b) := Nat.choose_le_pow _ _
      _ ≤ ℓ ^ (a - b) := Nat.pow_le_pow_left (by omega) _

/-- Number of ordered vertex-set pairs `(S, S')` of size `s = ℓ * (r - 1) + 1` in `Fin n`
whose induced ordered loose paths intersect in `a` edges with `b` adjacent pairs in `S`. -/
def overlapPairCount (r ℓ n a b : ℕ) : ℕ :=
  #(((univ : Finset (Fin n)).powersetCard (ℓ * (r - 1) + 1) ×ˢ
    (univ : Finset (Fin n)).powersetCard (ℓ * (r - 1) + 1)).filter
      (fun p ↦ #(pathEdgeSet r ℓ p.1 ∩ pathEdgeSet r ℓ p.2) = a ∧
        if hS : #p.1 = ℓ * (r - 1) + 1 then
          pathAdjCount (pathEdgePreimage r ℓ p.1 hS
            (pathEdgeSet r ℓ p.1 ∩ pathEdgeSet r ℓ p.2)) = b
        else False))

/-- Definitional unfolding of `overlapPairCount`. -/
lemma overlapPairCount_def (r ℓ n a b : ℕ) :
    overlapPairCount r ℓ n a b =
      #(((univ : Finset (Fin n)).powersetCard (ℓ * (r - 1) + 1) ×ˢ
        (univ : Finset (Fin n)).powersetCard (ℓ * (r - 1) + 1)).filter
          (fun p ↦ #(pathEdgeSet r ℓ p.1 ∩ pathEdgeSet r ℓ p.2) = a ∧
            if hS : #p.1 = ℓ * (r - 1) + 1 then
              pathAdjCount (pathEdgePreimage r ℓ p.1 hS
                (pathEdgeSet r ℓ p.1 ∩ pathEdgeSet r ℓ p.2)) = b
            else False)) := by rfl

private lemma descFactorial_mul_pow_le {n s k : ℕ} (hks : k ≤ s) (hsn : s ≤ n) :
    s.descFactorial k * n ^ k ≤ s ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le_s : k ≤ s := Nat.le_of_succ_le hks
    have hk_le_n : k ≤ n := hk_le_s.trans hsn
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hfac : (s - k) * n ≤ s * (n - k) := by
      zify [hk_le_s, hk_le_n]
      nlinarith [show (s : ℤ) ≤ n from Int.ofNat_le.mpr hsn]
    calc (s - k) * s.descFactorial k * (n ^ k * n)
        = ((s - k) * n) * (s.descFactorial k * n ^ k) := by ring
      _ ≤ (s * (n - k)) * (s ^ k * n.descFactorial k) := Nat.mul_le_mul hfac (ih hk_le_s)
      _ = s ^ k * s * ((n - k) * n.descFactorial k) := by ring

private lemma choose_sub_mul_pow_le {n s k : ℕ} (hks : k ≤ s) (hsn : s ≤ n) :
    (n - k).choose (s - k) * n ^ k ≤ n.choose s * s ^ k := by
  have hdesc_le := descFactorial_mul_pow_le hks hsn
  have hchoose := Nat.choose_mul hks (n := n)
  have hfac_eq : n.choose s * s.descFactorial k = n.descFactorial k * (n - k).choose (s - k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc n.choose s * (Nat.factorial k * s.choose k)
        = (n.choose s * s.choose k) * Nat.factorial k := by ring
      _ = (n.choose k * (n - k).choose (s - k)) * Nat.factorial k := by rw [hchoose]
      _ = Nat.factorial k * n.choose k * (n - k).choose (s - k) := by ring
  have hpos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (hks.trans hsn)
  have hmul : (n - k).choose (s - k) * n ^ k * n.descFactorial k ≤
      n.choose s * s ^ k * n.descFactorial k := by
    calc (n - k).choose (s - k) * n ^ k * n.descFactorial k
        = (n.descFactorial k * (n - k).choose (s - k)) * n ^ k := by ring
      _ = n.choose s * (s.descFactorial k * n ^ k) := by rw [← hfac_eq]; ring
      _ ≤ n.choose s * (s ^ k * n.descFactorial k) := Nat.mul_le_mul_left _ hdesc_le
      _ = n.choose s * s ^ k * n.descFactorial k := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Binomial ratio bound `(n - k).choose (s - k) ≤ n.choose s * (s / (n - s)) ^ k` for
`k ≤ s < n`. -/
lemma choose_sub_le_choose_mul_pow {n s k : ℕ} (hks : k ≤ s) (hsn : s < n) :
    ((n - k).choose (s - k) : ℝ) ≤ (n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hsn)
  have hnat : ((n - k).choose (s - k) : ℝ) * (n : ℝ) ^ k ≤ (n.choose s : ℝ) * (s : ℝ) ^ k := by
    exact_mod_cast choose_sub_mul_pow_le hks hsn.le
  have hdiv : ((n - k).choose (s - k) : ℝ) ≤ (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ k := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn_pos k)]
    exact hnat
  refine hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k)
    (Nat.cast_nonneg _))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg s) hns_pos (by linarith)

private lemma card_powersetCard_superset {n s : ℕ} {U : Finset (Fin n)} (hUs : #U ≤ s) :
    #(((univ : Finset (Fin n)).powersetCard s).filter (U ⊆ ·)) = (n - #U).choose (s - #U) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard s).filter (U ⊆ ·)) =
      #((univ \ U).powersetCard (s - #U)) := by
    refine card_bij (fun S' _ ↦ S' \ U) ?_ ?_ ?_
    · intro S' hS'
      rcases mem_filter.mp hS' with ⟨hS'_mem, hUS'⟩
      refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩, ?_⟩
      rw [card_sdiff_of_subset hUS', (mem_powersetCard.mp hS'_mem).2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← sdiff_union_of_subset (mem_filter.mp hS₁).2,
        ← sdiff_union_of_subset (mem_filter.mp hS₂).2, heq]
    · intro T hT
      have hdisj : Disjoint T U := (subset_sdiff.mp (mem_powersetCard.mp hT).1).2
      refine ⟨T ∪ U, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩,
        union_sdiff_cancel_right hdisj⟩
      rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hT).2, Nat.sub_add_cancel hUs]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]

/-- Combinatorial upper bound on `overlapPairCount r ℓ n a b` (`arXiv:2504.12196` Section 5,
L664–670). -/
theorem overlapPairCount_le_real {r ℓ n a b : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ)
    (ha1 : 1 ≤ a) (haℓ : a ≤ ℓ) (hb : b < a) (hn : ℓ * (r - 1) + 1 < n) :
    let s := ℓ * (r - 1) + 1
    (overlapPairCount r ℓ n a b : ℝ) ≤
      (n.choose s : ℝ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ (a - b) *
        ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (a * r - b) := by
  intro s
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
  by_cases hzero : overlapPairCount r ℓ n a b = 0
  · rw [hzero, Nat.cast_zero]; positivity
  let cond : Finset (Fin n) → Finset (Fin n) → Prop := fun S S' ↦
    #(pathEdgeSet r ℓ S ∩ pathEdgeSet r ℓ S') = a ∧
      if hS : #S = s then
        pathAdjCount (pathEdgePreimage r ℓ S hS (pathEdgeSet r ℓ S ∩ pathEdgeSet r ℓ S')) = b
      else False
  let T := (univ : Finset (Fin n)).powersetCard s
  have hov_eq : overlapPairCount r ℓ n a b = #((T ×ˢ T).filter (fun p ↦ cond p.1 p.2)) := rfl
  have harb_le_s : a * r - b ≤ s := by
    have hne : ((T ×ˢ T).filter (fun p ↦ cond p.1 p.2)).Nonempty :=
      card_pos.mp (hov_eq ▸ Nat.pos_of_ne_zero hzero)
    rcases hne with ⟨⟨S, S'⟩, hp⟩
    rcases mem_filter.mp hp with ⟨hp_mem, ha_eq, hif⟩
    have hS : #S = s := (mem_powersetCard.mp (mem_product.mp hp_mem).1).2
    simp only [hS, ↓reduceDIte] at hif
    have hI_sub : pathEdgeSet r ℓ S ∩ pathEdgeSet r ℓ S' ⊆ pathEdgeSet r ℓ S := inter_subset_left
    have hcard_union := card_biUnion_id_eq_mul_sub hr hS hI_sub
    rw [ha_eq, hif] at hcard_union
    rw [← hcard_union, ← hS]
    exact card_le_card (biUnion_subset.mpr fun _ he ↦ subset_of_mem_pathEdgeSet (hI_sub he))
  have hcount_nat : overlapPairCount r ℓ n a b ≤
      n.choose s * #(pathSubsetFamily ℓ a b) * (n - (a * r - b)).choose (s - (a * r - b)) := by
    rw [hov_eq]
    have hle_sum : #((T ×ˢ T).filter (fun p ↦ cond p.1 p.2)) ≤
        ∑ S ∈ T, #(T.filter (cond S)) := by
      have hsub : (T ×ˢ T).filter (fun p ↦ cond p.1 p.2) ⊆
          T.biUnion (fun S ↦ (T.filter (cond S)).map
            ⟨fun S' ↦ (S, S'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := by
        intro ⟨S, S'⟩ hp
        rcases mem_filter.mp hp with ⟨hp_mem, hcond⟩
        rcases mem_product.mp hp_mem with ⟨hS_mem, hS'_mem⟩
        exact mem_biUnion.mpr ⟨S, hS_mem, mem_map.mpr ⟨S', mem_filter.mpr ⟨hS'_mem, hcond⟩, rfl⟩⟩
      refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
      exact sum_le_sum fun S _ ↦ by rw [card_map]
    refine hle_sum.trans ?_
    have hrow : ∀ S ∈ T, #(T.filter (cond S)) ≤
        #(pathSubsetFamily ℓ a b) * (n - (a * r - b)).choose (s - (a * r - b)) := by
      intro S hS_mem
      have hS : #S = s := (mem_powersetCard.mp hS_mem).2
      have hsub_row : T.filter (cond S) ⊆
          (pathSubsetFamily ℓ a b).biUnion
            (fun J ↦ T.filter (J.biUnion (vertexPathEdge r ℓ S hS) ⊆ ·)) := by
        intro S' hS'
        rcases mem_filter.mp hS' with ⟨hS'_mem, ha_eq, hif⟩
        simp only [hS, ↓reduceDIte] at hif
        let J := pathEdgePreimage r ℓ S hS (pathEdgeSet r ℓ S ∩ pathEdgeSet r ℓ S')
        have hJ_card : #J = a := (card_pathEdgePreimage hr hS inter_subset_left).trans ha_eq
        have hU_sub : J.biUnion (vertexPathEdge r ℓ S hS) ⊆ S' := biUnion_subset.mpr fun k hk ↦
          subset_of_mem_pathEdgeSet (inter_subset_right ((mem_pathEdgePreimage_iff hS).mp hk))
        exact mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨mem_univ _, hJ_card, hif⟩,
          mem_filter.mpr ⟨hS'_mem, hU_sub⟩⟩
      refine (card_le_card hsub_row).trans ((card_biUnion_le).trans ?_)
      have hterm : ∀ J ∈ pathSubsetFamily ℓ a b,
          #(T.filter (J.biUnion (vertexPathEdge r ℓ S hS) ⊆ ·)) =
            (n - (a * r - b)).choose (s - (a * r - b)) := by
        intro J hJ
        rcases mem_filter.mp hJ with ⟨_, hJa, hJb⟩
        have hU_card : #(J.biUnion (vertexPathEdge r ℓ S hS)) = a * r - b := by
          rw [card_biUnion_vertexPathEdge hr hS J, hJa, hJb]
        rw [card_powersetCard_superset (hU_card ▸ harb_le_s), hU_card]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    calc ∑ S ∈ T, #(T.filter (cond S))
        ≤ ∑ _S ∈ T, #(pathSubsetFamily ℓ a b) * (n - (a * r - b)).choose (s - (a * r - b)) :=
          sum_le_sum hrow
      _ = n.choose s * #(pathSubsetFamily ℓ a b) * (n - (a * r - b)).choose (s - (a * r - b)) := by
          rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, mul_assoc]
  have h1 : ((overlapPairCount r ℓ n a b : ℕ) : ℝ) ≤
      (n.choose s : ℝ) * (#(pathSubsetFamily ℓ a b) : ℝ) *
        ((n - (a * r - b)).choose (s - (a * r - b)) : ℝ) := by exact_mod_cast hcount_nat
  have h2 : (#(pathSubsetFamily ℓ a b) : ℝ) ≤ (2 : ℝ) ^ a * (ℓ : ℝ) ^ (a - b) := by
    exact_mod_cast card_pathSubsetFamily_le ha1 haℓ hb
  calc (overlapPairCount r ℓ n a b : ℝ)
      ≤ (n.choose s : ℝ) * (#(pathSubsetFamily ℓ a b) : ℝ) *
          ((n - (a * r - b)).choose (s - (a * r - b)) : ℝ) := h1
    _ ≤ (n.choose s : ℝ) * ((2 : ℝ) ^ a * (ℓ : ℝ) ^ (a - b)) *
          ((n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (a * r - b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
          (choose_sub_le_choose_mul_pow harb_le_s hn) (Nat.cast_nonneg _) (by positivity)
    _ = (n.choose s : ℝ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ (a - b) *
          ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (a * r - b) := by ring

end OverlapPairBound

/-! ### Reusable second-moment variance bound -/

section SecondMomentInequality

open scoped unitInterval

private lemma measurableSet_edgeConfig {r : ℕ} {V : Type*} [Finite V]
    (S : Set (EdgeConfig r V)) : MeasurableSet S := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (EdgeConfig r V)) = ⊤ from
    measurableSpace_pi_bool_eq_top]
  trivial

/-- Overlap decomposition upper bound for the variance of `orderedLoosePathCount`
(`arXiv:2504.12196` Section 5, L672–676). -/
theorem variance_orderedLoosePathCount_le_sum_overlapPairCount {r ℓ n : ℕ}
    (hr : 2 ≤ r) (p : I) :
    ProbabilityTheory.variance
        (fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ))
        (hypergraphMeasure r (Fin n) p) ≤
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.range a,
        (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a) := by
  classical
  let s := ℓ * (r - 1) + 1
  let P := hypergraphMeasure r (Fin n) p
  let X : EdgeConfig r (Fin n) → ℝ := fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)
  let T : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard s
  let A : Finset (Fin n) → Set (EdgeConfig r (Fin n)) :=
    fun S ↦ {ω | IsVertexOrderedLoosePath (fromEdgeConfig ω) ℓ S}
  have hX_eq : ∀ ω, X ω = ∑ S ∈ T, (A S).indicator (1 : EdgeConfig r (Fin n) → ℝ) ω := fun ω ↦ by
    simp only [X, orderedLoosePathCount_def, card_eq_sum_ones, sum_filter]
    push_cast
    exact sum_congr rfl fun S _ ↦ by simp [A, Set.indicator_apply]
  have hX_Lp : MemLp X 2 P := by
    have hfun : X = fun ω ↦ ∑ S ∈ T, (A S).indicator (1 : EdgeConfig r (Fin n) → ℝ) ω :=
      funext hX_eq
    rw [hfun]
    exact memLp_finsetSum T fun S _ ↦
      (memLp_const (μ := P) (p := 2) (1 : ℝ)).indicator
        (measurableSet_edgeConfig _).nullMeasurableSet
  have h_inter_prob : ∀ S ∈ T, ∀ S' ∈ T,
      P.real (A S ∩ A S') = (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ S ∩ pathEdgeSet r ℓ S')) := by
    intro S hS_mem S' hS'_mem
    have hS : #S = s := (mem_powersetCard.mp hS_mem).2
    have hS' : #S' = s := (mem_powersetCard.mp hS'_mem).2
    have hset : A S ∩ A S' =
        {ω : EdgeConfig r (Fin n) | pathEdgeSet r ℓ S ∪ pathEdgeSet r ℓ S' ⊆
          (fromEdgeConfig ω).edges} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, isVertexOrderedLoosePath_iff, hS, hS',
        Finset.subset_iff, Finset.mem_union, mem_pathEdgeSet_iff]
      exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ _ h ↦ h.elim (h1 _) (h2 _),
        fun h ↦ ⟨⟨rfl, fun _ he ↦ h (.inl he)⟩, ⟨rfl, fun _ he ↦ h (.inr he)⟩⟩⟩
    rw [hset, hypergraphMeasure_real_edges_subset p (fun _ he ↦
      (mem_union.mp he).elim card_mem_pathEdgeSet card_mem_pathEdgeSet)]
    have hcard := card_union_add_card_inter (pathEdgeSet r ℓ S) (pathEdgeSet r ℓ S')
    rw [card_pathEdgeSet hS hr, card_pathEdgeSet hS' hr] at hcard
    congr 1; omega
  have hX2_eq : ∫ ω, X ω ^ 2 ∂P =
      ∑ q ∈ T ×ˢ T, (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) := by
    have hsq : ∀ ω, X ω ^ 2 =
        ∑ q ∈ T ×ˢ T, (A q.1 ∩ A q.2).indicator (1 : EdgeConfig r (Fin n) → ℝ) ω := fun ω ↦ by
      rw [hX_eq ω, sq, sum_mul_sum, ← sum_product']
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases h1 : ω ∈ A q.1 <;> by_cases h2 : ω ∈ A q.2 <;> simp [h1, h2]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [integral_indicator_one (measurableSet_edgeConfig _)]
    exact h_inter_prob q.1 (mem_product.mp hq).1 q.2 (mem_product.mp hq).2
  let F : ℕ → ℕ → Finset (Finset (Fin n) × Finset (Fin n)) := fun a b ↦
    (T ×ˢ T).filter (fun q ↦ #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2) = a ∧
      if hS : #q.1 = s then
        pathAdjCount (pathEdgePreimage r ℓ q.1 hS (pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) = b
      else False)
  have hF_card : ∀ a b, #(F a b) = overlapPairCount r ℓ n a b := fun a b ↦ by
    rw [overlapPairCount_def]
  let Z := (T ×ˢ T).filter (fun q ↦ #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2) = 0)
  let NZ := (T ×ˢ T).filter (fun q ↦ #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2) ≠ 0)
  have hpart : T ×ˢ T = Z ∪ NZ := by
    ext q; simp only [Z, NZ, mem_union, mem_filter]; tauto
  have hdisj : Disjoint Z NZ := disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0
  have hZ_le : ∑ q ∈ Z, (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) ≤
      (∫ ω, X ω ∂P) ^ 2 := by
    have hsumZ : ∑ q ∈ Z, (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) =
        (#Z : ℝ) * (p : ℝ) ^ (2 * ℓ) := by
      have hterm : ∀ q ∈ Z, (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) =
          (p : ℝ) ^ (2 * ℓ) := fun q hq ↦ by rw [(mem_filter.mp hq).2, Nat.sub_zero]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    have hcardZ : (#Z : ℝ) ≤ (n.choose s : ℝ) ^ 2 := by
      have hnat : #Z ≤ #(T ×ˢ T) := card_le_card (filter_subset _ _)
      rw [card_product, card_powersetCard, card_univ, Fintype.card_fin, ← sq] at hnat
      exact_mod_cast hnat
    have hmu : ∫ ω, X ω ∂P = (n.choose s : ℝ) * (p : ℝ) ^ ℓ := by
      simpa [X, s, Fintype.card_fin] using integral_orderedLoosePathCount (V := Fin n) p hr ℓ
    rw [hsumZ, hmu]
    calc (#Z : ℝ) * (p : ℝ) ^ (2 * ℓ)
        ≤ (n.choose s : ℝ) ^ 2 * (p : ℝ) ^ (2 * ℓ) :=
          mul_le_mul_of_nonneg_right hcardZ (pow_nonneg p.2.1 _)
      _ = ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 := by ring
  have hNZ_eq : NZ =
      (Finset.Icc 1 ℓ).biUnion (fun a ↦ (Finset.range a).biUnion (fun b ↦ F a b)) := by
    ext q
    simp only [NZ, mem_filter, mem_biUnion, Finset.mem_Icc, Finset.mem_range, F]
    refine ⟨fun ⟨hq_prod, hne⟩ ↦ ?_, fun ⟨a, ⟨ha1, _⟩, b, _, hq_prod, ha_eq, _⟩ ↦
      ⟨hq_prod, by omega⟩⟩
    have hS : #q.1 = s := (mem_powersetCard.mp (mem_product.mp hq_prod).1).2
    set a := #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero hne
    have haℓ : a ≤ ℓ := (card_le_card inter_subset_left).trans_eq (card_pathEdgeSet hS hr)
    let J := pathEdgePreimage r ℓ q.1 hS (pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)
    have hJ_card : #J = a := card_pathEdgePreimage hr hS inter_subset_left
    have hb : pathAdjCount J < a := by
      have := pathAdjCount_le_pred (card_pos.mp (by omega : 0 < #J)); omega
    refine ⟨a, ⟨ha1, haℓ⟩, pathAdjCount J, hb, hq_prod, rfl, ?_⟩
    simp only [hS, ↓reduceDIte]; rfl
  have hNZ_sum : ∑ q ∈ NZ, (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) =
      ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.range a,
        (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a) := by
    rw [hNZ_eq, sum_biUnion]
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_biUnion]
      · refine sum_congr rfl fun b _ ↦ ?_
        have hterm : ∀ q ∈ F a b,
            (p : ℝ) ^ (2 * ℓ - #(pathEdgeSet r ℓ q.1 ∩ pathEdgeSet r ℓ q.2)) =
              (p : ℝ) ^ (2 * ℓ - a) := fun q hq ↦ by rw [(mem_filter.mp hq).2.1]
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hF_card]
      · intro b₁ _ b₂ _ hb_ne
        change Disjoint (F a b₁) (F a b₂)
        rw [disjoint_left]
        intro q h1 h2
        rcases mem_filter.mp h1 with ⟨hq1, _, hif1⟩
        rcases mem_filter.mp h2 with ⟨_, _, hif2⟩
        have hS : #q.1 = s := (mem_powersetCard.mp (mem_product.mp hq1).1).2
        simp only [hS, ↓reduceDIte] at hif1 hif2
        exact hb_ne (hif1.symm.trans hif2)
    · intro a₁ _ a₂ _ ha_ne
      change Disjoint ((Finset.range a₁).biUnion (F a₁)) ((Finset.range a₂).biUnion (F a₂))
      rw [Finset.disjoint_biUnion_left]
      intro b₁ _
      rw [Finset.disjoint_biUnion_right]
      intro b₂ _
      rw [disjoint_left]
      intro q h1 h2
      exact ha_ne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  rw [variance_eq_sub hX_Lp]
  change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P) ^ 2 ≤ _
  rw [hX2_eq, hpart, sum_union hdisj, hNZ_sum]
  linarith

private lemma geom_sum_ratio_le {r ℓ n a : ℕ} (ha1 : 1 ≤ a) (haℓ : a ≤ ℓ)
    (hn : 3 * ℓ * (ℓ * (r - 1) + 1) ≤ n) :
    let s := ℓ * (r - 1) + 1
    let q : ℝ := ((n : ℝ) - (s : ℝ)) / ((ℓ : ℝ) * (s : ℝ))
    ∑ b ∈ Finset.range a, q ^ b ≤ (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * q ^ a := by
  intro s q
  have hn' : 3 * ℓ * s ≤ n := hn
  have hℓ : 1 ≤ ℓ := ha1.trans haℓ
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h2s_le_n : 2 * s ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by
    have : (2 : ℝ) * s ≤ n := by exact_mod_cast h2s_le_n
    linarith
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; positivity
  by_cases ha_eq : a = 1
  · subst ha_eq
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    have hq_eq : (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * q = 2 * ((n : ℝ) - (s : ℝ)) / (n : ℝ) := by
      dsimp only [q]; field_simp
    rw [hq_eq, one_le_div hn_pos]
    have : (2 : ℝ) * s ≤ n := by exact_mod_cast h2s_le_n
    linarith
  · have ha2 : 2 ≤ a := by omega
    have hℓ2 : 2 ≤ ℓ := ha2.trans haℓ
    have h_step : n ≥ 2 * ℓ * s + 2 * s := by nlinarith
    have hq_sub : (n : ℝ) / (2 * (ℓ : ℝ) * (s : ℝ)) ≤ q - 1 := by
      dsimp only [q]
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hreal : (2 : ℝ) * (ℓ : ℝ) * (s : ℝ) + 2 * (s : ℝ) ≤ n := by exact_mod_cast h_step
      nlinarith [mul_pos hℓ_pos hs_pos]
    have hq_sub_pos : 0 < q - 1 := lt_of_lt_of_le (by positivity) hq_sub
    rw [geom_sum_eq (by linarith : q ≠ 1) a]
    calc (q ^ a - 1) / (q - 1)
        ≤ q ^ a / (q - 1) := div_le_div_of_nonneg_right (by linarith) hq_sub_pos.le
      _ ≤ q ^ a / ((n : ℝ) / (2 * (ℓ : ℝ) * (s : ℝ))) :=
          div_le_div_of_nonneg_left (pow_nonneg hq_nonneg a) (by positivity) hq_sub
      _ = (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * q ^ a := by field_simp

/-- Reusable second-moment geometric-sum variance bound (`arXiv:2504.12196` Section 5, L672–691). -/
theorem variance_orderedLoosePathCount_le_geometric_sum {r ℓ n : ℕ}
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {p : I} (hp : 0 < (p : ℝ))
    (hn : 3 * ℓ * (ℓ * (r - 1) + 1) ≤ n) :
    let s := ℓ * (r - 1) + 1
    ProbabilityTheory.variance
        (fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ))
        (hypergraphMeasure r (Fin n) p) ≤
      (∫ ω, (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)
        ∂hypergraphMeasure r (Fin n) p) ^ 2 *
        (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
        ∑ a ∈ Finset.Icc 1 ℓ,
          (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p : ℝ)⁻¹) ^ a := by
  intro s
  have hn' : 3 * ℓ * s ≤ n := hn
  have hs_pos : 1 ≤ s := by dsimp only [s]; omega
  have hs_lt_n : s < n := by nlinarith
  have hs_r_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hs_lt_n)
  set x : ℝ := (s : ℝ) / ((n : ℝ) - (s : ℝ))
  have hx_pos : 0 < x := div_pos hs_r_pos hns_pos
  set q : ℝ := ((n : ℝ) - (s : ℝ)) / ((ℓ : ℝ) * (s : ℝ))
  have hmu : ∫ ω, (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)
      ∂hypergraphMeasure r (Fin n) p = (n.choose s : ℝ) * (p : ℝ) ^ ℓ := by
    simpa [s, Fintype.card_fin] using integral_orderedLoosePathCount (V := Fin n) p hr ℓ
  refine (variance_orderedLoosePathCount_le_sum_overlapPairCount hr p).trans ?_
  have hterm_a : ∀ a ∈ Finset.Icc 1 ℓ,
      ∑ b ∈ Finset.range a, (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a) ≤
        ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
          (2 * x ^ (r - 1) * (p : ℝ)⁻¹) ^ a := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haℓ⟩
    have hp_pow : (p : ℝ) ^ (2 * ℓ - a) = ((p : ℝ) ^ ℓ) ^ 2 * ((p : ℝ)⁻¹) ^ a := by
      refine mul_right_cancel₀ (pow_ne_zero a hp.ne') ?_
      rw [← pow_add, show 2 * ℓ - a + a = 2 * ℓ by omega, mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hp.ne', one_pow, mul_one]
      ring
    have hterm_b : ∀ b ∈ Finset.range a,
        (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a) ≤
          ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ a * x ^ (a * r) *
            ((p : ℝ)⁻¹) ^ a * q ^ b := by
      intro b hb
      have hb_lt : b < a := Finset.mem_range.mp hb
      have hov := overlapPairCount_le_real hr hℓ ha1 haℓ hb_lt hs_lt_n
      dsimp only at hov
      have hxb : (ℓ : ℝ) ^ (a - b) * x ^ (a * r - b) = (ℓ : ℝ) ^ a * x ^ (a * r) * q ^ b := by
        refine mul_right_cancel₀ (pow_ne_zero b (mul_pos hℓ_pos hx_pos).ne') ?_
        have hba : b ≤ a := hb_lt.le
        have hbar : b ≤ a * r := hba.trans (Nat.le_mul_of_pos_right a (by omega))
        have hqx : q * ((ℓ : ℝ) * x) = 1 := by dsimp only [q, x]; field_simp
        calc (ℓ : ℝ) ^ (a - b) * x ^ (a * r - b) * ((ℓ : ℝ) * x) ^ b
            = ((ℓ : ℝ) ^ (a - b) * (ℓ : ℝ) ^ b) * (x ^ (a * r - b) * x ^ b) := by
              rw [mul_pow]; ring
          _ = (ℓ : ℝ) ^ a * x ^ (a * r) * (q * ((ℓ : ℝ) * x)) ^ b := by
              rw [← pow_add, Nat.sub_add_cancel hba, ← pow_add, Nat.sub_add_cancel hbar, hqx,
                one_pow, mul_one]
          _ = (ℓ : ℝ) ^ a * x ^ (a * r) * q ^ b * ((ℓ : ℝ) * x) ^ b := by rw [mul_pow]; ring
      calc (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a)
          ≤ ((n.choose s : ℝ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ (a - b) * x ^ (a * r - b)) *
              (((p : ℝ) ^ ℓ) ^ 2 * ((p : ℝ)⁻¹) ^ a) := by
            rw [← hp_pow]; exact mul_le_mul_of_nonneg_right hov (pow_nonneg p.2.1 _)
        _ = ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ a *
              ((ℓ : ℝ) ^ (a - b) * x ^ (a * r - b)) * ((p : ℝ)⁻¹) ^ a := by ring
        _ = ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ a * x ^ (a * r) *
              ((p : ℝ)⁻¹) ^ a * q ^ b := by rw [hxb]; ring
    have hgeom := geom_sum_ratio_le ha1 haℓ hn
    have hxq : (ℓ : ℝ) ^ a * x ^ (a * r) * q ^ a = (x ^ (r - 1)) ^ a := by
      have hq_inv : (ℓ : ℝ) * q = x⁻¹ := by dsimp only [q, x]; field_simp
      calc (ℓ : ℝ) ^ a * x ^ (a * r) * q ^ a
          = ((ℓ : ℝ) * q) ^ a * x ^ (a * r) := by rw [mul_pow]; ring
        _ = (x⁻¹) ^ a * x ^ (a * (r - 1) + a) := by
            rw [hq_inv, show a * (r - 1) + a = a * r by
              rw [Nat.mul_sub_left_distrib, mul_one,
                Nat.sub_add_cancel (Nat.le_mul_of_pos_right a (by omega))]]
        _ = ((x⁻¹ * x) ^ a) * x ^ (a * (r - 1)) := by rw [pow_add, mul_pow]; ring
        _ = (x ^ (r - 1)) ^ a := by
            rw [inv_mul_cancel₀ hx_pos.ne', one_pow, one_mul, mul_comm a (r - 1), pow_mul]
    calc ∑ b ∈ Finset.range a, (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a)
        ≤ ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ a * x ^ (a * r) *
            ((p : ℝ)⁻¹) ^ a * ∑ b ∈ Finset.range a, q ^ b := by
          rw [Finset.mul_sum]; exact sum_le_sum hterm_b
      _ ≤ ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 : ℝ) ^ a * (ℓ : ℝ) ^ a * x ^ (a * r) *
            ((p : ℝ)⁻¹) ^ a * ((2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * q ^ a) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
            ((2 : ℝ) ^ a * ((ℓ : ℝ) ^ a * x ^ (a * r) * q ^ a) * ((p : ℝ)⁻¹) ^ a) := by ring
      _ = ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 * (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
            (2 * x ^ (r - 1) * (p : ℝ)⁻¹) ^ a := by rw [hxq]; simp only [mul_pow]
  calc ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.range a,
        (overlapPairCount r ℓ n a b : ℝ) * (p : ℝ) ^ (2 * ℓ - a)
      ≤ ∑ a ∈ Finset.Icc 1 ℓ, ((n.choose s : ℝ) * (p : ℝ) ^ ℓ) ^ 2 *
          (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) * (2 * x ^ (r - 1) * (p : ℝ)⁻¹) ^ a :=
        sum_le_sum hterm_a
    _ = (∫ ω, (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ) ∂hypergraphMeasure r (Fin n) p) ^ 2 *
          (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
          ∑ a ∈ Finset.Icc 1 ℓ, (2 * x ^ (r - 1) * (p : ℝ)⁻¹) ^ a := by
        rw [← Finset.mul_sum, hmu]

/-- Chebyshev second-moment tail corollary for `{ω | ¬ ℓ ≤ maxOrderedLoosePathLength ...}`,
reused across Sections 5, 7.2, and 8.2. -/
theorem hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le {r ℓ n : ℕ}
    (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) {p : I} (hp : 0 < (p : ℝ))
    (hn : 3 * ℓ * (ℓ * (r - 1) + 1) ≤ n) :
    let s := ℓ * (r - 1) + 1
    (hypergraphMeasure r (Fin n) p).real
        {ω | ¬ ℓ ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} ≤
      (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
        ∑ a ∈ Finset.Icc 1 ℓ,
          (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p : ℝ)⁻¹) ^ a := by
  classical
  intro s
  let P := hypergraphMeasure r (Fin n) p
  let X : EdgeConfig r (Fin n) → ℝ := fun ω ↦ (orderedLoosePathCount ℓ (fromEdgeConfig ω) : ℝ)
  have hX_Lp : MemLp X 2 P := by
    refine MemLp.of_bound Integrable.of_finite.aestronglyMeasurable ((n.choose s : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), orderedLoosePathCount_def]
    exact_mod_cast (card_filter_le _ _).trans
      (by rw [card_powersetCard, card_univ, Fintype.card_fin])
  have hX_nn : 0 ≤ᵐ[P] X := Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hs_le_n : s ≤ n := by have hn' : 3 * ℓ * s ≤ n := hn; nlinarith [show 1 ≤ ℓ by exact hℓ]
  have hmu_eq : ∫ ω, X ω ∂P = (n.choose s : ℝ) * (p : ℝ) ^ ℓ := by
    simpa [X, s, Fintype.card_fin] using integral_orderedLoosePathCount (V := Fin n) p hr ℓ
  have hmu_pos : 0 < ∫ ω, X ω ∂P := by
    rw [hmu_eq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hs_le_n)) (pow_pos hp ℓ)
  have hset : {ω : EdgeConfig r (Fin n) | ¬ ℓ ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} =
      {ω : EdgeConfig r (Fin n) | X ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X, Nat.cast_eq_zero, ← orderedLoosePathCount_pos_iff hr hℓ]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hset]
  have hcheb := ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq hX_Lp hX_nn hmu_pos
  have hvar := variance_orderedLoosePathCount_le_geometric_sum hr hℓ hp hn
  dsimp only at hvar
  refine hcheb.trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos hmu_pos)]
  calc ProbabilityTheory.variance X P
      ≤ (∫ ω, X ω ∂P) ^ 2 * (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
          ∑ a ∈ Finset.Icc 1 ℓ,
            (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p : ℝ)⁻¹) ^ a := hvar
    _ = (2 * (ℓ : ℝ) * (s : ℝ) / (n : ℝ)) *
          (∑ a ∈ Finset.Icc 1 ℓ,
            (2 * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ (r - 1) * (p : ℝ)⁻¹) ^ a) *
          (∫ ω, X ω ∂P) ^ 2 := by ring

end SecondMomentInequality

/-! ### Lower bound for `Ω((log n)^{r-1} / n^{r-1}) = p ≪ 1 / n^{(r-1)/2}` -/

section LowerBoundRegime

open scoped unitInterval

/-- Target path length `ℓ = ⌊(1 / (8 * (r - 1))) * n * p^{1/(r-1)} - 1 / (r - 1)⌋₊` in Section 5
(`arXiv:2504.12196` L621). -/
noncomputable def sec5PathLength (r : ℕ) (p : ℕ → I) (n : ℕ) : ℕ :=
  ⌊1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
    1 / ((r : ℝ) - 1)⌋₊

/-- Definitional unfolding of `sec5PathLength`. -/
lemma sec5PathLength_def (r : ℕ) (p : ℕ → I) (n : ℕ) :
    sec5PathLength r p n =
      ⌊1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
        1 / ((r : ℝ) - 1)⌋₊ := by rfl

private lemma sub_one_pos_of_two_le {r : ℕ} (hr : 2 ≤ r) : (0 : ℝ) < (r : ℝ) - 1 := by
  have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith

private lemma rpow_sub_one_one_div {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (r - 1)) ^ (1 / ((r : ℝ) - 1)) = x := by
  rw [← Real.rpow_natCast x, ← Real.rpow_mul hx, Nat.cast_sub (by omega), Nat.cast_one,
    mul_one_div_cancel (sub_one_pos_of_two_le hr).ne', Real.rpow_one]

private lemma sum_Icc_half_pow (ℓ : ℕ) :
    ∑ a ∈ Finset.Icc 1 ℓ, (1 / 2 : ℝ) ^ a = 1 - (1 / 2 : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]; ring

private lemma sec5PathLength_vertex_le {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I} {n : ℕ}
    (hℓ : 1 ≤ sec5PathLength r p n) :
    ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) ≤
      (1 / 8) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
  have hr1_pos := sub_one_pos_of_two_le hr
  have hfloor_pos : 1 ≤ 1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
      1 / ((r : ℝ) - 1) :=
    Nat.floor_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hle : (sec5PathLength r p n : ℝ) ≤
      1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) - 1 / ((r : ℝ) - 1) := by
    rw [sec5PathLength_def]; exact Nat.floor_le (by linarith)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  calc (sec5PathLength r p n : ℝ) * ((r : ℝ) - 1) + 1
      ≤ (1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
          1 / ((r : ℝ) - 1)) * ((r : ℝ) - 1) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hle hr1_pos.le) le_rfl
    _ = (1 / 8) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
        field_simp [hr1_pos.ne']; ring

private lemma sec5_tendsto_npow {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)))
        Filter.atTop Filter.atTop := by
  have hr1_pos := sub_one_pos_of_two_le hr
  rcases hp_low.bound with ⟨C, hC⟩
  let C' := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1) ≤ C' * (p n : ℝ) ∧ 0 < (p n : ℝ) := by
    filter_upwards [hC, Filter.eventually_ge_atTop 3] with n hn_big hn3
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1] at hn_big
    have hle : (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1) ≤ C' * (p n : ℝ) :=
      hn_big.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (p n).2.1)
    have hlhs_pos : 0 < (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1) := by positivity
    exact ⟨hle, by nlinarith⟩
  refine ⟨hev.mono fun _ h ↦ h.2, ?_⟩
  have h_lower : ∀ᶠ n : ℕ in Filter.atTop,
      (C'⁻¹) ^ (1 / ((r : ℝ) - 1)) * Real.log (n : ℝ) ≤
        (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
    filter_upwards [hev, Filter.eventually_ge_atTop 3] with n ⟨hle, _⟩ hn3
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hmul : C'⁻¹ * (Real.log (n : ℝ)) ^ (r - 1) ≤ (n : ℝ) ^ (r - 1) * (p n : ℝ) := by
      rw [div_le_iff₀ (pow_pos hn_pos _)] at hle; rw [inv_mul_le_iff₀ hC'_pos]; linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / ((r : ℝ) - 1))
    rw [Real.mul_rpow (by positivity) (by positivity), rpow_sub_one_one_div hr hlog_pos.le,
      Real.mul_rpow (by positivity) (p n).2.1, rpow_sub_one_one_div hr hn_pos.le] at hrpow
    exact hrpow
  exact Filter.tendsto_atTop_mono' Filter.atTop h_lower
    (Filter.Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma sec5_tendsto_div_zero {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n : ℕ ↦ (p n : ℝ))
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2))) :
    Filter.Tendsto
        (fun n : ℕ ↦ 2 * (sec5PathLength r p n : ℝ) *
          ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ᶠ n : ℕ in Filter.atTop, 1 ≤ sec5PathLength r p n) := by
  have hr1_pos := sub_one_pos_of_two_le hr
  have hnp := (sec5_tendsto_npow hr hp_low).2
  have hev_ell : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ sec5PathLength r p n := by
    have ht : Filter.Tendsto
        (fun n : ℕ ↦ 1 / (8 * ((r : ℝ) - 1)) * ((n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) -
          1 / ((r : ℝ) - 1))
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by positivity) hnp).atTop_add tendsto_const_nhds
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    rw [sec5PathLength_def]; exact Nat.floor_pos.mpr (by simpa [mul_assoc] using hn)
  have h_base : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) Filter.atTop (nhds 0) := by
    refine ((isMuchLess_iff _ _).mp hp_high).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _; rw [div_div_eq_mul_div, div_one]
  have h_rpow : Filter.Tendsto
      (fun n : ℕ ↦ ((p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) ^ (2 / ((r : ℝ) - 1)))
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun x : ℝ ↦ x ^ (2 / ((r : ℝ) - 1))) (nhds 0)
        (nhds ((0 : ℝ) ^ (2 / ((r : ℝ) - 1)))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto
    rw [Real.zero_rpow (by positivity)] at hc
    exact hc.comp h_base
  have h_bound : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (sec5PathLength r p n : ℝ) * ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (1 / 32) * ((p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) ^ (2 / ((r : ℝ) - 1)) := by
    filter_upwards [hev_ell, Filter.eventually_ge_atTop 1] with n hℓn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hs_ub := sec5PathLength_vertex_le hr hℓn
    have hℓ_le_s : (sec5PathLength r p n : ℝ) ≤
        ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show sec5PathLength r p n ≤ sec5PathLength r p n * (r - 1) + 1 by
        nlinarith [show 1 ≤ r - 1 by omega])
    have hs_sq : 2 * (sec5PathLength r p n : ℝ) * ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) ≤
        2 * ((1 / 8) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ sec5PathLength r p n by positivity]
    have hrhs_eq : 2 * ((1 / 8) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ 2 / (n : ℝ) =
        (1 / 32) * ((p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) ^ (2 / ((r : ℝ) - 1)) := by
      have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
      rw [Real.mul_rpow hp_nn (by positivity), ← Real.rpow_mul hn_pos.le,
        show (((r : ℝ) - 1) / 2) * (2 / ((r : ℝ) - 1)) = 1 by field_simp [hr1_pos.ne'],
        Real.rpow_one, show (2 : ℝ) / ((r : ℝ) - 1) = (1 / ((r : ℝ) - 1)) * (2 : ℕ) by ring,
        Real.rpow_mul hp_nn, Real.rpow_natCast]
      field_simp; ring
    exact (div_le_div_of_nonneg_right hs_sq hn_pos.le).trans_eq hrhs_eq
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h_rpow.const_mul (1 / 32 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) h_bound, hev_ell⟩

/-- Almost-sure lower bound `sec5PathLength r p n ≤ maxOrderedLoosePathLength H` in the regime
`Ω((log n)^{r-1}/n^{r-1}) = p ≪ 1/n^{(r-1)/2}` (`arXiv:2504.12196` Section 5, L619–714). -/
theorem holdsAAS_sec5PathLength_le_maxOrderedLoosePathLength {r : ℕ} (hr : 2 ≤ r)
    {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n : ℕ ↦ (p n : ℝ))
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2))) :
    HoldsAAS (r := r) p (fun n H ↦ sec5PathLength r p n ≤ maxOrderedLoosePathLength H) := by
  have hp_pos := (sec5_tendsto_npow hr hp_low).1
  obtain ⟨h_div_zero, hev_ell⟩ := sec5_tendsto_div_zero hr hp_low hp_high
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop,
      3 * sec5PathLength r p n * (sec5PathLength r p n * (r - 1) + 1) ≤ n := by
    filter_upwards [h_div_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3)),
      Filter.eventually_ge_atTop 1] with n hn_lt hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_lt_iff₀ hn_pos] at hn_lt
    exact_mod_cast (show (3 : ℝ) * (sec5PathLength r p n : ℝ) *
      ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) ≤ n by linarith)
  have hcompl : ∀ᶠ n : ℕ in Filter.atTop,
      (hypergraphMeasure r (Fin n) (p n)).real
          {ω | ¬ sec5PathLength r p n ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} ≤
        2 * (sec5PathLength r p n : ℝ) *
          ((sec5PathLength r p n * (r - 1) + 1 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [hp_pos, hev_ell, hev_n] with n hpn hℓn hn_le
    set ℓn := sec5PathLength r p n
    set sn := ℓn * (r - 1) + 1
    have htail := hypergraphMeasure_real_not_le_maxOrderedLoosePathLength_le hr hℓn hpn hn_le
    dsimp only at htail
    have h2s_r : (2 : ℝ) * sn ≤ n := by exact_mod_cast (show 2 * sn ≤ n by nlinarith)
    have hsn_pos : (0 : ℝ) < sn := Nat.cast_pos.mpr (by omega)
    have hns_pos : (0 : ℝ) < (n : ℝ) - (sn : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have h_ratio_le : 2 * ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹ ≤ 1 / 2 := by
      have hs_ub := sec5PathLength_vertex_le hr hℓn
      have h_frac : (sn : ℝ) / ((n : ℝ) - (sn : ℝ)) ≤ 2 * (sn : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hns_pos hn_pos]; nlinarith [hsn_pos]
      have h_frac2 : 2 * (sn : ℝ) / (n : ℝ) ≤ (1 / 4) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
        rw [div_le_iff₀ hn_pos]; linarith
      have h_pow : ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) ≤
          (1 / 4 : ℝ) ^ (r - 1) * (p n : ℝ) := by
        have hp_rpow : ((p n : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ (r - 1) = (p n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (p n).2.1, Nat.cast_sub (by omega),
            Nat.cast_one, one_div_mul_cancel (sub_one_pos_of_two_le hr).ne', Real.rpow_one]
        exact (pow_le_pow_left₀ (by positivity) (h_frac.trans h_frac2) (r - 1)).trans_eq
          (by rw [mul_pow, hp_rpow])
      have h4_le : (1 / 4 : ℝ) ^ (r - 1) ≤ 1 / 4 := by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          (by omega : 1 ≤ r - 1)
      calc 2 * ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹
          ≤ 2 * ((1 / 4 : ℝ) ^ (r - 1) * (p n : ℝ)) * (p n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_pow (by norm_num)) (inv_nonneg.mpr (p n).2.1)
        _ = 2 * (1 / 4 : ℝ) ^ (r - 1) := by
            rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hpn.ne', mul_one]
        _ ≤ 1 / 2 := by linarith
    have h_sum_le : ∑ a ∈ Finset.Icc 1 ℓn,
        (2 * ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a ≤ 1 := by
      have h1 : ∑ a ∈ Finset.Icc 1 ℓn,
          (2 * ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a ≤
          ∑ a ∈ Finset.Icc 1 ℓn, (1 / 2 : ℝ) ^ a :=
        sum_le_sum fun a _ ↦ pow_le_pow_left₀ (by positivity) h_ratio_le a
      rw [sum_Icc_half_pow] at h1
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓn by positivity]
    calc (hypergraphMeasure r (Fin n) (p n)).real
          {ω | ¬ ℓn ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)}
        ≤ (2 * (ℓn : ℝ) * (sn : ℝ) / (n : ℝ)) *
            ∑ a ∈ Finset.Icc 1 ℓn,
              (2 * ((sn : ℝ) / ((n : ℝ) - (sn : ℝ))) ^ (r - 1) * (p n : ℝ)⁻¹) ^ a := htail
      _ ≤ 2 * (ℓn : ℝ) * (sn : ℝ) / (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  exact holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_div_zero (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hcompl)

/-- Constant-factor lower bound `c₁ * n * p^{1/(r-1)} ≤ ℓ_max` a.a.s. in the regime
`Ω((log n)^{r-1}/n^{r-1}) = p ≪ 1/n^{(r-1)/2}` (`arXiv:2504.12196` Section 5, L619–714). -/
theorem exists_const_holdsAAS_le_maxOrderedLoosePathLength_sec5 {r : ℕ} (hr : 2 ≤ r)
    {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_high : IsMuchLess (fun n : ℕ ↦ (p n : ℝ))
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ (maxOrderedLoosePathLength H : ℝ)) := by
  have hr1_pos := sub_one_pos_of_two_le hr
  let c₁ : ℝ := 1 / (16 * ((r : ℝ) - 1))
  refine ⟨c₁, by positivity, ?_⟩
  have haas := holdsAAS_sec5PathLength_le_maxOrderedLoosePathLength hr hp_low hp_high
  have hev_lin : ∀ᶠ n : ℕ in Filter.atTop,
      c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ (sec5PathLength r p n : ℝ) := by
    filter_upwards [(sec5_tendsto_npow hr hp_low).2.eventually_ge_atTop
      (16 * ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1) + 1))] with n hn
    have hlt : 1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
        1 / ((r : ℝ) - 1) - 1 < (sec5PathLength r p n : ℝ) := by
      rw [sec5PathLength_def]
      linarith [Nat.lt_floor_add_one
        (1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) - 1 / ((r : ℝ) - 1))]
    have hstep : 1 / ((r : ℝ) - 1) + 1 ≤
        c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
      dsimp only [c₁]
      rw [mul_assoc, ← div_le_iff₀' (by positivity : 0 < 1 / (16 * ((r : ℝ) - 1)))]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hn
    have h2 : c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) =
        1 / (8 * ((r : ℝ) - 1)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) -
          c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
      dsimp only [c₁]; field_simp [hr1_pos.ne']; ring
    linarith
  exact haas.mono_eventually (hev_lin.mono fun n hn H hle ↦ hn.trans (Nat.cast_le.mpr hle))

end LowerBoundRegime

end Papers.arxiv_2504_12196
