module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Zhiyi Liu, Lihua Feng,
   Yongtao Li, "Two results on set families: Sturdiness and intersection", arXiv:2508.19723,
   https://arxiv.org/abs/2508.19723 (DOI: https://doi.org/10.1016/j.jcta.2025.106153).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19723.NecessaryIntersection

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separated Set Families, Allowed Shifting, and the Reduction Lemma

Formalization of separated set families, intra-block allowed shifting termination, and the
Reduction Lemma from Sections 1.2 and 3.1 of Yongjiang Wu, Zhiyi Liu, Lihua Feng,
and Yongtao Li, *Two results on set families: Sturdiness and intersection* (`arXiv:2508.19723`,
`Frankl_sProblem.tex`).

## Main declarations

- **Block partitions (`Papers.arxiv_2508_19723`)**:
  `BlockPartition`, `BlockPartition.biUnion_eq_univ`, `BlockPartition.card_univ_eq_mul`,
  `BlockPartition.exists_unique_block_of_mem`, `BlockPartition.minElem`,
  `finBlockPartition`, `finBlockPartition_minElem`.
- **Separated powerset and allowed shifting (`Papers.arxiv_2508_19723`)**:
  `separatedPowerset`, `IsAllowedShifted`, `exists_allowed_shifted_pair`.
- **Reduction map and Reduction Lemma**:
  `minBlockIndices`, `mem_minBlockIndices_iff_minElem_mem`, `minBlockIndicesFamily`,
  `minBlockIndicesFamily_subset_powersetCardLe`,
  `minBlockIndicesFamily_isCrossTIntersecting`.

## Source correspondence

- `Frankl_sProblem.tex` Section 1.2 (`lines 181–188`): `BlockPartition`, `finBlockPartition`,
  `separatedPowerset`.
- `Frankl_sProblem.tex` Section 3.1 (`lines 377–411`): `IsAllowedShifted`,
  `exists_allowed_shifted_pair`, `minBlockIndices`, `minBlockIndicesFamily`, and Reduction
  Lemma.

## Formalization Notes

None for Section 3.1.
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

/-! ### 1. Block partitions and canonical `Fin (k * n)` partition -/

section BlockPartitions

/-- A partition of a ground type `α` into $k$ pairwise disjoint finite blocks $X_0, \dots,
X_{k-1}$, each of cardinality $n$. -/
@[ext]
structure BlockPartition (α : Type*) (k n : ℕ) where
  /-- The blocks $X_i$ ($i \in \mathrm{Fin}\,k$). -/
  block : Fin k → Finset α
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (block i) (block j)
  /-- Every element of `α` belongs to some block. -/
  exists_mem_block : ∀ x : α, ∃ i : Fin k, x ∈ block i
  /-- Each block has cardinality $n$. -/
  card_block : ∀ i : Fin k, #(block i) = n

namespace BlockPartition

variable {α : Type*} {k n : ℕ}

/-- On a finite ground type, the union of all blocks equals `Finset.univ`. -/
lemma biUnion_eq_univ [DecidableEq α] [Fintype α] (P : BlockPartition α k n) :
    Finset.univ.biUnion P.block = Finset.univ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  exact P.exists_mem_block x

/-- The total ground-set size of a `BlockPartition α k n` equals $k \cdot n$. -/
lemma card_univ_eq_mul [Fintype α] (P : BlockPartition α k n) : Fintype.card α = k * n := by
  classical
  have hcard : #(Finset.univ.biUnion P.block) = ∑ i : Fin k, #(P.block i) :=
    card_biUnion fun i _ j _ hij ↦ P.pairwiseDisjoint hij
  rw [P.biUnion_eq_univ, card_univ] at hcard
  simp only [P.card_block, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard
  exact hcard

/-- Every element of `α` lies in a unique block of `P`. -/
lemma exists_unique_block_of_mem (P : BlockPartition α k n) (x : α) :
    ∃! i : Fin k, x ∈ P.block i := by
  obtain ⟨i, hi⟩ := P.exists_mem_block x
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hj hi

/-- For an ordered ground type and $n \ge 1$, the smallest element $v_i$ of block $X_i$. -/
def minElem [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n) (i : Fin k) : α :=
  (P.block i).min' (card_pos.mp (by rw [P.card_block]; omega))

/-- Definitional unfolding of `BlockPartition.minElem`. -/
lemma minElem_def [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n) (i : Fin k) :
    P.minElem hn i = (P.block i).min' (card_pos.mp (by rw [P.card_block]; omega)) := by rfl

/-- The minimum element $v_i$ belongs to $X_i$. -/
lemma minElem_mem [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n) (i : Fin k) :
    P.minElem hn i ∈ P.block i :=
  Finset.min'_mem _ _

/-- Every element of $X_i$ is at least $v_i$. -/
lemma minElem_le [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n) {i : Fin k} {x : α}
    (hx : x ∈ P.block i) : P.minElem hn i ≤ x :=
  Finset.min'_le _ _ hx

/-- The minimum elements $v_0, \dots, v_{k-1}$ are pairwise distinct. -/
lemma minElem_injective [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n) :
    Function.Injective (P.minElem hn) := fun i j hEq ↦ by
  by_contra hij
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij) (P.minElem_mem hn i)
    (hEq ▸ P.minElem_mem hn j)

/-- $v_i \in X_j$ holds if and only if $i = j$. -/
@[simp] lemma minElem_mem_block_iff [LinearOrder α] (P : BlockPartition α k n) (hn : 1 ≤ n)
    {i j : Fin k} : P.minElem hn i ∈ P.block j ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hij) (P.minElem_mem hn i) h
  · rintro rfl; exact P.minElem_mem hn i

end BlockPartition

/-- Index bound $i \cdot n + r < k \cdot n$ for the canonical block partition. -/
lemma finBlock_lt {k n : ℕ} (i : Fin k) (r : Fin n) : i.val * n + r.val < k * n := by
  have hi : i.val < k := i.isLt
  have hr : r.val < n := r.isLt
  have h1 : i.val * n + r.val < (i.val + 1) * n := by rw [add_mul, one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n hi)

/-- Canonical `BlockPartition` of `Fin (k * n)` into $k$ contiguous blocks of length $n$. -/
def finBlockPartition (k n : ℕ) : BlockPartition (Fin (k * n)) k n where
  block i := (Finset.univ : Finset (Fin n)).image fun r ↦ ⟨i.val * n + r.val, finBlock_lt i r⟩
  pairwiseDisjoint := fun i j hij ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    rintro x hxi hxj
    rcases mem_image.mp hxi with ⟨r₁, _, rfl⟩
    rcases mem_image.mp hxj with ⟨r₂, _, hEq⟩
    have hval : i.val * n + r₁.val = j.val * n + r₂.val := (congrArg Fin.val hEq).symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : (i.val + 1) * n ≤ j.val * n := Nat.mul_le_mul_right n hlt
      rw [add_mul, one_mul] at hle
      have hr₁ := r₁.isLt
      omega
    · have hle : (j.val + 1) * n ≤ i.val * n := Nat.mul_le_mul_right n hgt
      rw [add_mul, one_mul] at hle
      have hr₂ := r₂.isLt
      omega
  exists_mem_block := fun x ↦ by
    have hkn : 0 < k * n := lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hkn
    have hdiv : x.val / n < k :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm k n))
    refine ⟨⟨x.val / n, hdiv⟩, mem_image.mpr ⟨⟨x.val % n, Nat.mod_lt _ hn⟩, mem_univ _, Fin.ext ?_⟩⟩
    exact Nat.div_add_mod' x.val n
  card_block := fun i ↦ by
    rw [card_image_of_injective _ fun r₁ r₂ hEq ↦ Fin.ext (by
      have h := congrArg Fin.val hEq; dsimp at h; omega), Finset.card_univ, Fintype.card_fin]

/-- Explicit formula for the $i$-th block of `finBlockPartition k n`. -/
lemma finBlockPartition_block (k n : ℕ) (i : Fin k) :
    (finBlockPartition k n).block i =
      (Finset.univ : Finset (Fin n)).image fun r ↦ ⟨i.val * n + r.val, finBlock_lt i r⟩ := by
  rfl

/-- Exact formula for the minimum element of the $i$-th block in `finBlockPartition k n`. -/
lemma finBlockPartition_minElem (k n : ℕ) (hn : 1 ≤ n) (i : Fin k) :
    ((finBlockPartition k n).minElem hn i).val = i.val * n := by
  let v₀ : Fin (k * n) := ⟨i.val * n, finBlock_lt i ⟨0, hn⟩⟩
  have hmem : v₀ ∈ (finBlockPartition k n).block i := by
    rw [finBlockPartition_block]; dsimp [v₀]
    exact mem_image.mpr ⟨⟨0, hn⟩, mem_univ _, Fin.ext (by simp)⟩
  have hle1 : ((finBlockPartition k n).minElem hn i).val ≤ i.val * n :=
    (finBlockPartition k n).minElem_le hn hmem
  have hmem_min := (finBlockPartition k n).minElem_mem hn i
  rw [finBlockPartition_block] at hmem_min
  rcases mem_image.mp hmem_min with ⟨r, _, hrEq⟩
  have hval : i.val * n + r.val = ((finBlockPartition k n).minElem hn i).val :=
    congrArg Fin.val hrEq
  omega

end BlockPartitions

/-! ### 2. Separated powersets, allowed shifting, and Reduction Lemma -/

section SeparatedAndReduction

/-- The $\ell$-uniform separated powerset $\mathcal{H}(n, k, \ell) = \{H \in \binom{X}{\ell}
\mid \forall i,\, |H \cap X_i| \le 1\}$ attached to a `BlockPartition α k n`. -/
def separatedPowerset {α : Type*} [DecidableEq α] [Fintype α] {k n : ℕ}
    (P : BlockPartition α k n) (ℓ : ℕ) : Finset (Finset α) :=
  Finset.univ.filter fun H ↦ #H = ℓ ∧ ∀ i : Fin k, #(H ∩ P.block i) ≤ 1

/-- Definitional unfolding of `separatedPowerset`. -/
lemma separatedPowerset_def {α : Type*} [DecidableEq α] [Fintype α] {k n : ℕ}
    (P : BlockPartition α k n) (ℓ : ℕ) :
    separatedPowerset P ℓ =
      Finset.univ.filter fun H ↦ #H = ℓ ∧ ∀ i : Fin k, #(H ∩ P.block i) ≤ 1 := by rfl

/-- Membership characterization for `separatedPowerset`. -/
@[simp, grind =] lemma mem_separatedPowerset {α : Type*} [DecidableEq α] [Fintype α] {k n : ℕ}
    {P : BlockPartition α k n} {ℓ : ℕ} {H : Finset α} :
    H ∈ separatedPowerset P ℓ ↔ #H = ℓ ∧ ∀ i : Fin k, #(H ∩ P.block i) ≤ 1 := by
  simp [separatedPowerset_def]

/-- A separated family $\mathcal{F} \subseteq \mathcal{H}(n, k, \ell)$ is *shifted* under
allowed intra-block shifts if $s_{ij}(\mathcal{F}) = \mathcal{F}$ for all $i < j$ belonging
to the same block $X_a$. -/
def IsAllowedShifted {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃a : Fin k⦄ ⦃i j : α⦄, i ∈ P.block a → j ∈ P.block a → i < j → coordShift i j ℱ = ℱ

/-- Definitional unfolding of `IsAllowedShifted`. -/
lemma isAllowedShifted_def {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (ℱ : Finset (Finset α)) :
    IsAllowedShifted P ℱ =
      (∀ ⦃a : Fin k⦄ ⦃i j : α⦄, i ∈ P.block a → j ∈ P.block a → i < j → coordShift i j ℱ = ℱ) := by
  rfl

/-- Characterization of `IsAllowedShifted`. -/
@[simp, grind =] lemma isAllowedShifted_iff {α : Type*} [LinearOrder α] {k n : ℕ}
    {P : BlockPartition α k n} {ℱ : Finset (Finset α)} :
    IsAllowedShifted P ℱ ↔
      ∀ ⦃a : Fin k⦄ ⦃i j : α⦄, i ∈ P.block a → j ∈ P.block a → i < j → coordShift i j ℱ = ℱ :=
  Iff.rfl

private lemma coordShift_subset_separatedPowerset {α : Type*} [DecidableEq α] [Fintype α]
    {k n : ℕ} (P : BlockPartition α k n) {a : Fin k} {i j : α} (hi : i ∈ P.block a)
    (hj : j ∈ P.block a) (hij : i ≠ j) {ℓ : ℕ} {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ separatedPowerset P ℓ) :
    coordShift i j ℱ ⊆ separatedPowerset P ℓ := by
  intro H' hH'
  rw [coordShift_eq_image_shiftMoveMap hij ℱ, mem_image] at hH'
  rcases hH' with ⟨H, hH, rfl⟩
  have hHsep := mem_separatedPowerset.mp (hsub hH)
  rw [shiftMoveMap_def]
  split_ifs with hmove
  · refine mem_separatedPowerset.mpr ⟨?_, fun b ↦ ?_⟩
    · have hi_er : i ∉ H.erase j := mt mem_of_mem_erase hmove.1
      rw [card_insert_of_notMem hi_er, card_erase_add_one hmove.2.1, hHsep.1]
    · by_cases hba : b = a
      · subst hba
        have hjHb : j ∈ H ∩ P.block b := mem_inter.mpr ⟨hmove.2.1, hj⟩
        have hle1 : #(H ∩ P.block b) ≤ 1 := hHsep.2 b
        have hHeq : H ∩ P.block b = {j} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hjHb) (by simpa using hle1)).symm
        have her_empty : (H.erase j) ∩ P.block b = ∅ := by
          rw [erase_inter, hHeq, erase_singleton]
        rw [insert_inter_of_mem hi, her_empty, insert_empty_eq, card_singleton]
      · have hi_not : i ∉ P.block b := fun him ↦
          Finset.disjoint_left.mp (P.pairwiseDisjoint hba) him hi
        have hj_not : j ∉ P.block b := fun hjm ↦
          Finset.disjoint_left.mp (P.pairwiseDisjoint hba) hjm hj
        rw [insert_inter_of_notMem hi_not, erase_inter,
          erase_eq_of_notMem (fun hm ↦ hj_not (mem_inter.mp hm).2)]
        exact hHsep.2 b
  · exact hsub hH

private def ordRank {α : Type*} [Fintype α] [LinearOrder α] (x : α) : ℕ :=
  #{y : α | y < x}

private lemma ordRank_lt_ordRank {α : Type*} [Fintype α] [LinearOrder α] {i j : α} (hij : i < j) :
    ordRank i < ordRank j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun hEq ↦ ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.trans hij
  · have hi : i ∈ Finset.univ.filter (· < j) := mem_filter.mpr ⟨mem_univ _, hij⟩
    rw [← hEq, mem_filter] at hi
    exact (lt_irrefl i) hi.2

private def allowedCoordWeight {α : Type*} [Fintype α] [LinearOrder α]
    (ℱ : Finset (Finset α)) : ℕ :=
  ∑ F ∈ ℱ, ∑ x ∈ F, ordRank x

private lemma allowedCoordWeight_coordShift_le {α : Type*} [Fintype α] [LinearOrder α]
    {i j : α} (hij : i < j) (ℱ : Finset (Finset α)) :
    allowedCoordWeight (coordShift i j ℱ) ≤ allowedCoordWeight ℱ := by
  rw [allowedCoordWeight, allowedCoordWeight, coordShift_eq_image_shiftMoveMap hij.ne ℱ,
    sum_image (injOn_shiftMoveMap hij.ne ℱ)]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [shiftMoveMap_def]
  split_ifs with h
  · have hi_er : i ∉ A.erase j := mt mem_of_mem_erase h.1
    rw [sum_insert hi_er, ← add_sum_erase A ordRank h.2.1]
    exact Nat.add_le_add_right (ordRank_lt_ordRank hij).le _
  · exact le_rfl

private lemma allowedCoordWeight_coordShift_lt {α : Type*} [Fintype α] [LinearOrder α]
    {i j : α} (hij : i < j) {ℱ : Finset (Finset α)} (hne : coordShift i j ℱ ≠ ℱ) :
    allowedCoordWeight (coordShift i j ℱ) < allowedCoordWeight ℱ := by
  have hex : ∃ A ∈ ℱ, shiftMoveMap i j ℱ A ≠ A := by
    by_contra hnone
    push Not at hnone
    apply hne
    rw [coordShift_eq_image_shiftMoveMap hij.ne ℱ]
    ext B
    simp only [mem_image]
    exact ⟨fun ⟨A, hA, hEq⟩ ↦ hEq ▸ (hnone A hA).symm ▸ hA, fun hB ↦ ⟨B, hB, hnone B hB⟩⟩
  obtain ⟨A₀, hA₀, hmove⟩ := hex
  rw [allowedCoordWeight, allowedCoordWeight, coordShift_eq_image_shiftMoveMap hij.ne ℱ,
    sum_image (injOn_shiftMoveMap hij.ne ℱ)]
  refine Finset.sum_lt_sum (fun A _ ↦ ?_) ⟨A₀, hA₀, ?_⟩
  · rw [shiftMoveMap_def]
    split_ifs with h
    · have hi_er : i ∉ A.erase j := mt mem_of_mem_erase h.1
      rw [sum_insert hi_er, ← add_sum_erase A ordRank h.2.1]
      exact Nat.add_le_add_right (ordRank_lt_ordRank hij).le _
    · exact le_rfl
  · rw [shiftMoveMap_def] at hmove ⊢
    split_ifs with h
    · have hi_er : i ∉ A₀.erase j := mt mem_of_mem_erase h.1
      rw [sum_insert hi_er, ← add_sum_erase A₀ ordRank h.2.1]
      exact Nat.add_lt_add_right (ordRank_lt_ordRank hij) _
    · exact (hmove (by simp [h])).elim

/-- Repeated allowed intra-block shifting simultaneously transforms any pair of separated
families into shifted separated families of the same cardinalities preserving cross
$t$-intersection. -/
theorem exists_allowed_shifted_pair {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ ℓ' t : ℕ} (P : BlockPartition α k n) {ℱ 𝒢 : Finset (Finset α)}
    (hℱsub : ℱ ⊆ separatedPowerset P ℓ) (h𝒢sub : 𝒢 ⊆ separatedPowerset P ℓ')
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    ∃ ℱ' 𝒢' : Finset (Finset α),
      ℱ' ⊆ separatedPowerset P ℓ ∧ 𝒢' ⊆ separatedPowerset P ℓ' ∧
        IsAllowedShifted P ℱ' ∧ IsAllowedShifted P 𝒢' ∧ #ℱ' = #ℱ ∧ #𝒢' = #𝒢 ∧
        IsCrossTIntersecting t (ℱ' : Set (Finset α)) (𝒢' : Set (Finset α)) := by
  let w := allowedCoordWeight ℱ + allowedCoordWeight 𝒢
  have hw : allowedCoordWeight ℱ + allowedCoordWeight 𝒢 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ 𝒢 with
  | ind w ih =>
    by_cases hF : IsAllowedShifted P ℱ
    · by_cases hG : IsAllowedShifted P 𝒢
      · exact ⟨ℱ, 𝒢, hℱsub, h𝒢sub, hF, hG, rfl, rfl, hcross⟩
      · rw [isAllowedShifted_iff] at hG; push Not at hG
        obtain ⟨a, i, j, hi, hj, hij, hneG⟩ := hG
        have hlt : allowedCoordWeight (coordShift i j ℱ) +
            allowedCoordWeight (coordShift i j 𝒢) < w := by
          have hleF := allowedCoordWeight_coordShift_le hij ℱ
          have hltG := allowedCoordWeight_coordShift_lt hij hneG
          omega
        obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7⟩ := ih _ hlt
          (coordShift_subset_separatedPowerset P hi hj hij.ne hℱsub)
          (coordShift_subset_separatedPowerset P hi hj hij.ne h𝒢sub)
          (hcross.coordShift hij.ne) rfl
        exact ⟨ℱ', 𝒢', h1, h2, h3, h4, h5.trans (card_coordShift i j ℱ),
          h6.trans (card_coordShift i j 𝒢), h7⟩
    · rw [isAllowedShifted_iff] at hF; push Not at hF
      obtain ⟨a, i, j, hi, hj, hij, hneF⟩ := hF
      have hlt : allowedCoordWeight (coordShift i j ℱ) +
          allowedCoordWeight (coordShift i j 𝒢) < w := by
        have hltF := allowedCoordWeight_coordShift_lt hij hneF
        have hleG := allowedCoordWeight_coordShift_le hij 𝒢
        omega
      obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7⟩ := ih _ hlt
        (coordShift_subset_separatedPowerset P hi hj hij.ne hℱsub)
        (coordShift_subset_separatedPowerset P hi hj hij.ne h𝒢sub)
        (hcross.coordShift hij.ne) rfl
      exact ⟨ℱ', 𝒢', h1, h2, h3, h4, h5.trans (card_coordShift i j ℱ),
        h6.trans (card_coordShift i j 𝒢), h7⟩

/-- The set $A(H) = \{i \in \mathrm{Fin}\,k \mid H \cap X_i = \{v_i\}\}$ recording blocks in
which $H$ contains exactly the minimal element $v_i$. -/
def minBlockIndices {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (H : Finset α) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ H ∩ P.block i = {P.minElem hn i}

/-- Definitional unfolding of `minBlockIndices`. -/
lemma minBlockIndices_def {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (H : Finset α) :
    minBlockIndices P hn H =
      Finset.univ.filter fun i : Fin k ↦ H ∩ P.block i = {P.minElem hn i} := by rfl

/-- Membership characterization for `minBlockIndices`. -/
@[simp, grind =] lemma mem_minBlockIndices {α : Type*} [LinearOrder α] {k n : ℕ}
    {P : BlockPartition α k n} {hn : 1 ≤ n} {H : Finset α} {i : Fin k} :
    i ∈ minBlockIndices P hn H ↔ H ∩ P.block i = {P.minElem hn i} := by
  simp [minBlockIndices_def]

/-- For $H \in \mathcal{H}(n, k, \ell)$, $i \in A(H)$ holds if and only if $v_i \in H$. -/
lemma mem_minBlockIndices_iff_minElem_mem {α : Type*} [Fintype α] [LinearOrder α] {k n ℓ : ℕ}
    {P : BlockPartition α k n} {hn : 1 ≤ n} {H : Finset α}
    (hH : H ∈ separatedPowerset P ℓ) {i : Fin k} :
    i ∈ minBlockIndices P hn H ↔ P.minElem hn i ∈ H := by
  rw [mem_minBlockIndices]
  constructor
  · intro hEq
    have hmem : P.minElem hn i ∈ H ∩ P.block i := hEq ▸ mem_singleton_self _
    exact (mem_inter.mp hmem).1
  · intro hvH
    have hv : P.minElem hn i ∈ H ∩ P.block i := mem_inter.mpr ⟨hvH, P.minElem_mem hn i⟩
    have hle1 : #(H ∩ P.block i) ≤ 1 := (mem_separatedPowerset.mp hH).2 i
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using hle1)).symm

/-- For every finite set $H$, $|A(H)| \le |H|$. -/
lemma card_minBlockIndices_le {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (H : Finset α) :
    #(minBlockIndices P hn H) ≤ #H := by
  have hinj : Set.InjOn (P.minElem hn) (minBlockIndices P hn H : Set (Fin k)) :=
    (P.minElem_injective hn).injOn
  have himg : (minBlockIndices P hn H).image (P.minElem hn) ⊆ H := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    have hmem : P.minElem hn i ∈ H ∩ P.block i :=
      (mem_minBlockIndices.mp hi) ▸ mem_singleton_self _
    exact (mem_inter.mp hmem).1
  rw [← card_image_of_injOn hinj]
  exact card_le_card himg

/-- The reduced family $\mathcal{A}(\mathcal{F}) = \{A(F) \mid F \in \mathcal{F}\}$. -/
def minBlockIndicesFamily {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℱ : Finset (Finset α)) :
    Finset (Finset (Fin k)) :=
  ℱ.image (minBlockIndices P hn)

/-- Definitional unfolding of `minBlockIndicesFamily`. -/
lemma minBlockIndicesFamily_def {α : Type*} [LinearOrder α] {k n : ℕ}
    (P : BlockPartition α k n) (hn : 1 ≤ n) (ℱ : Finset (Finset α)) :
    minBlockIndicesFamily P hn ℱ = ℱ.image (minBlockIndices P hn) := by rfl

/-- Membership characterization for `minBlockIndicesFamily`. -/
@[simp, grind =] lemma mem_minBlockIndicesFamily {α : Type*} [LinearOrder α] {k n : ℕ}
    {P : BlockPartition α k n} {hn : 1 ≤ n} {ℱ : Finset (Finset α)} {A : Finset (Fin k)} :
    A ∈ minBlockIndicesFamily P hn ℱ ↔ ∃ H ∈ ℱ, minBlockIndices P hn H = A :=
  mem_image

/-- If $\mathcal{F} \subseteq \mathcal{H}(n, k, \ell)$, then $\mathcal{A}(\mathcal{F})
\subseteq \binom{\mathrm{Fin}\,k}{\le \ell}$. -/
lemma minBlockIndicesFamily_subset_powersetCardLe {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} {P : BlockPartition α k n} (hn : 1 ≤ n)
    {ℱ : Finset (Finset α)} (hℱ : ℱ ⊆ separatedPowerset P ℓ) :
    minBlockIndicesFamily P hn ℱ ⊆ powersetCardLe ℓ Finset.univ := by
  intro A hA
  rcases mem_minBlockIndicesFamily.mp hA with ⟨H, hH, rfl⟩
  rw [mem_powersetCardLe]
  exact ⟨subset_univ _,
    (card_minBlockIndices_le P hn H).trans (mem_separatedPowerset.mp (hℱ hH)).1.le⟩

private lemma exists_shift_blocks_to_min {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n) {ℱ : Finset (Finset α)}
    (hℱsub : ℱ ⊆ separatedPowerset P ℓ) (hℱsh : IsAllowedShifted P ℱ)
    (T : Finset (Fin k)) {F : Finset α} (hF : F ∈ ℱ) :
    ∃ F' ∈ ℱ,
      (∀ a ∈ T, F' ∩ P.block a ⊆ {P.minElem hn a}) ∧
      (∀ a ∉ T, F' ∩ P.block a = F ∩ P.block a) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨F, hF, fun _ h ↦ (notMem_empty _ h).elim, fun _ _ ↦ rfl⟩
  | @insert a T ha ih =>
    obtain ⟨F₁, hF₁, hT₁, hout₁⟩ := ih
    have hF₁sep := mem_separatedPowerset.mp (hℱsub hF₁)
    by_cases hsub : F₁ ∩ P.block a ⊆ {P.minElem hn a}
    · refine ⟨F₁, hF₁, fun b hb ↦ ?_, fun b hb ↦ hout₁ b fun hbT ↦ hb (mem_insert_of_mem hbT)⟩
      rcases mem_insert.mp hb with rfl | hbT
      · exact hsub
      · exact hT₁ b hbT
    · obtain ⟨x, hx, hxne⟩ := Finset.not_subset.mp hsub
      rw [mem_singleton] at hxne
      have hxF₁ : x ∈ F₁ := (mem_inter.mp hx).1
      have hxa : x ∈ P.block a := (mem_inter.mp hx).2
      have hF₁a : F₁ ∩ P.block a = {x} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simpa using hF₁sep.2 a)).symm
      have hv_not : P.minElem hn a ∉ F₁ := fun hvF ↦
        hxne ((mem_singleton.mp (hF₁a ▸ mem_inter.mpr ⟨hvF, P.minElem_mem hn a⟩)).symm)
      have hv_lt : P.minElem hn a < x :=
        lt_of_le_of_ne (P.minElem_le hn hxa) (Ne.symm hxne)
      have hshift : coordShift (P.minElem hn a) x ℱ = ℱ :=
        hℱsh (P.minElem_mem hn a) hxa hv_lt
      have hF'mem : insert (P.minElem hn a) (F₁.erase x) ∈ ℱ := by
        have hF₁' : F₁ ∈ coordShift (P.minElem hn a) x ℱ := hshift.symm ▸ hF₁
        rcases mem_coordShift.mp hF₁' with ⟨_, himp⟩ | ⟨hnot, _⟩
        · exact himp hv_not hxF₁
        · exact (hnot hF₁).elim
      refine ⟨insert (P.minElem hn a) (F₁.erase x), hF'mem, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · rcases mem_insert.mp hb with rfl | hbT
        · have her : F₁.erase x ∩ P.block b = ∅ := by
            rw [erase_inter, hF₁a, erase_singleton]
          rw [insert_inter_of_mem (P.minElem_mem hn b), her, insert_empty_eq]
        · have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hbT)
          have hv_not_b : P.minElem hn a ∉ P.block b := fun hm ↦
            Finset.disjoint_left.mp (P.pairwiseDisjoint hba) hm (P.minElem_mem hn a)
          have hx_not_b : x ∉ P.block b := fun hm ↦
            Finset.disjoint_left.mp (P.pairwiseDisjoint hba) hm hxa
          rw [insert_inter_of_notMem hv_not_b, erase_inter,
            erase_eq_of_notMem (fun hm ↦ hx_not_b (mem_inter.mp hm).2)]
          exact hT₁ b hbT
      · have hba : b ≠ a := fun hEq ↦ hb (hEq ▸ mem_insert_self _ _)
        have hv_not_b : P.minElem hn a ∉ P.block b := fun hm ↦
          Finset.disjoint_left.mp (P.pairwiseDisjoint hba) hm (P.minElem_mem hn a)
        have hx_not_b : x ∉ P.block b := fun hm ↦
          Finset.disjoint_left.mp (P.pairwiseDisjoint hba) hm hxa
        rw [insert_inter_of_notMem hv_not_b, erase_inter,
          erase_eq_of_notMem (fun hm ↦ hx_not_b (mem_inter.mp hm).2)]
        exact hout₁ b fun hbT ↦ hb (mem_insert_of_mem hbT)

/-- Reduction lemma for separated families: if $\mathcal{F} \subseteq \mathcal{H}(n, k, \ell)$
and $\mathcal{G} \subseteq \mathcal{H}(n, k, \ell')$ are cross $t$-intersecting separated
families with $\mathcal{F}$ shifted under allowed intra-block shifts ($n \ge 1$), then
$\mathcal{A}(\mathcal{F})$ and $\mathcal{A}(\mathcal{G})$ are cross $t$-intersecting. -/
theorem minBlockIndicesFamily_isCrossTIntersecting {α : Type*} [Fintype α] [LinearOrder α]
    {k n ℓ ℓ' t : ℕ} (P : BlockPartition α k n) (hn : 1 ≤ n)
    {ℱ 𝒢 : Finset (Finset α)}
    (hℱsub : ℱ ⊆ separatedPowerset P ℓ) (h𝒢sub : 𝒢 ⊆ separatedPowerset P ℓ')
    (hℱsh : IsAllowedShifted P ℱ)
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    IsCrossTIntersecting t (minBlockIndicesFamily P hn ℱ : Set (Finset (Fin k)))
      (minBlockIndicesFamily P hn 𝒢 : Set (Finset (Fin k))) := by
  rw [isCrossTIntersecting_iff]
  intro A hA B hB
  rcases mem_minBlockIndicesFamily.mp (mem_coe.mp hA) with ⟨F, hF, rfl⟩
  rcases mem_minBlockIndicesFamily.mp (mem_coe.mp hB) with ⟨G, hG, rfl⟩
  let T : Finset (Fin k) := Finset.univ \ minBlockIndices P hn G
  obtain ⟨F', hF', hTsub, hout⟩ := exists_shift_blocks_to_min P hn hℱsub hℱsh T hF
  have hinter_sub : F' ∩ G ⊆ (minBlockIndices P hn F ∩ minBlockIndices P hn G).image
      (P.minElem hn) := by
    intro z hz
    obtain ⟨hzF', hzG⟩ := mem_inter.mp hz
    obtain ⟨a, ha, _⟩ := P.exists_unique_block_of_mem z
    have haG : a ∈ minBlockIndices P hn G := by
      by_contra ha_not
      have haT : a ∈ T := mem_sdiff.mpr ⟨mem_univ _, ha_not⟩
      have hz_eq : z = P.minElem hn a := mem_singleton.mp (hTsub a haT (mem_inter.mpr ⟨hzF', ha⟩))
      have hvG : P.minElem hn a ∈ G := hz_eq ▸ hzG
      exact ha_not ((mem_minBlockIndices_iff_minElem_mem (h𝒢sub hG)).mpr hvG)
    have hGa : G ∩ P.block a = {P.minElem hn a} := mem_minBlockIndices.mp haG
    have hz_eq : z = P.minElem hn a := mem_singleton.mp (hGa ▸ mem_inter.mpr ⟨hzG, ha⟩)
    have ha_notT : a ∉ T := fun hm ↦ (mem_sdiff.mp hm).2 haG
    have hvF : P.minElem hn a ∈ F ∩ P.block a := by
      rw [← hout a ha_notT, ← hz_eq]
      exact mem_inter.mpr ⟨hzF', ha⟩
    have haF : a ∈ minBlockIndices P hn F :=
      (mem_minBlockIndices_iff_minElem_mem (hℱsub hF)).mpr (mem_inter.mp hvF).1
    exact mem_image.mpr ⟨a, mem_inter.mpr ⟨haF, haG⟩, hz_eq.symm⟩
  have hle_img : #(F' ∩ G) ≤
      #((minBlockIndices P hn F ∩ minBlockIndices P hn G).image (P.minElem hn)) :=
    card_le_card hinter_sub
  have hcard_img :
      #((minBlockIndices P hn F ∩ minBlockIndices P hn G).image (P.minElem hn)) =
        #(minBlockIndices P hn F ∩ minBlockIndices P hn G) :=
    card_image_of_injective _ (P.minElem_injective hn)
  exact (isCrossTIntersecting_iff.mp hcross hF' hG).trans (hle_img.trans_eq hcard_img)

end SeparatedAndReduction

end Papers.arxiv_2508_19723
