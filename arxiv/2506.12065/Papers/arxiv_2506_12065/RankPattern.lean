module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessie Pitsillides, "Segre Characteristic
   Equivalence", arXiv:2506.12065 (v1), https://arxiv.org/abs/2506.12065v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12065.Defs

/-!
# Theorem 1: Rank Pattern Explicitly Determines the Segre Characteristic

Formalization of Theorem 1 of *Segre Characteristic Equivalence*
(Jessie Pitsillides, `arXiv:2506.12065v1`, Section 2, lines 254–269):

- Similarity invariance of `rankPattern`, `rankPatternList`, `nullityPattern`, `nullityGrowth`,
  `jordanBlockPartitionFromRank`, `segreCharacteristic`, and `SegreEquiv`.
- Explicit evaluation on `Matrix.jordanNormalMatrix r μ hsum`: for every $\lambda \in K$ and
  $k \in \mathbb{N}$, the nullity growth $q_J(\lambda, k) = Q_J(\lambda, k+1) - Q_J(\lambda, k)$
  equals the number of Jordan blocks for $\lambda$ of size strictly greater than $k$, the
  conjugate partition `jordanBlockPartitionFromRank J lam` recovers the exact multiset of Jordan
  block sizes for $\lambda$, and
  `segreCharacteristic J = segreCharacteristicOfJordanBlocks r μ hsum hr` (directly connecting the
  rank-pattern extraction to the Jordan Canonical Form definition).
- Stabilization of `rankPattern A lam k` for $k \ge n$ over any field $K$
  (`rankPattern_eq_rankPattern_self`).
- **Theorem 1** (`segreCharacteristic_jordanNormalMatrix`,
  `segreCharacteristic_eq_segreCharacteristicOfJordanBlocks`,
  `segreCharacteristicOfJordanBlocks_eq_of_isSimilar`,
  `nullityPattern_eq_sum_min_jordanBlockPartitionFromRank`,
  `segreCharacteristic_eq_of_rankPattern_eq`, `segreCharacteristic_eq_of_rankPatternList_eq`,
  `isSimilar_iff_rankPattern_eq`, and `segreEquiv_iff_exists_eigenvalue_perm`): the rank pattern
  $R_A(\lambda)$ explicitly determines the Segre characteristic of $A$, and two matrices are Segre
  equivalent if and only if their rank patterns agree up to a bijection of eigenvalues.

## Source correspondence
- `MAIN.tex`, Section 2 (`lines 254–258`):
  Theorem 1 (*The Rank Pattern explicitly determines the Segre Characteristic*) and its
  constructive proof via nullity pattern $Q_k = n - R_k$, nullity growth pattern
  $q_k = Q_k - Q_{k-1}$, and conjugate partition.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_12065

open scoped Finset

private lemma heq_partition_of_parts_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {P₁ : m₁.Partition} {P₂ : m₂.Partition} (hp : HEq P₁.parts P₂.parts) :
    HEq P₁ P₂ := by
  subst hm
  exact heq_of_eq (Nat.Partition.ext (eq_of_heq hp))

private lemma parts_eq_of_heq_partition {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {P₁ : m₁.Partition} {P₂ : m₂.Partition} (hp : HEq P₁ P₂) :
    P₁.parts = P₂.parts := by
  subst hm
  exact congrArg Nat.Partition.parts (eq_of_heq hp)

/-! ### 1. Similarity invariance of rank, nullity, and Segre patterns -/

section SimilarityInvariance

variable {n : ℕ} {K : Type*} [Field K]

/-- Similar matrices have identical nullity patterns at every scalar $\lambda$ and power $k$. -/
theorem nullityPattern_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) (k : ℕ) :
    nullityPattern A lam k = nullityPattern B lam k := by
  rw [nullityPattern_eq_finrank_ker, nullityPattern_eq_finrank_ker]
  exact h.finrank_ker_sub_pow_eq lam k

/-- Similar matrices have identical rank patterns at every scalar $\lambda$ and power $k$. -/
theorem rankPattern_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) (k : ℕ) :
    rankPattern A lam k = rankPattern B lam k := by
  rw [rankPattern_eq_sub_nullityPattern, rankPattern_eq_sub_nullityPattern,
    nullityPattern_eq_of_isSimilar h lam k]

/-- Similar matrices have identical finite rank pattern lists. -/
theorem rankPatternList_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) :
    rankPatternList A lam = rankPatternList B lam := by
  rw [rankPatternList_def, rankPatternList_def]
  exact List.map_congr_left fun k _ ↦ rankPattern_eq_of_isSimilar h lam k

/-- Similar matrices have identical nullity growth sequences. -/
theorem nullityGrowth_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) (k : ℕ) :
    nullityGrowth A lam k = nullityGrowth B lam k := by
  rw [nullityGrowth_def, nullityGrowth_def,
    nullityPattern_eq_of_isSimilar h lam (k + 1),
    nullityPattern_eq_of_isSimilar h lam k]

/-- Similar matrices have identical nullity growth lists. -/
theorem nullityGrowthList_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) :
    nullityGrowthList A lam = nullityGrowthList B lam := by
  rw [nullityGrowthList_def, nullityGrowthList_def]
  exact List.map_congr_left fun k _ ↦ nullityGrowth_eq_of_isSimilar h lam k

/-- Similar matrices yield the same Jordan block-size partition at every $\lambda \in K$. -/
theorem jordanBlockPartitionFromRank_heq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) (lam : K) :
    HEq (jordanBlockPartitionFromRank A lam) (jordanBlockPartitionFromRank B lam) := by
  have hnull : nullityPattern A lam n = nullityPattern B lam n :=
    nullityPattern_eq_of_isSimilar h lam n
  have hlist : nullityGrowthList A lam = nullityGrowthList B lam :=
    nullityGrowthList_eq_of_isSimilar h lam
  refine heq_partition_of_parts_heq hnull ?_
  simp only [jordanBlockPartitionFromRank_def, nullityGrowthPartition_def,
    Nat.Partition.conjugate_parts, hlist]
  exact HEq.rfl

/-- Similar matrices have the same spectrum finset. -/
theorem spectrumFinset_eq_of_isSimilar {A B : Matrix (Fin n) (Fin n) K}
    (h : Matrix.IsSimilar A B) :
    spectrumFinset A = spectrumFinset B := by
  ext lam
  rw [mem_spectrumFinset, mem_spectrumFinset, h.charpoly_eq,
    nullityPattern_eq_of_isSimilar h lam n]

/-- Similar matrices over an algebraically closed field have the same Segre characteristic. -/
theorem segreCharacteristic_eq_of_isSimilar [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K} (h : Matrix.IsSimilar A B) :
    segreCharacteristic A = segreCharacteristic B := by
  refine SegreCharacteristic.ext ?_
  rw [segreCharacteristic_def, segreCharacteristic_def, spectrumFinset_eq_of_isSimilar h]
  refine Multiset.map_congr rfl fun lam _ ↦ ?_
  exact Sigma.ext (nullityPattern_eq_of_isSimilar h lam n)
    (jordanBlockPartitionFromRank_heq_of_isSimilar h lam)

/-- Similar matrices over an algebraically closed field are Segre equivalent. -/
theorem segreEquiv_of_isSimilar [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K} (h : Matrix.IsSimilar A B) :
    SegreEquiv A B :=
  segreCharacteristic_eq_of_isSimilar h

end SimilarityInvariance

/-! ### 2. Explicit rank and nullity growth formulas on Jordan normal form -/

section JordanNormalFormPatterns

variable {p n : ℕ} {K : Type*} [Field K]

/-- On `Matrix.jordanNormalMatrix r μ hsum`, the nullity pattern at $\lambda$ and power $k$ is
$\sum_{\mu_i = \lambda} \min(k, r_i)$. -/
theorem nullityPattern_jordanNormalMatrix [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (lam : K) (k : ℕ) :
    nullityPattern (Matrix.jordanNormalMatrix r μ hsum) lam k =
      ∑ i with μ i = lam, min k (r i) := by
  rw [nullityPattern_eq_finrank_ker]
  exact Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum lam k

/-- Stabilized nullity `nullityPattern (jordanNormalMatrix r μ hsum) lam n` equals the algebraic
multiplicity $\sum_{\mu_i = \lambda} r_i$. -/
theorem nullityPattern_jordanNormalMatrix_self [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (lam : K) :
    nullityPattern (Matrix.jordanNormalMatrix r μ hsum) lam n =
      ∑ i with μ i = lam, r i := by
  rw [nullityPattern_jordanNormalMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hri : r i ≤ n := by
    calc
      r i ≤ ∑ j, r j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hsum
  exact Nat.min_eq_right hri

/-- On `Matrix.jordanNormalMatrix r μ hsum`, the nullity growth $q_J(\lambda, k)$ counts the
Jordan blocks with eigenvalue $\lambda$ of size strictly greater than $k$. -/
theorem nullityGrowth_jordanNormalMatrix [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (lam : K) (k : ℕ) :
    nullityGrowth (Matrix.jordanNormalMatrix r μ hsum) lam k =
      #{i : Fin p | μ i = lam ∧ k < r i} := by
  rw [nullityGrowth_def, nullityPattern_jordanNormalMatrix, nullityPattern_jordanNormalMatrix]
  have hsplit :
      ∑ i with μ i = lam, min (k + 1) (r i) =
        (∑ i with μ i = lam, min k (r i)) + #{i : Fin p | μ i = lam ∧ k < r i} := by
    rw [Finset.card_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hμ : μ i = lam <;> by_cases hk : k < r i <;> simp [hμ, hk] <;> omega
  omega

/-- The nullity growth sequence $k \mapsto q_J(\lambda, k)$ is weakly decreasing (`Antitone`). -/
theorem antitone_nullityGrowth_jordanNormalMatrix
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (lam : K) :
    Antitone (nullityGrowth (Matrix.jordanNormalMatrix r μ hsum) lam) := by
  classical
  intro a b hab
  rw [nullityGrowth_jordanNormalMatrix, nullityGrowth_jordanNormalMatrix]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, lt_of_le_of_lt hab hi.2.2⟩

/-- For $n \le k$, the nullity growth $q_J(\lambda, k)$ vanishes because every block has size
$r_i \le n$. -/
theorem nullityGrowth_jordanNormalMatrix_eq_zero_of_ge
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (lam : K) {k : ℕ} (hk : n ≤ k) :
    nullityGrowth (Matrix.jordanNormalMatrix r μ hsum) lam k = 0 := by
  classical
  rw [nullityGrowth_jordanNormalMatrix, Finset.card_eq_zero]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
    not_lt]
  intro _
  calc
    r i ≤ ∑ j, r j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = n := hsum
    _ ≤ k := hk

private lemma getD_filter_ne_zero_map_range_of_anti {f : ℕ → ℕ} (hanti : Antitone f)
    {n : ℕ} (hzero : ∀ k, n ≤ k → f k = 0) (j : ℕ) :
    (((List.range n).map f).filter (· ≠ 0)).getD j 0 = f j := by
  have hpos_iff : ∀ k, f k ≠ 0 ↔ k < (Finset.univ.filter fun i : Fin n ↦ f i.1 ≠ 0).card := by
    intro k
    have hsub :
        Finset.univ.filter (fun i : Fin n ↦ f i.1 ≠ 0) =
          Finset.univ.filter (fun i : Fin n ↦
            i.1 < (Finset.univ.filter fun m : Fin n ↦ f m.1 ≠ 0).card) := by
      have hcard_lt : ∀ m : Fin n, f m.1 ≠ 0 →
          m.1 < (Finset.univ.filter fun i : Fin n ↦ f i.1 ≠ 0).card := by
        intro m hm
        have hsub' : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m.1) ⊆
            Finset.univ.filter (fun i : Fin n ↦ f i.1 ≠ 0) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, fun hfi ↦ hm ?_⟩
          have hle := hanti hi.2
          omega
        have hcard_le := Finset.card_le_card hsub'
        have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ i.1 ≤ m.1).card = m.1 + 1 := by
          have himg : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m.1) =
              (Finset.range (m.1 + 1)).attachFin (fun a ha ↦ by
                rw [Finset.mem_range] at ha; omega) := by
            ext ⟨a, ha⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
            exact Nat.lt_succ_iff.symm
          rw [himg, Finset.card_attachFin, Finset.card_range]
        omega
      ext m
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · intro hm
        exact ⟨Finset.mem_univ m, hcard_lt m hm.2⟩
      · intro hm
        by_contra hnot
        simp only [Finset.mem_univ, true_and, not_not] at hnot
        have hle_m : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ f i.1 ≠ 0), i.1 < m.1 := by
          intro i hi
          rw [Finset.mem_filter] at hi
          by_contra hge
          push Not at hge
          have := hanti hge
          omega
        have hsub'' : Finset.univ.filter (fun i : Fin n ↦ f i.1 ≠ 0) ⊆
            Finset.univ.filter (fun i : Fin n ↦ i.1 < m.1) := by
          intro i hi
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ i, hle_m i hi⟩
        have hcard_le := Finset.card_le_card hsub''
        have hcard_lt' : (Finset.univ.filter fun i : Fin n ↦ i.1 < m.1).card ≤ m.1 := by
          have himg : Finset.univ.filter (fun i : Fin n ↦ i.1 < m.1) ⊆
              (Finset.range m.1).attachFin (fun a ha ↦ by
                rw [Finset.mem_range] at ha; omega) := by
            intro ⟨a, ha⟩ hmem
            rw [Finset.mem_filter] at hmem
            simp [hmem.2]
          exact (Finset.card_le_card himg).trans (by simp)
        omega
    by_cases hk : k < n
    · have hmem := Finset.ext_iff.mp hsub ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    · push Not at hk
      rw [hzero k hk]
      simp only [ne_eq, not_true_eq_false, false_iff, not_lt]
      have hle_n : (Finset.univ.filter fun i : Fin n ↦ f i.1 ≠ 0).card ≤ n := by
        calc
          (Finset.univ.filter fun i : Fin n ↦ f i.1 ≠ 0).card ≤
              (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      exact hle_n.trans hk
  let c := (Finset.univ.filter fun i : Fin n ↦ f i.1 ≠ 0).card
  have hprefix :
      ((List.range n).map f).filter (· ≠ 0) = (List.range c).map f := by
    have hc_le : c ≤ n := by
      calc
        c ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc_le
    have hrng : List.range n = List.range c ++ (List.range d).map (fun x ↦ c + x) := by
      rw [hd, List.range_add]
    rw [hrng, List.map_append, List.filter_append]
    have hleft : ((List.range c).map f).filter (· ≠ 0) = (List.range c).map f := by
      rw [List.filter_eq_self]
      intro y hy
      rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      exact decide_eq_true ((hpos_iff k).mpr hk)
    have hright : (((List.range d).map (fun x ↦ c + x)).map f).filter (· ≠ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      simp only [decide_eq_true_eq, not_not]
      by_contra hne
      have hlt := (hpos_iff (c + x)).mp hne
      omega
    rw [hleft, hright, List.append_nil]
  rw [hprefix]
  by_cases hj : j < c
  · simp [List.getD_eq_getElem?_getD, hj]
  · push Not at hj
    have hfj : f j = 0 := by
      by_contra hne
      have hlt := (hpos_iff j).mp hne
      omega
    rw [hfj, List.getD_eq_default]
    simp [hj]

private lemma sum_list_filter_ne_zero (l : List ℕ) :
    (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases ha : a = 0
      · simp [ha]
        simpa using ih
      · simp [ha]
        simpa using ih

/-- **Core step of Theorem 1 on Jordan Normal Form**: the conjugate of the nullity growth
partition `jordanBlockPartitionFromRank (jordanNormalMatrix r μ hsum) lam` has parts equal to the
multiset of Jordan block sizes `r i` with eigenvalue `μ i = lam`. -/
theorem jordanBlockPartitionFromRank_jordanNormalMatrix_parts [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) (lam : K) :
    (jordanBlockPartitionFromRank (Matrix.jordanNormalMatrix r μ hsum) lam).parts =
      (Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r := by
  let J := Matrix.jordanNormalMatrix r μ hsum
  let Q := Nat.Partition.ofSums (nullityPattern J lam n)
    ((Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r)
    (by
      rw [nullityPattern_jordanNormalMatrix_self]
      rfl)
  have hQ_parts :
      Q.parts = (Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r := by
    simp only [Q, Nat.Partition.ofSums]
    rw [Multiset.filter_eq_self]
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (hr i).ne'
  rw [← hQ_parts]
  refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
  rw [jordanBlockPartitionFromRank_def, Nat.Partition.count_conjugate_succ, hQ_parts]
  have hsort :
      (nullityGrowthPartition J lam).parts.sort (· ≥ ·) =
        (nullityGrowthList J lam).filter (· ≠ 0) := by
    have hpos : ∀ x ∈ (nullityGrowthList J lam).filter (· ≠ 0), 0 < x := by
      intro x hx
      rw [List.mem_filter] at hx
      have hne : x ≠ 0 := of_decide_eq_true hx.2
      exact Nat.pos_of_ne_zero hne
    have hsorted : ((nullityGrowthList J lam).filter (· ≠ 0)).SortedGE := by
      refine (List.Pairwise.filter _ ?_).sortedGE
      rw [nullityGrowthList_def]
      refine List.pairwise_map.mpr ?_
      refine List.pairwise_lt_range.imp fun {a b} hab ↦ ?_
      exact antitone_nullityGrowth_jordanNormalMatrix r μ hsum lam (Nat.le_of_lt hab)
    have hsum' : ((nullityGrowthList J lam).filter (· ≠ 0)).sum = nullityPattern J lam n := by
      rw [sum_list_filter_ne_zero]
      exact sum_nullityGrowthList J lam
    have hof :
        Nat.Partition.ofList ((nullityGrowthList J lam).filter (· ≠ 0)) hsum' =
          nullityGrowthPartition J lam := by
      ext
      rw [nullityGrowthPartition_def, Nat.Partition.ofList_parts_of_pos _ hpos,
        Nat.Partition.ofList_parts]
    rw [← hof]
    exact Nat.Partition.sort_ofList_of_sortedGE_pos _ hpos hsorted hsum'
  rw [hsort, nullityGrowthList_def,
    getD_filter_ne_zero_map_range_of_anti
      (antitone_nullityGrowth_jordanNormalMatrix r μ hsum lam)
      (fun m hm ↦ nullityGrowth_jordanNormalMatrix_eq_zero_of_ge r μ hsum lam hm) k,
    getD_filter_ne_zero_map_range_of_anti
      (antitone_nullityGrowth_jordanNormalMatrix r μ hsum lam)
      (fun m hm ↦ nullityGrowth_jordanNormalMatrix_eq_zero_of_ge r μ hsum lam hm) (k + 1),
    nullityGrowth_jordanNormalMatrix, nullityGrowth_jordanNormalMatrix]
  have hsplit :
      #{i : Fin p | μ i = lam ∧ k < r i} =
        #{i : Fin p | μ i = lam ∧ r i = k + 1} + #{i : Fin p | μ i = lam ∧ k + 1 < r i} := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hμ : μ i = lam <;> by_cases h1 : k < r i <;> by_cases h2 : r i = k + 1 <;>
      by_cases h3 : k + 1 < r i <;> simp [hμ, h1, h2, h3] <;> omega
  have hcount :
      ((Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r).count (k + 1) =
        #{i : Fin p | μ i = lam ∧ r i = k + 1} := by
    rw [Multiset.count_map]
    change #((Finset.univ.filter fun i : Fin p ↦ μ i = lam).filter fun a ↦ k + 1 = r a) =
      #{i : Fin p | μ i = lam ∧ r i = k + 1}
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hμ : μ i = lam <;> by_cases hrk : r i = k + 1 <;> simp [hμ, hrk, eq_comm]
  omega

private lemma spectrumFinset_jordanNormalMatrix [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    spectrumFinset (Matrix.jordanNormalMatrix r μ hsum) = Finset.univ.image μ := by
  ext lam
  rw [mem_spectrumFinset, Finset.mem_image, nullityPattern_jordanNormalMatrix_self]
  constructor
  · rintro ⟨_, hpos⟩
    rw [Finset.sum_pos_iff] at hpos
    rcases hpos with ⟨i, hi, _⟩
    exact ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
        Matrix.charpoly_of_isUpperTriangular _
          (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum),
        Polynomial.eval_prod]
      refine Finset.prod_eq_zero (i := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
        (Finset.mem_univ _) ?_
      have hdiag : Matrix.jordanNormalMatrix r μ hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)) = μ i := by
        rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply]
        simp
      simp [hdiag]
    · exact Finset.sum_pos (fun j _ ↦ hr j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- **Direct non-circular bridge for Theorem 1 on Jordan Normal Form**: the Segre characteristic
computed from the rank pattern of `Matrix.jordanNormalMatrix r μ hsum` equals the Segre
characteristic read directly from the Jordan blocks `(r, μ)`. -/
theorem segreCharacteristic_jordanNormalMatrix [IsAlgClosed K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    segreCharacteristic (Matrix.jordanNormalMatrix r μ hsum) =
      segreCharacteristicOfJordanBlocks r μ hsum hr := by
  classical
  refine SegreCharacteristic.ext ?_
  rw [segreCharacteristic_def, segreCharacteristicOfJordanBlocks_parts,
    spectrumFinset_jordanNormalMatrix r μ hsum hr]
  refine Multiset.map_congr rfl fun lam _ ↦ ?_
  have hnull : nullityPattern (Matrix.jordanNormalMatrix r μ hsum) lam n =
      ∑ i with μ i = lam, r i :=
    nullityPattern_jordanNormalMatrix_self r μ hsum lam
  refine Sigma.ext hnull ?_
  refine heq_partition_of_parts_heq hnull ?_
  rw [jordanBlockPartitionFromRank_jordanNormalMatrix_parts r μ hsum hr lam]
  have hof : (Nat.Partition.ofSums (∑ i with μ i = lam, r i)
      ((Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r) rfl).parts =
      (Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r := by
    simp only [Nat.Partition.ofSums]
    rw [Multiset.filter_eq_self]
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (hr i).ne'
  rw [hof]

/-- For any matrix similar to `Matrix.jordanNormalMatrix r μ hsum`, its rank-pattern Segre
characteristic equals the Segre characteristic read directly from the Jordan blocks `(r, μ)`. -/
theorem segreCharacteristic_eq_segreCharacteristicOfJordanBlocks [IsAlgClosed K]
    {A : Matrix (Fin n) (Fin n) K} (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n)
    (hr : ∀ i, 0 < r i) (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum)) :
    segreCharacteristic A = segreCharacteristicOfJordanBlocks r μ hsum hr :=
  (segreCharacteristic_eq_of_isSimilar hsim).trans
    (segreCharacteristic_jordanNormalMatrix r μ hsum hr)

end JordanNormalFormPatterns

/-! ### 3. Theorem 1: Rank pattern explicitly determines Segre characteristic and similarity -/

section TheoremOne

variable {n : ℕ} {K : Type*} [Field K]

/-- Uniqueness of the Jordan-block Segre characteristic across similar Jordan normal forms. -/
theorem segreCharacteristicOfJordanBlocks_eq_of_isSimilar [IsAlgClosed K] {p₁ p₂ : ℕ}
    (r₁ : Fin p₁ → ℕ) (μ₁ : Fin p₁ → K) (hsum₁ : ∑ i, r₁ i = n) (hr₁ : ∀ i, 0 < r₁ i)
    (r₂ : Fin p₂ → ℕ) (μ₂ : Fin p₂ → K) (hsum₂ : ∑ j, r₂ j = n) (hr₂ : ∀ j, 0 < r₂ j)
    (hsim : Matrix.IsSimilar (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)
      (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂)) :
    segreCharacteristicOfJordanBlocks r₁ μ₁ hsum₁ hr₁ =
      segreCharacteristicOfJordanBlocks r₂ μ₂ hsum₂ hr₂ := by
  rw [← segreCharacteristic_jordanNormalMatrix r₁ μ₁ hsum₁ hr₁,
    ← segreCharacteristic_jordanNormalMatrix r₂ μ₂ hsum₂ hr₂]
  exact segreCharacteristic_eq_of_isSimilar hsim

/-- Reconstruction of the nullity pattern from the extracted Jordan block-size partition:
$Q_A(\lambda, k) = \sum_{r \in \pi_A(\lambda)} \min(k, r)$. -/
theorem nullityPattern_eq_sum_min_jordanBlockPartitionFromRank [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityPattern A lam k = ((jordanBlockPartitionFromRank A lam).parts.map (min k)).sum := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  have hparts : (jordanBlockPartitionFromRank A lam).parts =
      (jordanBlockPartitionFromRank (Matrix.jordanNormalMatrix r μ hsum) lam).parts :=
    parts_eq_of_heq_partition (nullityPattern_eq_of_isSimilar hsim lam n)
      (jordanBlockPartitionFromRank_heq_of_isSimilar hsim lam)
  rw [nullityPattern_eq_of_isSimilar hsim lam k, nullityPattern_jordanNormalMatrix,
    hparts, jordanBlockPartitionFromRank_jordanNormalMatrix_parts r μ hsum hr lam,
    Multiset.map_map]
  rfl

/-- Stabilization of the rank pattern for $n \le k$: $R_A(\lambda, k) = R_A(\lambda, n)$ for every
$k \ge n$ over any field $K$. -/
theorem rankPattern_eq_rankPattern_self
    (A : Matrix (Fin n) (Fin n) K) (lam : K) {k : ℕ} (hk : n ≤ k) :
    rankPattern A lam k = rankPattern A lam n := by
  have hex : ∃ m ≤ n, rankPattern A lam m = rankPattern A lam (m + 1) := by
    by_contra hno
    push Not at hno
    have hstep : ∀ m ≤ n, nullityPattern A lam m + 1 ≤ nullityPattern A lam (m + 1) := by
      intro m hm
      have hne := hno m hm
      have hmono := nullityPattern_mono A lam (Nat.le_add_right m 1)
      have hr0 := rankPattern_eq_sub_nullityPattern A lam m
      have hr1 := rankPattern_eq_sub_nullityPattern A lam (m + 1)
      have hle0 := nullityPattern_le A lam m
      have hle1 := nullityPattern_le A lam (m + 1)
      omega
    have hgrow : ∀ j ≤ n + 1, j ≤ nullityPattern A lam j := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
          have hj_le : j ≤ n := Nat.le_of_succ_le_succ hj
          have h1 := ih (Nat.le_trans hj_le (Nat.le_add_right n 1))
          have h2 := hstep j hj_le
          omega
    have hcontra := hgrow (n + 1) le_rfl
    have hle := nullityPattern_le A lam (n + 1)
    omega
  obtain ⟨m, hm, hstab⟩ := hex
  rw [rankPattern_eq_of_stabilizes A lam hstab (hm.trans hk),
    rankPattern_eq_of_stabilizes A lam hstab hm]

/-- Two matrices over an algebraically closed field $K$ with identical rank patterns for all
$\lambda \in K$ and $k \le n$ are similar (`Matrix.IsSimilar`). -/
theorem isSimilar_of_rankPattern_eq [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K}
    (hrk : ∀ lam : K, ∀ k ≤ n, rankPattern A lam k = rankPattern B lam k) :
    Matrix.IsSimilar A B := by
  classical
  obtain ⟨p₁, r₁, μ₁, hsum₁, hr₁, hsim₁⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨p₂, r₂, μ₂, hsum₂, hr₂, hsim₂⟩ := Matrix.exists_isSimilar_jordanNormalMatrix B
  refine hsim₁.trans (Matrix.IsSimilar.trans ?_ hsim₂.symm)
  rw [Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv hsum₁ hsum₂ hr₁ hr₂]
  have hker (lam : K) (k : ℕ) :
      ∑ i with μ₁ i = lam, min k (r₁ i) = ∑ j with μ₂ j = lam, min k (r₂ j) := by
    rw [← nullityPattern_jordanNormalMatrix r₁ μ₁ hsum₁ lam k,
      ← nullityPattern_jordanNormalMatrix r₂ μ₂ hsum₂ lam k,
      ← nullityPattern_eq_of_isSimilar hsim₁ lam k,
      ← nullityPattern_eq_of_isSimilar hsim₂ lam k,
      nullityPattern_def, nullityPattern_def]
    by_cases hk : k ≤ n
    · rw [hrk lam k hk]
    · push Not at hk
      rw [rankPattern_eq_rankPattern_self A lam (Nat.le_of_lt hk),
        rankPattern_eq_rankPattern_self B lam (Nat.le_of_lt hk),
        hrk lam n le_rfl]
  have hcount_gt (lam : K) (k : ℕ) :
      #{i : Fin p₁ | μ₁ i = lam ∧ k < r₁ i} = #{j : Fin p₂ | μ₂ j = lam ∧ k < r₂ j} := by
    rw [← nullityGrowth_jordanNormalMatrix r₁ μ₁ hsum₁ lam k,
      ← nullityGrowth_jordanNormalMatrix r₂ μ₂ hsum₂ lam k,
      nullityGrowth_def, nullityGrowth_def,
      nullityPattern_jordanNormalMatrix, nullityPattern_jordanNormalMatrix,
      nullityPattern_jordanNormalMatrix, nullityPattern_jordanNormalMatrix,
      hker lam (k + 1), hker lam k]
  have hcount_succ (lam : K) (k : ℕ) :
      #{i : Fin p₁ | μ₁ i = lam ∧ r₁ i = k + 1} = #{j : Fin p₂ | μ₂ j = lam ∧ r₂ j = k + 1} := by
    have hsplit {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → K) :
        #{i : Fin p | μ i = lam ∧ k < r i} =
          #{i : Fin p | μ i = lam ∧ r i = k + 1} + #{i : Fin p | μ i = lam ∧ k + 1 < r i} := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μ i = lam <;> by_cases h1 : k < r i <;> by_cases h2 : r i = k + 1 <;>
        by_cases h3 : k + 1 < r i <;> simp [hμ, h1, h2, h3] <;> omega
    have h1 := hsplit r₁ μ₁
    have h2 := hsplit r₂ μ₂
    rw [hcount_gt lam k, hcount_gt lam (k + 1)] at h1
    omega
  have hcard (a : ℕ × K) :
      Fintype.card {i : Fin p₁ // (r₁ i, μ₁ i) = a} =
        Fintype.card {j : Fin p₂ // (r₂ j, μ₂ j) = a} := by
    rcases a with ⟨m, lam⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases m with _ | k
    · simp only [Prod.mk.injEq, and_comm]
      have h1 : Finset.univ.filter (fun i : Fin p₁ ↦ μ₁ i = lam ∧ r₁ i = 0) = ∅ := by
        ext i; simp [(hr₁ i).ne']
      have h2 : Finset.univ.filter (fun j : Fin p₂ ↦ μ₂ j = lam ∧ r₂ j = 0) = ∅ := by
        ext j; simp [(hr₂ j).ne']
      rw [h1, h2]
      rfl
    · simpa only [Prod.mk.injEq, and_comm] using hcount_succ lam k
  refine ⟨Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a), fun i ↦ ?_⟩
  have hfib := Equiv.ofFiberEquiv_map (fun a ↦ Fintype.equivOfCardEq (hcard a)) i
  exact Prod.ext_iff.mp hfib

/-- **Characterization of matrix similarity via rank patterns**: two matrices $A, B \in M_n(K)$
over an algebraically closed field $K$ are similar if and only if they have identical rank
patterns for all $\lambda \in K$ and $k \le n$. -/
theorem isSimilar_iff_rankPattern_eq [IsAlgClosed K]
    (A B : Matrix (Fin n) (Fin n) K) :
    Matrix.IsSimilar A B ↔ ∀ lam : K, ∀ k ≤ n, rankPattern A lam k = rankPattern B lam k :=
  ⟨fun h lam k _ ↦ rankPattern_eq_of_isSimilar h lam k, isSimilar_of_rankPattern_eq⟩

/-- **Characterization of matrix similarity via finite rank pattern lists**: two matrices
$A, B \in M_n(K)$ over an algebraically closed field $K$ are similar if and only if
`rankPatternList A lam = rankPatternList B lam` for all $\lambda \in K$. -/
theorem isSimilar_iff_rankPatternList_eq [IsAlgClosed K]
    (A B : Matrix (Fin n) (Fin n) K) :
    Matrix.IsSimilar A B ↔ ∀ lam : K, rankPatternList A lam = rankPatternList B lam := by
  rw [isSimilar_iff_rankPattern_eq]
  constructor
  · intro h lam
    rw [rankPatternList_def, rankPatternList_def]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [List.mem_range] at hk
    exact h lam k (Nat.le_of_lt_succ hk)
  · intro h lam k hk
    have hlist := h lam
    rw [rankPatternList_def, rankPatternList_def] at hlist
    have hget := congrArg (fun l ↦ l.getD k 0) hlist
    have hlt : k < n + 1 := Nat.lt_succ_of_le hk
    simpa [List.getD_eq_getElem?_getD, hlt] using hget

/-- The rank pattern explicitly determines the Segre characteristic of $A \in M_n(K)$: if
$A, B \in M_n(K)$ have the same rank patterns for all $\lambda \in K$ and $k \le n$, then
`segreCharacteristic A = segreCharacteristic B` (`SegreEquiv A B`). -/
theorem segreCharacteristic_eq_of_rankPattern_eq [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K}
    (hrk : ∀ lam : K, ∀ k ≤ n, rankPattern A lam k = rankPattern B lam k) :
    segreCharacteristic A = segreCharacteristic B :=
  segreCharacteristic_eq_of_isSimilar (isSimilar_of_rankPattern_eq hrk)

/-- Finite rank pattern list form: if `rankPatternList A lam = rankPatternList B lam` for all
$\lambda \in K$, then `segreCharacteristic A = segreCharacteristic B`. -/
theorem segreCharacteristic_eq_of_rankPatternList_eq [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K}
    (hrk : ∀ lam : K, rankPatternList A lam = rankPatternList B lam) :
    segreCharacteristic A = segreCharacteristic B :=
  segreCharacteristic_eq_of_isSimilar ((isSimilar_iff_rankPatternList_eq A B).mpr hrk)

private lemma nullityPattern_eq_zero_of_not_mem_spectrumFinset [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K) {lam : K} (hlam : lam ∉ spectrumFinset A) :
    nullityPattern A lam n = 0 := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  rw [spectrumFinset_eq_of_isSimilar hsim,
    spectrumFinset_jordanNormalMatrix r μ hsum hr] at hlam
  rw [nullityPattern_eq_of_isSimilar hsim lam n, nullityPattern_jordanNormalMatrix_self]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact False.elim (hlam (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩))

/-- Eigenvalue-relabeling invariance: if two matrices $A, B \in M_n(K)$ have the same rank
patterns up to a bijection $\sigma : K \simeq K$ of eigenvalues, then they have the same Segre
characteristic (`SegreEquiv A B`). -/
theorem segreEquiv_of_exists_eigenvalue_perm [IsAlgClosed K]
    {A B : Matrix (Fin n) (Fin n) K}
    (hperm : ∃ σ : K ≃ K, ∀ lam : K, ∀ k ≤ n, rankPattern B (σ lam) k = rankPattern A lam k) :
    SegreEquiv A B := by
  classical
  obtain ⟨σ, hσ⟩ := hperm
  obtain ⟨p, r, μ, hsum, hr, hsimA⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  let B' := Matrix.jordanNormalMatrix r (fun i ↦ σ (μ i)) hsum
  have hsimB' : Matrix.IsSimilar B B' := by
    rw [isSimilar_iff_rankPattern_eq]
    intro lam k hk
    have hpre : lam = σ (σ.symm lam) := (σ.apply_symm_apply lam).symm
    rw [hpre, hσ (σ.symm lam) k hk, rankPattern_eq_of_isSimilar hsimA (σ.symm lam) k,
      rankPattern_eq_sub_nullityPattern, rankPattern_eq_sub_nullityPattern]
    congr 1
    rw [nullityPattern_jordanNormalMatrix, nullityPattern_jordanNormalMatrix]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [Equiv.eq_symm_apply]
  rw [segreEquiv_iff, segreCharacteristic_eq_of_isSimilar hsimA,
    segreCharacteristic_eq_of_isSimilar hsimB']
  refine SegreCharacteristic.ext ?_
  rw [segreCharacteristic_def, segreCharacteristic_def,
    spectrumFinset_jordanNormalMatrix r μ hsum hr,
    spectrumFinset_jordanNormalMatrix r (fun i ↦ σ (μ i)) hsum hr]
  have himg : (Finset.univ.image fun i ↦ σ (μ i)) = (Finset.univ.image μ).map σ.toEmbedding := by
    ext lam
    simp [Equiv.eq_symm_apply]
  rw [himg, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun lam _ ↦ ?_
  dsimp only [Function.comp_apply, Equiv.coe_toEmbedding]
  have hnull_eq :
      nullityPattern (Matrix.jordanNormalMatrix r μ hsum) lam n = nullityPattern B' (σ lam) n := by
    rw [nullityPattern_jordanNormalMatrix_self, nullityPattern_jordanNormalMatrix_self]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [σ.injective.eq_iff]
  refine Sigma.ext hnull_eq ?_
  have hpartsA := jordanBlockPartitionFromRank_jordanNormalMatrix_parts r μ hsum hr lam
  have hpartsB' :=
    jordanBlockPartitionFromRank_jordanNormalMatrix_parts r (fun i ↦ σ (μ i)) hsum hr (σ lam)
  have hfilt :
      (Finset.univ.filter fun i : Fin p ↦ μ i = lam) =
        (Finset.univ.filter fun i : Fin p ↦ σ (μ i) = σ lam) := by
    ext i
    simp [σ.injective.eq_iff]
  rw [hfilt] at hpartsA
  refine heq_partition_of_parts_heq hnull_eq ?_
  rw [hpartsA, hpartsB']

/-- Full characterization of Segre equivalence via rank patterns: two matrices $A, B \in M_n(K)$
over an algebraically closed field $K$ are Segre equivalent if and only if their rank patterns
agree up to a bijection $\sigma : K \simeq K$ of eigenvalues. -/
theorem segreEquiv_iff_exists_eigenvalue_perm [IsAlgClosed K]
    (A B : Matrix (Fin n) (Fin n) K) :
    SegreEquiv A B ↔
      ∃ σ : K ≃ K, ∀ lam : K, ∀ k ≤ n, rankPattern B (σ lam) k = rankPattern A lam k := by
  refine ⟨fun hAB ↦ ?_, segreEquiv_of_exists_eigenvalue_perm⟩
  classical
  let sA : Finset K := spectrumFinset A
  let sB : Finset K := spectrumFinset B
  let fA : K → Σ m : ℕ, Nat.Partition m := fun lam ↦
    ⟨nullityPattern A lam n, jordanBlockPartitionFromRank A lam⟩
  let fB : K → Σ m : ℕ, Nat.Partition m := fun lam ↦
    ⟨nullityPattern B lam n, jordanBlockPartitionFromRank B lam⟩
  have hparts : sA.val.map fA = sB.val.map fB := by
    have h := congrArg SegreCharacteristic.parts hAB
    simpa only [segreCharacteristic_def] using h
  have hcard_fib (x : Σ m : ℕ, Nat.Partition m) :
      Fintype.card {a : sA // fA a.1 = x} = Fintype.card {b : sB // fB b.1 = x} := by
    have hcount := congrArg (fun M ↦ Multiset.count x M) hparts
    rw [Multiset.count_map, Multiset.count_map] at hcount
    have hsub (s : Finset K) (f : K → Σ m : ℕ, Nat.Partition m) :
        Fintype.card {a : s // f a.1 = x} = Multiset.card (s.val.filter fun a ↦ x = f a) := by
      rw [Fintype.card_subtype]
      have hcard_eq : (Finset.univ.filter fun a : s ↦ f a.1 = x).card =
          (s.filter fun a ↦ x = f a).card := by
        refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          exact ⟨a.2, ha.2.symm⟩
        · intro a₁ _ a₂ _ h
          exact Subtype.ext h
        · intro b hb
          rw [Finset.mem_filter] at hb
          exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2.symm⟩, rfl⟩
      rw [hcard_eq]
      rfl
    rw [hsub sA fA, hsub sB fB, hcount]
  let e : sA ≃ sB := Equiv.ofFiberEquiv fun x ↦ Fintype.equivOfCardEq (hcard_fib x)
  have he_map (a : sA) : fB (e a).1 = fA a.1 :=
    Equiv.ofFiberEquiv_map (fun x ↦ Fintype.equivOfCardEq (hcard_fib x)) a
  let U : Finset K := sA ∪ sB
  have hs_card : sA.card = sB.card := by
    have hc := congrArg Multiset.card hparts
    simpa only [Multiset.card_map, Finset.card_val] using hc
  have hdiff_card : Fintype.card {x : K // x ∈ U \ sA} = Fintype.card {y : K // y ∈ U \ sB} := by
    rw [Fintype.card_coe, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_union_left : sA ⊆ U),
      Finset.card_sdiff_of_subset (Finset.subset_union_right : sB ⊆ U), hs_card]
  let e' : {x : K // x ∈ U \ sA} ≃ {y : K // y ∈ U \ sB} := Fintype.equivOfCardEq hdiff_card
  let σ : K ≃ K :=
    { toFun := fun x ↦
        if hA : x ∈ sA then (e ⟨x, hA⟩).1
        else if hU : x ∈ U then (e' ⟨x, Finset.mem_sdiff.mpr ⟨hU, hA⟩⟩).1
        else x
      invFun := fun y ↦
        if hB : y ∈ sB then (e.symm ⟨y, hB⟩).1
        else if hU : y ∈ U then (e'.symm ⟨y, Finset.mem_sdiff.mpr ⟨hU, hB⟩⟩).1
        else y
      left_inv := fun x ↦ by
        by_cases hA : x ∈ sA
        · have hB : (e ⟨x, hA⟩).1 ∈ sB := (e ⟨x, hA⟩).2
          simp [hA, hB]
        · by_cases hU : x ∈ U
          · have hmem := Finset.mem_sdiff.mp (e' ⟨x, Finset.mem_sdiff.mpr ⟨hU, hA⟩⟩).2
            simp [hA, hU, hmem.1, hmem.2]
          · have hB : x ∉ sB := fun hx ↦ hU (Finset.mem_union_right sA hx)
            simp [hA, hU, hB]
      right_inv := fun y ↦ by
        by_cases hB : y ∈ sB
        · have hA : (e.symm ⟨y, hB⟩).1 ∈ sA := (e.symm ⟨y, hB⟩).2
          simp [hB, hA]
        · by_cases hU : y ∈ U
          · have hmem := Finset.mem_sdiff.mp (e'.symm ⟨y, Finset.mem_sdiff.mpr ⟨hU, hB⟩⟩).2
            simp [hB, hU, hmem.1, hmem.2]
          · have hA : y ∉ sA := fun hy ↦ hU (Finset.mem_union_left sB hy)
            simp [hB, hU, hA] }
  refine ⟨σ, fun lam k hk ↦ ?_⟩
  rw [rankPattern_eq_sub_nullityPattern, rankPattern_eq_sub_nullityPattern]
  congr 1
  by_cases hA : lam ∈ sA
  · have hσ_eq : σ lam = (e ⟨lam, hA⟩).1 := by simp [σ, hA]
    have hf_eq : fB (σ lam) = fA lam := by
      rw [hσ_eq]
      exact he_map ⟨lam, hA⟩
    have hnull_eq : nullityPattern B (σ lam) n = nullityPattern A lam n :=
      congrArg Sigma.fst hf_eq
    have hpart_heq :
        HEq (jordanBlockPartitionFromRank B (σ lam)) (jordanBlockPartitionFromRank A lam) := by
      exact (Sigma.ext_iff.mp hf_eq).2
    have hpart_eq :
        (jordanBlockPartitionFromRank B (σ lam)).parts =
          (jordanBlockPartitionFromRank A lam).parts :=
      parts_eq_of_heq_partition hnull_eq hpart_heq
    rw [nullityPattern_eq_sum_min_jordanBlockPartitionFromRank B (σ lam) k,
      nullityPattern_eq_sum_min_jordanBlockPartitionFromRank A lam k, hpart_eq]
  · have hB : σ lam ∉ sB := by
      by_cases hU : lam ∈ U
      · have hσ_eq : σ lam = (e' ⟨lam, Finset.mem_sdiff.mpr ⟨hU, hA⟩⟩).1 := by
          simp [σ, hA, hU]
        rw [hσ_eq]
        exact (Finset.mem_sdiff.mp (e' ⟨lam, Finset.mem_sdiff.mpr ⟨hU, hA⟩⟩).2).2
      · have hσ_eq : σ lam = lam := by
          simp [σ, hA, hU]
        rw [hσ_eq]
        exact fun hmem ↦ hU (Finset.mem_union_right sA hmem)
    have hA0 : nullityPattern A lam n = 0 :=
      nullityPattern_eq_zero_of_not_mem_spectrumFinset A hA
    have hB0 : nullityPattern B (σ lam) n = 0 :=
      nullityPattern_eq_zero_of_not_mem_spectrumFinset B hB
    have hA_le : nullityPattern A lam k ≤ nullityPattern A lam n := nullityPattern_mono A lam hk
    have hB_le : nullityPattern B (σ lam) k ≤ nullityPattern B (σ lam) n :=
      nullityPattern_mono B (σ lam) hk
    omega

end TheoremOne

end Papers.arxiv_2506_12065
