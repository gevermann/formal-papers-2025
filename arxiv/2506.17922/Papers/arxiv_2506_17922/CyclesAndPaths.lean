module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17922.Defs

import Mathlib.Tactic.FinCases

/-!
# Total Vertex Irregularity Strength of Cycles and Paths

Formalization of the $\{1, s\}$-segment edge labeling construction on cycle graphs and the exact
total vertex irregularity strength of cycle graphs $C_n$ and path graphs $P_n$, corresponding to
Section 3.1 of Aleams Barra, *A Unified Approach to Total Vertex Irregularity Strength*
(`arXiv:2506.17922`), formalized under standard Lean axioms.

## Main declarations

- **Cyclic $\{1, s\}$-segment edge labeling and bucket API** (reused for wheels and 2-regular
  graphs):
  `Papers.arxiv_2506_17922.cycleSegmentVal`,
  `Papers.arxiv_2506_17922.cycleSegmentEdge`,
  `Papers.arxiv_2506_17922.cycleSegmentEdge_symm`,
  `Papers.arxiv_2506_17922.cycleSegmentEdgeLabeling`,
  `Papers.arxiv_2506_17922.isOneSEdgeLabeling_cycleSegmentEdge`,
  `Papers.arxiv_2506_17922.cycleBucket2`,
  `Papers.arxiv_2506_17922.cycleBucketMid`,
  `Papers.arxiv_2506_17922.cycleBucket2s`,
  `Papers.arxiv_2506_17922.cycleBucket_cover`,
  `Papers.arxiv_2506_17922.cycleBucket_disjoint_two_mid`,
  `Papers.arxiv_2506_17922.cycleBucket_disjoint_two_twoS`,
  `Papers.arxiv_2506_17922.cycleBucket_disjoint_mid_twoS`,
  `Papers.arxiv_2506_17922.cycleBucket2_card`,
  `Papers.arxiv_2506_17922.cycleBucketMid_card`,
  `Papers.arxiv_2506_17922.cycleBucket2s_card`,
  `Papers.arxiv_2506_17922.cycleBucket_weightedDegree_two`,
  `Papers.arxiv_2506_17922.cycleBucket_weightedDegree_mid`,
  `Papers.arxiv_2506_17922.cycleBucket_weightedDegree_twoS`,
  `Papers.arxiv_2506_17922.exists_cycleGraph_oneS_edgeLabeling_triple`.
- **Total vertex irregularity strength of cycle graphs $C_n$**:
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_cycleGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_cycleGraph_nat`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_cycleGraph_one`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_cycleGraph_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_cycleGraph_pos`.
- **Total vertex irregularity strength of path graphs $P_n$ and $n = 2$ boundary analysis**:
  `Papers.arxiv_2506_17922.minDegree_pathGraph`,
  `Papers.arxiv_2506_17922.maxDegree_pathGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph_nat`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph_one`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_pathGraph_two_ne`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`, Section 3.1
(lines 245–364):
- Lines 249–318: $\mathrm{tvs}(C_n) = \lceil (n + 2) / 3 \rceil$ for $n \ge 3$
  (and also $n = 1, 2$), proved via the $\{1, s\}$-segment edge labeling and bucket extension.
- Lines 320–364: $\mathrm{tvs}(P_n) = \lceil (n + 1) / 3 \rceil$ for $n \ge 3$ (and $n = 1$), using
  the path $\{1, s\}$-segment labeling across five degree/sum buckets.

## Formalization Notes

- **Unrestricted path theorem at $n = 2$ (lines 320–325)**: the source theorem omits the hypothesis
  $n \ne 2$, asserting $\mathrm{tvs}(P_n) = \lceil (n + 1) / 3 \rceil$ for all paths $P_n$. For
  $n = 2$, $P_2 \cong K_2$ is $1$-regular with $\mathrm{tvs}(P_2) = 2 \ne 1 = \lceil (2 + 1) / 3
  \rceil$ (`totalVertexIrregularityStrength_pathGraph_two` and
  `totalVertexIrregularityStrength_pathGraph_two_ne`), whereas the formula holds for $n = 1$ and
  all $n \ge 3$.
- **Minor proof-text slips in Section 3.1**: line 256 writes $\delta = \Delta = 3$ for $C_n$
  instead of $\delta = \Delta = 2$ (though the bound $\lceil (n + 2) / 3 \rceil$ uses $2$); and
  line 360 in the odd-$s$ case of $P_n$ writes $\mathrm{wt}(\mathbf{V_{s+1}}) = \mathbf{s+1} +
  \mathbf{[1, s-1]}$ even though the endpoint vertex $n - 1$ has edge sum $s$ rather than $s + 1$,
  which is repaired by assigning vertex $n - 1$ label $2$ (giving weight $s + 2$) and assigning
  the remaining $s - 2$ vertices of edge sum $s + 1$ labels in $[2, s - 1]$.
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2506_17922

/-! ### 1. Cyclic $\{1, s\}$-Segment Edge Labeling and Bucket Builder -/

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  intro h
  have h2 : (1 + 1 : Fin n) = 0 := by
    have hadd : i + (1 + 1) = i + 0 := by
      calc
        i + (1 + 1) = (i + 1) + 1 := (add_assoc i 1 1).symm
        _ = (i - 1) + 1 := by rw [← h]
        _ = i := sub_add_cancel i 1
        _ = i + 0 := (add_zero i).symm
    exact add_left_cancel hadd
  have hv := congrArg Fin.val h2
  have h1v : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_val_zero_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((0 : Fin n) - 1).val = n - 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hlt : (0 : Fin n) < 1 := by rw [Fin.lt_def, Fin.val_zero, h1]; omega
  rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.val_zero, h1, add_zero]

private lemma fin_val_sub_one_of_pos {n : ℕ} [NeZero n] {i : Fin n} (hi : 0 < i.val) :
    (i - 1).val = i.val - 1 := by
  have hlt_n : i.val < n := i.isLt
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hle : (1 : Fin n) ≤ i := by rw [Fin.le_def, h1]; exact hi
  rw [Fin.sub_val_of_le hle, h1]

private lemma sum_neighborFinset_cycleGraph {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (v : Fin n) (f : Fin n → M) :
    ∑ x ∈ (SimpleGraph.cycleGraph n).neighborFinset v, f x = f (v - 1) + f (v + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_neighborFinset]
  exact Finset.sum_pair (fin_sub_one_ne_add_one hn v)

/-- Directed segment weight assigned to edge `(i, i + 1)` in the cyclic $\{1, s\}$-segment
construction: uniform `1` when `b = 0` and `u = n`, uniform `s` when `b = 0` and `w = n`, and
otherwise `1` on `[0, u]`, alternating `s, 1` on `[u + 1, u + 2 * b - 2]`, and `s` on
`[u + 2 * b - 1, n - 1]`. -/
def cycleSegmentVal (n u b w s : ℕ) (i : Fin n) : ℕ :=
  if b = 0 then
    if u = n then 1 else if w = n then s else 1
  else if i.val < u + 1 then 1
  else if i.val < u + 2 * b - 1 then
    if (i.val - (u + 1)) % 2 = 0 then s else 1
  else s

lemma cycleSegmentVal_def (n u b w s : ℕ) (i : Fin n) :
    cycleSegmentVal n u b w s i =
      if b = 0 then (if u = n then 1 else if w = n then s else 1)
      else if i.val < u + 1 then 1
      else if i.val < u + 2 * b - 1 then
        (if (i.val - (u + 1)) % 2 = 0 then s else 1)
      else s := rfl

private lemma cycleSegmentVal_eq_one_or (n u b w s : ℕ) (i : Fin n) :
    cycleSegmentVal n u b w s i = 1 ∨ cycleSegmentVal n u b w s i = s := by
  rw [cycleSegmentVal_def]
  split_ifs <;> simp

private lemma cycleSegmentVal_lt {n u b w s : ℕ} (hb : b ≠ 0) {i : Fin n} (hi : i.val < u + 1) :
    cycleSegmentVal n u b w s i = 1 := by
  rw [cycleSegmentVal_def, ite_eq_right hb, ite_eq_left hi]

private lemma cycleSegmentVal_mid {n u b w s : ℕ} (hb : b ≠ 0) {i : Fin n}
    (hlo : u + 1 ≤ i.val) (hhi : i.val < u + 2 * b - 1) :
    cycleSegmentVal n u b w s i = if (i.val - (u + 1)) % 2 = 0 then s else 1 := by
  rw [cycleSegmentVal_def, ite_eq_right hb, ite_eq_right (by omega), ite_eq_left hhi]

private lemma cycleSegmentVal_ge {n u b w s : ℕ} (hb : b ≠ 0) {i : Fin n}
    (hi : u + 2 * b - 1 ≤ i.val) :
    cycleSegmentVal n u b w s i = s := by
  rw [cycleSegmentVal_def, ite_eq_right hb, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Symmetrized edge weights on `Fin n × Fin n` realizing the cyclic $\{1, s\}$-segment
construction along edges `(i, i + 1)`. -/
def cycleSegmentEdge (n u b w s : ℕ) (i j : Fin n) : ℕ :=
  let _ : NeZero n := i.neZero
  if j = i + 1 then cycleSegmentVal n u b w s i
  else if i = j + 1 then cycleSegmentVal n u b w s j
  else 1

lemma cycleSegmentEdge_def {n : ℕ} [NeZero n] (u b w s : ℕ) (i j : Fin n) :
    cycleSegmentEdge n u b w s i j =
      if j = i + 1 then cycleSegmentVal n u b w s i
      else if i = j + 1 then cycleSegmentVal n u b w s j
      else 1 := rfl

/-- Every value taken by `cycleSegmentEdge n u b w s` is `1` or `s`. -/
theorem cycleSegmentEdge_eq_one_or (n u b w s : ℕ) (i j : Fin n) :
    cycleSegmentEdge n u b w s i j = 1 ∨ cycleSegmentEdge n u b w s i j = s := by
  let _ : NeZero n := i.neZero
  rw [cycleSegmentEdge_def]
  split_ifs
  · exact cycleSegmentVal_eq_one_or n u b w s i
  · exact cycleSegmentVal_eq_one_or n u b w s j
  · exact Or.inl rfl

/-- For `3 ≤ n`, `cycleSegmentEdge n u b w s` is symmetric on all pairs of `Fin n`. -/
theorem cycleSegmentEdge_symm {n : ℕ} (hn : 3 ≤ n) (u b w s : ℕ) (i j : Fin n) :
    cycleSegmentEdge n u b w s i j = cycleSegmentEdge n u b w s j i := by
  let _ : NeZero n := i.neZero
  rw [cycleSegmentEdge_def, cycleSegmentEdge_def]
  by_cases h1 : j = i + 1
  · have h2 : i ≠ j + 1 := by
      intro hij
      have hsub : i = j - 1 := eq_sub_iff_add_eq.mpr h1.symm
      exact fin_sub_one_ne_add_one hn j (hsub.symm.trans hij)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : i = j + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

@[simp]
lemma cycleSegmentEdge_add_one {n : ℕ} [NeZero n] (u b w s : ℕ) (i : Fin n) :
    cycleSegmentEdge n u b w s i (i + 1) = cycleSegmentVal n u b w s i := by
  rw [cycleSegmentEdge_def, ite_eq_left rfl]

lemma cycleSegmentEdge_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u b w s : ℕ) (i : Fin n) :
    cycleSegmentEdge n u b w s i (i - 1) = cycleSegmentVal n u b w s (i - 1) := by
  rw [cycleSegmentEdge_def, ite_eq_right (fin_sub_one_ne_add_one hn i),
    ite_eq_left (sub_add_cancel i 1).symm]

/-- Edge labeling of `SimpleGraph.cycleGraph n` (`3 ≤ n`) induced by `cycleSegmentEdge`. -/
def cycleSegmentEdgeLabeling (n u b w s : ℕ) (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).EdgeLabeling ℕ :=
  mkEdgeLabeling (cycleSegmentEdge n u b w s)
    (fun i j _ ↦ cycleSegmentEdge_symm hn u b w s i j)

lemma cycleSegmentEdgeLabeling_def (n u b w s : ℕ) (hn : 3 ≤ n) :
    cycleSegmentEdgeLabeling n u b w s hn =
      mkEdgeLabeling (cycleSegmentEdge n u b w s)
        (fun i j _ ↦ cycleSegmentEdge_symm hn u b w s i j) := rfl

/-- `cycleSegmentEdgeLabeling` is a $\{1, s\}$-edge labeling of `SimpleGraph.cycleGraph n`. -/
theorem isOneSEdgeLabeling_cycleSegmentEdge {n u b w s : ℕ} (hn : 3 ≤ n) :
    IsOneSEdgeLabeling s (cycleSegmentEdgeLabeling n u b w s hn) := by
  rw [cycleSegmentEdgeLabeling_def, isOneSEdgeLabeling_mkEdgeLabeling_iff]
  intro i j _
  exact cycleSegmentEdge_eq_one_or n u b w s i j

/-- Formula for the weighted degree of `v : Fin n` under `cycleSegmentEdgeLabeling`. -/
theorem weightedDegree_cycleSegmentEdgeLabeling {n u b w s : ℕ} [NeZero n] (hn : 3 ≤ n)
    (v : Fin n) :
    (cycleSegmentEdgeLabeling n u b w s hn).weightedDegree v =
      cycleSegmentVal n u b w s (v - 1) + cycleSegmentVal n u b w s v := by
  rw [cycleSegmentEdgeLabeling_def, weightedDegree_mkEdgeLabeling,
    sum_neighborFinset_cycleGraph hn v, cycleSegmentEdge_sub_one hn u b w s v,
    cycleSegmentEdge_add_one (n := n) u b w s v]

/-- Bucket of vertices receiving edge sum `2` under `cycleSegmentEdgeLabeling`. -/
def cycleBucket2 (n u b : ℕ) : Finset (Fin n) :=
  if b = 0 then
    if u = n then Finset.univ else ∅
  else
    Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ u

/-- Bucket of vertices receiving edge sum `s + 1` under `cycleSegmentEdgeLabeling`. -/
def cycleBucketMid (n u b : ℕ) : Finset (Fin n) :=
  if b = 0 then ∅
  else
    Finset.univ.filter fun i : Fin n ↦ i.val = 0 ∨ (u + 1 ≤ i.val ∧ i.val ≤ u + 2 * b - 1)

/-- Bucket of vertices receiving edge sum `2 * s` under `cycleSegmentEdgeLabeling`. -/
def cycleBucket2s (n u b : ℕ) : Finset (Fin n) :=
  if b = 0 then
    if u = n then ∅ else Finset.univ
  else
    Finset.univ.filter fun i : Fin n ↦ u + 2 * b ≤ i.val

lemma cycleBucket2_def (n u b : ℕ) :
    cycleBucket2 n u b =
      if b = 0 then (if u = n then Finset.univ else ∅)
      else Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ u := rfl

lemma cycleBucketMid_def (n u b : ℕ) :
    cycleBucketMid n u b =
      if b = 0 then ∅
      else Finset.univ.filter fun i : Fin n ↦
        i.val = 0 ∨ (u + 1 ≤ i.val ∧ i.val ≤ u + 2 * b - 1) := rfl

lemma cycleBucket2s_def (n u b : ℕ) :
    cycleBucket2s n u b =
      if b = 0 then (if u = n then ∅ else Finset.univ)
      else Finset.univ.filter fun i : Fin n ↦ u + 2 * b ≤ i.val := rfl

/-- The three cycle buckets cover every vertex of `Fin n`. -/
theorem cycleBucket_cover {n u b : ℕ} (v : Fin n) :
    v ∈ cycleBucket2 n u b ∨ v ∈ cycleBucketMid n u b ∨ v ∈ cycleBucket2s n u b := by
  by_cases hb : b = 0
  · by_cases hu : u = n
    · exact Or.inl (by simp [cycleBucket2, hb, hu])
    · exact Or.inr (Or.inr (by simp [cycleBucket2s, hb, hu]))
  · simp only [cycleBucket2_def, cycleBucketMid_def, cycleBucket2s_def, ite_eq_right hb,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- `cycleBucket2` and `cycleBucketMid` are disjoint. -/
theorem cycleBucket_disjoint_two_mid (n u b : ℕ) :
    Disjoint (cycleBucket2 n u b) (cycleBucketMid n u b) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  by_cases hb : b = 0
  · simp [cycleBucketMid, hb] at hv2
  · simp only [cycleBucket2_def, cycleBucketMid_def, ite_eq_right hb, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv1 hv2
    omega

/-- `cycleBucket2` and `cycleBucket2s` are disjoint. -/
theorem cycleBucket_disjoint_two_twoS (n u b : ℕ) :
    Disjoint (cycleBucket2 n u b) (cycleBucket2s n u b) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  by_cases hb : b = 0
  · by_cases hu : u = n <;> simp [cycleBucket2, cycleBucket2s, hb, hu] at hv1 hv2
  · simp only [cycleBucket2_def, cycleBucket2s_def, ite_eq_right hb, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv1 hv2
    omega

/-- `cycleBucketMid` and `cycleBucket2s` are disjoint. -/
theorem cycleBucket_disjoint_mid_twoS (n u b : ℕ) :
    Disjoint (cycleBucketMid n u b) (cycleBucket2s n u b) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  by_cases hb : b = 0
  · simp [cycleBucketMid, hb] at hv1
  · simp only [cycleBucketMid_def, cycleBucket2s_def, ite_eq_right hb, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv1 hv2
    omega

/-- Exact cardinality `#(cycleBucket2 n u b) = u`. -/
theorem cycleBucket2_card {n u b w : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) :
    #(cycleBucket2 n u b) = u := by
  rcases hcase with ⟨rfl, hu | hw⟩ | hb
  · simp [cycleBucket2, hu]
  · have hu : u = 0 := by omega
    have hne : u ≠ n := by omega
    rw [cycleBucket2_def, ite_eq_left rfl, ite_eq_right hne, Finset.card_empty, hu]
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucket2_def, ite_eq_right hb0]
    have himg : (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ u).image Fin.val =
        Finset.Icc 1 u := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
    omega

/-- Exact cardinality `#(cycleBucketMid n u b) = 2 * b`. -/
theorem cycleBucketMid_card {n u b w : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) :
    #(cycleBucketMid n u b) = 2 * b := by
  rcases hcase with ⟨rfl, _⟩ | hb
  · simp [cycleBucketMid]
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucketMid_def, ite_eq_right hb0]
    have himg : (Finset.univ.filter fun i : Fin n ↦
        i.val = 0 ∨ (u + 1 ≤ i.val ∧ i.val ≤ u + 2 * b - 1)).image Fin.val =
        insert 0 (Finset.Icc (u + 1) (u + 2 * b - 1)) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_Icc]
      constructor
      · rintro ⟨i, h, rfl⟩; exact h
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨k, by omega⟩, Or.inr ⟨h1, h2⟩, rfl⟩
    have hnot : (0 : ℕ) ∉ Finset.Icc (u + 1) (u + 2 * b - 1) := by simp
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
      Finset.card_insert_of_notMem hnot, Nat.card_Icc]
    omega

/-- Exact cardinality `#(cycleBucket2s n u b) = w`. -/
theorem cycleBucket2s_card {n u b w : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) :
    #(cycleBucket2s n u b) = w := by
  rcases hcase with ⟨rfl, hu | hw⟩ | hb
  · simp [cycleBucket2s, hu]; omega
  · have hne : u ≠ n := by omega
    rw [cycleBucket2s_def, ite_eq_left rfl, ite_eq_right hne, Finset.card_univ, Fintype.card_fin,
      hw]
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucket2s_def, ite_eq_right hb0]
    have himg : (Finset.univ.filter fun i : Fin n ↦ u + 2 * b ≤ i.val).image Fin.val =
        Finset.Ico (u + 2 * b) n := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨h, i.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    omega

/-- Every vertex in `cycleBucket2 n u b` has weighted degree `2`. -/
theorem cycleBucket_weightedDegree_two {n u b w s : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) {v : Fin n} (hv : v ∈ cycleBucket2 n u b) :
    (cycleSegmentEdgeLabeling n u b w s hn).weightedDegree v = 2 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [weightedDegree_cycleSegmentEdgeLabeling]
  rcases hcase with ⟨rfl, hu | hw⟩ | hb
  · simp [cycleSegmentVal_def, hu]
  · have hne : u ≠ n := by omega
    rw [cycleBucket2_def, ite_eq_left rfl, ite_eq_right hne] at hv
    exact absurd hv (Finset.notMem_empty v)
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucket2_def, ite_eq_right hb0, Finset.mem_filter] at hv
    obtain ⟨_, h1, h2⟩ := hv
    have hv1 : (v - 1).val = v.val - 1 := fin_val_sub_one_of_pos h1
    have hs1 : cycleSegmentVal n u b w s (v - 1) = 1 := cycleSegmentVal_lt hb0 (by omega)
    have hs2 : cycleSegmentVal n u b w s v = 1 := cycleSegmentVal_lt hb0 (by omega)
    rw [hs1, hs2]

/-- Every vertex in `cycleBucketMid n u b` has weighted degree `s + 1`. -/
theorem cycleBucket_weightedDegree_mid {n u b w s : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) {v : Fin n} (hv : v ∈ cycleBucketMid n u b) :
    (cycleSegmentEdgeLabeling n u b w s hn).weightedDegree v = s + 1 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [weightedDegree_cycleSegmentEdgeLabeling]
  rcases hcase with ⟨rfl, _⟩ | hb
  · simp [cycleBucketMid] at hv
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucketMid_def, ite_eq_right hb0, Finset.mem_filter] at hv
    rcases hv.2 with hv0 | ⟨hlo, hhi⟩
    · have hv_sub : (v - 1).val = n - 1 := by
        have hveq : v = 0 := Fin.ext hv0
        rw [hveq]
        exact fin_val_zero_sub_one (by omega)
      have hs1 : cycleSegmentVal n u b w s (v - 1) = s := cycleSegmentVal_ge hb0 (by omega)
      have hs2 : cycleSegmentVal n u b w s v = 1 := cycleSegmentVal_lt hb0 (by omega)
      rw [hs1, hs2]
    · have hv_sub : (v - 1).val = v.val - 1 := fin_val_sub_one_of_pos (by omega)
      rcases eq_or_lt_of_le hlo with hveq | hvgt
      · have hs1 : cycleSegmentVal n u b w s (v - 1) = 1 := cycleSegmentVal_lt hb0 (by omega)
        have hs2 : cycleSegmentVal n u b w s v = s := by
          rcases lt_or_ge v.val (u + 2 * b - 1) with hlt | hge
          · rw [cycleSegmentVal_mid hb0 hlo hlt, ite_eq_left (by simp [← hveq])]
          · exact cycleSegmentVal_ge hb0 hge
        rw [hs1, hs2, add_comm]
      · rcases eq_or_lt_of_le hhi with hveq2 | hvlt
        · have hodd : ((v - 1).val - (u + 1)) % 2 = 1 := by omega
          have hs1 : cycleSegmentVal n u b w s (v - 1) = 1 := by
            rw [cycleSegmentVal_mid hb0 (by omega) (by omega), ite_eq_right (by omega)]
          have hs2 : cycleSegmentVal n u b w s v = s := cycleSegmentVal_ge hb0 (by omega)
          rw [hs1, hs2, add_comm]
        · have hsucc : v.val - (u + 1) = ((v - 1).val - (u + 1)) + 1 := by omega
          have hs1 : cycleSegmentVal n u b w s (v - 1) =
              if ((v - 1).val - (u + 1)) % 2 = 0 then s else 1 :=
            cycleSegmentVal_mid hb0 (by omega) (by omega)
          have hs2 : cycleSegmentVal n u b w s v =
              if (v.val - (u + 1)) % 2 = 0 then s else 1 :=
            cycleSegmentVal_mid hb0 hlo hvlt
          rw [hs1, hs2, hsucc]
          rcases Nat.mod_two_eq_zero_or_one ((v - 1).val - (u + 1)) with hmod | hmod
          · have hmod1 : ((v - 1).val - (u + 1) + 1) % 2 = 1 := by omega
            rw [ite_eq_left hmod, ite_eq_right (by omega)]
          · have hmod1 : ((v - 1).val - (u + 1) + 1) % 2 = 0 := by omega
            rw [ite_eq_right (by omega), ite_eq_left hmod1, add_comm]

/-- Every vertex in `cycleBucket2s n u b` has weighted degree `2 * s`. -/
theorem cycleBucket_weightedDegree_twoS {n u b w s : ℕ} (hn : 3 ≤ n) (hsum : u + 2 * b + w = n)
    (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) {v : Fin n} (hv : v ∈ cycleBucket2s n u b) :
    (cycleSegmentEdgeLabeling n u b w s hn).weightedDegree v = 2 * s := by
  let _ : NeZero n := ⟨by omega⟩
  rw [weightedDegree_cycleSegmentEdgeLabeling]
  rcases hcase with ⟨rfl, hu | hw⟩ | hb
  · simp [cycleBucket2s, hu] at hv
  · have hne : u ≠ n := by omega
    have h1 : cycleSegmentVal n u 0 w s (v - 1) = s := by
      simp [cycleSegmentVal_def, hne, hw]
    have h2 : cycleSegmentVal n u 0 w s v = s := by
      simp [cycleSegmentVal_def, hne, hw]
    rw [h1, h2, two_mul]
  · have hb0 : b ≠ 0 := by omega
    rw [cycleBucket2s_def, ite_eq_right hb0, Finset.mem_filter] at hv
    have hv_lo : u + 2 * b ≤ v.val := hv.2
    have hv_sub : (v - 1).val = v.val - 1 := fin_val_sub_one_of_pos (by omega)
    have h1 : cycleSegmentVal n u b w s (v - 1) = s := cycleSegmentVal_ge hb0 (by omega)
    have h2 : cycleSegmentVal n u b w s v = s := cycleSegmentVal_ge hb0 (by omega)
    rw [h1, h2, two_mul]

/-- **Cyclic $\{1, s\}$-edge labeling existence theorem**: for `3 ≤ n` and any `(u, b, w)` with
`u + 2 * b + w = n` and `(b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b`, there exists a $\{1, s\}$-edge
labeling `ω` on `SimpleGraph.cycleGraph n` together with pairwise disjoint covering vertex buckets
`B₂`, `B_mid`, `B₂s` of cardinalities `u`, `2 * b`, `w` and weighted degrees `2`, `s + 1`, `2 * s`.
-/
theorem exists_cycleGraph_oneS_edgeLabeling_triple {n u b w : ℕ} (s : ℕ) (hn : 3 ≤ n)
    (hsum : u + 2 * b + w = n) (hcase : (b = 0 ∧ (u = n ∨ w = n)) ∨ 1 ≤ b) :
    ∃ (ω : (SimpleGraph.cycleGraph n).EdgeLabeling ℕ) (B₂ B_mid B₂s : Finset (Fin n)),
      IsOneSEdgeLabeling s ω ∧
      (∀ v : Fin n, v ∈ B₂ ∨ v ∈ B_mid ∨ v ∈ B₂s) ∧
      Disjoint B₂ B_mid ∧ Disjoint B₂ B₂s ∧ Disjoint B_mid B₂s ∧
      #B₂ = u ∧ #B_mid = 2 * b ∧ #B₂s = w ∧
      (∀ v ∈ B₂, ω.weightedDegree v = 2) ∧
      (∀ v ∈ B_mid, ω.weightedDegree v = s + 1) ∧
      (∀ v ∈ B₂s, ω.weightedDegree v = 2 * s) :=
  ⟨cycleSegmentEdgeLabeling n u b w s hn, cycleBucket2 n u b, cycleBucketMid n u b,
    cycleBucket2s n u b, isOneSEdgeLabeling_cycleSegmentEdge hn, cycleBucket_cover,
    cycleBucket_disjoint_two_mid n u b, cycleBucket_disjoint_two_twoS n u b,
    cycleBucket_disjoint_mid_twoS n u b,
    cycleBucket2_card hn hsum hcase, cycleBucketMid_card hn hsum hcase,
    cycleBucket2s_card hn hsum hcase,
    fun _ hv ↦ cycleBucket_weightedDegree_two hn hsum hcase hv,
    fun _ hv ↦ cycleBucket_weightedDegree_mid hn hsum hcase hv,
    fun _ hv ↦ cycleBucket_weightedDegree_twoS hn hsum hcase hv⟩

/-! ### 2. Total Vertex Irregularity Strength of Cycle Graphs $C_n$ -/

/-- Total vertex irregularity strength of a cycle graph $C_n$ for `3 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) = ⌈((n + 2 : ℚ) / 3)⌉₊`. -/
theorem totalVertexIrregularityStrength_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) = ⌈((n + 2 : ℚ) / 3)⌉₊ := by
  let _ : NeZero n := ⟨by omega⟩
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set s : ℕ := ⌈((n + 2 : ℚ) / 3)⌉₊
  have hs_nat : s = (n + 4) / 3 := by
    have hcast : ((n + 2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((n + 2 : ℚ) / 3) := by push_cast; rfl
    simpa [s, hcast] using ceil_div_nat_eq (n + 2) 3 (by omega)
  have hdiv := Nat.div_add_mod (n + 4) 3
  rw [← hs_nat] at hdiv
  have hmod : (n + 4) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hs_ge2 : 2 ≤ s := by omega
  have hns : n + 2 ≤ 3 * s := by omega
  have hlow : s ≤ totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hreg : (SimpleGraph.cycleGraph (m + 3)).IsRegularOfDegree 2 :=
      fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
    have hlb := baca_lower_bound_of_isRegularOfDegree hreg
    have h3 : (2 : ℚ) + 1 = 3 := by norm_num
    simpa [s, Fintype.card_fin, h3] using hlb
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  let _ : DecidableRel (SimpleGraph.cycleGraph n).Adj := inferInstance
  rw [totalVertexIrregularLabelable_iff]
  rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
  · let b := s / 2
    have hb : 1 ≤ b := by omega
    have hsum : (s - 1) + 2 * b + (n + 1 - 2 * s) = n := by omega
    obtain ⟨ω, B₂, B_mid, B₂s, hω, hcov, hd12, hd13, hd23, hc1, hc2, hc3, hw1, hw2, hw3⟩ :=
      exists_cycleGraph_oneS_edgeLabeling_triple s hn hsum (Or.inr hb)
    let B : Fin 3 → Finset (Fin n)
      | 0 => B₂
      | 1 => B_mid
      | 2 => B₂s
    let c : Fin 3 → ℕ
      | 0 => 2
      | 1 => s + 1
      | 2 => 2 * s
    let a : Fin 3 → ℕ
      | 0 => 1
      | 1 => 1
      | 2 => 2
    have hIcc : ∀ i j : Fin 3, i ≠ j → (B i).Nonempty → (B j).Nonempty →
        Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
          (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
      refine disjoint_bucket_Icc_of_lt_chain B c a fun i j hij _ _ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [B, c, a, hc1, hc2] <;> omega
    obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω hω B c a
      (fun v ↦ by
        rcases hcov v with hv | hv | hv
        · exact ⟨0, hv⟩
        · exact ⟨1, hv⟩
        · exact ⟨2, hv⟩)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij
        · exact hd12
        · exact hd13
        · exact hd12.symm
        · exact hd23
        · exact hd13.symm
        · exact hd23.symm)
      (fun i v hv ↦ by
        fin_cases i
        · exact hw1 v hv
        · exact hw2 v hv
        · exact hw3 v hv)
      (fun i hi ↦ by
        have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
        fin_cases i <;> simp [B, a, hc1, hc2, hc3] at hpos ⊢ <;> omega)
      hIcc
    exact ⟨lam, hlam⟩
  · have hs_ge3 : 3 ≤ s := by omega
    let b := (s - 1) / 2
    have hb : 1 ≤ b := by omega
    have hsum : s + 2 * b + (n + 1 - 2 * s) = n := by omega
    obtain ⟨ω, B₂, B_mid, B₂s, hω, hcov, hd12, hd13, hd23, hc1, hc2, hc3, hw1, hw2, hw3⟩ :=
      exists_cycleGraph_oneS_edgeLabeling_triple s hn hsum (Or.inr hb)
    let B : Fin 3 → Finset (Fin n)
      | 0 => B₂
      | 1 => B_mid
      | 2 => B₂s
    let c : Fin 3 → ℕ
      | 0 => 2
      | 1 => s + 1
      | 2 => 2 * s
    let a : Fin 3 → ℕ
      | 0 => 1
      | 1 => 2
      | 2 => 2
    have hIcc : ∀ i j : Fin 3, i ≠ j → (B i).Nonempty → (B j).Nonempty →
        Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
          (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
      refine disjoint_bucket_Icc_of_lt_chain B c a fun i j hij _ _ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [B, c, a, hc1, hc2] <;> omega
    obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω hω B c a
      (fun v ↦ by
        rcases hcov v with hv | hv | hv
        · exact ⟨0, hv⟩
        · exact ⟨1, hv⟩
        · exact ⟨2, hv⟩)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij
        · exact hd12
        · exact hd13
        · exact hd12.symm
        · exact hd23
        · exact hd13.symm
        · exact hd23.symm)
      (fun i v hv ↦ by
        fin_cases i
        · exact hw1 v hv
        · exact hw2 v hv
        · exact hw3 v hv)
      (fun i hi ↦ by
        have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
        fin_cases i <;> simp [B, a, hc1, hc2, hc3] at hpos ⊢ <;> omega)
      hIcc
    exact ⟨lam, hlam⟩

/-- Natural-number division form of `totalVertexIrregularityStrength (SimpleGraph.cycleGraph n)`
for `3 ≤ n`: `(n + 4) / 3`. -/
theorem totalVertexIrregularityStrength_cycleGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) = (n + 4) / 3 := by
  rw [totalVertexIrregularityStrength_cycleGraph hn]
  have hcast : ((n + 2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((n + 2 : ℚ) / 3) := by push_cast; rfl
  simpa [hcast] using ceil_div_nat_eq (n + 2) 3 (by omega)

/-- Boundary value on `C_1`: `totalVertexIrregularityStrength (SimpleGraph.cycleGraph 1) = 1`. -/
theorem totalVertexIrregularityStrength_cycleGraph_one :
    totalVertexIrregularityStrength (SimpleGraph.cycleGraph 1) = 1 := by
  rw [SimpleGraph.cycleGraph_one_eq_bot, totalVertexIrregularityStrength_bot_of_nonempty,
    Fintype.card_fin]

/-- Boundary value on `C_2`: `totalVertexIrregularityStrength (SimpleGraph.cycleGraph 2) = 2`. -/
theorem totalVertexIrregularityStrength_cycleGraph_two :
    totalVertexIrregularityStrength (SimpleGraph.cycleGraph 2) = 2 := by
  have hdeg : ∀ v : Fin 2, (SimpleGraph.cycleGraph 2).degree v = 1 := fun v ↦ by
    rw [SimpleGraph.cycleGraph_degree_two_le]
    fin_cases v <;> decide
  have hreg : (SimpleGraph.cycleGraph 2).IsRegularOfDegree 1 := hdeg
  have hlb : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.cycleGraph 2) := by
    have h := baca_lower_bound_of_isRegularOfDegree hreg
    have hlb' : ⌈((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ ≤
        totalVertexIrregularityStrength (SimpleGraph.cycleGraph 2) := by
      convert h using 2; norm_num
    rwa [ceil_div_nat_eq 3 2 (by omega)] at hlb'
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlb ?_
  rw [totalVertexIrregularLabelable_iff]
  let lam : TotalLabeling (SimpleGraph.cycleGraph 2) ℕ :=
    mkTotalLabeling (fun i : Fin 2 ↦ i.val + 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    exact ⟨by omega, fun i ↦ ⟨by omega, by have := i.isLt; omega⟩,
      fun _ _ _ ↦ ⟨le_rfl, by omega⟩⟩
  · intro u v huv
    have hsum : ∀ x : Fin 2, edgeVertexSum lam x = 1 := fun x ↦ by
      simp only [lam, edgeVertexSum_mkTotalLabeling, Finset.sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
    simp only [vertexWeight_apply, hsum, lam, mkTotalLabeling_vertLabel] at huv
    exact Fin.ext (by omega)

/-- Combined cycle formula for all `1 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) = ⌈((n + 2 : ℚ) / 3)⌉₊`. -/
theorem totalVertexIrregularityStrength_cycleGraph_pos {n : ℕ} (hn : 1 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.cycleGraph n) = ⌈((n + 2 : ℚ) / 3)⌉₊ := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [totalVertexIrregularityStrength_cycleGraph_one]
    norm_num
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hge3
    · rw [totalVertexIrregularityStrength_cycleGraph_two]
      have hcast : (((2 : ℕ) : ℚ) + 2) / 3 = ((4 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) := by norm_num
      rw [hcast, ceil_div_nat_eq 4 3 (by omega)]
    · exact totalVertexIrregularityStrength_cycleGraph hge3

/-! ### 3. Total Vertex Irregularity Strength of Path Graphs $P_n$ and $n = 2$ Counterexample -/

private lemma neighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma neighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma neighborFinset_pathGraph_mid {n : ℕ} (v : Fin n) (h0 : 0 < v.val)
    (hlast : v.val < n - 1) :
    (SimpleGraph.pathGraph n).neighborFinset v =
      {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree,
    neighborFinset_pathGraph_zero hn, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree,
    neighborFinset_pathGraph_last hn, Finset.card_singleton]

private lemma degree_pathGraph_mid {n : ℕ} (v : Fin n) (h0 : 0 < v.val) (hlast : v.val < n - 1) :
    (SimpleGraph.pathGraph n).degree v = 2 := by
  rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree,
    neighborFinset_pathGraph_mid v h0 hlast, Finset.card_pair (by simp [Fin.ext_iff])]

/-- Minimum degree of `SimpleGraph.pathGraph n` for `2 ≤ n` is `1`. -/
theorem minDegree_pathGraph {n : ℕ} (hn : 2 ≤ n) : (SimpleGraph.pathGraph n).minDegree = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · exact ((SimpleGraph.pathGraph n).minDegree_le_degree ⟨0, by omega⟩).trans_eq
      (degree_pathGraph_zero hn)
  · refine (SimpleGraph.pathGraph n).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
    by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv, degree_pathGraph_zero hn]
    · by_cases hvlast : v.val = n - 1
      · have hv : v = ⟨n - 1, by omega⟩ := Fin.ext hvlast
        rw [hv, degree_pathGraph_last hn]
      · have hdeg := degree_pathGraph_mid v (by omega) (by have := v.isLt; omega)
        omega

/-- Maximum degree of `SimpleGraph.pathGraph n` for `3 ≤ n` is `2`. -/
theorem maxDegree_pathGraph {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.pathGraph n).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine (SimpleGraph.pathGraph n).maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_
    by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv, degree_pathGraph_zero (by omega)]
      omega
    · by_cases hvlast : v.val = n - 1
      · have hv : v = ⟨n - 1, by omega⟩ := Fin.ext hvlast
        rw [hv, degree_pathGraph_last (by omega)]
        omega
      · have hdeg := degree_pathGraph_mid v (by omega) (by have := v.isLt; omega)
        omega
  · exact (degree_pathGraph_mid ⟨1, by omega⟩ (by simp) (by simp; omega)).symm.le.trans
      ((SimpleGraph.pathGraph n).degree_le_maxDegree ⟨1, by omega⟩)

private def pathSegmentVal (a b s i : ℕ) : ℕ :=
  if i < a then 1
  else if i < a + 2 * b then
    if (i - a) % 2 = 0 then s else 1
  else s

private lemma pathSegmentVal_eq_one_or (a b s i : ℕ) :
    pathSegmentVal a b s i = 1 ∨ pathSegmentVal a b s i = s := by
  unfold pathSegmentVal
  split_ifs <;> simp

private lemma pathSegmentVal_lt {a b s i : ℕ} (hi : i < a) : pathSegmentVal a b s i = 1 := by
  rw [pathSegmentVal, ite_eq_left hi]

private lemma pathSegmentVal_mid {a b s i : ℕ} (hlo : a ≤ i) (hhi : i < a + 2 * b) :
    pathSegmentVal a b s i = if (i - a) % 2 = 0 then s else 1 := by
  rw [pathSegmentVal, ite_eq_right (by omega), ite_eq_left hhi]

private lemma pathSegmentVal_ge {a b s i : ℕ} (hi : a + 2 * b ≤ i) :
    pathSegmentVal a b s i = s := by
  rw [pathSegmentVal, ite_eq_right (by omega), ite_eq_right (by omega)]

private def pathSegmentEdge (a b s n : ℕ) (u v : Fin n) : ℕ :=
  pathSegmentVal a b s (min u.val v.val)

private lemma pathSegmentEdge_symm (a b s n : ℕ) (u v : Fin n) :
    pathSegmentEdge a b s n u v = pathSegmentEdge a b s n v u := by
  simp [pathSegmentEdge, Nat.min_comm]

private def pathSegmentEdgeLabeling (a b s n : ℕ) :
    (SimpleGraph.pathGraph n).EdgeLabeling ℕ :=
  mkEdgeLabeling (pathSegmentEdge a b s n) (fun u v _ ↦ pathSegmentEdge_symm a b s n u v)

private lemma isOneSEdgeLabeling_pathSegmentEdge (a b s n : ℕ) :
    IsOneSEdgeLabeling s (pathSegmentEdgeLabeling a b s n) := by
  rw [pathSegmentEdgeLabeling, isOneSEdgeLabeling_mkEdgeLabeling_iff]
  intro u v _
  exact pathSegmentVal_eq_one_or a b s _

private def pathBucketIdx (a b n : ℕ) (v : Fin n) : Fin 5 :=
  if v.val = 0 then 0
  else if v.val ≤ a - 1 then 1
  else if v.val = n - 1 then 2
  else if v.val ≤ a + 2 * b then 3
  else 4

private def pathBucket (a b n : ℕ) (i : Fin 5) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ pathBucketIdx a b n v = i

private lemma mem_pathBucket_iff {a b n : ℕ} {i : Fin 5} {v : Fin n} :
    v ∈ pathBucket a b n i ↔ pathBucketIdx a b n v = i := by
  simp [pathBucket]

private lemma mem_pathBucket_0 {a b n : ℕ} {v : Fin n} :
    v ∈ pathBucket a b n 0 ↔ v.val = 0 := by
  rw [mem_pathBucket_iff]
  unfold pathBucketIdx
  split_ifs <;> simp_all

private lemma mem_pathBucket_1 {a b n : ℕ} {v : Fin n} :
    v ∈ pathBucket a b n 1 ↔ 1 ≤ v.val ∧ v.val ≤ a - 1 := by
  rw [mem_pathBucket_iff]
  unfold pathBucketIdx
  split_ifs <;> simp_all
  omega

private lemma mem_pathBucket_2 {n a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) {v : Fin n} :
    v ∈ pathBucket a b n 2 ↔ v.val = n - 1 := by
  rw [mem_pathBucket_iff]
  unfold pathBucketIdx
  split_ifs <;> simp_all <;> omega

private lemma mem_pathBucket_3 {n a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) {v : Fin n} :
    v ∈ pathBucket a b n 3 ↔ a ≤ v.val ∧ v.val ≤ a + 2 * b := by
  rw [mem_pathBucket_iff]
  unfold pathBucketIdx
  split_ifs <;> simp_all <;> omega

private lemma mem_pathBucket_4 {n a b c : ℕ} (ha : 1 ≤ a)
    (hsum : a + 2 * b + c = n - 1) {v : Fin n} :
    v ∈ pathBucket a b n 4 ↔ a + 2 * b + 1 ≤ v.val ∧ v.val ≤ n - 2 := by
  have hvlt := v.isLt
  rw [mem_pathBucket_iff]
  unfold pathBucketIdx
  split_ifs <;> simp_all <;> omega

private lemma pathBucket_cover (a b n : ℕ) (v : Fin n) :
    ∃ i : Fin 5, v ∈ pathBucket a b n i :=
  ⟨pathBucketIdx a b n v, mem_pathBucket_iff.mpr rfl⟩

private lemma pathBucket_disjoint (a b n : ℕ) (i j : Fin 5) (hij : i ≠ j) :
    Disjoint (pathBucket a b n i) (pathBucket a b n j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_pathBucket_iff] at hvi hvj
  exact hij (hvi.symm.trans hvj)

private lemma pathBucket_card_0 {n a b : ℕ} (hn : 3 ≤ n) : #(pathBucket a b n 0) = 1 := by
  have heq : pathBucket a b n 0 = {⟨0, by omega⟩} := by
    ext v
    simp only [mem_pathBucket_0, Finset.mem_singleton, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma pathBucket_card_1 {n a b c : ℕ} (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) : #(pathBucket a b n 1) = a - 1 := by
  have himg : (pathBucket a b n 1).image Fin.val = Finset.Icc 1 (a - 1) := by
    ext k
    simp only [Finset.mem_image, mem_pathBucket_1, Finset.mem_Icc]
    exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun ⟨h1, h2⟩ ↦ ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
  omega

private lemma pathBucket_card_2 {n a b c : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) : #(pathBucket a b n 2) = 1 := by
  have heq : pathBucket a b n 2 = {⟨n - 1, by omega⟩} := by
    ext v
    simp only [mem_pathBucket_2 ha hc hsum, Finset.mem_singleton, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma pathBucket_card_3 {n a b c : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) : #(pathBucket a b n 3) = 2 * b + 1 := by
  have himg : (pathBucket a b n 3).image Fin.val = Finset.Icc a (a + 2 * b) := by
    ext k
    simp only [Finset.mem_image, mem_pathBucket_3 ha hc hsum, Finset.mem_Icc]
    exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun ⟨h1, h2⟩ ↦ ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
  omega

private lemma pathBucket_card_4 {n a b c : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) : #(pathBucket a b n 4) = c - 1 := by
  have himg : (pathBucket a b n 4).image Fin.val = Finset.Icc (a + 2 * b + 1) (n - 2) := by
    ext k
    simp only [Finset.mem_image, mem_pathBucket_4 ha hsum, Finset.mem_Icc]
    exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun ⟨h1, h2⟩ ↦ ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
  omega

private lemma weightedDegree_pathSegment_mid {n a b s : ℕ} (v : Fin n) (h0 : 0 < v.val)
    (hlast : v.val < n - 1) :
    (pathSegmentEdgeLabeling a b s n).weightedDegree v =
      pathSegmentVal a b s (v.val - 1) + pathSegmentVal a b s v.val := by
  rw [pathSegmentEdgeLabeling, weightedDegree_mkEdgeLabeling,
    neighborFinset_pathGraph_mid v h0 hlast, Finset.sum_pair (by simp [Fin.ext_iff])]
  simp only [pathSegmentEdge]
  have hm1 : min v.val (v.val - 1) = v.val - 1 := by omega
  have hm2 : min v.val (v.val + 1) = v.val := by omega
  rw [hm1, hm2]

private lemma pathBucket_weightedDegree {n a b c s : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hsum : a + 2 * b + c = n - 1) (i : Fin 5) {v : Fin n} (hv : v ∈ pathBucket a b n i) :
    (pathSegmentEdgeLabeling a b s n).weightedDegree v =
      match i with
      | 0 => 1
      | 1 => 2
      | 2 => s
      | 3 => s + 1
      | 4 => 2 * s := by
  fin_cases i <;> dsimp
  · change v ∈ pathBucket a b n 0 at hv
    rw [mem_pathBucket_0] at hv
    have hveq : v = ⟨0, by omega⟩ := Fin.ext hv
    rw [hveq, pathSegmentEdgeLabeling, weightedDegree_mkEdgeLabeling,
      neighborFinset_pathGraph_zero (by omega), Finset.sum_singleton]
    simp only [pathSegmentEdge]
    have hm : min 0 1 = 0 := rfl
    rw [hm, pathSegmentVal_lt ha]
  · change v ∈ pathBucket a b n 1 at hv
    rw [mem_pathBucket_1] at hv
    obtain ⟨h1, h2⟩ := hv
    rw [weightedDegree_pathSegment_mid v (by omega) (by omega),
      pathSegmentVal_lt (by omega), pathSegmentVal_lt (by omega)]
  · change v ∈ pathBucket a b n 2 at hv
    rw [mem_pathBucket_2 ha hc hsum] at hv
    have hveq : v = ⟨n - 1, by omega⟩ := Fin.ext hv
    rw [hveq, pathSegmentEdgeLabeling, weightedDegree_mkEdgeLabeling,
      neighborFinset_pathGraph_last (by omega), Finset.sum_singleton]
    simp only [pathSegmentEdge]
    have hm : min (n - 1) (n - 2) = n - 2 := by omega
    rw [hm, pathSegmentVal_ge (by omega)]
  · change v ∈ pathBucket a b n 3 at hv
    rw [mem_pathBucket_3 ha hc hsum] at hv
    obtain ⟨hlo, hhi⟩ := hv
    rw [weightedDegree_pathSegment_mid v (by omega) (by omega)]
    rcases eq_or_lt_of_le hlo with hveq | hvgt
    · have h1 : pathSegmentVal a b s (v.val - 1) = 1 := pathSegmentVal_lt (by omega)
      have h2 : pathSegmentVal a b s v.val = s := by
        rcases lt_or_ge v.val (a + 2 * b) with hlt | hge
        · rw [pathSegmentVal_mid hlo hlt, ite_eq_left (by simp [← hveq])]
        · exact pathSegmentVal_ge hge
      rw [h1, h2, add_comm]
    · rcases eq_or_lt_of_le hhi with hveq2 | hvlt2
      · have hodd : (v.val - 1 - a) % 2 = 1 := by omega
        have h1 : pathSegmentVal a b s (v.val - 1) = 1 := by
          rw [pathSegmentVal_mid (by omega) (by omega), ite_eq_right (by omega)]
        have h2 : pathSegmentVal a b s v.val = s := pathSegmentVal_ge (by omega)
        rw [h1, h2, add_comm]
      · have hsucc : v.val - a = (v.val - 1 - a) + 1 := by omega
        rw [pathSegmentVal_mid (by omega) (by omega), pathSegmentVal_mid hlo hvlt2, hsucc]
        rcases Nat.mod_two_eq_zero_or_one (v.val - 1 - a) with hmod | hmod
        · have hmod1 : (v.val - 1 - a + 1) % 2 = 1 := by omega
          rw [ite_eq_left hmod, ite_eq_right (by omega)]
        · have hmod1 : (v.val - 1 - a + 1) % 2 = 0 := by omega
          rw [ite_eq_right (by omega), ite_eq_left hmod1, add_comm]
  · change v ∈ pathBucket a b n 4 at hv
    rw [mem_pathBucket_4 ha hsum] at hv
    obtain ⟨hlo, hhi⟩ := hv
    rw [weightedDegree_pathSegment_mid v (by omega) (by omega),
      pathSegmentVal_ge (by omega), pathSegmentVal_ge (by omega), two_mul]

/-- Total vertex irregularity strength of a path graph $P_n$ for `3 ≤ n`:
`totalVertexIrregularityStrength (SimpleGraph.pathGraph n) = ⌈((n + 1 : ℚ) / 3)⌉₊`. -/
theorem totalVertexIrregularityStrength_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.pathGraph n) = ⌈((n + 1 : ℚ) / 3)⌉₊ := by
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set s : ℕ := ⌈((n + 1 : ℚ) / 3)⌉₊
  have hs_nat : s = (n + 3) / 3 := by
    have hcast : ((n + 1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((n + 1 : ℚ) / 3) := by push_cast; rfl
    simpa [s, hcast] using ceil_div_nat_eq (n + 1) 3 (by omega)
  have hdiv := Nat.div_add_mod (n + 3) 3
  rw [← hs_nat] at hdiv
  have hmod : (n + 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hs_ge2 : 2 ≤ s := by omega
  have hns : n + 1 ≤ 3 * s := by omega
  have hlow : s ≤ totalVertexIrregularityStrength (SimpleGraph.pathGraph n) := by
    have hlb := baca_lower_bound (SimpleGraph.pathGraph n)
    rw [Fintype.card_fin, minDegree_pathGraph (by omega), maxDegree_pathGraph hn] at hlb
    have h3 : (2 : ℚ) + 1 = 3 := by norm_num
    simpa [s, h3] using hlb
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlow ?_
  rw [totalVertexIrregularLabelable_iff]
  rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
  · let a := s - 1
    let b := (s - 2) / 2
    let c := n + 2 - 2 * s
    have ha : 1 ≤ a := by omega
    have hc : 1 ≤ c := by omega
    have hsum : a + 2 * b + c = n - 1 := by omega
    let B := pathBucket a b n
    let ω := pathSegmentEdgeLabeling a b s n
    let cw : Fin 5 → ℕ
      | 0 => 1
      | 1 => 2
      | 2 => s
      | 3 => s + 1
      | 4 => 2 * s
    let aw : Fin 5 → ℕ := fun _ ↦ 1
    have hcard0 := pathBucket_card_0 (a := a) (b := b) hn
    have hcard1 := pathBucket_card_1 hn hc hsum
    have hcard2 := pathBucket_card_2 hn ha hc hsum
    have hcard3 := pathBucket_card_3 hn ha hc hsum
    have hcard4 := pathBucket_card_4 hn ha hc hsum
    have hIcc : ∀ i j : Fin 5, i ≠ j → (B i).Nonempty → (B j).Nonempty →
        Disjoint (Set.Icc (cw i + aw i) (cw i + aw i + #(B i) - 1))
          (Set.Icc (cw j + aw j) (cw j + aw j + #(B j) - 1)) := by
      refine disjoint_bucket_Icc_of_lt_chain B cw aw fun i j hij _ _ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [B, cw, aw, hcard0, hcard1, hcard2, hcard3] <;> omega
    obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω
      (isOneSEdgeLabeling_pathSegmentEdge a b s n) B cw aw
      (pathBucket_cover a b n) (pathBucket_disjoint a b n)
      (fun i v hv ↦ by
        fin_cases i <;> exact pathBucket_weightedDegree hn ha hc hsum _ hv)
      (fun i hi ↦ by
        have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
        fin_cases i <;> simp [B, aw, hcard0, hcard1, hcard2, hcard3, hcard4] at hpos ⊢ <;> omega)
      hIcc
    exact ⟨lam, hlam⟩
  · have hs_ge3 : 3 ≤ s := by omega
    let a := s
    let b := (s - 3) / 2
    let c := n + 2 - 2 * s
    have ha : 1 ≤ a := by omega
    have hc : 1 ≤ c := by omega
    have hsum : a + 2 * b + c = n - 1 := by omega
    let B := pathBucket a b n
    let ω := pathSegmentEdgeLabeling a b s n
    let cw : Fin 5 → ℕ
      | 0 => 1
      | 1 => 2
      | 2 => s
      | 3 => s + 1
      | 4 => 2 * s
    let aw : Fin 5 → ℕ
      | 0 => 1
      | 1 => 1
      | 2 => 2
      | 3 => 2
      | 4 => 1
    have hcard0 := pathBucket_card_0 (a := a) (b := b) hn
    have hcard1 := pathBucket_card_1 hn hc hsum
    have hcard2 := pathBucket_card_2 hn ha hc hsum
    have hcard3 := pathBucket_card_3 hn ha hc hsum
    have hcard4 := pathBucket_card_4 hn ha hc hsum
    have hIcc : ∀ i j : Fin 5, i ≠ j → (B i).Nonempty → (B j).Nonempty →
        Disjoint (Set.Icc (cw i + aw i) (cw i + aw i + #(B i) - 1))
          (Set.Icc (cw j + aw j) (cw j + aw j + #(B j) - 1)) := by
      refine disjoint_bucket_Icc_of_lt_chain B cw aw fun i j hij _ _ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [B, cw, aw, hcard0, hcard1, hcard2, hcard3] <;> omega
    obtain ⟨lam, _, hlam⟩ := exists_labeling_of_bucket_cover (by omega) ω
      (isOneSEdgeLabeling_pathSegmentEdge a b s n) B cw aw
      (pathBucket_cover a b n) (pathBucket_disjoint a b n)
      (fun i v hv ↦ by
        fin_cases i <;> exact pathBucket_weightedDegree hn ha hc hsum _ hv)
      (fun i hi ↦ by
        have hpos : 1 ≤ #(B i) := Finset.Nonempty.card_pos hi
        fin_cases i <;> simp [B, aw, hcard0, hcard1, hcard2, hcard3, hcard4] at hpos ⊢ <;> omega)
      hIcc
    exact ⟨lam, hlam⟩

/-- Natural-number division form of `totalVertexIrregularityStrength (SimpleGraph.pathGraph n)`
for `3 ≤ n`: `(n + 3) / 3`. -/
theorem totalVertexIrregularityStrength_pathGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    totalVertexIrregularityStrength (SimpleGraph.pathGraph n) = (n + 3) / 3 := by
  rw [totalVertexIrregularityStrength_pathGraph hn]
  have hcast : ((n + 1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((n + 1 : ℚ) / 3) := by push_cast; rfl
  simpa [hcast] using ceil_div_nat_eq (n + 1) 3 (by omega)

/-- Boundary value on `P_1`: `totalVertexIrregularityStrength (SimpleGraph.pathGraph 1) = 1`. -/
theorem totalVertexIrregularityStrength_pathGraph_one :
    totalVertexIrregularityStrength (SimpleGraph.pathGraph 1) = 1 := by
  have hbot : SimpleGraph.pathGraph 1 = ⊥ := Subsingleton.elim _ _
  rw [hbot, totalVertexIrregularityStrength_bot_of_nonempty, Fintype.card_fin]

/-- Exact value on `P_2`: `totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) = 2`. -/
theorem totalVertexIrregularityStrength_pathGraph_two :
    totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) = 2 := by
  have hdeg : ∀ v : Fin 2, (SimpleGraph.pathGraph 2).degree v = 1 := fun v ↦ by
    fin_cases v
    · exact degree_pathGraph_zero (by omega)
    · exact degree_pathGraph_last (by omega)
  have hreg : (SimpleGraph.pathGraph 2).IsRegularOfDegree 1 := hdeg
  have hlb : 2 ≤ totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) := by
    have h := baca_lower_bound_of_isRegularOfDegree hreg
    have hlb' : ⌈((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ ≤
        totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) := by
      convert h using 2; norm_num
    rwa [ceil_div_nat_eq 3 2 (by omega)] at hlb'
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable hlb ?_
  rw [totalVertexIrregularLabelable_iff]
  let lam : TotalLabeling (SimpleGraph.pathGraph 2) ℕ :=
    mkTotalLabeling (fun i : Fin 2 ↦ i.val + 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    exact ⟨by omega, fun i ↦ ⟨by omega, by have := i.isLt; omega⟩,
      fun _ _ _ ↦ ⟨le_rfl, by omega⟩⟩
  · intro u v huv
    have hsum : ∀ x : Fin 2, edgeVertexSum lam x = 1 := fun x ↦ by
      simp only [lam, edgeVertexSum_mkTotalLabeling, Finset.sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
    simp only [vertexWeight_apply, hsum, lam, mkTotalLabeling_vertLabel] at huv
    exact Fin.ext (by omega)

/-- Counterexample witnessing that the formula `⌈(n + 1) / 3⌉` fails at `n = 2`:
`totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) ≠ ⌈((2 + 1 : ℚ) / 3)⌉₊`. -/
theorem totalVertexIrregularityStrength_pathGraph_two_ne :
    totalVertexIrregularityStrength (SimpleGraph.pathGraph 2) ≠ ⌈((2 + 1 : ℚ) / 3)⌉₊ := by
  rw [totalVertexIrregularityStrength_pathGraph_two]
  norm_num

end Papers.arxiv_2506_17922
