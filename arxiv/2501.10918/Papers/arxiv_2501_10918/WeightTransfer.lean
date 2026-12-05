module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Siyue Liu, R. Ravi,
   "A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs", arXiv:2501.10918,
   https://arxiv.org/abs/2501.10918, DOI: https://doi.org/10.1002/jgt.70076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10918.SimplicialOrder

/-!
# Simplicial Weight Transfer, Northwest-Corner Acyclic Matching, and Theorem 4

This module formalizes Section 2.2 of Cornuéjols, Liu, and Ravi,
*"Packing Dijoins in Weighted Chordal Digraphs"* (`arXiv:2501.10918`):

- Transferred incident capacities `transferredIncWeight` ($u'$ in eq. (1)).
- Explicit Northwest-corner acyclic bipartite $u'$-matching `matchingMult` ($x_{ij}$) and its
  support bound `matchingMult_support_card_le` and `transfer_pair_count_le`.
- Transferred arc weight function `transferWeight` ($w'$ in eq. (2)).
- **Theorem 4 (`le_minDicutWeight_transferWeight`, `thm:weight_tau`)**: when
  `inWeightSum ≤ outWeightSum`, every dicut of $D' = D - v$ has $w'$-weight at least
  $	au(D, w)$.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`eq:w'-matching`, `eq:new_weight`): `transferredIncWeight`, `matchingMult`,
    `matchingMult_support_card_le`, `transfer_pair_count_le`, `transferWeight`.
  - Theorem 4 (`thm:weight_tau`): `le_minDicutWeight_transferWeight`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

/-! ### 5. Weight Transfer, Northwest-Corner Acyclic Matching, and Theorem 4 -/

section WeightTransfer

variable {V : Type*} [Fintype V]

/-- Weight `u_i` of the arc between `v` and `v_i` (`i : Fin (nbhdCard D v)`). -/
noncomputable def incWeight (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) : ℕ :=
  if i.1 < splitIndex D hacyc hv then
    w ((nbhdOrder D hacyc hv i).1, v)
  else
    w (v, (nbhdOrder D hacyc hv i).1)

lemma incWeight_def (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    incWeight D w hacyc hv i =
      if i.1 < splitIndex D hacyc hv then
        w ((nbhdOrder D hacyc hv i).1, v)
      else
        w (v, (nbhdOrder D hacyc hv i).1) := rfl

/-- Total weight `∑_{i < s} u_i` of arcs entering `v`. -/
noncomputable def inWeightSum (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) : ℕ := by
  classical
  exact ∑ i : Fin (nbhdCard D v) with i.1 < splitIndex D hacyc hv, incWeight D w hacyc hv i

lemma inWeightSum_def (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    inWeightSum D w hacyc hv = by
      classical
      exact ∑ i : Fin (nbhdCard D v) with i.1 < splitIndex D hacyc hv, incWeight D w hacyc hv i :=
  rfl

/-- Total weight `∑_{s ≤ i} u_i` of arcs leaving `v`. -/
noncomputable def outWeightSum (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) : ℕ := by
  classical
  exact ∑ i : Fin (nbhdCard D v) with splitIndex D hacyc hv ≤ i.1, incWeight D w hacyc hv i

lemma outWeightSum_def (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    outWeightSum D w hacyc hv = by
      classical
      exact ∑ i : Fin (nbhdCard D v) with splitIndex D hacyc hv ≤ i.1, incWeight D w hacyc hv i :=
  rfl

/-- Suffix sum `∑_{m ≤ j.1} u_j` for `m : ℕ`. -/
noncomputable def outSuffixSum (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (m : ℕ) : ℕ := by
  classical
  exact ∑ j : Fin (nbhdCard D v) with m ≤ j.1, incWeight D w hacyc hv j

theorem outSuffixSum_eq_add_succ (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    outSuffixSum D w hacyc hv i.1 =
      incWeight D w hacyc hv i + outSuffixSum D w hacyc hv (i.1 + 1) := by
  classical
  unfold outSuffixSum
  have hsplit : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ i.1 ≤ j.1) =
      insert i (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ i.1 + 1 ≤ j.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : i ∉ (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ i.1 + 1 ≤ j.1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotMem]

theorem outSuffixSum_of_ge_card (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {m : ℕ} (hm : nbhdCard D v ≤ m) :
    outSuffixSum D w hacyc hv m = 0 := by
  classical
  unfold outSuffixSum
  have hemp : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ m ≤ j.1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hemp, Finset.sum_empty]

/-- Transferred incident capacities `u'_i` (`arXiv:2501.10918` eq. (1)): equals `u_i` for `i < s`,
and `min(u_i, inWeightSum - ∑_{j > i} u_j)` for `s ≤ i`. -/
noncomputable def transferredIncWeight (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) : ℕ :=
  if i.1 < splitIndex D hacyc hv then
    incWeight D w hacyc hv i
  else
    min (incWeight D w hacyc hv i)
      (inWeightSum D w hacyc hv - outSuffixSum D w hacyc hv (i.1 + 1))

lemma transferredIncWeight_def (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    transferredIncWeight D w hacyc hv i =
      if i.1 < splitIndex D hacyc hv then
        incWeight D w hacyc hv i
      else
        min (incWeight D w hacyc hv i)
          (inWeightSum D w hacyc hv - outSuffixSum D w hacyc hv (i.1 + 1)) := rfl

theorem transferredIncWeight_le (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v)) :
    transferredIncWeight D w hacyc hv i ≤ incWeight D w hacyc hv i := by
  unfold transferredIncWeight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem transferredIncWeight_of_lt {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v} {i : Fin (nbhdCard D v)}
    (hi : i.1 < splitIndex D hacyc hv) :
    transferredIncWeight D w hacyc hv i = incWeight D w hacyc hv i := by
  unfold transferredIncWeight
  exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

/-- Cumulative suffix sum `∑_{m ≤ j.1} u'_j = min(outSuffixSum m, inWeightSum)` for `s ≤ m`. -/
theorem sum_transferredIncWeight_suffix (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    ∀ d : ℕ, splitIndex D hacyc hv ≤ nbhdCard D v - d →
      (∑ j : Fin (nbhdCard D v) with nbhdCard D v - d ≤ j.1,
        transferredIncWeight D w hacyc hv j) =
      min (outSuffixSum D w hacyc hv (nbhdCard D v - d)) (inWeightSum D w hacyc hv)
  | 0, _ => by
    have hge : nbhdCard D v ≤ nbhdCard D v - 0 := by omega
    rw [outSuffixSum_of_ge_card D w hacyc hv hge]
    have hemp : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ nbhdCard D v - 0 ≤ j.1) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    simp
  | d + 1, hd => by
    by_cases hlt : d + 1 ≤ nbhdCard D v
    · let idx : Fin (nbhdCard D v) := ⟨nbhdCard D v - (d + 1), by omega⟩
      have hsucc_eq : idx.1 + 1 = nbhdCard D v - d := by
        dsimp only [idx]
        omega
      have hsplit : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ idx.1 ≤ j.1) =
          insert idx (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦ nbhdCard D v - d ≤ j.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : idx ∉ (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦
          nbhdCard D v - d ≤ j.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      change (∑ j : Fin (nbhdCard D v) with idx.1 ≤ j.1, transferredIncWeight D w hacyc hv j) =
        min (outSuffixSum D w hacyc hv idx.1) (inWeightSum D w hacyc hv)
      rw [hsplit, Finset.sum_insert hnotMem,
        sum_transferredIncWeight_suffix D w hacyc hv d (by omega),
        outSuffixSum_eq_add_succ D w hacyc hv idx, hsucc_eq]
      have hnot_lt : ¬ idx.1 < splitIndex D hacyc hv := by omega
      unfold transferredIncWeight
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim, hsucc_eq]
      omega
    · have heq0 : nbhdCard D v - (d + 1) = nbhdCard D v - d := by omega
      rw [heq0]
      exact sum_transferredIncWeight_suffix D w hacyc hv d (by omega)

/-- When `inWeightSum ≤ outWeightSum`, `∑_{s ≤ j} u'_j = inWeightSum`. -/
theorem sum_transferredIncWeight_ge_eq_inWeightSum {D : Digraph V} {w : V × V → ℕ}
    {hacyc : D.IsAcyclic} {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv) :
    (∑ j : Fin (nbhdCard D v) with splitIndex D hacyc hv ≤ j.1,
      transferredIncWeight D w hacyc hv j) = inWeightSum D w hacyc hv := by
  have hs_le := splitIndex_le D hacyc hv
  have hd : nbhdCard D v - (nbhdCard D v - splitIndex D hacyc hv) = splitIndex D hacyc hv := by
    omega
  have h := sum_transferredIncWeight_suffix D w hacyc hv (nbhdCard D v - splitIndex D hacyc hv)
    (by omega)
  rw [hd] at h
  rw [h]
  exact min_eq_right hsum

/-- Left cumulative prefix `∑_{i' < m} u'_{i'}` on `{i' | i'.1 < s}`. -/
noncomputable def leftPrefix (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (m : ℕ) : ℕ := by
  classical
  exact ∑ i : Fin (nbhdCard D v) with i.1 < splitIndex D hacyc hv ∧ i.1 < m,
    transferredIncWeight D w hacyc hv i

/-- Right cumulative prefix `∑_{s ≤ j' < m} u'_{j'}` on `{j' | s ≤ j'.1}`. -/
noncomputable def rightPrefix (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (m : ℕ) : ℕ := by
  classical
  exact ∑ j : Fin (nbhdCard D v) with splitIndex D hacyc hv ≤ j.1 ∧ j.1 < m,
    transferredIncWeight D w hacyc hv j

theorem leftPrefix_zero (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    leftPrefix D w hacyc hv 0 = 0 := by
  classical
  simp [leftPrefix]

theorem rightPrefix_of_le_splitIndex (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {m : ℕ} (hm : m ≤ splitIndex D hacyc hv) :
    rightPrefix D w hacyc hv m = 0 := by
  classical
  unfold rightPrefix
  have hemp : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦
      splitIndex D hacyc hv ≤ j.1 ∧ j.1 < m) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hemp, Finset.sum_empty]

theorem leftPrefix_succ_of_lt (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i : Fin (nbhdCard D v))
    (hi : i.1 < splitIndex D hacyc hv) :
    leftPrefix D w hacyc hv (i.1 + 1) =
      leftPrefix D w hacyc hv i.1 + transferredIncWeight D w hacyc hv i := by
  classical
  unfold leftPrefix
  have hsplit : (Finset.univ.filter fun i' : Fin (nbhdCard D v) ↦
      i'.1 < splitIndex D hacyc hv ∧ i'.1 < i.1 + 1) =
      insert i (Finset.univ.filter fun i' : Fin (nbhdCard D v) ↦
        i'.1 < splitIndex D hacyc hv ∧ i'.1 < i.1) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : i ∉ (Finset.univ.filter fun i' : Fin (nbhdCard D v) ↦
      i'.1 < splitIndex D hacyc hv ∧ i'.1 < i.1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotMem, add_comm]

theorem rightPrefix_succ_of_ge (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (j : Fin (nbhdCard D v))
    (hj : splitIndex D hacyc hv ≤ j.1) :
    rightPrefix D w hacyc hv (j.1 + 1) =
      rightPrefix D w hacyc hv j.1 + transferredIncWeight D w hacyc hv j := by
  classical
  unfold rightPrefix
  have hsplit : (Finset.univ.filter fun j' : Fin (nbhdCard D v) ↦
      splitIndex D hacyc hv ≤ j'.1 ∧ j'.1 < j.1 + 1) =
      insert j (Finset.univ.filter fun j' : Fin (nbhdCard D v) ↦
        splitIndex D hacyc hv ≤ j'.1 ∧ j'.1 < j.1) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotMem : j ∉ (Finset.univ.filter fun j' : Fin (nbhdCard D v) ↦
      splitIndex D hacyc hv ≤ j'.1 ∧ j'.1 < j.1) := by
    simp
  rw [hsplit, Finset.sum_insert hnotMem, add_comm]

theorem leftPrefix_mono (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {a b : ℕ} (hab : a ≤ b) :
    leftPrefix D w hacyc hv a ≤ leftPrefix D w hacyc hv b := by
  classical
  unfold leftPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le hab⟩

theorem rightPrefix_mono (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {a b : ℕ} (hab : a ≤ b) :
    rightPrefix D w hacyc hv a ≤ rightPrefix D w hacyc hv b := by
  classical
  unfold rightPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.trans_le hab⟩

theorem leftPrefix_of_ge_splitIndex (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) {m : ℕ} (hm : splitIndex D hacyc hv ≤ m) :
    leftPrefix D w hacyc hv m = inWeightSum D w hacyc hv := by
  classical
  unfold leftPrefix inWeightSum
  have hfilt : (Finset.univ.filter fun i : Fin (nbhdCard D v) ↦
      i.1 < splitIndex D hacyc hv ∧ i.1 < m) =
      Finset.univ.filter fun i : Fin (nbhdCard D v) ↦ i.1 < splitIndex D hacyc hv := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans_le hm⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact transferredIncWeight_of_lt (Finset.mem_filter.mp hi).2

theorem rightPrefix_of_ge_card {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {m : ℕ} (hm : nbhdCard D v ≤ m) :
    rightPrefix D w hacyc hv m = inWeightSum D w hacyc hv := by
  classical
  rw [← sum_transferredIncWeight_ge_eq_inWeightSum hsum]
  unfold rightPrefix
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, j.2.trans_le hm⟩⟩

/-- Constructive acyclic perfect `u'`-matching `x_{ij}` (`arXiv:2501.10918` Section 2.2) via
Northwest-corner interval intersection `[leftPrefix i, leftPrefix (i+1)) ∩
[rightPrefix j, rightPrefix (j+1))`. -/
noncomputable def matchingMult (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i j : Fin (nbhdCard D v)) : ℕ :=
  if i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1 then
    min (leftPrefix D w hacyc hv (i.1 + 1)) (rightPrefix D w hacyc hv (j.1 + 1)) -
      max (leftPrefix D w hacyc hv i.1) (rightPrefix D w hacyc hv j.1)
  else
    0

/-- Telescope identity for `∑_{s ≤ j < m} (min B (f (j+1)) - max A (f j))` when `A ≤ B` and
`f` is monotone with `f s ≤ A` and `B ≤ f m`. -/
private lemma sum_interval_overlap {f : ℕ → ℕ} (hf : Monotone f) {A B : ℕ} (hAB : A ≤ B) :
    ∀ {s m : ℕ}, s ≤ m → f s ≤ A → B ≤ f m →
      (∑ j ∈ Finset.Ico s m, (min B (f (j + 1)) - max A (f j))) = B - A
  | s, m, hsm, hfs, hfm => by
    rcases eq_or_lt_of_le hsm with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty]
      omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hmono1 : f s ≤ f m' := hf (by omega)
      have hmono2 : f m' ≤ f (m' + 1) := hf (Nat.le_succ m')
      by_cases hBm' : B ≤ f m'
      · have ih := sum_interval_overlap hf hAB (by omega) hfs hBm'
        rw [ih]
        simp only [Nat.min_def, Nat.max_def]
        split_ifs <;> omega
      · by_cases hAm' : A ≤ f m'
        · have ih := sum_interval_overlap hf hAm' (by omega) hfs le_rfl
          have hcongr : (∑ j ∈ Finset.Ico s m', (min B (f (j + 1)) - max A (f j))) =
              ∑ j ∈ Finset.Ico s m', (min (f m') (f (j + 1)) - max A (f j)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm' : j + 1 ≤ m' := (Finset.mem_Ico.mp hj).2
            have hfj : f (j + 1) ≤ f m' := hf hjm'
            rw [Nat.min_eq_right (by omega), Nat.min_eq_right hfj]
          rw [hcongr, ih]
          simp only [Nat.min_def, Nat.max_def]
          split_ifs; omega
        · have hzero : (∑ j ∈ Finset.Ico s m', (min B (f (j + 1)) - max A (f j))) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjm' : j + 1 ≤ m' := (Finset.mem_Ico.mp hj).2
            have hfj : f (j + 1) ≤ f m' := hf hjm'
            have hfj0 : f j ≤ f (j + 1) := hf (Nat.le_succ j)
            rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
            omega
          rw [hzero]
          simp only [Nat.min_def, Nat.max_def]
          split_ifs; omega

/-- Row-sum perfection of `matchingMult`: for each `i < s`, `∑_{s ≤ j} x_{ij} = u'_i`. -/
theorem sum_matchingMult_right {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {i : Fin (nbhdCard D v)} (hi : i.1 < splitIndex D hacyc hv) :
    (∑ j : Fin (nbhdCard D v) with splitIndex D hacyc hv ≤ j.1,
      matchingMult D w hacyc hv i j) = transferredIncWeight D w hacyc hv i := by
  classical
  let s := splitIndex D hacyc hv
  let k := nbhdCard D v
  have hs_le : s ≤ k := splitIndex_le D hacyc hv
  have hbij : (∑ j : Fin k with s ≤ j.1, matchingMult D w hacyc hv i j) =
      ∑ r ∈ Finset.Ico s k,
        (min (leftPrefix D w hacyc hv (i.1 + 1)) (rightPrefix D w hacyc hv (r + 1)) -
          max (leftPrefix D w hacyc hv i.1) (rightPrefix D w hacyc hv r)) := by
    refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr ⟨hj', j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro r hr
      obtain ⟨hsr, hrk⟩ := Finset.mem_Ico.mp hr
      refine ⟨⟨r, hrk⟩, ?_, rfl⟩
      simp [hsr]
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      unfold matchingMult
      split_ifs <;> omega
  rw [hbij]
  have hAB : leftPrefix D w hacyc hv i.1 ≤ leftPrefix D w hacyc hv (i.1 + 1) :=
    leftPrefix_mono D w hacyc hv (Nat.le_succ i.1)
  have hfs : rightPrefix D w hacyc hv s ≤ leftPrefix D w hacyc hv i.1 := by
    rw [rightPrefix_of_le_splitIndex D w hacyc hv le_rfl]
    exact Nat.zero_le _
  have hfk : leftPrefix D w hacyc hv (i.1 + 1) ≤ rightPrefix D w hacyc hv k := by
    rw [rightPrefix_of_ge_card hsum le_rfl]
    exact (leftPrefix_mono D w hacyc hv hi).trans
      (le_of_eq (leftPrefix_of_ge_splitIndex D w hacyc hv le_rfl))
  rw [sum_interval_overlap (fun _ _ h ↦ rightPrefix_mono D w hacyc hv h) hAB hs_le hfs hfk,
    leftPrefix_succ_of_lt D w hacyc hv i hi]
  omega

/-- Column-sum perfection of `matchingMult`: for each `s ≤ j`, `∑_{i < s} x_{ij} = u'_j`. -/
theorem sum_matchingMult_left {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {j : Fin (nbhdCard D v)} (hj : splitIndex D hacyc hv ≤ j.1) :
    (∑ i : Fin (nbhdCard D v) with i.1 < splitIndex D hacyc hv,
      matchingMult D w hacyc hv i j) = transferredIncWeight D w hacyc hv j := by
  classical
  let s := splitIndex D hacyc hv
  let k := nbhdCard D v
  have hbij : (∑ i : Fin k with i.1 < s, matchingMult D w hacyc hv i j) =
      ∑ r ∈ Finset.Ico 0 s,
        (min (rightPrefix D w hacyc hv (j.1 + 1)) (leftPrefix D w hacyc hv (r + 1)) -
          max (rightPrefix D w hacyc hv j.1) (leftPrefix D w hacyc hv r)) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi'⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro r hr
      obtain ⟨_, hrs⟩ := Finset.mem_Ico.mp hr
      refine ⟨⟨r, hrs.trans_le (splitIndex_le D hacyc hv)⟩, ?_, rfl⟩
      simp [hrs]
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      unfold matchingMult
      split_ifs with hcond
      · simp [min_comm, max_comm]
      · omega
  rw [hbij]
  have hAB : rightPrefix D w hacyc hv j.1 ≤ rightPrefix D w hacyc hv (j.1 + 1) :=
    rightPrefix_mono D w hacyc hv (Nat.le_succ j.1)
  have hf0 : leftPrefix D w hacyc hv 0 ≤ rightPrefix D w hacyc hv j.1 := by
    rw [leftPrefix_zero]
    exact Nat.zero_le _
  have hfs : rightPrefix D w hacyc hv (j.1 + 1) ≤ leftPrefix D w hacyc hv s := by
    rw [leftPrefix_of_ge_splitIndex D w hacyc hv le_rfl]
    calc
      rightPrefix D w hacyc hv (j.1 + 1) ≤ rightPrefix D w hacyc hv k :=
        rightPrefix_mono D w hacyc hv j.2
      _ = inWeightSum D w hacyc hv := rightPrefix_of_ge_card hsum le_rfl
  rw [sum_interval_overlap (fun _ _ h ↦ leftPrefix_mono D w hacyc hv h) hAB (Nat.zero_le s)
    hf0 hfs, rightPrefix_succ_of_ge D w hacyc hv j hj]
  omega

/-- Monotonicity of active pairs in `matchingMult`: if `x_{i₁, j₁} > 0` and `x_{i₂, j₂} > 0`,
then `i₁ < i₂ → j₁ ≤ j₂` and `j₁ < j₂ → i₁ ≤ i₂` (no crossing pairs). -/
theorem matchingMult_pos_no_cross {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    {i₁ j₁ i₂ j₂ : Fin (nbhdCard D v)}
    (h1 : 0 < matchingMult D w hacyc hv i₁ j₁)
    (h2 : 0 < matchingMult D w hacyc hv i₂ j₂) :
    (i₁.1 < i₂.1 → j₁.1 ≤ j₂.1) ∧ (j₁.1 < j₂.1 → i₁.1 ≤ i₂.1) := by
  unfold matchingMult at h1 h2
  split_ifs at h1 with hc1
  swap
  · omega
  split_ifs at h2 with hc2
  swap
  · omega
  have hL1 : leftPrefix D w hacyc hv i₁.1 < rightPrefix D w hacyc hv (j₁.1 + 1) := by omega
  have hR1 : rightPrefix D w hacyc hv j₁.1 < leftPrefix D w hacyc hv (i₁.1 + 1) := by omega
  have hL2 : leftPrefix D w hacyc hv i₂.1 < rightPrefix D w hacyc hv (j₂.1 + 1) := by omega
  have hR2 : rightPrefix D w hacyc hv j₂.1 < leftPrefix D w hacyc hv (i₂.1 + 1) := by omega
  refine ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hnot
    have hj_lt : j₂.1 + 1 ≤ j₁.1 := by omega
    have hi_le : i₁.1 + 1 ≤ i₂.1 := by omega
    have hle1 := rightPrefix_mono D w hacyc hv hj_lt
    have hle2 := leftPrefix_mono D w hacyc hv hi_le
    omega
  · by_contra hnot
    have hi_lt : i₂.1 + 1 ≤ i₁.1 := by omega
    have hj_le : j₁.1 + 1 ≤ j₂.1 := by omega
    have hle1 := leftPrefix_mono D w hacyc hv hi_lt
    have hle2 := rightPrefix_mono D w hacyc hv hj_le
    omega

/-- Support bound for the Northwest-corner matching `M`: when `supp` is nonempty, its cardinality is
at most `#{i < s | u'_i > 0} + #{s ≤ j | u'_j > 0} - 1`. -/
theorem matchingMult_support_card_le (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    let supp := (Finset.univ (α := Fin (nbhdCard D v) × Fin (nbhdCard D v))).filter
      (fun p ↦ 0 < matchingMult D w hacyc hv p.1 p.2)
    let actL := (Finset.univ (α := Fin (nbhdCard D v))).filter
      (fun i ↦ i.1 < splitIndex D hacyc hv ∧ 0 < transferredIncWeight D w hacyc hv i)
    let actR := (Finset.univ (α := Fin (nbhdCard D v))).filter
      (fun j ↦ splitIndex D hacyc hv ≤ j.1 ∧ 0 < transferredIncWeight D w hacyc hv j)
    supp.card ≤ actL.card + actR.card - 1 := by
  classical
  intro supp actL actR
  by_cases hemp : supp = ∅
  · simp [hemp]
  · have hmem_act : ∀ p ∈ supp, p.1 ∈ actL ∧ p.2 ∈ actR := by
      intro p hp
      have hpos : 0 < matchingMult D w hacyc hv p.1 p.2 := (Finset.mem_filter.mp hp).2
      unfold matchingMult at hpos
      split_ifs at hpos with hc
      swap
      · omega
      have hL : leftPrefix D w hacyc hv p.1.1 < leftPrefix D w hacyc hv (p.1.1 + 1) := by omega
      have hR : rightPrefix D w hacyc hv p.2.1 < rightPrefix D w hacyc hv (p.2.1 + 1) := by omega
      rw [leftPrefix_succ_of_lt D w hacyc hv p.1 hc.1] at hL
      rw [rightPrefix_succ_of_ge D w hacyc hv p.2 hc.2] at hR
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2, by omega⟩⟩
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hactL_pos : 1 ≤ actL.card := Finset.card_pos.mpr ⟨p₀.1, (hmem_act p₀ hp₀).1⟩
    have hactR_pos : 1 ≤ actR.card := Finset.card_pos.mpr ⟨p₀.2, (hmem_act p₀ hp₀).2⟩
    let rankL : Fin (nbhdCard D v) → ℕ := fun i ↦ #{i' ∈ actL | i'.1 < i.1}
    let rankR : Fin (nbhdCard D v) → ℕ := fun j ↦ #{j' ∈ actR | j'.1 < j.1}
    have hrankL_lt : ∀ i ∈ actL, rankL i < actL.card := fun i hi ↦
      Finset.card_lt_card ⟨fun _ h ↦ (Finset.mem_filter.mp h).1,
        fun hsub ↦ Nat.lt_irrefl _ (Finset.mem_filter.mp (hsub hi)).2⟩
    have hrankR_lt : ∀ j ∈ actR, rankR j < actR.card := fun j hj ↦
      Finset.card_lt_card ⟨fun _ h ↦ (Finset.mem_filter.mp h).1,
        fun hsub ↦ Nat.lt_irrefl _ (Finset.mem_filter.mp (hsub hj)).2⟩
    have hrankL_mono : ∀ {i₁ i₂}, i₁ ∈ actL → i₂ ∈ actL → i₁.1 < i₂.1 → rankL i₁ < rankL i₂ := by
      intro i₁ i₂ hi₁ _ hlt
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hxA, hxi₁⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxA, hxi₁.trans hlt⟩
      · exact Nat.lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hi₁, hlt⟩))).2
    have hrankR_mono : ∀ {j₁ j₂}, j₁ ∈ actR → j₂ ∈ actR → j₁.1 < j₂.1 → rankR j₁ < rankR j₂ := by
      intro j₁ j₂ hj₁ _ hlt
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hxA, hxj₁⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxA, hxj₁.trans hlt⟩
      · exact Nat.lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hj₁, hlt⟩))).2
    have hinj : Set.InjOn (fun p : Fin (nbhdCard D v) × Fin (nbhdCard D v) ↦
        rankL p.1 + rankR p.2) supp := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hpos₁ : 0 < matchingMult D w hacyc hv p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hpos₂ : 0 < matchingMult D w hacyc hv p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
      obtain ⟨hp₁L, hp₁R⟩ := hmem_act p₁ hp₁
      obtain ⟨hp₂L, hp₂R⟩ := hmem_act p₂ hp₂
      rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq1 | hgt
      · have hjle := (matchingMult_pos_no_cross hpos₁ hpos₂).1 hlt
        have hrL := hrankL_mono hp₁L hp₂L hlt
        have hrR : rankR p₁.2 ≤ rankR p₂.2 := by
          rcases eq_or_lt_of_le hjle with hjeq | hjlt
          · rw [Fin.ext hjeq]
          · exact le_of_lt (hrankR_mono hp₁R hp₂R hjlt)
        omega
      · have hp1_eq : p₁.1 = p₂.1 := Fin.ext heq1
        rcases lt_trichotomy p₁.2.1 p₂.2.1 with hjlt | heq2 | hjgt
        · have hrR := hrankR_mono hp₁R hp₂R hjlt
          rw [hp1_eq] at heq
          omega
        · exact Prod.ext hp1_eq (Fin.ext heq2)
        · have hrR := hrankR_mono hp₂R hp₁R hjgt
          rw [hp1_eq] at heq
          omega
      · have hjle := (matchingMult_pos_no_cross hpos₂ hpos₁).1 hgt
        have hrL := hrankL_mono hp₂L hp₁L hgt
        have hrR : rankR p₂.2 ≤ rankR p₁.2 := by
          rcases eq_or_lt_of_le hjle with hjeq | hjlt
          · rw [Fin.ext hjeq]
          · exact le_of_lt (hrankR_mono hp₂R hp₁R hjlt)
        omega
    have hmaps : Set.MapsTo (fun p : Fin (nbhdCard D v) × Fin (nbhdCard D v) ↦
        rankL p.1 + rankR p.2) supp (Finset.range (actL.card + actR.card - 1)) := by
      intro p hp
      obtain ⟨hpL, hpR⟩ := hmem_act p hp
      have h1 := hrankL_lt p.1 hpL
      have h2 := hrankR_lt p.2 hpR
      rw [Finset.coe_range, Set.mem_Iio]
      dsimp only
      omega
    calc
      supp.card ≤ (Finset.range (actL.card + actR.card - 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      _ = actL.card + actR.card - 1 := Finset.card_range _

/-- Total number of positive-excess neighborhood pairs (`matchingMult i j > 0` for `i < s ≤ j`,
plus `u_j - u'_j > 0` for `s < j`) is at most `nbhdCard D v - 1`. -/
theorem transfer_pair_count_le (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    let supp := (Finset.univ (α := Fin (nbhdCard D v) × Fin (nbhdCard D v))).filter
      (fun p ↦ 0 < matchingMult D w hacyc hv p.1 p.2)
    let excessR := (Finset.univ (α := Fin (nbhdCard D v))).filter
      (fun j ↦ splitIndex D hacyc hv < j.1 ∧
        0 < incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
    supp.card + excessR.card ≤ nbhdCard D v - 1 := by
  classical
  intro supp excessR
  let s := splitIndex D hacyc hv
  let k := nbhdCard D v
  have hs_le : s ≤ k := splitIndex_le D hacyc hv
  let actL := (Finset.univ (α := Fin k)).filter
    (fun i ↦ i.1 < s ∧ 0 < transferredIncWeight D w hacyc hv i)
  let actR := (Finset.univ (α := Fin k)).filter
    (fun j ↦ s ≤ j.1 ∧ 0 < transferredIncWeight D w hacyc hv j)
  have hactL_le : actL.card ≤ s := by
    calc
      actL.card ≤ #{i : Fin k | i.1 < s} :=
        Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
      _ = (Finset.range s).card := by
        refine Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le hs_le⟩,
            by simp [Finset.mem_range.mp ha], rfl⟩)
      _ = s := Finset.card_range s
  have hno_overlap : ∀ {j₁ j₂ : Fin k}, j₁ ∈ actR → j₂ ∈ excessR → j₂.1 ≤ j₁.1 := by
    intro j₁ j₂ hj₁ hj₂
    by_contra hlt
    have hj₁_pos : 0 < transferredIncWeight D w hacyc hv j₁ := (Finset.mem_filter.mp hj₁).2.2
    have hj₁_ge : s ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2.1
    have hj₂_exc : 0 < incWeight D w hacyc hv j₂ - transferredIncWeight D w hacyc hv j₂ :=
      (Finset.mem_filter.mp hj₂).2.2
    have hj₂_gt : s < j₂.1 := (Finset.mem_filter.mp hj₂).2.1
    unfold transferredIncWeight at hj₁_pos hj₂_exc
    split_ifs at hj₁_pos hj₂_exc <;> try omega
    have h1 : inWeightSum D w hacyc hv - outSuffixSum D w hacyc hv (j₂.1 + 1) <
        incWeight D w hacyc hv j₂ := by omega
    have h2 : inWeightSum D w hacyc hv < outSuffixSum D w hacyc hv j₂.1 := by
      rw [outSuffixSum_eq_add_succ]
      omega
    have h3 : outSuffixSum D w hacyc hv j₂.1 ≤ outSuffixSum D w hacyc hv (j₁.1 + 1) := by
      unfold outSuffixSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    omega
  have hinter_le : (actR ∩ excessR).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    obtain ⟨hj₁A, hj₁E⟩ := Finset.mem_inter.mp hj₁
    obtain ⟨hj₂A, hj₂E⟩ := Finset.mem_inter.mp hj₂
    exact Fin.ext (le_antisymm (hno_overlap hj₂A hj₁E) (hno_overlap hj₁A hj₂E))
  have hunion_le : actR.card + excessR.card ≤ k - s := by
    by_cases hs_in : ∃ js : Fin k, js.1 = s ∧ js ∈ actR
    · obtain ⟨js, hjs_eq, hjsA⟩ := hs_in
      have hinter_empty : actR ∩ excessR = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨_, hjE⟩ := Finset.mem_inter.mp hj
        have hle := hno_overlap hjsA hjE
        have hgt := (Finset.mem_filter.mp hjE).2.1
        omega
      have hunion_sub : actR ∪ excessR ⊆ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1) := by
        intro j hj
        rcases Finset.mem_union.mp hj with hjA | hjE
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjA).2.1⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hjE).2.1⟩
      have hcard_ge : #{j : Fin k | s ≤ j.1} = k - s := by
        rw [← Finset.card_range (k - s)]
        refine Finset.card_bij (fun j _ ↦ j.1 - s)
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := (Finset.mem_filter.mp hj₁).2
            have := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun a ha ↦ ⟨⟨a + s, by have := Finset.mem_range.mp ha; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
      rw [← Finset.card_union_add_card_inter, hinter_empty, Finset.card_empty, add_zero]
      exact (Finset.card_le_card hunion_sub).trans (le_of_eq hcard_ge)
    · have hunion_sub : actR ∪ excessR ⊆ Finset.univ.filter (fun j : Fin k ↦ s + 1 ≤ j.1) := by
        intro j hj
        rcases Finset.mem_union.mp hj with hjA | hjE
        · have hj_ge := (Finset.mem_filter.mp hjA).2.1
          have hj_ne : j.1 ≠ s := fun heq ↦ hs_in ⟨j, heq, hjA⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjE).2.1⟩
      have hcard_gt : #{j : Fin k | s + 1 ≤ j.1} = k - s - 1 := by
        rw [← Finset.card_range (k - s - 1)]
        refine Finset.card_bij (fun j _ ↦ j.1 - (s + 1))
          (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := (Finset.mem_filter.mp hj₁).2
            have := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun a ha ↦ ⟨⟨a + (s + 1), by have := Finset.mem_range.mp ha; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
      rw [← Finset.card_union_add_card_inter]
      have h1 := (Finset.card_le_card hunion_sub).trans (le_of_eq hcard_gt)
      have hinter_le_union : (actR ∩ excessR).card ≤ (actR ∪ excessR).card :=
        Finset.card_le_card Finset.inter_subset_union
      dsimp only [s, k] at *
      omega
  have hexcessR_le : excessR.card ≤ k - 1 := by
    rw [← Finset.card_range (k - 1)]
    refine Finset.card_le_card_of_injOn (fun j : Fin k ↦ j.1 - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_filter.mp hj).2.1
        have := j.2
        dsimp only [s, k] at *
        omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        dsimp only at h
        have := (Finset.mem_filter.mp hj₁).2.1
        have := (Finset.mem_filter.mp hj₂).2.1
        exact Fin.ext (by omega))
  have hsupp : supp.card ≤ actL.card + actR.card - 1 := matchingMult_support_card_le D w hacyc hv
  by_cases hemp : supp = ∅
  · simp only [hemp, Finset.card_empty, zero_add]
    exact hexcessR_le
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hpos₀ : 0 < matchingMult D w hacyc hv p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀).2
    unfold matchingMult at hpos₀
    split_ifs at hpos₀ with hc₀
    swap
    · omega
    have hs_pos : 1 ≤ s := by dsimp only [s] at *; omega
    dsimp only [s, k] at *
    omega

section TransferWeightDef

variable [DecidableEq V]

/-- Transferred arc weight function `w'` on `deleteVertex D v` (`arXiv:2501.10918` eq. (2)):
adds `matchingMult i j` to `(v_i, v_j)` for `i < s ≤ j`, and `u_j - u'_j` to `(v_s, v_j)` for
`s < j`. -/
noncomputable def transferWeight (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (e : DeletedVertex V v × DeletedVertex V v) : ℕ := by
  classical
  exact restrictedWeight w v e +
    ∑ i : Fin (nbhdCard D v), ∑ j : Fin (nbhdCard D v),
      if e = (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) then
        if i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1 then
          matchingMult D w hacyc hv i j
        else if i.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < j.1 then
          incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
        else
          0
      else
        0

lemma transferWeight_def (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (e : DeletedVertex V v × DeletedVertex V v) :
    transferWeight D w hacyc hv e = by
      classical
      exact restrictedWeight w v e +
        ∑ i : Fin (nbhdCard D v), ∑ j : Fin (nbhdCard D v),
          if e = (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) then
            if i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1 then
              matchingMult D w hacyc hv i j
            else if i.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < j.1 then
              incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
            else
              0
          else
            0 := rfl

theorem restrictedWeight_le_transferWeight (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (e : DeletedVertex V v × DeletedVertex V v) :
    restrictedWeight w v e ≤ transferWeight D w hacyc hv e :=
  Nat.le_add_right _ _

/-- Closed-form evaluation of `transferWeight` on a neighborhood arc `(v_i, v_j)`. -/
theorem transferWeight_nbhdOrder (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (i j : Fin (nbhdCard D v)) :
    transferWeight D w hacyc hv (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) =
      restrictedWeight w v (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) +
        if i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1 then
          matchingMult D w hacyc hv i j
        else if i.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < j.1 then
          incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
        else
          0 := by
  classical
  unfold transferWeight
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) ≠
          (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j') := fun h ↦
        hj' ((nbhdOrder D hacyc hv).injective (Prod.mk.inj h).2.symm)
      exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) ≠
        (nbhdOrder D hacyc hv i', nbhdOrder D hacyc hv j') := fun h ↦
      hi' ((nbhdOrder D hacyc hv).injective (Prod.mk.inj h).1.symm)
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Theorem 4 (`arXiv:2501.10918`, `thm:weight_tau`)**: when `inWeightSum ≤ outWeightSum`,
every dicut of `D' = deleteVertex D v` has weight under `transferWeight` at least
`D.minDicutWeight w`. -/
theorem le_minDicutWeight_transferWeight {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic}
    {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv) :
    D.minDicutWeight w ≤ (deleteVertex D v).minDicutWeight (transferWeight D w hacyc hv) := by
  classical
  rw [Digraph.le_minDicutWeight_iff]
  intro U' hU'
  let s := splitIndex D hacyc hv
  let k := nbhdCard D v
  have hs_le : s ≤ k := splitIndex_le D hacyc hv
  have hmono : ∀ {i j : Fin k}, i < j → nbhdOrder D hacyc hv j ∈ U' →
      nbhdOrder D hacyc hv i ∈ U' := by
    intro i j hij hjU'
    by_contra hiU'
    exact hU'.not_adj_of_notMem_mem hiU' hjU'
      ((deleteVertex_adj D v _ _).mpr ((nbhdOrder_adj_iff hacyc hv i j).mpr hij))
  have hsum_expand : (deleteVertex D v).dicutWeight (transferWeight D w hacyc hv) U' =
      (deleteVertex D v).dicutWeight (restrictedWeight w v) U' +
        (∑ i : Fin k with i.1 < s ∧ nbhdOrder D hacyc hv i ∈ U',
          ∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
            matchingMult D w hacyc hv i j) +
        (∑ j : Fin k with s < j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          if ∃ is : Fin k, is.1 = s ∧ nbhdOrder D hacyc hv is ∈ U' then
            incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
          else
            0) := by
    rw [Digraph.dicutWeight_eq_sum_outArcSet, Digraph.dicutWeight_eq_sum_outArcSet]
    simp only [transferWeight, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin k,
        (∑ e ∈ Finset.univ.filter (· ∈ (deleteVertex D v).outArcSet U'), ∑ j : Fin k,
          if e = (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) then
            if i.1 < s ∧ s ≤ j.1 then matchingMult D w hacyc hv i j
            else if i.1 = s ∧ s < j.1 then
              incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
            else 0
          else 0) =
        ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            if i.1 < s ∧ s ≤ j.1 then matchingMult D w hacyc hv i j
            else if i.1 = s ∧ s < j.1 then
              incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
            else 0
          else 0 := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmem : (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) ∈
          (deleteVertex D v).outArcSet U'
      · rw [Finset.sum_eq_single (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j)]
        · simp only [Digraph.mem_outArcSet_iff, deleteVertex_adj,
            nbhdOrder_adj_iff hacyc hv i j, Fin.lt_def] at hmem
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
        · intro e _ he
          exact ite_eq_right_iff.mpr fun h ↦ (he h).elim
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).elim
      · have hcond : ¬ (i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U') := by
          intro h
          apply hmem
          simp only [Digraph.mem_outArcSet_iff, deleteVertex_adj,
            nbhdOrder_adj_iff hacyc hv i j, Fin.lt_def]
          exact h
        rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hne : e ≠ (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) := fun heq ↦
          hmem (heq ▸ (Finset.mem_filter.mp he).2)
        exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ hinner i) ?_
    have hsplit_i :
        (∑ i : Fin k, ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            if i.1 < s ∧ s ≤ j.1 then matchingMult D w hacyc hv i j
            else if i.1 = s ∧ s < j.1 then
              incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
            else 0
          else 0) =
        (∑ i : Fin k with i.1 < s, ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            matchingMult D w hacyc hv i j
          else 0) +
        (∑ i : Fin k with i.1 = s, ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            if s < j.1 then incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j else 0
          else 0) := by
      have hpart : (Finset.univ : Finset (Fin k)) =
          (Finset.univ.filter fun i : Fin k ↦ i.1 < s) ∪
          ((Finset.univ.filter fun i : Fin k ↦ i.1 = s) ∪
           (Finset.univ.filter fun i : Fin k ↦ s < i.1)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin k ↦ i.1 < s)
          ((Finset.univ.filter fun i : Fin k ↦ i.1 = s) ∪
           (Finset.univ.filter fun i : Fin k ↦ s < i.1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_union] at hi1 hi2
        omega
      have hd2 : Disjoint (Finset.univ.filter fun i : Fin k ↦ i.1 = s)
          (Finset.univ.filter fun i : Fin k ↦ s < i.1) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        omega
      conv_lhs =>
        arg 1
        rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      have hgt0 : (∑ i : Fin k with s < i.1, ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            if i.1 < s ∧ s ≤ j.1 then matchingMult D w hacyc hv i j
            else if i.1 = s ∧ s < j.1 then
              incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
            else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have his := (Finset.mem_filter.mp hi).2
        split_ifs <;> omega
      rw [hgt0, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have his := (Finset.mem_filter.mp hi).2
        by_cases hsj : s ≤ j.1
        · split_ifs <;> omega
        · unfold matchingMult
          split_ifs <;> omega
      · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have his := (Finset.mem_filter.mp hi).2
        split_ifs <;> omega
    refine Eq.trans hsplit_i ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun i : Fin k ↦ i.1 < s)
        (fun i : Fin k ↦ nbhdOrder D hacyc hv i ∈ U')]
      have hzero_not : (∑ i ∈ (Finset.univ.filter fun i : Fin k ↦ i.1 < s).filter
          (fun i : Fin k ↦ nbhdOrder D hacyc hv i ∉ U'), ∑ j : Fin k,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            matchingMult D w hacyc hv i j
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hi_not : nbhdOrder D hacyc hv i ∉ U' := (Finset.mem_filter.mp hi).2
        exact ite_eq_right_iff.mpr fun h ↦ (hi_not h.2.1).elim
      rw [hzero_not, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his : i.1 < s := (Finset.mem_filter.mp hi).2.1
      have hiU : nbhdOrder D hacyc hv i ∈ U' := (Finset.mem_filter.mp hi).2.2
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj_mem hj_not ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by omega, hiU, hj.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj_not
        by_cases hsj : s ≤ j.1
        · have hjU : nbhdOrder D hacyc hv j ∈ U' := by
            by_contra hnot
            exact hj_not hsj hnot
          exact ((Finset.mem_filter.mp hj_mem).2.2.2 hjU).elim
        · unfold matchingMult
          exact ite_eq_right_iff.mpr fun h ↦ (hsj h.2).elim
    · rw [Finset.sum_comm]
      have hfactor_j : (∑ j : Fin k, ∑ i : Fin k with i.1 = s,
          if i.1 < j.1 ∧ nbhdOrder D hacyc hv i ∈ U' ∧ nbhdOrder D hacyc hv j ∉ U' then
            if s < j.1 then incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j else 0
          else 0) =
          ∑ j : Fin k,
            if s < j.1 ∧ nbhdOrder D hacyc hv j ∉ U' then
              ∑ i : Fin k with i.1 = s,
                if nbhdOrder D hacyc hv i ∈ U' then
                  incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
                else 0
            else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : s < j.1 ∧ nbhdOrder D hacyc hv j ∉ U'
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have his : i.1 = s := (Finset.mem_filter.mp hi).2
          by_cases hiU : nbhdOrder D hacyc hv i ∈ U'
          · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨his ▸ hj.1, hiU, hj.2⟩).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hj.1).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hiU).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hiU h.2.1).elim,
              ite_eq_right_iff.mpr fun h ↦ (hiU h).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have his : i.1 = s := (Finset.mem_filter.mp hi).2
          exact ite_eq_right_iff.mpr fun h ↦ (hj ⟨his ▸ h.1, h.2.2⟩).elim
      rw [hfactor_j, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjU := (Finset.mem_filter.mp hj).2.2
      by_cases hex_s : ∃ is : Fin k, is.1 = s ∧ nbhdOrder D hacyc hv is ∈ U'
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hex_s).elim]
        obtain ⟨is, his_eq, hisU⟩ := hex_s
        rw [Finset.sum_eq_single is]
        · exact ite_eq_left_iff.mpr fun h ↦ (h hisU).elim
        · intro i' hi's hi'
          have his_i' : i'.1 = s := (Finset.mem_filter.mp hi's).2
          have hi'_ne : i'.1 ≠ s := fun heq ↦ hi' (Fin.ext (heq.trans his_eq.symm))
          exact ite_eq_right_iff.mpr fun _ ↦ (hi'_ne his_i').elim
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his_eq⟩)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hex_s h).elim]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have his_eq := (Finset.mem_filter.mp hi).2
        have hiU : nbhdOrder D hacyc hv i ∉ U' := fun h ↦ hex_s ⟨i, his_eq, h⟩
        exact ite_eq_right_iff.mpr fun h ↦ (hiU h).elim
  -- Case split on whether any `j` with `s ≤ j.1` belongs to `U'`.
  by_cases hex_ge : ∃ j : Fin k, s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∈ U'
  · -- Case A: `U = insert v (Subtype.val '' U')` is a dicut shore of `D`.
    have hlift := isDicutOf_deleteVertex_lift hacyc hv hU'
    dsimp only at hlift
    split_ifs at hlift with hcond
    swap
    · exact (hcond hex_ge).elim
    obtain ⟨hU_dicut, hU_arcs⟩ := hlift
    let U : Set V := insert v (Subtype.val '' U')
    have hs_lt_k : s < k := by
      obtain ⟨j, hsj, _⟩ := hex_ge
      exact hsj.trans_lt j.2
    let is : Fin k := ⟨s, hs_lt_k⟩
    have his_mem : nbhdOrder D hacyc hv is ∈ U' := by
      obtain ⟨j, hsj, hjU⟩ := hex_ge
      rcases eq_or_lt_of_le hsj with heq | hlt
      · exact (show is = j from Fin.ext heq) ▸ hjU
      · exact hmono (Fin.lt_def.mpr hlt) hjU
    have hall_lt : ∀ i : Fin k, i.1 < s → nbhdOrder D hacyc hv i ∈ U' := fun i hi ↦
      hmono (Fin.lt_def.mpr hi) his_mem
    have hU_weight : D.dicutWeight w U =
        (deleteVertex D v).dicutWeight (restrictedWeight w v) U' +
          ∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U', incWeight D w hacyc hv j := by
      rw [Digraph.dicutWeight_eq_sum_outArcSet, Digraph.dicutWeight_eq_sum_outArcSet]
      let outD' := (Finset.univ.filter (· ∈ (deleteVertex D v).outArcSet U')).image (liftArc v)
      let outV := (Finset.univ.filter fun j : Fin k ↦
        s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U').image (fun j ↦ (v, (nbhdOrder D hacyc hv j).1))
      have hdisj : Disjoint outD' outV := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨e', _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨j, _, heq⟩
        exact e'.1.2 (Prod.mk.inj heq).1.symm
      have hunion : Finset.univ.filter (· ∈ D.outArcSet U) = outD' ∪ outV := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, outD', outV,
          Finset.mem_image]
        constructor
        · rintro ⟨hab, ha, hb⟩
          by_cases hav : a = v
          · rw [hav] at hab
            have hbv : b ≠ v := fun h ↦ by rw [h] at hb; exact hb (Or.inl rfl)
            have hnb : D.toSimpleGraphInclusive.Adj v b := by
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨hbv.symm, .inl hab⟩
            obtain ⟨j, rfl⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
            refine Or.inr ⟨j, ⟨?_, ?_⟩, Prod.ext hav.symm rfl⟩
            · rw [splitIndex_le_iff]
              exact hab
            · intro hjU'
              exact hb (Or.inr ⟨nbhdOrder D hacyc hv j, hjU', rfl⟩)
          · have hbv : b ≠ v := fun h ↦ by rw [h] at hb; exact hb (Or.inl rfl)
            refine Or.inl ⟨(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
            rw [hU_arcs]
            exact ⟨hab, ha, hb⟩
        · rintro (⟨e', he', heq⟩ | ⟨j, ⟨hsj, hjU'⟩, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [hU_arcs] at he'
            exact he'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            refine ⟨(splitIndex_le_iff hacyc hv j).mp hsj, Or.inl rfl, ?_⟩
            rintro (heq | ⟨z', hz', heqz⟩)
            · exact (nbhdOrder D hacyc hv j).2 heq
            · exact hjU' (Subtype.ext heqz ▸ hz')
      have hcard1 : ∑ e ∈ outD', w e =
          ∑ e' ∈ Finset.univ.filter (· ∈ (deleteVertex D v).outArcSet U'),
            restrictedWeight w v e' := by
        refine Finset.sum_image fun e₁ _ e₂ _ h ↦ ?_
        cases Prod.mk.inj h with
        | intro h1 h2 => exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      have hcard2 : ∑ e ∈ outV, w e =
          ∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U', incWeight D w hacyc hv j := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hsj := (Finset.mem_filter.mp hj).2.1
          unfold incWeight
          exact (ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim).symm
        · intro j₁ _ j₂ _ h
          exact (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2)
      rw [hunion, Finset.sum_union hdisj, hcard1, hcard2]
    have hfilt_i : (Finset.univ.filter fun i : Fin k ↦ i.1 < s ∧ nbhdOrder D hacyc hv i ∈ U') =
        Finset.univ.filter fun i : Fin k ↦ i.1 < s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall_lt i h⟩⟩
    have hfilt_j : (Finset.univ.filter fun j : Fin k ↦ s < j.1 ∧ nbhdOrder D hacyc hv j ∉ U') =
        Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U' := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hj⟩ ↦ ⟨le_of_lt hlt, hj⟩, fun ⟨hle, hj⟩ ↦ ⟨?_, hj⟩⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact False.elim (hj ((show is = j from Fin.ext heq) ▸ his_mem))
      · exact hlt
    have hex_s : ∃ is' : Fin k, is'.1 = s ∧ nbhdOrder D hacyc hv is' ∈ U' := ⟨is, rfl, his_mem⟩
    rw [hsum_expand, hfilt_i, hfilt_j, Finset.sum_comm]
    simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hex_s).elim]
    have hmatch : (∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          ∑ i : Fin k with i.1 < s, matchingMult D w hacyc hv i j) =
        ∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          transferredIncWeight D w hacyc hv j :=
      Finset.sum_congr rfl fun j hj ↦ sum_matchingMult_left hsum (Finset.mem_filter.mp hj).2.1
    rw [hmatch]
    have hcomb : (∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          transferredIncWeight D w hacyc hv j) +
        (∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          (incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)) =
        ∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U', incWeight D w hacyc hv j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle := transferredIncWeight_le D w hacyc hv j
      omega
    have hsum_eq : (deleteVertex D v).dicutWeight (restrictedWeight w v) U' +
        (∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          transferredIncWeight D w hacyc hv j) +
        (∑ j : Fin k with s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U',
          (incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)) =
        D.dicutWeight w U := by
      rw [hU_weight, add_assoc, hcomb]
    rw [hsum_eq]
    exact Digraph.minDicutWeight_le_dicutWeight hU_dicut
  · -- Case B: `U = Subtype.val '' U'` is a dicut shore of `D`.
    have hlift := isDicutOf_deleteVertex_lift hacyc hv hU'
    dsimp only at hlift
    split_ifs at hlift with hcond
    · exact (hex_ge hcond).elim
    obtain ⟨hU_dicut, hU_arcs⟩ := hlift
    let U : Set V := Subtype.val '' U'
    have hall_ge_not : ∀ j : Fin k, s ≤ j.1 → nbhdOrder D hacyc hv j ∉ U' := fun j hsj hjU ↦
      hex_ge ⟨j, hsj, hjU⟩
    have hU_weight : D.dicutWeight w U =
        (deleteVertex D v).dicutWeight (restrictedWeight w v) U' +
          ∑ i : Fin k with i.1 < s ∧ nbhdOrder D hacyc hv i ∈ U', incWeight D w hacyc hv i := by
      rw [Digraph.dicutWeight_eq_sum_outArcSet, Digraph.dicutWeight_eq_sum_outArcSet]
      let outD' := (Finset.univ.filter (· ∈ (deleteVertex D v).outArcSet U')).image (liftArc v)
      let outV := (Finset.univ.filter fun i : Fin k ↦
        i.1 < s ∧ nbhdOrder D hacyc hv i ∈ U').image (fun i ↦ ((nbhdOrder D hacyc hv i).1, v))
      have hdisj : Disjoint outD' outV := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨e', _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨i, _, heq⟩
        exact e'.2.2 (Prod.mk.inj heq).2.symm
      have hunion : Finset.univ.filter (· ∈ D.outArcSet U) = outD' ∪ outV := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, outD', outV,
          Finset.mem_image]
        constructor
        · rintro ⟨hab, ha, hb⟩
          by_cases hbv : b = v
          · rw [hbv] at hab
            have hav : a ≠ v := fun h ↦ by rw [h] at hab; exact hacyc v (.single hab)
            have hnb : D.toSimpleGraphInclusive.Adj v a := by
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
              exact ⟨hav.symm, .inr hab⟩
            obtain ⟨i, rfl⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
            obtain ⟨z', hz', heqz⟩ := ha
            refine Or.inr ⟨i, ⟨?_, ?_⟩, Prod.ext rfl hbv.symm⟩
            · rw [lt_splitIndex_iff]
              exact hab
            · exact Subtype.ext heqz ▸ hz'
          · have hav : a ≠ v := fun h ↦ by
              rw [h] at ha
              obtain ⟨z', _, heqz⟩ := ha
              exact z'.2 heqz
            refine Or.inl ⟨(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
            rw [hU_arcs]
            exact ⟨hab, ha, hb⟩
        · rintro (⟨e', he', heq⟩ | ⟨i, ⟨his, hiU'⟩, heq⟩)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [hU_arcs] at he'
            exact he'
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            refine ⟨(lt_splitIndex_iff hacyc hv i).mp his,
              ⟨nbhdOrder D hacyc hv i, hiU', rfl⟩, ?_⟩
            rintro ⟨z', _, heqz⟩
            exact z'.2 heqz
      have hcard1 : ∑ e ∈ outD', w e =
          ∑ e' ∈ Finset.univ.filter (· ∈ (deleteVertex D v).outArcSet U'),
            restrictedWeight w v e' := by
        refine Finset.sum_image fun e₁ _ e₂ _ h ↦ ?_
        cases Prod.mk.inj h with
        | intro h1 h2 => exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      have hcard2 : ∑ e ∈ outV, w e =
          ∑ i : Fin k with i.1 < s ∧ nbhdOrder D hacyc hv i ∈ U', incWeight D w hacyc hv i := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have his := (Finset.mem_filter.mp hi).2.1
          unfold incWeight
          exact (ite_eq_left_iff.mpr fun h ↦ (h his).elim).symm
        · intro i₁ _ i₂ _ h
          exact (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).1)
      rw [hunion, Finset.sum_union hdisj, hcard1, hcard2]
    have hfilt_j : (Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 ∧ nbhdOrder D hacyc hv j ∉ U') =
        Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall_ge_not j h⟩⟩
    have hnot_s : ¬ ∃ is : Fin k, is.1 = s ∧ nbhdOrder D hacyc hv is ∈ U' := by
      rintro ⟨is, his_eq, hisU⟩
      exact hall_ge_not is (le_of_eq his_eq.symm) hisU
    have hsum_eq : (deleteVertex D v).dicutWeight (transferWeight D w hacyc hv) U' =
        D.dicutWeight w U := by
      rw [hsum_expand, hfilt_j, hU_weight]
      simp_rw [ite_eq_right_iff.mpr fun h ↦ (hnot_s h).elim]
      rw [Finset.sum_const_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have his := (Finset.mem_filter.mp hi).2.1
      rw [sum_matchingMult_right hsum his, transferredIncWeight_of_lt his]
    rw [hsum_eq]
    exact Digraph.minDicutWeight_le_dicutWeight hU_dicut

end TransferWeightDef

end WeightTransfer

end Papers.arxiv_2501_10918
