module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.BinaryBlocks

import Mathlib.Tactic.Linarith

/-!
# Combinatorial Proof of Theorem 2: Marked `{1, 2}`-Compositions

Combinatorial proof of Theorem 2 (`totcapth`, equation `(8)`) via marked `{1, 2}`-compositions
$\mathcal{B}_n^*$ and $\mathcal{B}_n'$ for Mark Shattuck, *Further Results for the Capacity
Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), proved under standard
Lean axioms.

## Main declarations

* `MarkedOneBinComp`, `markedOneBinCompEquiv`, `instFintypeMarkedOneBinComp`: the set
  $\mathcal{B}_n^*$ of `{1, 2}`-compositions of `n` with a single marked part `1`.
* `IsTrappedOne`, `isTrappedOne_def`, `isTrappedOne_iff`, `MarkedWaterOneBinComp`,
  `markedWaterOneBinCompEquiv`, `instFintypeMarkedWaterOneBinComp`: the subset $\mathcal{B}_n'$
  where the marked `1` is flanked on both sides by `2`s (corresponds to a water cell).
* `card_markedWaterOneBinComp`: $|\mathcal{B}_n'| = \sum_{k=1}^n k w(n, k)$.
* `card_markedOneBinComp`: $|\mathcal{B}_n^*| = \sum_{i=0}^{n-1} f_i f_{n-1-i}$.
* `card_markedOneBinComp_sdiff`: $|\mathcal{B}_n^* \setminus \mathcal{B}_n'| = 2 f_{n+1} - n - 2$
  for `3 ≤ n`.
* `five_mul_sum_cap_comb`: combinatorial proof of
  $5 \sum_{k=1}^n k w(n, k) = (n + 1) L_{n+1} - f_n - 10 f_{n+1} + 5 n + 10$.

## Source correspondence

* Section 2.3, combinatorial proof of Theorem 2 (`totcapth`, `main.tex`, lines 309–317):
  `MarkedOneBinComp`, `IsTrappedOne`, `MarkedWaterOneBinComp`, `card_markedWaterOneBinComp`,
  `card_markedOneBinComp`, `card_markedOneBinComp_sdiff`, `five_mul_sum_cap_comb`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal helpers -/

private lemma binList_pos {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) : ∀ b ∈ l, 0 < b :=
  fun b hb ↦ by rcases hl b hb with rfl | rfl <;> omega

private lemma nat_le_fibSeq (n : ℕ) : n ≤ fibSeq n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih0 ih1 =>
    rw [fibSeq_add_two]
    rcases n with _ | m
    · simp
    · omega

private lemma getD_eq_blocksFun {n : ℕ} (π : Composition n) (i : Fin π.length) :
    π.blocks.getD i.1 0 = π.blocksFun i := by
  simp [Composition.blocksFun, List.getD_eq_getElem?_getD]

private lemma fin_heq_of_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂) {i₁ : Fin n₁} {i₂ : Fin n₂}
    (hi : (i₁ : ℕ) = i₂) : HEq i₁ i₂ := by
  subst hn; exact heq_of_eq (Fin.ext hi)

/-! ### Marked `{1, 2}`-compositions $\mathcal{B}_n^*$ and $\mathcal{B}_n'$ -/

/-- The set $\mathcal{B}_n^*$ of `{1, 2}`-compositions `comp` of `n` equipped with a marked part
`idx` of size `1`. -/
@[ext]
structure MarkedOneBinComp (n : ℕ) where
  /-- The underlying `{1, 2}`-composition of `n`. -/
  comp : Composition n
  /-- Proof that `comp` belongs to `binCompositions n`. -/
  mem_bin : comp ∈ binCompositions n
  /-- Index of the marked part in `comp`. -/
  idx : Fin comp.length
  /-- Proof that the marked part equals `1`. -/
  block_eq_one : comp.blocksFun idx = 1
  deriving DecidableEq

/-- Canonical equivalence decomposing `MarkedOneBinComp n` as a sigma type over
`binCompositions n`. -/
@[expose] def markedOneBinCompEquiv (n : ℕ) :
    MarkedOneBinComp n ≃
      (π : {π : Composition n // π ∈ binCompositions n}) ×
        {i : Fin π.1.length // π.1.blocksFun i = 1} where
  toFun m := ⟨⟨m.comp, m.mem_bin⟩, ⟨m.idx, m.block_eq_one⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `markedOneBinCompEquiv`. -/
@[simp] theorem markedOneBinCompEquiv_apply (n : ℕ) (m : MarkedOneBinComp n) :
    markedOneBinCompEquiv n m = ⟨⟨m.comp, m.mem_bin⟩, ⟨m.idx, m.block_eq_one⟩⟩ := rfl

/-- Inverse evaluation of `markedOneBinCompEquiv`. -/
@[simp] theorem markedOneBinCompEquiv_symm_apply (n : ℕ)
    (s : (π : {π : Composition n // π ∈ binCompositions n}) ×
      {i : Fin π.1.length // π.1.blocksFun i = 1}) :
    (markedOneBinCompEquiv n).symm s = ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩ := rfl

/-- Finite-type instance for `MarkedOneBinComp n`. -/
instance instFintypeMarkedOneBinComp (n : ℕ) : Fintype (MarkedOneBinComp n) :=
  Fintype.ofEquiv _ (markedOneBinCompEquiv n).symm

/-- Predicate asserting that the marked `1` of `m : MarkedOneBinComp n` is flanked on both sides
by parts of size `2`, so that it corresponds to a water cell. -/
def IsTrappedOne {n : ℕ} (m : MarkedOneBinComp n) : Prop :=
  (∃ j : Fin m.comp.length, j < m.idx ∧ m.comp.blocksFun j = 2) ∧
    (∃ k : Fin m.comp.length, m.idx < k ∧ m.comp.blocksFun k = 2)

/-- Propositional equality unfolding `IsTrappedOne`. -/
theorem isTrappedOne_def {n : ℕ} (m : MarkedOneBinComp n) :
    IsTrappedOne m =
      ((∃ j : Fin m.comp.length, j < m.idx ∧ m.comp.blocksFun j = 2) ∧
        (∃ k : Fin m.comp.length, m.idx < k ∧ m.comp.blocksFun k = 2)) := by rfl

/-- Logical equivalence unfolding `IsTrappedOne`. -/
@[simp, grind =] theorem isTrappedOne_iff {n : ℕ} (m : MarkedOneBinComp n) :
    IsTrappedOne m ↔
      (∃ j : Fin m.comp.length, j < m.idx ∧ m.comp.blocksFun j = 2) ∧
        (∃ k : Fin m.comp.length, m.idx < k ∧ m.comp.blocksFun k = 2) := by rfl

/-- Computable decidability of `IsTrappedOne` on `MarkedOneBinComp n`. -/
instance instDecidablePredIsTrappedOne (n : ℕ) : DecidablePred (IsTrappedOne (n := n)) :=
  fun m ↦ decidable_of_iff _ (isTrappedOne_iff m).symm

/-- The subset $\mathcal{B}_n'$ of `MarkedOneBinComp n` where the marked `1` is flanked on both
sides by `2`s (corresponds to a water cell). -/
@[ext]
structure MarkedWaterOneBinComp (n : ℕ) where
  /-- The underlying `{1, 2}`-composition of `n`. -/
  comp : Composition n
  /-- Proof that `comp` belongs to `binCompositions n`. -/
  mem_bin : comp ∈ binCompositions n
  /-- Index of the marked part in `comp`. -/
  idx : Fin comp.length
  /-- Proof that the marked part equals `1`. -/
  block_eq_one : comp.blocksFun idx = 1
  /-- Existence of a `2` strictly to the left of `idx`. -/
  left_two : ∃ j : Fin comp.length, j < idx ∧ comp.blocksFun j = 2
  /-- Existence of a `2` strictly to the right of `idx`. -/
  right_two : ∃ k : Fin comp.length, idx < k ∧ comp.blocksFun k = 2
  deriving DecidableEq

/-- Equivalence between `MarkedWaterOneBinComp n` and the subtype of `MarkedOneBinComp n`
satisfying `IsTrappedOne`. -/
@[expose] def markedWaterOneBinCompEquiv (n : ℕ) :
    MarkedWaterOneBinComp n ≃ {m : MarkedOneBinComp n // IsTrappedOne m} where
  toFun w := ⟨⟨w.comp, w.mem_bin, w.idx, w.block_eq_one⟩, (isTrappedOne_iff _).mpr
    ⟨w.left_two, w.right_two⟩⟩
  invFun s :=
    ⟨s.1.comp, s.1.mem_bin, s.1.idx, s.1.block_eq_one,
      ((isTrappedOne_iff s.1).mp s.2).1, ((isTrappedOne_iff s.1).mp s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `markedWaterOneBinCompEquiv`. -/
@[simp] theorem markedWaterOneBinCompEquiv_apply (n : ℕ) (w : MarkedWaterOneBinComp n) :
    markedWaterOneBinCompEquiv n w =
      ⟨⟨w.comp, w.mem_bin, w.idx, w.block_eq_one⟩,
        (isTrappedOne_iff _).mpr ⟨w.left_two, w.right_two⟩⟩ := rfl

/-- Inverse evaluation of `markedWaterOneBinCompEquiv`. -/
@[simp] theorem markedWaterOneBinCompEquiv_symm_apply (n : ℕ)
    (s : {m : MarkedOneBinComp n // IsTrappedOne m}) :
    (markedWaterOneBinCompEquiv n).symm s =
      ⟨s.1.comp, s.1.mem_bin, s.1.idx, s.1.block_eq_one,
        ((isTrappedOne_iff s.1).mp s.2).1, ((isTrappedOne_iff s.1).mp s.2).2⟩ := rfl

/-- Finite-type instance for `MarkedWaterOneBinComp n`. -/
instance instFintypeMarkedWaterOneBinComp (n : ℕ) : Fintype (MarkedWaterOneBinComp n) :=
  Fintype.ofEquiv _ (markedWaterOneBinCompEquiv n).symm

/-! ### Enumeration of $\mathcal{B}_n'$, $\mathcal{B}_n^*$, and their difference -/

private def markedWaterSigmaEquiv (n : ℕ) :
    MarkedWaterOneBinComp n ≃
      (π : {π : Composition n // π ∈ binCompositions n}) ×
        {i : Fin π.1.length // π.1.blocksFun i = 1 ∧
          (∃ j : Fin π.1.length, j < i ∧ π.1.blocksFun j = 2) ∧
          (∃ k : Fin π.1.length, i < k ∧ π.1.blocksFun k = 2)} where
  toFun w := ⟨⟨w.comp, w.mem_bin⟩, ⟨w.idx, w.block_eq_one, w.left_two, w.right_two⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality identity $|\mathcal{B}_n'| = \sum_{k=1}^n k w(n, k)$. -/
theorem card_markedWaterOneBinComp (n : ℕ) :
    Fintype.card (MarkedWaterOneBinComp n) = ∑ k ∈ Finset.Icc 1 n, k * w n k := by
  rw [Fintype.card_congr (markedWaterSigmaEquiv n), Fintype.card_sigma]
  have hfiber : ∀ π : {π : Composition n // π ∈ binCompositions n},
      Fintype.card {i : Fin π.1.length // π.1.blocksFun i = 1 ∧
        (∃ j : Fin π.1.length, j < i ∧ π.1.blocksFun j = 2) ∧
        (∃ k : Fin π.1.length, i < k ∧ π.1.blocksFun k = 2)} = cap π.1 := by
    rintro ⟨π, hπ⟩
    rw [Fintype.card_subtype, cap_eq_listCap,
      listCap_eq_count_trapped_ones ((mem_binCompositions_iff π).mp hπ)]
    refine Finset.card_bij (fun (i : Fin π.length) _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      obtain ⟨h1, ⟨j, hjlt, hj2⟩, ⟨k, hkgt, hk2⟩⟩ := hi
      exact ⟨i.2, (getD_eq_blocksFun π i).trans h1, ⟨j.1, hjlt, (getD_eq_blocksFun π j).trans hj2⟩,
        ⟨k.1, k.2, hkgt, (getD_eq_blocksFun π k).trans hk2⟩⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi_len, h1, ⟨j, hjlt, hj2⟩, ⟨k, hk_len, hkgt, hk2⟩⟩ := hi
      refine ⟨⟨i, hi_len⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj_len : j < π.length := lt_trans hjlt hi_len
      exact ⟨(getD_eq_blocksFun π ⟨i, hi_len⟩).symm.trans h1,
        ⟨⟨j, hj_len⟩, hjlt, (getD_eq_blocksFun π ⟨j, hj_len⟩).symm.trans hj2⟩,
        ⟨⟨k, hk_len⟩, hkgt, (getD_eq_blocksFun π ⟨k, hk_len⟩).symm.trans hk2⟩⟩
  simp_rw [hfiber]
  rw [Finset.univ_eq_attach, Finset.sum_attach (binCompositions n) (fun π ↦ cap π), sum_mul_w_Icc]

private lemma blocks_split_one {n : ℕ} (m : MarkedOneBinComp n) :
    m.comp.blocks.take m.idx.1 ++ [1] ++ m.comp.blocks.drop (m.idx.1 + 1) = m.comp.blocks := by
  have h1 : m.comp.blocks[m.idx.1] = 1 := by
    simpa [Composition.blocksFun] using m.block_eq_one
  calc
    m.comp.blocks.take m.idx.1 ++ [1] ++ m.comp.blocks.drop (m.idx.1 + 1)
      = m.comp.blocks.take m.idx.1 ++
          (m.comp.blocks[m.idx.1] :: m.comp.blocks.drop (m.idx.1 + 1)) := by
        rw [h1, List.append_assoc, List.singleton_append]
    _ = m.comp.blocks.take m.idx.1 ++ m.comp.blocks.drop m.idx.1 := by
        rw [← List.drop_eq_getElem_cons m.idx.2]
    _ = m.comp.blocks := List.take_append_drop _ _

private def markedOneSplitEquiv (n : ℕ) :
    MarkedOneBinComp n ≃
      {p : List ℕ × List ℕ // p.1.sum + 1 + p.2.sum = n ∧
        (∀ b ∈ p.1, b = 1 ∨ b = 2) ∧ (∀ b ∈ p.2, b = 1 ∨ b = 2)} where
  toFun m := by
    refine ⟨(m.comp.blocks.take m.idx.1, m.comp.blocks.drop (m.idx.1 + 1)), ?_, ?_, ?_⟩
    · have hs := congrArg List.sum (blocks_split_one m)
      simpa [List.sum_append, add_assoc, m.comp.blocks_sum] using hs
    · exact fun b hb ↦ (mem_binCompositions_iff m.comp).mp m.mem_bin b (List.mem_of_mem_take hb)
    · exact fun b hb ↦ (mem_binCompositions_iff m.comp).mp m.mem_bin b (List.mem_of_mem_drop hb)
  invFun p := by
    refine ⟨mkComposition (p.1.1 ++ [1] ++ p.1.2)
      (binList_pos (fun b hb ↦ by
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · exact p.2.2.1 b hb
        · exact Or.inl rfl
        · exact p.2.2.2 b hb))
      (by simpa [List.sum_append, add_assoc] using p.2.1), ?_, ⟨p.1.1.length, ?_⟩, ?_⟩
    · rw [mem_binCompositions_iff, blocks_mkComposition]
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | rfl) | hb
      · exact p.2.2.1 b hb
      · exact Or.inl rfl
      · exact p.2.2.2 b hb
    · rw [length_mkComposition, List.length_append, List.length_append, List.length_singleton]
      omega
    · simp [Composition.blocksFun, blocks_mkComposition, List.append_assoc]
  left_inv m := by
    apply MarkedOneBinComp.ext
    · apply Composition.ext
      rw [blocks_mkComposition]
      exact blocks_split_one m
    · have hlen : m.comp.blocks.length = m.comp.length := m.comp.blocks_length
      refine fin_heq_of_eq ?_ ?_
      · rw [length_mkComposition, List.length_append, List.length_append, List.length_singleton,
          List.length_take_of_le (Nat.le_of_lt m.idx.2), List.length_drop, hlen]
        omega
      · simp [List.length_take_of_le (Nat.le_of_lt m.idx.2)]
  right_inv p := by
    ext1
    · ext
      · simp [blocks_mkComposition, List.append_assoc]
      · simp [blocks_mkComposition, List.append_assoc]

private lemma comp_prod_heq {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (x₁ : {π : Composition a₁ // π ∈ binCompositions a₁})
    (x₂ : {π : Composition a₂ // π ∈ binCompositions a₂})
    (y₁ : {π : Composition b₁ // π ∈ binCompositions b₁})
    (y₂ : {π : Composition b₂ // π ∈ binCompositions b₂})
    (hx : x₁.1.blocks = x₂.1.blocks) (hy : y₁.1.blocks = y₂.1.blocks) :
    HEq (x₁, y₁) (x₂, y₂) := by
  subst ha; subst hb
  exact heq_of_eq (Prod.ext (Subtype.ext (Composition.ext hx)) (Subtype.ext (Composition.ext hy)))

private def markedOneCompSigmaEquiv (n : ℕ) :
    {p : List ℕ × List ℕ // p.1.sum + 1 + p.2.sum = n ∧
      (∀ b ∈ p.1, b = 1 ∨ b = 2) ∧ (∀ b ∈ p.2, b = 1 ∨ b = 2)} ≃
      (i : Fin n) ×
        ({π : Composition i.1 // π ∈ binCompositions i.1} ×
          {π : Composition (n - 1 - i.1) // π ∈ binCompositions (n - 1 - i.1)}) where
  toFun p :=
    ⟨⟨p.1.1.sum, by have := p.2.1; omega⟩,
      (⟨mkComposition p.1.1 (binList_pos p.2.2.1) rfl, (mem_binCompositions_iff _).mpr p.2.2.1⟩,
        ⟨mkComposition p.1.2 (binList_pos p.2.2.2) (by have := p.2.1; dsimp only; omega),
          (mem_binCompositions_iff _).mpr p.2.2.2⟩)⟩
  invFun s :=
    ⟨(s.2.1.1.blocks, s.2.2.1.blocks),
      by
        have h1 := s.2.1.1.blocks_sum
        have h2 := s.2.2.1.blocks_sum
        have hi := s.1.2
        dsimp only at h1 h2 hi ⊢
        omega,
      (mem_binCompositions_iff s.2.1.1).mp s.2.1.2,
      (mem_binCompositions_iff s.2.2.1).mp s.2.2.2⟩
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨⟨i, hi⟩, ⟨π₁, π₂⟩⟩
    refine Sigma.ext (Fin.ext π₁.1.blocks_sum) ?_
    exact comp_prod_heq π₁.1.blocks_sum (by dsimp only; rw [π₁.1.blocks_sum]) _ _ _ _ rfl rfl

/-- Cardinality identity $|\mathcal{B}_n^*| = \sum_{i=0}^{n-1} f_i f_{n-1-i}$. -/
theorem card_markedOneBinComp (n : ℕ) :
    Fintype.card (MarkedOneBinComp n) = ∑ i ∈ Finset.range n, fibSeq i * fibSeq (n - 1 - i) := by
  rw [Fintype.card_congr ((markedOneSplitEquiv n).trans (markedOneCompSigmaEquiv n)),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, card_binCompositions]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ fibSeq i * fibSeq (n - 1 - i))]

private def revMarked {n : ℕ} (m : MarkedOneBinComp n) : MarkedOneBinComp n where
  comp := mkComposition m.comp.blocks.reverse
    (fun b hb ↦ m.comp.blocks_pos (List.mem_reverse.mp hb))
    (by simp [m.comp.blocks_sum])
  mem_bin := by
    rw [mem_binCompositions_iff, blocks_mkComposition]
    exact fun b hb ↦ (mem_binCompositions_iff m.comp).mp m.mem_bin b (List.mem_reverse.mp hb)
  idx := ⟨m.comp.length - 1 - m.idx.1, by
    have hlen := m.comp.blocks_length
    rw [length_mkComposition, List.length_reverse, hlen]
    omega⟩
  block_eq_one := by
    have hlen := m.comp.blocks_length
    have heq : (m.comp.blocks.reverse)[m.comp.length - 1 - m.idx.1]'(by
        rw [List.length_reverse, hlen]; omega) = m.comp.blocks[m.idx.1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    simpa [Composition.blocksFun, blocks_mkComposition, heq] using m.block_eq_one

private lemma revMarked_involutive {n : ℕ} (m : MarkedOneBinComp n) :
    revMarked (revMarked m) = m := by
  apply MarkedOneBinComp.ext
  · apply Composition.ext; simp [revMarked]
  · refine fin_heq_of_eq (by simp [revMarked, m.comp.blocks_length]) ?_
    simp only [revMarked, length_mkComposition, List.length_reverse, m.comp.blocks_length]
    have := m.idx.2; omega

private lemma revMarked_blocksFun {n : ℕ} (m : MarkedOneBinComp n) (j : Fin m.comp.length) :
    (revMarked m).comp.blocksFun
        ⟨m.comp.length - 1 - j.1, by simp [revMarked, m.comp.blocks_length]; omega⟩ =
      m.comp.blocksFun j := by
  have hlen := m.comp.blocks_length
  have heq : (m.comp.blocks.reverse)[m.comp.length - 1 - j.1]'(by
      rw [List.length_reverse, hlen]; omega) = m.comp.blocks[j.1]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  simpa [revMarked, Composition.blocksFun, blocks_mkComposition] using heq

private lemma mem_S_init_iff_revMarked_mem_S_term {n : ℕ} (m : MarkedOneBinComp n) :
    (2 ∈ m.comp.blocks ∧ ∀ j : Fin m.comp.length, j < m.idx → m.comp.blocksFun j ≠ 2) ↔
      (2 ∈ (revMarked m).comp.blocks ∧
        ∀ k : Fin (revMarked m).comp.length,
          (revMarked m).idx < k → (revMarked m).comp.blocksFun k ≠ 2) := by
  have h2 : 2 ∈ (revMarked m).comp.blocks ↔ 2 ∈ m.comp.blocks := by simp [revMarked]
  rw [h2]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hinit k hk h2k
    have hk_lt_comp : k.1 < m.comp.length := by
      simpa [revMarked, m.comp.blocks_length] using k.2
    have hk' : m.comp.length - 1 - k.1 < m.idx.1 := by
      have : (revMarked m).idx.1 < k.1 := hk
      dsimp [revMarked] at this
      omega
    have hk_lt : m.comp.length - 1 - k.1 < m.comp.length := by omega
    have heq := revMarked_blocksFun m ⟨m.comp.length - 1 - k.1, hk_lt⟩
    have hidx_eq : (⟨m.comp.length - 1 - (m.comp.length - 1 - k.1),
        by simp [revMarked, m.comp.blocks_length]; omega⟩ : Fin (revMarked m).comp.length) = k := by
      ext; dsimp only; omega
    rw [hidx_eq, h2k] at heq
    exact hinit ⟨m.comp.length - 1 - k.1, hk_lt⟩ hk' heq.symm
  · intro hterm j hj h2j
    have hj_lt : m.comp.length - 1 - j.1 < (revMarked m).comp.length := by
      simp [revMarked, m.comp.blocks_length]; omega
    have hj' : (revMarked m).idx < ⟨m.comp.length - 1 - j.1, hj_lt⟩ := by
      change m.comp.length - 1 - m.idx.1 < m.comp.length - 1 - j.1
      have : j.1 < m.idx.1 := hj
      have := m.idx.2
      omega
    have heq := revMarked_blocksFun m j
    exact hterm ⟨m.comp.length - 1 - j.1, hj_lt⟩ hj' (heq.trans h2j)

private lemma take_eq_replicate_one_of_init {n : ℕ} {m : MarkedOneBinComp n}
    (hinit : ∀ j : Fin m.comp.length, j < m.idx → m.comp.blocksFun j ≠ 2) :
    m.comp.blocks.take (m.idx.1 + 1) = List.replicate (m.idx.1 + 1) 1 := by
  have hlen := m.comp.blocks_length
  refine List.eq_replicate_iff.mpr ⟨List.length_take_of_le (by omega), fun b hb ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hb
  have hj_lt : j < m.idx.1 + 1 := lt_of_lt_of_le hj (min_le_left _ _)
  have hj_len : j < m.comp.length := by omega
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj_lt) with rfl | hjlt
  · simpa [Composition.blocksFun] using m.block_eq_one
  · have hne2 := hinit ⟨j, hj_len⟩ hjlt
    have hmem := (mem_binCompositions_iff m.comp).mp m.mem_bin
      (m.comp.blocksFun ⟨j, hj_len⟩) (by simp [Composition.blocksFun])
    exact hmem.resolve_right hne2

private lemma card_s_init {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun m : MarkedOneBinComp n ↦
        2 ∈ m.comp.blocks ∧ ∀ j : Fin m.comp.length, j < m.idx → m.comp.blocksFun j ≠ 2).card =
      fibSeq (n + 1) - n - 1 := by
  let S : Finset (MarkedOneBinComp n) := Finset.univ.filter fun m ↦
    2 ∈ m.comp.blocks ∧ ∀ j : Fin m.comp.length, j < m.idx → m.comp.blocksFun j ≠ 2
  have hmap : Set.MapsTo (fun m : MarkedOneBinComp n ↦ m.idx.1) S (Finset.range (n - 2)) := by
    intro m hm
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hpref := take_eq_replicate_one_of_init hm.2
    have h2drop : 2 ∈ m.comp.blocks.drop (m.idx.1 + 1) := by
      have hmem := hm.1
      rw [← List.take_append_drop (m.idx.1 + 1) m.comp.blocks, List.mem_append, hpref] at hmem
      exact hmem.resolve_left fun h ↦ by have := List.eq_of_mem_replicate h; omega
    have hs := congrArg List.sum (List.take_append_drop (m.idx.1 + 1) m.comp.blocks)
    rw [List.sum_append, hpref, List.sum_replicate, smul_eq_mul, mul_one, m.comp.blocks_sum] at hs
    have h2le : 2 ≤ (m.comp.blocks.drop (m.idx.1 + 1)).sum := List.le_sum_of_mem h2drop
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun m ↦ m.idx.1) (s := S)
    (t := Finset.range (n - 2)) hmap]
  have hfiber : ∀ k ∈ Finset.range (n - 2),
      (S.filter fun m ↦ m.idx.1 = k).card = fibSeq (n - 1 - k) - 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    let T := (binCompositions (n - 1 - k)).filter fun ρ ↦ ρ ≠ onesComp (n - 1 - k)
    have hcardT : T.card = fibSeq (n - 1 - k) - 1 := by
      have hsub : {onesComp (n - 1 - k)} ⊆ binCompositions (n - 1 - k) :=
        Finset.singleton_subset_iff.mpr (onesComp_mem_binCompositions _)
      have hfilt : T = binCompositions (n - 1 - k) \ {onesComp (n - 1 - k)} := by
        ext ρ; simp [T, Finset.mem_sdiff]
      rw [hfilt, Finset.card_sdiff_of_subset hsub, Finset.card_singleton, card_binCompositions]
    rw [← hcardT]
    refine Finset.card_bij
      (fun m hm ↦ mkComposition (m.comp.blocks.drop (k + 1))
        (fun b hb ↦ m.comp.blocks_pos (List.mem_of_mem_drop hb))
        (by
          have hm' := Finset.mem_filter.mp hm
          have hS := (Finset.mem_filter.mp hm'.1).2.2
          have hpref := take_eq_replicate_one_of_init hS
          rw [hm'.2] at hpref
          have hs := congrArg List.sum (List.take_append_drop (k + 1) m.comp.blocks)
          rw [List.sum_append, hpref, List.sum_replicate, smul_eq_mul, mul_one,
            m.comp.blocks_sum] at hs
          omega)) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm
      obtain ⟨⟨h2, hinit⟩, rfl⟩ := hm
      have hpref := take_eq_replicate_one_of_init hinit
      have h2drop : 2 ∈ m.comp.blocks.drop (m.idx.1 + 1) := by
        have hmem := h2
        rw [← List.take_append_drop (m.idx.1 + 1) m.comp.blocks, List.mem_append, hpref] at hmem
        exact hmem.resolve_left fun h ↦ by have := List.eq_of_mem_replicate h; omega
      refine Finset.mem_filter.mpr ⟨(mem_binCompositions_iff _).mpr fun b hb ↦
        (mem_binCompositions_iff m.comp).mp m.mem_bin b (List.mem_of_mem_drop hb), fun hones ↦ ?_⟩
      have hblk := congrArg Composition.blocks hones
      rw [blocks_mkComposition, blocks_onesComp] at hblk
      rw [hblk] at h2drop
      have := List.eq_of_mem_replicate h2drop
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      have hdrop_eq := congrArg Composition.blocks heq
      simp only [blocks_mkComposition] at hdrop_eq
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm₁ hm₂
      have hpref1 := take_eq_replicate_one_of_init hm₁.1.2
      have hpref2 := take_eq_replicate_one_of_init hm₂.1.2
      rw [hm₁.2] at hpref1
      rw [hm₂.2] at hpref2
      have hcomp_eq : m₁.comp = m₂.comp := by
        apply Composition.ext
        rw [← List.take_append_drop (k + 1) m₁.comp.blocks,
          ← List.take_append_drop (k + 1) m₂.comp.blocks, hpref1, hpref2, hdrop_eq]
      apply MarkedOneBinComp.ext hcomp_eq
      exact fin_heq_of_eq (congrArg Composition.length hcomp_eq) (hm₁.2.trans hm₂.2.symm)
    · intro ρ hρ
      simp only [T, Finset.mem_filter] at hρ
      have h2ρ : 2 ∈ ρ.blocks := by
        by_contra hnot
        exact hρ.2 (eq_onesComp_of_two_notMem hρ.1 hnot)
      let l : List ℕ := List.replicate (k + 1) 1 ++ ρ.blocks
      have hl_bin : ∀ b ∈ l, b = 1 ∨ b = 2 := fun b hb ↦ by
        rcases List.mem_append.mp hb with h1 | h2
        · exact Or.inl (List.eq_of_mem_replicate h1)
        · exact (mem_binCompositions_iff ρ).mp hρ.1 b h2
      have hl_sum : l.sum = n := by
        simp only [l, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, ρ.blocks_sum]
        omega
      let π : Composition n := mkComposition l (binList_pos hl_bin) hl_sum
      have hk_len : k < π.length := by
        rw [length_mkComposition, List.length_append, List.length_replicate]
        omega
      let m : MarkedOneBinComp n :=
        ⟨π, (mem_binCompositions_iff _).mpr hl_bin, ⟨k, hk_len⟩, by
          simp [π, Composition.blocksFun, blocks_mkComposition, l, List.get_eq_getElem,
            List.getElem_append_left (by simp : k < (List.replicate (k + 1) 1).length)]⟩
      refine ⟨m, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · exact List.mem_append_right _ h2ρ
        · intro j hj h2j
          have hj_lt : j.1 < (List.replicate (k + 1) 1).length := by
            simp only [List.length_replicate]; exact lt_trans hj (Nat.lt_succ_self k)
          have hval : m.comp.blocksFun j = 1 := by
            rw [← getD_eq_blocksFun m.comp j, List.getD_eq_getElem?_getD]
            dsimp only [m, π, blocks_mkComposition, l]
            rw [List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt,
              List.getElem_replicate]
            rfl
          omega
      · apply Composition.ext
        simp [m, π, blocks_mkComposition, l, List.drop_left']
  rw [Finset.sum_congr rfl hfiber]
  have hrev_sum : (∑ k ∈ Finset.range (n - 2), (fibSeq (n - 1 - k) - 1)) =
      ∑ j ∈ Finset.Ico 2 n, (fibSeq j - 1) := by
    refine Finset.sum_bij (fun k _ ↦ n - 1 - k)
      (fun k hk ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
        by have := Finset.mem_Ico.mp hj; omega⟩)
      fun _ _ ↦ rfl
  rw [hrev_sum]
  have hpos_le : ∀ j ∈ Finset.Ico 2 n, 1 ≤ fibSeq j := fun j _ ↦ fibSeq_pos j
  have hadd : (∑ j ∈ Finset.Ico 2 n, (fibSeq j - 1)) + (n - 2) =
      ∑ j ∈ Finset.Ico 2 n, fibSeq j := by
    have h1 : (n - 2 : ℕ) = ∑ _j ∈ Finset.Ico 2 n, 1 := by simp [Nat.card_Ico]
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hpos_le j hj)
  have hrange_split : ∑ j ∈ Finset.range n, fibSeq j =
      fibSeq 0 + fibSeq 1 + ∑ j ∈ Finset.Ico 2 n, fibSeq j := by
    have hunion : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have htot := sum_fibSeq_range (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, hrange_split,
    fibSeq_zero, fibSeq_one] at htot
  have hle : n + 1 ≤ fibSeq (n + 1) := nat_le_fibSeq (n + 1)
  omega

private lemma card_s_all1 (n : ℕ) :
    (Finset.univ.filter fun m : MarkedOneBinComp n ↦ 2 ∉ m.comp.blocks).card = n := by
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij
    (fun m hm ↦ ⟨m.idx.1, by
      have h1 := eq_onesComp_of_two_notMem m.mem_bin (Finset.mem_filter.mp hm).2
      have hlen : m.comp.length = n := by
        rw [h1, onesComp_def, length_mkComposition, List.length_replicate]
      have := m.idx.2; omega⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := eq_onesComp_of_two_notMem m₁.mem_bin (Finset.mem_filter.mp hm₁).2
    have h2 := eq_onesComp_of_two_notMem m₂.mem_bin (Finset.mem_filter.mp hm₂).2
    have hcomp_eq : m₁.comp = m₂.comp := h1.trans h2.symm
    apply MarkedOneBinComp.ext hcomp_eq
    exact fin_heq_of_eq (congrArg Composition.length hcomp_eq) (Fin.ext_iff.mp heq)
  · intro i _
    have hlen : (onesComp n).length = n := by
      rw [onesComp_def, length_mkComposition, List.length_replicate]
    refine ⟨⟨onesComp n, onesComp_mem_binCompositions n, ⟨i.1, by rw [hlen]; exact i.2⟩, by
      simp [Composition.blocksFun, blocks_onesComp, List.get_eq_getElem]⟩, ?_, rfl⟩
    simp [blocks_onesComp, List.mem_replicate]

/-- Complement cardinality $|\mathcal{B}_n^* \setminus \mathcal{B}_n'| = 2 f_{n+1} - n - 2$ for
`3 ≤ n`. -/
theorem card_markedOneBinComp_sdiff {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.univ : Finset (MarkedOneBinComp n)) \
      Finset.univ.filter IsTrappedOne).card = 2 * fibSeq (n + 1) - n - 2 := by
  let S_all1 : Finset (MarkedOneBinComp n) := Finset.univ.filter fun m ↦ 2 ∉ m.comp.blocks
  let S_init : Finset (MarkedOneBinComp n) := Finset.univ.filter fun m ↦
    2 ∈ m.comp.blocks ∧ ∀ j : Fin m.comp.length, j < m.idx → m.comp.blocksFun j ≠ 2
  let S_term : Finset (MarkedOneBinComp n) := Finset.univ.filter fun m ↦
    2 ∈ m.comp.blocks ∧ ∀ k : Fin m.comp.length, m.idx < k → m.comp.blocksFun k ≠ 2
  have hunion : (Finset.univ : Finset (MarkedOneBinComp n)) \ Finset.univ.filter IsTrappedOne =
      S_all1 ∪ (S_init ∪ S_term) := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_union,
      S_all1, S_init, S_term, isTrappedOne_iff]
    by_cases h2 : 2 ∈ m.comp.blocks
    · simp only [h2, not_true_eq_false, true_and, false_or, not_and_or]; push Not; rfl
    · have hnotL : ¬ ∃ j : Fin m.comp.length, j < m.idx ∧ m.comp.blocksFun j = 2 := by
        rintro ⟨j, _, hj2⟩; apply h2; rw [← hj2]; simp [Composition.blocksFun]
      simp only [h2, not_false_eq_true, false_and, or_false]
      exact ⟨fun _ ↦ trivial, fun _ htrap ↦ hnotL htrap.1⟩
  have hdisj1 : Disjoint S_all1 (S_init ∪ S_term) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [S_all1, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      simp only [S_init, S_term, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at hm2
      exact hm1 (hm2.elim And.left And.left)
  have hdisj2 : Disjoint S_init S_term :=
    Finset.disjoint_left.mpr fun m hmi hmt ↦ by
      simp only [S_init, Finset.mem_filter, Finset.mem_univ, true_and] at hmi
      simp only [S_term, Finset.mem_filter, Finset.mem_univ, true_and] at hmt
      obtain ⟨j, hj_len, hj2⟩ := List.mem_iff_getElem.mp hmi.1
      have hj_len' : j < m.comp.length := by simpa [m.comp.blocks_length] using hj_len
      let j' : Fin m.comp.length := ⟨j, hj_len'⟩
      have hj'2 : m.comp.blocksFun j' = 2 := by simpa [Composition.blocksFun, j'] using hj2
      rcases lt_trichotomy j' m.idx with hlt | heq | hgt
      · exact hmi.2 j' hlt hj'2
      · rw [heq] at hj'2; have := m.block_eq_one; omega
      · exact hmt.2 j' hgt hj'2
  have hterm_eq_init : S_term.card = S_init.card := by
    refine Finset.card_bij (fun m _ ↦ revMarked m) ?_ ?_ ?_
    · intro m hm
      simp only [S_term, S_init, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have h := mem_S_init_iff_revMarked_mem_S_term (revMarked m)
      rw [revMarked_involutive] at h
      exact h.mpr hm
    · intro m₁ _ m₂ _ heq
      simpa [revMarked_involutive] using congrArg revMarked heq
    · intro m' hm'
      simp only [S_term, S_init, Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
      exact ⟨revMarked m', (mem_S_init_iff_revMarked_mem_S_term m').mp hm', revMarked_involutive m'⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hterm_eq_init, card_s_all1, card_s_init hn]
  have hle : n + 1 ≤ fibSeq (n + 1) := nat_le_fibSeq (n + 1)
  omega

/-- Combinatorial formula for the total capacity weighted by `5`:
$5 \sum_{k=1}^n k w(n, k) = (n + 1) L_{n+1} - f_n - 10 f_{n+1} + 5 n + 10$. -/
theorem five_mul_sum_cap_comb (n : ℕ) :
    5 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * w n k =
      ((n : ℤ) + 1) * Nat.lucas (n + 1) - fibSeq n - 10 * fibSeq (n + 1) + 5 * n + 10 := by
  by_cases hn3 : 3 ≤ n
  · have hpart : (Finset.univ : Finset (MarkedOneBinComp n)).card =
        (Finset.univ.filter (IsTrappedOne (n := n))).card +
          ((Finset.univ : Finset (MarkedOneBinComp n)) \ Finset.univ.filter IsTrappedOne).card := by
      rw [add_comm]
      exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).symm
    have hW : (Finset.univ.filter (IsTrappedOne (n := n))).card =
        ∑ k ∈ Finset.Icc 1 n, k * w n k := by
      rw [← Fintype.card_subtype, ← Fintype.card_congr (markedWaterOneBinCompEquiv n),
        card_markedWaterOneBinComp]
    have hU : (Finset.univ : Finset (MarkedOneBinComp n)).card =
        ∑ i ∈ Finset.range n, fibSeq i * fibSeq (n - 1 - i) := by
      rw [Finset.card_univ, card_markedOneBinComp]
    rw [hW, hU, card_markedOneBinComp_sdiff hn3] at hpart
    have hle1 : n + 1 ≤ fibSeq (n + 1) := nat_le_fibSeq (n + 1)
    have hle2 : n + 2 ≤ 2 * fibSeq (n + 1) := by omega
    have hpartZ := congrArg (Nat.cast (R := ℤ)) hpart
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hpartZ
    push_cast at hpartZ
    have hconv := five_mul_sum_fibSeq_conv n
    linarith
  · have hsum0 : ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * w n k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [w_eq_zero_of_pos_of_lt hk.1 (by omega), Nat.cast_zero, mul_zero]
    rw [hsum0, mul_zero]
    have hL : ∀ k, Nat.lucas (k + 1) = Nat.fib k + Nat.fib (k + 2) :=
      Nat.lucas_succ_eq_fib_add_fib_add_two
    have hf : ∀ k, fibSeq k = Nat.fib (k + 1) := fun _ ↦ rfl
    interval_cases n <;> simp only [hL, hf] <;> decide

end Papers.arxiv_2501_09931
