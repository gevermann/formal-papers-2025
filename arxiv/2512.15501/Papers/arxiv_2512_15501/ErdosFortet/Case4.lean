module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Papers.arxiv_2512_15501.ErdosFortet.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős–Fortet Sequence: Fourth-Order Zero-Sum Count

This module proves the exact fourth-order zero-sum tuple count $12 n^2 - 6 n + 56$ ($n \ge 4$)
for the Erdős–Fortet sequence $a_k = 2^k + 1$, combining the balanced `(2, 2)` split count
$2 n^2 - n$ and the sporadic `(3, 1)` split count $7$.

## Main declarations

- `Papers.arxiv_2512_15501.splitZeroSumCount_erdosFortet_two_two`: exact `(2, 2)`-split
  count $2 n^2 - n$ for every $n \in \mathbb{N}$.
- `Papers.arxiv_2512_15501.splitZeroSumCount_erdosFortet_three_one`: exact
  `(3, 1)`-split count $7$ for every $n \ge 4$.
- `Papers.arxiv_2512_15501.zeroSumCount_erdosFortet_four`: exact fourth-order signed
  zero-sum count $12 n^2 - 6 n + 56$ for every $n \ge 4$.

## Source correspondence

Formalizes the fourth-order Diophantine zero-sum count (`moment_4`, `moment_4_size`, `kappa_4`)
in Section 4 of `Cumulants.tex` (`arXiv:2512.15501v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators

/-- Exact `(2, 2)`-split zero-sum count for $a_k = 2^k + 1$ on $\{1, \dots, n\}$:
`splitZeroSumCount erdosFortetSeq 2 2 n = 2 * n^2 - n`. -/
theorem splitZeroSumCount_erdosFortet_two_two (n : ℕ) :
    (splitZeroSumCount erdosFortetSeq 2 2 n : ℤ) = 2 * (n : ℤ) ^ 2 - n := by
  rw [splitZeroSumCount_def]
  let S := Finset.Icc 1 n
  let A := (Fintype.piFinset (fun _ : Fin 2 ↦ S) ×ˢ
    Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter (fun xy ↦ xy.1 0 = xy.2 0 ∧ xy.1 1 = xy.2 1)
  let B := (Fintype.piFinset (fun _ : Fin 2 ↦ S) ×ˢ
    Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter (fun xy ↦ xy.1 0 = xy.2 1 ∧ xy.1 1 = xy.2 0)
  have hfilt :
      ((Fintype.piFinset (fun _ : Fin 2 ↦ S) ×ˢ
        Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter
        (fun xy ↦ ∑ i : Fin 2, erdosFortetSeq (xy.1 i) =
          ∑ j : Fin 2, erdosFortetSeq (xy.2 j))) = A ∪ B := by
    ext xy
    simp only [A, B, Finset.mem_filter, Finset.mem_union, Fin.sum_univ_two, erdosFortetSeq_def]
    have heq : (2 ^ xy.1 0 + 1 + (2 ^ xy.1 1 + 1) = 2 ^ xy.2 0 + 1 + (2 ^ xy.2 1 + 1)) ↔
        2 ^ xy.1 0 + 2 ^ xy.1 1 = 2 ^ xy.2 0 + 2 ^ xy.2 1 := by omega
    rw [heq, pow2_pair_eq_iff]
    tauto
  rw [hfilt, Finset.card_union]
  have hA : A.card = n ^ 2 := by
    have hbij : A.card = (Fintype.piFinset (fun _ : Fin 2 ↦ S)).card := by
      refine Finset.card_bij (fun xy _ ↦ xy.1)
        (fun xy hxy ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1)
        (fun xy₁ h₁ xy₂ h₂ h ↦ ?_)
        (fun x hx ↦ ⟨(x, x), by simp [A, hx], rfl⟩)
      simp only [A, Finset.mem_filter] at h₁ h₂
      refine Prod.ext h (funext fun j ↦ ?_)
      fin_cases j
      · change xy₁.2 0 = xy₂.2 0; rw [← h₁.2.1, ← h₂.2.1, h]
      · change xy₁.2 1 = xy₂.2 1; rw [← h₁.2.2, ← h₂.2.2, h]
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [S, Nat.card_Icc]
  have hB : B.card = n ^ 2 := by
    have hbij : B.card = (Fintype.piFinset (fun _ : Fin 2 ↦ S)).card := by
      refine Finset.card_bij (fun xy _ ↦ xy.1)
        (fun xy hxy ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1)
        (fun xy₁ h₁ xy₂ h₂ h ↦ ?_)
        (fun x hx ↦ ⟨(x, fun j : Fin 2 ↦ if j = 0 then x 1 else x 0), ?_, rfl⟩)
      · simp only [B, Finset.mem_filter] at h₁ h₂
        refine Prod.ext h (funext fun j ↦ ?_)
        fin_cases j
        · change xy₁.2 0 = xy₂.2 0; rw [← h₁.2.2, ← h₂.2.2, h]
        · change xy₁.2 1 = xy₂.2 1; rw [← h₁.2.1, ← h₂.2.1, h]
      · simp only [B, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
        refine ⟨⟨hx, fun j ↦ ?_⟩, rfl, rfl⟩
        fin_cases j <;> simpa using hx _
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp [S, Nat.card_Icc]
  have hI : (A ∩ B).card = n := by
    have hbij : (A ∩ B).card = S.card := by
      refine Finset.card_bij (fun xy _ ↦ xy.1 0)
        (fun xy hxy ↦ ?_) (fun xy₁ h₁ xy₂ h₂ h ↦ ?_) (fun k hk ↦ ?_)
      · simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          Fintype.mem_piFinset] at hxy
        exact hxy.1.1.1 0
      · simp only [A, B, Finset.mem_inter, Finset.mem_filter] at h₁ h₂
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · fin_cases i
          · exact h
          · change xy₁.1 1 = xy₂.1 1; omega
        · fin_cases j
          · change xy₁.2 0 = xy₂.2 0; omega
          · change xy₁.2 1 = xy₂.2 1; omega
      · refine ⟨(fun _ ↦ k, fun _ ↦ k), ?_, rfl⟩
        simp [A, B, Fintype.mem_piFinset, hk]
    rw [hbij]; simp [S, Nat.card_Icc]
  rw [hA, hB, hI]
  have hle : n ≤ n ^ 2 + n ^ 2 := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Exact `(3, 1)`-split zero-sum count for $a_k = 2^k + 1$ on $\{1, \dots, n\}$ with $n \ge 4$:
the sporadic solutions `(1, 1, 1; 3)` and permutations of `(3, 2, 1; 4)` contribute $7$ tuples. -/
theorem splitZeroSumCount_erdosFortet_three_one {n : ℕ} (hn : 4 ≤ n) :
    splitZeroSumCount erdosFortetSeq 3 1 n = 7 := by
  rw [splitZeroSumCount_def]
  let S := Finset.Icc 1 n
  let M : Finset (Multiset ℕ × Multiset ℕ) :=
    {({1, 1, 1}, {3}), ({3, 2, 1}, {4})}
  have hM : ∀ xy ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin 1 ↦ S),
      (∑ i : Fin 3, erdosFortetSeq (xy.1 i) = ∑ j : Fin 1, erdosFortetSeq (xy.2 j)) ↔
        (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M := by
    intro xy hxy
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, S] at hxy
    have hsum_eq :
        (∑ i : Fin 3, erdosFortetSeq (xy.1 i) = ∑ j : Fin 1, erdosFortetSeq (xy.2 j)) ↔
          (((1 ::ₘ tupleMultiset xy.1).map (2 ^ ·)).sum = 2 ^ xy.2 0) := by
      have h1 : ∑ i : Fin 3, erdosFortetSeq (xy.1 i) =
          ((tupleMultiset xy.1).map (2 ^ ·)).sum + 3 := by
        rw [← sum_eq_tupleMultiset_sum]
        simp [erdosFortetSeq_def, Finset.sum_add_distrib]
      have h2 : ∑ j : Fin 1, erdosFortetSeq (xy.2 j) = 2 ^ xy.2 0 + 1 := by
        simp [erdosFortetSeq_def]
      rw [h1, h2, Multiset.map_cons, Multiset.sum_cons]
      omega
    rw [hsum_eq, tupleMultiset_fin1]
    constructor
    · intro h
      have hcard : (1 ::ₘ tupleMultiset xy.1).card = 4 := by
        simp [tupleMultiset_card]
      obtain ⟨a, ⟨hs, hM'⟩ | ⟨hs, hM'⟩⟩ := multiset_pow2_sum_card4 hcard h
      · have h1mem : 1 ∈ ({a, a, a, a} : Multiset ℕ) := hs ▸ Multiset.mem_cons_self 1 _
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1mem
        have ha : a = 1 := by omega
        subst ha
        have hx : tupleMultiset xy.1 = {1, 1, 1} := (Multiset.cons_inj_right 1).mp hs
        simp [M, hx, hM']
      · have h1mem : 1 ∈ ({a + 2, a + 1, a, a} : Multiset ℕ) := hs ▸ Multiset.mem_cons_self 1 _
        have ha_ge : 1 ≤ a := by
          have hamem : a ∈ 1 ::ₘ tupleMultiset xy.1 := by rw [hs]; simp
          rcases Multiset.mem_cons.mp hamem with rfl | hmem
          · omega
          · obtain ⟨i, hi⟩ := (mem_tupleMultiset_iff xy.1 a).mp hmem
            exact hi ▸ (hxy.1 i).1
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1mem
        have ha : a = 1 := by omega
        subst ha
        have hx : tupleMultiset xy.1 = {3, 2, 1} := by
          have h' : 1 ::ₘ tupleMultiset xy.1 = 1 ::ₘ ({3, 2, 1} : Multiset ℕ) := by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
          exact (Multiset.cons_inj_right 1).mp h'
        simp [M, hx, hM']
    · intro hmem
      simp only [M, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Multiset.singleton_inj] at hmem
      rcases hmem with ⟨hx, hy'⟩ | ⟨hx, hy'⟩ <;> rw [hx, hy'] <;> decide
  rw [card_filter_eq_sum_orderedCount M hM]
  have hne : (({1, 1, 1}, {3}) : Multiset ℕ × Multiset ℕ) ≠ ({3, 2, 1}, {4}) := by decide
  rw [Finset.sum_pair hne]
  have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2S : 2 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3S : 3 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h4S : 4 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [orderedCount_triple_all_eq h1S, orderedCount_singleton h3S,
    orderedCount_triple_distinct h3S h2S h1S (by omega) (by omega) (by omega),
    orderedCount_singleton h4S]

/-- For every $n \ge 4$, the number of signed zero-sum 4-tuples for $a_k = 2^k + 1$ with indices in
$\{1, \dots, n\}$ is $12 n^2 - 6 n + 56$. -/
theorem zeroSumCount_erdosFortet_four {n : ℕ} (hn : 4 ≤ n) :
    (zeroSumCount erdosFortetSeq 4 n : ℤ) = 12 * (n : ℤ) ^ 2 - 6 * n + 56 := by
  rw [zeroSumCount_eq_sum_choose_mul_split]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h04 : splitZeroSumCount erdosFortetSeq 0 4 n = 0 :=
    splitZeroSumCount_zero_left (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h40 : splitZeroSumCount erdosFortetSeq 4 0 n = 0 :=
    splitZeroSumCount_zero_right (fun k _ ↦ erdosFortetSeq_pos k) (by omega) n
  have h31 : splitZeroSumCount erdosFortetSeq 3 1 n = 7 :=
    splitZeroSumCount_erdosFortet_three_one hn
  have h13 : splitZeroSumCount erdosFortetSeq 1 3 n = 7 := by
    rw [splitZeroSumCount_comm]; exact h31
  have h22 := splitZeroSumCount_erdosFortet_two_two n
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  rw [h04, h40, h13, h31, hc1, hc2, hc3]
  push_cast
  linarith

end Papers.arxiv_2512_15501
