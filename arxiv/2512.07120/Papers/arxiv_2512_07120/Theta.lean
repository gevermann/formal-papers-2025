module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling

import Papers.arxiv_2512_07120.Combinatorics

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theta Graphs: Chromatic Features via Stirling Numbers (`arXiv:2512.07120`, Section 4)

This module formalizes all results of Section 4 of `arXiv:2512.07120` (`main.tex:150–227`) for
theta graphs $\Theta_n$ (`thetaGraph n`), including Theorem 2 (`thm:theta`), Algorithm 1
(`alg:theta`), the Bell-number total partition count (Corollary 3, `main.tex:209–215`), and the
small-$k$ explicit formulas (Corollary 4, `main.tex:219–227`), together with the boundary
counterexample at $n = 3$ for $r_{n-1}(\Theta_n) = 1$.

## Main definitions

* `computeThetaFeatureVector`: computable direct-evaluation algorithm (`alg:theta`,
  `main.tex:184–201`) returning $\mathcal{F}(\Theta_n) \in \mathbb{N}^n$.

## Main results

* `bichromaticPartitionCount_thetaGraph`: exact piecewise formula (Theorem 2, `thm:theta`,
  `main.tex:154–166`) for $r_k(\Theta_n)$ ($n \ge 3$): $0$ for $k = 1$ or $k \ge n$,
  $2^{n-2} + 1$ for $k = 2$, and $S(n - 2, k - 1)$ for $3 \le k \le n - 1$.
* `computeThetaFeatureVector_eq`: correctness of Algorithm 1 (`alg:theta`).
* `sum_bichromaticPartitionCount_thetaGraph_eq_bell`: total partition count
  $\sum_{k=2}^{n-1} r_k(\Theta_n) = 2^{n-2} + B_{n-2}$ (Corollary 3, `main.tex:209–215`).
* `bichromaticPartitionCount_thetaGraph_three`, `bichromaticPartitionCount_thetaGraph_four`,
  `bichromaticPartitionCount_thetaGraph_sub_one`: closed forms for $k = 3, 4, n - 1$
  (Corollary 4, `main.tex:219–227`), with `cor_theta_sub_one_counterexample_three` witnessing that
  $r_{n-1}(\Theta_n) = 1$ requires $n \ge 4$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_07120

/-! ### 1. Structural Characterization of Bichromatic Partitions of $\Theta_n$ -/

section ThetaStructure

/-- A partition `P` of `thetaGraph n` satisfies the bichromatic triangle constraint iff every
triangle `(a, b, c_i)` uses exactly two parts. -/
theorem isBichromaticTrianglePartition_thetaGraph_iff (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2)))) :
    IsBichromaticTrianglePartition (thetaGraph n) P ↔
      ∀ i : Fin (n - 2),
        IsBichromaticTriple (P.part (.inl false)) (P.part (.inl true)) (P.part (.inr i)) := by
  rw [isBichromaticTrianglePartition_iff]
  constructor
  · intro h i
    exact h (by simp : (thetaGraph n).Adj (.inl false) (.inl true))
      (by simp : (thetaGraph n).Adj (.inl false) (.inr i))
      (by simp : (thetaGraph n).Adj (.inl true) (.inr i))
  · intro h u v w huv huw hvw
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        cases w with
        | inl z =>
          simp only [thetaGraph_adj] at huv huw hvw
          cases x <;> cases y <;> cases z <;> simp_all
        | inr i =>
          simp only [thetaGraph_adj] at huv
          cases x <;> cases y
          · exact (huv rfl).elim
          · exact h i
          · exact isBichromaticTriple_symm12 (h i)
          · exact (huv rfl).elim
      | inr i =>
        cases w with
        | inl z =>
          simp only [thetaGraph_adj] at huw
          cases x <;> cases z
          · exact (huw rfl).elim
          · exact isBichromaticTriple_symm23 (h i)
          · exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12 (h i))
          · exact (huw rfl).elim
        | inr j => exact False.elim (thetaGraph_adj.mp hvw)
    | inr i =>
      cases v with
      | inl y =>
        cases w with
        | inl z =>
          simp only [thetaGraph_adj] at hvw
          cases y <;> cases z
          · exact (hvw rfl).elim
          · exact isBichromaticTriple_symm12 (isBichromaticTriple_symm23 (h i))
          · exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12
              (isBichromaticTriple_symm23 (h i)))
          · exact (hvw rfl).elim
        | inr j => exact False.elim (thetaGraph_adj.mp huw)
      | inr j => exact False.elim (thetaGraph_adj.mp huv)

end ThetaStructure

/-! ### 2. Theorem 2: Exact Chromatic Feature Vector for $\Theta_n$ -/

section ThetaTheorem

/-- Case `k = 1` of Theorem 2 (`thm:theta`): $r_1(\Theta_n) = 0$ for `3 ≤ n`. -/
theorem bichromaticPartitionCount_thetaGraph_one {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (thetaGraph n) 1 = 0 :=
  bichromaticPartitionCount_one_eq_zero_of_triangle
    (u := .inl false) (v := .inl true) (w := .inr ⟨0, by omega⟩)
    (by simp) (by simp) (by simp)

/-- Case `k ≥ n` of Theorem 2 (`thm:theta`): $r_k(\Theta_n) = 0$ for `3 ≤ n ≤ k`. -/
theorem bichromaticPartitionCount_thetaGraph_of_ge {n k : ℕ} (hn : 3 ≤ n) (hk : n ≤ k) :
    bichromaticPartitionCount (thetaGraph n) k = 0 :=
  bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle
    (u := .inl false) (v := .inl true) (w := .inr ⟨0, by omega⟩)
    (by simp) (by simp) (by simp)
    (by rw [Nat.card_eq_fintype_card, card_thetaGraph_verts (by omega)]; exact hk)

private def inrEmb (n : ℕ) : Fin (n - 2) ↪ Bool ⊕ Fin (n - 2) :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def thetaTwoPartOfSubset {n : ℕ} (S : Finset (Fin (n - 2))) :
    Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) where
  parts := {insert (.inl false) (S.map (inrEmb n)),
    insert (.inl true) ((Finset.univ \ S).map (inrEmb n))}
  supIndep := by
    let A : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl false) (S.map (inrEmb n))
    let B : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl true) ((Finset.univ \ S).map (inrEmb n))
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, inrEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hxA hxB
      rcases hxA with rfl | ⟨i, hiS, rfl⟩
      · rcases hxB with h | ⟨_, _, h⟩ <;> simp at h
      · rcases hxB with h | ⟨j, hj, hij⟩
        · simp at h
        · exact hj (Sum.inr.inj hij ▸ hiS)
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hne rfl).elim
  sup_parts := by
    let A : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl false) (S.map (inrEmb n))
    let B : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl true) ((Finset.univ \ S).map (inrEmb n))
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    cases x with
    | inl b =>
      cases b
      · exact ⟨A, Or.inl rfl, Finset.mem_insert_self _ _⟩
      · exact ⟨B, Or.inr rfl, Finset.mem_insert_self _ _⟩
    | inr i =>
      by_cases hi : i ∈ S
      · exact ⟨A, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩
      · exact ⟨B, Or.inr rfl, Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.insert_ne_empty _ _).symm, (Finset.insert_ne_empty _ _).symm⟩

private def thetaTwoPartSame {n : ℕ} (hn : 3 ≤ n) :
    Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) where
  parts := {{.inl false, .inl true}, Finset.univ.map (inrEmb n)}
  supIndep := by
    let A : Finset (Bool ⊕ Fin (n - 2)) := {.inl false, .inl true}
    let B : Finset (Bool ⊕ Fin (n - 2)) := Finset.univ.map (inrEmb n)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, inrEmb, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hxA hxB
      obtain ⟨_, rfl⟩ := hxB
      rcases hxA with h | h <;> simp at h
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hne rfl).elim
  sup_parts := by
    let A : Finset (Bool ⊕ Fin (n - 2)) := {.inl false, .inl true}
    let B : Finset (Bool ⊕ Fin (n - 2)) := Finset.univ.map (inrEmb n)
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    cases x with
    | inl b =>
      cases b
      · exact ⟨A, Or.inl rfl, by simp [A]⟩
      · exact ⟨A, Or.inl rfl, by simp [A]⟩
    | inr i =>
      exact ⟨B, Or.inr rfl, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  bot_notMem := by
    have hBne : (Finset.univ.map (inrEmb n) : Finset (Bool ⊕ Fin (n - 2))) ≠ ∅ := by
      intro h
      have hmem : (Sum.inr ⟨0, by omega⟩ : Bool ⊕ Fin (n - 2)) ∈ Finset.univ.map (inrEmb n) :=
        Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      exact Finset.notMem_empty _ (h ▸ hmem)
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.insert_ne_empty _ _).symm, hBne.symm⟩

private lemma thetaTwoPartSame_parts {n : ℕ} (hn : 3 ≤ n) :
    (thetaTwoPartSame hn).parts =
      ({{.inl false, .inl true}, Finset.univ.map (inrEmb n)} :
        Finset (Finset (Bool ⊕ Fin (n - 2)))) := rfl

private lemma thetaTwoPartOfSubset_parts {n : ℕ} (S : Finset (Fin (n - 2))) :
    (thetaTwoPartOfSubset S).parts =
      ({insert (.inl false) (S.map (inrEmb n)),
        insert (.inl true) ((Finset.univ \ S).map (inrEmb n))} :
        Finset (Finset (Bool ⊕ Fin (n - 2)))) := rfl

/-- Case `k = 2` of Theorem 2 (`thm:theta`, `main.tex:160`):
for `3 ≤ n`, $r_2(\Theta_n) = 2^{n - 2} + 1$. -/
theorem bichromaticPartitionCount_thetaGraph_two {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (thetaGraph n) 2 = 2 ^ (n - 2) + 1 := by
  let _ : DecidablePred (fun P : Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) ↦
      IsBichromaticTrianglePartition (thetaGraph n) P ∧ P.parts.card = 2) :=
    Classical.decPred _
  rw [bichromaticPartitionCount_eq_filter_card]
  let All :=
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))))).filter
      fun P ↦ IsBichromaticTrianglePartition (thetaGraph n) P ∧ P.parts.card = 2
  let Same := All.filter fun P ↦ P.part (.inl false) = P.part (.inl true)
  let Diff := All.filter fun P ↦ P.part (.inl false) ≠ P.part (.inl true)
  have hsplit : All.card = Diff.card + Same.card := by
    rw [add_comm]
    simpa [Same, Diff] using (Finset.card_filter_add_card_filter_not
      (s := All) (p := fun P ↦ P.part (.inl false) = P.part (.inl true))).symm
  have hSame : Same.card = 1 := by
    have hEq : Same = {thetaTwoPartSame hn} := by
      ext P
      simp only [Same, All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hBichrom, hcard⟩, hab⟩
        have htri := (isBichromaticTrianglePartition_thetaGraph_iff n P).mp hBichrom
        have hpart_a : P.part (.inl false) = {.inl false, .inl true} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            cases x with
            | inl b => cases b <;> simp
            | inr i =>
              exfalso
              have hci : P.part (.inr i) = P.part (.inl false) :=
                P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) hx
              rcases isBichromaticTriple_iff.mp (htri i) with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
              · exact hne hci.symm
              · exact hne hab
              · exact hne hab.symm
          · rintro (rfl | rfl)
            · exact P.mem_part (Finset.mem_univ _)
            · exact hab ▸ P.mem_part (Finset.mem_univ _)
        obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hcard
        have hAmem : P.part (.inl false) ∈ ({A, B} : Finset _) :=
          hparts ▸ P.part_mem.mpr (Finset.mem_univ _)
        have hother_eq : ∀ s ∈ P.parts, s ≠ {.inl false, .inl true} →
            s = Finset.univ.map (inrEmb n) := by
          intro s hs hsne
          ext x
          simp only [inrEmb, Finset.mem_map, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hxs
            cases x with
            | inl b =>
              exfalso
              have hxb : (.inl b : Bool ⊕ Fin (n - 2)) ∈ P.part (.inl false) := by
                rw [hpart_a]; cases b <;> simp
              exact hsne (hpart_a ▸ P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ _))
                hxs hxb)
            | inr i => exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩
            have hi_ne : P.part (.inr i) ≠ {.inl false, .inl true} := by
              intro hEq
              have hi_eq : P.part (.inr i) = P.part (.inl false) := hEq.trans hpart_a.symm
              rcases isBichromaticTriple_iff.mp (htri i) with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
              · exact hne hi_eq.symm
              · exact hne hab
              · exact hne hab.symm
            have hi_mem : P.part (.inr i) ∈ ({A, B} : Finset _) :=
              hparts ▸ P.part_mem.mpr (Finset.mem_univ _)
            have hs_mem : s ∈ ({A, B} : Finset _) := hparts ▸ hs
            rw [hpart_a] at hAmem
            have hseq : P.part (.inr i) = s := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hAmem hi_mem hs_mem
              rcases hAmem with rfl | rfl <;> rcases hi_mem with h1 | h1 <;>
                rcases hs_mem with h2 | h2
              · exact (hi_ne h1).elim
              · exact (hi_ne h1).elim
              · exact (hsne h2).elim
              · exact h1.trans h2.symm
              · exact h1.trans h2.symm
              · exact (hsne h2).elim
              · exact (hi_ne h1).elim
              · exact (hi_ne h1).elim
            exact hseq ▸ P.mem_part (Finset.mem_univ _)
        apply Finpartition.ext
        rw [thetaTwoPartSame_parts hn]
        ext s
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hs
          by_cases h1 : s = {.inl false, .inl true}
          · exact Or.inl h1
          · exact Or.inr (hother_eq s hs h1)
        · rintro (rfl | rfl)
          · exact hpart_a ▸ P.part_mem.mpr (Finset.mem_univ _)
          · have hci_mem : P.part (.inr ⟨0, by omega⟩) ∈ P.parts :=
              P.part_mem.mpr (Finset.mem_univ _)
            have hci_ne : P.part (.inr ⟨0, by omega⟩) ≠ {.inl false, .inl true} := by
              intro hEq
              have hi_eq := hEq.trans hpart_a.symm
              rcases isBichromaticTriple_iff.mp (htri ⟨0, by omega⟩) with
                ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
              · exact hne hi_eq.symm
              · exact hne hab
              · exact hne hab.symm
            exact (hother_eq _ hci_mem hci_ne) ▸ hci_mem
      · rintro rfl
        have hne_parts : ({.inl false, .inl true} : Finset (Bool ⊕ Fin (n - 2))) ≠
            Finset.univ.map (inrEmb n) := by
          intro h
          have hmem : (.inl false : Bool ⊕ Fin (n - 2)) ∈ Finset.univ.map (inrEmb n) :=
            h ▸ Finset.mem_insert_self _ _
          simp [inrEmb] at hmem
        have hpa : (thetaTwoPartSame hn).part (.inl false) = {.inl false, .inl true} :=
          (thetaTwoPartSame hn).part_eq_of_mem (Finset.mem_insert_self _ _) (by simp)
        have hpb : (thetaTwoPartSame hn).part (.inl true) = {.inl false, .inl true} :=
          (thetaTwoPartSame hn).part_eq_of_mem (Finset.mem_insert_self _ _) (by simp)
        have hpi : ∀ i : Fin (n - 2),
            (thetaTwoPartSame hn).part (.inr i) = Finset.univ.map (inrEmb n) := fun i ↦
          (thetaTwoPartSame hn).part_eq_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        refine ⟨⟨(isBichromaticTrianglePartition_thetaGraph_iff n _).mpr fun i ↦ ?_, ?_⟩,
          hpa.trans hpb.symm⟩
        · rw [hpa, hpb, hpi i, isBichromaticTriple_iff]
          exact Or.inl ⟨rfl, hne_parts⟩
        · rw [thetaTwoPartSame_parts hn]
          exact Finset.card_pair hne_parts
    rw [hEq, Finset.card_singleton]
  have hDiff : Diff.card = 2 ^ (n - 2) := by
    have hpow : (Finset.univ : Finset (Finset (Fin (n - 2)))).card = 2 ^ (n - 2) := by
      simp [Fintype.card_finset, Fintype.card_fin]
    rw [← hpow]
    symm
    refine Finset.card_bij (fun S _ ↦ thetaTwoPartOfSubset S) ?_ ?_ ?_
    · intro S _
      let A : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl false) (S.map (inrEmb n))
      let B : Finset (Bool ⊕ Fin (n - 2)) := insert (.inl true) ((Finset.univ \ S).map (inrEmb n))
      have hABne : A ≠ B := by
        intro h
        have hmem : (.inl false : Bool ⊕ Fin (n - 2)) ∈ B := h ▸ Finset.mem_insert_self _ _
        simp [B, inrEmb] at hmem
      have hpa : (thetaTwoPartOfSubset S).part (.inl false) = A :=
        (thetaTwoPartOfSubset S).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _)
      have hpb : (thetaTwoPartOfSubset S).part (.inl true) = B :=
        (thetaTwoPartOfSubset S).part_eq_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _)
      simp only [Diff, All, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨(isBichromaticTrianglePartition_thetaGraph_iff n _).mpr fun i ↦ ?_, ?_⟩,
        by rw [hpa, hpb]; exact hABne⟩
      · by_cases hi : i ∈ S
        · have hpi : (thetaTwoPartOfSubset S).part (.inr i) = A :=
            (thetaTwoPartOfSubset S).part_eq_of_mem (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
          rw [hpa, hpb, hpi, isBichromaticTriple_iff]
          exact Or.inr (Or.inl ⟨rfl, hABne⟩)
        · have hpi : (thetaTwoPartOfSubset S).part (.inr i) = B :=
            (thetaTwoPartOfSubset S).part_eq_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩))
          rw [hpa, hpb, hpi, isBichromaticTriple_iff]
          exact Or.inr (Or.inr ⟨rfl, hABne.symm⟩)
      · change ({A, B} : Finset _).card = 2
        exact Finset.card_pair hABne
    · intro S₁ _ S₂ _ heq
      have hpa := congrArg (fun P : Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) ↦
        P.part (.inl false)) heq
      have h1 : (thetaTwoPartOfSubset S₁).part (.inl false) =
          insert (.inl false) (S₁.map (inrEmb n)) :=
        (thetaTwoPartOfSubset S₁).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _)
      have h2 : (thetaTwoPartOfSubset S₂).part (.inl false) =
          insert (.inl false) (S₂.map (inrEmb n)) :=
        (thetaTwoPartOfSubset S₂).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _)
      rw [h1, h2] at hpa
      ext i
      have hi := Finset.ext_iff.mp hpa (.inr i)
      simpa [inrEmb] using hi
    · intro P hP
      simp only [Diff, All, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨⟨_, hcard⟩, hab⟩ := hP
      let S : Finset (Fin (n - 2)) := Finset.univ.filter fun i ↦
        (.inr i : Bool ⊕ Fin (n - 2)) ∈ P.part (.inl false)
      have hparts2 : P.parts = {P.part (.inl false), P.part (.inl true)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> exact P.part_mem.mpr (Finset.mem_univ _)
        · rw [hcard, Finset.card_pair hab]
      have hA_eq : P.part (.inl false) = insert (.inl false) (S.map (inrEmb n)) := by
        ext x
        simp only [S, inrEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        cases x with
        | inl b =>
          cases b
          · simp [P.mem_part (Finset.mem_univ _)]
          · simp only [Sum.inl.injEq, Bool.true_eq_false, reduceCtorEq, and_false, exists_false,
              or_self, iff_false]
            intro hmem
            exact hab (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) hmem).symm
        | inr i => simp
      have hB_eq : P.part (.inl true) =
          insert (.inl true) ((Finset.univ \ S).map (inrEmb n)) := by
        ext x
        simp only [S, inrEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        cases x with
        | inl b =>
          cases b
          · simp only [Sum.inl.injEq, Bool.false_eq_true, reduceCtorEq, and_false, exists_false,
              or_self, iff_false]
            intro hmem
            exact hab (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) hmem)
          · simp [P.mem_part (Finset.mem_univ _)]
        | inr i =>
          simp only [reduceCtorEq, Sum.inr.injEq, exists_eq_right, false_or]
          constructor
          · intro hmem hmemA
            exact hab (P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ _))
              (P.part_mem.mpr (Finset.mem_univ _)) hmemA hmem)
          · intro hnotA
            have hpm : P.part (.inr i) ∈ ({P.part (.inl false), P.part (.inl true)} : Finset _) :=
              hparts2 ▸ P.part_mem.mpr (Finset.mem_univ _)
            rcases Finset.mem_insert.mp hpm with h1 | h2
            · exact (hnotA (h1 ▸ P.mem_part (Finset.mem_univ _))).elim
            · exact Finset.mem_singleton.mp h2 ▸ P.mem_part (Finset.mem_univ _)
      refine ⟨S, Finset.mem_univ _, ?_⟩
      apply Finpartition.ext
      rw [thetaTwoPartOfSubset_parts S, hparts2, hA_eq, hB_eq]
  change All.card = 2 ^ (n - 2) + 1
  rw [hsplit, hDiff, hSame]

/-- Case `3 ≤ k ≤ n - 1` of Theorem 2 (`thm:theta`, `main.tex:161`):
for `3 ≤ k`, $r_k(\Theta_n) = S(n - 2, k - 1)$ (which also vanishes when `k ≥ n`). -/
theorem bichromaticPartitionCount_thetaGraph_ge_three {n k : ℕ} (hk : 3 ≤ k) :
    bichromaticPartitionCount (thetaGraph n) k = (n - 2).stirlingSecond (k - 1) := by
  classical
  have hst : (n - 2).stirlingSecond (k - 1) =
      #{Q : Finpartition (Finset.univ : Finset (Fin (n - 2))) | Q.parts.card = k - 1} := by
    simpa [Fintype.card_fin] using (card_finpartition_univ_parts_eq (α := Fin (n - 2)) (k - 1)).symm
  rw [bichromaticPartitionCount_eq_filter_card, hst]
  have hSameOfGeThree : ∀ P : Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))),
      IsBichromaticTrianglePartition (thetaGraph n) P → P.parts.card = k →
      P.part (.inl false) = P.part (.inl true) := by
    intro P hP hcard
    by_contra hne
    have htri := (isBichromaticTrianglePartition_thetaGraph_iff n P).mp hP
    have hsub : P.parts ⊆ {P.part (.inl false), P.part (.inl true)} := by
      intro s hs
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
      rw [← P.part_eq_of_mem hs hx]
      cases x with
      | inl b => cases b <;> simp
      | inr i =>
        rcases isBichromaticTriple_iff.mp (htri i) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (hne h).elim
        · simp [h]
        · simp [h]
    have hle : P.parts.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  -- Bijection with (k-1)-part Finpartitions of Fin (n - 2)
  let inrEmb : Fin (n - 2) ↪ Bool ⊕ Fin (n - 2) := ⟨Sum.inr, Sum.inr_injective⟩
  let toTheta : Finpartition (Finset.univ : Finset (Fin (n - 2))) →
      Finpartition (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) := fun Q ↦
    { parts := insert ({.inl false, .inl true} : Finset (Bool ⊕ Fin (n - 2)))
        (Q.parts.image fun s ↦ s.map inrEmb)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro x hx y hy hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨sa, hsa, rfl⟩ <;> rcases hy with rfl | ⟨sb, hsb, rfl⟩
        · exact (hne rfl).elim
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          simp only [Finset.mem_map] at hz2
          obtain ⟨_, _, rfl⟩ := hz2
          rcases hz1 with h | h <;> simp [inrEmb] at h
        · dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_right]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          simp only [Finset.mem_map] at hz2
          obtain ⟨_, _, rfl⟩ := hz2
          rcases hz1 with h | h <;> simp [inrEmb] at h
        · have hsne : sa ≠ sb := fun h ↦ hne (by subst h; rfl)
          dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_map] at hz1 hz2
          obtain ⟨i, hi, rfl⟩ := hz1
          obtain ⟨j, hj, hij⟩ := hz2
          have hji : j = i := inrEmb.injective hij
          subst hji
          exact Finset.disjoint_left.mp (Q.disjoint hsa hsb hsne) hi hj
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, iff_true]
        cases x with
        | inl b => exact ⟨{.inl false, .inl true}, Or.inl rfl, by cases b <;> simp⟩
        | inr i =>
          exact ⟨(Q.part i).map inrEmb,
            Or.inr ⟨Q.part i, Q.part_mem.mpr (Finset.mem_univ i), rfl⟩,
            Finset.mem_map.mpr ⟨i, Q.mem_part (Finset.mem_univ i), rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or,
          not_exists, not_and]
        refine ⟨(Finset.insert_ne_empty _ _).symm, fun s hs h0 ↦ ?_⟩
        obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hs
        exact Finset.notMem_empty (Sum.inr i) (h0 ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩) }
  symm
  refine Finset.card_bij (fun Q _ ↦ toTheta Q) ?_ ?_ ?_
  · intro Q hQ
    have hcardQ : Q.parts.card = k - 1 := (Finset.mem_filter.mp hQ).2
    have hnot : ({.inl false, .inl true} : Finset (Bool ⊕ Fin (n - 2))) ∉
        Q.parts.image (fun s ↦ s.map inrEmb) := by
      intro hmem
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
      have ha : (.inl false : Bool ⊕ Fin (n - 2)) ∈ s.map inrEmb :=
        hs ▸ Finset.mem_insert_self _ _
      simp [inrEmb] at ha
    have himg_inj : Function.Injective (fun s : Finset (Fin (n - 2)) ↦ s.map inrEmb) := by
      intro s₁ s₂ h
      ext i
      simpa [inrEmb] using Finset.ext_iff.mp h (.inr i)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isBichromaticTrianglePartition_thetaGraph_iff n _).mpr fun i ↦ ?_,
      ?_⟩
    · have hpa : (toTheta Q).part (.inl false) = {.inl false, .inl true} :=
        (toTheta Q).part_eq_of_mem (Finset.mem_insert_self _ _) (by simp)
      have hpb : (toTheta Q).part (.inl true) = {.inl false, .inl true} :=
        (toTheta Q).part_eq_of_mem (Finset.mem_insert_self _ _) (by simp)
      have hpi : (toTheta Q).part (.inr i) = (Q.part i).map inrEmb :=
        (toTheta Q).part_eq_of_mem
          (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Q.part_mem.mpr (Finset.mem_univ i))))
          (Finset.mem_map.mpr ⟨i, Q.mem_part (Finset.mem_univ i), rfl⟩)
      rw [hpa, hpb, hpi, isBichromaticTriple_iff]
      refine Or.inl ⟨rfl, fun h ↦ ?_⟩
      have ha : (.inl false : Bool ⊕ Fin (n - 2)) ∈ (Q.part i).map inrEmb :=
        h ▸ Finset.mem_insert_self _ _
      simp [inrEmb] at ha
    · change (insert ({.inl false, .inl true} : Finset _)
        (Q.parts.image fun s ↦ s.map inrEmb)).card = k
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ himg_inj, hcardQ]
      omega
  · intro Q₁ _ Q₂ _ heq
    have hparts := congrArg Finpartition.parts heq
    have hnot (Q : Finpartition (Finset.univ : Finset (Fin (n - 2)))) :
        ({.inl false, .inl true} : Finset (Bool ⊕ Fin (n - 2))) ∉
          Q.parts.image (fun s ↦ s.map inrEmb) := by
      intro hmem
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
      have ha : (.inl false : Bool ⊕ Fin (n - 2)) ∈ s.map inrEmb :=
        hs ▸ Finset.mem_insert_self _ _
      simp [inrEmb] at ha
    have her : Q₁.parts.image (fun s ↦ s.map inrEmb) = Q₂.parts.image (fun s ↦ s.map inrEmb) := by
      have := congrArg (fun u ↦ u.erase ({.inl false, .inl true} : Finset _)) hparts
      simpa [toTheta, Finset.erase_insert (hnot Q₁), Finset.erase_insert (hnot Q₂)] using this
    ext s
    have hm := Finset.ext_iff.mp her (s.map inrEmb)
    have himg_inj : Function.Injective (fun t : Finset (Fin (n - 2)) ↦ t.map inrEmb) := by
      intro s₁ s₂ h
      ext i
      simpa [inrEmb] using Finset.ext_iff.mp h (.inr i)
    simp only [Finset.mem_image] at hm
    constructor
    · intro hs
      obtain ⟨t, ht, hts⟩ := hm.mp ⟨s, hs, rfl⟩
      exact himg_inj hts ▸ ht
    · intro hs
      obtain ⟨t, ht, hts⟩ := hm.mpr ⟨s, hs, rfl⟩
      exact himg_inj hts ▸ ht
  · intro P hP
    obtain ⟨_, hBichrom, hcard⟩ := Finset.mem_filter.mp hP
    have hab := hSameOfGeThree P hBichrom hcard
    have htri := (isBichromaticTrianglePartition_thetaGraph_iff n P).mp hBichrom
    have hpart_a : P.part (.inl false) = {.inl false, .inl true} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        cases x with
        | inl b => cases b <;> simp
        | inr i =>
          exfalso
          have hci := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) hx
          rcases isBichromaticTriple_iff.mp (htri i) with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
          · exact hne hci.symm
          · exact hne hab
          · exact hne hab.symm
      · rintro (rfl | rfl)
        · exact P.mem_part (Finset.mem_univ _)
        · exact hab ▸ P.mem_part (Finset.mem_univ _)
    have hcenter_mem : ({.inl false, .inl true} : Finset (Bool ⊕ Fin (n - 2))) ∈ P.parts :=
      hpart_a ▸ P.part_mem.mpr (Finset.mem_univ _)
    let rest := P.parts.erase {.inl false, .inl true}
    have hrest_inr : ∀ s ∈ rest, ∀ x ∈ s, ∃ i : Fin (n - 2), x = .inr i := by
      intro s hs x hx
      obtain ⟨hsne, hsP⟩ := Finset.mem_erase.mp hs
      cases x with
      | inl b =>
        exfalso
        have hxb : (.inl b : Bool ⊕ Fin (n - 2)) ∈ P.part (.inl false) := by
          rw [hpart_a]; cases b <;> simp
        exact hsne (hpart_a ▸ P.eq_of_mem_parts hsP (P.part_mem.mpr (Finset.mem_univ _)) hx hxb)
      | inr i => exact ⟨i, rfl⟩
    let pullback : Finset (Bool ⊕ Fin (n - 2)) → Finset (Fin (n - 2)) :=
      fun s ↦ Finset.univ.filter fun i ↦ .inr i ∈ s
    have hmap_pull : ∀ s ∈ rest, (pullback s).map inrEmb = s := by
      intro s hs
      ext x
      simp only [pullback, inrEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨i, rfl⟩ := hrest_inr s hs x hx
        exact ⟨i, hx, rfl⟩
    let Q : Finpartition (Finset.univ : Finset (Fin (n - 2))) :=
      { parts := rest.image pullback
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro x hx y hy hne
          simp only [Finset.mem_coe, Finset.mem_image] at hx hy
          obtain ⟨sx, hsx, rfl⟩ := hx
          obtain ⟨sy, hsy, rfl⟩ := hy
          have hsne : sx ≠ sy := fun h ↦ hne (by subst h; rfl)
          dsimp only [Function.onFun, id_eq]
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          exact Finset.disjoint_left.mp
            (P.disjoint (Finset.mem_of_mem_erase hsx) (Finset.mem_of_mem_erase hsy) hsne) hi1 hi2
        sup_parts := by
          ext i
          simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
          have hpi_ne : P.part (.inr i) ≠ {.inl false, .inl true} := by
            intro hEq
            have hci := hEq.trans hpart_a.symm
            rcases isBichromaticTriple_iff.mp (htri i) with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
            · exact hne hci.symm
            · exact hne hab
            · exact hne hab.symm
          refine ⟨pullback (P.part (.inr i)),
            ⟨P.part (.inr i), Finset.mem_erase.mpr ⟨hpi_ne, P.part_mem.mpr (Finset.mem_univ _)⟩,
              rfl⟩, ?_⟩
          simp [pullback, P.mem_part (Finset.mem_univ _)]
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro s hs h0
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hs)
          obtain ⟨i, rfl⟩ := hrest_inr s hs x hx
          have hi : i ∈ pullback s := by simp [pullback, hx]
          exact Finset.notMem_empty i (h0 ▸ hi) }
    have hpull_inj : Set.InjOn pullback (rest : Set (Finset (Bool ⊕ Fin (n - 2)))) := by
      intro s₁ hs₁ s₂ hs₂ h
      rw [← hmap_pull s₁ hs₁, ← hmap_pull s₂ hs₂, h]
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change (rest.image pullback).card = k - 1
      rw [Finset.card_image_of_injOn hpull_inj]
      simp only [rest, Finset.card_erase_of_mem hcenter_mem, hcard]
    · ext s
      change s ∈ insert ({.inl false, .inl true} : Finset _)
        ((rest.image pullback).image fun t ↦ t.map inrEmb) ↔ s ∈ P.parts
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
        · exact hcenter_mem
        · rw [hmap_pull t ht]
          exact Finset.mem_of_mem_erase ht
      · intro hs
        by_cases h1 : s = {.inl false, .inl true}
        · exact Or.inl h1
        · have hsrest : s ∈ rest := Finset.mem_erase.mpr ⟨h1, hs⟩
          exact Or.inr ⟨pullback s, ⟨s, hsrest, rfl⟩, hmap_pull s hsrest⟩

/-- **Theorem 2** (`thm:theta`, `main.tex:154–166`): for every theta graph $\Theta_n$ with
`3 ≤ n`, the chromatic feature vector under the bichromatic triangle constraint satisfies
$r_1(\Theta_n) = 0$, $r_2(\Theta_n) = 2^{n-2} + 1$, $r_k(\Theta_n) = S(n - 2, k - 1)$ for
$3 \le k \le n - 1$, and $r_k(\Theta_n) = 0$ for $k \ge n$. -/
theorem bichromaticPartitionCount_thetaGraph {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    bichromaticPartitionCount (thetaGraph n) k =
      if k = 0 then 0
      else if k = 1 then 0
      else if k = 2 then 2 ^ (n - 2) + 1
      else if k ≤ n - 1 then (n - 2).stirlingSecond (k - 1)
      else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    classical
    rw [bichromaticPartitionCount_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ h
    have hne : (Finset.univ : Finset (Bool ⊕ Fin (n - 2))) ≠ ⊥ := by
      simp only [Finset.bot_eq_empty, ne_eq, Finset.univ_eq_empty_iff]
      exact not_isEmpty_of_nonempty (α := Bool ⊕ Fin (n - 2))
    exact (P.parts_nonempty hne).card_pos.ne' h.2
  · by_cases hk1 : k = 1
    · subst hk1
      simp [bichromaticPartitionCount_thetaGraph_one hn]
    · by_cases hk2 : k = 2
      · subst hk2
        simp [bichromaticPartitionCount_thetaGraph_two hn]
      · by_cases hkle : k ≤ n - 1
        · simp only [hk0, hk1, hk2, hkle, ↓reduceIte]
          exact bichromaticPartitionCount_thetaGraph_ge_three (by omega)
        · simp only [hk0, hk1, hk2, hkle, ↓reduceIte]
          exact bichromaticPartitionCount_thetaGraph_of_ge hn (by omega)

end ThetaTheorem

/-! ### 3. Algorithm 1 and Corollaries for $\Theta_n$ -/

section ThetaCorollaries

/-- **Algorithm 1** (`alg:theta`, `main.tex:184–201`): direct polynomial-time formula computing
the chromatic feature vector $\mathcal{F}(\Theta_n) = [r_1, \ldots, r_n]$ for `n ≥ 3`. -/
def computeThetaFeatureVector (n : ℕ) : Fin n → ℕ := fun i ↦
  let k := i.1 + 1
  if k = 1 then 0
  else if k = 2 then 2 ^ (n - 2) + 1
  else if k ≤ n - 1 then (n - 2).stirlingSecond (k - 1)
  else 0

/-- Correctness of Algorithm 1 (`alg:theta`): for `3 ≤ n` and every `i : Fin n`,
`computeThetaFeatureVector n i` equals $r_{i + 1}(\Theta_n)$. -/
theorem computeThetaFeatureVector_eq {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    computeThetaFeatureVector n i = bichromaticPartitionCount (thetaGraph n) (i.1 + 1) := by
  unfold computeThetaFeatureVector
  rw [bichromaticPartitionCount_thetaGraph hn (i.1 + 1)]
  simp

/-- **Corollary 3 (Part 1)** (`main.tex:209–215`): sum decomposition of proper partitions of
$\Theta_n$ across $2 \le k \le n - 1$. -/
theorem sum_bichromaticPartitionCount_thetaGraph {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1), bichromaticPartitionCount (thetaGraph n) k =
      2 ^ (n - 2) + 1 + ∑ k ∈ Finset.Icc 3 (n - 1), (n - 2).stirlingSecond (k - 1) := by
  have h2mem : 2 ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hsplit : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), bichromaticPartitionCount_thetaGraph_two hn]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  exact bichromaticPartitionCount_thetaGraph_ge_three hk3

/-- **Corollary 3 (Part 2)** (`main.tex:209–215`): the total number of bichromatic partitions
of $\Theta_n$ (`3 ≤ n`) equals $2^{n - 2} + B_{n - 2}$. -/
theorem sum_bichromaticPartitionCount_thetaGraph_eq_bell {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1), bichromaticPartitionCount (thetaGraph n) k =
      2 ^ (n - 2) + (n - 2).bell := by
  rw [sum_bichromaticPartitionCount_thetaGraph hn, bell_eq_sum_stirlingSecond (n - 2)]
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 2 ≠ 0)
  have hsum_shift :
      ∑ k ∈ Finset.Icc 3 (n - 1), (n - 2).stirlingSecond (k - 1) =
        ∑ j ∈ Finset.Icc 2 (n - 2), (n - 2).stirlingSecond j := by
    refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro j hj
      have hj' : 2 ≤ j ∧ j ≤ n - 2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.add_sub_cancel j 1⟩
    · intro k _
      rfl
  have hbell_split :
      ∑ j ∈ Finset.range (n - 2 + 1), (n - 2).stirlingSecond j =
        1 + ∑ j ∈ Finset.Icc 2 (n - 2), (n - 2).stirlingSecond j := by
    have hr : Finset.range (n - 2 + 1) =
        insert 0 (insert 1 (Finset.Icc 2 (n - 2))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hm_eq,
      Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right, zero_add]
  rw [hsum_shift, hbell_split, add_assoc]

/-- **Corollary 4, $k = 3$** (`main.tex:222`): for `3 ≤ n`,
$r_3(\Theta_n) = S(n - 2, 2) = 2^{n - 3} - 1$. -/
theorem bichromaticPartitionCount_thetaGraph_three {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (thetaGraph n) 3 = (n - 2).stirlingSecond 2 ∧
      bichromaticPartitionCount (thetaGraph n) 3 = 2 ^ (n - 3) - 1 := by
  have h1 : bichromaticPartitionCount (thetaGraph n) 3 = (n - 2).stirlingSecond 2 :=
    bichromaticPartitionCount_thetaGraph_ge_three le_rfl
  refine ⟨h1, ?_⟩
  rw [h1, stirlingSecond_two (by omega), show n - 2 - 1 = n - 3 by omega]

/-- **Corollary 4, $k = 4$** (`main.tex:223`): for `3 ≤ n`,
$r_4(\Theta_n) = S(n - 2, 3) = \frac{1}{2}(3^{n - 3} - 2^{n - 2} + 1)$. -/
theorem bichromaticPartitionCount_thetaGraph_four {n : ℕ} (hn : 3 ≤ n) :
    bichromaticPartitionCount (thetaGraph n) 4 = (n - 2).stirlingSecond 3 ∧
      (bichromaticPartitionCount (thetaGraph n) 4 : ℚ) =
        (1 / 2 : ℚ) * ((3 : ℚ) ^ (n - 3) - (2 : ℚ) ^ (n - 2) + 1) := by
  have h1 : bichromaticPartitionCount (thetaGraph n) 4 = (n - 2).stirlingSecond 3 :=
    bichromaticPartitionCount_thetaGraph_ge_three (by omega)
  refine ⟨h1, ?_⟩
  rw [h1, stirlingSecond_three_rat (by omega), show n - 2 - 1 = n - 3 by omega]

/-- **Corollary 4, $k = n - 1$** (`main.tex:224`, sharp boundary `4 ≤ n`):
for `4 ≤ n`, $r_{n - 1}(\Theta_n) = S(n - 2, n - 2) = 1$. -/
theorem bichromaticPartitionCount_thetaGraph_sub_one {n : ℕ} (hn : 4 ≤ n) :
    bichromaticPartitionCount (thetaGraph n) (n - 1) = (n - 2).stirlingSecond (n - 2) ∧
      bichromaticPartitionCount (thetaGraph n) (n - 1) = 1 := by
  have h1 : bichromaticPartitionCount (thetaGraph n) (n - 1) =
      (n - 2).stirlingSecond (n - 2) := by
    have h := bichromaticPartitionCount_thetaGraph_ge_three (n := n) (k := n - 1) (by omega)
    rwa [show n - 1 - 1 = n - 2 by omega] at h
  exact ⟨h1, h1.trans (Nat.stirlingSecond_self (n - 2))⟩

/-- Boundary counterexample at `n = 3` for Corollary 4 (`main.tex:224`):
for `n = 3`, $k = n - 1 = 2$, so $r_{3 - 1}(\Theta_3) = r_2(\Theta_3) = 3 \ne 1 = S(1, 1)$. -/
theorem cor_theta_sub_one_counterexample_three :
    bichromaticPartitionCount (thetaGraph 3) (3 - 1) = 3 ∧
      bichromaticPartitionCount (thetaGraph 3) (3 - 1) ≠ (3 - 2).stirlingSecond (3 - 2) := by
  have h := bichromaticPartitionCount_thetaGraph_two (n := 3) le_rfl
  norm_num at h
  exact ⟨h, by rw [h]; decide⟩

end ThetaCorollaries

end Papers.arxiv_2512_07120
