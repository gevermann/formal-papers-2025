module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, "On the Ramsey–Turán Problem
   for 4-Cliques", arXiv:2503.00644, https://arxiv.org/abs/2503.00644, DOI:
   https://doi.org/10.1137/23m1619794. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyTuran
public import Papers.arxiv_2503_00644.MinDegree

import Mathlib.Tactic.FinCases

/-!
# Degree-Tier Decomposition, Graph Modification, and Final Edge Bound

This module formalizes the `{C₃, C₅, C₇}`-free edge bound and Step 5 of Section 3 of Csaba's
Regularity-lemma-free proof of the quantitative `K₄` Ramsey–Turán theorem (`arXiv:2503.00644`),
together with an explicit `20`-vertex counterexample and two sharp repairs for `\label{fuggmeret}`:

1. **Odd-cycle-free edge bound** (`card_edgeFinset_le_indepNum_sq_of_free_c3_c5_c7`): every finite
   `{C₃, C₅, C₇}`-free graph `F` satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`.
2. **Degree-tier decomposition** (`csabaHighDegPart`, `csabaMidDegPart`, `csabaLowDegPart`):
   partition of `A` relative to `B` into high- (`I_A`), middle- (`L_A`), and low-cross-degree
   (`M_A`) vertices, with pairwise disjointness, cardinality sum `#A`, and `sdiff` formulas.
3. **Graph modification** (`csabaModifiedGraph`): modified graph `G'` deleting internal edges
   incident to `L_A` in `A` and `L_B` in `B` while adding all cross-edges from `I_A ∪ L_A` to `B`
   and from `I_B ∪ L_B` to `A`.
4. **Structural properties**: independence of `I_A ∪ L_A`, isolation of `I_A` inside `A`,
   `K₄`-freeness of `G'`, and `#G.edgeFinset ≤ #G'.edgeFinset`.
5. **Repaired low-degree bounds and `Fin 20` counterexample**: sharp bounds via `α(G')` or
   subtracting only `#I_A`, paired with `claim315CounterexampleGraph` and
   `claim315Counterexample_disproof`.
6. **Auxiliary quadratic bound and final Step 5 edge bound** (`csabaAuxFunc`,
   `card_edgeFinset_le_of_step4_bipartition`,
   `card_edgeFinset_le_turan_bound_of_step4_bipartition`).

## Main declarations

- `Papers.arxiv_2503_00644.csabaHighDegPart`, `Papers.arxiv_2503_00644.csabaMidDegPart`,
  `Papers.arxiv_2503_00644.csabaLowDegPart`,
  `Papers.arxiv_2503_00644.card_csabaHighDegPart_add_mid_add_low`,
  `Papers.arxiv_2503_00644.csabaMidDegPart_eq_sdiff_filter`,
  `Papers.arxiv_2503_00644.csabaLowDegPart_eq_sdiff`.
- `Papers.arxiv_2503_00644.csabaModifiedGraph`,
  `Papers.arxiv_2503_00644.csabaModifiedGraph_adj`,
  `Papers.arxiv_2503_00644.instDecidableRelCsabaModifiedGraphAdj`,
  `Papers.arxiv_2503_00644.csabaModifiedGraph_comm`.
- `Papers.arxiv_2503_00644.isIndepSet_csabaHighDegPart_union_csabaMidDegPart_set`,
  `Papers.arxiv_2503_00644.isIndepSet_csabaHighDegPart_union_csabaMidDegPart`,
  `Papers.arxiv_2503_00644.card_csabaHighDegPart_add_csabaMidDegPart_le_indepNum`,
  `Papers.arxiv_2503_00644.degreeIn_eq_zero_of_mem_csabaHighDegPart`,
  `Papers.arxiv_2503_00644.cliqueFree_four_csabaModifiedGraph`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_csabaModifiedGraph`.
- `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq`,
  `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq`,
  `Papers.arxiv_2503_00644.claim315CounterexampleGraph`,
  `Papers.arxiv_2503_00644.indepNum_claim315CounterexampleGraph`,
  `Papers.arxiv_2503_00644.claim315Counterexample_disproof`.
- `Papers.arxiv_2503_00644.csabaAuxFunc`, `Papers.arxiv_2503_00644.antitoneOn_csabaAuxFunc`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_of_step4_bipartition`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_turan_bound_of_step4_bipartition`.

## Source correspondence

Corresponds to `main.tex` (lines 542–657):
- Step 5 definitions (lines 552–586): `Papers.arxiv_2503_00644.csabaHighDegPart`,
  `Papers.arxiv_2503_00644.csabaMidDegPart`, `Papers.arxiv_2503_00644.csabaLowDegPart`,
  `Papers.arxiv_2503_00644.csabaModifiedGraph`.
- `\label{fgetlen}`: `Papers.arxiv_2503_00644.isIndepSet_csabaHighDegPart_union_csabaMidDegPart`,
  `Papers.arxiv_2503_00644.card_csabaHighDegPart_add_csabaMidDegPart_le_indepNum`,
  `Papers.arxiv_2503_00644.degreeIn_eq_zero_of_mem_csabaHighDegPart`.
- `\label{nincsK4}`: `Papers.arxiv_2503_00644.card_edgeFinset_le_csabaModifiedGraph`,
  `Papers.arxiv_2503_00644.cliqueFree_four_csabaModifiedGraph`.
- `\label{fuggmeret}`:
  `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq`,
  `Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq`,
  `Papers.arxiv_2503_00644.claim315CounterexampleGraph`,
  `Papers.arxiv_2503_00644.claim315Counterexample_disproof`.
- `\label{fottetel}` (lines 638–656): `Papers.arxiv_2503_00644.csabaAuxFunc`,
  `Papers.arxiv_2503_00644.antitoneOn_csabaAuxFunc`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_of_step4_bipartition`,
  `Papers.arxiv_2503_00644.card_edgeFinset_le_turan_bound_of_step4_bipartition`.

## Formalization Notes

The low-degree induced edge claim (`\label{fuggmeret}`, lines 623–632) asserts
`e(G'[M_A]) ≤ (α(G) - (|I_A| + |L_A|))²` by arguing that combining `I_A ∪ L_A` with an independent
set of `G'[M_A]` produces an independent set of size at most `α(G)`. Because `G'` deletes all edges
between `L_A` and `M_A`, the combined set is independent in `G'` rather than `G`, and `α(G')` can
strictly exceed `α(G)`. On `Fin 20`, `Papers.arxiv_2503_00644.claim315CounterexampleGraph`
satisfies all Step 4–5 hypotheses with `α(G) = 5`, `|I_A| = 0`, `|L_A| = 5`, and
`e(G'[M_A]) = 4 > 0 = (5 - 5)²` (`Papers.arxiv_2503_00644.claim315Counterexample_disproof`,
documented in `README.md#formalization-notes`). Two sharp repairs hold: replacing `α(G)` by `α(G')`
(`Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq`) and
subtracting only `|I_A|`
(`Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq`). Using the
second repair directly on `G` via `Papers.arxiv_2503_00644.csabaAuxFunc` recovers the full Step 5
edge bound (`Papers.arxiv_2503_00644.card_edgeFinset_le_of_step4_bipartition`).
-/

@[expose] public section

namespace Papers.arxiv_2503_00644

open Finset SimpleGraph

private lemma card_edgeFinset_eq_of_eq {W : Type*} [Fintype W] {H₁ H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    #H₁.edgeFinset = #H₂.edgeFinset := by
  subst h
  exact congrArg (fun inst : Fintype H₁.edgeSet ↦ (@edgeFinset W H₁ inst).card)
    (Subsingleton.elim _ _)

private lemma cutEdgeCount_le_mul_of_degreeIn_le {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} {c : ℝ} (h : ∀ v ∈ S, (G.degreeIn T v : ℝ) ≤ c) :
    (G.cutEdgeCount S T : ℝ) ≤ #S * c := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left, Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma cutEdgeCount_eq_mul_of_forall_adj {V : Type*} {H : SimpleGraph V}
    [DecidableRel H.Adj] {S T : Finset V} (h : ∀ u ∈ S, ∀ v ∈ T, H.Adj u v) :
    H.cutEdgeCount S T = #S * #T := by
  classical
  rw [H.cutEdgeCount_eq_sum_degreeIn_left]
  have hdeg : ∀ u ∈ S, H.degreeIn T u = #T := fun u hu ↦ by
    rw [H.degreeIn_def]; congr 1; ext v
    exact ⟨fun hv ↦ (mem_neighborFinsetIn.mp hv).1,
      fun hv ↦ mem_neighborFinsetIn.mpr ⟨hv, h u hu v hv⟩⟩
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

private lemma sum_degreeIn_eq_of_indep_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P L R : Finset V} (hd : Disjoint L R) (hun : L ∪ R = P)
    (hL : G.IsIndepSet (L : Set V)) :
    ∑ v ∈ P, G.degreeIn P v = 2 * G.cutEdgeCount L R + ∑ v ∈ R, G.degreeIn R v := by
  have hL0 : ∀ v ∈ L, G.degreeIn L v = 0 := fun v hv ↦ by
    rw [G.degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun _ hw ↦ hL hv (mem_neighborFinsetIn.mp hw).1
      (mem_neighborFinsetIn.mp hw).2.ne (mem_neighborFinsetIn.mp hw).2
  have hsp : ∀ v : V, G.degreeIn P v = G.degreeIn L v + G.degreeIn R v := fun v ↦ by
    rw [← hun, G.degreeIn_union hd]
  have hu : ∑ v ∈ P, G.degreeIn P v = (∑ v ∈ L, G.degreeIn P v) + ∑ v ∈ R, G.degreeIn P v := by
    conv_lhs => enter [1]; rw [← hun]
    exact Finset.sum_union hd
  have h1 : ∑ v ∈ L, G.degreeIn P v = G.cutEdgeCount L R := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hsp v, hL0 v hv, zero_add]
  have h2 : ∑ v ∈ R, G.degreeIn P v = G.cutEdgeCount L R + ∑ v ∈ R, G.degreeIn R v := by
    rw [Finset.sum_congr rfl fun v _ ↦ hsp v, Finset.sum_add_distrib,
      ← G.cutEdgeCount_eq_sum_degreeIn_right L R]
  omega

/-! ### 2. Step 5 Degree-Tier Subsets -/

section DegreeTiers

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)

/-- High-cross-degree subset `I_A`: vertices `v ∈ A` with `(#B : ℝ) / 2 + 4 * α(G) < deg_B(v)`. -/
noncomputable def csabaHighDegPart : Finset V :=
  A.filter fun v ↦ (#B : ℝ) / 2 + 4 * G.indepNum < G.degreeIn B v

theorem csabaHighDegPart_def :
    csabaHighDegPart G A B = A.filter fun v ↦ (#B : ℝ) / 2 + 4 * G.indepNum < G.degreeIn B v := rfl

variable {G A B} in
@[simp, grind =]
theorem mem_csabaHighDegPart {v : V} :
    v ∈ csabaHighDegPart G A B ↔ v ∈ A ∧ (#B : ℝ) / 2 + 4 * G.indepNum < G.degreeIn B v :=
  Finset.mem_filter

/-- `csabaHighDegPart G A B` is a subset of `A`. -/
theorem csabaHighDegPart_subset : csabaHighDegPart G A B ⊆ A := Finset.filter_subset _ _

/-- Middle-cross-degree subset `L_A`: vertices `v ∈ A` with `deg_B(v)` in
`((#B + G.indepNum) / 2, #B / 2 + 4 * G.indepNum]`. -/
noncomputable def csabaMidDegPart : Finset V :=
  A.filter fun v ↦ ((#B : ℝ) + G.indepNum) / 2 < G.degreeIn B v ∧
    (G.degreeIn B v : ℝ) ≤ (#B : ℝ) / 2 + 4 * G.indepNum

theorem csabaMidDegPart_def :
    csabaMidDegPart G A B = A.filter fun v ↦ ((#B : ℝ) + G.indepNum) / 2 < G.degreeIn B v ∧
      (G.degreeIn B v : ℝ) ≤ (#B : ℝ) / 2 + 4 * G.indepNum := rfl

variable {G A B} in
@[simp, grind =]
theorem mem_csabaMidDegPart {v : V} :
    v ∈ csabaMidDegPart G A B ↔ v ∈ A ∧ ((#B : ℝ) + G.indepNum) / 2 < G.degreeIn B v ∧
      (G.degreeIn B v : ℝ) ≤ (#B : ℝ) / 2 + 4 * G.indepNum := Finset.mem_filter

/-- `csabaMidDegPart G A B` is a subset of `A`. -/
theorem csabaMidDegPart_subset : csabaMidDegPart G A B ⊆ A := Finset.filter_subset _ _

/-- Low-cross-degree subset `M_A`: vertices `v ∈ A` with `deg_B(v) ≤ (#B + G.indepNum) / 2`. -/
noncomputable def csabaLowDegPart : Finset V :=
  A.filter fun v ↦ (G.degreeIn B v : ℝ) ≤ ((#B : ℝ) + G.indepNum) / 2

theorem csabaLowDegPart_def :
    csabaLowDegPart G A B = A.filter fun v ↦ (G.degreeIn B v : ℝ) ≤ ((#B : ℝ) + G.indepNum) / 2 :=
  rfl

variable {G A B} in
@[simp, grind =]
theorem mem_csabaLowDegPart {v : V} :
    v ∈ csabaLowDegPart G A B ↔ v ∈ A ∧ (G.degreeIn B v : ℝ) ≤ ((#B : ℝ) + G.indepNum) / 2 :=
  Finset.mem_filter

/-- `csabaLowDegPart G A B` is a subset of `A`. -/
theorem csabaLowDegPart_subset : csabaLowDegPart G A B ⊆ A := Finset.filter_subset _ _

/-- `csabaHighDegPart G A B` and `csabaMidDegPart G A B` are disjoint. -/
theorem disjoint_csabaHighDegPart_csabaMidDegPart :
    Disjoint (csabaHighDegPart G A B) (csabaMidDegPart G A B) :=
  Finset.disjoint_left.mpr fun _ hvH hvM ↦ by
    linarith [(mem_csabaHighDegPart.mp hvH).2, (mem_csabaMidDegPart.mp hvM).2.2]

/-- `csabaHighDegPart G A B` and `csabaLowDegPart G A B` are disjoint. -/
theorem disjoint_csabaHighDegPart_csabaLowDegPart :
    Disjoint (csabaHighDegPart G A B) (csabaLowDegPart G A B) :=
  Finset.disjoint_left.mpr fun _ hvH hvL ↦ by
    have : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
    linarith [(mem_csabaHighDegPart.mp hvH).2, (mem_csabaLowDegPart.mp hvL).2]

/-- `csabaMidDegPart G A B` and `csabaLowDegPart G A B` are disjoint. -/
theorem disjoint_csabaMidDegPart_csabaLowDegPart :
    Disjoint (csabaMidDegPart G A B) (csabaLowDegPart G A B) :=
  Finset.disjoint_left.mpr fun _ hvM hvL ↦ by
    linarith [(mem_csabaMidDegPart.mp hvM).2.1, (mem_csabaLowDegPart.mp hvL).2]

/-- On a vertex type with decidable equality, the three degree-tier subsets cover `A`. -/
theorem union_csabaParts [DecidableEq V] :
    csabaHighDegPart G A B ∪ csabaMidDegPart G A B ∪ csabaLowDegPart G A B = A := by
  ext v
  simp only [Finset.mem_union, mem_csabaHighDegPart, mem_csabaMidDegPart, mem_csabaLowDegPart]
  refine ⟨by rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv, fun hv ↦ ?_⟩
  by_cases h1 : (G.degreeIn B v : ℝ) ≤ ((#B : ℝ) + G.indepNum) / 2
  · exact Or.inr ⟨hv, h1⟩
  · by_cases h2 : (G.degreeIn B v : ℝ) ≤ (#B : ℝ) / 2 + 4 * G.indepNum
    · exact Or.inl (Or.inr ⟨hv, lt_of_not_ge h1, h2⟩)
    · exact Or.inl (Or.inl ⟨hv, lt_of_not_ge h2⟩)

/-- The cardinalities of the three degree-tier subsets of `A` sum to `#A`. -/
theorem card_csabaHighDegPart_add_mid_add_low :
    #(csabaHighDegPart G A B) + #(csabaMidDegPart G A B) + #(csabaLowDegPart G A B) = #A := by
  classical
  have hd2 := Finset.disjoint_union_left.mpr ⟨disjoint_csabaHighDegPart_csabaLowDegPart G A B,
    disjoint_csabaMidDegPart_csabaLowDegPart G A B⟩
  rw [← Finset.card_union_of_disjoint (disjoint_csabaHighDegPart_csabaMidDegPart G A B),
    ← Finset.card_union_of_disjoint hd2, union_csabaParts G A B]

/-- Set-difference characterization of `csabaMidDegPart G A B` inside `A \ I_A`. -/
theorem csabaMidDegPart_eq_sdiff_filter [DecidableEq V] :
    csabaMidDegPart G A B = (A \ csabaHighDegPart G A B).filter fun v ↦
      ((#B : ℝ) + G.indepNum) / 2 < G.degreeIn B v ∧
        (G.degreeIn B v : ℝ) ≤ (#B : ℝ) / 2 + 4 * G.indepNum := by
  ext v; simp only [mem_csabaMidDegPart, Finset.mem_filter, Finset.mem_sdiff, mem_csabaHighDegPart]
  exact ⟨fun ⟨hv, hlo, hhi⟩ ↦ ⟨⟨hv, fun ⟨_, hgt⟩ ↦ not_lt_of_ge hhi hgt⟩, hlo, hhi⟩,
    fun ⟨⟨hv, _⟩, hlo, hhi⟩ ↦ ⟨hv, hlo, hhi⟩⟩

/-- Set-difference characterization of `csabaLowDegPart G A B` inside `A`. -/
theorem csabaLowDegPart_eq_sdiff [DecidableEq V] :
    csabaLowDegPart G A B = A \ (csabaHighDegPart G A B ∪ csabaMidDegPart G A B) := by
  ext v; simp only [mem_csabaLowDegPart, Finset.mem_sdiff, Finset.mem_union, mem_csabaHighDegPart,
    mem_csabaMidDegPart]
  have : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  refine ⟨fun ⟨hv, hle⟩ ↦ ⟨hv, by rintro (⟨_, hgt⟩ | ⟨_, hgt, _⟩) <;> linarith⟩,
    fun ⟨hv, hnot⟩ ↦ ⟨hv, ?_⟩⟩
  by_contra! hgt
  by_cases hhi : (#B : ℝ) / 2 + 4 * G.indepNum < G.degreeIn B v
  · exact hnot (Or.inl ⟨hv, hhi⟩)
  · exact hnot (Or.inr ⟨hv, hgt, le_of_not_gt hhi⟩)

end DegreeTiers

/-! ### 3. Step 5 Modified Graph -/

section ModifiedGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)

/-- Csaba's modified graph `G'` on `(A, B)`: internal edges incident to `csabaMidDegPart A B` in `A`
or `csabaMidDegPart B A` in `B` are deleted, while all cross-edges from `I_A ∪ L_A` to `B` and from
`I_B ∪ L_B` to `A` are added. -/
noncomputable def csabaModifiedGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧
    (((u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B) ∧ v ∈ B) ∨
     ((v ∈ csabaHighDegPart G A B ∨ v ∈ csabaMidDegPart G A B) ∧ u ∈ B) ∨
     ((u ∈ csabaHighDegPart G B A ∨ u ∈ csabaMidDegPart G B A) ∧ v ∈ A) ∨
     ((v ∈ csabaHighDegPart G B A ∨ v ∈ csabaMidDegPart G B A) ∧ u ∈ A) ∨
     (G.Adj u v ∧ ¬(u ∈ csabaMidDegPart G A B ∧ v ∈ A) ∧ ¬(v ∈ csabaMidDegPart G A B ∧ u ∈ A) ∧
       ¬(u ∈ csabaMidDegPart G B A ∧ v ∈ B) ∧ ¬(v ∈ csabaMidDegPart G B A ∧ u ∈ B)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h1 | h2 | h3 | h4 | ⟨hadj, hn1, hn2, hn3, hn4⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
    · exact ⟨hne.symm, Or.inl h2⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h4))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨hadj.symm, hn2, hn1, hn4, hn3⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem csabaModifiedGraph_def (u v : V) :
    (csabaModifiedGraph G A B).Adj u v = (u ≠ v ∧
      (((u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B) ∧ v ∈ B) ∨
       ((v ∈ csabaHighDegPart G A B ∨ v ∈ csabaMidDegPart G A B) ∧ u ∈ B) ∨
       ((u ∈ csabaHighDegPart G B A ∨ u ∈ csabaMidDegPart G B A) ∧ v ∈ A) ∨
       ((v ∈ csabaHighDegPart G B A ∨ v ∈ csabaMidDegPart G B A) ∧ u ∈ A) ∨
       (G.Adj u v ∧ ¬(u ∈ csabaMidDegPart G A B ∧ v ∈ A) ∧ ¬(v ∈ csabaMidDegPart G A B ∧ u ∈ A) ∧
         ¬(u ∈ csabaMidDegPart G B A ∧ v ∈ B) ∧ ¬(v ∈ csabaMidDegPart G B A ∧ u ∈ B)))) := rfl

variable {G A B} in
@[simp, grind =]
theorem csabaModifiedGraph_adj {u v : V} :
    (csabaModifiedGraph G A B).Adj u v ↔ u ≠ v ∧
      (((u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B) ∧ v ∈ B) ∨
       ((v ∈ csabaHighDegPart G A B ∨ v ∈ csabaMidDegPart G A B) ∧ u ∈ B) ∨
       ((u ∈ csabaHighDegPart G B A ∨ u ∈ csabaMidDegPart G B A) ∧ v ∈ A) ∨
       ((v ∈ csabaHighDegPart G B A ∨ v ∈ csabaMidDegPart G B A) ∧ u ∈ A) ∨
       (G.Adj u v ∧ ¬(u ∈ csabaMidDegPart G A B ∧ v ∈ A) ∧ ¬(v ∈ csabaMidDegPart G A B ∧ u ∈ A) ∧
         ¬(u ∈ csabaMidDegPart G B A ∧ v ∈ B) ∧ ¬(v ∈ csabaMidDegPart G B A ∧ u ∈ B))) := Iff.rfl

/-- Decidability of adjacency in `csabaModifiedGraph G A B`. -/
noncomputable instance instDecidableRelCsabaModifiedGraphAdj [DecidableEq V] :
    DecidableRel (csabaModifiedGraph G A B).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ _))

variable {G A B} in
private lemma csabaModifiedGraph_adj_swap {u v : V}
    (h : (csabaModifiedGraph G A B).Adj u v) : (csabaModifiedGraph G B A).Adj u v := by
  rcases csabaModifiedGraph_adj.mp h with ⟨hne, h1 | h2 | h3 | h4 | ⟨hg, n1, n2, n3, n4⟩⟩
  · exact ⟨hne, Or.inr (Or.inr (Or.inl h1))⟩
  · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩
  · exact ⟨hne, Or.inl h3⟩
  · exact ⟨hne, Or.inr (Or.inl h4)⟩
  · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, n3, n4, n1, n2⟩)))⟩

/-- Symmetry of `csabaModifiedGraph G A B` under swapping `A` and `B`. -/
theorem csabaModifiedGraph_comm : csabaModifiedGraph G A B = csabaModifiedGraph G B A := by
  ext u v; exact ⟨csabaModifiedGraph_adj_swap, csabaModifiedGraph_adj_swap⟩

variable {G A B} in
private lemma csabaModifiedGraph_adj_of_mem_left (hAB : Disjoint A B) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) :
    (csabaModifiedGraph G A B).Adj u v ↔
      G.Adj u v ∧ u ∉ csabaMidDegPart G A B ∧ v ∉ csabaMidDegPart G A B := by
  have huB := Finset.disjoint_left.mp hAB hu; have hvB := Finset.disjoint_left.mp hAB hv
  rw [csabaModifiedGraph_adj]
  refine ⟨?_, fun ⟨hadj, huL, hvL⟩ ↦ ⟨hadj.ne, Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hadj, fun ⟨h, _⟩ ↦ huL h, fun ⟨h, _⟩ ↦ hvL h,
      fun ⟨_, h⟩ ↦ hvB h, fun ⟨_, h⟩ ↦ huB h⟩)))⟩⟩
  rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨hadj, hn1, hn2, _, _⟩⟩
  · exact (hvB h).elim
  · exact (huB h).elim
  · exact (huB (csabaHighDegPart_subset G B A h)).elim
  · exact (huB (csabaMidDegPart_subset G B A h)).elim
  · exact (hvB (csabaHighDegPart_subset G B A h)).elim
  · exact (hvB (csabaMidDegPart_subset G B A h)).elim
  · exact ⟨hadj, fun h ↦ hn1 ⟨h, hv⟩, fun h ↦ hn2 ⟨h, hu⟩⟩

variable {G A B} in
private lemma csabaModifiedGraph_adj_of_mem_of_mem (hAB : Disjoint A B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) :
    (csabaModifiedGraph G A B).Adj a b ↔
      (a ∈ csabaHighDegPart G A B ∨ a ∈ csabaMidDegPart G A B) ∨
        (b ∈ csabaHighDegPart G B A ∨ b ∈ csabaMidDegPart G B A) ∨ G.Adj a b := by
  have haB := Finset.disjoint_left.mp hAB ha; have hbA := Finset.disjoint_right.mp hAB hb
  have hne : a ≠ b := fun h ↦ haB (h ▸ hb)
  rw [csabaModifiedGraph_adj]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨hadj, _⟩⟩
    · exact Or.inl h
    · exact (haB h).elim
    · exact (hbA h).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hadj)
  · rcases h with h | h | hadj
    · exact ⟨hne, Or.inl ⟨h, hb⟩⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha⟩)))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hadj, fun ⟨_, h⟩ ↦ hbA h, fun ⟨h, _⟩ ↦ hbA (csabaMidDegPart_subset G A B h),
          fun ⟨h, _⟩ ↦ haB (csabaMidDegPart_subset G B A h), fun ⟨_, h⟩ ↦ haB h⟩)))⟩

variable {G A B} in
private lemma cutEdgeCount_le_csabaModifiedGraph [DecidableEq V] (hAB : Disjoint A B)
    {X Y : Finset V} (hXA : X ⊆ A) (hYB : Y ⊆ B) :
    G.cutEdgeCount X Y ≤ (csabaModifiedGraph G A B).cutEdgeCount X Y := by
  rw [G.cutEdgeCount_def, (csabaModifiedGraph G A B).cutEdgeCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases G.mem_interedges_iff.mp hp with ⟨hx, hy, hadj⟩
  exact (csabaModifiedGraph G A B).mem_interedges_iff.mpr ⟨hx, hy,
    (csabaModifiedGraph_adj_of_mem_of_mem hAB (hXA hx) (hYB hy)).mpr (Or.inr (Or.inr hadj))⟩

variable {G A B} in
/-- When `A` and `B` are disjoint, `csabaModifiedGraph G A B` and `G` induce identical subgraphs on
`csabaLowDegPart G A B`. -/
theorem induce_csabaLowDegPart_csabaModifiedGraph_eq (hAB : Disjoint A B) :
    (csabaModifiedGraph G A B).induce (csabaLowDegPart G A B : Set V) =
      G.induce (csabaLowDegPart G A B : Set V) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; change (csabaModifiedGraph G A B).Adj u v ↔ G.Adj u v
  have hd := disjoint_csabaMidDegPart_csabaLowDegPart G A B
  rw [csabaModifiedGraph_adj_of_mem_left hAB (csabaLowDegPart_subset G A B hu)
    (csabaLowDegPart_subset G A B hv)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.disjoint_right.mp hd hu, Finset.disjoint_right.mp hd hv⟩⟩

variable {G A B} in
/-- When `A` and `B` are disjoint, `csabaModifiedGraph G A B` and `G` have the same number of edges
inside `csabaLowDegPart G A B`. -/
theorem card_edgeFinset_induce_csabaLowDegPart_csabaModifiedGraph_eq [DecidableEq V]
    (hAB : Disjoint A B) :
    #((csabaModifiedGraph G A B).induce (csabaLowDegPart G A B : Set V)).edgeFinset =
      #(G.induce (csabaLowDegPart G A B : Set V)).edgeFinset :=
  card_edgeFinset_eq_of_eq (induce_csabaLowDegPart_csabaModifiedGraph_eq hAB)

end ModifiedGraph

/-! ### 4. Step 5 Structural Claims: Independence, Isolation, `K₄`-Freeness, and Edge Gain -/

section StructuralClaims

private lemma half_card_add_indepNum_lt_of_mem_high_or_mid {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} {v : V}
    (hv : v ∈ csabaHighDegPart G A B ∨ v ∈ csabaMidDegPart G A B) :
    ((#B : ℝ) + G.indepNum) / 2 < G.degreeIn B v := by
  have : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  rcases hv with hvH | hvM
  · linarith [(mem_csabaHighDegPart.mp hvH).2]
  · exact (mem_csabaMidDegPart.mp hvM).2.1

/-- In any `K₄`-free finite graph `G`, `(csabaHighDegPart G A B : Set V) ∪ (csabaMidDegPart G A B)`
is an independent set in `G`. -/
theorem isIndepSet_csabaHighDegPart_union_csabaMidDegPart_set {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (A B : Finset V) :
    G.IsIndepSet ((csabaHighDegPart G A B : Set V) ∪ (csabaMidDegPart G A B : Set V)) := by
  intro u hu v hv _ hadj
  have hsum_le : (G.degreeIn B u : ℝ) + G.degreeIn B v ≤ (#B : ℝ) + G.indepNum := by
    exact_mod_cast degreeIn_add_degreeIn_le_card_add_indepNum hcf B hadj
  linarith [half_card_add_indepNum_lt_of_mem_high_or_mid hu,
    half_card_add_indepNum_lt_of_mem_high_or_mid hv]

/-- In any `K₄`-free finite graph `G`, the vertices of `A` in `I_A ∪ L_A` form an independent set in
`G.induce (A : Set V)`. -/
theorem isIndepSet_induce_csabaHighDegPart_union_csabaMidDegPart {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (A B : Finset V) :
    (G.induce (A : Set V)).IsIndepSet
      {x : (A : Set V) | x.1 ∈ csabaHighDegPart G A B ∨ x.1 ∈ csabaMidDegPart G A B} :=
  fun _ hx _ hy hne ↦ isIndepSet_csabaHighDegPart_union_csabaMidDegPart_set hcf A B hx hy
    (Subtype.coe_ne_coe.mpr hne)

/-- `csabaHighDegPart A B ∪ csabaMidDegPart A B` is an independent finset in any `K₄`-free `G`. -/
theorem isIndepSet_csabaHighDegPart_union_csabaMidDegPart {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (A B : Finset V) :
    G.IsIndepSet ((csabaHighDegPart G A B ∪ csabaMidDegPart G A B : Finset V) : Set V) := by
  rw [Finset.coe_union]; exact isIndepSet_csabaHighDegPart_union_csabaMidDegPart_set hcf A B

/-- In any `K₄`-free finite graph `G`, `#(csabaHighDegPart G A B) + #(csabaMidDegPart G A B)` is at
most `G.indepNum`. -/
theorem card_csabaHighDegPart_add_csabaMidDegPart_le_indepNum {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (A B : Finset V) :
    #(csabaHighDegPart G A B) + #(csabaMidDegPart G A B) ≤ G.indepNum := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_csabaHighDegPart_csabaMidDegPart G A B)]
  exact (isIndepSet_csabaHighDegPart_union_csabaMidDegPart hcf A B).card_le_indepNum

/-- Every vertex in `csabaHighDegPart G A B` has zero neighbors inside `A` whenever `G` is `K₄`-free
with `δ(G) ≥ n / 4`, maximum internal degree in `A` at most `G.indepNum`, and `#B ≤ n / 2 + 3α`. -/
theorem degreeIn_eq_zero_of_mem_csabaHighDegPart {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hbip : IsBipartition A B) (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum)
    (hB_ub : (#B : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * G.indepNum) :
    ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0 := by
  intro u hu; by_contra hne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (G.degreeIn_def A u ▸ hne))
  rcases mem_neighborFinsetIn.mp hv with ⟨hvA, huv⟩
  have hv_split : (G.degreeIn A v : ℝ) + G.degreeIn B v = G.degree v := by
    exact_mod_cast hbip.degreeIn_add_degreeIn v
  have hv_min : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
  have hv_degA : (G.degreeIn A v : ℝ) ≤ G.indepNum := by exact_mod_cast hdegA v hvA
  have hsum_le : (G.degreeIn B u : ℝ) + G.degreeIn B v ≤ (#B : ℝ) + G.indepNum := by
    exact_mod_cast degreeIn_add_degreeIn_le_card_add_indepNum hcf B huv
  have : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  linarith [(mem_csabaHighDegPart.mp hu).2]

private lemma not_adj_csabaModifiedGraph_of_mem_high_or_mid {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0) {u v : V}
    (hu : u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B) (hv : v ∈ A) :
    ¬(csabaModifiedGraph G A B).Adj u v := by
  have huA := hu.elim (fun h ↦ csabaHighDegPart_subset G A B h)
    (fun h ↦ csabaMidDegPart_subset G A B h)
  rw [csabaModifiedGraph_adj_of_mem_left hAB huA hv]; rintro ⟨hadj, huL, _⟩
  exact hu.elim (fun huH ↦ (hisoA u huH ▸ G.degreeIn_def A u ▸
    Finset.card_pos.mpr ⟨v, mem_neighborFinsetIn.mpr ⟨hv, hadj⟩⟩).false) huL

private lemma not_clique_four_with_high_or_mid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B K : Finset V}
    (hbip : IsBipartition A B) (htriB : (G.induce (B : Set V)).CliqueFree 3)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0)
    (hK : (csabaModifiedGraph G A B).IsNClique 4 K) {u : V} (huK : u ∈ K)
    (hu : u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B) : False := by
  let T := K.erase u
  have hTB : ∀ w ∈ T, w ∈ B := fun w hw ↦ (hbip.mem_or_mem w).resolve_left fun hwA ↦
    not_adj_csabaModifiedGraph_of_mem_high_or_mid hbip.1 hisoA hu hwA
      (hK.isClique huK (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)
  let emb : {w // w ∈ T} ↪ (B : Set V) :=
    ⟨fun w ↦ ⟨w.1, hTB w.1 w.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcard : #(T.attach.map emb) = 3 := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem huK, hK.card_eq]
  refine htriB (T.attach.map emb) ⟨fun x hx y hy hne ↦ ?_, hcard⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
  have hadj' : (csabaModifiedGraph G A B).Adj a.1 b.1 :=
    hK.isClique (Finset.mem_of_mem_erase a.2) (Finset.mem_of_mem_erase b.2)
      (fun h ↦ hne (Subtype.ext h))
  rw [csabaModifiedGraph_comm G A B] at hadj'
  exact (csabaModifiedGraph_adj_of_mem_left hbip.symm.1 (hTB a.1 a.2) (hTB b.1 b.2)
    |>.mp hadj').1

/-- `csabaModifiedGraph G A B` is `K₄`-free whenever `G` is `K₄`-free, `(A, B)` is a bipartition
with triangle-free parts `G[A]` and `G[B]`, and `I_A` and `I_B` are internally isolated. -/
theorem cliqueFree_four_csabaModifiedGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hbip : IsBipartition A B)
    (htriA : (G.induce (A : Set V)).CliqueFree 3) (htriB : (G.induce (B : Set V)).CliqueFree 3)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0)
    (hisoB : ∀ u ∈ csabaHighDegPart G B A, G.degreeIn B u = 0) :
    (csabaModifiedGraph G A B).CliqueFree 4 := by
  intro K hK
  by_cases hA : ∃ u ∈ K, u ∈ csabaHighDegPart G A B ∨ u ∈ csabaMidDegPart G A B
  · obtain ⟨u, huK, hu⟩ := hA; exact not_clique_four_with_high_or_mid hbip htriB hisoA hK huK hu
  · by_cases hB : ∃ u ∈ K, u ∈ csabaHighDegPart G B A ∨ u ∈ csabaMidDegPart G B A
    · obtain ⟨u, huK, hu⟩ := hB
      exact not_clique_four_with_high_or_mid hbip.symm htriA hisoB
        (csabaModifiedGraph_comm G A B ▸ hK) huK hu
    · push Not at hA hB
      refine hcf K ⟨fun u hu v hv hne ↦ ?_, hK.card_eq⟩
      rcases csabaModifiedGraph_adj.mp (hK.isClique hu hv hne) with
        ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hg, _⟩⟩
      · exact (h.elim (hA u hu).1 (hA u hu).2).elim
      · exact (h.elim (hA v hv).1 (hA v hv).2).elim
      · exact (h.elim (hB u hu).1 (hB u hu).2).elim
      · exact (h.elim (hB v hv).1 (hB v hv).2).elim
      · exact hg

private lemma card_edgeFinset_induce_le_modified_add {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hAB : Disjoint A B) (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum) :
    #(G.induce (A : Set V)).edgeFinset ≤
      #((csabaModifiedGraph G A B).induce (A : Set V)).edgeFinset +
        #(csabaMidDegPart G A B) * G.indepNum := by
  let L := csabaMidDegPart G A B; let R := A \ L
  have hLR_union : L ∪ R = A := Finset.union_sdiff_of_subset (csabaMidDegPart_subset G A B)
  have hG_sum := sum_degreeIn_eq_of_indep_left disjoint_sdiff_self_right hLR_union
    ((isIndepSet_csabaHighDegPart_union_csabaMidDegPart_set hcf A B).mono Set.subset_union_right)
  have hG'_sum : ∑ v ∈ A, (csabaModifiedGraph G A B).degreeIn A v = ∑ v ∈ R, G.degreeIn R v := by
    have hu : ∑ v ∈ A, (csabaModifiedGraph G A B).degreeIn A v =
        (∑ v ∈ L, (csabaModifiedGraph G A B).degreeIn A v) +
          ∑ v ∈ R, (csabaModifiedGraph G A B).degreeIn A v := by
      conv_lhs => enter [1]; rw [← hLR_union]
      exact Finset.sum_union disjoint_sdiff_self_right
    have hL0 : ∑ v ∈ L, (csabaModifiedGraph G A B).degreeIn A v = 0 := Finset.sum_eq_zero fun v hv ↦
      by rw [degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; exact fun _ hw ↦
        (csabaModifiedGraph_adj_of_mem_left hAB (csabaMidDegPart_subset G A B hv)
          (mem_neighborFinsetIn.mp hw).1 |>.mp (mem_neighborFinsetIn.mp hw).2).2.1 hv
    have hR_eq : ∑ v ∈ R, (csabaModifiedGraph G A B).degreeIn A v = ∑ v ∈ R, G.degreeIn R v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvL⟩
      rw [degreeIn_def, G.degreeIn_def]; congr 1; ext w
      simp only [mem_neighborFinsetIn, R, Finset.mem_sdiff]
      exact ⟨fun ⟨hwA, hadj⟩ ↦
          ⟨⟨hwA, (csabaModifiedGraph_adj_of_mem_left hAB hvA hwA |>.mp hadj).2.2⟩,
            (csabaModifiedGraph_adj_of_mem_left hAB hvA hwA |>.mp hadj).1⟩,
        fun ⟨⟨hwA, hwL⟩, hadj⟩ ↦
          ⟨hwA, (csabaModifiedGraph_adj_of_mem_left hAB hvA hwA).mpr ⟨hadj, hvL, hwL⟩⟩⟩
    omega
  have hcut_le : G.cutEdgeCount L R ≤ #L * G.indepNum :=
    calc G.cutEdgeCount L R = ∑ v ∈ L, G.degreeIn R v := G.cutEdgeCount_eq_sum_degreeIn_left L R
      _ ≤ ∑ _ ∈ L, G.indepNum := Finset.sum_le_sum fun v hv ↦
          (G.degreeIn_mono_set Finset.sdiff_subset v).trans
            (hdegA v (csabaMidDegPart_subset G A B hv))
      _ = #L * G.indepNum := by rw [Finset.sum_const, smul_eq_mul]
  have h2G := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A
  have h2G' := (csabaModifiedGraph G A B).sum_degreeIn_eq_two_mul_card_edgeFinset_induce A
  dsimp only [L] at hG_sum hcut_le; omega

/-- Passing from `G` to `csabaModifiedGraph G A B` does not decrease the total number of edges
whenever `G` is `K₄`-free, `(A, B)` is a bipartition with maximum internal degrees at most
`G.indepNum`, and both `#A` and `#B` are at least `12 * G.indepNum`. -/
theorem card_edgeFinset_le_csabaModifiedGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hbip : IsBipartition A B)
    (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum) (hdegB : ∀ u ∈ B, G.degreeIn B u ≤ G.indepNum)
    (hA_lb : (12 : ℝ) * G.indepNum ≤ #A) (hB_lb : (12 : ℝ) * G.indepNum ≤ #B) :
    #G.edgeFinset ≤ #(csabaModifiedGraph G A B).edgeFinset := by
  let G' := csabaModifiedGraph G A B
  let LA := csabaMidDegPart G A B; let RA := A \ LA
  let LB := csabaMidDegPart G B A; let RB := B \ LB
  have hAB : Disjoint A B := hbip.1
  have hindA := card_edgeFinset_induce_le_modified_add hcf hAB hdegA
  have hindB : #(G.induce (B : Set V)).edgeFinset ≤
      #(G'.induce (B : Set V)).edgeFinset + #LB * G.indepNum := by
    have h := card_edgeFinset_induce_le_modified_add hcf hAB.symm hdegB
    have heq : #((csabaModifiedGraph G B A).induce (B : Set V)).edgeFinset =
        #(G'.induce (B : Set V)).edgeFinset :=
      card_edgeFinset_eq_of_eq (congrArg (·.induce (B : Set V)) (csabaModifiedGraph_comm G B A))
    dsimp only [LB]; omega
  have hcut_decomp : ∀ H : SimpleGraph V, ∀ [DecidableRel H.Adj],
      H.cutEdgeCount A B = H.cutEdgeCount LA B + H.cutEdgeCount RA LB + H.cutEdgeCount RA RB :=
    fun H _ ↦ by
      have huA : H.cutEdgeCount A B = H.cutEdgeCount LA B + H.cutEdgeCount RA B := by
        conv_lhs => enter [2]; rw [← Finset.union_sdiff_of_subset (csabaMidDegPart_subset G A B)]
        exact H.cutEdgeCount_union_left disjoint_sdiff_self_right B
      have huB : H.cutEdgeCount RA B = H.cutEdgeCount RA LB + H.cutEdgeCount RA RB := by
        conv_lhs => enter [3]; rw [← Finset.union_sdiff_of_subset (csabaMidDegPart_subset G B A)]
        exact H.cutEdgeCount_union_right RA disjoint_sdiff_self_right
      omega
  have hmono : (G.cutEdgeCount RA RB : ℝ) ≤ G'.cutEdgeCount RA RB := by
    exact_mod_cast cutEdgeCount_le_csabaModifiedGraph hAB sdiff_subset sdiff_subset
  have hLA_G' : G'.cutEdgeCount LA B = #LA * #B :=
    cutEdgeCount_eq_mul_of_forall_adj (H := G') fun _ hu _ hb ↦
      (csabaModifiedGraph_adj_of_mem_of_mem hAB (csabaMidDegPart_subset G A B hu) hb).mpr
        (Or.inl (Or.inr hu))
  have hLB_G' : G'.cutEdgeCount RA LB = #RA * #LB :=
    cutEdgeCount_eq_mul_of_forall_adj (H := G') fun _ ha _ hb ↦
      (csabaModifiedGraph_adj_of_mem_of_mem hAB (sdiff_subset ha)
        (csabaMidDegPart_subset G B A hb)).mpr (Or.inr (Or.inl (Or.inr hb)))
  have hLA_G := cutEdgeCount_le_mul_of_degreeIn_le (S := LA) (T := B)
    fun _ hu ↦ (mem_csabaMidDegPart.mp hu).2.2
  have hLB_G : (G.cutEdgeCount RA LB : ℝ) ≤ #LB * ((#A : ℝ) / 2 + 4 * G.indepNum) := by
    rw [G.cutEdgeCount_comm]; exact cutEdgeCount_le_mul_of_degreeIn_le fun b hb ↦
      (Nat.cast_le.mpr (G.degreeIn_mono_set sdiff_subset b)).trans (mem_csabaMidDegPart.mp hb).2.2
  have hRA_card : (#A : ℝ) - G.indepNum ≤ #RA := by
    have hcard : #LA + #RA = #A :=
      (Finset.card_union_of_disjoint disjoint_sdiff_self_right).symm.trans
        (congrArg Finset.card (Finset.union_sdiff_of_subset (csabaMidDegPart_subset G A B)))
    have hcard_r : (#LA : ℝ) + #RA = #A := by exact_mod_cast hcard
    have hLA_le : (#LA : ℝ) ≤ G.indepNum := by
      exact_mod_cast (Nat.le_add_left #LA _).trans
        (card_csabaHighDegPart_add_csabaMidDegPart_le_indepNum hcf A B)
    linarith
  have htotG := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  have htotG' := G'.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  suffices (#G.edgeFinset : ℝ) ≤ (#G'.edgeFinset : ℝ) by exact_mod_cast this
  have hG_nat := hcut_decomp G; have hG'_nat := hcut_decomp G'; rw [hLA_G', hLB_G'] at hG'_nat
  have hG_eq : (#G.edgeFinset : ℝ) = (G.cutEdgeCount LA B : ℝ) + G.cutEdgeCount RA LB +
      G.cutEdgeCount RA RB + #(G.induce (A : Set V)).edgeFinset +
      #(G.induce (B : Set V)).edgeFinset := by exact_mod_cast (by omega : #G.edgeFinset = _)
  have hG'_eq : (#G'.edgeFinset : ℝ) = (#LA : ℝ) * #B + (#RA : ℝ) * #LB +
      G'.cutEdgeCount RA RB + #(G'.induce (A : Set V)).edgeFinset +
      #(G'.induce (B : Set V)).edgeFinset := by exact_mod_cast (by omega : #G'.edgeFinset = _)
  have hindAr : (#(G.induce (A : Set V)).edgeFinset : ℝ) ≤
      #(G'.induce (A : Set V)).edgeFinset + (#LA : ℝ) * G.indepNum := by exact_mod_cast hindA
  have hindBr : (#(G.induce (B : Set V)).edgeFinset : ℝ) ≤
      #(G'.induce (B : Set V)).edgeFinset + (#LB : ℝ) * G.indepNum := by exact_mod_cast hindB
  have hgainA := mul_nonneg (Nat.cast_nonneg #LA)
    (show (0 : ℝ) ≤ (#B : ℝ) / 2 - 6 * G.indepNum by linarith)
  have hgainB : (#LB : ℝ) * ((#A : ℝ) - G.indepNum) ≤ (#RA : ℝ) * #LB := by
    have : (0 : ℝ) ≤ #LB := Nat.cast_nonneg _; nlinarith
  have hgainB' := mul_nonneg (Nat.cast_nonneg #LB)
    (show (0 : ℝ) ≤ (#A : ℝ) / 2 - 6 * G.indepNum by linarith)
  rw [hG_eq, hG'_eq]; linarith

end StructuralClaims

/-! ### 5. Repaired Low-Degree Induced Edge Bounds -/

section Claim315Repairs

private lemma card_edgeFinset_induce_le_indepNum_sub_sq {V : Type*} [Finite V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {M T : Finset V}
    (hc35 : (H.induce (M : Set V)).IsC3C5Free) (hd : Disjoint M T)
    (hno_adj : ∀ u ∈ T, ∀ w ∈ M ∪ T, ¬H.Adj u w) :
    #(H.induce (M : Set V)).edgeFinset ≤ (H.indepNum - #T) ^ 2 := by
  have hedge := hc35.card_edgeFinset_le_indepNum_sq
  obtain ⟨I₀, hI₀_indep, hI₀_card⟩ := (H.induce (M : Set V)).exists_isNIndepSet_indepNum
  let I : Finset V := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_sub : I ⊆ M := fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact w.2
  have hIT_sub : I ∪ T ⊆ M ∪ T := Finset.union_subset_union_left hI_sub
  have hU_indep : H.IsIndepSet ((I ∪ T : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxI | hxT
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyI | hyT
      · rcases Finset.mem_map.mp hxI with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_map.mp hyI with ⟨u₂, hu₂, rfl⟩
        exact hI₀_indep hu₁ hu₂ (fun h ↦ hne (congrArg Subtype.val h)) hadj
      · exact hno_adj y hyT x (hIT_sub (Finset.mem_coe.mp hx)) hadj.symm
    · exact hno_adj x hxT y (hIT_sub (Finset.mem_coe.mp hy)) hadj
  have hcard_le : (H.induce (M : Set V)).indepNum + #T ≤ H.indepNum := by
    have hcard : #(I ∪ T) = (H.induce (M : Set V)).indepNum + #T := by
      rw [Finset.card_union_of_disjoint (hd.mono_left hI_sub), Finset.card_map, hI₀_card]
    exact hcard ▸ hU_indep.card_le_indepNum
  exact hedge.trans (Nat.pow_le_pow_left (by omega) 2)

/-- **First repair for the low-degree induced edge bound** (using
`(csabaModifiedGraph G A B).indepNum`): when `(A, B)` is a bipartition, `G[A]` is `{C₃, C₅}`-free,
and `I_A` has no internal neighbors in `A`, the edge count of `G'` on `csabaLowDegPart A B` is
bounded by the square of `(csabaModifiedGraph G A B).indepNum - (#I_A + #L_A)`. -/
theorem card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hbip : IsBipartition A B) (hc35A : (G.induce (A : Set V)).IsC3C5Free)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0) :
    #((csabaModifiedGraph G A B).induce (csabaLowDegPart G A B : Set V)).edgeFinset ≤
      ((csabaModifiedGraph G A B).indepNum -
        (#(csabaHighDegPart G A B) + #(csabaMidDegPart G A B))) ^ 2 := by
  have hc35 : ((csabaModifiedGraph G A B).induce (csabaLowDegPart G A B : Set V)).IsC3C5Free := by
    rw [induce_csabaLowDegPart_csabaModifiedGraph_eq hbip.1]
    exact hc35A.of_embedding
      (G.induceHomOfLE (Finset.coe_subset.mpr (csabaLowDegPart_subset G A B)))
  have hd := Finset.disjoint_union_right.mpr
    ⟨(disjoint_csabaHighDegPart_csabaLowDegPart G A B).symm,
      (disjoint_csabaMidDegPart_csabaLowDegPart G A B).symm⟩
  have hsub := Finset.union_subset (csabaLowDegPart_subset G A B)
    (Finset.union_subset (csabaHighDegPart_subset G A B) (csabaMidDegPart_subset G A B))
  rw [← Finset.card_union_of_disjoint (disjoint_csabaHighDegPart_csabaMidDegPart G A B)]
  exact card_edgeFinset_induce_le_indepNum_sub_sq hc35 hd fun _ hu _ hw ↦
    not_adj_csabaModifiedGraph_of_mem_high_or_mid hbip.1 hisoA (Finset.mem_union.mp hu) (hsub hw)

/-- **Second repair for the low-degree induced edge bound** (preserving `G.indepNum` and
subtracting only `#(csabaHighDegPart G A B)`): when `G[A]` is `{C₃, C₅}`-free and every vertex in
`I_A` has zero neighbors in `A`, `#(G.induce M_A).edgeFinset ≤ (G.indepNum - #I_A) ^ 2`. -/
theorem card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq
    {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hc35A : (G.induce (A : Set V)).IsC3C5Free)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0) :
    #(G.induce (csabaLowDegPart G A B : Set V)).edgeFinset ≤
      (G.indepNum - #(csabaHighDegPart G A B)) ^ 2 := by
  classical
  have hc35 := hc35A.of_embedding
    (G.induceHomOfLE (Finset.coe_subset.mpr (csabaLowDegPart_subset G A B)))
  have hsub := Finset.union_subset (csabaLowDegPart_subset G A B) (csabaHighDegPart_subset G A B)
  exact card_edgeFinset_induce_le_indepNum_sub_sq hc35
    (disjoint_csabaHighDegPart_csabaLowDegPart G A B).symm fun u hu w hw hadj ↦
      (hisoA u hu ▸ G.degreeIn_def A u ▸
        Finset.card_pos.mpr ⟨w, mem_neighborFinsetIn.mpr ⟨hsub hw, hadj⟩⟩).false

end Claim315Repairs

/-! ### 6. Explicit `Fin 20` Counterexample to the Unrepaired Low-Degree Bound -/

section Counterexample

/-- Left bipartition part `A = {0, ..., 9}` of the `Fin 20` counterexample. -/
def claim315CounterexamplePartA : Finset (Fin 20) := Finset.univ.filter fun v ↦ v.val < 10

theorem claim315CounterexamplePartA_def :
    claim315CounterexamplePartA = Finset.univ.filter fun v ↦ v.val < 10 := rfl

@[simp, grind =]
theorem mem_claim315CounterexamplePartA {v : Fin 20} :
    v ∈ claim315CounterexamplePartA ↔ v.val < 10 := by simp [claim315CounterexamplePartA_def]

/-- Right bipartition part `B = {10, ..., 19}` of the `Fin 20` counterexample. -/
def claim315CounterexamplePartB : Finset (Fin 20) := Finset.univ.filter fun v ↦ 10 ≤ v.val

theorem claim315CounterexamplePartB_def :
    claim315CounterexamplePartB = Finset.univ.filter fun v ↦ 10 ≤ v.val := rfl

@[simp, grind =]
theorem mem_claim315CounterexamplePartB {v : Fin 20} :
    v ∈ claim315CounterexamplePartB ↔ 10 ≤ v.val := by simp [claim315CounterexamplePartB_def]

/-- Explicit `20`-vertex `K₄`-free graph demonstrating that `csabaModifiedGraph` can strictly
increase the independence number and falsify `(α(G) - (|I_A| + |L_A|))²` on `csabaLowDegPart`. -/
def claim315CounterexampleGraph : SimpleGraph (Fin 20) :=
  SimpleGraph.fromRel fun u v ↦
    (u.val < 5 ∧ v.val = u.val + 5) ∨
    (u.val = 6 ∧ (v.val = 7 ∨ v.val = 9)) ∨ (u.val = 7 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 9) ∨
    (10 ≤ u.val ∧ v.val = u.val + 1 ∧ (u.val - 10) % 2 = 0) ∨
    (u.val < 5 ∧ 10 ≤ v.val ∧ (v.val - 10) / 2 ≠ u.val) ∨
    (5 ≤ u.val ∧ u.val < 10 ∧ 10 ≤ v.val ∧
      ((v.val - 10) / 2 = u.val - 5 ∨ (u.val = 5 ∧ (v.val = 12 ∨ v.val = 14))))

/-- Constructive decidability of adjacency in `claim315CounterexampleGraph`. -/
instance instDecidableRelClaim315CounterexampleGraphAdj :
    DecidableRel claim315CounterexampleGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

@[simp, grind =]
theorem claim315CounterexampleGraph_adj {u v : Fin 20} :
    claim315CounterexampleGraph.Adj u v ↔ u ≠ v ∧
      (((u.val < 5 ∧ v.val = u.val + 5) ∨
        (u.val = 6 ∧ (v.val = 7 ∨ v.val = 9)) ∨ (u.val = 7 ∧ v.val = 8) ∨ (u.val = 8 ∧ v.val = 9) ∨
        (10 ≤ u.val ∧ v.val = u.val + 1 ∧ (u.val - 10) % 2 = 0) ∨
        (u.val < 5 ∧ 10 ≤ v.val ∧ (v.val - 10) / 2 ≠ u.val) ∨
        (5 ≤ u.val ∧ u.val < 10 ∧ 10 ≤ v.val ∧
          ((v.val - 10) / 2 = u.val - 5 ∨ (u.val = 5 ∧ (v.val = 12 ∨ v.val = 14))))) ∨
       ((v.val < 5 ∧ u.val = v.val + 5) ∨
        (v.val = 6 ∧ (u.val = 7 ∨ u.val = 9)) ∨ (v.val = 7 ∧ u.val = 8) ∨ (v.val = 8 ∧ u.val = 9) ∨
        (10 ≤ v.val ∧ u.val = v.val + 1 ∧ (v.val - 10) % 2 = 0) ∨
        (v.val < 5 ∧ 10 ≤ u.val ∧ (u.val - 10) / 2 ≠ v.val) ∨
        (5 ≤ v.val ∧ v.val < 10 ∧ 10 ≤ u.val ∧
          ((u.val - 10) / 2 = v.val - 5 ∨ (v.val = 5 ∧ (u.val = 12 ∨ u.val = 14)))))) := Iff.rfl

private lemma claim315_isBipartition :
    IsBipartition claim315CounterexamplePartA claim315CounterexamplePartB := by
  rw [isBipartition_iff]; refine ⟨Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_, ?_⟩
  · simp only [mem_claim315CounterexamplePartA, mem_claim315CounterexamplePartB] at hvA hvB; omega
  · ext v; simp only [Finset.mem_union, mem_claim315CounterexamplePartA,
      mem_claim315CounterexamplePartB, Finset.mem_univ, iff_true]; omega

private lemma claim315_colorable_induce {P : Finset (Fin 20)}
    (hP : (∀ v ∈ P, v.val < 10) ∨ ∀ v ∈ P, 10 ≤ v.val) :
    (claim315CounterexampleGraph.induce (P : Set (Fin 20))).Colorable 2 := by
  refine ⟨⟨fun x ↦ ⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩, fun {x y} hadj heq ↦ ?_⟩⟩
  have hmod : x.1.val % 2 = y.1.val % 2 := congrArg Fin.val heq
  have hadj' : claim315CounterexampleGraph.Adj x.1 y.1 := hadj
  rw [claim315CounterexampleGraph_adj] at hadj'
  rcases hP with hA | hB
  · have := hA x.1 x.2; have := hA y.1 y.2; omega
  · have := hB x.1 x.2; have := hB y.1 y.2; omega

private lemma claim315_colorable_partA :
    (claim315CounterexampleGraph.induce (claim315CounterexamplePartA : Set (Fin 20))).Colorable 2 :=
  claim315_colorable_induce (Or.inl fun _ hv ↦ mem_claim315CounterexamplePartA.mp hv)

private lemma claim315_colorable_partB :
    (claim315CounterexampleGraph.induce (claim315CounterexamplePartB : Set (Fin 20))).Colorable 2 :=
  claim315_colorable_induce (Or.inr fun _ hv ↦ mem_claim315CounterexamplePartB.mp hv)

private lemma free_odd_cycles_of_colorable_two {W : Type*} {H : SimpleGraph W}
    (hc : H.Colorable 2) : ∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free H := by
  obtain ⟨c⟩ := hc; intro k hk ⟨f⟩
  rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7) with rfl | rfl | rfl
  · exact not_isBipartite_cycleGraph_odd 0 ⟨c.comp f.toHom⟩
  · exact not_isBipartite_cycleGraph_odd 1 ⟨c.comp f.toHom⟩
  · exact not_isBipartite_cycleGraph_odd 2 ⟨c.comp f.toHom⟩

private lemma card_inter_le_two_of_induce_cliqueFree_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {K P : Finset V} (hK : G.IsClique (K : Set V))
    (htri : (G.induce (P : Set V)).CliqueFree 3) : #(K ∩ P) ≤ 2 := by
  by_contra! hgt
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  let emb : {w // w ∈ S} ↪ (P : Set V) :=
    ⟨fun w ↦ ⟨w.1, (Finset.mem_inter.mp (hS w.2)).2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine htri (S.attach.map emb) ⟨fun x hx y hy hne ↦ ?_, by simp [hScard]⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
  exact hK (Finset.mem_inter.mp (hS a.2)).1 (Finset.mem_inter.mp (hS b.2)).1
    (fun h ↦ hne (Subtype.ext h))

private lemma claim315_cliqueFree_four : claim315CounterexampleGraph.CliqueFree 4 := by
  intro K hK
  have hKA_le := card_inter_le_two_of_induce_cliqueFree_three (P := claim315CounterexamplePartA)
    hK.isClique ((cliqueFree_three_iff_not_hasInducedCycle_three _).mpr
      claim315_colorable_partA.isC3C5Free.1)
  have hKB_le := card_inter_le_two_of_induce_cliqueFree_three (P := claim315CounterexamplePartB)
    hK.isClique ((cliqueFree_three_iff_not_hasInducedCycle_three _).mpr
      claim315_colorable_partB.isC3C5Free.1)
  have hsum : #(K ∩ claim315CounterexamplePartA) + #(K ∩ claim315CounterexamplePartB) = 4 := by
    have hd : Disjoint (K ∩ claim315CounterexamplePartA) (K ∩ claim315CounterexamplePartB) :=
      claim315_isBipartition.1.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
      claim315_isBipartition.2, Finset.inter_univ, hK.card_eq]
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(K ∩ claim315CounterexamplePartA))
  obtain ⟨b₁, hb₁, b₂, hb₂, hb_ne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(K ∩ claim315CounterexamplePartB))
  rcases Finset.mem_inter.mp ha₁ with ⟨ha₁K, ha₁A⟩; rcases Finset.mem_inter.mp ha₂ with ⟨ha₂K, ha₂A⟩
  rcases Finset.mem_inter.mp hb₁ with ⟨hb₁K, hb₁B⟩; rcases Finset.mem_inter.mp hb₂ with ⟨hb₂K, hb₂B⟩
  rw [mem_claim315CounterexamplePartA] at ha₁A ha₂A
  rw [mem_claim315CounterexamplePartB] at hb₁B hb₂B
  have h1 := hK.isClique ha₁K ha₂K ha_ne; have h2 := hK.isClique hb₁K hb₂K hb_ne
  have h3 := hK.isClique ha₁K hb₁K (fun h ↦ by subst h; omega)
  have h4 := hK.isClique ha₁K hb₂K (fun h ↦ by subst h; omega)
  have h5 := hK.isClique ha₂K hb₁K (fun h ↦ by subst h; omega)
  have h6 := hK.isClique ha₂K hb₂K (fun h ↦ by subst h; omega)
  rw [claim315CounterexampleGraph_adj] at h1 h2 h3 h4 h5 h6
  have := a₁.isLt; have := a₂.isLt; have := b₁.isLt; have := b₂.isLt; omega

private lemma card_indep_le_of_clique_cover {V ι : Type*} [DecidableEq V] [Fintype ι]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (C : ι → Finset V)
    (hcov : S ⊆ Finset.univ.biUnion C) (hclq : ∀ i, G.IsClique (C i : Set V)) :
    #S ≤ Fintype.card ι := by
  have hle : ∀ i, #(S ∩ C i) ≤ 1 := fun i ↦ by
    by_contra! hgt; obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hgt
    exact hS (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 hne
      (hclq i (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp hv).2 hne)
  calc #S = #(Finset.univ.biUnion fun i ↦ S ∩ C i) := by
          rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hcov]
    _ ≤ ∑ i : ι, #(S ∩ C i) := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 1 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = Fintype.card ι := by simp

private lemma claim315_card_indep_le_five {S : Finset (Fin 20)}
    (hS : claim315CounterexampleGraph.IsIndepSet (S : Set (Fin 20))) : #S ≤ 5 := by
  let X : Finset (Fin 20) := Finset.univ.filter fun v ↦ v.val < 5
  let B : Finset (Fin 20) := claim315CounterexamplePartB
  have hm_clq : ∀ i : Fin 5, claim315CounterexampleGraph.IsClique
      (({⟨i.val, by have := i.isLt; omega⟩,
         ⟨i.val + 5, by have := i.isLt; omega⟩} : Finset (Fin 20)) : Set (Fin 20)) :=
    fun i ↦ by fin_cases i <;> decide
  have ht_clq : ∀ i : Fin 5, claim315CounterexampleGraph.IsClique
      (({⟨5 + i.val, by have := i.isLt; omega⟩, ⟨10 + 2 * i.val, by have := i.isLt; omega⟩,
         ⟨11 + 2 * i.val, by have := i.isLt; omega⟩} : Finset (Fin 20)) : Set (Fin 20)) :=
    fun i ↦ by fin_cases i <;> decide
  have hY'_aux : ∀ i : Fin 5,
      #(Finset.univ.filter fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10 ∧ v.val ≠ i.val + 5) = 4 ∧
        ¬claim315CounterexampleGraph.IsIndepSet
          ((Finset.univ.filter fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10 ∧ v.val ≠ i.val + 5) :
            Set (Fin 20)) := fun i ↦ by rw [isIndepSet_iff]; fin_cases i <;> decide
  by_cases hSX : (S ∩ X).Nonempty
  · by_cases hSB : (S ∩ B).Nonempty
    · obtain ⟨x, hx⟩ := hSX; obtain ⟨b, hb⟩ := hSB
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxX⟩
      rcases Finset.mem_inter.mp hb with ⟨hbS, hbB⟩
      have hx5 : x.val < 5 := (Finset.mem_filter.mp hxX).2
      have hb10 : 10 ≤ b.val := mem_claim315CounterexamplePartB.mp hbB
      have hdiv_eq : ∀ u ∈ S, u.val < 5 → ∀ w ∈ S, 10 ≤ w.val → (w.val - 10) / 2 = u.val := by
        intro u hu hu5 w hw hw10; by_contra hne
        exact hS hu hw (fun h ↦ by subst h; omega) ⟨fun h ↦ by subst h; omega,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu5, hw10, hne⟩))))))⟩
      let Y' : Finset (Fin 20) :=
        Finset.univ.filter fun v ↦ 5 ≤ v.val ∧ v.val < 10 ∧ v.val ≠ x.val + 5
      have herase : (S.erase x).erase b ⊆ Y' := fun v hv ↦ by
        rcases Finset.mem_erase.mp hv with ⟨hvb, hv'⟩
        rcases Finset.mem_erase.mp hv' with ⟨hvx, hvS⟩
        have hv5 : 5 ≤ v.val := by
          by_contra! hlt; exact hvx (Fin.ext ((hdiv_eq v hvS hlt b hbS hb10).symm.trans
            (hdiv_eq x hxS hx5 b hbS hb10)))
        have hv10 : v.val < 10 := by
          by_contra! hge
          have h1 := hdiv_eq x hxS hx5 v hvS hge; have h2 := hdiv_eq x hxS hx5 b hbS hb10
          have hv_ne_b : v.val ≠ b.val := fun h ↦ hvb (Fin.ext h)
          have := v.isLt; have := b.isLt
          by_cases hlt : v.val < b.val
          · exact hS hvS hbS hvb ⟨hvb, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hge, by omega, by omega⟩)))))⟩
          · exact hS hbS hvS hvb.symm ⟨hvb.symm, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hb10, by omega, by omega⟩)))))⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv5, hv10, fun heq ↦
          hS hxS hvS hvx.symm ⟨hvx.symm, Or.inl (Or.inl ⟨hx5, heq⟩)⟩⟩
      have hlt4 : #((S.erase x).erase b) < 4 := by
        rw [← (hY'_aux ⟨x.val, hx5⟩).1]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨herase, fun heq ↦
          (hY'_aux ⟨x.val, hx5⟩).2 (hS.mono (Finset.coe_subset.mpr (heq ▸ fun _ h ↦
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))⟩)
      have hb_er : b ∈ S.erase x := Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, hbS⟩
      have := Finset.card_erase_add_one hb_er; have := Finset.card_erase_add_one hxS; omega
    · have hSB_empty := Finset.not_nonempty_iff_eq_empty.mp hSB
      refine card_indep_le_of_clique_cover hS
        (fun i : Fin 5 ↦ {⟨i.val, by omega⟩, ⟨i.val + 5, by omega⟩}) (fun v hv ↦ ?_) hm_clq
      have hv10 : v.val < 10 := by
        by_contra! hge; exact Finset.notMem_empty v
          (hSB_empty ▸ Finset.mem_inter.mpr ⟨hv, mem_claim315CounterexamplePartB.mpr hge⟩)
      rw [Finset.mem_biUnion]
      by_cases hv5 : v.val < 5
      · exact ⟨⟨v.val, hv5⟩, Finset.mem_univ _, by simp⟩
      · exact ⟨⟨v.val - 5, by omega⟩, Finset.mem_univ _,
          Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega))))⟩
  · have hSX_empty := Finset.not_nonempty_iff_eq_empty.mp hSX
    refine card_indep_le_of_clique_cover hS
      (fun i : Fin 5 ↦ {⟨5 + i.val, by omega⟩, ⟨10 + 2 * i.val, by omega⟩,
        ⟨11 + 2 * i.val, by omega⟩}) (fun v hv ↦ ?_) ht_clq
    have hv5 : 5 ≤ v.val := by
      by_contra! hlt; exact Finset.notMem_empty v
        (hSX_empty ▸ Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨mem_univ v, hlt⟩⟩)
    rw [Finset.mem_biUnion]
    by_cases hv10 : v.val < 10
    · exact ⟨⟨v.val - 5, by omega⟩, Finset.mem_univ _,
        Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp; omega)))⟩
    · refine ⟨⟨(v.val - 10) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hev : (v.val - 10) % 2 = 0
      · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))

/-- The independence number of `Papers.arxiv_2503_00644.claim315CounterexampleGraph` is `5`. -/
theorem indepNum_claim315CounterexampleGraph : claim315CounterexampleGraph.indepNum = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_indep, hS_card⟩ := claim315CounterexampleGraph.exists_isNIndepSet_indepNum
    exact hS_card ▸ claim315_card_indep_le_five hS_indep
  · let X : Finset (Fin 20) := Finset.univ.filter fun v ↦ v.val < 5
    have hX_card : #X = 5 := by decide
    have hX_indep : claim315CounterexampleGraph.IsIndepSet (X : Set (Fin 20)) := by
      rw [isIndepSet_iff]; decide
    exact hX_card ▸ hX_indep.card_le_indepNum

private lemma claim315_tiers :
    csabaHighDegPart claim315CounterexampleGraph
        claim315CounterexamplePartA claim315CounterexamplePartB = ∅ ∧
      csabaHighDegPart claim315CounterexampleGraph
        claim315CounterexamplePartB claim315CounterexamplePartA = ∅ ∧
      csabaMidDegPart claim315CounterexampleGraph
        claim315CounterexamplePartA claim315CounterexamplePartB =
        Finset.univ.filter (fun v : Fin 20 ↦ v.val < 5) ∧
      csabaLowDegPart claim315CounterexampleGraph
        claim315CounterexamplePartA claim315CounterexamplePartB =
        Finset.univ.filter (fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10) ∧
      csabaMidDegPart claim315CounterexampleGraph
        claim315CounterexamplePartB claim315CounterexamplePartA = ∅ := by
  have hind := indepNum_claim315CounterexampleGraph
  have hcardA : #claim315CounterexamplePartA = 10 := by decide
  have hcardB : #claim315CounterexamplePartB = 10 := by decide
  have hdegB_vals : ∀ v : Fin 20, v ∈ claim315CounterexamplePartA →
      (v.val < 5 → claim315CounterexampleGraph.degreeIn claim315CounterexamplePartB v = 8) ∧
        (5 ≤ v.val → claim315CounterexampleGraph.degreeIn claim315CounterexamplePartB v ≤ 4) := by
    intro v hv; revert hv; fin_cases v <;> decide
  have hdegA_B : ∀ u : Fin 20, u ∈ claim315CounterexamplePartB →
      claim315CounterexampleGraph.degreeIn claim315CounterexamplePartA u ≤ 6 := by
    intro u hu; revert hu; fin_cases u <;> decide
  have hHA : csabaHighDegPart claim315CounterexampleGraph
      claim315CounterexamplePartA claim315CounterexamplePartB = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    rcases mem_csabaHighDegPart.mp hv with ⟨_, hgt⟩
    have hle : (claim315CounterexampleGraph.degreeIn claim315CounterexamplePartB v : ℝ) ≤ 10 := by
      exact_mod_cast (claim315CounterexampleGraph.degreeIn_le_card _ v).trans_eq hcardB
    rw [hcardB, hind] at hgt; linarith
  have hLA : csabaMidDegPart claim315CounterexampleGraph
      claim315CounterexamplePartA claim315CounterexamplePartB =
      Finset.univ.filter (fun v : Fin 20 ↦ v.val < 5) := by
    ext v; simp only [mem_csabaMidDegPart, Finset.mem_filter, Finset.mem_univ, true_and, hcardB,
      hind]
    refine ⟨fun ⟨hvA, hlo, _⟩ ↦ ?_, fun hlt5 ↦ ?_⟩
    · by_contra! hge5
      have hle4 : (claim315CounterexampleGraph.degreeIn claim315CounterexamplePartB v : ℝ) ≤ 4 := by
        exact_mod_cast (hdegB_vals v hvA).2 hge5
      norm_num at hlo; linarith
    · have hvA : v ∈ claim315CounterexamplePartA := mem_claim315CounterexamplePartA.mpr (by omega)
      rw [(hdegB_vals v hvA).1 hlt5]; exact ⟨hvA, by norm_num, by norm_num⟩
  refine ⟨hHA, ?_, hLA, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    rcases mem_csabaHighDegPart.mp hu with ⟨_, hgt⟩
    have hle : (claim315CounterexampleGraph.degreeIn claim315CounterexamplePartA u : ℝ) ≤ 10 := by
      exact_mod_cast (claim315CounterexampleGraph.degreeIn_le_card _ u).trans_eq hcardA
    rw [hcardA, hind] at hgt; linarith
  · rw [csabaLowDegPart_eq_sdiff claim315CounterexampleGraph, hHA, hLA]; decide
  · rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    rcases mem_csabaMidDegPart.mp hu with ⟨huB, hlo, _⟩
    have hle6 : (claim315CounterexampleGraph.degreeIn claim315CounterexamplePartA u : ℝ) ≤ 6 := by
      exact_mod_cast hdegA_B u huB
    rw [hcardA, hind] at hlo; norm_num at hlo; linarith

/-- Complete verification that `claim315CounterexampleGraph` and its bipartition
`(claim315CounterexamplePartA, claim315CounterexamplePartB)` satisfy all Step 4–5 structural
hypotheses while refuting the unrepaired `(α(G) - (|I_A| + |L_A|))²` upper bound on `G'[M_A]`. -/
theorem claim315Counterexample_disproof :
    let G := claim315CounterexampleGraph
    let A := claim315CounterexamplePartA
    let B := claim315CounterexamplePartB
    IsBipartition A B ∧ G.CliqueFree 4 ∧
      (Fintype.card (Fin 20) : ℝ) / 4 ≤ G.minDegree ∧
      (∀ v ∈ A, G.degreeIn A v ≤ G.indepNum) ∧ (∀ u ∈ B, G.degreeIn B u ≤ G.indepNum) ∧
      (Fintype.card (Fin 20) : ℝ) / 2 - 3 * G.indepNum ≤ #A ∧
      (Fintype.card (Fin 20) : ℝ) / 2 - 3 * G.indepNum ≤ #B ∧
      (∀ k ∈ ({3, 5, 7} : Finset ℕ),
        (cycleGraph k).Free (G.induce (A : Set (Fin 20))) ∧
          (cycleGraph k).Free (G.induce (B : Set (Fin 20)))) ∧
      #G.edgeFinset ≤ #(csabaModifiedGraph G A B).edgeFinset ∧
      (csabaModifiedGraph G A B).CliqueFree 4 ∧
      ¬(#((csabaModifiedGraph G A B).induce (csabaLowDegPart G A B : Set (Fin 20))).edgeFinset ≤
          (G.indepNum - (#(csabaHighDegPart G A B) + #(csabaMidDegPart G A B))) ^ 2) := by
  let G := claim315CounterexampleGraph
  let A := claim315CounterexamplePartA; let B := claim315CounterexamplePartB
  obtain ⟨hHA_empty, hHB_empty, hLA_eq, hMA_eq, hLB_empty⟩ := claim315_tiers
  have hind : G.indepNum = 5 := indepNum_claim315CounterexampleGraph
  have hcardA : #A = 10 := by decide
  have hcardB : #B = 10 := by decide
  have hminDeg : 5 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; rw [hv]; fin_cases v <;> decide
  have hMA_edges : #(G.induce (csabaLowDegPart G A B : Set (Fin 20))).edgeFinset = 4 := by
    have hsum_M0 : ∑ v ∈ Finset.univ.filter (fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10),
        G.degreeIn (Finset.univ.filter (fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10)) v = 8 := by decide
    have h2 := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce (csabaLowDegPart G A B)
    dsimp only [G, A, B] at hsum_M0 h2 ⊢; rw [hMA_eq] at h2 ⊢; omega
  have hMA_edges_G' :=
    (card_edgeFinset_induce_csabaLowDegPart_csabaModifiedGraph_eq claim315_isBipartition.1).trans
      hMA_edges
  have hLA_card : #(csabaMidDegPart G A B) = 5 := by dsimp only [G, A, B]; rw [hLA_eq]; decide
  have hedge_le : #G.edgeFinset ≤ #(csabaModifiedGraph G A B).edgeFinset := by
    let G' := csabaModifiedGraph G A B
    have htotG := G.cutEdgeCount_add_induce_eq_card_edgeFinset claim315_isBipartition
    have htotG' := G'.cutEdgeCount_add_induce_eq_card_edgeFinset claim315_isBipartition
    have hG_A : #(G.induce (A : Set (Fin 20))).edgeFinset = 9 := by
      have hsumA : ∑ v ∈ A, G.degreeIn A v = 18 := by decide
      have h2 := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A; omega
    have hG'_B_eq : #(G'.induce (B : Set (Fin 20))).edgeFinset =
        #(G.induce (B : Set (Fin 20))).edgeFinset := by
      have hMB_eq : csabaLowDegPart G B A = B := by
        dsimp only [G, A, B]
        rw [csabaLowDegPart_eq_sdiff claim315CounterexampleGraph, hHB_empty, hLB_empty]; simp
      have heq1 : #(G'.induce (B : Set (Fin 20))).edgeFinset =
          #((csabaModifiedGraph G B A).induce (B : Set (Fin 20))).edgeFinset :=
        card_edgeFinset_eq_of_eq (congrArg (·.induce (B : Set (Fin 20)))
          (csabaModifiedGraph_comm G A B))
      have heq2 := card_edgeFinset_induce_csabaLowDegPart_csabaModifiedGraph_eq
        (G := G) claim315_isBipartition.symm.1
      rw [hMB_eq] at heq2; exact heq1.trans heq2
    have hcut_G : G.cutEdgeCount A B = 52 := by decide
    have hcut_G' : 62 ≤ G'.cutEdgeCount A B := by
      have hun : csabaMidDegPart G A B ∪ csabaLowDegPart G A B = A := by
        have hu := union_csabaParts G A B; dsimp only [G, A, B] at hu ⊢
        rwa [hHA_empty, Finset.empty_union] at hu
      have hsplit : G'.cutEdgeCount A B = G'.cutEdgeCount (csabaMidDegPart G A B) B +
          G'.cutEdgeCount (csabaLowDegPart G A B) B := by
        conv_lhs => enter [2]; rw [← hun]
        exact G'.cutEdgeCount_union_left (disjoint_csabaMidDegPart_csabaLowDegPart G A B) B
      have hLA_cut : G'.cutEdgeCount (csabaMidDegPart G A B) B = 50 := by
        rw [cutEdgeCount_eq_mul_of_forall_adj fun _ hu _ hb ↦
          (csabaModifiedGraph_adj_of_mem_of_mem claim315_isBipartition.1
            (csabaMidDegPart_subset G A B hu) hb).mpr (Or.inl (Or.inr hu)), hLA_card, hcardB]
      have hc0 : G.cutEdgeCount
          (Finset.univ.filter (fun v : Fin 20 ↦ 5 ≤ v.val ∧ v.val < 10)) B = 12 := by decide
      have hM_G : G.cutEdgeCount (csabaLowDegPart G A B) B = 12 := by
        dsimp only [G, A, B] at hc0 ⊢; rwa [hMA_eq]
      have hMA_cut := hM_G ▸ cutEdgeCount_le_csabaModifiedGraph claim315_isBipartition.1
        (csabaLowDegPart_subset G A B) Subset.rfl
      dsimp only [G', G, A, B] at hsplit hLA_cut hMA_cut ⊢; omega
    dsimp only [G', G, A, B] at htotG htotG' hG_A hG'_B_eq hcut_G hcut_G' ⊢; omega
  have hcf_G' : (csabaModifiedGraph G A B).CliqueFree 4 :=
    cliqueFree_four_csabaModifiedGraph claim315_cliqueFree_four claim315_isBipartition
      ((cliqueFree_three_iff_not_hasInducedCycle_three _).mpr
        claim315_colorable_partA.isC3C5Free.1)
      ((cliqueFree_three_iff_not_hasInducedCycle_three _).mpr
        claim315_colorable_partB.isC3C5Free.1)
      (fun v hv ↦ (Finset.notMem_empty v (hHA_empty ▸ hv)).elim)
      (fun u hu ↦ (Finset.notMem_empty u (hHB_empty ▸ hu)).elim)
  refine ⟨claim315_isBipartition, claim315_cliqueFree_four, ?_, ?_, ?_, ?_, ?_, ?_,
    hedge_le, hcf_G', ?_⟩
  · have h5 : (5 : ℝ) ≤ G.minDegree := by exact_mod_cast hminDeg
    rw [Fintype.card_fin]; linarith
  · intro v hv; rw [hind]; revert hv; fin_cases v <;> decide
  · intro u hu; rw [hind]; revert hu; fin_cases u <;> decide
  · rw [Fintype.card_fin, hind, hcardA]; norm_num
  · rw [Fintype.card_fin, hind, hcardB]; norm_num
  · exact fun k hk ↦ ⟨free_odd_cycles_of_colorable_two claim315_colorable_partA k hk,
      free_odd_cycles_of_colorable_two claim315_colorable_partB k hk⟩
  · dsimp only [G, A, B] at hMA_edges_G' hind hLA_card ⊢
    rw [hMA_edges_G', hind, hHA_empty, hLA_card]; norm_num

end Counterexample

/-! ### 7. Auxiliary Quadratic Function and Final Step 5 Edge-Count Bound -/

section FinalBound

/-- Csaba's Step 5 auxiliary quadratic function
`f(a, b, α, x) = x * ((b + α) / 2) + (a - x) * b + 2 * (α - (a - x)) ^ 2`. -/
noncomputable def csabaAuxFunc (a b α x : ℝ) : ℝ :=
  x * ((b + α) / 2) + (a - x) * b + 2 * (α - (a - x)) ^ 2

theorem csabaAuxFunc_def (a b α x : ℝ) :
    csabaAuxFunc a b α x = x * ((b + α) / 2) + (a - x) * b + 2 * (α - (a - x)) ^ 2 := rfl

/-- When `a + b = n`, evaluating `csabaAuxFunc a b α` at `x = a - α` yields
`n ^ 2 / 8 + (α * n - α ^ 2) / 2 - (a - n / 2) ^ 2 / 2`. -/
theorem csabaAuxFunc_sub_alpha_eq {a b α n : ℝ} (h : a + b = n) :
    csabaAuxFunc a b α (a - α) = n ^ 2 / 8 + (α * n - α ^ 2) / 2 - (a - n / 2) ^ 2 / 2 := by
  rw [csabaAuxFunc_def, show b = n - a by linarith]; ring

/-- On `(-∞, a]`, `csabaAuxFunc a b α` is antitone whenever `9 * α ≤ b`. -/
theorem antitoneOn_csabaAuxFunc {a b α : ℝ} (hb : 9 * α ≤ b) :
    AntitoneOn (csabaAuxFunc a b α) (Set.Iic a) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  rw [csabaAuxFunc_def, csabaAuxFunc_def]
  have hfact :
      (x * ((b + α) / 2) + (a - x) * b + 2 * (α - (a - x)) ^ 2) -
        (y * ((b + α) / 2) + (a - y) * b + 2 * (α - (a - y)) ^ 2) =
      (y - x) * ((b - 9 * α) / 2 + 2 * (a - x) + 2 * (a - y)) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ (b - 9 * α) / 2 + 2 * (a - x) + 2 * (a - y) by linarith)]

private lemma csabaAuxFunc_le_sub_alpha {a b α t : ℝ} (ht0 : 0 ≤ t) (htα : t ≤ α)
    (hb : 9 * α ≤ b) :
    csabaAuxFunc a b α (a - t) ≤ csabaAuxFunc a b α (a - α) :=
  antitoneOn_csabaAuxFunc hb (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by linarith))
    (by linarith)

private lemma cutEdgeCount_add_two_mul_induce_le_csabaAuxFunc {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hc35A : (G.induce (A : Set V)).IsC3C5Free)
    (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum)
    (hisoA : ∀ v ∈ csabaHighDegPart G A B, G.degreeIn A v = 0)
    (hb20 : (20 : ℝ) * G.indepNum ≤ #B) :
    (G.cutEdgeCount A B : ℝ) + 2 * (#(G.induce (A : Set V)).edgeFinset : ℝ) ≤
      csabaAuxFunc #A #B G.indepNum ((#A : ℝ) - G.indepNum) := by
  classical
  let HA := csabaHighDegPart G A B; let LA := csabaMidDegPart G A B; let MA := csabaLowDegPart G A B
  have hd1 := disjoint_csabaHighDegPart_csabaMidDegPart G A B
  have hd2 := Finset.disjoint_union_left.mpr ⟨disjoint_csabaHighDegPart_csabaLowDegPart G A B,
    disjoint_csabaMidDegPart_csabaLowDegPart G A B⟩
  have hun : (HA ∪ LA) ∪ MA = A := union_csabaParts G A B
  have hpart : (#HA : ℝ) + #LA + #MA = #A := by
    exact_mod_cast card_csabaHighDegPart_add_mid_add_low G A B
  have hHL_le : #HA + #LA ≤ G.indepNum :=
    card_csabaHighDegPart_add_csabaMidDegPart_le_indepNum hcf A B
  have ht_le : (#HA : ℝ) + #LA ≤ G.indepNum := by exact_mod_cast hHL_le
  have hlA_nn : (0 : ℝ) ≤ #LA := Nat.cast_nonneg _
  have hiA_nn : (0 : ℝ) ≤ #HA := Nat.cast_nonneg _
  have hα_nn : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  have hcut_le : (G.cutEdgeCount A B : ℝ) ≤
      #MA * (((#B : ℝ) + G.indepNum) / 2) + #LA * ((#B : ℝ) / 2 + 4 * G.indepNum) + #HA * #B := by
    have hsplit : G.cutEdgeCount A B =
        G.cutEdgeCount HA B + G.cutEdgeCount LA B + G.cutEdgeCount MA B := by
      conv_lhs => enter [2]; rw [← hun]
      rw [G.cutEdgeCount_union_left hd2, G.cutEdgeCount_union_left hd1]
    have hH := cutEdgeCount_le_mul_of_degreeIn_le (S := HA) (T := B)
      fun v _ ↦ Nat.cast_le.mpr (G.degreeIn_le_card B v)
    have hL := cutEdgeCount_le_mul_of_degreeIn_le (S := LA) (T := B)
      fun _ hv ↦ (mem_csabaMidDegPart.mp hv).2.2
    have hM := cutEdgeCount_le_mul_of_degreeIn_le (S := MA) (T := B)
      fun _ hv ↦ (mem_csabaLowDegPart.mp hv).2
    have hsplit_r : (G.cutEdgeCount A B : ℝ) =
        (G.cutEdgeCount HA B : ℝ) + G.cutEdgeCount LA B + G.cutEdgeCount MA B := by
      exact_mod_cast hsplit
    linarith
  have hind_nat : 2 * #(G.induce (A : Set V)).edgeFinset ≤
      2 * (#LA * G.indepNum) + 2 * #(G.induce (MA : Set V)).edgeFinset := by
    rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A,
      ← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce MA,
      sum_degreeIn_eq_of_indep_left hd2 hun
        (isIndepSet_csabaHighDegPart_union_csabaMidDegPart hcf A B)]
    have hcut_HL : G.cutEdgeCount (HA ∪ LA) MA ≤ #LA * G.indepNum := by
      rw [G.cutEdgeCount_union_left hd1]
      have h0 : G.cutEdgeCount HA MA = 0 := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left]
        exact Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero
          ((G.degreeIn_mono_set (csabaLowDegPart_subset G A B) u).trans_eq (hisoA u hu))
      have h1 : G.cutEdgeCount LA MA ≤ #LA * G.indepNum := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left]
        exact (Finset.sum_le_sum fun v hv ↦
          (G.degreeIn_mono_set (csabaLowDegPart_subset G A B) v).trans
            (hdegA v (csabaMidDegPart_subset G A B hv))).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul])
      dsimp only [HA, LA, MA] at h0 h1 ⊢; omega
    dsimp only [HA, LA, MA] at hcut_HL ⊢; omega
  have hMA_sq := card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq (B := B) hc35A hisoA
  have hMA_sq_r : (#(G.induce (MA : Set V)).edgeFinset : ℝ) ≤ ((G.indepNum : ℝ) - #HA) ^ 2 := by
    have hr : (#(G.induce (MA : Set V)).edgeFinset : ℝ) ≤
        (((G.indepNum - #HA : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hMA_sq
    rwa [Nat.cast_sub (by omega : #HA ≤ G.indepNum)] at hr
  have hind_r : 2 * (#(G.induce (A : Set V)).edgeFinset : ℝ) ≤
      2 * (#LA : ℝ) * G.indepNum + 2 * ((G.indepNum : ℝ) - #HA) ^ 2 := by
    have hr : (2 * #(G.induce (A : Set V)).edgeFinset : ℝ) ≤
        (2 * (#LA * G.indepNum) + 2 * #(G.induce (MA : Set V)).edgeFinset : ℕ) := by
      exact_mod_cast hind_nat
    push_cast at hr; linarith
  have hstep1 : #MA * (((#B : ℝ) + G.indepNum) / 2) + #LA * ((#B : ℝ) / 2 + 4 * G.indepNum) +
      #HA * #B + 2 * (#LA : ℝ) * G.indepNum + 2 * ((G.indepNum : ℝ) - #HA) ^ 2 ≤
      csabaAuxFunc #A #B G.indepNum ((#A : ℝ) - (#HA + #LA)) := by
    rw [csabaAuxFunc_def]
    have hmA_eq : (#A : ℝ) - (#HA + #LA) = #MA := by linarith
    have hdiff :
        (#MA * (((#B : ℝ) + G.indepNum) / 2) + ((#A : ℝ) - #MA) * #B +
          2 * ((G.indepNum : ℝ) - ((#A : ℝ) - #MA)) ^ 2) -
          (#MA * (((#B : ℝ) + G.indepNum) / 2) + #LA * ((#B : ℝ) / 2 + 4 * G.indepNum) +
            #HA * #B + 2 * (#LA : ℝ) * G.indepNum + 2 * ((G.indepNum : ℝ) - #HA) ^ 2) =
        #LA * (((#B : ℝ) - 20 * G.indepNum) / 2 + 4 * #HA + 2 * #LA) := by
      rw [show (#A : ℝ) - #MA = #HA + #LA by linarith]; ring
    rw [hmA_eq]
    linarith [mul_nonneg hlA_nn
      (show 0 ≤ ((#B : ℝ) - 20 * G.indepNum) / 2 + 4 * #HA + 2 * #LA by linarith)]
  have hstep2 := csabaAuxFunc_le_sub_alpha (a := (#A : ℝ)) (b := (#B : ℝ))
    (by linarith) ht_le (by linarith)
  linarith

/-- **Step 5 final edge-count bound with imbalance penalty.** For any `K₄`-free finite graph `G`
with minimum degree at least `n / 4`, `(46 : ℝ) * G.indepNum ≤ n`, and a `{C₃, C₅}`-free
bipartition `(A, B)` whose parts have internal maximum degrees at most `G.indepNum` and sizes at
least `n / 2 - 3 * G.indepNum`, `#G.edgeFinset` is at most
`n ^ 2 / 8 + (G.indepNum * n - G.indepNum ^ 2) / 2 - (#A - n / 2) ^ 2 / 2`. -/
theorem card_edgeFinset_le_of_step4_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hbip : IsBipartition A B)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum)
    (hdegB : ∀ u ∈ B, G.degreeIn B u ≤ G.indepNum)
    (hA_lb : (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #A)
    (hB_lb : (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #B)
    (hc35A : (G.induce (A : Set V)).IsC3C5Free) (hc35B : (G.induce (B : Set V)).IsC3C5Free)
    (hsmall : (46 : ℝ) * G.indepNum ≤ Fintype.card V) :
    (#G.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / 8 +
        ((G.indepNum : ℝ) * Fintype.card V - (G.indepNum : ℝ) ^ 2) / 2 -
        ((#A : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 / 2 := by
  have hab : (#A : ℝ) + #B = Fintype.card V := by exact_mod_cast hbip.card_add_card
  have hisoA := degreeIn_eq_zero_of_mem_csabaHighDegPart hcf hbip hδ hdegA (by linarith)
  have hisoB := degreeIn_eq_zero_of_mem_csabaHighDegPart hcf hbip.symm hδ hdegB (by linarith)
  have hsideA := cutEdgeCount_add_two_mul_induce_le_csabaAuxFunc hcf hc35A hdegA hisoA (by linarith)
  have hsideB := cutEdgeCount_add_two_mul_induce_le_csabaAuxFunc hcf hc35B hdegB hisoB (by linarith)
  rw [csabaAuxFunc_sub_alpha_eq hab] at hsideA
  rw [csabaAuxFunc_sub_alpha_eq (by linarith : (#B : ℝ) + #A = Fintype.card V),
    G.cutEdgeCount_comm B A] at hsideB
  have hsq_symm : ((#B : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 =
      ((#A : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 := by
    rw [show (#B : ℝ) - (Fintype.card V : ℝ) / 2 = -((#A : ℝ) - (Fintype.card V : ℝ) / 2)
      by linarith, neg_sq]
  rw [hsq_symm] at hsideB
  have htot : (#G.edgeFinset : ℝ) =
      (G.cutEdgeCount A B : ℝ) + #(G.induce (A : Set V)).edgeFinset +
        #(G.induce (B : Set V)).edgeFinset := by
    exact_mod_cast (G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip).symm
  linarith

/-- **Step 5 final Ramsey–Turán edge-count bound.** Under the hypotheses of
`Papers.arxiv_2503_00644.card_edgeFinset_le_of_step4_bipartition`, `#G.edgeFinset` is at most
`(Fintype.card V) ^ 2 / 8 + (G.indepNum * Fintype.card V - G.indepNum ^ 2) / 2`. -/
theorem card_edgeFinset_le_turan_bound_of_step4_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hcf : G.CliqueFree 4) (hbip : IsBipartition A B)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hdegA : ∀ v ∈ A, G.degreeIn A v ≤ G.indepNum)
    (hdegB : ∀ u ∈ B, G.degreeIn B u ≤ G.indepNum)
    (hA_lb : (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #A)
    (hB_lb : (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #B)
    (hc35A : (G.induce (A : Set V)).IsC3C5Free) (hc35B : (G.induce (B : Set V)).IsC3C5Free)
    (hsmall : (46 : ℝ) * G.indepNum ≤ Fintype.card V) :
    (#G.edgeFinset : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / 8 +
        ((G.indepNum : ℝ) * Fintype.card V - (G.indepNum : ℝ) ^ 2) / 2 := by
  have h := card_edgeFinset_le_of_step4_bipartition hcf hbip hδ hdegA hdegB hA_lb hB_lb
    hc35A hc35B hsmall
  have hsq : 0 ≤ ((#A : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 / 2 := by positivity
  linarith

end FinalBound

end Papers.arxiv_2503_00644
