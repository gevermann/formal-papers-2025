module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S,
   "Erd\H{o}s Conjecture and AR-Labeling", arXiv:2502.19182 (v1), https://arxiv.org/abs/2502.19182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19182.Bounds
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound

import PaperLib.Combinatorics.Additive.SumDistinctBitmask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Complete Bipartite $AR$-Graphs and $K_{6,6}$ Counterexample

Formalizes and corrects the characterization of complete bipartite $AR$-graphs from Section 3 of
Arun J Manattu and Aparna Lakshmanan S, *Erdős Conjecture and $AR$-Labeling*
(`arXiv:2502.19182v1`, Theorem in Section 3):

* `card_edgeFinset_completeBipartiteGraph`, `degree_completeBipartiteGraph_inl`,
  `degree_completeBipartiteGraph_inr`, `maxDegree_completeBipartiteGraph`: edge count `m * n`,
  part degrees, and maximum degree `max m n` of `completeBipartiteGraph (Fin m) (Fin n)`.
* `isARGraph_completeBipartite_one_one` through `isARGraph_completeBipartite_five_five` and
  `isARGraph_completeBipartite_six_six`: explicit certified $AR$-labelings for all 11 positive
  pairs `(m, n)` with `1 ≤ m ≤ n`.
* `not_isARGraph_completeBipartite_three_five`, `not_isARGraph_completeBipartite_four_six`,
  `not_isARGraph_completeBipartite_five_six`, `not_isARGraph_completeBipartite_seven_seven`, and
  `isARGraph_completeBipartite_iff`: complete sharp characterization showing that for positive
  `m, n`, `completeBipartiteGraph (Fin m) (Fin n)` is an $AR$-graph iff `(min m n, max m n)`
  is one of `(1,1), (1,2), (2,2), (2,3), (2,4), (3,3), (3,4), (4,4), (4,5), (5,5), (6,6)`.

## Formalization Notes

* **$K_{6,6}$ is an $AR$-graph**: the theorem in `AR_Index.tex` (Section 3) claims that only 10
  complete bipartite graphs (`K_{1,1}` through `K_{5,5}` in the list above) are $AR$-graphs, and
  that $K_{6,6}$ is not an $AR$-graph. In fact, `isARGraph_completeBipartite_six_six` exhibits a
  verified `36`-bounded $AR$-labeling of $K_{6,6}$.
* **Proof gap for $K_{7,7}$**: the proof in `AR_Index.tex` (Section 3) asserts that `ES(n) > m n`
  eliminates every `K_{m,n}` (`m ≤ n`) except `K_{3,5}`, `K_{4,6}`, `K_{5,6}`, `K_{6,6}`, and the
  10 listed graphs. However, for `K_{7,7}` one has `m(K_{7,7}) = 49 > 44 = ES(7)`; we rule out
  `K_{7,7}` via pigeonhole on the `7` left vertices requiring labels in `{44, ..., 49}`.
-/

public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section BasicGraphStats

/-- Scoped decidability instance for adjacency in `completeBipartiteGraph α β`. -/
scoped instance instDecidableRelCompleteBipartiteAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- Explicit bijection between `Fin m × Fin n` and the edge set of
`completeBipartiteGraph (Fin m) (Fin n)`. -/
private noncomputable def completeBipartiteEdgeEquiv (m n : ℕ) :
    Fin m × Fin n ≃ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(.inl p.1, .inr p.2), by simp⟩)
    (by
      constructor
      · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hval : s((Sum.inl i₁ : Fin m ⊕ Fin n), Sum.inr j₁) = s(.inl i₂, .inr j₂) :=
          congrArg Subtype.val h
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨hi, hj⟩ | ⟨hi, _⟩
        · exact Prod.ext (Sum.inl.inj hi) (Sum.inr.inj hj)
        · cases hi
      · rintro ⟨⟨a, b⟩, hs⟩
        cases a with
        | inl i =>
          cases b with
          | inl j => exact absurd hs (by simp)
          | inr j => exact ⟨(i, j), rfl⟩
        | inr i =>
          cases b with
          | inl j => exact ⟨(j, i), Subtype.ext Sym2.eq_swap⟩
          | inr j => exact absurd hs (by simp))

/-- Number of edges of `completeBipartiteGraph (Fin m) (Fin n)` is `m * n`. -/
theorem card_edgeFinset_completeBipartiteGraph (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).edgeFinset.card = m * n := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (completeBipartiteEdgeEquiv m n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Degree of a left vertex `Sum.inl i` in `completeBipartiteGraph (Fin m) (Fin n)` is `n`. -/
theorem degree_completeBipartiteGraph_inl {m n : ℕ} (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl i) = n := by
  have hmem : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
    ext v
    cases v <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

/-- Degree of a right vertex `Sum.inr j` in `completeBipartiteGraph (Fin m) (Fin n)` is `m`. -/
theorem degree_completeBipartiteGraph_inr {m n : ℕ} (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr j) = m := by
  have hmem : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl := by
    ext v
    cases v <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- Maximum degree of `completeBipartiteGraph (Fin m) (Fin n)` for positive `m, n` is
`max m n`. -/
theorem maxDegree_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).maxDegree = max m n := by
  apply le_antisymm
  · refine (completeBipartiteGraph (Fin m) (Fin n)).maxDegree_le_of_forall_degree_le
      (max m n) fun v ↦ ?_
    cases v with
    | inl i =>
      rw [degree_completeBipartiteGraph_inl]
      exact le_max_right m n
    | inr j =>
      rw [degree_completeBipartiteGraph_inr]
      exact le_max_left m n
  · refine max_le ?_ ?_
    · have hle := (completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree (.inr ⟨0, hn⟩)
      rwa [degree_completeBipartiteGraph_inr] at hle
    · have hle := (completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree (.inl ⟨0, hm⟩)
      rwa [degree_completeBipartiteGraph_inl] at hle

end BasicGraphStats

section PositiveWitnesses

private def matrixCell {m n : ℕ} (a : Fin m → Fin n → ℕ) :
    Fin m ⊕ Fin n → Fin m ⊕ Fin n → ℕ
  | .inl i, .inr j => a i j
  | .inr j, .inl i => a i j
  | _, _ => 0

private lemma matrixCell_symm {m n : ℕ} (a : Fin m → Fin n → ℕ)
    (x y : Fin m ⊕ Fin n) : matrixCell a x y = matrixCell a y x := by
  cases x <;> cases y <;> rfl

private def matOfList {m n : ℕ} (M : List (List ℕ)) (i : Fin m) (j : Fin n) : ℕ :=
  (M.getD i.1 []).getD j.1 0

private lemma completeBipartite_witness_helper {m n : ℕ}
    (a : Fin m → Fin n → ℕ)
    (hinj : Function.Injective (fun p : Fin m × Fin n ↦ a p.1 p.2))
    (hbnd : ∀ i j, 1 ≤ a i j ∧ a i j ≤ m * n)
    (hrow : ∀ i : Fin m, Nat.checkListSD 1 (List.ofFn (fun j : Fin n ↦ a i j)) = true)
    (hcol : ∀ j : Fin n, Nat.checkListSD 1 (List.ofFn (fun i : Fin m ↦ a i j)) = true) :
    IsARGraph (completeBipartiteGraph (Fin m) (Fin n)) := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let eqv := completeBipartiteEdgeEquiv m n
  let f : G.EdgeLabeling ℕ := fun e ↦ Sym2.lift ⟨matrixCell a, matrixCell_symm a⟩ e.1
  have hf_eqv : ∀ i : Fin m, ∀ j : Fin n, f (eqv (i, j)) = a i j := fun i j ↦ by
    change Sym2.lift ⟨matrixCell a, matrixCell_symm a⟩ s(.inl i, .inr j) = a i j
    rw [Sym2.lift_mk]
    rfl
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    obtain ⟨p₁, rfl⟩ := eqv.surjective e₁
    obtain ⟨p₂, rfl⟩ := eqv.surjective e₂
    rw [hf_eqv, hf_eqv] at heq
    exact congrArg eqv (hinj heq)
  have hf_bnd : ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ G.edgeFinset.card := by
    intro e
    obtain ⟨⟨i, j⟩, rfl⟩ := eqv.surjective e
    rw [hf_eqv, card_edgeFinset_completeBipartiteGraph]
    exact hbnd i j
  refine ⟨f, ⟨hf_inj, fun v ↦ ?_⟩, hf_bnd⟩
  rw [isARVertex_iff_hasDistinctSubsetSums_of_injective hf_inj]
  cases v with
  | inl i =>
    have himg : (incidentEdges G (.inl i)).image (fun e ↦ f e) =
        (List.ofFn (fun j : Fin n ↦ a i j)).toFinset := by
      ext x
      simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_ofFn]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨⟨i', j'⟩, rfl⟩ := eqv.surjective e
        have hii' : i = i' := by
          change (Sum.inl i : Fin m ⊕ Fin n) ∈ s(.inl i', .inr j') at he
          rw [Sym2.mem_iff] at he
          rcases he with hi | hj
          · exact Sum.inl.inj hi
          · cases hj
        subst hii'
        exact ⟨j', (hf_eqv i j').symm⟩
      · rintro ⟨j, rfl⟩
        refine ⟨eqv (i, j), ?_, hf_eqv i j⟩
        change (Sum.inl i : Fin m ⊕ Fin n) ∈ s(.inl i, .inr j)
        exact Sym2.mem_mk_left _ _
    rw [himg]
    exact (Nat.hasDistinctSubsetSums_of_checkListSD (hrow i)).1
  | inr j =>
    have himg : (incidentEdges G (.inr j)).image (fun e ↦ f e) =
        (List.ofFn (fun i : Fin m ↦ a i j)).toFinset := by
      ext x
      simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_ofFn]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨⟨i', j'⟩, rfl⟩ := eqv.surjective e
        have hjj' : j = j' := by
          change (Sum.inr j : Fin m ⊕ Fin n) ∈ s(.inl i', .inr j') at he
          rw [Sym2.mem_iff] at he
          rcases he with hi | hj
          · cases hi
          · exact Sum.inr.inj hj
        subst hjj'
        exact ⟨i', (hf_eqv i' j).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨eqv (i, j), ?_, hf_eqv i j⟩
        change (Sum.inr j : Fin m ⊕ Fin n) ∈ s(.inl i, .inr j)
        exact Sym2.mem_mk_right _ _
    rw [himg]
    exact (Nat.hasDistinctSubsetSums_of_checkListSD (hcol j)).1

/-- $K_{1,1}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_one_one :
    IsARGraph (completeBipartiteGraph (Fin 1) (Fin 1)) :=
  completeBipartite_witness_helper (matOfList [[1]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{1,2}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_one_two :
    IsARGraph (completeBipartiteGraph (Fin 1) (Fin 2)) :=
  completeBipartite_witness_helper (matOfList [[2, 1]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{2,2}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_two_two :
    IsARGraph (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  completeBipartite_witness_helper (matOfList [[3, 4], [2, 1]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{2,3}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_two_three :
    IsARGraph (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  completeBipartite_witness_helper (matOfList [[4, 5, 2], [6, 3, 1]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{2,4}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_two_four :
    IsARGraph (completeBipartiteGraph (Fin 2) (Fin 4)) :=
  completeBipartite_witness_helper (matOfList [[1, 8, 4, 2], [5, 6, 7, 3]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{3,3}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_three_three :
    IsARGraph (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  completeBipartite_witness_helper (matOfList [[8, 2, 1], [6, 3, 4], [5, 9, 7]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{3,4}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_three_four :
    IsARGraph (completeBipartiteGraph (Fin 3) (Fin 4)) :=
  completeBipartite_witness_helper (matOfList [[8, 1, 4, 2], [6, 3, 12, 7], [5, 9, 11, 10]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{4,4}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_four_four :
    IsARGraph (completeBipartiteGraph (Fin 4) (Fin 4)) :=
  completeBipartite_witness_helper
    (matOfList [[5, 10, 11, 8], [2, 14, 4, 3], [15, 12, 6, 7], [9, 1, 16, 13]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{4,5}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_four_five :
    IsARGraph (completeBipartiteGraph (Fin 4) (Fin 5)) :=
  completeBipartite_witness_helper
    (matOfList
      [[20, 19, 18, 15, 11], [17, 9, 4, 2, 1], [16, 12, 8, 6, 3], [14, 13, 7, 10, 5]])
    (by decide) (by decide) (by decide) (by decide)

/-- $K_{5,5}$ is an $AR$-graph. -/
theorem isARGraph_completeBipartite_five_five :
    IsARGraph (completeBipartiteGraph (Fin 5) (Fin 5)) :=
  completeBipartite_witness_helper
    (matOfList
      [[8, 18, 16, 5, 17], [13, 22, 25, 19, 21], [20, 12, 10, 6, 11], [4, 2, 24, 9, 1],
       [14, 15, 3, 7, 23]])
    (by decide) (by decide) (by decide) (by decide)

/-- Counterexample to the complete bipartite $AR$-graph exclusion claim for $K_{6,6}$:
`completeBipartiteGraph (Fin 6) (Fin 6)` IS an $AR$-graph, certified by an explicit `6 × 6`
labeling matrix in `{1, ..., 36}`. -/
theorem isARGraph_completeBipartite_six_six :
    IsARGraph (completeBipartiteGraph (Fin 6) (Fin 6)) :=
  completeBipartite_witness_helper
    (matOfList
      [[34, 14, 9, 28, 10, 22], [1, 7, 18, 36, 5, 27], [17, 25, 23, 4, 33, 30],
       [15, 19, 29, 6, 24, 12], [13, 31, 35, 11, 21, 26], [8, 3, 16, 20, 32, 2]])
    (by decide) (by decide) (by decide) (by decide)

end PositiveWitnesses

section NegativeObstructions

private lemma not_isARGraph_completeBipartite_of_lt_esSeq {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) (hlt : m * n < Nat.esSeq n) :
    ¬ IsARGraph (completeBipartiteGraph (Fin m) (Fin n)) := by
  refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_
  rw [card_edgeFinset_completeBipartiteGraph, maxDegree_completeBipartiteGraph hm hn,
    max_eq_right hmn]
  exact hlt

private lemma not_isARGraph_completeBipartite_star_left {n : ℕ} (hn : 2 < n) :
    ¬ IsARGraph (completeBipartiteGraph (Fin 1) (Fin n)) := by
  let e1 : Fin 1 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Fin.ext (by omega), fun ⟨⟩ ↦ rfl⟩
  let φ : completeBipartiteGraph (Fin 1) (Fin n) ≃g completeBipartiteGraph Unit (Fin n) :=
    completeBipartiteGraphCongr e1 (Equiv.refl (Fin n))
  rw [Iso.isARGraph_iff φ]
  exact not_isARGraph_completeBipartite_star hn

private lemma exists_left_partition_of_isARGraph_completeBipartite {m n : ℕ}
    (hAR : IsARGraph (completeBipartiteGraph (Fin m) (Fin n))) :
    ∃ A : Fin m → Finset ℕ,
      (∀ i : Fin m, A i ⊆ Finset.Icc 1 (m * n) ∧ (A i).card = n ∧
        (A i).HasDistinctSubsetSums) ∧
      (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧
      Finset.univ.biUnion A = Finset.Icc 1 (m * n) := by
  classical
  obtain ⟨f, hf, hbound⟩ := hAR
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let A : Fin m → Finset ℕ := fun i ↦ (incidentEdges G (.inl i)).image (fun e ↦ f e)
  have hdisj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.1 hx₂
    have he_eq : e₁ = e₂ := hf.1 heq.symm
    subst he_eq
    have hi₁ : (Sum.inl i₁ : Fin m ⊕ Fin n) ∈ e₁.1 := mem_incidentEdges.1 he₁
    have hi₂ : (Sum.inl i₂ : Fin m ⊕ Fin n) ∈ e₁.1 := mem_incidentEdges.1 he₂
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (completeBipartiteEdgeEquiv m n).surjective e₁
    change (Sum.inl i₁ : Fin m ⊕ Fin n) ∈ s(.inl p₁, .inr p₂) at hi₁
    change (Sum.inl i₂ : Fin m ⊕ Fin n) ∈ s(.inl p₁, .inr p₂) at hi₂
    rw [Sym2.mem_iff] at hi₁ hi₂
    rcases hi₁ with h1 | h1
    · rcases hi₂ with h2 | h2
      · exact hne (Sum.inl.inj (h1.trans h2.symm))
      · cases h2
    · cases h1
  have hspec : ∀ i : Fin m,
      A i ⊆ Finset.Icc 1 (m * n) ∧ (A i).card = n ∧ (A i).HasDistinctSubsetSums := by
    intro i
    refine ⟨?_, ?_, (hf.2 (.inl i)).hasDistinctSubsetSums_image⟩
    · intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
      have hb := hbound e
      rw [card_edgeFinset_completeBipartiteGraph] at hb
      exact Finset.mem_Icc.2 hb
    · rw [Finset.card_image_of_injOn hf.1.injOn, card_incidentEdges_eq_degree,
        degree_completeBipartiteGraph_inl]
  have hbi : Finset.univ.biUnion A = Finset.Icc 1 (m * n) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [Finset.biUnion_subset_iff_forall_subset]
      intro i _
      exact (hspec i).1
    · rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj i₁ i₂ hne)]
      have hsum : ∑ i : Fin m, (A i).card = m * n := by
        simp_rw [fun i ↦ (hspec i).2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      rw [hsum, Nat.card_Icc]
      omega
  exact ⟨A, hspec, hdisj, hbi⟩

private lemma sum_card_filter_eq_of_partition {m n : ℕ} {A : Fin m → Finset ℕ}
    (hdisj : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂))
    (hbi : Finset.univ.biUnion A = Finset.Icc 1 (m * n))
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ i : Fin m, ((A i).filter p).card = ((Finset.Icc 1 (m * n)).filter p).card := by
  rw [← hbi, Finset.filter_biUnion, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  exact (hdisj i₁ i₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- $K_{3,5}$ is not an $AR$-graph. -/
theorem not_isARGraph_completeBipartite_three_five :
    ¬ IsARGraph (completeBipartiteGraph (Fin 3) (Fin 5)) := by
  intro hAR
  obtain ⟨A, hspec, hdisj, hbi⟩ := exists_left_partition_of_isARGraph_completeBipartite hAR
  have hsum := sum_card_filter_eq_of_partition hdisj hbi (· ≤ 5)
  have hle : ∑ i : Fin 3, ((A i).filter (· ≤ 5)).card ≤ 3 := by
    calc ∑ i : Fin 3, ((A i).filter (· ≤ 5)).card
      _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ ↦
          Nat.card_filter_le_five_of_hasDistinctSubsetSums_Icc_fifteen
            (hspec i).1 (hspec i).2.1 (hspec i).2.2
      _ = 3 := by simp
  have hge : 5 ≤ ((Finset.Icc 1 (3 * 5)).filter (· ≤ 5)).card := by
    have hsub : Finset.Icc 1 5 ⊆ (Finset.Icc 1 (3 * 5)).filter (· ≤ 5) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx.1, by omega⟩, hx.2⟩
    have hcard := Finset.card_le_card hsub
    simpa using hcard
  omega

/-- $K_{4,6}$ is not an $AR$-graph. -/
theorem not_isARGraph_completeBipartite_four_six :
    ¬ IsARGraph (completeBipartiteGraph (Fin 4) (Fin 6)) := by
  intro hAR
  obtain ⟨A, hspec, hdisj, hbi⟩ := exists_left_partition_of_isARGraph_completeBipartite hAR
  have hmem24 : ∀ i : Fin 4, 24 ∈ A i := fun i ↦ by
    by_contra h24
    have hsub23 : A i ⊆ Finset.Icc 1 23 := fun x hx ↦ by
      have hxI := Finset.mem_Icc.1 ((hspec i).1 hx)
      have hne : x ≠ 24 := fun he ↦ h24 (he ▸ hx)
      exact Finset.mem_Icc.2 ⟨hxI.1, by omega⟩
    have hle := Nat.esSeq_le_of_subset_Icc hsub23 (hspec i).2.1 (hspec i).2.2
    rw [Nat.esSeq_six] at hle
    omega
  have hdisj01 := hdisj 0 1 (by decide)
  exact Finset.disjoint_left.1 hdisj01 (hmem24 0) (hmem24 1)

/-- $K_{5,6}$ is not an $AR$-graph. -/
theorem not_isARGraph_completeBipartite_five_six :
    ¬ IsARGraph (completeBipartiteGraph (Fin 5) (Fin 6)) := by
  intro hAR
  obtain ⟨A, hspec, hdisj, hbi⟩ := exists_left_partition_of_isARGraph_completeBipartite hAR
  have hlow := sum_card_filter_eq_of_partition hdisj hbi (· ≤ 9)
  have hhi := sum_card_filter_eq_of_partition hdisj hbi (24 ≤ ·)
  have hsum_le : ∑ i : Fin 5, ((A i).filter (· ≤ 9)).card ≤
      ∑ i : Fin 5, ((A i).filter (24 ≤ ·)).card :=
    Finset.sum_le_sum fun i _ ↦
      Nat.card_filter_le_nine_le_ge_twentyfour_of_hasDistinctSubsetSums_Icc_thirty
        (hspec i).1 (hspec i).2.1 (hspec i).2.2
  have hlow_ge : 9 ≤ ((Finset.Icc 1 (5 * 6)).filter (· ≤ 9)).card := by
    have hsub : Finset.Icc 1 9 ⊆ (Finset.Icc 1 (5 * 6)).filter (· ≤ 9) := fun x hx ↦ by
      rw [Finset.mem_Icc] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hx.1, by omega⟩, hx.2⟩
    have hcard := Finset.card_le_card hsub
    simpa using hcard
  have hhi_le : ((Finset.Icc 1 (5 * 6)).filter (24 ≤ ·)).card ≤ 7 := by
    have hsub : (Finset.Icc 1 (5 * 6)).filter (24 ≤ ·) ⊆ Finset.Icc 24 30 := fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      rw [Finset.mem_Icc] at hx1
      exact Finset.mem_Icc.2 ⟨hx2, by omega⟩
    have hcard := Finset.card_le_card hsub
    simpa using hcard
  omega

/-- $K_{7,7}$ is not an $AR$-graph: all `7` left vertices require an incident edge label
`≥ ES(7) = 44`, whereas at most `6` edge labels lie in `{44, ..., 49}`. -/
theorem not_isARGraph_completeBipartite_seven_seven :
    ¬ IsARGraph (completeBipartiteGraph (Fin 7) (Fin 7)) := by
  intro hAR
  obtain ⟨A, hspec, hdisj, hbi⟩ := exists_left_partition_of_isARGraph_completeBipartite hAR
  have hge44 : ∀ i : Fin 7, 1 ≤ ((A i).filter (44 ≤ ·)).card := fun i ↦ by
    refine Finset.card_pos.2 ?_
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hmt
    have hsub43 : A i ⊆ Finset.Icc 1 43 := fun x hx ↦ by
      have hxI := Finset.mem_Icc.1 ((hspec i).1 hx)
      have hxlt : ¬ 44 ≤ x := hmt hx
      exact Finset.mem_Icc.2 ⟨hxI.1, by omega⟩
    have hle := Nat.esSeq_le_of_subset_Icc hsub43 (hspec i).2.1 (hspec i).2.2
    rw [Nat.esSeq_seven] at hle
    omega
  have hsum := sum_card_filter_eq_of_partition hdisj hbi (44 ≤ ·)
  have hsum_ge : 7 ≤ ∑ i : Fin 7, ((A i).filter (44 ≤ ·)).card := by
    calc 7 = ∑ _i : Fin 7, 1 := by simp
      _ ≤ ∑ i : Fin 7, ((A i).filter (44 ≤ ·)).card :=
        Finset.sum_le_sum fun i _ ↦ hge44 i
  have hhi_le : ((Finset.Icc 1 (7 * 7)).filter (44 ≤ ·)).card ≤ 6 := by
    have hsub : (Finset.Icc 1 (7 * 7)).filter (44 ≤ ·) ⊆ Finset.Icc 44 49 := fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      rw [Finset.mem_Icc] at hx1
      exact Finset.mem_Icc.2 ⟨hx2, by omega⟩
    have hcard := Finset.card_le_card hsub
    simpa using hcard
  omega

/-- Proof-discrepancy witness for $K_{7,7}$: `ES(7) = 44 < 49 = m(K_{7,7})`, so the inequality
`ES(n) > m * n` does not hold at `(m, n) = (7, 7)`. -/
theorem esSeq_seven_lt_card_edgeFinset_seven_seven :
    Nat.esSeq (completeBipartiteGraph (Fin 7) (Fin 7)).maxDegree <
      (completeBipartiteGraph (Fin 7) (Fin 7)).edgeFinset.card := by
  rw [maxDegree_completeBipartiteGraph (by decide) (by decide), max_self, Nat.esSeq_seven,
    card_edgeFinset_completeBipartiteGraph]
  decide

private lemma esSeq_eight_gt_48 : 48 < Nat.esSeq 8 := by
  by_contra hle
  have h8 : Nat.esSeq 8 ≤ 48 := by omega
  have hem := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 8
  have hmono : Nat.topSqSum (Nat.esSeq 8) 8 ≤ Nat.topSqSum 48 8 :=
    Nat.topSqSum_mono_left h8
  have hval : 3 * Nat.topSqSum 48 8 < 4 ^ 8 - 1 := by decide
  omega

private lemma check_es8_gt_64 : Nat.dfsPrim 21845 8 64 1 0 = false := by decide

private lemma esSeq_eight_gt_64 : 64 < Nat.esSeq 8 :=
  Nat.lt_esSeq_of_not_exists
    (Nat.not_exists_hasDistinctSubsetSums_of_dfsPrim_false check_es8_gt_64 (by decide))

private lemma esSeq_nine_gt_81 : 81 < Nat.esSeq 9 := by
  by_contra hle
  have h9 : Nat.esSeq 9 ≤ 81 := by omega
  have hem := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 9
  have hmono : Nat.topSqSum (Nat.esSeq 9) 9 ≤ Nat.topSqSum 81 9 :=
    Nat.topSqSum_mono_left h9
  have hval : 3 * Nat.topSqSum 81 9 < 4 ^ 9 - 1 := by decide
  omega

private lemma cube_lt_two_pow_sub_one {n : ℕ} (hn : 10 ≤ n) : n ^ 3 < 2 ^ n - 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 10 with hk | hk
    · have hk9 : k = 9 := by omega
      subst hk9
      decide
    · have ihk := ih hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hcube : (10 + d + 1) ^ 3 < 2 * (10 + d) ^ 3 := by
        have hcalc : 2 * (10 + d) ^ 3 =
            (10 + d + 1) ^ 3 + (669 + 237 * d + 27 * d ^ 2 + d ^ 3) := by ring
        omega
      have hpow : 2 ^ (10 + d + 1) = 2 * 2 ^ (10 + d) := by rw [pow_succ, mul_comm]
      have h1 : 1 ≤ 2 ^ (10 + d) := Nat.one_le_two_pow
      omega

private lemma sq_lt_esSeq_of_ten_le {n : ℕ} (hn : 10 ≤ n) : n ^ 2 < Nat.esSeq n := by
  have h1 : n * n ^ 2 < 2 ^ n - 1 := by
    calc n * n ^ 2 = n ^ 3 := by ring
      _ < 2 ^ n - 1 := cube_lt_two_pow_sub_one hn
  have h2 : 2 ^ n - 1 ≤ n * Nat.esSeq n := Nat.two_pow_sub_one_le_mul_esSeq n
  have hmul : n * n ^ 2 < n * Nat.esSeq n := h1.trans_le h2
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma not_isARGraph_completeBipartite_of_le {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n)
    (hnot : (m, n) ∉ ({(1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4),
      (4, 4), (4, 5), (5, 5), (6, 6)} : Finset (ℕ × ℕ))) :
    ¬ IsARGraph (completeBipartiteGraph (Fin m) (Fin n)) := by
  by_cases hn10 : 10 ≤ n
  · refine not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn ?_
    calc m * n ≤ n * n := Nat.mul_le_mul_right n hmn
      _ = n ^ 2 := by ring
      _ < Nat.esSeq n := sq_lt_esSeq_of_ten_le hn10
  · interval_cases n
    · interval_cases m
      exact False.elim (hnot (by simp))
    · interval_cases m <;> exact False.elim (hnot (by simp))
    · interval_cases m
      · exact not_isARGraph_completeBipartite_star_left (by decide)
      · exact False.elim (hnot (by simp))
      · exact False.elim (hnot (by simp))
    · interval_cases m
      · exact not_isARGraph_completeBipartite_star_left (by decide)
      · exact False.elim (hnot (by simp))
      · exact False.elim (hnot (by simp))
      · exact False.elim (hnot (by simp))
    · interval_cases m
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_five])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_five])
      · exact not_isARGraph_completeBipartite_three_five
      · exact False.elim (hnot (by simp))
      · exact False.elim (hnot (by simp))
    · interval_cases m
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_six])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_six])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_six])
      · exact not_isARGraph_completeBipartite_four_six
      · exact not_isARGraph_completeBipartite_five_six
      · exact False.elim (hnot (by simp))
    · interval_cases m
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn (by simp [Nat.esSeq_seven])
      · exact not_isARGraph_completeBipartite_seven_seven
    · refine not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn ?_
      by_cases hm6 : m ≤ 6
      · have h48 := esSeq_eight_gt_48
        omega
      · have h64 := esSeq_eight_gt_64
        omega
    · refine not_isARGraph_completeBipartite_of_lt_esSeq hm hn hmn ?_
      have h9 := esSeq_nine_gt_81
      omega

end NegativeObstructions

section MainCharacterization

/-- Sharp characterization of all complete bipartite $AR$-graphs (including $K_{6,6}$): for
`1 ≤ m` and `1 ≤ n`, `completeBipartiteGraph (Fin m) (Fin n)` is an $AR$-graph iff
`(min m n, max m n)` belongs to
`{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3), (3,4), (4,4), (4,5), (5,5), (6,6)}`. -/
theorem isARGraph_completeBipartite_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsARGraph (completeBipartiteGraph (Fin m) (Fin n)) ↔
      (min m n, max m n) ∈
        ({(1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5),
          (6, 6)} : Finset (ℕ × ℕ)) := by
  suffices hle : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≤ b →
      (IsARGraph (completeBipartiteGraph (Fin a) (Fin b)) ↔
        (a, b) ∈ ({(1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4), (4, 5),
          (5, 5), (6, 6)} : Finset (ℕ × ℕ))) by
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn, max_eq_right hmn]
      exact hle hm hn hmn
    · rw [min_eq_right hnm, max_eq_left hnm,
        Iso.isARGraph_iff (completeBipartiteGraphSwapIso (Fin m) (Fin n))]
      exact hle hn hm hnm
  intro a b ha hb hab
  constructor
  · intro hAR
    by_contra hnot
    exact not_isARGraph_completeBipartite_of_le ha hb hab hnot hAR
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact isARGraph_completeBipartite_one_one
    · exact isARGraph_completeBipartite_one_two
    · exact isARGraph_completeBipartite_two_two
    · exact isARGraph_completeBipartite_two_three
    · exact isARGraph_completeBipartite_two_four
    · exact isARGraph_completeBipartite_three_three
    · exact isARGraph_completeBipartite_three_four
    · exact isARGraph_completeBipartite_four_four
    · exact isARGraph_completeBipartite_four_five
    · exact isARGraph_completeBipartite_five_five
    · exact isARGraph_completeBipartite_six_six

end MainCharacterization

end Papers.arxiv_2502_19182
