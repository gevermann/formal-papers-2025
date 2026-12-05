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

public import PaperLib.Combinatorics.SimpleGraph.KChordal
public import Papers.arxiv_2501_10918.PackingAlgorithm

/-!
# Main Theorems of Cornuéjols–Liu–Ravi (`arXiv:2501.10918`)

This module brings together the headline theorems, conjectures, and structural reductions of
Gérard Cornuéjols, Siyue Liu, and R. Ravi, *"Packing Dijoins in Weighted Chordal Digraphs"*
(`arXiv:2501.10918`, published in *Journal of Graph Theory* as *"A Min–Max Relation on Dicuts
and Dijoins in Weighted Chordal Digraphs"*):

- **Conjecture 1 (`conj:E-G`, `edmondsGilesConjecture_iff`) & Woodall's Conjecture
  (`woodallConjecture_iff`)**: canonical Layer 3 `Prop` formulations from
  `PaperLib.Combinatorics.Digraph.Dicut`.
- **Lemma 2 (`lemma:simplicial`, `exists_isSimplicial_of_isChordal`,
  `isChordal_deleteVertex_of_isChordal`)**: Dirac's simplicial vertex theorem and hereditary
  chordality under vertex deletion.
- **Theorem 1 (`thm:main`, `edmondsGilesProperty_of_isChordal`, `woodallProperty_of_isChordal`)**:
  for every finite weighted digraph `(D, w)` whose underlying undirected graph
  `D.toSimpleGraphInclusive` is chordal, the minimum weight of a dicut equals the maximum size of
  a packing of dijoins (proved via SCC condensation and `packingDijoins`).
- **Section 4 reductions (`transitiveClosure`, `hasEdmondsGilesProperty_transitiveClosure_iff`,
  `isKChordal_five_iff_four_of_isTransitive_isAcyclic`, `fiveChordalEdmondsGilesConjecture_iff`)**:
  invariance of dicuts and the Edmonds–Giles property under zero-weight transitive closure,
  equivalence of `5`-chordality and `4`-chordality on transitively closed acyclic digraphs, and the
  `5`-chordal Edmonds–Giles conjecture.
- **Joint intended-domain non-vacuity witness (`chordalDigraph_nonvacuity_witness`)**: explicit
  `Fin 3` chordal weighted acyclic digraph verifying non-vacuity of all hypotheses and bounds.

## Source correspondence

- `main.tex`:
  - Conjecture 1 (`conj:E-G`): `edmondsGilesConjecture_iff`, `woodallConjecture_iff`.
  - Theorem 1 (`thm:main`): `edmondsGilesProperty_of_isAcyclic_of_isChordal`,
    `edmondsGilesProperty_of_isChordal`, `woodallProperty_of_isChordal`.
  - Lemma 2 (`lemma:simplicial`): `exists_isSimplicial_of_isChordal`,
    `isChordal_deleteVertex_of_isChordal`.
  - Section 4 (`Conclusion and discussion`): `transitiveClosure`, `transitiveClosureWeight`,
    `isDicutOf_transitiveClosure_iff`, `dicutWeight_transitiveClosure_eq`,
    `minDicutWeight_transitiveClosure_eq`, `hasEdmondsGilesProperty_transitiveClosure_iff`,
    `isKChordal_five_iff_four_of_isTransitive_isAcyclic`, `fiveChordalEdmondsGilesConjecture_iff`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

/-! ### 1. Conjecture 1 (`conj:E-G`) and Lemma 2 (`lemma:simplicial`) -/

section ConjecturesAndDirac

/-- **Conjecture 1 (`arXiv:2501.10918`, `conj:E-G`, Edmonds–Giles Conjecture)**: unfolding of the
canonical Layer 3 predicate `Digraph.EdmondsGilesConjecture`. -/
theorem edmondsGilesConjecture_iff :
    Digraph.EdmondsGilesConjecture ↔
      ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
        D.HasEdmondsGilesProperty w :=
  .rfl

/-- **Woodall's Conjecture (`woodall1978menger`)**: unweighted (`w ≡ 1`) specialization of the
Edmonds–Giles min-max relation, unfolded from `Digraph.WoodallConjecture`. -/
theorem woodallConjecture_iff :
    Digraph.WoodallConjecture ↔
      ∀ {V : Type} [Fintype V] (D : Digraph V),
        D.HasEdmondsGilesProperty (fun _ ↦ 1) :=
  .rfl

/-- **Lemma 2, part 1 (`arXiv:2501.10918`, `lemma:simplicial`, Dirac 1961)**: every finite
nonempty chordal simple graph contains a simplicial vertex. -/
theorem exists_isSimplicial_of_isChordal {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ v : V, G.IsSimplicial v :=
  hG.exists_isSimplicial

/-- **Lemma 2, part 2 (`arXiv:2501.10918`, `lemma:simplicial`, Dirac 1961)**: deleting a vertex
from a chordal simple graph leaves a chordal simple graph. -/
theorem isChordal_deleteVertex_of_isChordal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) (v : V) :
    (G.induce {x : V | x ≠ v}).IsChordal :=
  hG.induce {x : V | x ≠ v}

end ConjecturesAndDirac

/-! ### 2. Theorem 1 (`thm:main`): Edmonds–Giles Property for Chordal Digraphs -/

section MainTheorem

/-- **Theorem 1 (`arXiv:2501.10918`, `thm:main`, acyclic case)**: every finite weighted acyclic
digraph whose underlying undirected graph is chordal satisfies `Digraph.HasEdmondsGilesProperty`. -/
theorem edmondsGilesProperty_of_isAcyclic_of_isChordal {V : Type*} [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    (hchord : D.toSimpleGraphInclusive.IsChordal) :
    D.HasEdmondsGilesProperty w := by
  classical
  rw [Digraph.hasEdmondsGilesProperty_iff]
  intro k hk
  exact (packingDijoins_isCompactDijoinPacking D w hacyc hchord hk).exists_isDijoinPacking

/-- **Theorem 1 (`arXiv:2501.10918`, `thm:main`)**: for every finite weighted digraph `(D, w)`
whose underlying undirected graph `D.toSimpleGraphInclusive` is chordal, the minimum weight of a
dicut equals the maximum size of a packing of dijoins (`D.HasEdmondsGilesProperty w`). -/
theorem edmondsGilesProperty_of_isChordal {V : Type*} [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) (hchord : D.toSimpleGraphInclusive.IsChordal) :
    D.HasEdmondsGilesProperty w :=
  (D.condensation_hasEdmondsGilesProperty_iff w).mpr
    (@edmondsGilesProperty_of_isAcyclic_of_isChordal _ (Fintype.ofFinite D.SCC)
      D.condensation (D.condensationWeight w)
      (Digraph.isAcyclic_condensation D)
      (PaperLib.Digraph.isChordal_condensation_of_isChordal hchord))

/-- Unweighted (`Woodall`) corollary of **Theorem 1 (`thm:main`)**: every finite chordal digraph
packs `τ` pairwise arc-disjoint dijoins where `τ` is the minimum cardinality of a dicut. -/
theorem woodallProperty_of_isChordal {V : Type*} [Fintype V]
    (D : Digraph V) (hchord : D.toSimpleGraphInclusive.IsChordal) :
    D.HasEdmondsGilesProperty (fun _ ↦ 1) :=
  edmondsGilesProperty_of_isChordal D (fun _ ↦ 1) hchord

end MainTheorem

/-! ### 3. Section 4: Transitive Closure Invariance and `5`-Chordal Reduction -/

section SectionFour

variable {V : Type*}

/-- Transitive closure `D⁺` of a digraph `D`, adding an arc `u → v` whenever there is a nonempty
directed walk from `u` to `v` in `D`. -/
def transitiveClosure (D : Digraph V) : Digraph V where
  Adj u v := Relation.TransGen D.Adj u v

@[simp] theorem transitiveClosure_adj (D : Digraph V) (u v : V) :
    (transitiveClosure D).Adj u v ↔ Relation.TransGen D.Adj u v :=
  .rfl

theorem le_transitiveClosure (D : Digraph V) : D ≤ transitiveClosure D :=
  fun _ _ h ↦ .single h

theorem isTransitive_transitiveClosure (D : Digraph V) :
    (transitiveClosure D).IsTransitive :=
  fun _ _ _ h1 h2 ↦ h1.trans h2

/-- Zero-weight extension of `w : V × V → ℕ` to `transitiveClosure D`, assigning weight `0` to
newly added transitive arcs `(u, v) ∉ A(D)`. -/
noncomputable def transitiveClosureWeight (D : Digraph V) (w : V × V → ℕ)
    (e : V × V) : ℕ := by
  classical exact if D.Adj e.1 e.2 then w e else 0

/-- **Section 4 (`arXiv:2501.10918`)**: taking the transitive closure preserves the family of
dicuts (`(transitiveClosure D).IsDicutOf U ↔ D.IsDicutOf U`). -/
theorem isDicutOf_transitiveClosure_iff (D : Digraph V) (U : Set V) :
    (transitiveClosure D).IsDicutOf U ↔ D.IsDicutOf U := by
  refine ⟨fun h ↦ h.anti (le_transitiveClosure D), fun h ↦ ?_⟩
  have hmem : ∀ {u v : V}, v ∈ U → Relation.ReflTransGen D.Adj u v → u ∈ U :=
    fun hv huv ↦ h.mem_of_reflTransGen hv huv
  rw [Digraph.isDicutOf_iff_forall_not_adj] at h ⊢
  refine ⟨h.1, h.2.1, fun u v hu hv huv ↦ ?_⟩
  exact hu (hmem hv huv.to_reflTransGen)

/-- **Section 4 (`arXiv:2501.10918`)**: setting weight `0` on newly added transitive arcs
preserves the weight of every cut shore `U`. -/
theorem dicutWeight_transitiveClosure_eq [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (U : Set V) :
    (transitiveClosure D).dicutWeight (transitiveClosureWeight D w) U = D.dicutWeight w U := by
  classical
  rw [Digraph.dicutWeight_eq_sum_outArcSet, Digraph.dicutWeight_eq_sum_outArcSet]
  have hsub : (Finset.univ.filter fun e : V × V ↦ e ∈ D.outArcSet U) ⊆
      Finset.univ.filter fun e : V × V ↦ e ∈ (transitiveClosure D).outArcSet U := by
    intro e he
    obtain ⟨hadj, hu, hv⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hadj, hu, hv⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hadj : D.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.1
    unfold transitiveClosureWeight
    exact ite_eq_left_iff.mpr fun h ↦ (h hadj).elim
  · intro e he_tc hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outArcSet_iff,
      not_and] at hnot
    unfold transitiveClosureWeight
    split_ifs with hadj
    · have hmem := (Finset.mem_filter.mp he_tc).2
      exact (hnot hadj hmem.2.1 hmem.2.2).elim
    · rfl

/-- **Section 4 (`arXiv:2501.10918`)**: zero-weight transitive closure preserves the minimum dicut
weight `minDicutWeight`. -/
theorem minDicutWeight_transitiveClosure_eq [Fintype V] (D : Digraph V) (w : V × V → ℕ) :
    (transitiveClosure D).minDicutWeight (transitiveClosureWeight D w) = D.minDicutWeight w := by
  apply le_antisymm
  · rw [Digraph.le_minDicutWeight_iff]
    intro U hU
    have hU' : (transitiveClosure D).IsDicutOf U := (isDicutOf_transitiveClosure_iff D U).mpr hU
    have hle := Digraph.minDicutWeight_le_dicutWeight (w := transitiveClosureWeight D w) hU'
    rwa [dicutWeight_transitiveClosure_eq] at hle
  · rw [Digraph.le_minDicutWeight_iff]
    intro U hU
    have hU' : D.IsDicutOf U := (isDicutOf_transitiveClosure_iff D U).mp hU
    have hle := Digraph.minDicutWeight_le_dicutWeight (w := w) hU'
    rwa [← dicutWeight_transitiveClosure_eq] at hle

/-- **Section 4 (`arXiv:2501.10918`)**: `(D, w)` satisfies the Edmonds–Giles property if and only
if its zero-weight transitive closure `(transitiveClosure D, transitiveClosureWeight D w)` does. -/
theorem hasEdmondsGilesProperty_transitiveClosure_iff [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) :
    (transitiveClosure D).HasEdmondsGilesProperty (transitiveClosureWeight D w) ↔
      D.HasEdmondsGilesProperty w := by
  classical
  rw [Digraph.hasEdmondsGilesProperty_iff, Digraph.hasEdmondsGilesProperty_iff,
    minDicutWeight_transitiveClosure_eq]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨J', hJ'⟩ := h k hk
    have hadj_of_mem : ∀ (i : Fin k) {e : V × V}, e ∈ J' i → D.Adj e.1 e.2 := by
      intro i e heJ'
      by_contra hnot
      have he_tc : e ∈ (transitiveClosure D).arcSet := (hJ'.1 i).1 heJ'
      have hcap := hJ'.2 e he_tc
      unfold transitiveClosureWeight at hcap
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hcap
      have hpos : 0 < ({j : Fin k | e ∈ J' j}).ncard := by
        rw [Set.ncard_pos]
        exact ⟨i, heJ'⟩
      omega
    refine ⟨J', fun i ↦ ⟨fun e he ↦ hadj_of_mem i he, fun U hU ↦ ?_⟩, fun e he ↦ ?_⟩
    · obtain ⟨e, heJ', heOut⟩ := (hJ'.1 i).2 ((isDicutOf_transitiveClosure_iff D U).mpr hU)
      exact ⟨e, heJ', hadj_of_mem i heJ', heOut.2.1, heOut.2.2⟩
    · have hcap := hJ'.2 e (.single he)
      unfold transitiveClosureWeight at hcap
      rw [ite_eq_left_iff.mpr fun h ↦ (h (show D.Adj e.1 e.2 from he)).elim] at hcap
      exact hcap
  · obtain ⟨J, hJ⟩ := h k hk
    refine ⟨J, fun i ↦ ⟨fun e he ↦ .single ((hJ.1 i).1 he), fun U hU ↦ ?_⟩, fun e _ ↦ ?_⟩
    · obtain ⟨e, heJ, heOut⟩ := (hJ.1 i).2 ((isDicutOf_transitiveClosure_iff D U).mp hU)
      exact ⟨e, heJ, .single heOut.1, heOut.2.1, heOut.2.2⟩
    · unfold transitiveClosureWeight
      split_ifs with hadj
      · exact hJ.2 e hadj
      · have hempty : {i : Fin k | e ∈ J i} = ∅ := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun heJ ↦ hadj ((hJ.1 i).1 heJ)
        simp [hempty]

/-- Every acyclic digraph is oriented (`D.Adj u v → ¬ D.Adj v u`). -/
theorem IsAcyclic.isOriented {D : Digraph V} (hacyc : D.IsAcyclic) : D.IsOriented :=
  fun _ _ huv hvu ↦ hacyc _ (.tail (.single huv) hvu)

abbrev _root_.SimpleGraph.IsKChordal {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsKChordal G k

abbrev _root_.Digraph.FiveChordalEdmondsGilesConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
    PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5 → D.HasEdmondsGilesProperty w

/-- **Section 4 (`arXiv:2501.10918`)**: on a transitively closed acyclic digraph `D`,
`5`-chordality of the underlying undirected graph is equivalent to `4`-chordality. -/
theorem isKChordal_five_iff_four_of_isTransitive_isAcyclic {D : Digraph V}
    (htrans : D.IsTransitive) (hacyc : D.IsAcyclic) :
    D.toSimpleGraphInclusive.IsKChordal 5 ↔ D.toSimpleGraphInclusive.IsKChordal 4 :=
  PaperLib.Digraph.IsTransitive.isKChordal_five_iff_four htrans hacyc.isOriented

/-- **Section 4 Conjecture (`arXiv:2501.10918`)**: unfolding of
`Digraph.FiveChordalEdmondsGilesConjecture`. -/
theorem fiveChordalEdmondsGilesConjecture_iff :
    Digraph.FiveChordalEdmondsGilesConjecture ↔
      ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ),
        D.toSimpleGraphInclusive.IsKChordal 5 → D.HasEdmondsGilesProperty w :=
  .rfl

end SectionFour

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete joint non-vacuity witness on the `3`-vertex directed path `0 → 1 → 2` with weights
`w (0, 1) = 2`, `w (1, 2) = 3`: `D` is acyclic, its underlying graph is chordal and connected,
`minDicutWeight = 2`, `HasEdmondsGilesProperty` holds, and `packingDijoins` constructs a valid
compact packing of `2` dijoins with support `≤ m - n + 2`. -/
theorem chordalDigraph_nonvacuity_witness :
    let D := Digraph.finThreeDicutDigraph
    let w := Digraph.finThreeDicutWeight
    ∃ (hacyc : D.IsAcyclic) (hchord : D.toSimpleGraphInclusive.IsChordal),
      D.toSimpleGraphInclusive.Connected ∧
      D.minDicutWeight w = 2 ∧
      D.HasEdmondsGilesProperty w ∧
      let res := packingDijoins D w hacyc hchord 2
      D.IsCompactDijoinPacking w 2 res.1 res.2 ∧
      res.1.card + Fintype.card (Fin 3) ≤ (arcFinset D).card + 2 := by
  obtain ⟨hacyc, _, hmin, hEG⟩ := Digraph.finThreeDicutWitness
  have hchord : Digraph.finThreeDicutDigraph.toSimpleGraphInclusive.IsChordal := by
    intro u c hc hlen _
    have hcard_le := hc.support_nodup.length_le_card
    have htail_len : c.support.tail.length = c.support.length - 1 := List.length_tail
    have hsupp_len : c.support.length = c.length + 1 := c.length_support
    have hfin3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  have hconn : Digraph.finThreeDicutDigraph.toSimpleGraphInclusive.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have h01 : Digraph.finThreeDicutDigraph.toSimpleGraphInclusive.Adj 0 1 := by
      simp [Digraph.toSimpleGraphInclusive]
    have h12 : Digraph.finThreeDicutDigraph.toSimpleGraphInclusive.Adj 1 2 := by
      simp [Digraph.toSimpleGraphInclusive]
    fin_cases x <;> fin_cases y
    · exact ⟨.nil⟩
    · exact ⟨.cons h01 .nil⟩
    · exact ⟨.cons h01 (.cons h12 .nil)⟩
    · exact ⟨.cons h01.symm .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h12 .nil⟩
    · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
    · exact ⟨.cons h12.symm .nil⟩
    · exact ⟨.nil⟩
  refine ⟨hacyc, hchord, hconn, hmin, hEG, ?_, ?_⟩
  · exact packingDijoins_isCompactDijoinPacking _ _ hacyc hchord (by rw [hmin]; exact le_rfl)
  · exact (packingDijoins_support_card_le_of_connected _ _ hacyc hchord hconn
      (by rw [hmin]; exact le_rfl)).1

end Witness

end Papers.arxiv_2501_10918
