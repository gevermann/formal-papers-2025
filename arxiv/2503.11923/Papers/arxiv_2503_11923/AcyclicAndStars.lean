module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis J. Diaz-Diaz, Isaías F.
   de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, Victoria
   Terrones-Segura, "Bikernels by monochromatic paths", arXiv:2503.11923 (v1),
   https://arxiv.org/abs/2503.11923. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11923.Basic
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Acyclic Digraphs, Oriented Trees, Star Decompositions, and BK-Colorability

This module formalizes Section 1.2 (acyclic and tree characterizations, star decompositions, and
Figure 5) of *Bikernels by monochromatic paths* by Dennis J. Diaz-Diaz, Isaías F.
de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Victoria
Terrones-Segura (`arXiv:2503.11923v1`), under standard Lean axioms:

1. **Monochromatic sink/source reachability (Lemma 3, `\label{sinksource}`)**: in any finite
   bicolored digraph without monochromatic directed cycles, every non-`1`-sink reaches a `1`-sink
   along a simple monochromatic path of color `1`, and every non-`2`-source is reached from a
   `2`-source along a simple monochromatic path of color `2` (connectedness is not needed).
2. **Characterization for monochromatic-acyclic digraphs and oriented trees (Theorem 5,
   `\label{acyclic}`, and Corollary 2)**: a finite nonempty bicolored digraph with no
   monochromatic directed cycles admits a (unique) bikernel—necessarily the set of critical
   vertices—if and only if every critical vertex is supercritical; this applies immediately to
   every finite bicolored oriented tree (`Digraph.IsOrientedTree`).
3. **Directed stars and repaired star-decomposition characterizations (Definition 6, Theorem 6,
   and Corollary 3)**: defines `IsStarCenteredAt`, proving that the induced subdigraph on the
   center and its neighbors is an oriented tree (`IsStarCenteredAt.isOrientedTree_induce`),
   together with both the repaired partition predicate `HasStarDecomposition` and the paper's
   literal degree-matching predicate `HasStrictDegreeStarDecomposition`. Proves
   `IsBKColorable D ↔ HasStarDecomposition D` for finite nonempty acyclic digraphs and finite
   oriented trees.
4. **Source erratum disproof and Figure 5 witness**: constructs the 5-vertex oriented tree
   `starDecompCounterexample` (`0 → 1 → 2 → 3`, `4 → 2`), proves it is `BK`-colorable (and hence
   admits a repaired `HasStarDecomposition`) yet fails `HasStrictDegreeStarDecomposition`, and
   verifies that the 12-vertex acyclic digraph `fig5Digraph` of Figure 5 admits a strict-degree
   star decomposition and is therefore `BK`-colorable.

## Main declarations

- `BicoloredDigraph.exists_isOneSink_transGen`,
  `BicoloredDigraph.exists_isTwoSource_transGen`
- `BicoloredDigraph.hasBikernel_iff_forall_isCritical_isSupercritical`,
  `BicoloredDigraph.existsUnique_isBikernel_iff_forall_isCritical_isSupercritical`
- `BicoloredDigraph.hasBikernel_iff_forall_isCritical_isSupercritical_of_isOrientedTree`
- `IsStarCenteredAt`, `IsStarCenteredAt.isOrientedTree_induce`, `HasStarDecomposition`,
  `HasStrictDegreeStarDecomposition`
- `isBKColorable_iff_hasStarDecomposition_of_isAcyclic`,
  `isBKColorable_iff_hasStarDecomposition_of_isOrientedTree`
- `starDecompCounterexample`,
  `starDecompCounterexample_not_hasStrictDegreeStarDecomposition`
- `fig5Digraph`, `fig5Digraph_hasStrictDegreeStarDecomposition`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`).
- Section 1.2, Lemma 3 (`\label{sinksource}`, lines 342–349): `exists_isOneSink_transGen`,
  `exists_isOneSink_isMonochromaticPathFromTo`, `exists_isTwoSource_transGen`,
  `exists_isTwoSource_isMonochromaticPathFromTo`.
- Section 1.2, Theorem 5 (`\label{acyclic}`, lines 351–367):
  `hasBikernel_iff_forall_isCritical_isSupercritical`,
  `existsUnique_isBikernel_iff_forall_isCritical_isSupercritical`.
- Section 1.2, Corollary 2 (lines 370–372):
  `hasBikernel_iff_forall_isCritical_isSupercritical_of_isOrientedTree`,
  `existsUnique_isBikernel_iff_forall_isCritical_isSupercritical_of_isOrientedTree`.
- Section 1.2, Definition 6 (lines 379–385): `IsStarCenteredAt`, `HasStarDecomposition`,
  `HasStrictDegreeStarDecomposition`.
- Section 1.2, Figure 5 (`\label{starry}`, lines 387–392): `fig5Digraph`, `fig5Digraph_isAcyclic`,
  `fig5Digraph_hasStrictDegreeStarDecomposition`, `fig5Digraph_isBKColorable`.
- Section 1.2, Theorem 6 & Corollary 3 (lines 394–410):
  `isBKColorable_iff_hasStarDecomposition_of_isAcyclic`,
  `isBKColorable_iff_hasStarDecomposition_of_isOrientedTree`.
-/

public section

namespace Papers.arxiv_2503_11923

open Finset Function Relation

/-! ### 1. Monochromatic Sink/Source Reachability, Theorem 5, and Corollary 2 -/

namespace BicoloredDigraph

section AcyclicCharacterization

variable {V : Type*}

private theorem exists_isSink_transGen_of_isAcyclic [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {v : V} (hv : ¬ D.IsSink v) :
    ∃ u : V, D.IsSink u ∧ TransGen D.Adj v u := by
  have hns : ∃ w : V, D.Adj v w := by
    rw [Digraph.isSink_iff] at hv
    push Not at hv
    exact hv
  obtain ⟨w, hvw⟩ := hns
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨hacyc⟩
  obtain ⟨u, hu_reach, hu_min⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {x : V | TransGen D.Adj v x} ⟨w, .single hvw⟩
  refine ⟨u, fun z huz ↦ ?_, hu_reach⟩
  exact hu_min z (hu_reach.tail huz) (.single huz)

/-- Lemma 3 (`\label{sinksource}`), color-1 reachability form: in a finite bicolored digraph with
acyclic color-1 subdigraph, every non-`1`-sink reaches a `1`-sink via `TransGen G.arc1.Adj`. -/
theorem exists_isOneSink_transGen [Finite V] {G : BicoloredDigraph V}
    (hacyc : G.arc1.IsAcyclic) {v : V} (hv : ¬ G.IsOneSink v) :
    ∃ u : V, G.IsOneSink u ∧ TransGen G.arc1.Adj v u := by
  rw [isOneSink_iff_arc1_isSink] at hv
  obtain ⟨u, hu, htr⟩ := exists_isSink_transGen_of_isAcyclic hacyc hv
  exact ⟨u, (isOneSink_iff_arc1_isSink G u).mpr hu, htr⟩

/-- Lemma 3 (`\label{sinksource}`), color-1 path form: every non-`1`-sink has a simple
monochromatic path of color `1` to some `1`-sink. -/
theorem exists_isOneSink_isMonochromaticPathFromTo [Finite V] {G : BicoloredDigraph V}
    (hacyc : G.arc1.IsAcyclic) {v : V} (hv : ¬ G.IsOneSink v) :
    ∃ u : V, G.IsOneSink u ∧ ∃ P : List V, G.IsMonochromaticPathFromTo .one P v u := by
  obtain ⟨u, hu, htr⟩ := exists_isOneSink_transGen hacyc hv
  have hne : v ≠ u := hacyc.ne_of_transGen htr
  have htr' : TransGen (G.colorDigraph .one).Adj v u := by
    simpa [colorDigraph_one] using htr
  obtain ⟨P, hP⟩ := (exists_isMonochromaticPathFromTo_iff_transGen G .one hne).mpr htr'
  exact ⟨u, hu, P, hP⟩

/-- Lemma 3 (`\label{sinksource}`), color-2 reachability form: in a finite bicolored digraph with
acyclic color-2 subdigraph, every non-`2`-source is reached from a `2`-source via
`TransGen G.arc2.Adj`. -/
theorem exists_isTwoSource_transGen [Finite V] {G : BicoloredDigraph V}
    (hacyc : G.arc2.IsAcyclic) {v : V} (hv : ¬ G.IsTwoSource v) :
    ∃ u : V, G.IsTwoSource u ∧ TransGen G.arc2.Adj u v := by
  rw [isTwoSource_iff_arc2_isSource, ← Digraph.isSink_reverse_iff] at hv
  obtain ⟨u, hu, htr⟩ := exists_isSink_transGen_of_isAcyclic hacyc.reverse hv
  refine ⟨u, ?_, Digraph.transGen_reverse_iff.mp htr⟩
  exact (isTwoSource_iff_arc2_isSource G u).mpr (Digraph.isSink_reverse_iff.mp hu)

/-- Lemma 3 (`\label{sinksource}`), color-2 path form: every non-`2`-source is reached from some
`2`-source by a simple monochromatic path of color `2`. -/
theorem exists_isTwoSource_isMonochromaticPathFromTo [Finite V] {G : BicoloredDigraph V}
    (hacyc : G.arc2.IsAcyclic) {v : V} (hv : ¬ G.IsTwoSource v) :
    ∃ u : V, G.IsTwoSource u ∧ ∃ P : List V, G.IsMonochromaticPathFromTo .two P u v := by
  obtain ⟨u, hu, htr⟩ := exists_isTwoSource_transGen hacyc hv
  have hne : u ≠ v := hacyc.ne_of_transGen htr
  have htr' : TransGen (G.colorDigraph .two).Adj u v := by
    simpa [colorDigraph_two] using htr
  obtain ⟨P, hP⟩ := (exists_isMonochromaticPathFromTo_iff_transGen G .two hne).mpr htr'
  exact ⟨u, hu, P, hP⟩

/-- Forward implication of Theorem 5 (`\label{acyclic}`): if a finite monochromatic-acyclic
bicolored digraph has a bikernel `B`, then every critical vertex is supercritical and `B` equals
the set of critical vertices. -/
theorem IsBikernel.forall_isCritical_isSupercritical_and_eq [Finite V] {G : BicoloredDigraph V}
    {B : Set V} (h1 : G.arc1.IsAcyclic) (h2 : G.arc2.IsAcyclic) (hB : G.IsBikernel B) :
    (∀ v : V, G.IsCritical v → G.IsSupercritical v) ∧ B = {v : V | G.IsCritical v} := by
  have hB' := (isBikernel_iff G B).mp hB
  have hind := (isIndependentByMonochromaticPaths_iff_not_transGen G B).mp hB'.2.1
  have hsuper : ∀ v : V, G.IsCritical v → G.IsSupercritical v := by
    intro v hv
    have hvB : v ∈ B := hB.mem_of_isCritical hv
    rw [isCritical_iff] at hv
    rw [isSupercritical_iff]
    rcases hv with h1s | h2s
    · refine ⟨h1s, ?_⟩
      by_contra hnot
      obtain ⟨u, hu2, htr⟩ := exists_isTwoSource_transGen h2 hnot
      have huB : u ∈ B := hB.mem_of_isTwoSource hu2
      have hne : u ≠ v := h2.ne_of_transGen htr
      exact hind huB hvB hne .two (by simpa [colorDigraph_two] using htr)
    · refine ⟨?_, h2s⟩
      by_contra hnot
      obtain ⟨u, hu1, htr⟩ := exists_isOneSink_transGen h1 hnot
      have huB : u ∈ B := hB.mem_of_isOneSink hu1
      have hne : v ≠ u := h1.ne_of_transGen htr
      exact hind hvB huB hne .one (by simpa [colorDigraph_one] using htr)
  refine ⟨hsuper, Set.Subset.antisymm ?_ fun v hv ↦ hB.mem_of_isCritical hv⟩
  intro v hvB
  by_contra hncrit
  rw [Set.mem_ofPred_eq, isCritical_iff] at hncrit
  push Not at hncrit
  obtain ⟨u, hu1, htr⟩ := exists_isOneSink_transGen h1 hncrit.1
  have huB : u ∈ B := hB.mem_of_isOneSink hu1
  have hne : v ≠ u := h1.ne_of_transGen htr
  exact hind hvB huB hne .one (by simpa [colorDigraph_one] using htr)

/-- Backward construction of Theorem 5 (`\label{acyclic}`): when every critical vertex is
supercritical in a finite nonempty monochromatic-acyclic bicolored digraph, `{v | G.IsCritical v}`
is a bikernel. -/
theorem isBikernel_setOf_isCritical_of_isAcyclic [Finite V] [Nonempty V] {G : BicoloredDigraph V}
    (h1 : G.arc1.IsAcyclic) (h2 : G.arc2.IsAcyclic)
    (hcrit : ∀ v : V, G.IsCritical v → G.IsSupercritical v) :
    G.IsBikernel {v : V | G.IsCritical v} := by
  rw [isBikernel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h1.exists_isSink
    exact ⟨v, (isCritical_iff G v).mpr (.inl ((isOneSink_iff_arc1_isSink G v).mpr hv))⟩
  · rw [isIndependentByMonochromaticPaths_iff_not_transGen]
    intro u hu v hv _ c htr
    have hu_sup := (isSupercritical_iff G u).mp (hcrit u hu)
    have hv_sup := (isSupercritical_iff G v).mp (hcrit v hv)
    cases c with
    | one =>
      rw [colorDigraph_one] at htr
      obtain ⟨w, hwu, -⟩ := TransGen.head'_iff.mp htr
      exact (isOneSink_iff G u).mp hu_sup.1 w hwu
    | two =>
      rw [colorDigraph_two] at htr
      obtain ⟨w, -, hwv⟩ := TransGen.tail'_iff.mp htr
      exact (isTwoSource_iff G v).mp hv_sup.2 w hwv
  · rw [isAbsorbentColor1_iff_transGen]
    intro v hv
    rw [Set.mem_ofPred_eq, isCritical_iff] at hv
    push Not at hv
    obtain ⟨u, hu1, htr⟩ := exists_isOneSink_transGen h1 hv.1
    exact ⟨u, (isCritical_iff G u).mpr (.inl hu1), htr⟩
  · rw [isDominantColor2_iff_transGen]
    intro v hv
    rw [Set.mem_ofPred_eq, isCritical_iff] at hv
    push Not at hv
    obtain ⟨u, hu2, htr⟩ := exists_isTwoSource_transGen h2 hv.2
    exact ⟨u, (isCritical_iff G u).mpr (.inr hu2), htr⟩

/-- Theorem 5 (`\label{acyclic}`), existence form: a finite nonempty bicolored digraph with
acyclic monochromatic subdigraphs has a bikernel iff every critical vertex is supercritical. -/
theorem hasBikernel_iff_forall_isCritical_isSupercritical [Finite V] [Nonempty V]
    {G : BicoloredDigraph V} (h1 : G.arc1.IsAcyclic) (h2 : G.arc2.IsAcyclic) :
    G.HasBikernel ↔ ∀ v : V, G.IsCritical v → G.IsSupercritical v := by
  rw [hasBikernel_iff]
  exact ⟨fun ⟨_, hB⟩ ↦ (hB.forall_isCritical_isSupercritical_and_eq h1 h2).1,
    fun hcrit ↦ ⟨_, isBikernel_setOf_isCritical_of_isAcyclic h1 h2 hcrit⟩⟩

/-- Theorem 5 (`\label{acyclic}`), uniqueness form: a finite nonempty bicolored digraph with
acyclic monochromatic subdigraphs has a unique bikernel iff every critical vertex is
supercritical. -/
theorem existsUnique_isBikernel_iff_forall_isCritical_isSupercritical [Finite V] [Nonempty V]
    {G : BicoloredDigraph V} (h1 : G.arc1.IsAcyclic) (h2 : G.arc2.IsAcyclic) :
    (∃! B : Set V, G.IsBikernel B) ↔ ∀ v : V, G.IsCritical v → G.IsSupercritical v := by
  constructor
  · rintro ⟨_, hB, -⟩
    exact (hB.forall_isCritical_isSupercritical_and_eq h1 h2).1
  · intro hcrit
    refine ⟨{v : V | G.IsCritical v}, isBikernel_setOf_isCritical_of_isAcyclic h1 h2 hcrit, ?_⟩
    intro B hB
    exact (hB.forall_isCritical_isSupercritical_and_eq h1 h2).2

/-- Corollary 2 (`HasBikernel` form): a finite bicolored oriented tree has a bikernel iff every
critical vertex is supercritical. -/
theorem hasBikernel_iff_forall_isCritical_isSupercritical_of_isOrientedTree [Finite V]
    {G : BicoloredDigraph V} (hT : G.toDigraph.IsOrientedTree) :
    G.HasBikernel ↔ ∀ v : V, G.IsCritical v → G.IsSupercritical v := by
  have : Nonempty V := hT.connected_toSimpleGraphInclusive.nonempty
  have h1 : G.arc1.IsAcyclic :=
    hT.isAcyclic.anti (fun _ _ h ↦ (toDigraph_adj G _ _).mpr (.inl h))
  have h2 : G.arc2.IsAcyclic :=
    hT.isAcyclic.anti (fun _ _ h ↦ (toDigraph_adj G _ _).mpr (.inr h))
  exact hasBikernel_iff_forall_isCritical_isSupercritical h1 h2

/-- Corollary 2 (`∃!` form): a finite bicolored oriented tree has a unique bikernel iff every
critical vertex is supercritical. -/
theorem existsUnique_isBikernel_iff_forall_isCritical_isSupercritical_of_isOrientedTree [Finite V]
    {G : BicoloredDigraph V} (hT : G.toDigraph.IsOrientedTree) :
    (∃! B : Set V, G.IsBikernel B) ↔ ∀ v : V, G.IsCritical v → G.IsSupercritical v := by
  have : Nonempty V := hT.connected_toSimpleGraphInclusive.nonempty
  have h1 : G.arc1.IsAcyclic :=
    hT.isAcyclic.anti (fun _ _ h ↦ (toDigraph_adj G _ _).mpr (.inl h))
  have h2 : G.arc2.IsAcyclic :=
    hT.isAcyclic.anti (fun _ _ h ↦ (toDigraph_adj G _ _).mpr (.inr h))
  exact existsUnique_isBikernel_iff_forall_isCritical_isSupercritical h1 h2

end AcyclicCharacterization

end BicoloredDigraph

/-! ### 2. Directed Stars, Star Decompositions, and Repaired Theorem 6 & Corollary 3 -/

section StarsAndDecompositions

variable {V : Type*}

/-- The active vertex set `{c} ∪ S.outNeighborSet c ∪ S.inNeighborSet c` of a star centered at
`c`. -/
def starVertexSet (S : Digraph V) (c : V) : Set V :=
  {c} ∪ S.outNeighborSet c ∪ S.inNeighborSet c

lemma starVertexSet_def (S : Digraph V) (c : V) :
    starVertexSet S c = {c} ∪ S.outNeighborSet c ∪ S.inNeighborSet c := by
  unfold starVertexSet; rfl

@[simp] theorem mem_starVertexSet_iff {S : Digraph V} {c x : V} :
    x ∈ starVertexSet S c ↔ x = c ∨ S.Adj c x ∨ S.Adj x c := by
  rw [starVertexSet_def]
  simp only [Set.mem_union, Set.mem_singleton_iff, Digraph.mem_outNeighborSet_iff,
    Digraph.mem_inNeighborSet_iff, or_assoc]

/-- Definition 6 (directed star): `S` is a directed star centered at `c` if `S` is oriented, every
arc of `S` is incident to `c`, and `c` has at least one out-neighbor and at least one in-neighbor
in `S`. -/
def IsStarCenteredAt (S : Digraph V) (c : V) : Prop :=
  S.IsOriented ∧ (∀ ⦃x y : V⦄, S.Adj x y → x = c ∨ y = c) ∧
    (S.outNeighborSet c).Nonempty ∧ (S.inNeighborSet c).Nonempty

lemma isStarCenteredAt_def (S : Digraph V) (c : V) :
    IsStarCenteredAt S c =
      (S.IsOriented ∧ (∀ ⦃x y : V⦄, S.Adj x y → x = c ∨ y = c) ∧
        (S.outNeighborSet c).Nonempty ∧ (S.inNeighborSet c).Nonempty) := by
  unfold IsStarCenteredAt; rfl

theorem isStarCenteredAt_iff (S : Digraph V) (c : V) :
    IsStarCenteredAt S c ↔
      S.IsOriented ∧ (∀ ⦃x y : V⦄, S.Adj x y → x = c ∨ y = c) ∧
        (S.outNeighborSet c).Nonempty ∧ (S.inNeighborSet c).Nonempty := by
  unfold IsStarCenteredAt; rfl

theorem IsStarCenteredAt.isOriented {S : Digraph V} {c : V} (h : IsStarCenteredAt S c) :
    S.IsOriented :=
  (isStarCenteredAt_iff S c).mp h |>.1

theorem IsStarCenteredAt.isLoopless {S : Digraph V} {c : V} (h : IsStarCenteredAt S c) :
    S.IsLoopless :=
  h.isOriented.isLoopless

theorem IsStarCenteredAt.mem_starVertexSet_of_adj {S : Digraph V} {c x y : V}
    (h : IsStarCenteredAt S c) (hxy : S.Adj x y) :
    x ∈ starVertexSet S c ∧ y ∈ starVertexSet S c := by
  rcases ((isStarCenteredAt_iff S c).mp h).2.1 hxy with rfl | rfl
  · exact ⟨mem_starVertexSet_iff.mpr (.inl rfl), mem_starVertexSet_iff.mpr (.inr (.inl hxy))⟩
  · exact ⟨mem_starVertexSet_iff.mpr (.inr (.inr hxy)), mem_starVertexSet_iff.mpr (.inl rfl)⟩

private theorem isTree_of_star_simpleGraph {W : Type*} {G : SimpleGraph W} (c₀ : W)
    (hadj : ∀ x : W, x ≠ c₀ → G.Adj c₀ x) (hstar : ∀ ⦃x y : W⦄, G.Adj x y → x = c₀ ∨ y = c₀) :
    G.IsTree := by
  refine ⟨{ preconnected := fun u v ↦ ?_, nonempty := ⟨c₀⟩ }, ?_⟩
  · have hreach : ∀ x : W, G.Reachable c₀ x := by
      intro x
      by_cases hx : x = c₀
      · subst hx; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (hadj x hx)
    exact (hreach u).symm.trans (hreach v)
  · intro v p hp
    have h3 : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    cases p with
    | nil => simp at h3
    | @cons _ v₁ _ h0 p₁ =>
      cases p₁ with
      | nil => simp at h3
      | @cons _ v₂ _ h1 p₂ =>
        cases p₂ with
        | nil => simp at h3
        | @cons _ v₃ _ h2 r =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
          by_cases hv1 : v₁ = c₀
          · have hv2 : v₂ ≠ c₀ := hv1 ▸ h1.ne.symm
            have hv3 : v₃ = c₀ := (hstar h2).resolve_left hv2
            have hmem : v₁ ∈ v₂ :: r.support :=
              List.mem_cons_of_mem v₂ (hv1.symm ▸ hv3 ▸ r.start_mem_support)
            exact (List.nodup_cons.mp hnd).1 hmem
          · have hv0 : v = c₀ := (hstar h0).resolve_right hv1
            have hv2 : v₂ = c₀ := (hstar h1).resolve_left hv1
            have hnd2 : (v₂ :: r.support).Nodup := (List.nodup_cons.mp hnd).2
            exact (List.nodup_cons.mp hnd2).1 (hv2 ▸ hv0 ▸ r.end_mem_support)

/-- Every directed star `S` centered at `c` induces an oriented tree on its active vertex set
`{c} ∪ S.outNeighborSet c ∪ S.inNeighborSet c`. -/
theorem IsStarCenteredAt.isOrientedTree_induce {S : Digraph V} {c : V}
    (hS : IsStarCenteredAt S c) :
    (S.induce (starVertexSet S c)).IsOrientedTree := by
  refine ⟨hS.isOriented.induce _, ?_⟩
  let c₀ : starVertexSet S c := ⟨c, mem_starVertexSet_iff.mpr (.inl rfl)⟩
  refine isTree_of_star_simpleGraph c₀ (fun x hx ↦ ?_) (fun x y hxy ↦ ?_)
  · have hxne : c ≠ x.1 := fun heq ↦ hx (Subtype.ext heq.symm)
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨hx.symm, ?_⟩
    rcases mem_starVertexSet_iff.mp x.2 with heq | hout | hin
    · exact absurd heq.symm hxne
    · exact .inl (Digraph.induce_adj.mpr hout)
    · exact .inr (Digraph.induce_adj.mpr hin)
  · rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with hadj | hadj
    · rcases ((isStarCenteredAt_iff S c).mp hS).2.1 (Digraph.induce_adj.mp hadj) with hxc | hyc
      · exact .inl (Subtype.ext hxc)
      · exact .inr (Subtype.ext hyc)
    · rcases ((isStarCenteredAt_iff S c).mp hS).2.1 (Digraph.induce_adj.mp hadj) with hyc | hxc
      · exact .inr (Subtype.ext hyc)
      · exact .inl (Subtype.ext hxc)

/-- Every finite directed star has at least `2` arcs. -/
theorem IsStarCenteredAt.two_le_arcCount [Fintype V] {S : Digraph V} {c : V}
    (hS : IsStarCenteredAt S c) : 2 ≤ S.arcCount := by
  classical
  have hmem := (isStarCenteredAt_iff S c).mp hS
  obtain ⟨w, hw⟩ := hmem.2.2.1
  obtain ⟨u, hu⟩ := hmem.2.2.2
  rw [Digraph.arcCount_eq_card_filter]
  have hne : (c, w) ≠ (u, c) := by
    intro heq
    have hcw : c = u := (Prod.mk.inj heq).1
    exact hS.isLoopless c (hcw ▸ hu)
  have hsub : ({(c, w), (u, c)} : Finset (V × V)) ⊆
      Finset.univ.filter (fun p : V × V ↦ S.Adj p.1 p.2) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    · rw [Finset.mem_singleton.mp hp']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub

/-- The total degree of the center `c` in a finite directed star `S` equals `S.arcCount`. -/
theorem IsStarCenteredAt.outDegree_add_inDegree_eq_arcCount [Fintype V] {S : Digraph V} {c : V}
    (hS : IsStarCenteredAt S c) :
    S.outDegree c + S.inDegree c = S.arcCount := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter,
    Digraph.arcCount_eq_card_filter]
  let Aout := Finset.univ.filter (fun p : V × V ↦ S.Adj p.1 p.2 ∧ p.1 = c)
  let Ain := Finset.univ.filter (fun p : V × V ↦ S.Adj p.1 p.2 ∧ p.2 = c)
  have hout : Aout.card = (Finset.univ.filter fun w : V ↦ S.Adj c w).card :=
    Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, h1, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm) heq)
      (fun w hw ↦ ⟨(c, w),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2, rfl⟩, rfl⟩)
  have hin : Ain.card = (Finset.univ.filter fun u : V ↦ S.Adj u c).card :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, h1, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm))
      (fun u hu ↦ ⟨(u, c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
  have hdisj : Disjoint Aout Ain := by
    refine Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ ?_
    have hadj := h1.1
    rw [h1.2, h2.2] at hadj
    exact hS.isLoopless c hadj
  have hunion : Aout ∪ Ain = Finset.univ.filter (fun p : V × V ↦ S.Adj p.1 p.2) := by
    ext ⟨x, y⟩
    simp only [Aout, Ain, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases ((isStarCenteredAt_iff S c).mp hS).2.1 h with rfl | rfl
      · exact .inl ⟨h, rfl⟩
      · exact .inr ⟨h, rfl⟩
  rw [← hout, ← hin, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Repaired star decomposition (Definition 6 without the faulty `d_D(v_i) = |A(S_{v_i})|`
degree-equality constraint): there exists a set of centers `M` and for each `c ∈ M` a directed
star `S c ≤ D` centered at `c` whose arc sets partition `D.arcSet`. -/
def HasStarDecomposition (D : Digraph V) : Prop :=
  ∃ (M : Set V) (S : V → Digraph V),
    (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c) ∧
    (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v)

lemma hasStarDecomposition_def (D : Digraph V) :
    HasStarDecomposition D =
      ∃ (M : Set V) (S : V → Digraph V),
        (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c) ∧
        (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v) := by
  unfold HasStarDecomposition; rfl

theorem hasStarDecomposition_iff (D : Digraph V) :
    HasStarDecomposition D ↔
      ∃ (M : Set V) (S : V → Digraph V),
        (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c) ∧
        (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v) := by
  unfold HasStarDecomposition; rfl

/-- Literal Definition 6 star decomposition including the source paper's condition
`d_D(c) = |A(S c)|` (`D.outDegree c + D.inDegree c = (S c).arcCount`). -/
def HasStrictDegreeStarDecomposition [Fintype V] (D : Digraph V) : Prop :=
  ∃ (M : Set V) (S : V → Digraph V),
    (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c ∧
      D.outDegree c + D.inDegree c = (S c).arcCount) ∧
    (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v)

lemma hasStrictDegreeStarDecomposition_def [Fintype V] (D : Digraph V) :
    HasStrictDegreeStarDecomposition D =
      ∃ (M : Set V) (S : V → Digraph V),
        (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c ∧
          D.outDegree c + D.inDegree c = (S c).arcCount) ∧
        (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v) := by
  unfold HasStrictDegreeStarDecomposition; rfl

theorem hasStrictDegreeStarDecomposition_iff [Fintype V] (D : Digraph V) :
    HasStrictDegreeStarDecomposition D ↔
      ∃ (M : Set V) (S : V → Digraph V),
        (∀ c ∈ M, S c ≤ D ∧ IsStarCenteredAt (S c) c ∧
          D.outDegree c + D.inDegree c = (S c).arcCount) ∧
        (∀ u v : V, D.Adj u v → ∃! c : V, c ∈ M ∧ (S c).Adj u v) := by
  unfold HasStrictDegreeStarDecomposition; rfl

/-- Every strict-degree star decomposition is in particular a star decomposition. -/
theorem HasStrictDegreeStarDecomposition.hasStarDecomposition [Fintype V] {D : Digraph V}
    (h : HasStrictDegreeStarDecomposition D) : HasStarDecomposition D := by
  obtain ⟨M, S, hS, hpart⟩ := (hasStrictDegreeStarDecomposition_iff D).mp h
  exact (hasStarDecomposition_iff D).mpr ⟨M, S, fun c hc ↦ ⟨(hS c hc).1, (hS c hc).2.1⟩, hpart⟩

/-- Repaired Theorem 6: a finite nonempty acyclic digraph `D` is `BK`-colorable if and only if
it admits a star decomposition `HasStarDecomposition D`. -/
theorem isBKColorable_iff_hasStarDecomposition_of_isAcyclic [Finite V] [Nonempty V]
    {D : Digraph V} (hacyc : D.IsAcyclic) :
    BicoloredDigraph.IsBKColorable D ↔ HasStarDecomposition D := by
  classical
  constructor
  · intro hbk
    obtain ⟨G, hG, hprop, hbik⟩ := (BicoloredDigraph.isBKColorable_iff D).mp hbk
    have h1 : G.arc1.IsAcyclic :=
      hacyc.anti (fun _ _ h ↦ hG ▸ (BicoloredDigraph.toDigraph_adj G _ _).mpr (.inl h))
    have h2 : G.arc2.IsAcyclic :=
      hacyc.anti (fun _ _ h ↦ hG ▸ (BicoloredDigraph.toDigraph_adj G _ _).mpr (.inr h))
    obtain ⟨B, hB⟩ := (BicoloredDigraph.hasBikernel_iff G).mp hbik
    obtain ⟨hsuper, hBeq⟩ := hB.forall_isCritical_isSupercritical_and_eq h1 h2
    let M : Set V := Bᶜ
    let S : V → Digraph V := fun c ↦
      ⟨fun u v ↦ (u = c ∧ G.arc1.Adj c v) ∨ (v = c ∧ G.arc2.Adj u c)⟩
    refine (hasStarDecomposition_iff D).mpr ⟨M, S, fun c hc ↦ ?_, fun u v huv ↦ ?_⟩
    · have hle : S c ≤ D := by
        intro x y hxy
        rw [← hG, BicoloredDigraph.toDigraph_adj]
        rcases hxy with ⟨rfl, hxy1⟩ | ⟨rfl, hxy2⟩
        · exact .inl hxy1
        · exact .inr hxy2
      refine ⟨hle, (isStarCenteredAt_iff (S c) c).mpr ⟨hacyc.isOriented.anti hle, ?_, ?_, ?_⟩⟩
      · intro x y hxy
        rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · have hc_ncrit : ¬ G.IsCritical c := fun hcr ↦ hc (by rwa [hBeq])
        rw [BicoloredDigraph.isCritical_iff] at hc_ncrit
        push Not at hc_ncrit
        rw [BicoloredDigraph.isOneSink_iff] at hc_ncrit
        push Not at hc_ncrit
        obtain ⟨y, hy⟩ := hc_ncrit.1
        exact ⟨y, Digraph.mem_outNeighborSet_iff.mpr (.inl ⟨rfl, hy⟩)⟩
      · have hc_ncrit : ¬ G.IsCritical c := fun hcr ↦ hc (by rwa [hBeq])
        rw [BicoloredDigraph.isCritical_iff] at hc_ncrit
        push Not at hc_ncrit
        rw [BicoloredDigraph.isTwoSource_iff] at hc_ncrit
        push Not at hc_ncrit
        obtain ⟨x, hx⟩ := hc_ncrit.2
        exact ⟨x, Digraph.mem_inNeighborSet_iff.mpr (.inr ⟨rfl, hx⟩)⟩
    · rw [← hG, BicoloredDigraph.toDigraph_adj] at huv
      rcases huv with h1uv | h2uv
      · have huM : u ∈ M := by
          intro huB
          rw [hBeq] at huB
          have husup := (BicoloredDigraph.isSupercritical_iff G u).mp (hsuper u huB)
          exact (BicoloredDigraph.isOneSink_iff G u).mp husup.1 v h1uv
        refine ⟨u, ⟨huM, .inl ⟨rfl, h1uv⟩⟩, fun c ⟨_, hc_adj⟩ ↦ ?_⟩
        rcases hc_adj with ⟨rfl, _⟩ | ⟨rfl, hc2⟩
        · rfl
        · exact ((BicoloredDigraph.isProperlyBicolored_iff G).mp hprop ⟨h1uv, hc2⟩).elim
      · have hvM : v ∈ M := by
          intro hvB
          rw [hBeq] at hvB
          have hvsup := (BicoloredDigraph.isSupercritical_iff G v).mp (hsuper v hvB)
          exact (BicoloredDigraph.isTwoSource_iff G v).mp hvsup.2 u h2uv
        refine ⟨v, ⟨hvM, .inr ⟨rfl, h2uv⟩⟩, fun c ⟨_, hc_adj⟩ ↦ ?_⟩
        rcases hc_adj with ⟨rfl, hc1⟩ | ⟨rfl, _⟩
        · exact ((BicoloredDigraph.isProperlyBicolored_iff G).mp hprop ⟨hc1, h2uv⟩).elim
        · rfl
  · intro hdecomp
    obtain ⟨M, S, hS, hpart⟩ := (hasStarDecomposition_iff D).mp hdecomp
    let col : V → V → ArcColor := fun u v ↦
      if ∃ c ∈ M, (S c).Adj u v ∧ u = c then .one else .two
    let G := BicoloredDigraph.ofColorFn D col
    have h1 : G.arc1.IsAcyclic :=
      hacyc.anti (fun _ _ h ↦ (BicoloredDigraph.ofColorFn_arc1_adj D col _ _).mp h |>.1)
    have h2 : G.arc2.IsAcyclic :=
      hacyc.anti (fun _ _ h ↦ (BicoloredDigraph.ofColorFn_arc2_adj D col _ _).mp h |>.1)
    have harc1_iff : ∀ u v : V, G.arc1.Adj u v ↔ ∃ c ∈ M, (S c).Adj u v ∧ u = c := by
      intro u v
      simp only [G, BicoloredDigraph.ofColorFn_arc1_adj, col]
      constructor
      · rintro ⟨_, hif⟩
        split_ifs at hif with hex
        exact hex
      · rintro ⟨c, hcM, hsc, huc⟩
        exact ⟨(hS c hcM).1 hsc,
          ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨c, hcM, hsc, huc⟩ hnot⟩
    have harc2_iff : ∀ u v : V, G.arc2.Adj u v ↔ ∃ c ∈ M, (S c).Adj u v ∧ v = c := by
      intro u v
      simp only [G, BicoloredDigraph.ofColorFn_arc2_adj, col]
      constructor
      · rintro ⟨huv, hif⟩
        split_ifs at hif with hex
        obtain ⟨c, ⟨hcM, hsc⟩, -⟩ := hpart u v huv
        rcases ((isStarCenteredAt_iff (S c) c).mp (hS c hcM).2).2.1 hsc with huc | hvc
        · exact absurd ⟨c, hcM, hsc, huc⟩ hex
        · exact ⟨c, hcM, hsc, hvc⟩
      · rintro ⟨c, hcM, hsc, hvc⟩
        have huv : D.Adj u v := (hS c hcM).1 hsc
        refine ⟨huv, ite_eq_right_iff.mpr ?_⟩
        rintro ⟨c', hc'M, hsc', huc'⟩
        have heq : c' = c := (hpart u v huv).unique ⟨hc'M, hsc'⟩ ⟨hcM, hsc⟩
        have huv_eq : u = v := huc'.trans (heq.trans hvc.symm)
        have hsc1 : (S c).Adj v v := huv_eq ▸ hsc
        exact False.elim ((hS c hcM).2.isLoopless c
          ((congrArg (fun a ↦ (S c).Adj a a) hvc).mp hsc1))
    refine (BicoloredDigraph.isBKColorable_iff D).mpr
      ⟨G, BicoloredDigraph.ofColorFn_toDigraph D col,
        BicoloredDigraph.ofColorFn_isProperlyBicolored D col, ?_⟩
    rw [BicoloredDigraph.hasBikernel_iff_forall_isCritical_isSupercritical h1 h2]
    intro w hw
    have hw_nM : w ∉ M := by
      intro hwM
      have hstar := (isStarCenteredAt_iff (S w) w).mp (hS w hwM).2
      obtain ⟨y, hy⟩ := hstar.2.2.1
      obtain ⟨x, hx⟩ := hstar.2.2.2
      have h1w : G.arc1.Adj w y := (harc1_iff w y).mpr ⟨w, hwM, hy, rfl⟩
      have h2w : G.arc2.Adj x w := (harc2_iff x w).mpr ⟨w, hwM, hx, rfl⟩
      rcases (BicoloredDigraph.isCritical_iff G w).mp hw with h1s | h2s
      · exact (BicoloredDigraph.isOneSink_iff G w).mp h1s y h1w
      · exact (BicoloredDigraph.isTwoSource_iff G w).mp h2s x h2w
    rw [BicoloredDigraph.isSupercritical_iff, BicoloredDigraph.isOneSink_iff,
      BicoloredDigraph.isTwoSource_iff]
    refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨c, hcM, _, rfl⟩ := (harc1_iff w y).mp hy
      exact hw_nM hcM
    · obtain ⟨c, hcM, _, rfl⟩ := (harc2_iff x w).mp hx
      exact hw_nM hcM

/-- Repaired Corollary 3: a finite oriented tree `T` is `BK`-colorable if and only if it admits a
star decomposition `HasStarDecomposition T`. -/
theorem isBKColorable_iff_hasStarDecomposition_of_isOrientedTree [Finite V]
    {T : Digraph V} (hT : T.IsOrientedTree) :
    BicoloredDigraph.IsBKColorable T ↔ HasStarDecomposition T := by
  have : Nonempty V := hT.connected_toSimpleGraphInclusive.nonempty
  exact isBKColorable_iff_hasStarDecomposition_of_isAcyclic hT.isAcyclic

end StarsAndDecompositions

/-! ### 3. Source Erratum Disproof: 5-Vertex Oriented Tree Counterexample -/

section Counterexample

/-- The 5-vertex oriented tree `0 → 1 → 2 → 3` with additional arc `4 → 2`, serving as a genuine
counterexample to the literal degree condition `d_G(v_i) = |A(S_{v_i})|` in Theorem 6 and
Corollary 3. -/
def starDecompCounterexample : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 2)

lemma starDecompCounterexample_def :
    starDecompCounterexample =
      ⟨fun u v : Fin 5 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 2)⟩ := by
  unfold starDecompCounterexample; rfl

@[simp] theorem starDecompCounterexample_adj (u v : Fin 5) :
    starDecompCounterexample.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 2) := by
  unfold starDecompCounterexample; rfl

private theorem starDecompCounterexample_isOriented : starDecompCounterexample.IsOriented := by
  intro u v huv hvu
  simp only [starDecompCounterexample_adj] at huv hvu
  revert u v
  decide

/-- `starDecompCounterexample` is an oriented tree (`Digraph.IsOrientedTree`). -/
theorem starDecompCounterexample_isOrientedTree : starDecompCounterexample.IsOrientedTree := by
  refine ⟨starDecompCounterexample_isOriented, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h2 : ∀ x : Fin 5, starDecompCounterexample.toSimpleGraphInclusive.Reachable 2 x := by
      intro x
      have h21 : starDecompCounterexample.toSimpleGraphInclusive.Adj 2 1 :=
        ⟨by decide, .inr (by simp)⟩
      have h10 : starDecompCounterexample.toSimpleGraphInclusive.Adj 1 0 :=
        ⟨by decide, .inr (by simp)⟩
      have h23 : starDecompCounterexample.toSimpleGraphInclusive.Adj 2 3 :=
        ⟨by decide, .inl (by simp)⟩
      have h24 : starDecompCounterexample.toSimpleGraphInclusive.Adj 2 4 :=
        ⟨by decide, .inr (by simp)⟩
      fin_cases x
      · exact h21.reachable.trans h10.reachable
      · exact h21.reachable
      · exact SimpleGraph.Reachable.refl 2
      · exact h23.reachable
      · exact h24.reachable
    exact (h2 u).symm.trans (h2 v)
  · classical
    have hor : starDecompCounterexample.IsOrientationOf
        starDecompCounterexample.toSimpleGraphInclusive :=
      ⟨starDecompCounterexample_isOriented, rfl⟩
    have harc : starDecompCounterexample.arcCount = 4 := by
      rw [Digraph.arcCount_eq_card_filter]
      simp only [starDecompCounterexample_adj]
      decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]

/-- `starDecompCounterexample` is `BK`-colorable (with bikernel `{0, 3, 4}`). -/
theorem starDecompCounterexample_isBKColorable :
    BicoloredDigraph.IsBKColorable starDecompCounterexample := by
  rw [BicoloredDigraph.isBKColorable_iff_exists_colorFn]
  let col : Fin 5 → Fin 5 → ArcColor := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 4 ∧ v = 2) then .two else .one
  refine ⟨col, ?_⟩
  let G := BicoloredDigraph.ofColorFn starDecompCounterexample col
  have h1 : G.arc1.IsAcyclic :=
    starDecompCounterexample_isOrientedTree.isAcyclic.anti
      (fun _ _ h ↦ (BicoloredDigraph.ofColorFn_arc1_adj _ _ _ _).mp h |>.1)
  have h2 : G.arc2.IsAcyclic :=
    starDecompCounterexample_isOrientedTree.isAcyclic.anti
      (fun _ _ h ↦ (BicoloredDigraph.ofColorFn_arc2_adj _ _ _ _).mp h |>.1)
  rw [BicoloredDigraph.hasBikernel_iff_forall_isCritical_isSupercritical h1 h2]
  intro v
  simp only [BicoloredDigraph.isCritical_iff, BicoloredDigraph.isSupercritical_iff,
    BicoloredDigraph.isOneSink_iff, BicoloredDigraph.isTwoSource_iff,
    BicoloredDigraph.ofColorFn_arc1_adj, BicoloredDigraph.ofColorFn_arc2_adj,
    starDecompCounterexample_adj, G, col]
  fin_cases v <;> decide

/-- `starDecompCounterexample` admits a repaired star decomposition (`HasStarDecomposition`). -/
theorem starDecompCounterexample_hasStarDecomposition :
    HasStarDecomposition starDecompCounterexample :=
  (isBKColorable_iff_hasStarDecomposition_of_isOrientedTree
    starDecompCounterexample_isOrientedTree).mp starDecompCounterexample_isBKColorable

/-- Genuine counterexample disproving the literal Definition 6 degree condition in Theorem 6 and
Corollary 3: `starDecompCounterexample` is a `BK`-colorable oriented tree that admits no
strict-degree star decomposition. -/
theorem starDecompCounterexample_not_hasStrictDegreeStarDecomposition :
    ¬ HasStrictDegreeStarDecomposition starDecompCounterexample := by
  classical
  rintro ⟨M, S, hS, hpart⟩
  obtain ⟨c₁, ⟨hc₁M, h01⟩, -⟩ := hpart 0 1 (by simp)
  have hc₁_eq : c₁ = 1 := by
    rcases ((isStarCenteredAt_iff (S c₁) c₁).mp (hS c₁ hc₁M).2.1).2.1 h01 with rfl | rfl
    · obtain ⟨u, hu⟩ := ((isStarCenteredAt_iff (S 0) 0).mp (hS 0 hc₁M).2.1).2.2.2
      have h0 : starDecompCounterexample.Adj u 0 := (hS 0 hc₁M).1 hu
      simp only [starDecompCounterexample_adj] at h0
      rcases h0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    · rfl
  subst hc₁_eq
  have h12 : (S 1).Adj 1 2 := by
    obtain ⟨w, hw⟩ := ((isStarCenteredAt_iff (S 1) 1).mp (hS 1 hc₁M).2.1).2.2.1
    have hwD : starDecompCounterexample.Adj 1 w := (hS 1 hc₁M).1 hw
    simp only [starDecompCounterexample_adj] at hwD
    rcases hwD with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact hw
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  obtain ⟨c₂, ⟨hc₂M, h23⟩, -⟩ := hpart 2 3 (by simp)
  have hc₂_eq : c₂ = 2 := by
    rcases ((isStarCenteredAt_iff (S c₂) c₂).mp (hS c₂ hc₂M).2.1).2.1 h23 with rfl | rfl
    · rfl
    · obtain ⟨w, hw⟩ := ((isStarCenteredAt_iff (S 3) 3).mp (hS 3 hc₂M).2.1).2.2.1
      have h3 : starDecompCounterexample.Adj 3 w := (hS 3 hc₂M).1 hw
      simp only [starDecompCounterexample_adj] at h3
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  subst hc₂_eq
  have hn12 : ¬ (S 2).Adj 1 2 := by
    intro hS2
    have heq : (1 : Fin 5) = 2 :=
      (hpart 1 2 (by simp)).unique ⟨hc₁M, h12⟩ ⟨hc₂M, hS2⟩
    exact absurd heq (by decide)
  have hdeg2 :
      starDecompCounterexample.outDegree 2 + starDecompCounterexample.inDegree 2 = 3 := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
    simp only [starDecompCounterexample_adj]
    decide
  have hcard2 : (S 2).arcCount ≤ 2 := by
    rw [Digraph.arcCount_eq_card_filter]
    have hsub : Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ (S 2).Adj p.1 p.2) ⊆
        ({(2, 3), (4, 2)} : Finset (Fin 5 × Fin 5)) := by
      rintro ⟨x, y⟩ hp
      have hxy := (Finset.mem_filter.mp hp).2
      have hD := (hS 2 hc₂M).1 hxy
      simp only [starDecompCounterexample_adj] at hD
      rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        rcases ((isStarCenteredAt_iff (S 2) 2).mp (hS 2 hc₂M).2.1).2.1 hxy with h | h <;>
          exact absurd h (by decide)
      · exact absurd hxy hn12
      · simp
      · simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hstrict := (hS 2 hc₂M).2.2
  omega

end Counterexample

/-! ### 4. Figure 5 Witness (`\label{starry}`, `starrydigraph.pdf`) -/

section Fig5Witness

/-- The 12-vertex acyclic digraph from Figure 5 (`\label{starry}`, `starrydigraph.pdf`). -/
def fig5Digraph : Digraph (Fin 12) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (3, 8), (8, 7), (8, 9),
      (4, 5), (4, 6), (4, 7), (7, 10), (10, 11)] : List (Fin 12 × Fin 12))

lemma fig5Digraph_def :
    fig5Digraph =
      ⟨fun u v : Fin 12 ↦
        (u, v) ∈ ([(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (3, 8), (8, 7), (8, 9),
          (4, 5), (4, 6), (4, 7), (7, 10), (10, 11)] : List (Fin 12 × Fin 12))⟩ := by
  unfold fig5Digraph; rfl

@[simp] theorem fig5Digraph_adj (u v : Fin 12) :
    fig5Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
      (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 8) ∨ (u = 8 ∧ v = 7) ∨ (u = 8 ∧ v = 9) ∨
      (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 7 ∧ v = 10) ∨
      (u = 10 ∧ v = 11) := by
  unfold fig5Digraph
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

private def fig5Order (v : Fin 12) : ℕ :=
  if v.val = 7 then 8 else if v.val = 8 then 7 else v.val

/-- `fig5Digraph` is directed-acyclic (`Digraph.IsAcyclic`). -/
theorem fig5Digraph_isAcyclic : fig5Digraph.IsAcyclic := by
  have hmono : ∀ ⦃u v : Fin 12⦄, fig5Digraph.Adj u v → fig5Order u < fig5Order v := by
    intro u v huv
    rw [fig5Digraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htrans : ∀ ⦃u v : Fin 12⦄, TransGen fig5Digraph.Adj u v → fig5Order u < fig5Order v := by
    intro u v htr
    induction htr with
    | single hadj => exact hmono hadj
    | tail _ hadj ih => exact ih.trans (hmono hadj)
  exact fun v hv ↦ Nat.lt_irrefl (fig5Order v) (htrans hv)

private theorem arcCount_of_list {n : ℕ} (L : List (Fin n × Fin n)) (hnd : L.Nodup) :
    ({ Adj := fun u v ↦ (u, v) ∈ L } : Digraph (Fin n)).arcCount = L.length := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ p ∈ L) = L.toFinset := by
    ext p; simp
  rw [heq, List.toFinset_card_of_nodup hnd]

private def fig5Star : Fin 12 → Digraph (Fin 12)
  | 1 => ⟨fun u v ↦ (u, v) ∈ ([(0, 1), (1, 2), (1, 3)] : List (Fin 12 × Fin 12))⟩
  | 4 => ⟨fun u v ↦ (u, v) ∈ ([(2, 4), (3, 4), (4, 5), (4, 6), (4, 7)] :
      List (Fin 12 × Fin 12))⟩
  | 8 => ⟨fun u v ↦ (u, v) ∈ ([(3, 8), (8, 7), (8, 9)] : List (Fin 12 × Fin 12))⟩
  | 10 => ⟨fun u v ↦ (u, v) ∈ ([(7, 10), (10, 11)] : List (Fin 12 × Fin 12))⟩
  | _ => ⊥

private theorem fig5Star_unique {u v c₁ c₂ : Fin 12}
    (hc₁ : c₁ ∈ ({1, 4, 8, 10} : Set (Fin 12))) (hc₂ : c₂ ∈ ({1, 4, 8, 10} : Set (Fin 12)))
    (ha₁ : (fig5Star c₁).Adj u v) (ha₂ : (fig5Star c₂).Adj u v) : c₁ = c₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂
  rcases hc₁ with rfl | rfl | rfl | rfl
  · simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha₁
    rcases ha₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;> first | rfl | simp [fig5Star] at ha₂
  · simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha₁
    rcases ha₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;> first | rfl | simp [fig5Star] at ha₂
  · simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha₁
    rcases ha₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;> first | rfl | simp [fig5Star] at ha₂
  · simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha₁
    rcases ha₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;> first | rfl | simp [fig5Star] at ha₂

/-- `fig5Digraph` admits a strict-degree star decomposition with centers `{1, 4, 8, 10}`,
matching the 4 colored stars of Figure 5. -/
theorem fig5Digraph_hasStrictDegreeStarDecomposition :
    HasStrictDegreeStarDecomposition fig5Digraph := by
  classical
  let s1Arcs : List (Fin 12 × Fin 12) := [(0, 1), (1, 2), (1, 3)]
  let s4Arcs : List (Fin 12 × Fin 12) := [(2, 4), (3, 4), (4, 5), (4, 6), (4, 7)]
  let s8Arcs : List (Fin 12 × Fin 12) := [(3, 8), (8, 7), (8, 9)]
  let s10Arcs : List (Fin 12 × Fin 12) := [(7, 10), (10, 11)]
  refine (hasStrictDegreeStarDecomposition_iff fig5Digraph).mpr
    ⟨{1, 4, 8, 10}, fig5Star, fun c hc ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hle : fig5Star 1 ≤ fig5Digraph := by
        intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rw [fig5Digraph_adj]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      refine ⟨hle, (isStarCenteredAt_iff (fig5Star 1) 1).mpr
        ⟨fig5Digraph_isAcyclic.isOriented.anti hle, ?_,
          ⟨2, by rw [Digraph.mem_outNeighborSet_iff]; simp [fig5Star]⟩,
          ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; simp [fig5Star]⟩⟩, ?_⟩
      · intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hdeg : fig5Digraph.outDegree 1 + fig5Digraph.inDegree 1 = 3 := by
          rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
          simp only [fig5Digraph_adj]; decide
        have harc : (fig5Star 1).arcCount = 3 := by
          change ({ Adj := fun u v ↦ (u, v) ∈ s1Arcs } : Digraph (Fin 12)).arcCount = 3
          rw [arcCount_of_list s1Arcs (by decide)]; rfl
        omega
    · have hle : fig5Star 4 ≤ fig5Digraph := by
        intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rw [fig5Digraph_adj]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      refine ⟨hle, (isStarCenteredAt_iff (fig5Star 4) 4).mpr
        ⟨fig5Digraph_isAcyclic.isOriented.anti hle, ?_,
          ⟨5, by rw [Digraph.mem_outNeighborSet_iff]; simp [fig5Star]⟩,
          ⟨2, by rw [Digraph.mem_inNeighborSet_iff]; simp [fig5Star]⟩⟩, ?_⟩
      · intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hdeg : fig5Digraph.outDegree 4 + fig5Digraph.inDegree 4 = 5 := by
          rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
          simp only [fig5Digraph_adj]; decide
        have harc : (fig5Star 4).arcCount = 5 := by
          change ({ Adj := fun u v ↦ (u, v) ∈ s4Arcs } : Digraph (Fin 12)).arcCount = 5
          rw [arcCount_of_list s4Arcs (by decide)]; rfl
        omega
    · have hle : fig5Star 8 ≤ fig5Digraph := by
        intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rw [fig5Digraph_adj]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      refine ⟨hle, (isStarCenteredAt_iff (fig5Star 8) 8).mpr
        ⟨fig5Digraph_isAcyclic.isOriented.anti hle, ?_,
          ⟨7, by rw [Digraph.mem_outNeighborSet_iff]; simp [fig5Star]⟩,
          ⟨3, by rw [Digraph.mem_inNeighborSet_iff]; simp [fig5Star]⟩⟩, ?_⟩
      · intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hdeg : fig5Digraph.outDegree 8 + fig5Digraph.inDegree 8 = 3 := by
          rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
          simp only [fig5Digraph_adj]; decide
        have harc : (fig5Star 8).arcCount = 3 := by
          change ({ Adj := fun u v ↦ (u, v) ∈ s8Arcs } : Digraph (Fin 12)).arcCount = 3
          rw [arcCount_of_list s8Arcs (by decide)]; rfl
        omega
    · have hle : fig5Star 10 ≤ fig5Digraph := by
        intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rw [fig5Digraph_adj]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      refine ⟨hle, (isStarCenteredAt_iff (fig5Star 10) 10).mpr
        ⟨fig5Digraph_isAcyclic.isOriented.anti hle, ?_,
          ⟨11, by rw [Digraph.mem_outNeighborSet_iff]; simp [fig5Star]⟩,
          ⟨7, by rw [Digraph.mem_inNeighborSet_iff]; simp [fig5Star]⟩⟩, ?_⟩
      · intro x y hxy
        simp only [fig5Star, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have hdeg : fig5Digraph.outDegree 10 + fig5Digraph.inDegree 10 = 2 := by
          rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
          simp only [fig5Digraph_adj]; decide
        have harc : (fig5Star 10).arcCount = 2 := by
          change ({ Adj := fun u v ↦ (u, v) ∈ s10Arcs } : Digraph (Fin 12)).arcCount = 2
          rw [arcCount_of_list s10Arcs (by decide)]; rfl
        omega
  · have hmem : (fig5Star 1).Adj u v ∨ (fig5Star 4).Adj u v ∨
        (fig5Star 8).Adj u v ∨ (fig5Star 10).Adj u v := by
      rw [fig5Digraph_adj] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fig5Star]
    rcases hmem with h1 | h4 | h8 | h10
    · exact ⟨1, ⟨by simp, h1⟩, fun c ⟨hc, hcs⟩ ↦ fig5Star_unique hc (by simp) hcs h1⟩
    · exact ⟨4, ⟨by simp, h4⟩, fun c ⟨hc, hcs⟩ ↦ fig5Star_unique hc (by simp) hcs h4⟩
    · exact ⟨8, ⟨by simp, h8⟩, fun c ⟨hc, hcs⟩ ↦ fig5Star_unique hc (by simp) hcs h8⟩
    · exact ⟨10, ⟨by simp, h10⟩, fun c ⟨hc, hcs⟩ ↦ fig5Star_unique hc (by simp) hcs h10⟩

/-- By Theorem 6, `fig5Digraph` is `BK`-colorable. -/
theorem fig5Digraph_isBKColorable : BicoloredDigraph.IsBKColorable fig5Digraph :=
  (isBKColorable_iff_hasStarDecomposition_of_isAcyclic fig5Digraph_isAcyclic).mpr
    fig5Digraph_hasStrictDegreeStarDecomposition.hasStarDecomposition

end Fig5Witness

end Papers.arxiv_2503_11923
