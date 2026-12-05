module
/- Source paper attribution (adapted work):
   Adapted from: Ha Thi Thu Hien and Thanh Vu,
   "Associated primes of the second power of closed neighborhood ideals of graphs",
   arXiv:2507.08777 (v1), https://arxiv.org/abs/2507.08777v1
   (DOI: 10.1142/S0219498827501878, J. Algebra Appl.).
   Copyright (c) 2025 Ha Thi Thu Hien and Thanh Vu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_2507_08777.DiamTwo
public import Papers.arxiv_2507_08777.HypergraphChar

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Closed-Neighborhood Core Cycles, Connectedness Rigidity, and the Diameter-Six Bound

For a simple graph `G : SimpleGraph V` and a vertex subset `U : Set V`, we define the
closed-neighborhood core `closedNeighborhoodCore G U` consisting of all vertices `i : V` whose
closed neighborhood `G.closedNeighborSet i` is contained in `U` (equivalently,
`{i ∈ U | G.closedNeighborSet i ⊆ U}`).

When `U : Finset V` is a squarefree monomial colon witness satisfying
`(G.closedNeighborhoodIdeal R ^ 2).colon {MvPolynomial.squarefreeMonomial R U} =
  MvPolynomial.idealOfVars V R`
over a nontrivial commutative semiring `R` on a finite vertex type `V`, the core
`W := closedNeighborhoodCore G (U : Set V)` satisfies:
1. `W.Nonempty` whenever `[Nonempty V]`;
2. `G.edist i j ≤ 2` for all `i, j ∈ W`;
3. for every non-isolated vertex `u ∈ U`, there exist two distinct neighbors `v₁, v₂ ∈ W` of `u`
   at distance `2` in `G` with `G.closedNeighborSet v₁ ∩ G.closedNeighborSet v₂ = {u}` (forcing
   `U.card ≤ W.ncard.choose 2` whenever every vertex of `U` is non-isolated);
4. when `[Nonempty V]` and every vertex of `U` is non-isolated (in particular when `G` has no
   isolated vertices, or when `[Nontrivial V]` and `G.Connected`), the induced subgraph
   `G.induce W` contains a cycle.

Combining the closed-neighborhood core distance bound with the distance-at-least-`3` hypergraph
cover witness `Papers.arxiv_2507_08777.IsDistThreeCoverWitness` shows that whenever `G` has no
isolated vertices and `MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, every vertex of `G` lies at extended
distance at most `2` from `W`. Consequently, `G.ediam ≤ 6`, `G.diam ≤ 6`, and (for `[Nonempty V]`)
`G` is automatically connected. For connected graphs `G.Connected`, the bounds `G.ediam ≤ 6` and
`G.diam ≤ 6` hold unconditionally for all finite vertex types `V` (including `|V| = 1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2507_08777`:

- **Closed-neighborhood core**:
  - `closedNeighborhoodCore`, `closedNeighborhoodCore_def`,
    `mem_closedNeighborhoodCore_iff`, `closedNeighborhoodCore_eq_sep`,
    `closedNeighborhoodCore_subset`,
    `setClosedNeighborSet_closedNeighborhoodCore_subset`,
    `closedNeighborhoodCore_mono`, `closedNeighborhoodCore_anti`,
    `closedNeighborhoodCore_empty`, `closedNeighborhoodCore_univ`,
    `closedNeighborhoodCore_bot`, `image_closedNeighborhoodCore_of_iso`.
- **Colon-level and associated-prime core cycle structure**:
  - `edist_le_two_of_mem_closedNeighborhoodCore_of_colon`,
    `coe_ne_univ_of_three_le_ediam_of_colon`,
    `exists_mem_closedNeighborhoodCore_inter_eq_singleton`,
    `card_le_choose_two_ncard_closedNeighborhoodCore_of_colon`,
    `nonempty_of_colon_closedNeighborhoodIdeal_sq`,
    `closedNeighborhoodCore_nonempty_of_colon`,
    `exists_isCycle_induce_closedNeighborhoodCore`,
    `exists_isCycle_induce_coe_of_colon`,
    `closedNeighborhoodCore_cycle_of_colon`,
    `closedNeighborhoodCore_cycle_of_connected_of_colon`,
    `exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime`,
    `exists_closedNeighborhoodCore_cycle_of_mem_associatedPrimes`,
    `exists_closedNeighborhoodCore_cycle_of_connected_of_isAssociatedPrime`,
    `exists_closedNeighborhoodCore_cycle_of_connected_of_mem_associatedPrimes`.
- **Connectedness rigidity and diameter-at-most-`6` bounds**:
  - `IsDistThreeCoverWitness.edist_le_two_of_mem_closedNeighborhoodCore`,
    `IsDistThreeCoverWitness.exists_mem_closedNeighborhoodCore_edist_le_two`,
    `IsDistThreeCoverWitness.ediam_le_six`,
    `IsDistThreeCoverWitness.connected`,
    `IsDistThreeCoverWitness.diam_le_six`,
    `exists_mem_closedNeighborhoodCore_edist_le_two_of_colon`,
    `ediam_le_six_of_colon_of_neighborSet_nonempty`,
    `diam_le_six_of_colon_of_neighborSet_nonempty`,
    `connected_of_colon_of_neighborSet_nonempty`,
    `ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty`,
    `diam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty`,
    `ediam_le_six_of_mem_associatedPrimes_of_neighborSet_nonempty`,
    `diam_le_six_of_mem_associatedPrimes_of_neighborSet_nonempty`,
    `connected_of_isAssociatedPrime_of_neighborSet_nonempty`,
    `connected_of_mem_associatedPrimes_of_neighborSet_nonempty`,
    `ediam_le_six_of_connected_of_isAssociatedPrime`,
    `diam_le_six_of_connected_of_isAssociatedPrime`,
    `ediam_le_six_of_connected_of_mem_associatedPrimes`,
    `diam_le_six_of_connected_of_mem_associatedPrimes`.
- **Concrete core and diameter-bound benchmarks**:
  - `closedNeighborhoodCore_cycleGraph_six_three`,
    `not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_fourteen`.

## Source correspondence

Corresponds to `associatedPrimes_closedNeighborhood.tex`
(`arXiv:2507.08777v1`), with all declarations in `namespace Papers.arxiv_2507_08777`:
- Line 416 ($W = \{i \in U \mid N_G[i] \subseteq U\}$):
  `Papers.arxiv_2507_08777.closedNeighborhoodCore`,
  `Papers.arxiv_2507_08777.mem_closedNeighborhoodCore_iff`,
  `Papers.arxiv_2507_08777.closedNeighborhoodCore_eq_sep`,
  `Papers.arxiv_2507_08777.closedNeighborhoodCore_subset`,
  `Papers.arxiv_2507_08777.setClosedNeighborSet_closedNeighborhoodCore_subset`.
- `\label{lem_directed_cycle}` (lines 418–441, plus the pair-injectivity step in line 473):
  `Papers.arxiv_2507_08777.closedNeighborhoodCore_nonempty_of_colon`,
  `Papers.arxiv_2507_08777.edist_le_two_of_mem_closedNeighborhoodCore_of_colon`,
  `Papers.arxiv_2507_08777.exists_mem_closedNeighborhoodCore_inter_eq_singleton`,
  `Papers.arxiv_2507_08777.card_le_choose_two_ncard_closedNeighborhoodCore_of_colon`,
  `Papers.arxiv_2507_08777.exists_isCycle_induce_closedNeighborhoodCore`,
  `Papers.arxiv_2507_08777.exists_isCycle_induce_coe_of_colon`,
  `Papers.arxiv_2507_08777.closedNeighborhoodCore_cycle_of_colon`,
  `Papers.arxiv_2507_08777.closedNeighborhoodCore_cycle_of_connected_of_colon`,
  `Papers.arxiv_2507_08777.exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime`,
  `Papers.arxiv_2507_08777.exists_closedNeighborhoodCore_cycle_of_connected_of_isAssociatedPrime`.
- `\label{cor_diam_bound}` (lines 443–449) and connectedness of isolate-free graphs with
  $\mathfrak{m} \in \mathrm{Ass}(S / NI(G)^2)$ (lines 290 and 469):
  `Papers.arxiv_2507_08777.IsDistThreeCoverWitness.ediam_le_six`,
  `Papers.arxiv_2507_08777.connected_of_isAssociatedPrime_of_neighborSet_nonempty`,
  `Papers.arxiv_2507_08777.ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty`,
  `Papers.arxiv_2507_08777.diam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty`,
  `Papers.arxiv_2507_08777.ediam_le_six_of_connected_of_isAssociatedPrime`,
  `Papers.arxiv_2507_08777.diam_le_six_of_connected_of_isAssociatedPrime`,
  `Papers.arxiv_2507_08777.ediam_le_six_of_connected_of_mem_associatedPrimes`,
  `Papers.arxiv_2507_08777.diam_le_six_of_connected_of_mem_associatedPrimes`.

## Formalization Notes

1. In `\label{lem_directed_cycle}`, parts (i) ($W \neq \emptyset$, for nonempty $V$) and (ii)
   ($\mathrm{dist}_G(i, j) \le 2$ for all $i, j \in W$) hold unconditionally for all finite simple
   graphs, whereas part (iii) (existence of a cycle in the induced subgraph on $W$) fails on graphs
   with isolated vertices in $U$, such as $K_1$ (`Fin 1`, $|V| = 1$) and $\overline{K_2}$
   (`⊥ : SimpleGraph (Fin 2)`, with $U = W = \{0\}$). Requiring every vertex of $U$ (or of $G$) to
   be non-isolated — in particular, requiring `[Nontrivial V]` when `G.Connected` — makes part (iii)
   hold cleanly on undirected simple graphs because every vertex of `G.induce W` then has at least
   two distinct neighbors in `W`.
2. `\label{cor_diam_bound}` states $\mathrm{diam}(G) \le 6$ without explicitly assuming
   connectedness or absence of isolated vertices; on disconnected graphs with isolated vertices such
   as $\overline{K_2}$ or $C_5 \sqcup K_1$, one has $\mathfrak{m} \in \mathrm{Ass}(S / NI(G)^2)$
   while `G.ediam = ⊤`. Consistent with the paper's definition of diameter on connected graphs
   (line 356), `G.ediam ≤ 6` and `G.diam ≤ 6` hold for all finite connected simple graphs
   (`Papers.arxiv_2507_08777.ediam_le_six_of_connected_of_isAssociatedPrime`), and furthermore any
   finite nonempty isolate-free graph (`∀ v, (G.neighborSet v).Nonempty`) satisfying
   $\mathfrak{m} \in \mathrm{Ass}(S / NI(G)^2)$ is automatically connected and satisfies
   `G.ediam ≤ 6` and `G.diam ≤ 6`
   (`Papers.arxiv_2507_08777.connected_of_isAssociatedPrime_of_neighborSet_nonempty`,
   `Papers.arxiv_2507_08777.ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty`).
-/

public section

namespace Papers.arxiv_2507_08777

open SimpleGraph
open scoped Hypergraph

/-! ### 1. Closed-Neighborhood Core of a Vertex Subset -/

section ClosedNeighborhoodCore

variable {V W : Type*}

/-- The **closed-neighborhood core** $W = \{i \in U \mid N_G[i] \subseteq U\}$ of a vertex subset
`U : Set V` in `G : SimpleGraph V`, defined as the set of vertices whose closed neighborhood in `G`
is contained in `U`. -/
def closedNeighborhoodCore (G : SimpleGraph V) (U : Set V) : Set V :=
  {i : V | G.closedNeighborSet i ⊆ U}

/-- Definitional formula for `Papers.arxiv_2507_08777.closedNeighborhoodCore`. -/
lemma closedNeighborhoodCore_def (G : SimpleGraph V) (U : Set V) :
    closedNeighborhoodCore G U = {i : V | G.closedNeighborSet i ⊆ U} := by
  unfold closedNeighborhoodCore
  rfl

@[scoped simp]
theorem mem_closedNeighborhoodCore_iff {G : SimpleGraph V} {U : Set V} {i : V} :
    i ∈ closedNeighborhoodCore G U ↔ G.closedNeighborSet i ⊆ U := by
  rw [closedNeighborhoodCore_def]
  rfl

/-- Because `i ∈ G.closedNeighborSet i`, `closedNeighborhoodCore G U` coincides with the separated
subset `{i ∈ U | G.closedNeighborSet i ⊆ U}`. -/
theorem closedNeighborhoodCore_eq_sep (G : SimpleGraph V) (U : Set V) :
    closedNeighborhoodCore G U = {i ∈ U | G.closedNeighborSet i ⊆ U} := by
  ext i
  simp only [mem_closedNeighborhoodCore_iff, Set.mem_sep_iff]
  exact ⟨fun hsub ↦ ⟨hsub (G.self_mem_closedNeighborSet i), hsub⟩, And.right⟩

/-- Every vertex in `closedNeighborhoodCore G U` belongs to `U`. -/
theorem closedNeighborhoodCore_subset (G : SimpleGraph V) (U : Set V) :
    closedNeighborhoodCore G U ⊆ U :=
  fun i hi ↦ hi (G.self_mem_closedNeighborSet i)

/-- The set-level closed neighborhood `G.setClosedNeighborSet (closedNeighborhoodCore G U)` is
contained in `U`. -/
theorem setClosedNeighborSet_closedNeighborhoodCore_subset (G : SimpleGraph V) (U : Set V) :
    G.setClosedNeighborSet (closedNeighborhoodCore G U) ⊆ U := by
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
  exact Set.iUnion₂_subset fun _ hi ↦ hi

/-- `closedNeighborhoodCore G` is monotone in the target vertex subset `U`. -/
theorem closedNeighborhoodCore_mono (G : SimpleGraph V) {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    closedNeighborhoodCore G U₁ ⊆ closedNeighborhoodCore G U₂ :=
  fun _ hi ↦ hi.trans h

/-- `closedNeighborhoodCore` is antitone with respect to the subgraph order on `SimpleGraph V`. -/
theorem closedNeighborhoodCore_anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (U : Set V) :
    closedNeighborhoodCore G₂ U ⊆ closedNeighborhoodCore G₁ U :=
  fun i hi ↦ (closedNeighborSet_mono h i).trans hi

/-- The closed-neighborhood core of the empty set is empty. -/
theorem closedNeighborhoodCore_empty (G : SimpleGraph V) :
    closedNeighborhoodCore G ∅ = ∅ :=
  Set.Subset.antisymm (closedNeighborhoodCore_subset G ∅) (Set.empty_subset _)

/-- The closed-neighborhood core of `Set.univ` is `Set.univ`. -/
theorem closedNeighborhoodCore_univ (G : SimpleGraph V) :
    closedNeighborhoodCore G Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Set.subset_univ _

/-- In the edgeless graph `⊥`, the closed-neighborhood core of `U` equals `U`. -/
theorem closedNeighborhoodCore_bot (U : Set V) :
    closedNeighborhoodCore (⊥ : SimpleGraph V) U = U := by
  ext i
  simp [Set.singleton_subset_iff]

/-- A graph isomorphism `e : G ≃g H` maps `closedNeighborhoodCore G U` onto
`closedNeighborhoodCore H (e '' U)`. -/
theorem image_closedNeighborhoodCore_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (U : Set V) :
    e '' closedNeighborhoodCore G U = closedNeighborhoodCore H (e '' U) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedNeighborhoodCore_iff, ← e.image_closedNeighborSet]
    exact Set.image_mono hx
  · intro hy
    refine ⟨e.symm y, fun z hz ↦ ?_, e.apply_symm_apply y⟩
    have hez : e z ∈ H.closedNeighborSet y := by
      have hmem : e z ∈ e '' G.closedNeighborSet (e.symm y) := ⟨z, hz, rfl⟩
      rwa [e.image_closedNeighborSet, e.apply_symm_apply] at hmem
    rcases hy hez with ⟨z', hz', heq⟩
    exact e.injective heq ▸ hz'

end ClosedNeighborhoodCore

/-! ### 2. Core Cycle Structure of Monomial Colon Witnesses -/

section CoreCycleStructure

private lemma exists_isCycle_of_forall_exists_two_adj {α : Type*} [Finite α] [Nonempty α]
    {H : SimpleGraph α} (hdeg : ∀ x : α, ∃ y z : α, y ≠ z ∧ H.Adj x y ∧ H.Adj x z) :
    ∃ (x : α) (c : H.Walk x x), c.IsCycle := by
  rw [← H.not_isAcyclic_iff_exists_isCycle]
  intro hacyc
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  obtain ⟨y, z, hyz, huy, huz⟩ := hdeg u
  have hmem : ∀ {w : α}, H.Adj u w → w ∈ p.support := fun {w} huw ↦ by
    by_contra hw
    have hp' : (Walk.cons huw.symm p).IsPath := (Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hw⟩
    have hle := hmax w v (Walk.cons huw.symm p) hp'
    simp at hle
  have hy : y = p.snd := hacyc.eq_snd_of_adj_start hp huy (hmem huy)
  have hz : z = p.snd := hacyc.eq_snd_of_adj_start hp huz (hmem huz)
  exact hyz (hy.trans hz.symm)

private lemma neighborSet_nonempty_of_connected {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    (G.neighborSet v).Nonempty := by
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hvw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

section ColonCoreGeneral

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V]

/-- **Pairwise distance at most `2` on the closed-neighborhood core.**
Over any nontrivial commutative semiring `R` and finite vertex type `V`, if
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`,
then every pair of vertices `i, j ∈ closedNeighborhoodCore G (U : Set V)` satisfies
`G.edist i j ≤ 2`. -/
theorem edist_le_two_of_mem_closedNeighborhoodCore_of_colon
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    {i j : V} (hi : i ∈ closedNeighborhoodCore G (U : Set V))
    (hj : j ∈ closedNeighborhoodCore G (U : Set V)) :
    G.edist i j ≤ 2 := by
  rw [edist_le_two_iff_not_disjoint_closedNeighborSet, ← Set.not_disjoint_iff_nonempty_inter]
  intro hdisj
  obtain ⟨h1, _, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  exact h1 i j hdisj (Set.union_subset hi hj)

/-- When `(3 : ℕ∞) ≤ G.ediam`, any squarefree monomial colon witness `U : Finset V` attaining
`MvPolynomial.idealOfVars V R` is a proper subset of `Set.univ`. -/
theorem coe_ne_univ_of_three_le_ediam_of_colon
    {G : SimpleGraph V} (hd : (3 : ℕ∞) ≤ G.ediam) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    (U : Set V) ≠ Set.univ := by
  intro hU
  obtain ⟨e, he⟩ := distThreeHypergraph_edgeSet_nonempty_iff.mpr hd
  obtain ⟨i, j, hdisj, rfl⟩ := mem_distThreeHypergraph_edgeSet_iff_disjoint.mp he
  obtain ⟨h1, _, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  exact h1 i j hdisj (hU ▸ Set.subset_univ _)

/-- **Distinct core-neighbor pair realizing `{u}` as a closed-neighborhood intersection.**
Over any nontrivial commutative semiring `R` and finite vertex type `V`, if
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`,
then for every non-isolated vertex `u ∈ U`, there exist distinct vertices
`v₁, v₂ ∈ closedNeighborhoodCore G (U : Set V)` adjacent to `u` such that `G.edist v₁ v₂ = 2` and
`G.closedNeighborSet v₁ ∩ G.closedNeighborSet v₂ = {u}`. -/
theorem exists_mem_closedNeighborhoodCore_inter_eq_singleton
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    {u : V} (hu : u ∈ U) (hnbhd : (G.neighborSet u).Nonempty) :
    ∃ v₁ ∈ closedNeighborhoodCore G (U : Set V),
      ∃ v₂ ∈ closedNeighborhoodCore G (U : Set V),
        v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧ G.edist v₁ v₂ = 2 ∧
          G.closedNeighborSet v₁ ∩ G.closedNeighborSet v₂ = {u} := by
  obtain ⟨_, h2, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  obtain ⟨v₁, v₂, hint, hsub⟩ := h2 u hu
  obtain ⟨hne₁, hne₂⟩ := ne_of_inter_closedNeighborSet_eq_singleton hint hnbhd
  obtain ⟨hadj₁, hadj₂, hedist, _⟩ := (inter_closedNeighborSet_eq_singleton_iff hne₁ hne₂).mp hint
  have hv₁₂ : v₁ ≠ v₂ := by
    rintro rfl
    simp at hedist
  exact ⟨v₁, (Set.union_subset_iff.mp hsub).1, v₂, (Set.union_subset_iff.mp hsub).2,
    hv₁₂, hadj₁, hadj₂, hedist, hint⟩

/-- **Binomial pair bound on the colon support size.**
If `(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
and every vertex `u ∈ U` is non-isolated in `G`, then `U.card` is bounded above by
`((closedNeighborhoodCore G (U : Set V)).ncard).choose 2`, because each `u ∈ U` is uniquely
determined as `N_G[v₁] ∩ N_G[v₂] = {u}` by an unordered pair `{v₁, v₂}` of distinct vertices in
`closedNeighborhoodCore G (U : Set V)`. -/
theorem card_le_choose_two_ncard_closedNeighborhoodCore_of_colon
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    (hnbhd : ∀ u ∈ U, (G.neighborSet u).Nonempty) :
    U.card ≤ (closedNeighborhoodCore G (U : Set V)).ncard.choose 2 := by
  classical
  let Wfin : Finset V := (closedNeighborhoodCore G (U : Set V)).toFinite.toFinset
  have hWcard : Wfin.card = (closedNeighborhoodCore G (U : Set V)).ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  rw [← hWcard, ← Finset.card_powersetCard 2 Wfin]
  have hex : ∀ u ∈ U, ∃ s ∈ Wfin.powersetCard 2,
      (⋂ w ∈ s, G.closedNeighborSet w) = {u} := by
    intro u hu
    obtain ⟨v₁, hv₁, v₂, hv₂, hne, -, -, -, hint⟩ :=
      exists_mem_closedNeighborhoodCore_inter_eq_singleton hcol hu (hnbhd u hu)
    refine ⟨{v₁, v₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro z hz
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv₁
      · exact (Finset.mem_singleton.mp hz') ▸ hv₂
    · ext z
      simp [← hint]
  choose f hf_mem hf_inter using fun u : U ↦ hex u.1 u.2
  rw [← Fintype.card_coe U, ← Fintype.card_coe (Wfin.powersetCard 2)]
  refine Fintype.card_le_of_injective (fun u : U ↦ ⟨f u, hf_mem u⟩) fun u₁ u₂ heq ↦ ?_
  have hsing : ({u₁.1} : Set V) = {u₂.1} := by
    rw [← hf_inter u₁, ← hf_inter u₂, Subtype.mk.inj heq]
  exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hsing)

end ColonCoreGeneral

section ColonCoreNonempty

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] [Nonempty V]

/-- Over a nonempty finite vertex type `V` and nontrivial commutative semiring `R`, any squarefree
monomial colon witness `U : Finset V` with
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
is nonempty. -/
theorem nonempty_of_colon_closedNeighborhoodIdeal_sq
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    U.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨_, _, h3⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  obtain ⟨u, v, hdisj, hsub⟩ := h3 v₀ (Finset.notMem_empty v₀)
  have hu : u = v₀ := by simpa using hsub (Or.inl (G.self_mem_closedNeighborSet u))
  have hv : v = v₀ := by simpa using hsub (Or.inr (G.self_mem_closedNeighborSet v))
  rw [hu, hv] at hdisj
  exact Set.disjoint_left.mp hdisj (G.self_mem_closedNeighborSet v₀)
    (G.self_mem_closedNeighborSet v₀)

/-- **Nonemptiness of the closed-neighborhood core.**
Over any nontrivial commutative semiring `R` and nonempty finite vertex type `V`, if
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`,
then `(closedNeighborhoodCore G (U : Set V)).Nonempty`. -/
theorem closedNeighborhoodCore_nonempty_of_colon
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    (closedNeighborhoodCore G (U : Set V)).Nonempty := by
  obtain ⟨u, hu⟩ := nonempty_of_colon_closedNeighborhoodIdeal_sq hcol
  obtain ⟨_, h2, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  obtain ⟨v₁, _, _, hsub⟩ := h2 u hu
  exact ⟨v₁, (Set.union_subset_iff.mp hsub).1⟩

/-- **Existence of a cycle in the induced subgraph on `closedNeighborhoodCore G (U : Set V)`.**
Over any nontrivial commutative semiring `R` and nonempty finite vertex type `V`, if
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
and every vertex `u ∈ U` is non-isolated in `G`, then the induced subgraph
`G.induce (closedNeighborhoodCore G (U : Set V))` contains a cycle. -/
theorem exists_isCycle_induce_closedNeighborhoodCore
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    (hnbhd : ∀ u ∈ U, (G.neighborSet u).Nonempty) :
    ∃ (w : closedNeighborhoodCore G (U : Set V))
      (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle := by
  let W : Set V := closedNeighborhoodCore G (U : Set V)
  have : Nonempty W := (closedNeighborhoodCore_nonempty_of_colon hcol).to_subtype
  refine exists_isCycle_of_forall_exists_two_adj fun w ↦ ?_
  have hwU : w.1 ∈ U := Finset.mem_coe.mp (closedNeighborhoodCore_subset G (U : Set V) w.2)
  obtain ⟨v₁, hv₁, v₂, hv₂, hne, hadj₁, hadj₂, -, -⟩ :=
    exists_mem_closedNeighborhoodCore_inter_eq_singleton hcol hwU (hnbhd w.1 hwU)
  exact ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun h ↦ hne (Subtype.mk.inj h), hadj₁, hadj₂⟩

/-- Under the hypotheses of `exists_isCycle_induce_closedNeighborhoodCore`, the larger induced
subgraph `G.induce (U : Set V)` also contains a cycle. -/
theorem exists_isCycle_induce_coe_of_colon
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    (hnbhd : ∀ u ∈ U, (G.neighborSet u).Nonempty) :
    ∃ (u : (U : Set V)) (c : (G.induce (U : Set V)).Walk u u), c.IsCycle := by
  obtain ⟨w, c, hc⟩ := exists_isCycle_induce_closedNeighborhoodCore hcol hnbhd
  let ι : G.induce (closedNeighborhoodCore G (U : Set V)) →g G.induce (U : Set V) :=
    { toFun := fun x ↦ ⟨x.1, closedNeighborhoodCore_subset G (U : Set V) x.2⟩
      map_rel' := id }
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ⟨ι w, c.map ι, hc.map hinj⟩

/-- **Three-part closed-neighborhood core theorem at the monomial colon level.**
For any finite nonempty isolate-free simple graph `G` and squarefree colon witness `U : Finset V`
satisfying
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`,
the core `W := closedNeighborhoodCore G (U : Set V)` is nonempty, has pairwise extended distances
at most `2` in `G`, and induces a subgraph containing a cycle. -/
theorem closedNeighborhoodCore_cycle_of_colon
    {G : SimpleGraph V} {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    (hiso : ∀ v : V, (G.neighborSet v).Nonempty) :
    (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) :=
  ⟨closedNeighborhoodCore_nonempty_of_colon hcol,
    fun _ hi _ hj ↦ edist_le_two_of_mem_closedNeighborhoodCore_of_colon hcol hi hj,
    exists_isCycle_induce_closedNeighborhoodCore hcol fun u _ ↦ hiso u⟩

end ColonCoreNonempty

section ColonCoreConnected

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] [Nontrivial V]

/-- Connected nontrivial specialization of `closedNeighborhoodCore_cycle_of_colon`: on any finite
nontrivial connected graph `G`, every vertex is non-isolated, so any colon witness `U` gives a
nonempty core of pairwise distance at most `2` inducing a cycle. -/
theorem closedNeighborhoodCore_cycle_of_connected_of_colon
    {G : SimpleGraph V} (hconn : G.Connected) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) :=
  closedNeighborhoodCore_cycle_of_colon hcol (neighborSet_nonempty_of_connected hconn)

end ColonCoreConnected

section AssociatedPrimeCoreNonempty

variable {V k : Type*} [Field k] [Finite V] [Nonempty V]

/-- **Associated-prime closed-neighborhood core cycle theorem (isolate-free form).**
Over any field `k` and nonempty finite isolate-free simple graph `G`, if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then there exists a squarefree monomial colon
witness `U : Finset V` whose closed-neighborhood core `W := closedNeighborhoodCore G (U : Set V)`
is nonempty, has pairwise extended distances at most `2` in `G`, and induces a subgraph containing
a cycle. -/
theorem exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    ∃ U : Finset V,
      (G.closedNeighborhoodIdeal k ^ 2).colon
        ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
          MvPolynomial.idealOfVars V k ∧
      (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) := by
  obtain ⟨U, hcol⟩ := (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff G).mp hass
  exact ⟨U, hcol, closedNeighborhoodCore_cycle_of_colon hcol hiso⟩

/-- Ideal-level form of `exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem exists_closedNeighborhoodCore_cycle_of_mem_associatedPrimes
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    ∃ U : Finset V,
      (G.closedNeighborhoodIdeal k ^ 2).colon
        ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
          MvPolynomial.idealOfVars V k ∧
      (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hass
  exact exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime hiso hass

end AssociatedPrimeCoreNonempty

section AssociatedPrimeCoreConnected

variable {V k : Type*} [Field k] [Finite V] [Nontrivial V]

/-- **Associated-prime closed-neighborhood core cycle theorem (connected nontrivial form).**
Over any field `k` and finite nontrivial connected simple graph `G`, if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then there exists a squarefree monomial colon
witness `U : Finset V` whose closed-neighborhood core `closedNeighborhoodCore G (U : Set V)` is
nonempty, has pairwise extended distances at most `2` in `G`, and induces a subgraph containing a
cycle. -/
theorem exists_closedNeighborhoodCore_cycle_of_connected_of_isAssociatedPrime
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    ∃ U : Finset V,
      (G.closedNeighborhoodIdeal k ^ 2).colon
        ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
          MvPolynomial.idealOfVars V k ∧
      (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) :=
  exists_closedNeighborhoodCore_cycle_of_isAssociatedPrime
    (neighborSet_nonempty_of_connected hconn) hass

/-- Ideal-level form of `exists_closedNeighborhoodCore_cycle_of_connected_of_isAssociatedPrime` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem exists_closedNeighborhoodCore_cycle_of_connected_of_mem_associatedPrimes
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    ∃ U : Finset V,
      (G.closedNeighborhoodIdeal k ^ 2).colon
        ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
          MvPolynomial.idealOfVars V k ∧
      (closedNeighborhoodCore G (U : Set V)).Nonempty ∧
      (∀ i ∈ closedNeighborhoodCore G (U : Set V),
        ∀ j ∈ closedNeighborhoodCore G (U : Set V), G.edist i j ≤ 2) ∧
      (∃ (w : closedNeighborhoodCore G (U : Set V))
        (c : (G.induce (closedNeighborhoodCore G (U : Set V))).Walk w w), c.IsCycle) := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hass
  exact exists_closedNeighborhoodCore_cycle_of_connected_of_isAssociatedPrime hconn hass

end AssociatedPrimeCoreConnected

end CoreCycleStructure

/-! ### 3. Isolate-Free Connectedness Rigidity and Diameter-`6` Bound -/

section DiameterSixBound

private lemma diam_le_of_ediam_le_nat {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hd : G.ediam ≤ d) : G.diam ≤ d := by
  have htop : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hd
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_diam_eq_ediam_iff.mpr htop]
  exact hd

section CoverWitnessBound

variable {V : Type*}

/-- For any hypergraph cover witness `C` satisfying `IsDistThreeCoverWitness G C`, any two vertices
in `closedNeighborhoodCore G Cᶜ` lie at extended distance at most `2` in `G`. -/
theorem IsDistThreeCoverWitness.edist_le_two_of_mem_closedNeighborhoodCore
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C)
    {i j : V} (hi : i ∈ closedNeighborhoodCore G Cᶜ)
    (hj : j ∈ closedNeighborhoodCore G Cᶜ) :
    G.edist i j ≤ 2 := by
  rw [edist_le_two_iff_not_disjoint_closedNeighborSet, ← Set.not_disjoint_iff_nonempty_inter]
  intro hdisj
  have he : G.closedNeighborSet i ∪ G.closedNeighborSet j ∈ E(distThreeHypergraph G) :=
    closedNeighborSet_union_mem_distThreeHypergraph_edgeSet_of_disjoint hdisj
  obtain ⟨z, hze, hzC⟩ := Hypergraph.isVertexCover_iff.mp hC.isVertexCover _ he
  exact Set.union_subset hi hj hze hzC

/-- If `IsDistThreeCoverWitness G C` and every vertex in `C` is non-isolated in `G`, then every
vertex `x : V` lies within extended distance at most `2` of some vertex in
`closedNeighborhoodCore G Cᶜ`. -/
theorem IsDistThreeCoverWitness.exists_mem_closedNeighborhoodCore_edist_le_two
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C)
    (hnbhd : ∀ v ∈ C, (G.neighborSet v).Nonempty) (x : V) :
    ∃ w ∈ closedNeighborhoodCore G Cᶜ, G.edist x w ≤ 2 := by
  by_cases hx : x ∈ C
  · obtain ⟨u, huC, hxu⟩ := hC.exists_adj_mem_compl hx (hnbhd x hx)
    obtain ⟨w, _, hwu, -, hsub, -, -, -⟩ := hC.exists_neighbors_of_mem_compl huC
    refine ⟨w, hsub, ?_⟩
    calc
      G.edist x w ≤ G.edist x u + G.edist u w := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_eq_one_iff_adj.mpr hxu).le (edist_eq_one_iff_adj.mpr hwu).le
      _ = 2 := rfl
  · obtain ⟨w, _, hxw, -, hsub, -, -, -⟩ := hC.exists_neighbors_of_mem_compl hx
    exact ⟨w, hsub, (edist_eq_one_iff_adj.mpr hxw).le.trans (by norm_num)⟩

/-- If `IsDistThreeCoverWitness G C` and every vertex in `C` is non-isolated in `G`, then
`G.ediam ≤ 6`. -/
theorem IsDistThreeCoverWitness.ediam_le_six
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C)
    (hnbhd : ∀ v ∈ C, (G.neighborSet v).Nonempty) :
    G.ediam ≤ 6 := by
  refine ediam_le_of_edist_le fun x y ↦ ?_
  obtain ⟨w₁, hw₁, hxw₁⟩ := hC.exists_mem_closedNeighborhoodCore_edist_le_two hnbhd x
  obtain ⟨w₂, hw₂, hyw₂⟩ := hC.exists_mem_closedNeighborhoodCore_edist_le_two hnbhd y
  have hw₂y : G.edist w₂ y ≤ 2 := G.edist_comm ▸ hyw₂
  calc
    G.edist x y ≤ G.edist x w₁ + G.edist w₁ y := G.edist_triangle
    _ ≤ G.edist x w₁ + (G.edist w₁ w₂ + G.edist w₂ y) := add_le_add_right G.edist_triangle _
    _ ≤ 2 + (2 + 2) := add_le_add hxw₁
        (add_le_add (hC.edist_le_two_of_mem_closedNeighborhoodCore hw₁ hw₂) hw₂y)
    _ = 6 := rfl

/-- If `IsDistThreeCoverWitness G C` and every vertex in `C` is non-isolated in `G`, then
`G.diam ≤ 6`. -/
theorem IsDistThreeCoverWitness.diam_le_six
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C)
    (hnbhd : ∀ v ∈ C, (G.neighborSet v).Nonempty) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (hC.ediam_le_six hnbhd)

/-- On a nonempty vertex type `V`, if `IsDistThreeCoverWitness G C` and every vertex in `C` is
non-isolated in `G`, then `G` is connected. -/
theorem IsDistThreeCoverWitness.connected [Nonempty V]
    {G : SimpleGraph V} {C : Set V} (hC : IsDistThreeCoverWitness G C)
    (hnbhd : ∀ v ∈ C, (G.neighborSet v).Nonempty) :
    G.Connected :=
  G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 6) (hC.ediam_le_six hnbhd))

end CoverWitnessBound

section ColonBound

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V]

/-- For a finite isolate-free simple graph `G` with squarefree colon witness `U : Finset V`
attaining `MvPolynomial.idealOfVars V R`, every vertex `x : V` lies within extended distance at most
`2` of `closedNeighborhoodCore G (U : Set V)`. -/
theorem exists_mem_closedNeighborhoodCore_edist_le_two_of_colon
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R)
    (x : V) :
    ∃ w ∈ closedNeighborhoodCore G (U : Set V), G.edist x w ≤ 2 := by
  have hC : IsDistThreeCoverWitness G (U : Set V)ᶜ :=
    (colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness hiso).mp hcol
  simpa only [compl_compl] using
    hC.exists_mem_closedNeighborhoodCore_edist_le_two (fun v _ ↦ hiso v) x

/-- For a finite isolate-free simple graph `G` admitting a squarefree monomial colon witness
`(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} = MvPolynomial.idealOfVars V R`
over a nontrivial commutative semiring `R`, one has `G.ediam ≤ 6`. -/
theorem ediam_le_six_of_colon_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    G.ediam ≤ 6 :=
  ((colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness hiso).mp
    hcol).ediam_le_six fun v _ ↦ hiso v

/-- Integer-valued diameter form of `ediam_le_six_of_colon_of_neighborSet_nonempty`. -/
theorem diam_le_six_of_colon_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (ediam_le_six_of_colon_of_neighborSet_nonempty hiso hcol)

end ColonBound

section ColonConnected

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Finite V] [Nonempty V]

/-- For a nonempty finite isolate-free simple graph `G` admitting a squarefree monomial colon
witness `(G.closedNeighborhoodIdeal R ^ 2).colon {squarefreeMonomial R U} =
  MvPolynomial.idealOfVars V R` over a nontrivial commutative semiring `R`, `G` is connected. -/
theorem connected_of_colon_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    G.Connected :=
  ((colon_singleton_squarefreeMonomial_eq_idealOfVars_iff_isDistThreeCoverWitness hiso).mp
    hcol).connected fun v _ ↦ hiso v

end ColonConnected

section AssociatedPrimeBound

variable {V k : Type*} [Field k] [Finite V]

/-- **Extended diameter bound `G.ediam ≤ 6` for isolate-free graphs.**
Over any field `k` and finite simple graph `G` without isolated vertices, if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G.ediam ≤ 6`. -/
theorem ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.ediam ≤ 6 := by
  obtain ⟨U, hcol⟩ := (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff G).mp hass
  exact ediam_le_six_of_colon_of_neighborSet_nonempty hiso hcol

/-- **Diameter bound `G.diam ≤ 6` for isolate-free graphs.**
Over any field `k` and finite simple graph `G` without isolated vertices, if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G.diam ≤ 6`. -/
theorem diam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty hiso hass)

/-- Ideal-level form of `ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem ediam_le_six_of_mem_associatedPrimes_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    G.ediam ≤ 6 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hass
  exact ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty hiso hass

/-- Ideal-level form of `diam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem diam_le_six_of_mem_associatedPrimes_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (ediam_le_six_of_mem_associatedPrimes_of_neighborSet_nonempty hiso hass)

/-- **Extended diameter bound `G.ediam ≤ 6` for connected graphs.**
Over any field `k` and finite connected simple graph `G` (including `|V| = 1`), if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G.ediam ≤ 6`. -/
theorem ediam_le_six_of_connected_of_isAssociatedPrime
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.ediam ≤ 6 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ediam_eq_zero_of_subsingleton.trans_le zero_le
  · exact ediam_le_six_of_isAssociatedPrime_of_neighborSet_nonempty
      (neighborSet_nonempty_of_connected hconn) hass

/-- **Diameter bound `G.diam ≤ 6` for connected graphs.**
Over any field `k` and finite connected simple graph `G` (including `|V| = 1`), if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G.diam ≤ 6`. -/
theorem diam_le_six_of_connected_of_isAssociatedPrime
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (ediam_le_six_of_connected_of_isAssociatedPrime hconn hass)

/-- Ideal-level form of `ediam_le_six_of_connected_of_isAssociatedPrime` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem ediam_le_six_of_connected_of_mem_associatedPrimes
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    G.ediam ≤ 6 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hass
  exact ediam_le_six_of_connected_of_isAssociatedPrime hconn hass

/-- Ideal-level form of `diam_le_six_of_connected_of_isAssociatedPrime` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem diam_le_six_of_connected_of_mem_associatedPrimes
    {G : SimpleGraph V} (hconn : G.Connected)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    G.diam ≤ 6 :=
  diam_le_of_ediam_le_nat (ediam_le_six_of_connected_of_mem_associatedPrimes hconn hass)

end AssociatedPrimeBound

section AssociatedPrimeConnected

variable {V k : Type*} [Field k] [Finite V] [Nonempty V]

/-- **Connectedness rigidity for isolate-free graphs.**
Over any field `k` and nonempty finite simple graph `G` without isolated vertices, if
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2`, then `G` is connected. -/
theorem connected_of_isAssociatedPrime_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2)) :
    G.Connected := by
  obtain ⟨U, hcol⟩ := (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff G).mp hass
  exact connected_of_colon_of_neighborSet_nonempty hiso hcol

/-- Ideal-level form of `connected_of_isAssociatedPrime_of_neighborSet_nonempty` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem connected_of_mem_associatedPrimes_of_neighborSet_nonempty
    {G : SimpleGraph V} (hiso : ∀ v : V, (G.neighborSet v).Nonempty)
    (hass : MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes) :
    G.Connected := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hass
  exact connected_of_isAssociatedPrime_of_neighborSet_nonempty hiso hass

end AssociatedPrimeConnected

end DiameterSixBound

/-! ### 4. Concrete Core and Diameter-Bound Benchmarks -/

section Benchmarks

/-- On `cycleGraph 6`, the closed-neighborhood core of `{0, 1, 2}` equals the singleton `{1}`,
exhibiting a proper nonempty interior inside `{0, 1, 2}`. -/
theorem closedNeighborhoodCore_cycleGraph_six_three :
    closedNeighborhoodCore (cycleGraph 6) ({0, 1, 2} : Set (Fin 6)) = {1} := by
  ext i
  rw [mem_closedNeighborhoodCore_iff, Set.subset_def]
  simp only [mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert i
  decide

private lemma min_val_step_cycleGraph_fourteen {u w : Fin 14}
    (hadj : (cycleGraph 14).Adj u w) :
    min w.val (14 - w.val) ≤ min u.val (14 - u.val) + 1 := by
  revert u w hadj
  decide

private lemma min_val_le_walk_length_cycleGraph_fourteen :
    ∀ {u v : Fin 14} (p : (cycleGraph 14).Walk u v),
      min v.val (14 - v.val) ≤ min u.val (14 - u.val) + p.length
  | _, _, .nil => Nat.le_add_right _ 0
  | _, _, .cons hadj q => by
    have hstep := min_val_step_cycleGraph_fourteen hadj
    have ih := min_val_le_walk_length_cycleGraph_fourteen q
    simp only [Walk.length_cons]
    omega

/-- On `cycleGraph 14` (which is connected of diameter `7 > 6`), the maximal homogeneous ideal
`MvPolynomial.idealOfVars (Fin 14) k` is never an associated prime of
`MvPolynomial (Fin 14) k ⧸ (cycleGraph 14).closedNeighborhoodIdeal k ^ 2` over any field `k`,
witnessed directly by the diameter-`6` bound. -/
theorem not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_fourteen
    (k : Type*) [Field k] :
    MvPolynomial.idealOfVars (Fin 14) k ∉
      associatedPrimes (MvPolynomial (Fin 14) k)
        (MvPolynomial (Fin 14) k ⧸ (cycleGraph 14).closedNeighborhoodIdeal k ^ 2) := by
  intro hass
  have hconn : (cycleGraph 14).Connected := connected_cycleGraph_add_one
  have hediam : (cycleGraph 14).ediam ≤ 6 :=
    ediam_le_six_of_connected_of_isAssociatedPrime hconn hass
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist 0 7
  have hlen_le : p.length ≤ 6 :=
    Nat.cast_le.mp (hp.trans_le (edist_le_ediam.trans hediam))
  have hlen_ge := min_val_le_walk_length_cycleGraph_fourteen p
  change min 7 (14 - 7) ≤ min 0 (14 - 0) + p.length at hlen_ge
  omega

end Benchmarks

end Papers.arxiv_2507_08777
