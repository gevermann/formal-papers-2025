module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Complete-Graph Matching and Hamiltonian-Cycle Decompositions

This module formalizes under standard Lean axioms the edge decompositions of complete graphs into
perfect matchings, Hamiltonian cycles, and near-perfect maximal matchings from Section 2 of Mengya
He and Yaping Mao, *On the set-coloring Ramsey numbers of graphs* (`arXiv:2505.20652v1`), together
with unified matching edge-partition corollaries used for set-coloring Ramsey lower bounds on paths
and stars.

## Main declarations

- `Papers.arxiv_2505_20652.exists_perfectMatching_decomposition_of_isKFactorization`: converts
  any `1`-factorization (`SimpleGraph.IsKFactorization G 1 H`) into a family of pairwise
  edge-disjoint spanning perfect matchings (`SimpleGraph.Subgraph.IsPerfectMatching`) partitioning
  `G.edgeSet`.
- `Papers.arxiv_2505_20652.exists_perfectMatching_decomposition_even`: decomposes the complete
  graph on `Fin (2 * n)` (`1 ≤ n`) into `2 * n - 1` pairwise edge-disjoint perfect matchings.
- `Papers.arxiv_2505_20652.exists_hamiltonianCycle_decomposition_odd`: Walecki's decomposition
  of the complete graph on `Fin (2 * n + 1)` (`1 ≤ n`) into `n` pairwise edge-disjoint Hamiltonian
  cycles, each isomorphic to `SimpleGraph.cycleGraph (2 * n + 1)`.
- `Papers.arxiv_2505_20652.IsMaximalMatching`: edge-maximal matching predicate on
  `SimpleGraph.Subgraph`, with API lemmas `isMaximalMatching_def`, `isMaximalMatching_iff`,
  `IsMaximalMatching.isMatching`, `IsMaximalMatching.eq_of_subset`,
  `isMaximalMatching_of_isPerfectMatching`, and
  `isMaximalMatching_of_verts_eq_compl_singleton`.
- `Papers.arxiv_2505_20652.exists_nearPerfectMatching_decomposition_odd`: decomposes the
  complete graph on `Fin (2 * n + 1)` into `2 * n + 1` pairwise edge-disjoint maximal matchings
  such that the `i`-th matching misses exclusively vertex `i`.
- `Papers.arxiv_2505_20652.exists_matching_edge_partition_top`,
  `Papers.arxiv_2505_20652.subsingleton_incidenceSet_of_isMatching`,
  `Papers.arxiv_2505_20652.encard_incidenceSet_le_one_of_isMatching`,
  `Papers.arxiv_2505_20652.existsUnique_mem_matching_partition_of_ne`: unified `Fin m`-indexed
  matching edge-partition interface for `(⊤ : SimpleGraph (Fin m))` and per-vertex incidence
  bounds.

## Source correspondence

- `main.tex` (`arXiv:2505.20652v1`), `\label{KM}` part (i)
  (lines 165–166): `Papers.arxiv_2505_20652.exists_perfectMatching_decomposition_even`.
- `main.tex` (`arXiv:2505.20652v1`), `\label{KM}` part (ii)
  (lines 165, 168): `Papers.arxiv_2505_20652.exists_hamiltonianCycle_decomposition_odd`.
- `main.tex` (`arXiv:2505.20652v1`), `\label{KM-odd}`
  (lines 171–182): `Papers.arxiv_2505_20652.exists_nearPerfectMatching_decomposition_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_20652

/-! ### Even Complete Graphs: Decomposition into Perfect Matchings -/

section EvenPerfectMatchings

/-- Every `1`-factorization `H : ι → SimpleGraph V` of a simple graph `G` induces a family
`M : ι → G.Subgraph` of pairwise edge-disjoint perfect matchings whose edge sets partition
`G.edgeSet` and whose spanning coercions have supremum `G`. -/
theorem exists_perfectMatching_decomposition_of_isKFactorization {V ι : Type*}
    {G : SimpleGraph V} {H : ι → SimpleGraph V} (hH : G.IsKFactorization 1 H) :
    ∃ M : ι → G.Subgraph,
      (∀ i, (M i).IsPerfectMatching) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = G.edgeSet ∧
        (⨆ i, (M i).spanningCoe) = G := by
  let M : ι → G.Subgraph := fun i ↦ G.toSubgraph (H i) (hH.isKFactor i).le
  have hspan : ∀ i, (M i).spanningCoe = H i := fun i ↦ by
    ext u v
    rfl
  have hedge : ∀ i, (M i).edgeSet = (H i).edgeSet := fun i ↦ by
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe, hspan i]
  refine ⟨M, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
  · obtain ⟨μ, hμ, hμ_eq⟩ := SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor i)
    have hM_eq : M i = hμ.toSubgraph := by
      ext u v
      · simp [M]
      · simp [M, ← hμ_eq]
    rw [hM_eq]
    exact hμ.isPerfectMatching_toSubgraph
  · dsimp only
    rw [hedge i, hedge j]
    exact SimpleGraph.disjoint_edgeSet.mpr (hH.pairwise_disjoint hij)
  · simp_rw [hedge, ← SimpleGraph.edgeSet_iSup, hH.iSup_eq]
  · simp_rw [hspan, hH.iSup_eq]

/-- For every `n ≥ 1`, the complete graph on `Fin (2 * n)` decomposes into `2 * n - 1` pairwise
edge-disjoint perfect matchings covering every edge of `⊤`. -/
theorem exists_perfectMatching_decomposition_even {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Fin (2 * n - 1) → (⊤ : SimpleGraph (Fin (2 * n))).Subgraph,
      (∀ i, (M i).IsPerfectMatching) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = (⊤ : SimpleGraph (Fin (2 * n))).edgeSet ∧
        (⨆ i, (M i).spanningCoe) = (⊤ : SimpleGraph (Fin (2 * n))) := by
  have hcard : Fintype.card (Fin (2 * n)) = 2 * (n - 1) + 2 := by
    rw [Fintype.card_fin]
    omega
  have hfac : (⊤ : SimpleGraph (Fin (2 * n))).IsKFactorable 1 (2 * (n - 1) + 1) :=
    SimpleGraph.isKFactorable_top_of_card_eq_two_mul_add_two hcard
  have hsub : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  rw [hsub] at hfac
  obtain ⟨H, hH⟩ := SimpleGraph.isKFactorable_iff.mp hfac
  exact exists_perfectMatching_decomposition_of_isKFactorization hH

end EvenPerfectMatchings

/-! ### Odd Complete Graphs: Walecki's Hamiltonian-Cycle Decomposition -/

section WaleckiDecomposition

/-- Zig-zag offset in `ZMod (2 * n)` used in Walecki's Hamiltonian-cycle construction:
even steps `2 * k` map to `k` and odd steps `2 * k + 1` map to `2 * n - 1 - k`. -/
private def waleckiZigZag (n t : ℕ) : ZMod (2 * n) :=
  if t % 2 = 0 then ((t / 2 : ℕ) : ZMod (2 * n))
  else ((2 * n - 1 - t / 2 : ℕ) : ZMod (2 * n))

private lemma waleckiZigZag_val_of_even {n t : ℕ} (ht : t < 2 * n)
    (heven : t % 2 = 0) : (waleckiZigZag n t).val = t / 2 := by
  simp only [waleckiZigZag, heven, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by omega)

private lemma waleckiZigZag_val_of_odd {n t : ℕ} (ht : t < 2 * n)
    (hodd : ¬ t % 2 = 0) : (waleckiZigZag n t).val = 2 * n - 1 - t / 2 := by
  simp only [waleckiZigZag, hodd, ↓reduceIte]
  exact ZMod.val_natCast_of_lt (by omega)

private lemma waleckiZigZag_injective {n s t : ℕ}
    (hs : s < 2 * n) (ht : t < 2 * n) (heq : waleckiZigZag n s = waleckiZigZag n t) :
    s = t := by
  have hval : (waleckiZigZag n s).val = (waleckiZigZag n t).val := congrArg ZMod.val heq
  by_cases hs2 : s % 2 = 0 <;> by_cases ht2 : t % 2 = 0
  · rw [waleckiZigZag_val_of_even hs hs2, waleckiZigZag_val_of_even ht ht2] at hval
    omega
  · rw [waleckiZigZag_val_of_even hs hs2, waleckiZigZag_val_of_odd ht ht2] at hval
    omega
  · rw [waleckiZigZag_val_of_odd hs hs2, waleckiZigZag_val_of_even ht ht2] at hval
    omega
  · rw [waleckiZigZag_val_of_odd hs hs2, waleckiZigZag_val_of_odd ht ht2] at hval
    omega

/-- Vertex labeling `Fin (2 * n + 1) → Option (ZMod (2 * n))` for the `i`-th Walecki cycle:
sends the last vertex `2 * n` to `none` and `t < 2 * n` to `some (i + waleckiZigZag n t)`. -/
private def waleckiVertex (n : ℕ) (i : Fin n) (u : Fin (2 * n + 1)) : Option (ZMod (2 * n)) :=
  if u.val < 2 * n then some ((i.val : ZMod (2 * n)) + waleckiZigZag n u.val) else none

private lemma waleckiVertex_of_lt {n : ℕ} (i : Fin n) {u : Fin (2 * n + 1)} (hu : u.val < 2 * n) :
    waleckiVertex n i u = some ((i.val : ZMod (2 * n)) + waleckiZigZag n u.val) := by
  simp only [waleckiVertex, hu, ↓reduceIte]

private lemma waleckiVertex_of_not_lt {n : ℕ} (i : Fin n) {u : Fin (2 * n + 1)}
    (hu : ¬ u.val < 2 * n) : waleckiVertex n i u = none := by
  simp only [waleckiVertex, hu, ↓reduceIte]

private lemma waleckiVertex_injective {n : ℕ} (i : Fin n) :
    Function.Injective (waleckiVertex n i) := by
  intro u v huv
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  by_cases hu : u.val < 2 * n <;> by_cases hv : v.val < 2 * n <;>
    simp only [waleckiVertex, hu, hv, ↓reduceIte] at huv
  · rw [Option.some.injEq, add_left_cancel_iff] at huv
    exact Fin.ext (waleckiZigZag_injective hu hv huv)
  · cases huv
  · cases huv
  · exact Fin.ext (by omega)

/-- Equivalence between `Option (ZMod (2 * n))` and `Fin (2 * n + 1)` when `1 ≤ n`. -/
private def optZModEquivFin {n : ℕ} (hn : 1 ≤ n) : Option (ZMod (2 * n)) ≃ Fin (2 * n + 1) :=
  have : NeZero (2 * n) := ⟨by omega⟩
  (Equiv.optionCongr (ZMod.finEquiv (2 * n)).symm.toEquiv).trans finSuccEquivLast.symm

/-- Permutation of `Fin (2 * n + 1)` realizing the `i`-th Walecki Hamiltonian cycle. -/
private noncomputable def waleckiPerm {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    Fin (2 * n + 1) ≃ Fin (2 * n + 1) :=
  let f : Fin (2 * n + 1) → Fin (2 * n + 1) := optZModEquivFin hn ∘ waleckiVertex n i
  have hf_inj : Function.Injective f :=
    (optZModEquivFin hn).injective.comp (waleckiVertex_injective i)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

/-- Color-decoding invariant on pairs in `Option (ZMod (2 * n))` recovering the cycle index
`i.val` from any edge of the `i`-th Walecki cycle. -/
private def waleckiPairColor (n : ℕ) : Option (ZMod (2 * n)) → Option (ZMod (2 * n)) → ℕ
  | none, none => 0
  | none, some z => z.val % n
  | some z, none => z.val % n
  | some x, some y => (x + y + 1).val / 2

private lemma waleckiPairColor_symm (n : ℕ) (a b : Option (ZMod (2 * n))) :
    waleckiPairColor n a b = waleckiPairColor n b a := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [waleckiPairColor]
  rw [add_comm x y]

private lemma walecki_step_color {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {a b : Fin (2 * n + 1)}
    (hstep : (b - a).val = 1) :
    waleckiPairColor n (waleckiVertex n i a) (waleckiVertex n i b) = i.val := by
  have hi : i.val < n := i.isLt
  have ha_lt : a.val < 2 * n + 1 := a.isLt
  have hb_lt : b.val < 2 * n + 1 := b.isLt
  rcases le_or_gt a.val b.val with hab | hab
  · have hsub : (b - a).val = b.val - a.val := Fin.sub_val_of_le hab
    have hba : b.val = a.val + 1 := by omega
    rcases eq_or_lt_of_le (show a.val + 1 ≤ 2 * n by omega) with hend | hmid
    · have ha_eq : a.val = 2 * n - 1 := by omega
      have hb_eq : b.val = 2 * n := by omega
      have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
      have hzig : waleckiZigZag n (2 * n - 1) = ((n : ℕ) : ZMod (2 * n)) := by
        simp only [waleckiZigZag, hodd, ↓reduceIte]
        congr 1
        omega
      have ha2 : a.val < 2 * n := by omega
      have hb2 : ¬ b.val < 2 * n := by omega
      have hva : waleckiVertex n i a = some (((i.val + n : ℕ) : ZMod (2 * n))) := by
        rw [waleckiVertex_of_lt i ha2, ha_eq, hzig, Nat.cast_add]
      have hvb : waleckiVertex n i b = none := waleckiVertex_of_not_lt i hb2
      rw [hva, hvb]
      simp only [waleckiPairColor]
      rw [ZMod.val_natCast_of_lt (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have ha2 : a.val < 2 * n := by omega
      have hb2 : b.val < 2 * n := by omega
      have hva : waleckiVertex n i a = some ((i.val : ZMod (2 * n)) + waleckiZigZag n a.val) :=
        waleckiVertex_of_lt i ha2
      have hvb : waleckiVertex n i b =
          some ((i.val : ZMod (2 * n)) + waleckiZigZag n (a.val + 1)) := by
        rw [waleckiVertex_of_lt i hb2, hba]
      rw [hva, hvb]
      simp only [waleckiPairColor]
      by_cases heven : a.val % 2 = 0
      · have hodd : ¬ (a.val + 1) % 2 = 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 := by omega
        have hsum :
            ((i.val : ZMod (2 * n)) + waleckiZigZag n a.val) +
              ((i.val : ZMod (2 * n)) + waleckiZigZag n (a.val + 1)) + 1 =
              ((2 * i.val : ℕ) : ZMod (2 * n)) := by
          simp only [waleckiZigZag, heven, hodd, ↓reduceIte, hdiv]
          have h1 :
              ((a.val / 2 : ℕ) : ZMod (2 * n)) +
                ((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n)) + 1 =
                ((2 * n : ℕ) : ZMod (2 * n)) := by
            rw [← Nat.cast_add, ← Nat.cast_add_one]
            congr 1
            omega
          calc
            ((i.val : ZMod (2 * n)) + ((a.val / 2 : ℕ) : ZMod (2 * n))) +
                ((i.val : ZMod (2 * n)) + ((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n))) + 1 =
                ((2 * i.val : ℕ) : ZMod (2 * n)) +
                  (((a.val / 2 : ℕ) : ZMod (2 * n)) +
                    ((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n)) + 1) := by
              push_cast
              ring
            _ = ((2 * i.val : ℕ) : ZMod (2 * n)) + 0 := by rw [h1, ZMod.natCast_self]
            _ = ((2 * i.val : ℕ) : ZMod (2 * n)) := add_zero _
        rw [hsum, ZMod.val_natCast_of_lt (by omega)]
        omega
      · have heven1 : (a.val + 1) % 2 = 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 + 1 := by omega
        have hsum :
            ((i.val : ZMod (2 * n)) + waleckiZigZag n a.val) +
              ((i.val : ZMod (2 * n)) + waleckiZigZag n (a.val + 1)) + 1 =
              ((2 * i.val + 1 : ℕ) : ZMod (2 * n)) := by
          simp only [waleckiZigZag, heven, heven1, ↓reduceIte, hdiv]
          have h1 :
              ((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n)) +
                ((a.val / 2 + 1 : ℕ) : ZMod (2 * n)) =
                ((2 * n : ℕ) : ZMod (2 * n)) := by
            rw [← Nat.cast_add]
            congr 1
            omega
          calc
            ((i.val : ZMod (2 * n)) + ((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n))) +
                ((i.val : ZMod (2 * n)) + ((a.val / 2 + 1 : ℕ) : ZMod (2 * n))) + 1 =
                ((2 * i.val + 1 : ℕ) : ZMod (2 * n)) +
                  (((2 * n - 1 - a.val / 2 : ℕ) : ZMod (2 * n)) +
                    ((a.val / 2 + 1 : ℕ) : ZMod (2 * n))) := by
              push_cast
              ring
            _ = ((2 * i.val + 1 : ℕ) : ZMod (2 * n)) + 0 := by rw [h1, ZMod.natCast_self]
            _ = ((2 * i.val + 1 : ℕ) : ZMod (2 * n)) := add_zero _
        rw [hsum, ZMod.val_natCast_of_lt (by omega)]
        omega
  · have hlt_fin : b < a := Fin.lt_def.mpr hab
    have hsub : (b - a).val = 2 * n + 1 + b.val - a.val := Fin.coe_sub_iff_lt.mpr hlt_fin
    have ha_eq : a.val = 2 * n := by omega
    have hb_eq : b.val = 0 := by omega
    have ha2 : ¬ a.val < 2 * n := by omega
    have hb2 : b.val < 2 * n := by omega
    have hva : waleckiVertex n i a = none := waleckiVertex_of_not_lt i ha2
    have hvb : waleckiVertex n i b = some ((i.val : ZMod (2 * n))) := by
      rw [waleckiVertex_of_lt i hb2, hb_eq]
      simp [waleckiZigZag]
    rw [hva, hvb]
    simp only [waleckiPairColor]
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact Nat.mod_eq_of_lt hi

private lemma card_edgeFinset_cycleGraph_odd {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.cycleGraph (2 * n + 1)).edgeFinset.card = 2 * n + 1 := by
  have hdeg : ∀ v : Fin (2 * n + 1), (SimpleGraph.cycleGraph (2 * n + 1)).degree v = 2 := by
    intro v
    have h3 : 2 * n + 1 = (2 * n - 2) + 3 := by omega
    revert v
    rw [h3]
    intro v
    exact SimpleGraph.cycleGraph_degree_three_le
  have hsum := (SimpleGraph.cycleGraph (2 * n + 1)).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma card_edgeFinset_top_odd (n : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeFinset.card = n * (2 * n + 1) := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel]
  have hmul : (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

/-- Walecki's theorem: for every `n ≥ 1`, the complete graph on `Fin (2 * n + 1)` decomposes into
`n` pairwise edge-disjoint Hamiltonian cycles, each graph-isomorphic to
`SimpleGraph.cycleGraph (2 * n + 1)`. -/
theorem exists_hamiltonianCycle_decomposition_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ H : Fin n → SimpleGraph (Fin (2 * n + 1)),
      (∀ i, (H i).IsHamiltonian ∧ Nonempty (H i ≃g SimpleGraph.cycleGraph (2 * n + 1))) ∧
        Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
        Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
        (⨆ i, H i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) ∧
        (⋃ i, (H i).edgeSet) = (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeSet := by
  classical
  let H : Fin n → SimpleGraph (Fin (2 * n + 1)) := fun i ↦
    (SimpleGraph.cycleGraph (2 * n + 1)).map (waleckiPerm hn i).toEmbedding
  have hiso : ∀ i : Fin n, SimpleGraph.cycleGraph (2 * n + 1) ≃g H i := fun i ↦
    { toEquiv := waleckiPerm hn i
      map_rel_iff' := SimpleGraph.map_adj_apply }
  have hham : ∀ i : Fin n, (H i).IsHamiltonian := fun i ↦ by
    have hcard3 : 3 ≤ Fintype.card (Fin (2 * n + 1)) := by rw [Fintype.card_fin]; omega
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard3, Fintype.card_fin]
    exact ⟨(hiso i).toCopy⟩
  have hcolor : ∀ (i : Fin n) {x y : Fin (2 * n + 1)}, (H i).Adj x y →
      waleckiPairColor n ((optZModEquivFin hn).symm x) ((optZModEquivFin hn).symm y) = i.val := by
    intro i x y hxy
    obtain ⟨a, b, hab, rfl, rfl⟩ :=
      ((SimpleGraph.cycleGraph (2 * n + 1)).map_adj (waleckiPerm hn i).toEmbedding x y).mp hxy
    simp only [Equiv.toEmbedding_apply]
    have hwa : (optZModEquivFin hn).symm (waleckiPerm hn i a) = waleckiVertex n i a :=
      (optZModEquivFin hn).symm_apply_apply (waleckiVertex n i a)
    have hwb : (optZModEquivFin hn).symm (waleckiPerm hn i b) = waleckiVertex n i b :=
      (optZModEquivFin hn).symm_apply_apply (waleckiVertex n i b)
    rw [hwa, hwb]
    rcases (SimpleGraph.cycleGraph_adj'.mp hab) with h1 | h2
    · rw [waleckiPairColor_symm]
      exact walecki_step_color hn i h1
    · exact walecki_step_color hn i h2
  have hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (H i) (H j)) := by
    intro i j hij
    rw [SimpleGraph.disjoint_left]
    intro x y hi hj
    exact hij (Fin.ext ((hcolor i hi).symm.trans (hcolor j hj)))
  have hdisj_edge : Pairwise (fun i j : Fin n ↦ Disjoint (H i).edgeSet (H j).edgeSet) :=
    fun i j hij ↦ SimpleGraph.disjoint_edgeSet.mpr (hdisj hij)
  have hcard_H : ∀ i : Fin n, (H i).edgeFinset.card = 2 * n + 1 := fun i ↦ by
    have heq : (H i).edgeFinset.card = (SimpleGraph.cycleGraph (2 * n + 1)).edgeFinset.card := by
      simp only [SimpleGraph.edgeFinset, Set.toFinset_card]
      exact Fintype.card_congr (hiso i).mapEdgeSet.symm
    exact heq.trans (card_edgeFinset_cycleGraph_odd hn)
  have hsup : (⨆ i, H i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
    let U : Finset (Sym2 (Fin (2 * n + 1))) := Finset.univ.biUnion fun i ↦ (H i).edgeFinset
    have hU_sub : U ⊆ (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeFinset := by
      intro e he
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp he
      rw [SimpleGraph.mem_edgeFinset] at hi ⊢
      exact SimpleGraph.edgeSet_mono le_top hi
    have hU_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i ↦ (H i).edgeFinset) := by
      intro i _ j _ hij
      change Disjoint (H i).edgeFinset (H j).edgeFinset
      rw [← Finset.disjoint_coe, SimpleGraph.coe_edgeFinset, SimpleGraph.coe_edgeFinset]
      exact hdisj_edge hij
    have hU_card : U.card = (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeFinset.card := by
      rw [Finset.card_biUnion hU_disj, card_edgeFinset_top_odd]
      simp [hcard_H, Finset.sum_const, smul_eq_mul]
    have hU_eq : U = (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeFinset :=
      Finset.eq_of_subset_of_card_le hU_sub hU_card.ge
    ext x y
    rw [SimpleGraph.iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ hi.ne, fun hxy ↦ ?_⟩
    have hmem : s(x, y) ∈ (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr hxy
    rw [← hU_eq] at hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨i, SimpleGraph.mem_edgeFinset.mp hi⟩
  refine ⟨H, fun i ↦ ⟨hham i, ⟨(hiso i).symm⟩⟩, hdisj, hdisj_edge, hsup, ?_⟩
  rw [← SimpleGraph.edgeSet_iSup, hsup]

end WaleckiDecomposition

/-! ### Odd Complete Graphs: Near-Perfect Maximal-Matching Decomposition -/

section OddMaximalMatchings

/-- A subgraph `M : G.Subgraph` is an **edge-maximal matching** if `M.IsMatching` holds and no
matching `M' : G.Subgraph` strictly extends `M.edgeSet`. -/
@[expose]
def IsMaximalMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M.edgeSet ⊆ M'.edgeSet → M'.edgeSet = M.edgeSet

/-- Definitional expansion of `IsMaximalMatching`. -/
theorem isMaximalMatching_def {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    IsMaximalMatching M =
      (M.IsMatching ∧
        ∀ M' : G.Subgraph, M'.IsMatching → M.edgeSet ⊆ M'.edgeSet → M'.edgeSet = M.edgeSet) :=
  rfl

/-- Logical characterization of `IsMaximalMatching`. -/
@[simp, grind =]
theorem isMaximalMatching_iff {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} :
    IsMaximalMatching M ↔
      M.IsMatching ∧
        ∀ M' : G.Subgraph, M'.IsMatching → M.edgeSet ⊆ M'.edgeSet → M'.edgeSet = M.edgeSet :=
  Iff.rfl

/-- Every maximal matching is a matching. -/
theorem IsMaximalMatching.isMatching {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : IsMaximalMatching M) : M.IsMatching :=
  hM.1

/-- If `M` is an edge-maximal matching and `M'` is a matching whose edge set contains `M.edgeSet`,
then `M' = M` as subgraphs. -/
theorem IsMaximalMatching.eq_of_subset {V : Type*} {G : SimpleGraph V} {M M' : G.Subgraph}
    (hM : IsMaximalMatching M) (hM' : M'.IsMatching) (hsub : M.edgeSet ⊆ M'.edgeSet) :
    M' = M :=
  SimpleGraph.Subgraph.IsMatching.injOn_edgeSet hM' hM.1 (hM.2 M' hM' hsub)

/-- Every perfect matching of a simple graph is an edge-maximal matching. -/
theorem isMaximalMatching_of_isPerfectMatching {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : IsMaximalMatching M := by
  refine ⟨hM.1, fun M' hM' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
  intro e he
  induction e using Sym2.ind with | h u v =>
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he ⊢
  obtain ⟨w, huw, -⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) u
  have huw' : M'.Adj u w :=
    SimpleGraph.Subgraph.mem_edgeSet.mp (hsub (SimpleGraph.Subgraph.mem_edgeSet.mpr huw))
  have hvw : v = w := hM'.eq_of_adj_left he huw'
  exact hvw ▸ huw

/-- Any matching `M : G.Subgraph` whose vertex set misses at most one vertex (`M.verts = {v}ᶜ`)
is an edge-maximal matching, since every edge of `G` has at least one endpoint in `{v}ᶜ`. -/
theorem isMaximalMatching_of_verts_eq_compl_singleton {V : Type*} {G : SimpleGraph V}
    {M : G.Subgraph} {v : V} (hM : M.IsMatching) (hverts : M.verts = {v}ᶜ) :
    IsMaximalMatching M := by
  refine ⟨hM, fun M' hM' hsub ↦ Set.Subset.antisymm ?_ hsub⟩
  intro e he
  induction e using Sym2.ind with | h x y =>
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he ⊢
  by_cases hxv : x = v
  · have hyv : y ≠ v := fun h ↦ he.ne (hxv.trans h.symm)
    have hy_mem : y ∈ M.verts := by simp [hverts, hyv]
    obtain ⟨w, hyw, -⟩ := hM hy_mem
    have hyw' : M'.Adj y w :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hsub (SimpleGraph.Subgraph.mem_edgeSet.mpr hyw))
    have hxw : x = w := hM'.eq_of_adj_left he.symm hyw'
    exact (hxw ▸ hyw).symm
  · have hx_mem : x ∈ M.verts := by simp [hverts, hxv]
    obtain ⟨w, hxw, -⟩ := hM hx_mem
    have hxw' : M'.Adj x w :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hsub (SimpleGraph.Subgraph.mem_edgeSet.mpr hxw))
    have hyw : y = w := hM'.eq_of_adj_left he hxw'
    exact hyw ▸ hxw

private lemma zmod_odd_mul_two_cancel {n : ℕ} {a b : ZMod (2 * n + 1)}
    (h : (2 : ZMod (2 * n + 1)) * a = (2 : ZMod (2 * n + 1)) * b) : a = b := by
  have hinv : ((n + 1 : ℕ) : ZMod (2 * n + 1)) * 2 = 1 := by
    have hcast :
        ((n + 1 : ℕ) : ZMod (2 * n + 1)) * 2 = ((2 * n + 1 + 1 : ℕ) : ZMod (2 * n + 1)) := by
      push_cast
      ring
    rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  calc
    a = 1 * a := (one_mul a).symm
    _ = (((n + 1 : ℕ) : ZMod (2 * n + 1)) * 2) * a := by rw [hinv]
    _ = ((n + 1 : ℕ) : ZMod (2 * n + 1)) * (2 * a) := by rw [mul_assoc]
    _ = ((n + 1 : ℕ) : ZMod (2 * n + 1)) * (2 * b) := by rw [h]
    _ = (((n + 1 : ℕ) : ZMod (2 * n + 1)) * 2) * b := by rw [← mul_assoc]
    _ = 1 * b := by rw [hinv]
    _ = b := one_mul b

/-- The `i`-th near-perfect matching of `(⊤ : SimpleGraph (Fin (2 * n + 1)))`, pairing distinct
vertices `u, v ≠ i` whenever `u + v ≡ 2 * i (mod 2 * n + 1)`. -/
private def nearPerfectMatching (n : ℕ) (i : Fin (2 * n + 1)) :
    (⊤ : SimpleGraph (Fin (2 * n + 1))).Subgraph where
  verts := {i}ᶜ
  Adj u v :=
    u ≠ v ∧ (u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1)) = 2 * (i.val : ZMod (2 * n + 1))
  adj_sub h := h.1
  edge_vert {u v} h := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    apply h.1
    have hv : (v.val : ZMod (2 * n + 1)) = (u.val : ZMod (2 * n + 1)) := by
      calc
        (v.val : ZMod (2 * n + 1)) =
            ((u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1))) -
              (u.val : ZMod (2 * n + 1)) := by ring
        _ = 2 * (u.val : ZMod (2 * n + 1)) - (u.val : ZMod (2 * n + 1)) := by rw [h.2]
        _ = (u.val : ZMod (2 * n + 1)) := by ring
    have hv_val : v.val = u.val := by
      rw [← ZMod.val_natCast_of_lt v.isLt, hv, ZMod.val_natCast_of_lt u.isLt]
    exact (Fin.ext hv_val).symm
  symm.symm u v h :=
    ⟨h.1.symm, (add_comm (v.val : ZMod (2 * n + 1)) (u.val : ZMod (2 * n + 1))).trans h.2⟩

private lemma isMatching_nearPerfectMatching (n : ℕ) (i : Fin (2 * n + 1)) :
    (nearPerfectMatching n i).IsMatching := by
  intro u hu
  simp only [nearPerfectMatching, Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  let z : ZMod (2 * n + 1) := 2 * (i.val : ZMod (2 * n + 1)) - (u.val : ZMod (2 * n + 1))
  let w : Fin (2 * n + 1) := ⟨z.val, z.val_lt⟩
  have hw_cast : (w.val : ZMod (2 * n + 1)) = z := ZMod.natCast_zmod_val z
  have huw_ne : u ≠ w := by
    intro hEq
    apply hu
    have hcast : (u.val : ZMod (2 * n + 1)) = z := by rw [← hw_cast, hEq]
    have h2 : (2 : ZMod (2 * n + 1)) * (u.val : ZMod (2 * n + 1)) =
        (2 : ZMod (2 * n + 1)) * (i.val : ZMod (2 * n + 1)) := by
      calc
        (2 : ZMod (2 * n + 1)) * (u.val : ZMod (2 * n + 1)) =
            (u.val : ZMod (2 * n + 1)) + (u.val : ZMod (2 * n + 1)) := by ring
        _ = z + (u.val : ZMod (2 * n + 1)) := by rw [hcast]
        _ = (2 : ZMod (2 * n + 1)) * (i.val : ZMod (2 * n + 1)) := by dsimp [z]; ring
    have hui := zmod_odd_mul_two_cancel h2
    have hval : u.val = i.val := by
      rw [← ZMod.val_natCast_of_lt u.isLt, hui, ZMod.val_natCast_of_lt i.isLt]
    exact Fin.ext hval
  refine ⟨w, ⟨huw_ne, ?_⟩, fun y hy ↦ ?_⟩
  · rw [hw_cast]
    dsimp [z]
    ring
  · have hy_cast : (y.val : ZMod (2 * n + 1)) = z := by
      calc
        (y.val : ZMod (2 * n + 1)) =
            ((u.val : ZMod (2 * n + 1)) + (y.val : ZMod (2 * n + 1))) -
              (u.val : ZMod (2 * n + 1)) := by ring
        _ = 2 * (i.val : ZMod (2 * n + 1)) - (u.val : ZMod (2 * n + 1)) := by rw [hy.2]
        _ = z := rfl
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt y.isLt, hy_cast]

/-- For every `n : ℕ`, the complete graph on `Fin (2 * n + 1)` decomposes into `2 * n + 1`
pairwise edge-disjoint maximal matchings such that the `i`-th matching leaves uncovered
exclusively vertex `i`. -/
theorem exists_nearPerfectMatching_decomposition_odd (n : ℕ) :
    ∃ M : Fin (2 * n + 1) → (⊤ : SimpleGraph (Fin (2 * n + 1))).Subgraph,
      (∀ i, IsMaximalMatching (M i)) ∧
        (∀ i, (M i).verts = {i}ᶜ) ∧
        (∀ i, (M i).support = {i}ᶜ) ∧
        (∀ i v, v ∈ (M i).support ↔ v ≠ i) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeSet ∧
        (⨆ i, (M i).spanningCoe) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let M := nearPerfectMatching n
  have hmatch : ∀ i, (M i).IsMatching := isMatching_nearPerfectMatching n
  have hverts : ∀ i, (M i).verts = {i}ᶜ := fun _ ↦ rfl
  have hmax : ∀ i, IsMaximalMatching (M i) := fun i ↦
    isMaximalMatching_of_verts_eq_compl_singleton (hmatch i) (hverts i)
  have hsupp : ∀ i, (M i).support = {i}ᶜ := fun i ↦ (hmatch i).support_eq_verts
  have hdisj : Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hi hj
    induction e using Sym2.ind with | h u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet] at hi hj
    have h2 : (2 : ZMod (2 * n + 1)) * (i.val : ZMod (2 * n + 1)) =
        (2 : ZMod (2 * n + 1)) * (j.val : ZMod (2 * n + 1)) :=
      hi.2.symm.trans hj.2
    have hij_cast := zmod_odd_mul_two_cancel h2
    apply hij
    apply Fin.ext
    rw [← ZMod.val_natCast_of_lt i.isLt, hij_cast, ZMod.val_natCast_of_lt j.isLt]
  have hiSup : (⨆ i, (M i).spanningCoe) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
    refine le_antisymm (iSup_le fun i ↦ (M i).spanningCoe_le) fun u v huv ↦ ?_
    rw [SimpleGraph.iSup_adj]
    let k_z : ZMod (2 * n + 1) :=
      ((n + 1 : ℕ) : ZMod (2 * n + 1)) * ((u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1)))
    let k : Fin (2 * n + 1) := ⟨k_z.val, k_z.val_lt⟩
    refine ⟨k, huv, ?_⟩
    have hk_cast : (k.val : ZMod (2 * n + 1)) = k_z := ZMod.natCast_zmod_val k_z
    have hinv : (2 : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1)) = 1 := by
      have hcast :
          (2 : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1)) =
            ((2 * n + 1 + 1 : ℕ) : ZMod (2 * n + 1)) := by
        push_cast
        ring
      rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [hk_cast]
    calc
      (u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1)) =
          1 * ((u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1))) := (one_mul _).symm
      _ = (2 * ((n + 1 : ℕ) : ZMod (2 * n + 1))) *
            ((u.val : ZMod (2 * n + 1)) + (v.val : ZMod (2 * n + 1))) := by rw [hinv]
      _ = 2 * k_z := by dsimp [k_z]; ring
  have hedge : (⋃ i, (M i).edgeSet) = (⊤ : SimpleGraph (Fin (2 * n + 1))).edgeSet := by
    have h1 : ∀ i, (M i).edgeSet = (M i).spanningCoe.edgeSet := fun _ ↦ rfl
    simp_rw [h1, ← SimpleGraph.edgeSet_iSup, hiSup]
  exact ⟨M, hmax, hverts, hsupp, fun i v ↦ by simp [hsupp i], hdisj, hedge, hiSup⟩

end OddMaximalMatchings

/-! ### Unified Complete-Graph Matching Edge-Partition Interface -/

section MatchingPartitionInterface

/-- For every `m : ℕ`, the complete graph on `Fin m` admits a family of `m` pairwise edge-disjoint
matchings whose edge sets partition `(⊤ : SimpleGraph (Fin m)).edgeSet` (and whose spanning
coercions have supremum `⊤`). -/
theorem exists_matching_edge_partition_top (m : ℕ) :
    ∃ M : Fin m → (⊤ : SimpleGraph (Fin m)).Subgraph,
      (∀ i, (M i).IsMatching) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = (⊤ : SimpleGraph (Fin m)).edgeSet ∧
        (⨆ i, (M i).spanningCoe) = (⊤ : SimpleGraph (Fin m)) := by
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
      · ext e
        induction e using Sym2.ind with | h u _ =>
        exact Fin.elim0 u
      · ext u
        exact Fin.elim0 u
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hm_eq : n + n = 2 * n := (two_mul n).symm
      rw [hm_eq]
      obtain ⟨M₀, hM₀_perf, hM₀_disj, hM₀_edge, hM₀_sup⟩ :=
        exists_perfectMatching_decomposition_even hn
      let M : Fin (2 * n) → (⊤ : SimpleGraph (Fin (2 * n))).Subgraph := fun i ↦
        if hi : i.val < 2 * n - 1 then M₀ ⟨i.val, hi⟩ else ⊥
      refine ⟨M, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
      · dsimp only [M]
        split_ifs with hi
        · exact (hM₀_perf ⟨i.val, hi⟩).1
        · intro v hv
          exact False.elim hv
      · dsimp only [M]
        split_ifs with hi hj hj
        · refine hM₀_disj ?_
          intro heq
          exact hij (Fin.ext (Fin.mk.inj heq))
        · simp
        · simp
        · simp
      · apply Set.Subset.antisymm
        · exact Set.iUnion_subset fun i ↦ (M i).edgeSet_subset
        · rw [← hM₀_edge]
          refine Set.iUnion_subset fun k ↦ ?_
          refine Set.subset_iUnion_of_subset ⟨k.val, by omega⟩ ?_
          simp only [M, k.isLt, ↓reduceDIte, subset_rfl]
      · refine le_antisymm (iSup_le fun i ↦ (M i).spanningCoe_le) fun u v huv ↦ ?_
        have huv' : (⨆ k, (M₀ k).spanningCoe).Adj u v := hM₀_sup.symm ▸ huv
        obtain ⟨k, hk⟩ := SimpleGraph.iSup_adj.mp huv'
        refine SimpleGraph.iSup_adj.mpr ⟨⟨k.val, by omega⟩, ?_⟩
        simpa only [M, k.isLt, ↓reduceDIte] using hk
  · obtain ⟨M, hmax, -, -, -, hdisj, hedge, hsup⟩ := exists_nearPerfectMatching_decomposition_odd n
    exact ⟨M, fun i ↦ (hmax i).isMatching, hdisj, hedge, hsup⟩

/-- Every matching `M : G.Subgraph` contains at most one edge incident to any vertex `v : V`,
expressed as `Set.Subsingleton (M.incidenceSet v)`. -/
theorem subsingleton_incidenceSet_of_isMatching {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v : V) : (M.incidenceSet v).Subsingleton := by
  rintro e₁ ⟨he₁, hv₁⟩ e₂ ⟨he₂, hv₂⟩
  obtain ⟨w₁, rfl⟩ : ∃ w₁, s(v, w₁) = e₁ := ⟨Sym2.Mem.other hv₁, Sym2.other_spec hv₁⟩
  obtain ⟨w₂, rfl⟩ : ∃ w₂, s(v, w₂) = e₂ := ⟨Sym2.Mem.other hv₂, Sym2.other_spec hv₂⟩
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he₁ he₂
  rw [hM.eq_of_adj_left he₁ he₂]

/-- For any matching `M : G.Subgraph` and vertex `v : V`, the incidence set `M.incidenceSet v`
has extended cardinality at most `1`. -/
theorem encard_incidenceSet_le_one_of_isMatching {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v : V) : (M.incidenceSet v).encard ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (subsingleton_incidenceSet_of_isMatching hM v)

/-- Given a family of pairwise edge-disjoint matchings `M : ι → (⊤ : SimpleGraph V).Subgraph`
covering `(⊤ : SimpleGraph V).edgeSet`, every pair of distinct vertices `u ≠ v` is adjacent in a
unique matching `M i`, and for each fixed vertex `v` distinct neighbors belong to distinct
matchings. -/
theorem existsUnique_mem_matching_partition_of_ne {V ι : Type*}
    {M : ι → (⊤ : SimpleGraph V).Subgraph}
    (hM : ∀ i, (M i).IsMatching)
    (hdisj : Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet))
    (hcov : (⋃ i, (M i).edgeSet) = (⊤ : SimpleGraph V).edgeSet) :
    (∀ {u v : V}, u ≠ v → ∃! i : ι, (M i).Adj u v) ∧
      ∀ (i : ι) {v w₁ w₂ : V}, (M i).Adj v w₁ → (M i).Adj v w₂ → w₁ = w₂ := by
  refine ⟨fun {u v} huv ↦ ?_, fun i {v w₁ w₂} hw₁ hw₂ ↦ (hM i).eq_of_adj_left hw₁ hw₂⟩
  have hmem : s(u, v) ∈ (⋃ i, (M i).edgeSet) := by
    rw [hcov]
    exact huv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hj hi

end MatchingPartitionInterface

end Papers.arxiv_2505_20652
