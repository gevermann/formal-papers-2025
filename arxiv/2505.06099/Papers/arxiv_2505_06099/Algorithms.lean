module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Hamed-Labbafian, Mostafa Tavakoli,
   Mojgan Afkhami, Sandi Klavžar, "Packing chromatic number of unitary Cayley graphs of $\Bbb Z_n$
   and algorithmic approaches to it", arXiv:2505.06099 (v1), https://arxiv.org/abs/2505.06099v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Basic
public import Papers.arxiv_2505_06099.PackingColoring

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fitness Calculation, Local Search, and Genetic Algorithms for Packing Coloring

This module formalizes under standard Lean axioms the fitness calculation procedure, the
single-vertex-flip local search metaheuristic, and the population-based genetic algorithm for
packing $k$-colorings from `arXiv:2505.06099v1`:

1. **Conflict sets and fitness calculation (`colorConflictSym2Set`, `conflictSym2Set`,
   `conflictCount`, `coloringFitness`)**: unordered per-color and total conflict sets of distinct
   monochromatic pairs at extended distance at most $i$, fiberwise summation over color classes
   $I_c = \sum_{i=1}^k |\{\{u, v\} \subseteq V(G) : u \ne v,\, c(u) = c(v) = i,\,
   \mathrm{d}_G(u, v) \le i\}|$, double-counting via ordered distinct conflicting pairs, rational
   fitness $c_{\mathrm{fitness}} = \frac{1}{1 + I_c} \in (0, 1]$, strict antitonicity in
   conflicts, and soundness ($c_{\mathrm{fitness}} = 1 \leftrightarrow \mathrm{IsPackingColoring}$).
2. **Local search (`singleVertexNeighborhood`, `localSearchWith`, `localSearch`)**: the
   Hamming-distance-$1$ neighborhood $N_c$ of cardinality $|V| \cdot (k - 1)$, iterative
   best-neighbor search with early termination at fitness $1$, immediate fixed-point return on
   valid packing colorings, best-fitness monotonicity across arbitrary iteration budgets,
   single-step recovery whenever $N_c$ contains a valid packing coloring, soundness, and a concrete
   nontrivial witness on $P_3$ ($k = 2$).
3. **Genetic operators and elitist genetic algorithm (`missingColors`, `crossover1`, `crossover2`,
   `mutateSwap`, `geneticSelectNext`, `geneticStep`, `geneticRun`)**: missing-color substitution
   crossover, two-vertex color-transfer crossover, two-vertex color-swap mutation, descending
   fitness merge-sort truncation, population-size invariance, elitist best-fitness monotonicity
   across generations, exact soundness, and a concrete nontrivial witness on $P_4$ ($k = 3$).

## Main declarations

* **Fitness calculation**: `Papers.arxiv_2505_06099.colorConflictSym2Set`,
  `Papers.arxiv_2505_06099.conflictSym2Set`, `Papers.arxiv_2505_06099.conflictCount`,
  `Papers.arxiv_2505_06099.conflictCount_eq_sum_colors`,
  `Papers.arxiv_2505_06099.two_mul_conflictCount_eq_ncard_ordered`,
  `Papers.arxiv_2505_06099.conflictCount_eq_zero_iff`,
  `Papers.arxiv_2505_06099.coloringFitness`,
  `Papers.arxiv_2505_06099.coloringFitness_eq_one_iff`,
  `Papers.arxiv_2505_06099.coloringFitness_lt_coloringFitness_iff`.
* **Local search**: `Papers.arxiv_2505_06099.singleVertexNeighborhood`,
  `Papers.arxiv_2505_06099.mem_singleVertexNeighborhood_iff_update`,
  `Papers.arxiv_2505_06099.ncard_singleVertexNeighborhood`,
  `Papers.arxiv_2505_06099.localSearchWith`, `Papers.arxiv_2505_06099.localSearch`,
  `Papers.arxiv_2505_06099.localSearch_eq_init_of_isPackingColoring`,
  `Papers.arxiv_2505_06099.coloringFitness_le_localSearch`,
  `Papers.arxiv_2505_06099.coloringFitness_localSearch_eq_one_iff`,
  `Papers.arxiv_2505_06099.localSearch_pathGraph_three_eq_opt`.
* **Genetic algorithm**: `Papers.arxiv_2505_06099.missingColors`,
  `Papers.arxiv_2505_06099.crossover1`, `Papers.arxiv_2505_06099.crossover2`,
  `Papers.arxiv_2505_06099.mutateSwap`, `Papers.arxiv_2505_06099.geneticSelectNext`,
  `Papers.arxiv_2505_06099.geneticStep`, `Papers.arxiv_2505_06099.geneticRun`,
  `Papers.arxiv_2505_06099.length_geneticSelectNext_of_le`,
  `Papers.arxiv_2505_06099.exists_mem_geneticSelectNext_le_coloringFitness`,
  `Papers.arxiv_2505_06099.coloringFitness_le_geneticRun`,
  `Papers.arxiv_2505_06099.coloringFitness_geneticRun_eq_one_iff`,
  `Papers.arxiv_2505_06099.head?_geneticSelectNext_pathGraph_four`.

## Source correspondence

Corresponds to `pc-Cayley-algorithms-submit.tex`
(`arXiv:2505.06099v1`), Section 3 (`\label{sec:algorithms}`, lines 213–349):

* Section 3.1 (line 224) & Algorithm 2 (`\label{alg2}`, lines 285–301): conflict count $I_c$ and
  fitness $c_{\mathrm{fitness}} = \frac{1}{1 + I_c}$ (`colorConflictSym2Set`, `conflictSym2Set`,
  `conflictCount`, `coloringFitness`).
* Sections 3.1–3.2 & Algorithm 1 (`\label{alg1}`, lines 220–283): single-vertex neighborhood $N_c$
  and local search (`singleVertexNeighborhood`, `localSearchWith`, `localSearch`).
* Section 3.3 & Algorithm 3 (`\label{alg3}`, lines 304–349): Crossover 1 (`missingColors`,
  `crossover1`), Crossover 2 (`crossover2`), mutation (`mutateSwap`), elitist selection
  (`geneticSelectNext`), and iterative genetic optimization (`geneticStep`, `geneticRun`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_06099

/-! ### 1. Conflict Sets and Conflict Counting (Section 3.1 & Algorithm 2) -/

section ConflictSets

variable {V : Type*}

/-- Unordered conflicting vertex pairs of color `i` under `c : V → Fin k`: unordered pairs
`s(u, v)` with `u ≠ v`, `c u = i`, `c v = i`, and `G.edist u v ≤ i.val + 1`. -/
def colorConflictSym2Set (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (i : Fin k) :
    Set (Sym2 V) :=
  {e : Sym2 V |
    ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ c u = i ∧ c v = i ∧ G.edist u v ≤ (i.val + 1 : ℕ∞)}

/-- Definitional unfolding of `colorConflictSym2Set`. -/
theorem colorConflictSym2Set_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (i : Fin k) :
    colorConflictSym2Set G c i =
      {e : Sym2 V | ∃ u v : V,
        e = s(u, v) ∧ u ≠ v ∧ c u = i ∧ c v = i ∧ G.edist u v ≤ (i.val + 1 : ℕ∞)} := rfl

/-- Characterization of when `s(u, v)` belongs to `colorConflictSym2Set G c i`. -/
@[simp, grind =]
theorem mk_mem_colorConflictSym2Set_iff {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} {i : Fin k}
    {u v : V} :
    s(u, v) ∈ colorConflictSym2Set G c i ↔
      u ≠ v ∧ c u = i ∧ c v = i ∧ G.edist u v ≤ (i.val + 1 : ℕ∞) := by
  refine ⟨?_, fun ⟨hne, hcu, hcv, hed⟩ ↦ ⟨u, v, rfl, hne, hcu, hcv, hed⟩⟩
  rintro ⟨u', v', heq, hne, hcu', hcv', hed⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hne, hcu', hcv', hed⟩
  · exact ⟨hne.symm, hcv', hcu', by rwa [SimpleGraph.edist_comm]⟩

/-- Per-color conflict sets for distinct colors are disjoint. -/
theorem pairwiseDisjoint_colorConflictSym2Set (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    Pairwise fun i j : Fin k ↦
      Disjoint (colorConflictSym2Set G c i) (colorConflictSym2Set G c j) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun e hei hej ↦ ?_
  obtain ⟨u, v, rfl, -, hcu, -, -⟩ := hei
  exact hij (hcu.symm.trans (mk_mem_colorConflictSym2Set_iff.mp hej).2.1)

/-- Color `i` has no unordered conflicts iff `c ⁻¹' {i}` is an `(i.val + 1)`-packing in `G`. -/
theorem colorConflictSym2Set_eq_empty_iff {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    {i : Fin k} :
    colorConflictSym2Set G c i = ∅ ↔ IsIPacking G (i.val + 1) (c ⁻¹' {i}) := by
  rw [Set.eq_empty_iff_forall_notMem, isIPacking_iff_lt_edist]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h e he ↦ ?_⟩
  · by_contra! hle
    have hle' : G.edist u v ≤ (i.val + 1 : ℕ∞) := by simpa [Nat.cast_add] using hle
    exact h s(u, v) (mk_mem_colorConflictSym2Set_iff.mpr ⟨hne, hu, hv, hle'⟩)
  · obtain ⟨u, v, rfl, hne, hcu, hcv, hle⟩ := he
    have hlt : (i.val + 1 : ℕ∞) < G.edist u v := by simpa [Nat.cast_add] using h hcu hcv hne
    exact hlt.not_ge hle

/-- Total unordered conflict set of `c : V → Fin k`, defined as the union over all colors `i`. -/
def conflictSym2Set (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : Set (Sym2 V) :=
  ⋃ i : Fin k, colorConflictSym2Set G c i

/-- Definitional unfolding of `conflictSym2Set`. -/
theorem conflictSym2Set_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    conflictSym2Set G c = ⋃ i : Fin k, colorConflictSym2Set G c i := rfl

/-- Direct set-builder characterization of `conflictSym2Set G c`. -/
theorem conflictSym2Set_eq_setOf (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    conflictSym2Set G c =
      {e : Sym2 V | ∃ u v : V,
        e = s(u, v) ∧ u ≠ v ∧ c u = c v ∧ G.edist u v ≤ ((c u : ℕ) + 1 : ℕ∞)} := by
  ext e
  simp only [conflictSym2Set, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, u, v, rfl, hne, hcu, hcv, hed⟩
    exact ⟨u, v, rfl, hne, hcu.trans hcv.symm, by simpa [hcu] using hed⟩
  · rintro ⟨u, v, rfl, hne, hcuv, hed⟩
    exact ⟨c u, u, v, rfl, hne, rfl, hcuv.symm, hed⟩

/-- Characterization of when `s(u, v)` belongs to `conflictSym2Set G c`. -/
@[simp, grind =]
theorem mk_mem_conflictSym2Set_iff {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} {u v : V} :
    s(u, v) ∈ conflictSym2Set G c ↔
      u ≠ v ∧ c u = c v ∧ G.edist u v ≤ ((c u : ℕ) + 1 : ℕ∞) := by
  simp only [conflictSym2Set, Set.mem_iUnion, mk_mem_colorConflictSym2Set_iff]
  refine ⟨?_, fun ⟨hne, hcuv, hed⟩ ↦ ⟨c u, hne, rfl, hcuv.symm, hed⟩⟩
  rintro ⟨i, hne, hcu, hcv, hed⟩
  exact ⟨hne, hcu.trans hcv.symm, by simpa [hcu] using hed⟩

/-- Connected finite-distance characterization of `s(u, v) ∈ conflictSym2Set G c`. -/
theorem mk_mem_conflictSym2Set_iff_dist_of_connected {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} {u v : V} (hG : G.Connected) :
    s(u, v) ∈ conflictSym2Set G c ↔
      u ≠ v ∧ c u = c v ∧ G.dist u v ≤ (c u).val + 1 := by
  rw [mk_mem_conflictSym2Set_iff, ← (hG u v).coe_dist_eq_edist]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]

/-- `conflictSym2Set G c` is empty if and only if `c` is a valid packing coloring of `G`. -/
theorem conflictSym2Set_eq_empty_iff {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    conflictSym2Set G c = ∅ ↔ IsPackingColoring G c := by
  rw [conflictSym2Set_def, Set.iUnion_eq_empty, isPackingColoring_iff_preimage]
  exact forall_congr' fun _ ↦ colorConflictSym2Set_eq_empty_iff

/-- Total number of unordered packing conflicts $I_c = |(conflictSym2Set\;G\;c)|$. -/
noncomputable def conflictCount (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : ℕ :=
  (conflictSym2Set G c).ncard

/-- Definitional unfolding of `conflictCount`. -/
theorem conflictCount_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    conflictCount G c = (conflictSym2Set G c).ncard := rfl

/-- Fiberwise decomposition of the conflict count over colors:
$I_c = \sum_{i=1}^k |\{\{u, v\} \subseteq V(G) : u \ne v,\, c(u) = c(v) = i,\,
\mathrm{d}_G(u, v) \le i\}|$. -/
theorem conflictCount_eq_sum_colors [Finite V] (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    conflictCount G c = ∑ i : Fin k, (colorConflictSym2Set G c i).ncard := by
  have := Fintype.ofFinite V
  classical
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (colorConflictSym2Set G c i).toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_toFinset]
    exact pairwiseDisjoint_colorConflictSym2Set G c hij
  have hunion : (conflictSym2Set G c).toFinset =
      (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ (colorConflictSym2Set G c i).toFinset) := by
    ext e
    rw [Set.mem_toFinset, conflictSym2Set_def, Set.mem_iUnion, Finset.mem_biUnion]
    simp
  rw [conflictCount_def, Set.ncard_eq_toFinset_card', hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card']

/-- On a finite vertex set, `conflictCount G c = 0` if and only if `IsPackingColoring G c`. -/
@[simp, grind =]
theorem conflictCount_eq_zero_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    conflictCount G c = 0 ↔ IsPackingColoring G c := by
  rw [conflictCount_def, Set.ncard_eq_zero (Set.toFinite _), conflictSym2Set_eq_empty_iff]

/-- Connected finite-distance characterization of `conflictCount G c = 0`: no distinct
monochromatic pair satisfies `G.dist u v ≤ (c u).val + 1`. -/
theorem conflictCount_eq_zero_iff_dist_of_connected [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hG : G.Connected) :
    conflictCount G c = 0 ↔ ∀ ⦃u v : V⦄, u ≠ v → c u = c v → ¬ G.dist u v ≤ (c u).val + 1 := by
  simp only [conflictCount_eq_zero_iff, isPackingColoring_iff_dist_of_connected hG, not_le]

/-- On a finite vertex set, `0 < conflictCount G c` iff `¬ IsPackingColoring G c`. -/
theorem conflictCount_pos_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    0 < conflictCount G c ↔ ¬ IsPackingColoring G c := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, conflictCount_eq_zero_iff]

/-- Double-counting identity on finite graphs: twice `conflictCount G c` equals the cardinality of
ordered distinct conflicting vertex pairs. -/
theorem two_mul_conflictCount_eq_ncard_ordered [Finite V] (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) :
    2 * conflictCount G c =
      {p : V × V | p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧
        G.edist p.1 p.2 ≤ ((c p.1 : ℕ) + 1 : ℕ∞)}.ncard := by
  have := Fintype.ofFinite V
  classical
  let OS : Set (V × V) :=
    {p : V × V | p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧ G.edist p.1 p.2 ≤ ((c p.1 : ℕ) + 1 : ℕ∞)}
  let O : Finset (V × V) := OS.toFinset
  let U : Finset (Sym2 V) := (conflictSym2Set G c).toFinset
  have hmaps : ∀ p ∈ O, s(p.1, p.2) ∈ U := by
    intro ⟨u, v⟩ hp
    simp only [O, OS, U, Set.mem_toFinset, Set.mem_ofPred_eq, mk_mem_conflictSym2Set_iff] at hp ⊢
    exact hp
  have hfib : ∀ e ∈ U, (O.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    have he' : e ∈ conflictSym2Set G c := Set.mem_toFinset.mp he
    rw [conflictSym2Set_eq_setOf] at he'
    obtain ⟨u, v, rfl, hne, hcuv, hed⟩ := he'
    have hset : O.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [O, OS, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, heq⟩ ↦ heq, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hne, hcuv, hed⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hne.symm, hcuv.symm, by rwa [SimpleGraph.edist_comm, ← hcuv]⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  calc
    2 * conflictCount G c = 2 * U.card := by rw [conflictCount_def, Set.ncard_eq_toFinset_card']
    _ = ∑ _e ∈ U, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ U, (O.filter fun p ↦ s(p.1, p.2) = e).card := (Finset.sum_congr rfl hfib).symm
    _ = O.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = OS.ncard := (Set.ncard_eq_toFinset_card' OS).symm

private lemma conflictCount_pathGraph_eq {n k m : ℕ} {c : Fin n → Fin k}
    (h : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
      p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧
        Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) ≤ (c p.1).val + 1).card = 2 * m) :
    conflictCount (SimpleGraph.pathGraph n) c = m := by
  have h2 := two_mul_conflictCount_eq_ncard_ordered (SimpleGraph.pathGraph n) c
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦
      p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧
        Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) ≤ (c p.1).val + 1
  have hset : {p : Fin n × Fin n | p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧
      (SimpleGraph.pathGraph n).edist p.1 p.2 ≤ ((c p.1 : ℕ) + 1 : ℕ∞)} = (F : Set _) := by
    ext ⟨u, v⟩
    simp only [F, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [SimpleGraph.edist_pathGraph, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
  rw [hset, Set.ncard_coe_finset] at h2
  change F.card = 2 * m at h
  omega

end ConflictSets

/-! ### 2. Fitness Evaluation $c_{\mathrm{fitness}} = \frac{1}{1 + I_c}$
(Section 3.1 & Algorithm 2) -/

section FitnessEvaluation

variable {V : Type*}

/-- Rational fitness evaluation $c_{\mathrm{fitness}} = \frac{1}{1 + I_c} \in (0, 1]$ of a vertex
coloring `c : V → Fin k` on a simple graph `G`. -/
noncomputable def coloringFitness (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) : ℚ :=
  1 / (1 + (conflictCount G c : ℚ))

/-- Definitional unfolding of `coloringFitness`. -/
theorem coloringFitness_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    coloringFitness G c = 1 / (1 + (conflictCount G c : ℚ)) := rfl

/-- Every coloring has strictly positive fitness. -/
theorem coloringFitness_pos (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    0 < coloringFitness G c := by
  rw [coloringFitness_def]
  positivity

/-- Every coloring has fitness at most `1`. -/
theorem coloringFitness_le_one (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    coloringFitness G c ≤ 1 := by
  rw [coloringFitness_def]
  have h0 : (0 : ℚ) ≤ (conflictCount G c : ℚ) := Nat.cast_nonneg _
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- `coloringFitness G c = 1` if and only if `conflictCount G c = 0`. -/
theorem coloringFitness_eq_one_iff_conflictCount_eq_zero {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} :
    coloringFitness G c = 1 ↔ conflictCount G c = 0 := by
  rw [coloringFitness_def, div_eq_one_iff_eq (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : (conflictCount G c : ℚ) = 0 := by linarith
  exact Nat.cast_eq_zero.mp h0

/-- Soundness of fitness evaluation on finite graphs: `coloringFitness G c = 1` iff
`IsPackingColoring G c`. -/
@[simp, grind =]
theorem coloringFitness_eq_one_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    coloringFitness G c = 1 ↔ IsPackingColoring G c :=
  coloringFitness_eq_one_iff_conflictCount_eq_zero.trans conflictCount_eq_zero_iff

/-- On a finite vertex set, `coloringFitness G c < 1` iff `¬ IsPackingColoring G c`. -/
theorem coloringFitness_lt_one_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → Fin k} :
    coloringFitness G c < 1 ↔ ¬ IsPackingColoring G c := by
  rw [lt_iff_le_and_ne]
  simp [coloringFitness_le_one, coloringFitness_eq_one_iff]

/-- Strict antitonicity of `coloringFitness` in `conflictCount`. -/
theorem coloringFitness_lt_coloringFitness_iff {G : SimpleGraph V} {k : ℕ}
    {c₁ c₂ : V → Fin k} :
    coloringFitness G c₁ < coloringFitness G c₂ ↔ conflictCount G c₂ < conflictCount G c₁ := by
  rw [coloringFitness_def, coloringFitness_def,
    one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left, Nat.cast_lt]

/-- Antitonicity of `coloringFitness` in `conflictCount` (`≤`). -/
theorem coloringFitness_le_coloringFitness_iff {G : SimpleGraph V} {k : ℕ}
    {c₁ c₂ : V → Fin k} :
    coloringFitness G c₁ ≤ coloringFitness G c₂ ↔ conflictCount G c₂ ≤ conflictCount G c₁ := by
  rw [coloringFitness_def, coloringFitness_def,
    one_div_le_one_div (by positivity) (by positivity), add_le_add_iff_left, Nat.cast_le]

/-- Any coloring of fitness `1` on a finite graph certifies `PackingColorable G k`. -/
theorem packingColorable_of_coloringFitness_eq_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hc : coloringFitness G c = 1) : PackingColorable G k := by
  rw [packingColorable_def]
  exact ⟨c, coloringFitness_eq_one_iff.mp hc⟩

/-- Any coloring of fitness `1` on a finite graph yields `packingChromaticNumber G ≤ k`. -/
theorem packingChromaticNumber_le_of_coloringFitness_eq_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hc : coloringFitness G c = 1) : packingChromaticNumber G ≤ k :=
  packingChromaticNumber_le_of_packingColorable (packingColorable_of_coloringFitness_eq_one hc)

/-- Any coloring of fitness `1` on a finite graph with `k ≤ Nat.card V` certifies
`AdmitsPackingPartition G k`. -/
theorem admitsPackingPartition_of_coloringFitness_eq_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} (hc : coloringFitness G c = 1) (hk : k ≤ Nat.card V) :
    AdmitsPackingPartition G k :=
  admitsPackingPartition_iff_packingColorable_and_le_natCard.mpr
    ⟨packingColorable_of_coloringFitness_eq_one hc, hk⟩

end FitnessEvaluation

/-! ### 3. Single-Vertex Neighborhood and Local Search (Sections 3.1–3.2 & Algorithm 1) -/

section LocalSearch

variable {V : Type*}

/-- The single-vertex-flip neighborhood $N_c$ of `c : V → Fin k`: colorings differing from `c` at
a unique vertex. -/
def singleVertexNeighborhood {k : ℕ} (c : V → Fin k) : Set (V → Fin k) :=
  {c' : V → Fin k | ∃! v : V, c' v ≠ c v}

/-- Definitional unfolding of `singleVertexNeighborhood`. -/
theorem singleVertexNeighborhood_def {k : ℕ} (c : V → Fin k) :
    singleVertexNeighborhood c = {c' : V → Fin k | ∃! v : V, c' v ≠ c v} := rfl

/-- Membership in `singleVertexNeighborhood c`. -/
@[simp, grind =]
theorem mem_singleVertexNeighborhood_iff {k : ℕ} {c c' : V → Fin k} :
    c' ∈ singleVertexNeighborhood c ↔ ∃! v : V, c' v ≠ c v := Iff.rfl

/-- Updating a single vertex `v` to `j ≠ c v` yields a neighbor in `singleVertexNeighborhood c`. -/
theorem update_mem_singleVertexNeighborhood [DecidableEq V] {k : ℕ} (c : V → Fin k) (v : V)
    {j : Fin k} (hj : j ≠ c v) :
    Function.update c v j ∈ singleVertexNeighborhood c := by
  refine ⟨v, by simpa using hj, fun w hw ↦ by_contra fun hwv ↦ ?_⟩
  exact hw (Function.update_of_ne hwv j c)

/-- Characterization of `singleVertexNeighborhood c` via `Function.update`. -/
theorem mem_singleVertexNeighborhood_iff_update [DecidableEq V] {k : ℕ} {c c' : V → Fin k} :
    c' ∈ singleVertexNeighborhood c ↔
      ∃ v : V, ∃ j : Fin k, j ≠ c v ∧ c' = Function.update c v j := by
  refine ⟨?_, fun ⟨v, j, hj, h⟩ ↦ h ▸ update_mem_singleVertexNeighborhood c v hj⟩
  rintro ⟨v, hv, huniq⟩
  refine ⟨v, c' v, hv, funext fun w ↦ ?_⟩
  rcases eq_or_ne w v with rfl | hwv
  · simp
  · have hcw : c' w = c w := by_contra fun hne ↦ hwv (huniq w hne)
    rw [hcw, Function.update_of_ne hwv]

/-- Exact cardinality of the single-vertex neighborhood on any finite vertex set:
$|N_c| = |V| \cdot (k - 1)$. -/
theorem ncard_singleVertexNeighborhood [Finite V] {k : ℕ} (c : V → Fin k) :
    (singleVertexNeighborhood c).ncard = Nat.card V * (k - 1) := by
  have := Fintype.ofFinite V
  classical
  let P : Finset (V × Fin k) := Finset.univ.filter fun p : V × Fin k ↦ p.2 ≠ c p.1
  let φ : V × Fin k → (V → Fin k) := fun p ↦ Function.update c p.1 p.2
  have hinj : Set.InjOn φ (P : Set (V × Fin k)) := by
    intro ⟨v₁, j₁⟩ h₁ ⟨v₂, j₂⟩ _ heq
    have hj₁ : j₁ ≠ c v₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hv : v₁ = v₂ := by_contra fun hne ↦ hj₁ (by
      have hval := congrFun heq v₁
      simpa [φ, Function.update_of_ne hne] using hval)
    subst hv
    exact Prod.ext rfl (by simpa [φ] using congrFun heq v₁)
  have hcoe :
      ((P.image φ : Finset (V → Fin k)) : Set (V → Fin k)) = singleVertexNeighborhood c := by
    ext c'
    rw [Finset.mem_coe, mem_singleVertexNeighborhood_iff_update]
    simp [P, φ, eq_comm]
  have hcompl : Pᶜ = Finset.univ.image (fun v : V ↦ (v, c v)) := by
    ext ⟨v, j⟩
    simp [P, eq_comm]
  have hcardP : P.card = Nat.card V * (k - 1) := by
    have hsum := Finset.card_add_card_compl P
    have hc : Pᶜ.card = Fintype.card V := by
      rw [hcompl, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ]
    rw [hc, Fintype.card_prod, Fintype.card_fin] at hsum
    rw [Nat.card_eq_fintype_card, Nat.mul_sub_one]
    omega
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hcardP]

/-- Whenever `V` is nonempty and `2 ≤ k`, `singleVertexNeighborhood c` is nonempty. -/
theorem singleVertexNeighborhood_nonempty [Nonempty V] {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) :
    (singleVertexNeighborhood c).Nonempty := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  by_cases h0 : (c v).val = 0
  · refine ⟨Function.update c v ⟨1, by omega⟩,
      update_mem_singleVertexNeighborhood c v fun h ↦ ?_⟩
    have hval := congrArg Fin.val h
    simp only at hval
    omega
  · refine ⟨Function.update c v ⟨0, by omega⟩,
      update_mem_singleVertexNeighborhood c v fun h ↦ ?_⟩
    have hval := congrArg Fin.val h
    simp only at hval
    exact h0 hval.symm

/-- Left-to-right scan over `n₀ :: ns` returning a maximizer of `coloringFitness G`, updating the
incumbent only on strict fitness improvements (`>`). -/
noncomputable def selectBestColoring (G : SimpleGraph V) {k : ℕ}
    (n₀ : V → Fin k) (ns : List (V → Fin k)) : V → Fin k :=
  ns.foldl (fun best c' ↦ if coloringFitness G best < coloringFitness G c' then c' else best) n₀

/-- `selectBestColoring G n₀ ns` belongs to `n₀ :: ns`. -/
theorem selectBestColoring_mem (G : SimpleGraph V) {k : ℕ}
    (n₀ : V → Fin k) (ns : List (V → Fin k)) :
    selectBestColoring G n₀ ns ∈ n₀ :: ns := by
  induction ns generalizing n₀ with
  | nil => simp [selectBestColoring]
  | cons d rest ih =>
    let n₁ := if coloringFitness G n₀ < coloringFitness G d then d else n₀
    change selectBestColoring G n₁ rest ∈ n₀ :: d :: rest
    rcases List.mem_cons.mp (ih n₁) with heq | hrest
    · rw [heq]
      dsimp [n₁]
      split_ifs <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)

private lemma coloringFitness_init_le_selectBestColoring (G : SimpleGraph V) {k : ℕ}
    (n₀ : V → Fin k) (ns : List (V → Fin k)) :
    coloringFitness G n₀ ≤ coloringFitness G (selectBestColoring G n₀ ns) := by
  induction ns generalizing n₀ with
  | nil => simp [selectBestColoring]
  | cons d rest ih =>
    let n₁ := if coloringFitness G n₀ < coloringFitness G d then d else n₀
    change coloringFitness G n₀ ≤ coloringFitness G (selectBestColoring G n₁ rest)
    have hstep : coloringFitness G n₀ ≤ coloringFitness G n₁ := by
      dsimp [n₁]; split_ifs with hlt; exacts [hlt.le, le_rfl]
    exact hstep.trans (ih n₁)

/-- `selectBestColoring G n₀ ns` maximizes `coloringFitness G` over `n₀ :: ns`. -/
theorem coloringFitness_le_selectBestColoring (G : SimpleGraph V) {k : ℕ}
    {n₀ c' : V → Fin k} {ns : List (V → Fin k)} (hc' : c' ∈ n₀ :: ns) :
    coloringFitness G c' ≤ coloringFitness G (selectBestColoring G n₀ ns) := by
  induction ns generalizing n₀ with
  | nil =>
    rcases List.mem_singleton.mp hc' with rfl
    exact le_rfl
  | cons d rest ih =>
    rcases List.mem_cons.mp hc' with heq | hmem
    · rw [heq]
      exact coloringFitness_init_le_selectBestColoring G n₀ (d :: rest)
    · let n₁ := if coloringFitness G n₀ < coloringFitness G d then d else n₀
      change coloringFitness G c' ≤ coloringFitness G (selectBestColoring G n₁ rest)
      rcases List.mem_cons.mp hmem with heq | hrest
      · rw [heq]
        have hd : coloringFitness G d ≤ coloringFitness G n₁ := by
          dsimp [n₁]; split_ifs with hlt; exacts [le_rfl, le_of_not_gt hlt]
        exact hd.trans (coloringFitness_init_le_selectBestColoring G n₁ rest)
      · exact ih (List.mem_cons_of_mem n₁ hrest)

/-- Iterative local search loop tracking `(c, sBest)` for up to `maxIt` steps, updating `sBest` on
strict improvements, exiting early at fitness `1`, and setting `c ← nBest`. -/
noncomputable def localSearchLoop (G : SimpleGraph V) {k : ℕ}
    (nbrs : (V → Fin k) → List (V → Fin k)) :
    ℕ → (V → Fin k) → (V → Fin k) → V → Fin k
  | 0, _, sBest => sBest
  | maxIt + 1, c, sBest =>
    match nbrs c with
    | [] => sBest
    | n₀ :: ns =>
      let nBest := selectBestColoring G n₀ ns
      if coloringFitness G sBest < coloringFitness G nBest then
        if coloringFitness G nBest = 1 then nBest
        else localSearchLoop G nbrs maxIt nBest nBest
      else
        localSearchLoop G nbrs maxIt nBest sBest

/-- Local search parameterized by a candidate-neighborhood generator `nbrs`: returns `c₀`
immediately if `coloringFitness G c₀ = 1`, else runs `localSearchLoop` for up to `maxIt` steps. -/
noncomputable def localSearchWith (G : SimpleGraph V) {k : ℕ}
    (nbrs : (V → Fin k) → List (V → Fin k)) (maxIt : ℕ) (c₀ : V → Fin k) : V → Fin k :=
  if coloringFitness G c₀ = 1 then c₀
  else localSearchLoop G nbrs maxIt c₀ c₀

/-- Definitional unfolding of `localSearchWith`. -/
theorem localSearchWith_def (G : SimpleGraph V) {k : ℕ}
    (nbrs : (V → Fin k) → List (V → Fin k)) (maxIt : ℕ) (c₀ : V → Fin k) :
    localSearchWith G nbrs maxIt c₀ =
      if coloringFitness G c₀ = 1 then c₀ else localSearchLoop G nbrs maxIt c₀ c₀ := rfl

/-- Enumeration of the full `singleVertexNeighborhood c` on a finite vertex type. -/
noncomputable def singleVertexNeighborhoodList [Finite V] {k : ℕ}
    (c : V → Fin k) : List (V → Fin k) :=
  (Set.toFinite (singleVertexNeighborhood c)).toFinset.toList

/-- Membership in `singleVertexNeighborhoodList c` coincides with `singleVertexNeighborhood c`. -/
@[simp, grind =]
theorem mem_singleVertexNeighborhoodList_iff [Finite V] {k : ℕ} {c c' : V → Fin k} :
    c' ∈ singleVertexNeighborhoodList c ↔ c' ∈ singleVertexNeighborhood c := by
  simp [singleVertexNeighborhoodList]

/-- On a nonempty finite vertex set with `2 ≤ k`, `singleVertexNeighborhoodList c` is nonempty. -/
theorem singleVertexNeighborhoodList_ne_nil [Finite V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    singleVertexNeighborhoodList c ≠ [] := by
  obtain ⟨c', hc'⟩ := singleVertexNeighborhood_nonempty hk c
  exact List.ne_nil_of_mem (mem_singleVertexNeighborhoodList_iff.mpr hc')

/-- Canonical single-vertex-flip local search on a finite simple graph `G`, scanning the full
`singleVertexNeighborhood` at each iteration up to `maxIt` steps. -/
noncomputable def localSearch [Finite V] (G : SimpleGraph V) {k : ℕ} (maxIt : ℕ)
    (c₀ : V → Fin k) : V → Fin k :=
  localSearchWith G singleVertexNeighborhoodList maxIt c₀

/-- Definitional unfolding of `localSearch`. -/
theorem localSearch_def [Finite V] (G : SimpleGraph V) {k : ℕ} (maxIt : ℕ) (c₀ : V → Fin k) :
    localSearch G maxIt c₀ = localSearchWith G singleVertexNeighborhoodList maxIt c₀ := rfl

/-- If `IsPackingColoring G c₀` holds on a finite graph, `localSearch` immediately returns `c₀`. -/
theorem localSearch_eq_init_of_isPackingColoring [Finite V] {G : SimpleGraph V} {k : ℕ}
    (maxIt : ℕ) {c₀ : V → Fin k} (hc₀ : IsPackingColoring G c₀) :
    localSearch G maxIt c₀ = c₀ := by
  simp [localSearch, localSearchWith, coloringFitness_eq_one_iff.mpr hc₀]

/-- Best-solution monotonicity of `localSearchWith`. -/
theorem coloringFitness_le_localSearchWith (G : SimpleGraph V) {k : ℕ}
    (nbrs : (V → Fin k) → List (V → Fin k)) (maxIt : ℕ) (c₀ : V → Fin k) :
    coloringFitness G c₀ ≤ coloringFitness G (localSearchWith G nbrs maxIt c₀) := by
  have hloop : ∀ m (c sBest : V → Fin k),
      coloringFitness G sBest ≤ coloringFitness G (localSearchLoop G nbrs m c sBest) := by
    intro m
    induction m with
    | zero => intro _ _; exact le_rfl
    | succ m ih =>
      intro c sBest
      simp only [localSearchLoop]
      cases nbrs c with
      | nil => exact le_rfl
      | cons n₀ ns =>
        dsimp only
        split_ifs with hlt
        · exact hlt.le
        · exact hlt.le.trans (ih _ _)
        · exact ih _ _
  rw [localSearchWith_def]
  split_ifs
  · exact le_rfl
  · exact hloop maxIt c₀ c₀

/-- Best-solution monotonicity of `localSearch`:
`coloringFitness G c₀ ≤ coloringFitness G (localSearch G maxIt c₀)`. -/
theorem coloringFitness_le_localSearch [Finite V] (G : SimpleGraph V) {k : ℕ} (maxIt : ℕ)
    (c₀ : V → Fin k) :
    coloringFitness G c₀ ≤ coloringFitness G (localSearch G maxIt c₀) :=
  coloringFitness_le_localSearchWith G singleVertexNeighborhoodList maxIt c₀

/-- Soundness of `localSearch` on finite graphs: the output achieves fitness `1` iff it is a valid
packing coloring. -/
@[grind =]
theorem coloringFitness_localSearch_eq_one_iff [Finite V] {G : SimpleGraph V} {k : ℕ}
    {maxIt : ℕ} {c₀ : V → Fin k} :
    coloringFitness G (localSearch G maxIt c₀) = 1 ↔
      IsPackingColoring G (localSearch G maxIt c₀) :=
  coloringFitness_eq_one_iff

/-- When `localSearch` reaches fitness `1`, `G` is packing `k`-colorable. -/
theorem packingColorable_of_coloringFitness_localSearch_eq_one [Finite V] {G : SimpleGraph V}
    {k maxIt : ℕ} {c₀ : V → Fin k} (h : coloringFitness G (localSearch G maxIt c₀) = 1) :
    PackingColorable G k :=
  packingColorable_of_coloringFitness_eq_one h

/-- When `localSearch` reaches fitness `1`, `packingChromaticNumber G ≤ k`. -/
theorem packingChromaticNumber_le_of_coloringFitness_localSearch_eq_one [Finite V]
    {G : SimpleGraph V} {k maxIt : ℕ} {c₀ : V → Fin k}
    (h : coloringFitness G (localSearch G maxIt c₀) = 1) :
    packingChromaticNumber G ≤ k :=
  packingChromaticNumber_le_of_coloringFitness_eq_one h

/-- When `localSearch` reaches fitness `1` and `k ≤ Nat.card V`, `AdmitsPackingPartition G k`. -/
theorem admitsPackingPartition_of_coloringFitness_localSearch_eq_one [Finite V]
    {G : SimpleGraph V} {k maxIt : ℕ} {c₀ : V → Fin k}
    (h : coloringFitness G (localSearch G maxIt c₀) = 1) (hk : k ≤ Nat.card V) :
    AdmitsPackingPartition G k :=
  admitsPackingPartition_of_coloringFitness_eq_one h hk

/-- Single-step exact recovery of `localSearch`: if `1 ≤ maxIt` and `singleVertexNeighborhood c₀`
contains a valid packing coloring, then `localSearch G maxIt c₀` returns a valid packing
coloring. -/
theorem isPackingColoring_localSearch_of_exists_neighbor [Finite V] {G : SimpleGraph V} {k : ℕ}
    {maxIt : ℕ} (hIt : 1 ≤ maxIt) {c₀ : V → Fin k}
    (hex : ∃ c' ∈ singleVertexNeighborhood c₀, IsPackingColoring G c') :
    IsPackingColoring G (localSearch G maxIt c₀) := by
  by_cases hc₀ : IsPackingColoring G c₀
  · rwa [localSearch_eq_init_of_isPackingColoring maxIt hc₀]
  · obtain ⟨m, rfl⟩ : ∃ m, maxIt = m + 1 := ⟨maxIt - 1, by omega⟩
    obtain ⟨cStar, hcStarMem, hcStarValid⟩ := hex
    have hfit0 : coloringFitness G c₀ ≠ 1 := fun h ↦ hc₀ (coloringFitness_eq_one_iff.mp h)
    have hfit0_lt : coloringFitness G c₀ < 1 := lt_of_le_of_ne (coloringFitness_le_one G c₀) hfit0
    rw [localSearch_def, localSearchWith_def, ite_eq_right hfit0, localSearchLoop]
    cases hlist : singleVertexNeighborhoodList c₀ with
    | nil =>
      have hmem := mem_singleVertexNeighborhoodList_iff.mpr hcStarMem
      rw [hlist] at hmem; cases hmem
    | cons n₀ ns =>
      let nBest := selectBestColoring G n₀ ns
      have hmem : cStar ∈ n₀ :: ns := by
        rw [← hlist]; exact mem_singleVertexNeighborhoodList_iff.mpr hcStarMem
      have hnBest_ge : 1 ≤ coloringFitness G nBest := by
        rw [← coloringFitness_eq_one_iff.mpr hcStarValid]
        exact coloringFitness_le_selectBestColoring G hmem
      have hnBest_eq : coloringFitness G nBest = 1 :=
        le_antisymm (coloringFitness_le_one G nBest) hnBest_ge
      have hlt : coloringFitness G c₀ < coloringFitness G nBest := by rwa [hnBest_eq]
      dsimp only
      rw [ite_eq_left hlt, ite_eq_left hnBest_eq]
      exact coloringFitness_eq_one_iff.mp hnBest_eq

/-- Initial non-valid $2$-coloring `(0, 1, 1)` on `pathGraph 3` for the local-search witness. -/
def lsPathThreeInit : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Target valid packing $2$-coloring `(0, 1, 0)` on `pathGraph 3`. -/
def lsPathThreeOpt : Fin 3 → Fin 2 := ![0, 1, 0]

/-- `lsPathThreeInit` has exactly `1` packing conflict on `pathGraph 3`. -/
theorem conflictCount_lsPathThreeInit :
    conflictCount (SimpleGraph.pathGraph 3) lsPathThreeInit = 1 :=
  conflictCount_pathGraph_eq (by decide)

/-- `lsPathThreeInit` has fitness `1 / 2` on `pathGraph 3`. -/
theorem coloringFitness_lsPathThreeInit :
    coloringFitness (SimpleGraph.pathGraph 3) lsPathThreeInit = 1 / 2 := by
  rw [coloringFitness_def, conflictCount_lsPathThreeInit]; norm_num

/-- `lsPathThreeInit` is not a valid packing coloring of `pathGraph 3`. -/
theorem not_isPackingColoring_lsPathThreeInit :
    ¬ IsPackingColoring (SimpleGraph.pathGraph 3) lsPathThreeInit := by
  rw [← coloringFitness_lt_one_iff, coloringFitness_lsPathThreeInit]; norm_num

/-- `lsPathThreeOpt = ![0, 1, 0]` is a valid packing $2$-coloring of `pathGraph 3`. -/
theorem isPackingColoring_lsPathThreeOpt :
    IsPackingColoring (SimpleGraph.pathGraph 3) lsPathThreeOpt :=
  conflictCount_eq_zero_iff.mp (conflictCount_pathGraph_eq (by decide))

/-- `lsPathThreeOpt` lies in `singleVertexNeighborhood lsPathThreeInit` (flipping vertex `2`). -/
theorem lsPathThreeOpt_mem_singleVertexNeighborhood :
    lsPathThreeOpt ∈ singleVertexNeighborhood lsPathThreeInit := by
  rw [mem_singleVertexNeighborhood_iff_update]
  refine ⟨2, 0, by decide, ?_⟩
  funext i; fin_cases i <;> decide

/-- `lsPathThreeOpt = ![0, 1, 0]` is the unique packing $2$-coloring of `pathGraph 3`. -/
theorem eq_lsPathThreeOpt_of_isPackingColoring {c : Fin 3 → Fin 2}
    (hc : IsPackingColoring (SimpleGraph.pathGraph 3) c) :
    c = lsPathThreeOpt := by
  have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (hc.ne_of_adj (by decide))
  have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (hc.ne_of_adj (by decide))
  have h0lt := (c 0).isLt; have h1lt := (c 1).isLt; have h2lt := (c 2).isLt
  have h02 : c 0 = c 2 := by ext; omega
  rcases Fin.exists_fin_two.mp ⟨c 0, rfl⟩ with h0 | h0
  · have h1 : c 1 = 1 := by rw [h0] at h01; ext; omega
    have h2 : c 2 = 0 := h02.symm.trans h0
    funext i; fin_cases i; exacts [h0, h1, h2]
  · rw [isPackingColoring_def] at hc
    have hlt := hc (by decide : (0 : Fin 3) ≠ 2) h02
    rw [h0, SimpleGraph.edist_pathGraph] at hlt
    exact absurd hlt (by decide)

/-- Concrete local-search witness: for every `1 ≤ maxIt`, `localSearch` on `pathGraph 3` starting
from `lsPathThreeInit = ![0, 1, 1]` (fitness `1 / 2`) reaches `lsPathThreeOpt = ![0, 1, 0]`
(fitness `1`) in `1` iteration. -/
theorem localSearch_pathGraph_three_eq_opt {maxIt : ℕ} (hIt : 1 ≤ maxIt) :
    localSearch (SimpleGraph.pathGraph 3) maxIt lsPathThreeInit = lsPathThreeOpt :=
  eq_lsPathThreeOpt_of_isPackingColoring
    (isPackingColoring_localSearch_of_exists_neighbor hIt
      ⟨lsPathThreeOpt, lsPathThreeOpt_mem_singleVertexNeighborhood,
        isPackingColoring_lsPathThreeOpt⟩)

/-- One iteration of `localSearch` on `pathGraph 3` from `lsPathThreeInit` achieves fitness `1`. -/
theorem coloringFitness_localSearch_pathGraph_three_one :
    coloringFitness (SimpleGraph.pathGraph 3)
      (localSearch (SimpleGraph.pathGraph 3) 1 lsPathThreeInit) = 1 := by
  rw [localSearch_pathGraph_three_eq_opt le_rfl, coloringFitness_eq_one_iff]
  exact isPackingColoring_lsPathThreeOpt

/-- One iteration of `localSearch` on `pathGraph 3` from `lsPathThreeInit` outputs a valid packing
$2$-coloring. -/
theorem isPackingColoring_localSearch_pathGraph_three_one :
    IsPackingColoring (SimpleGraph.pathGraph 3)
      (localSearch (SimpleGraph.pathGraph 3) 1 lsPathThreeInit) :=
  coloringFitness_eq_one_iff.mp coloringFitness_localSearch_pathGraph_three_one

end LocalSearch

/-! ### 4. Genetic Crossover and Mutation Operators (Section 3.3, lines 316–328) -/

section GeneticOperators

variable {V : Type*}

/-- Colors present in the first parent `p₁` that are absent from the second parent `p₂`. -/
def missingColors {k : ℕ} (p₁ p₂ : V → Fin k) : Set (Fin k) :=
  Set.range p₁ \ Set.range p₂

/-- Definitional unfolding of `missingColors`. -/
theorem missingColors_def {k : ℕ} (p₁ p₂ : V → Fin k) :
    missingColors p₁ p₂ = Set.range p₁ \ Set.range p₂ := rfl

/-- Membership characterization of `missingColors p₁ p₂`. -/
@[simp, grind =]
theorem mem_missingColors_iff {k : ℕ} {p₁ p₂ : V → Fin k} {i : Fin k} :
    i ∈ missingColors p₁ p₂ ↔ (∃ u : V, p₁ u = i) ∧ ¬ ∃ v : V, p₂ v = i := by
  simp [missingColors, Set.mem_range]

/-- `missingColors p₁ p₂ = ∅` if and only if `Set.range p₁ ⊆ Set.range p₂`. -/
@[simp]
theorem missingColors_eq_empty_iff {k : ℕ} {p₁ p₂ : V → Fin k} :
    missingColors p₁ p₂ = ∅ ↔ Set.range p₁ ⊆ Set.range p₂ :=
  Set.sdiff_eq_empty

/-- First genetic crossover operator: starts from an exact copy of `p₂` and substitutes missing
colors from `missingColors p₁ p₂` into the target vertices specified in `subs`. -/
def crossover1 [Fintype V] [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k)
    (subs : List (V × Fin k)) : V → Fin k :=
  subs.foldl (fun c vc ↦
    if (∃ u : V, p₁ u = vc.2) ∧ ¬ ∃ u : V, p₂ u = vc.2 then
      Function.update c vc.1 vc.2
    else c) p₂

/-- Definitional unfolding of `crossover1`. -/
theorem crossover1_def [Fintype V] [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k)
    (subs : List (V × Fin k)) :
    crossover1 p₁ p₂ subs =
      subs.foldl (fun c vc ↦
        if (∃ u : V, p₁ u = vc.2) ∧ ¬ ∃ u : V, p₂ u = vc.2 then
          Function.update c vc.1 vc.2
        else c) p₂ := rfl

private def crossover1Step [Fintype V] [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k)
    (c : V → Fin k) (vc : V × Fin k) : V → Fin k :=
  if (∃ u : V, p₁ u = vc.2) ∧ ¬ ∃ u : V, p₂ u = vc.2 then Function.update c vc.1 vc.2 else c

private lemma foldl_crossover1Step_of_notMem [Fintype V] [DecidableEq V] {k : ℕ}
    (p₁ p₂ c₀ : V → Fin k) (subs : List (V × Fin k)) {w : V} (hw : w ∉ subs.map Prod.fst) :
    (subs.foldl (crossover1Step p₁ p₂) c₀) w = c₀ w := by
  induction subs generalizing c₀ with
  | nil => rfl
  | cons vc rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    rw [List.foldl_cons, ih _ hw.2]
    dsimp [crossover1Step]
    split_ifs
    · exact Function.update_of_ne hw.1 vc.2 c₀
    · rfl

private lemma foldl_crossover1Step_apply_of_mem_of_nodup [Fintype V] [DecidableEq V] {k : ℕ}
    (p₁ p₂ c₀ : V → Fin k) {subs : List (V × Fin k)} (hnodup : (subs.map Prod.fst).Nodup)
    {v : V} {j : Fin k} (hmem : (v, j) ∈ subs) (hj : j ∈ missingColors p₁ p₂) :
    (subs.foldl (crossover1Step p₁ p₂) c₀) v = j := by
  induction subs generalizing c₀ with
  | nil => cases hmem
  | cons vc rest ih =>
    rcases vc with ⟨u, i⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [List.foldl_cons, foldl_crossover1Step_of_notMem p₁ p₂ _ rest hnodup.1]
      dsimp [crossover1Step]
      rw [ite_eq_left (mem_missingColors_iff.mp hj), Function.update_self]
    · rw [List.foldl_cons]; exact ih _ hnodup.2 hrest

/-- When `Set.range p₁ ⊆ Set.range p₂` (no missing colors), `crossover1 p₁ p₂ subs = p₂`. -/
theorem crossover1_eq_snd_of_range_subset [Fintype V] [DecidableEq V] {k : ℕ}
    {p₁ p₂ : V → Fin k} (h : Set.range p₁ ⊆ Set.range p₂) (subs : List (V × Fin k)) :
    crossover1 p₁ p₂ subs = p₂ := by
  have haux : ∀ c₀, subs.foldl (crossover1Step p₁ p₂) c₀ = c₀ := by
    induction subs with
    | nil => intro _; rfl
    | cons vc rest ih =>
      intro c₀
      have hnot : ¬ ((∃ u : V, p₁ u = vc.2) ∧ ¬ ∃ u : V, p₂ u = vc.2) :=
        fun ⟨⟨u, hu⟩, hnp₂⟩ ↦ hnp₂ (h ⟨u, hu⟩)
      rw [List.foldl_cons]
      have hstep : crossover1Step p₁ p₂ c₀ vc = c₀ := ite_eq_right hnot
      rw [hstep, ih c₀]
  exact haux p₂

/-- When `subs` targets pairwise distinct vertices, every `(v, j) ∈ subs` with
`j ∈ missingColors p₁ p₂` assigns color `j` to vertex `v` in `crossover1 p₁ p₂ subs`. -/
theorem crossover1_apply_of_mem_of_nodup [Fintype V] [DecidableEq V] {k : ℕ}
    {p₁ p₂ : V → Fin k} {subs : List (V × Fin k)} (hnodup : (subs.map Prod.fst).Nodup)
    {v : V} {j : Fin k} (hmem : (v, j) ∈ subs) (hj : j ∈ missingColors p₁ p₂) :
    crossover1 p₁ p₂ subs v = j :=
  foldl_crossover1Step_apply_of_mem_of_nodup p₁ p₂ p₂ hnodup hmem hj

/-- When `subs` assigns distinct target vertices covering all colors in `missingColors p₁ p₂`,
every missing color belongs to `Set.range (crossover1 p₁ p₂ subs)`. -/
theorem missingColors_subset_range_crossover1 [Fintype V] [DecidableEq V] {k : ℕ}
    {p₁ p₂ : V → Fin k} {subs : List (V × Fin k)} (hnodup : (subs.map Prod.fst).Nodup)
    (hcover : ∀ j ∈ missingColors p₁ p₂, ∃ v : V, (v, j) ∈ subs) :
    missingColors p₁ p₂ ⊆ Set.range (crossover1 p₁ p₂ subs) := by
  intro j hj
  obtain ⟨v, hv⟩ := hcover j hj
  exact ⟨v, crossover1_apply_of_mem_of_nodup hnodup hv hj⟩

/-- Second genetic crossover operator: copies `p₁` and transfers the colors of two selected
vertices `u` and `v` from `p₂`. -/
def crossover2 [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) (u v : V) : V → Fin k :=
  Function.update (Function.update p₁ u (p₂ u)) v (p₂ v)

/-- Definitional unfolding of `crossover2`. -/
theorem crossover2_def [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) (u v : V) :
    crossover2 p₁ p₂ u v = Function.update (Function.update p₁ u (p₂ u)) v (p₂ v) := rfl

/-- Evaluation of `crossover2 p₁ p₂ u v` at `v`. -/
@[simp, grind =]
theorem crossover2_apply_snd [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) (u v : V) :
    crossover2 p₁ p₂ u v v = p₂ v := by simp [crossover2]

/-- Evaluation of `crossover2 p₁ p₂ u v` at `u` when `u ≠ v`. -/
theorem crossover2_apply_fst_of_ne [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) {u v : V}
    (huv : u ≠ v) : crossover2 p₁ p₂ u v u = p₂ u := by simp [crossover2, huv]

/-- Unconditional evaluation of `crossover2 p₁ p₂ u v` at `u`. -/
@[simp, grind =]
theorem crossover2_apply_fst [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) (u v : V) :
    crossover2 p₁ p₂ u v u = p₂ u := by
  rcases eq_or_ne u v with rfl | huv
  · exact crossover2_apply_snd p₁ p₂ u u
  · exact crossover2_apply_fst_of_ne p₁ p₂ huv

/-- Evaluation of `crossover2 p₁ p₂ u v` outside `{u, v}`. -/
theorem crossover2_apply_of_ne [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) : crossover2 p₁ p₂ u v w = p₁ w := by
  simp [crossover2, hwu, hwv]

/-- `crossover2` differs from `p₁` at no more than `2` vertices. -/
theorem ncard_ne_crossover2_le_two [DecidableEq V] {k : ℕ} (p₁ p₂ : V → Fin k) (u v : V) :
    {w : V | crossover2 p₁ p₂ u v w ≠ p₁ w}.ncard ≤ 2 := by
  have hsub : {w : V | crossover2 p₁ p₂ u v w ≠ p₁ w} ⊆ ({u, v} : Set V) := by
    intro w hw; by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hw (crossover2_apply_of_ne p₁ p₂ hnot.1 hnot.2)
  exact (Set.ncard_le_ncard hsub (Set.toFinite {u, v})).trans
    ((Set.ncard_insert_le u {v}).trans (by simp))

/-- Genetic swap-mutation operator: copies `p` and swaps the colors of vertices `u` and `v`. -/
def mutateSwap [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) : V → Fin k :=
  p ∘ Equiv.swap u v

/-- Definitional unfolding of `mutateSwap`. -/
theorem mutateSwap_def [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    mutateSwap p u v = p ∘ Equiv.swap u v := rfl

/-- Evaluation of `mutateSwap p u v` at `u`. -/
@[simp, grind =]
theorem mutateSwap_apply_left [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    mutateSwap p u v u = p v := by simp [mutateSwap]

/-- Evaluation of `mutateSwap p u v` at `v`. -/
@[simp, grind =]
theorem mutateSwap_apply_right [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    mutateSwap p u v v = p u := by simp [mutateSwap]

/-- Evaluation of `mutateSwap p u v` outside `{u, v}`. -/
theorem mutateSwap_apply_of_ne [DecidableEq V] {k : ℕ} (p : V → Fin k) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) : mutateSwap p u v w = p w := by
  simp [mutateSwap, Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- Swapping a vertex with itself leaves `p` unchanged. -/
theorem mutateSwap_self [DecidableEq V] {k : ℕ} (p : V → Fin k) (u : V) :
    mutateSwap p u u = p := by funext w; simp [mutateSwap]

/-- Symmetry of `mutateSwap` in `u` and `v`. -/
theorem mutateSwap_comm [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    mutateSwap p u v = mutateSwap p v u := by simp [mutateSwap, Equiv.swap_comm]

/-- `mutateSwap` is an involution: swapping `u` and `v` twice restores `p`. -/
@[simp]
theorem mutateSwap_involutive [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    mutateSwap (mutateSwap p u v) u v = p := by funext w; simp [mutateSwap]

/-- `mutateSwap` preserves the set of used colors (`Set.range`). -/
@[simp]
theorem range_mutateSwap [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    Set.range (mutateSwap p u v) = Set.range p := by
  ext i
  simp only [mutateSwap, Set.mem_range, Function.comp_apply]
  exact ((Equiv.swap u v).surjective.exists (p := fun y ↦ p y = i)).symm

/-- `mutateSwap` preserves surjectivity onto `Fin k`. -/
@[simp]
theorem surjective_mutateSwap_iff [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) :
    Function.Surjective (mutateSwap p u v) ↔ Function.Surjective p :=
  (Equiv.swap u v).surjective.of_comp_iff p

/-- `mutateSwap` preserves the cardinality of every color class `p ⁻¹' {i}`. -/
@[simp]
theorem ncard_preimage_mutateSwap [DecidableEq V] {k : ℕ} (p : V → Fin k) (u v : V) (i : Fin k) :
    (mutateSwap p u v ⁻¹' {i}).ncard = (p ⁻¹' {i}).ncard := by
  have himg : mutateSwap p u v ⁻¹' {i} = Equiv.swap u v '' (p ⁻¹' {i}) := by
    ext w
    simp only [mutateSwap, Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_image]
    refine ⟨fun hw ↦ ⟨Equiv.swap u v w, hw, Equiv.swap_apply_self u v w⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rwa [Equiv.swap_apply_self]
  rw [himg, Set.ncard_image_of_injective _ (Equiv.swap u v).injective]

end GeneticOperators

/-! ### 5. Genetic Selection and Iterative Optimization (Section 3.3 & Algorithm 3) -/

section GeneticAlgorithm

variable {V : Type*}

/-- Elitist merge-and-truncate selection: merges `pop ++ offspring ++ mutated`, sorts in descending
order of `coloringFitness G` via `List.mergeSort`, and retains the top `n_p` individuals. -/
noncomputable def geneticSelectNext (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (pop offspring mutated : List (V → Fin k)) : List (V → Fin k) :=
  ((pop ++ offspring ++ mutated).mergeSort
    (fun c₁ c₂ ↦ decide (coloringFitness G c₂ ≤ coloringFitness G c₁))).take n_p

/-- Definitional unfolding of `geneticSelectNext`. -/
theorem geneticSelectNext_def (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (pop offspring mutated : List (V → Fin k)) :
    geneticSelectNext G n_p pop offspring mutated =
      ((pop ++ offspring ++ mutated).mergeSort
        (fun c₁ c₂ ↦ decide (coloringFitness G c₂ ≤ coloringFitness G c₁))).take n_p := rfl

/-- Population-size invariance: if `n_p ≤ pop.length`, `geneticSelectNext` has length `n_p`. -/
theorem length_geneticSelectNext_of_le (G : SimpleGraph V) {k : ℕ} {n_p : ℕ}
    {pop offspring mutated : List (V → Fin k)} (hlen : n_p ≤ pop.length) :
    (geneticSelectNext G n_p pop offspring mutated).length = n_p := by
  rw [geneticSelectNext_def, List.length_take, List.length_mergeSort]
  simp only [List.length_append]; omega

/-- Every individual selected by `geneticSelectNext` came from `pop ++ offspring ++ mutated`. -/
theorem mem_geneticSelectNext_subset (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (pop offspring mutated : List (V → Fin k)) {c : V → Fin k}
    (hc : c ∈ geneticSelectNext G n_p pop offspring mutated) :
    c ∈ pop ++ offspring ++ mutated :=
  (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hc)

/-- When `1 ≤ n_p` and `pop ≠ []`, `geneticSelectNext` produces a nonempty population. -/
theorem geneticSelectNext_ne_nil (G : SimpleGraph V) {k : ℕ} {n_p : ℕ} (hn_p : 1 ≤ n_p)
    {pop : List (V → Fin k)} (hpop : pop ≠ []) (offspring mutated : List (V → Fin k)) :
    geneticSelectNext G n_p pop offspring mutated ≠ [] := by
  have hpos : 0 < pop.length := List.length_pos_iff.mpr hpop
  have hlen : 0 < (geneticSelectNext G n_p pop offspring mutated).length := by
    rw [geneticSelectNext_def, List.length_take, List.length_mergeSort]
    simp only [List.length_append]; omega
  exact List.length_pos_iff.mp hlen

private lemma pairwise_mergeSort_fitness_desc (G : SimpleGraph V) {k : ℕ}
    (l : List (V → Fin k)) :
    (l.mergeSort (fun c₁ c₂ ↦ decide (coloringFitness G c₂ ≤ coloringFitness G c₁))).Pairwise
      (fun c₁ c₂ ↦ coloringFitness G c₂ ≤ coloringFitness G c₁) := by
  let le : (V → Fin k) → (V → Fin k) → Bool :=
    fun c₁ c₂ ↦ decide (coloringFitness G c₂ ≤ coloringFitness G c₁)
  have hpair := List.pairwise_mergeSort (le := le)
    (fun _ _ _ hab hbc ↦ by simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun _ _ ↦ by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    l
  exact hpair.imp (by simp [le])

/-- The population returned by `geneticSelectNext` is sorted in descending fitness order. -/
theorem pairwise_fitness_geneticSelectNext (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (pop offspring mutated : List (V → Fin k)) :
    (geneticSelectNext G n_p pop offspring mutated).Pairwise
      (fun c₁ c₂ ↦ coloringFitness G c₂ ≤ coloringFitness G c₁) :=
  (pairwise_mergeSort_fitness_desc G (pop ++ offspring ++ mutated)).take

/-- Elitist best-fitness preservation: if `1 ≤ n_p` and `c ∈ pop ++ offspring ++ mutated`, then
`geneticSelectNext` retains an individual `c'` with `coloringFitness G c ≤ coloringFitness G c'`. -/
theorem exists_mem_geneticSelectNext_le_coloringFitness (G : SimpleGraph V) {k : ℕ} {n_p : ℕ}
    (hn_p : 1 ≤ n_p) {pop offspring mutated : List (V → Fin k)} {c : V → Fin k}
    (hc : c ∈ pop ++ offspring ++ mutated) :
    ∃ c' ∈ geneticSelectNext G n_p pop offspring mutated,
      coloringFitness G c ≤ coloringFitness G c' := by
  let sorted := (pop ++ offspring ++ mutated).mergeSort
    (fun c₁ c₂ ↦ decide (coloringFitness G c₂ ≤ coloringFitness G c₁))
  have hc_sorted : c ∈ sorted := (List.mergeSort_perm _ _).mem_iff.mpr hc
  have hpair : sorted.Pairwise (fun c₁ c₂ ↦ coloringFitness G c₂ ≤ coloringFitness G c₁) :=
    pairwise_mergeSort_fitness_desc G (pop ++ offspring ++ mutated)
  cases hsorted : sorted with
  | nil => rw [hsorted] at hc_sorted; cases hc_sorted
  | cons best rest =>
    obtain ⟨m, rfl⟩ : ∃ m, n_p = m + 1 := ⟨n_p - 1, by omega⟩
    have hbest_mem : best ∈ geneticSelectNext G (m + 1) pop offspring mutated := by
      change best ∈ sorted.take (m + 1)
      rw [hsorted, List.take_succ_cons]; exact List.mem_cons_self
    refine ⟨best, hbest_mem, ?_⟩
    rw [hsorted] at hc_sorted hpair
    rcases List.mem_cons.mp hc_sorted with rfl | hrest
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpair).1 c hrest

/-- Maximum `coloringFitness G` across a population `pop` (`0` on `[]`). -/
noncomputable def populationMaxFitness (G : SimpleGraph V) {k : ℕ}
    (pop : List (V → Fin k)) : ℚ :=
  (pop.map (coloringFitness G)).foldr max 0

/-- Definitional unfolding of `populationMaxFitness`. -/
theorem populationMaxFitness_def (G : SimpleGraph V) {k : ℕ} (pop : List (V → Fin k)) :
    populationMaxFitness G pop = (pop.map (coloringFitness G)).foldr max 0 := rfl

/-- Every member of `pop` has fitness at most `populationMaxFitness G pop`. -/
theorem coloringFitness_le_populationMaxFitness (G : SimpleGraph V) {k : ℕ}
    {pop : List (V → Fin k)} {c : V → Fin k} (hc : c ∈ pop) :
    coloringFitness G c ≤ populationMaxFitness G pop := by
  induction pop with
  | nil => cases hc
  | cons d rest ih =>
    simp only [populationMaxFitness, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact le_max_left _ _
    · exact (ih hrest).trans (le_max_right _ _)

/-- On a nonempty population `c₀ :: cs`, `selectBestColoring G c₀ cs` attains
`populationMaxFitness G (c₀ :: cs)`. -/
theorem coloringFitness_selectBestColoring_eq_populationMaxFitness (G : SimpleGraph V) {k : ℕ}
    (c₀ : V → Fin k) (cs : List (V → Fin k)) :
    coloringFitness G (selectBestColoring G c₀ cs) = populationMaxFitness G (c₀ :: cs) := by
  refine le_antisymm
    (coloringFitness_le_populationMaxFitness G (selectBestColoring_mem G c₀ cs)) ?_
  have hub : ∀ l : List (V → Fin k),
      (∀ c ∈ l, coloringFitness G c ≤ coloringFitness G (selectBestColoring G c₀ cs)) →
        populationMaxFitness G l ≤ coloringFitness G (selectBestColoring G c₀ cs) := fun l hl ↦ by
    induction l with
    | nil =>
      simp only [populationMaxFitness, List.map_nil, List.foldr_nil]
      exact (coloringFitness_pos G _).le
    | cons d rest ih =>
      simp only [populationMaxFitness, List.map_cons, List.foldr_cons]
      exact max_le (hl d List.mem_cons_self) (ih fun c hc ↦ hl c (List.mem_cons_of_mem d hc))
  exact hub (c₀ :: cs) fun _ hc ↦ coloringFitness_le_selectBestColoring G hc

/-- Elitist monotonicity of `populationMaxFitness` under `geneticSelectNext` when `1 ≤ n_p`. -/
theorem populationMaxFitness_le_geneticSelectNext (G : SimpleGraph V) {k : ℕ} {n_p : ℕ}
    (hn_p : 1 ≤ n_p) (pop offspring mutated : List (V → Fin k)) :
    populationMaxFitness G pop ≤
      populationMaxFitness G (geneticSelectNext G n_p pop offspring mutated) := by
  cases pop with
  | nil =>
    simp only [populationMaxFitness_def, List.map_nil, List.foldr_nil]
    have hnonneg : ∀ l : List ℚ, 0 ≤ l.foldr max 0 := fun l ↦ by
      induction l with
      | nil => exact le_rfl
      | cons x _ ih => exact ih.trans (le_max_right x _)
    exact hnonneg _
  | cons c₀ cs =>
    rw [← coloringFitness_selectBestColoring_eq_populationMaxFitness G c₀ cs]
    have hmem : selectBestColoring G c₀ cs ∈ (c₀ :: cs) ++ offspring ++ mutated :=
      List.mem_append_left _ (List.mem_append_left _ (selectBestColoring_mem G c₀ cs))
    obtain ⟨c', hc', hle⟩ := exists_mem_geneticSelectNext_le_coloringFitness G hn_p hmem
    exact hle.trans (coloringFitness_le_populationMaxFitness G hc')

/-- One generation of the genetic algorithm via `genOffspring`, `genMutated`, and
`geneticSelectNext`. -/
noncomputable def geneticStep (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (genOffspring genMutated : List (V → Fin k) → List (V → Fin k))
    (pop : List (V → Fin k)) : List (V → Fin k) :=
  geneticSelectNext G n_p pop (genOffspring pop) (genMutated pop)

/-- Definitional unfolding of `geneticStep`. -/
theorem geneticStep_def (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (genOffspring genMutated : List (V → Fin k) → List (V → Fin k))
    (pop : List (V → Fin k)) :
    geneticStep G n_p genOffspring genMutated pop =
      geneticSelectNext G n_p pop (genOffspring pop) (genMutated pop) := rfl

/-- Iterative population evolution of the genetic algorithm over `rem` remaining generations from
generation `t`, stopping early if any individual achieves fitness `1`. -/
noncomputable def geneticRunPop (G : SimpleGraph V) {k : ℕ} (n_p : ℕ)
    (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k)) :
    ℕ → ℕ → List (V → Fin k) → List (V → Fin k)
  | _, 0, pop => pop
  | t, rem + 1, pop =>
    if pop.any (fun c ↦ decide (coloringFitness G c = 1)) then pop
    else
      geneticRunPop G n_p genOffspring genMutated (t + 1) rem
        (geneticSelectNext G n_p pop (genOffspring t pop) (genMutated t pop))

/-- `geneticRunPop` preserves nonemptiness of the population when `1 ≤ n_p`. -/
theorem geneticRunPop_ne_nil (G : SimpleGraph V) {k : ℕ} {n_p : ℕ} (hn_p : 1 ≤ n_p)
    (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k))
    (t rem : ℕ) {pop : List (V → Fin k)} (hpop : pop ≠ []) :
    geneticRunPop G n_p genOffspring genMutated t rem pop ≠ [] := by
  induction rem generalizing t pop with
  | zero => exact hpop
  | succ rem ih =>
    simp only [geneticRunPop]
    split_ifs
    · exact hpop
    · exact ih (t + 1) (geneticSelectNext_ne_nil G hn_p hpop _ _)

/-- Highest-fitness individual in a nonempty population `pop`. -/
noncomputable def populationBest (G : SimpleGraph V) {k : ℕ} :
    (pop : List (V → Fin k)) → pop ≠ [] → V → Fin k
  | c₀ :: cs, _ => selectBestColoring G c₀ cs

/-- `populationBest` attains `populationMaxFitness G pop`. -/
theorem coloringFitness_populationBest (G : SimpleGraph V) {k : ℕ}
    (pop : List (V → Fin k)) (hpop : pop ≠ []) :
    coloringFitness G (populationBest G pop hpop) = populationMaxFitness G pop := by
  cases pop with
  | nil => exact False.elim (hpop rfl)
  | cons c₀ cs => exact coloringFitness_selectBestColoring_eq_populationMaxFitness G c₀ cs

/-- Full execution of the genetic algorithm over at most `maxIt` generations on a nonempty initial
population `pop` (`n_p ≥ 1`), stopping early if an individual reaches fitness `1` and returning a
highest-fitness individual in the final population. -/
noncomputable def geneticRun (G : SimpleGraph V) {k : ℕ} {n_p : ℕ} (hn_p : 1 ≤ n_p)
    (maxIt : ℕ) (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k))
    (pop : List (V → Fin k)) (hpop : pop ≠ []) : V → Fin k :=
  populationBest G (geneticRunPop G n_p genOffspring genMutated 0 maxIt pop)
    (geneticRunPop_ne_nil G hn_p genOffspring genMutated 0 maxIt hpop)

/-- Definitional unfolding of `geneticRun`. -/
theorem geneticRun_def (G : SimpleGraph V) {k : ℕ} {n_p : ℕ} (hn_p : 1 ≤ n_p)
    (maxIt : ℕ) (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k))
    (pop : List (V → Fin k)) (hpop : pop ≠ []) :
    geneticRun G hn_p maxIt genOffspring genMutated pop hpop =
      populationBest G (geneticRunPop G n_p genOffspring genMutated 0 maxIt pop)
        (geneticRunPop_ne_nil G hn_p genOffspring genMutated 0 maxIt hpop) := rfl

/-- Elitist best-fitness monotonicity across `geneticRun`: the returned individual's fitness is at
least `populationMaxFitness G pop`. -/
theorem populationMaxFitness_le_coloringFitness_geneticRun (G : SimpleGraph V) {k : ℕ} {n_p : ℕ}
    (hn_p : 1 ≤ n_p) (maxIt : ℕ)
    (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k))
    (pop : List (V → Fin k)) (hpop : pop ≠ []) :
    populationMaxFitness G pop ≤
      coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) := by
  have hpop_le : ∀ t rem (p : List (V → Fin k)),
      populationMaxFitness G p ≤
        populationMaxFitness G (geneticRunPop G n_p genOffspring genMutated t rem p) := by
    intro t rem
    induction rem generalizing t with
    | zero => intro _; exact le_rfl
    | succ rem ih =>
      intro p; simp only [geneticRunPop]; split_ifs
      · exact le_rfl
      · exact (populationMaxFitness_le_geneticSelectNext G hn_p p _ _).trans (ih (t + 1) _)
  rw [geneticRun_def, coloringFitness_populationBest]
  exact hpop_le 0 maxIt pop

/-- Every individual `c ∈ pop` has fitness at most that of the individual returned by
`geneticRun`. -/
theorem coloringFitness_le_geneticRun (G : SimpleGraph V) {k : ℕ} {n_p : ℕ} (hn_p : 1 ≤ n_p)
    (maxIt : ℕ) (genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k))
    {pop : List (V → Fin k)} (hpop : pop ≠ []) {c : V → Fin k} (hc : c ∈ pop) :
    coloringFitness G c ≤
      coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) :=
  (coloringFitness_le_populationMaxFitness G hc).trans
    (populationMaxFitness_le_coloringFitness_geneticRun G hn_p maxIt genOffspring genMutated pop
      hpop)

/-- Soundness of the genetic algorithm on finite graphs: the returned individual `best` satisfies
`coloringFitness G best = 1 ↔ IsPackingColoring G best`. -/
@[grind =]
theorem coloringFitness_geneticRun_eq_one_iff [Finite V] {G : SimpleGraph V} {k n_p : ℕ}
    {hn_p : 1 ≤ n_p} {maxIt : ℕ}
    {genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k)}
    {pop : List (V → Fin k)} {hpop : pop ≠ []} :
    coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) = 1 ↔
      IsPackingColoring G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) :=
  coloringFitness_eq_one_iff

/-- When `geneticRun` reaches fitness `1` on a finite graph, `PackingColorable G k` holds. -/
theorem packingColorable_of_coloringFitness_geneticRun_eq_one [Finite V] {G : SimpleGraph V}
    {k n_p : ℕ} {hn_p : 1 ≤ n_p} {maxIt : ℕ}
    {genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k)}
    {pop : List (V → Fin k)} {hpop : pop ≠ []}
    (h : coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) = 1) :
    PackingColorable G k :=
  packingColorable_of_coloringFitness_eq_one h

/-- When `geneticRun` reaches fitness `1` on a finite graph, `packingChromaticNumber G ≤ k`. -/
theorem packingChromaticNumber_le_of_coloringFitness_geneticRun_eq_one [Finite V]
    {G : SimpleGraph V} {k n_p : ℕ} {hn_p : 1 ≤ n_p} {maxIt : ℕ}
    {genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k)}
    {pop : List (V → Fin k)} {hpop : pop ≠ []}
    (h : coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) = 1) :
    packingChromaticNumber G ≤ k :=
  packingChromaticNumber_le_of_coloringFitness_eq_one h

/-- When `geneticRun` reaches fitness `1` and `k ≤ Nat.card V`, `AdmitsPackingPartition G k`. -/
theorem admitsPackingPartition_of_coloringFitness_geneticRun_eq_one [Finite V]
    {G : SimpleGraph V} {k n_p : ℕ} {hn_p : 1 ≤ n_p} {maxIt : ℕ}
    {genOffspring genMutated : ℕ → List (V → Fin k) → List (V → Fin k)}
    {pop : List (V → Fin k)} {hpop : pop ≠ []}
    (h : coloringFitness G (geneticRun G hn_p maxIt genOffspring genMutated pop hpop) = 1)
    (hk : k ≤ Nat.card V) :
    AdmitsPackingPartition G k :=
  admitsPackingPartition_of_coloringFitness_eq_one h hk

end GeneticAlgorithm

/-! ### 6. Concrete Genetic-Algorithm Witness on `pathGraph 4` ($k = 3$) -/

section GeneticWitness

/-- First conflicting parent $3$-coloring `(0, 0, 1, 2)` on `pathGraph 4`. -/
def gaParentOne : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- Second conflicting parent $3$-coloring `(1, 1, 0, 1)` on `pathGraph 4`. -/
def gaParentTwo : Fin 4 → Fin 3 := ![1, 1, 0, 1]

/-- Exact packing $3$-coloring `(0, 1, 0, 2)` on `pathGraph 4`. -/
def gaOptThree : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- `gaParentOne` has fitness `1 / 2 < 1` (`1` conflict) on `pathGraph 4`. -/
theorem coloringFitness_gaParentOne :
    coloringFitness (SimpleGraph.pathGraph 4) gaParentOne = 1 / 2 := by
  have hc : conflictCount (SimpleGraph.pathGraph 4) gaParentOne = 1 :=
    conflictCount_pathGraph_eq (by decide)
  rw [coloringFitness_def, hc]; norm_num

/-- `gaParentOne` is not a valid packing coloring of `pathGraph 4`. -/
theorem not_isPackingColoring_gaParentOne :
    ¬ IsPackingColoring (SimpleGraph.pathGraph 4) gaParentOne := by
  rw [← coloringFitness_lt_one_iff, coloringFitness_gaParentOne]; norm_num

/-- `gaParentTwo` has fitness `1 / 3 < 1` (`2` conflicts) on `pathGraph 4`. -/
theorem coloringFitness_gaParentTwo :
    coloringFitness (SimpleGraph.pathGraph 4) gaParentTwo = 1 / 3 := by
  have hc : conflictCount (SimpleGraph.pathGraph 4) gaParentTwo = 2 :=
    conflictCount_pathGraph_eq (by decide)
  rw [coloringFitness_def, hc]; norm_num

/-- `gaParentTwo` is not a valid packing coloring of `pathGraph 4`. -/
theorem not_isPackingColoring_gaParentTwo :
    ¬ IsPackingColoring (SimpleGraph.pathGraph 4) gaParentTwo := by
  rw [← coloringFitness_lt_one_iff, coloringFitness_gaParentTwo]; norm_num

/-- `crossover2` at vertices `1` and `2` combines `gaParentOne` and `gaParentTwo` into
`gaOptThree`. -/
theorem crossover2_gaParents_eq_opt :
    crossover2 gaParentOne gaParentTwo 1 2 = gaOptThree := by
  funext i; fin_cases i <;> decide

/-- `mutateSwap` at vertices `1` and `2` mutates `gaParentOne` into `gaOptThree`. -/
theorem mutateSwap_gaParentOne_eq_opt :
    mutateSwap gaParentOne 1 2 = gaOptThree := by
  funext i; fin_cases i <;> decide

/-- `gaOptThree = ![0, 1, 0, 2]` is an exact packing $3$-coloring of `pathGraph 4`. -/
theorem isPackingColoring_gaOptThree :
    IsPackingColoring (SimpleGraph.pathGraph 4) gaOptThree :=
  conflictCount_eq_zero_iff.mp (conflictCount_pathGraph_eq (by decide))

/-- `gaOptThree` achieves maximum fitness `1` on `pathGraph 4`. -/
theorem coloringFitness_gaOptThree :
    coloringFitness (SimpleGraph.pathGraph 4) gaOptThree = 1 :=
  coloringFitness_eq_one_iff.mpr isPackingColoring_gaOptThree

/-- Concrete elitist selection witness on `pathGraph 4` ($n_p = 2$, $k = 3$): `geneticSelectNext`
on `[gaParentOne, gaParentTwo]`, `[crossover2 gaParentOne gaParentTwo 1 2]`, and `[mutateSwap
gaParentTwo 0 2]` selects `gaOptThree` as the top individual (`head? = some gaOptThree`). -/
theorem head?_geneticSelectNext_pathGraph_four :
    (geneticSelectNext (SimpleGraph.pathGraph 4) 2
      [gaParentOne, gaParentTwo]
      [crossover2 gaParentOne gaParentTwo 1 2]
      [mutateSwap gaParentTwo 0 2]).head? = some gaOptThree := by
  have hmut_c : conflictCount (SimpleGraph.pathGraph 4) (mutateSwap gaParentTwo 0 2) = 3 :=
    conflictCount_pathGraph_eq (by decide)
  have hmut_lt : coloringFitness (SimpleGraph.pathGraph 4) (mutateSwap gaParentTwo 0 2) < 1 := by
    rw [coloringFitness_lt_one_iff, ← conflictCount_pos_iff]; omega
  let sel := geneticSelectNext (SimpleGraph.pathGraph 4) 2 [gaParentOne, gaParentTwo]
    [crossover2 gaParentOne gaParentTwo 1 2] [mutateSwap gaParentTwo 0 2]
  have hne : sel ≠ [] :=
    geneticSelectNext_ne_nil (SimpleGraph.pathGraph 4) (by decide) (by simp) _ _
  have hpair : sel.Pairwise
      (fun c₁ c₂ ↦ coloringFitness (SimpleGraph.pathGraph 4) c₂ ≤
        coloringFitness (SimpleGraph.pathGraph 4) c₁) :=
    pairwise_fitness_geneticSelectNext (SimpleGraph.pathGraph 4) 2 [gaParentOne, gaParentTwo]
      [crossover2 gaParentOne gaParentTwo 1 2] [mutateSwap gaParentTwo 0 2]
  have hmem_opt : gaOptThree ∈ [gaParentOne, gaParentTwo] ++
      [crossover2 gaParentOne gaParentTwo 1 2] ++ [mutateSwap gaParentTwo 0 2] := by
    rw [crossover2_gaParents_eq_opt]; simp
  obtain ⟨c', hc', hle⟩ := exists_mem_geneticSelectNext_le_coloringFitness
    (SimpleGraph.pathGraph 4) (by decide : 1 ≤ 2) hmem_opt
  change c' ∈ sel at hc'
  rw [coloringFitness_gaOptThree] at hle
  change sel.head? = some gaOptThree
  cases hsel : sel with
  | nil => exact False.elim (hne hsel)
  | cons top rest =>
    simp only [List.head?_cons, Option.some.injEq]
    have htop_ge : 1 ≤ coloringFitness (SimpleGraph.pathGraph 4) top := by
      rw [hsel] at hc' hpair
      rcases List.mem_cons.mp hc' with rfl | hrest
      · exact hle
      · exact hle.trans ((List.pairwise_cons.mp hpair).1 c' hrest)
    have htop_eq1 : coloringFitness (SimpleGraph.pathGraph 4) top = 1 :=
      le_antisymm (coloringFitness_le_one _ _) htop_ge
    have htop_mem : top ∈ [gaParentOne, gaParentTwo] ++
        [crossover2 gaParentOne gaParentTwo 1 2] ++ [mutateSwap gaParentTwo 0 2] := by
      refine mem_geneticSelectNext_subset (SimpleGraph.pathGraph 4) 2 _ _ _ ?_
      change top ∈ sel; rw [hsel]; exact List.mem_cons_self
    rw [crossover2_gaParents_eq_opt] at htop_mem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at htop_mem
    rcases htop_mem with ((rfl | rfl) | rfl) | rfl
    · rw [coloringFitness_gaParentOne] at htop_eq1; norm_num at htop_eq1
    · rw [coloringFitness_gaParentTwo] at htop_eq1; norm_num at htop_eq1
    · rfl
    · exact absurd htop_eq1 hmut_lt.ne

/-- One generation of `geneticRun` on `pathGraph 4` from `[gaParentOne, gaParentTwo]` using
`crossover2` and `mutateSwap` produces a valid packing $3$-coloring of fitness `1`. -/
theorem isPackingColoring_geneticRun_pathGraph_four :
    IsPackingColoring (SimpleGraph.pathGraph 4)
      (geneticRun (SimpleGraph.pathGraph 4) (by decide : 1 ≤ 2) 1
        (fun _ _ ↦ [crossover2 gaParentOne gaParentTwo 1 2])
        (fun _ _ ↦ [mutateSwap gaParentTwo 0 2])
        [gaParentOne, gaParentTwo] (by simp)) := by
  rw [← coloringFitness_geneticRun_eq_one_iff]
  refine le_antisymm (coloringFitness_le_one _ _) ?_
  have hany : ([gaParentOne, gaParentTwo].any fun c ↦
      decide (coloringFitness (SimpleGraph.pathGraph 4) c = 1)) = false := by
    simp [coloringFitness_gaParentOne, coloringFitness_gaParentTwo]
  rw [geneticRun_def, coloringFitness_populationBest]
  simp only [geneticRunPop, hany, Bool.false_eq_true, ↓reduceIte]
  rw [← coloringFitness_gaOptThree]
  exact coloringFitness_le_populationMaxFitness _
    (List.mem_of_head? head?_geneticSelectNext_pathGraph_four)

end GeneticWitness

end Papers.arxiv_2505_06099
