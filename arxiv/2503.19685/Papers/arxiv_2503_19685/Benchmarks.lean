module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni, Derek H. Smith, "On
   Solving the Maximum Flow Problem with Conflict Constraints", arXiv:2503.19685 (v1),
   https://arxiv.org/abs/2503.19685v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2503_19685.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Flow Problem with Conflict Constraints: Benchmark Space, Density Erratum, and Bound Gaps

This module formalizes the experimental benchmark parameter space, the corrected arc-density and
conflict-density definitions on directed graphs and conflict graphs, the formal analysis and
40-node counterexample for the typographical density-formula erratum in the benchmark description,
and the relative percentage bound-gap formulas from Montemanni and Smith (`arXiv:2503.19685v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_19685.benchmarkNodeCounts`,
  `Papers.arxiv_2503_19685.benchmarkDensities`,
  `Papers.arxiv_2503_19685.benchmarkCapSettings`,
  `Papers.arxiv_2503_19685.benchmarkCapInterval`: the four benchmark parameter sets and their
  capacity positivity and product-grid cardinality properties (`80` graph/conflict triples and
  `160` full parameter tuples matching the `160` benchmark instances).
* `Papers.arxiv_2503_19685.arcDensity`, `Papers.arxiv_2503_19685.conflictDensity`: corrected
  rational density ratios $m / (n(n-1))$ and $2w / (m(m-1))$ on `Digraph` and `SimpleGraph`
  carriers, with boundedness, monotonicity, and binomial-coefficient identities.
* `Papers.arxiv_2503_19685.printedArcDensity`,
  `Papers.arxiv_2503_19685.printedConflictDensity`,
  `Papers.arxiv_2503_19685.printedArcDensity_notMem_benchmarkDensities`,
  `Papers.arxiv_2503_19685.printedConflictDensity_notMem_benchmarkDensities`: literal printed
  benchmark formulas and universal impossibility showing they never lie in `benchmarkDensities`.
* `Papers.arxiv_2503_19685.suvakWitnessDigraph`,
  `Papers.arxiv_2503_19685.suvakWitnessConflictGraph`,
  `Papers.arxiv_2503_19685.suvakWitnessFlow`,
  `Papers.arxiv_2503_19685.suvakWitness_errata_counterexample`: explicit 40-node, 468-arc,
  54,639-conflict feasible MFPC witness with capacities in `[10, 15]`, positive conflict-free
  flow, `arcDensity = 3 / 10`, and `conflictDensity = 1 / 2`.
* `Papers.arxiv_2503_19685.lowerBoundGap`, `Papers.arxiv_2503_19685.upperBoundGap`,
  `Papers.arxiv_2503_19685.closed_instance_gap_iff`: relative percentage bound-gap formulas and
  exact sign characterizations for improved bounds and newly closed instances.

## Source correspondence

* Computational Experiments (Benchmark Instances) of `arXiv:2503.19685v1`: benchmark parameter sets
  for node counts, arc densities, conflict densities, capacity intervals, and positive-flow
  feasibility.
* Computational Experiments (Experimental Results) of `arXiv:2503.19685v1`: percentage lower-bound
  and upper-bound gap formulas relative to previously best-known bounds.

## Formalization Notes

* In the Benchmark Instances subsection of `arXiv:2503.19685v1`, the printed benchmark formulas
  $p = mn(n-1)$ and $d = 2wm(m-1)$ omit the division signs in $m / (n(n-1))$ and $2w / (m(m-1))$;
  for integer counts $n, m, w$, the literal products are integers and never take values in
  $\{0.3, 0.4, 0.5, 0.6\}$.
-/

public section

namespace Papers.arxiv_2503_19685

open Finset

/-! ### Benchmark parameter space -/

section BenchmarkParameters

/-- Node counts $n \in \{40, 50, 60, 70, 80\}$ in the benchmark suite. -/
def benchmarkNodeCounts : Finset ℕ :=
  {40, 50, 60, 70, 80}

theorem benchmarkNodeCounts_def :
    benchmarkNodeCounts = {40, 50, 60, 70, 80} := by
  rfl

/-- There are `5` distinct node counts in `benchmarkNodeCounts`. -/
theorem card_benchmarkNodeCounts : benchmarkNodeCounts.card = 5 := by
  decide

/-- Rational density values $\{0.3, 0.4, 0.5, 0.6\}$ shared by the arc-density and
conflict-density parameters. -/
def benchmarkDensities : Finset ℚ :=
  {3 / 10, 2 / 5, 1 / 2, 3 / 5}

theorem benchmarkDensities_def :
    benchmarkDensities = {3 / 10, 2 / 5, 1 / 2, 3 / 5} := by
  rfl

/-- There are `4` distinct density values in `benchmarkDensities`. -/
theorem card_benchmarkDensities : benchmarkDensities.card = 4 := by
  rw [benchmarkDensities_def]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num

/-- Capacity-range settings $I \in \{1, 2\}$ in the benchmark suite. -/
def benchmarkCapSettings : Finset ℕ :=
  {1, 2}

theorem benchmarkCapSettings_def :
    benchmarkCapSettings = {1, 2} := by
  rfl

/-- There are `2` capacity-range settings in `benchmarkCapSettings`. -/
theorem card_benchmarkCapSettings : benchmarkCapSettings.card = 2 := by
  decide

/-- Integer capacity interval associated with setting `setting`: `[10, 15]` for `setting = 1`,
`[15, 20]` for `setting = 2`, and empty otherwise. -/
def benchmarkCapInterval (setting : ℕ) : Set ℕ :=
  if setting = 1 then Set.Icc 10 15
  else if setting = 2 then Set.Icc 15 20
  else ∅

theorem benchmarkCapInterval_def (setting : ℕ) :
    benchmarkCapInterval setting =
      if setting = 1 then Set.Icc 10 15
      else if setting = 2 then Set.Icc 15 20
      else ∅ := by
  rfl

@[simp]
theorem benchmarkCapInterval_one : benchmarkCapInterval 1 = Set.Icc 10 15 := by
  simp [benchmarkCapInterval_def]

@[simp]
theorem benchmarkCapInterval_two : benchmarkCapInterval 2 = Set.Icc 15 20 := by
  simp [benchmarkCapInterval_def]

/-- Every capacity drawn from `benchmarkCapInterval setting` for a valid benchmark setting
`setting ∈ benchmarkCapSettings` is strictly positive, consistent with $u_{ij} \in \mathbb{N}^+$. -/
theorem pos_of_mem_benchmarkCapInterval {setting c : ℕ}
    (hs : setting ∈ benchmarkCapSettings) (hc : c ∈ benchmarkCapInterval setting) :
    0 < c := by
  simp only [benchmarkCapSettings_def, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · rw [benchmarkCapInterval_one, Set.mem_Icc] at hc
    omega
  · rw [benchmarkCapInterval_two, Set.mem_Icc] at hc
    omega

/-- The Cartesian product of the three graph/conflict parameters `(n, p, d)` has cardinality
`5 * 4 * 4 = 80`. -/
theorem card_benchmarkGraphParameterGrid :
    (benchmarkNodeCounts ×ˢ benchmarkDensities ×ˢ benchmarkDensities).card = 80 := by
  simp only [Finset.card_product, card_benchmarkNodeCounts, card_benchmarkDensities]

/-- Combining all four benchmark parameters `(n, p, d, I)` yields `5 * 4 * 4 * 2 = 160` benchmark
parameter tuples, matching the `160` benchmark instances. -/
theorem card_benchmarkParameterGrid :
    (benchmarkNodeCounts ×ˢ benchmarkDensities ×ˢ benchmarkDensities ×ˢ
      benchmarkCapSettings).card = 160 := by
  simp only [Finset.card_product, card_benchmarkNodeCounts, card_benchmarkDensities,
    card_benchmarkCapSettings]

end BenchmarkParameters

/-! ### Repaired arc density and conflict density -/

section Densities

variable {V : Type*}

/-- The arc density $m / (n(n-1))$ of a finite digraph `G` on `n` vertices with `m` arcs. -/
def arcDensity (G : Digraph V) [Fintype V] [Fintype (Arc G)] : ℚ :=
  (Fintype.card (Arc G) : ℚ) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

theorem arcDensity_def (G : Digraph V) [Fintype V] [Fintype (Arc G)] :
    arcDensity G =
      (Fintype.card (Arc G) : ℚ) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
  rfl

private theorem card_mul_pred_pos {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  exact mul_pos h1 h2

/-- Arc density is nonnegative whenever the graph has at least two vertices. -/
theorem arcDensity_nonneg (G : Digraph V) [Fintype V] [Fintype (Arc G)]
    (hV : 2 ≤ Fintype.card V) : 0 ≤ arcDensity G := by
  rw [arcDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (card_mul_pred_pos hV).le

/-- A loopless finite digraph on `n` vertices has at most `n * (n - 1)` arcs. -/
theorem card_arc_le_mul_pred (G : Digraph V) [Std.Irrefl G.Adj] [Fintype V]
    [Fintype (Arc G)] :
    Fintype.card (Arc G) ≤ Fintype.card V * (Fintype.card V - 1) := by
  calc
    Fintype.card (Arc G) ≤ Fintype.card ↑(Finset.univ : Finset V).offDiag := by
      refine Fintype.card_le_of_injective
        (fun a : Arc G ↦ (⟨a.1, Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h ↦ irrefl a.1.2 (h ▸ a.2)⟩⟩ : ↑(Finset.univ : Finset V).offDiag)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.mk.inj hab)
    _ = (Finset.univ : Finset V).offDiag.card := Fintype.card_coe _
    _ = Fintype.card V * Fintype.card V - Fintype.card V := by
      rw [Finset.offDiag_card, Finset.card_univ]
    _ = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]

/-- The arc density of any loopless finite digraph on at least two vertices is at most `1`. -/
theorem arcDensity_le_one (G : Digraph V) [Std.Irrefl G.Adj] [Fintype V] [Fintype (Arc G)]
    (hV : 2 ≤ Fintype.card V) : arcDensity G ≤ 1 := by
  rw [arcDensity_def]
  refine (div_le_one (card_mul_pred_pos hV)).2 ?_
  have hle : (Fintype.card (Arc G) : ℚ) ≤ ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℚ) := by
    exact_mod_cast card_arc_le_mul_pred G
  have hcast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have h1 : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  exact hle.trans_eq hcast

/-- The empty digraph has arc density `0`. -/
theorem arcDensity_bot [Fintype V] [Fintype (Arc (⊥ : Digraph V))] :
    arcDensity (⊥ : Digraph V) = 0 := by
  have hempty : IsEmpty (Arc (⊥ : Digraph V)) :=
    ⟨fun a ↦ (Digraph.bot_adj a.1.1 a.1.2).1 a.2⟩
  rw [arcDensity_def, Fintype.card_eq_zero, Nat.cast_zero, zero_div]

/-- A complete loopless digraph (`G.Adj = (· ≠ ·)`) on at least two vertices has arc density `1`. -/
theorem arcDensity_eq_one_of_complete_loopless (G : Digraph V) [Fintype V] [Fintype (Arc G)]
    (hG : G.Adj = (· ≠ ·)) (hV : 2 ≤ Fintype.card V) : arcDensity G = 1 := by
  let e : Arc G ≃ ↑(Finset.univ : Finset V).offDiag :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_offDiag.2
        ⟨Finset.mem_univ _, Finset.mem_univ _, by rw [hG] at hp; exact hp⟩⟩
      invFun := fun p ↦ ⟨p.1, by rw [hG]; exact (Finset.mem_offDiag.1 p.2).2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card (Arc G) = Fintype.card V * (Fintype.card V - 1) := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
      Nat.mul_sub_left_distrib, mul_one]
  have hpos : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≠ 0 :=
    (card_mul_pred_pos hV).ne'
  have h1 : 1 ≤ Fintype.card V := by omega
  rw [arcDensity_def, hcard, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, div_self hpos]

/-- The conflict density $2w / (m(m-1))$ of a conflict simple graph `H` on `Arc G`, where `m` is
the number of arcs and `w = H.edgeFinset.card` is the number of conflicting arc pairs. -/
def conflictDensity {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] : ℚ :=
  (2 * (H.edgeFinset.card : ℚ)) /
    ((Fintype.card (Arc G) : ℚ) * ((Fintype.card (Arc G) : ℚ) - 1))

theorem conflictDensity_def {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] :
    conflictDensity H =
      (2 * (H.edgeFinset.card : ℚ)) /
        ((Fintype.card (Arc G) : ℚ) * ((Fintype.card (Arc G) : ℚ) - 1)) := by
  rfl

private theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [heq, Nat.mul_div_right _ (by decide)]
  · have heq : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [heq, Nat.mul_div_right _ (by decide)]

/-- When the underlying network has at least two arcs, `conflictDensity H` equals the fraction
`H.edgeFinset.card / (Fintype.card (Arc G)).choose 2`. -/
theorem conflictDensity_eq_div_choose_two {G : Digraph V} [Fintype (Arc G)]
    (H : SimpleGraph (Arc G)) [DecidableRel H.Adj] (hm : 2 ≤ Fintype.card (Arc G)) :
    conflictDensity H = (H.edgeFinset.card : ℚ) / (((Fintype.card (Arc G)).choose 2 : ℕ) : ℚ) := by
  have h1 : 1 ≤ Fintype.card (Arc G) := by omega
  have hmul : (Fintype.card (Arc G) : ℚ) * ((Fintype.card (Arc G) : ℚ) - 1) =
      2 * (((Fintype.card (Arc G)).choose 2 : ℕ) : ℚ) := by
    have hnat : ((2 * (Fintype.card (Arc G)).choose 2 : ℕ) : ℚ) =
        ((Fintype.card (Arc G) * (Fintype.card (Arc G) - 1) : ℕ) : ℚ) := by
      exact_mod_cast two_mul_choose_two (Fintype.card (Arc G))
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hnat
    exact hnat.symm
  rw [conflictDensity_def, hmul, mul_div_mul_left _ _ two_ne_zero]

/-- Conflict density is nonnegative whenever the network has at least two arcs. -/
theorem conflictDensity_nonneg {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] (hm : 2 ≤ Fintype.card (Arc G)) : 0 ≤ conflictDensity H := by
  rw [conflictDensity_def]
  exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (card_mul_pred_pos hm).le

/-- A conflict-free network (`H = ⊥`) has conflict density `0`. -/
theorem conflictDensity_bot {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] (hH : H = ⊥) : conflictDensity H = 0 := by
  have hcard : H.edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
    exact hH
  rw [conflictDensity_def, hcard, Nat.cast_zero, mul_zero, zero_div]

/-- A complete conflict graph (`H = ⊤`) on at least two arcs has conflict density `1`. -/
theorem conflictDensity_top {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] (hH : H = ⊤) (hm : 2 ≤ Fintype.card (Arc G)) :
    conflictDensity H = 1 := by
  classical
  have hedge : H.edgeFinset = (⊤ : SimpleGraph (Arc G)).edgeFinset := by
    ext e
    simp [hH]
  have hcard : H.edgeFinset.card = (Fintype.card (Arc G)).choose 2 := by
    rw [hedge, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hpos : (0 : ℚ) < (((Fintype.card (Arc G)).choose 2 : ℕ) : ℚ) := by
    have hnat : 0 < 2 * (Fintype.card (Arc G)).choose 2 := by
      rw [two_mul_choose_two]
      exact Nat.mul_pos (by omega) (by omega)
    have hc : 0 < (Fintype.card (Arc G)).choose 2 := by omega
    exact_mod_cast hc
  rw [conflictDensity_eq_div_choose_two H hm, hcard, div_self hpos.ne']

/-- Every conflict graph on a network with at least two arcs has conflict density at most `1`. -/
theorem conflictDensity_le_one {G : Digraph V} [Fintype (Arc G)] (H : SimpleGraph (Arc G))
    [DecidableRel H.Adj] (hm : 2 ≤ Fintype.card (Arc G)) : conflictDensity H ≤ 1 := by
  rw [conflictDensity_eq_div_choose_two H hm]
  have hpos : (0 : ℚ) < (((Fintype.card (Arc G)).choose 2 : ℕ) : ℚ) := by
    have hnat : 0 < 2 * (Fintype.card (Arc G)).choose 2 := by
      rw [two_mul_choose_two]
      exact Nat.mul_pos (by omega) (by omega)
    have hc : 0 < (Fintype.card (Arc G)).choose 2 := by omega
    exact_mod_cast hc
  refine (div_le_one hpos).2 ?_
  exact_mod_cast H.card_edgeFinset_le_card_choose_two

end Densities

/-! ### Source erratum: printed benchmark density formulas and 40-node counterexample -/

section DensityErratum

/-- The literal printed arc-density expression $mn(n-1)$, omitting the division sign in
$m / (n(n-1))$. -/
def printedArcDensity (n m : ℕ) : ℚ :=
  (m : ℚ) * (n : ℚ) * ((n : ℚ) - 1)

theorem printedArcDensity_def (n m : ℕ) :
    printedArcDensity n m = (m : ℚ) * (n : ℚ) * ((n : ℚ) - 1) := by
  rfl

/-- The literal printed conflict-density expression $2wm(m-1)$, omitting the division sign in
$2w / (m(m-1))$. -/
def printedConflictDensity (m w : ℕ) : ℚ :=
  2 * (w : ℚ) * (m : ℚ) * ((m : ℚ) - 1)

theorem printedConflictDensity_def (m w : ℕ) :
    printedConflictDensity m w = 2 * (w : ℚ) * (m : ℚ) * ((m : ℚ) - 1) := by
  rfl

private theorem intCast_notMem_benchmarkDensities (k : ℤ) :
    (k : ℚ) ∉ benchmarkDensities := by
  intro hk
  simp only [benchmarkDensities_def, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h
  · have hq : ((10 * k : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz := Int.cast_injective hq
    omega
  · have hq : ((5 * k : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz := Int.cast_injective hq
    omega
  · have hq : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz := Int.cast_injective hq
    omega
  · have hq : ((5 * k : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz := Int.cast_injective hq
    omega

/-- For every natural-number node count `n` and arc count `m`, the printed arc-density expression
`printedArcDensity n m` is an integer and therefore never belongs to `benchmarkDensities`. -/
theorem printedArcDensity_notMem_benchmarkDensities (n m : ℕ) :
    printedArcDensity n m ∉ benchmarkDensities := by
  have heq : printedArcDensity n m = (((m : ℤ) * (n : ℤ) * ((n : ℤ) - 1) : ℤ) : ℚ) := by
    rw [printedArcDensity_def]
    push_cast
    ring
  rw [heq]
  exact intCast_notMem_benchmarkDensities _

/-- For every natural-number arc count `m` and conflict count `w`, the printed conflict-density
expression `printedConflictDensity m w` is an integer and therefore never belongs to
`benchmarkDensities`. -/
theorem printedConflictDensity_notMem_benchmarkDensities (m w : ℕ) :
    printedConflictDensity m w ∉ benchmarkDensities := by
  have heq : printedConflictDensity m w = ((2 * (w : ℤ) * (m : ℤ) * ((m : ℤ) - 1) : ℤ) : ℚ) := by
    rw [printedConflictDensity_def]
    push_cast
    ring
  rw [heq]
  exact intCast_notMem_benchmarkDensities _

/-- A concrete 40-vertex loopless digraph with `468` arcs (all outgoing non-loop arcs from vertices
`0, ..., 11` to all other vertices in `Fin 40`), matching the benchmark configuration
`(n = 40, p = 0.3)` (`12 * 39 = 468`, `468 / (40 * 39) = 3 / 10`). -/
def suvakWitnessDigraph : Digraph (Fin 40) where
  Adj i j := i.val < 12 ∧ i ≠ j

/-- `suvakWitnessDigraph` is loopless (irreflexive). -/
instance instIrreflSuvakWitnessDigraphAdj : Std.Irrefl suvakWitnessDigraph.Adj :=
  ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency in `suvakWitnessDigraph` is decidable. -/
instance instDecidableRelSuvakWitnessDigraphAdj : DecidableRel suvakWitnessDigraph.Adj :=
  inferInstanceAs (DecidableRel (fun i j : Fin 40 ↦ i.val < 12 ∧ i ≠ j))

/-- The direct source-to-sink arc `(0, 39)` in `suvakWitnessDigraph`. -/
def suvakDirectArc : Arc suvakWitnessDigraph :=
  ⟨(0, 39), ⟨by norm_num, by simp [Fin.ext_iff]⟩⟩

private def rawWitnessArcEquiv : Arc suvakWitnessDigraph ≃ Fin 468 where
  toFun a :=
    ⟨39 * a.1.1.val + (if a.1.2.val < a.1.1.val then a.1.2.val else a.1.2.val - 1), by
      have hi : a.1.1.val < 12 := a.2.1
      have hj : a.1.2.val < 40 := a.1.2.isLt
      have hne : a.1.1.val ≠ a.1.2.val := Fin.val_ne_of_ne a.2.2
      split_ifs <;> omega⟩
  invFun idx :=
    let iVal := idx.val / 39
    let kVal := idx.val % 39
    let jVal := if kVal < iVal then kVal else kVal + 1
    ⟨(⟨iVal, by have := idx.isLt; omega⟩,
      ⟨jVal, by have := idx.isLt; dsimp only [jVal, kVal, iVal]; split_ifs <;> omega⟩),
      ⟨by have := idx.isLt; dsimp only [iVal]; omega, by
        intro h
        have hval := congrArg Fin.val h
        have := idx.isLt
        dsimp only [iVal, jVal, kVal] at hval
        split_ifs at hval <;> omega⟩⟩
  left_inv a := by
    have hi : a.1.1.val < 12 := a.2.1
    have hj : a.1.2.val < 40 := a.1.2.isLt
    have hne : a.1.1.val ≠ a.1.2.val := Fin.val_ne_of_ne a.2.2
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      dsimp
      split_ifs <;> omega
    · apply Fin.ext
      dsimp
      split_ifs <;> omega
  right_inv idx := by
    have hidx := idx.isLt
    apply Fin.ext
    dsimp
    split_ifs <;> omega

/-- Explicit bijection between the `468` arcs of `suvakWitnessDigraph` and `Fin 468`, sending
`suvakDirectArc` (`(0, 39)`) to `467`. -/
def suvakWitnessArcEquiv : Arc suvakWitnessDigraph ≃ Fin 468 :=
  rawWitnessArcEquiv.trans (Equiv.swap 38 467)

/-- `suvakWitnessArcEquiv` maps `suvakDirectArc` to `467` in `Fin 468`. -/
theorem suvakWitnessArcEquiv_directArc :
    suvakWitnessArcEquiv suvakDirectArc = 467 := by
  have hraw : rawWitnessArcEquiv suvakDirectArc = 38 := by
    apply Fin.ext
    dsimp [rawWitnessArcEquiv, suvakDirectArc]
  change Equiv.swap (38 : Fin 468) 467 (rawWitnessArcEquiv suvakDirectArc) = 467
  rw [hraw, Equiv.swap_apply_left]

/-- `suvakWitnessDigraph` has exactly `468` directed arcs. -/
theorem card_arc_suvakWitnessDigraph : Fintype.card (Arc suvakWitnessDigraph) = 468 := by
  rw [Fintype.card_congr suvakWitnessArcEquiv, Fintype.card_fin]

/-- `suvakWitnessDigraph` has corrected arc density `3 / 10` (`0.3 ∈ benchmarkDensities`). -/
theorem arcDensity_suvakWitnessDigraph : arcDensity suvakWitnessDigraph = 3 / 10 := by
  rw [arcDensity_def, card_arc_suvakWitnessDigraph, Fintype.card_fin]
  norm_num

/-- Uniform benchmark arc capacities `10 ∈ [10, 15]` on `suvakWitnessDigraph`. -/
def suvakWitnessCap : Arc suvakWitnessDigraph → ℕ :=
  fun _ ↦ 10

/-- Every arc capacity under `suvakWitnessCap` belongs to `benchmarkCapInterval 1`. -/
theorem suvakWitnessCap_mem_interval (a : Arc suvakWitnessDigraph) :
    suvakWitnessCap a ∈ benchmarkCapInterval 1 := by
  rw [benchmarkCapInterval_one, Set.mem_Icc]
  dsimp [suvakWitnessCap]
  omega

/-- Every arc capacity under `suvakWitnessCap` is strictly positive. -/
theorem suvakWitnessCap_pos (a : Arc suvakWitnessDigraph) : 0 < suvakWitnessCap a :=
  pos_of_mem_benchmarkCapInterval (by simp [benchmarkCapSettings_def])
    (suvakWitnessCap_mem_interval a)

/-- Auxiliary conflict simple graph on `Fin 468` with `54,639` edges (`234 * 233` bipartite
conflicts between `{0, ..., 233}` and `{234, ..., 466}` together with `117` disjoint-pair conflicts
within `{0, ..., 233}`) and isolated vertex `467`. -/
def suvakRawConflictGraph : SimpleGraph (Fin 468) where
  Adj u v :=
    (u.val < 234 ∧ 234 ≤ v.val ∧ v.val < 467) ∨
    (v.val < 234 ∧ 234 ≤ u.val ∧ u.val < 467) ∨
    (u.val < 234 ∧ v.val < 234 ∧ u.val / 2 = v.val / 2 ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h | h
    · omega
    · omega
    · exact h.2.2.2 rfl⟩

/-- Adjacency in `suvakRawConflictGraph` is decidable. -/
instance instDecidableRelSuvakRawConflictGraphAdj : DecidableRel suvakRawConflictGraph.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 468 ↦
    (u.val < 234 ∧ 234 ≤ v.val ∧ v.val < 467) ∨
    (v.val < 234 ∧ 234 ≤ u.val ∧ u.val < 467) ∨
    (u.val < 234 ∧ v.val < 234 ∧ u.val / 2 = v.val / 2 ∧ u ≠ v)))

private theorem suvakRawConflictGraph_adj (u v : Fin 468) :
    suvakRawConflictGraph.Adj u v ↔
      (u.val < 234 ∧ 234 ≤ v.val ∧ v.val < 467) ∨
      (v.val < 234 ∧ 234 ≤ u.val ∧ u.val < 467) ∨
      (u.val < 234 ∧ v.val < 234 ∧ u.val / 2 = v.val / 2 ∧ u ≠ v) :=
  Iff.rfl

private theorem not_suvakRawConflictGraph_adj_467 (u : Fin 468) :
    ¬suvakRawConflictGraph.Adj 467 u := by
  intro h
  rcases h with h | h | h
  · exact absurd h.1 (by decide)
  · exact absurd h.2.2 (by decide)
  · exact absurd h.1 (by decide)

private def rawSortedToSum (a b : ℕ) : (Fin 234 × Fin 233) ⊕ Fin 117 :=
  if h : a < 234 ∧ 234 ≤ b ∧ b < 467 then
    Sum.inl (⟨a, h.1⟩, ⟨b - 234, by omega⟩)
  else if h' : a < 234 then
    Sum.inr ⟨a / 2, by omega⟩
  else
    Sum.inr 0

private theorem rawSortedToSum_inl {a b : ℕ} (ha : a < 234) (hb1 : 234 ≤ b) (hb2 : b < 467) :
    rawSortedToSum a b = Sum.inl (⟨a, ha⟩, ⟨b - 234, by omega⟩) := by
  unfold rawSortedToSum
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨ha, hb1, hb2⟩)

private theorem rawSortedToSum_inr {a b : ℕ} (ha : a < 234) (hb : b < 234) :
    rawSortedToSum a b = Sum.inr ⟨a / 2, by omega⟩ := by
  unfold rawSortedToSum
  split_ifs with h1
  · omega
  · rfl

private def rawPairToSum (u v : Fin 468) : (Fin 234 × Fin 233) ⊕ Fin 117 :=
  rawSortedToSum (min u.val v.val) (max u.val v.val)

private theorem rawPairToSum_comm (u v : Fin 468) : rawPairToSum u v = rawPairToSum v u := by
  simp only [rawPairToSum, min_comm u.val v.val, max_comm u.val v.val]

private def suvakRawEdgeEquivInvFun :
    (Fin 234 × Fin 233) ⊕ Fin 117 → suvakRawConflictGraph.edgeSet
  | Sum.inl (x, y) =>
    ⟨s(⟨x.val, by omega⟩, ⟨234 + y.val, by omega⟩), by
      have hy := y.isLt
      rw [SimpleGraph.mem_edgeSet, suvakRawConflictGraph_adj]
      exact Or.inl ⟨x.isLt, by dsimp; omega, by dsimp; omega⟩⟩
  | Sum.inr k =>
    ⟨s(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩), by
      have hk := k.isLt
      rw [SimpleGraph.mem_edgeSet, suvakRawConflictGraph_adj]
      refine Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩)
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega⟩

private theorem suvakRawEdgeEquiv_left_inv_le {u v : Fin 468} (huv : u.val ≤ v.val)
    (he : suvakRawConflictGraph.Adj u v) :
    (suvakRawEdgeEquivInvFun (rawPairToSum u v)).1 = s(u, v) := by
  change (suvakRawEdgeEquivInvFun (rawSortedToSum (min u.val v.val) (max u.val v.val))).1 = s(u, v)
  rw [min_eq_left huv, max_eq_right huv]
  rcases he with h | h | h
  · rw [rawSortedToSum_inl h.1 h.2.1 h.2.2]
    dsimp only [suvakRawEdgeEquivInvFun]
    have hu : (⟨u.val, by omega⟩ : Fin 468) = u := Fin.ext rfl
    have hv : (⟨234 + (v.val - 234), by omega⟩ : Fin 468) = v := Fin.ext (by dsimp; omega)
    rw [hu, hv]
  · omega
  · have hne : u.val ≠ v.val := Fin.val_ne_of_ne h.2.2.2
    rw [rawSortedToSum_inr h.1 h.2.1]
    dsimp only [suvakRawEdgeEquivInvFun]
    have hu : (⟨2 * (u.val / 2), by omega⟩ : Fin 468) = u := Fin.ext (by dsimp; omega)
    have hv : (⟨2 * (u.val / 2) + 1, by omega⟩ : Fin 468) = v := Fin.ext (by dsimp; omega)
    rw [hu, hv]

private def suvakRawEdgeEquiv :
    suvakRawConflictGraph.edgeSet ≃ (Fin 234 × Fin 233) ⊕ Fin 117 where
  toFun e := Sym2.lift ⟨rawPairToSum, rawPairToSum_comm⟩ e.1
  invFun := suvakRawEdgeEquivInvFun
  left_inv e := by
    obtain ⟨ev, he⟩ := e
    induction ev using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      apply Subtype.ext
      change (suvakRawEdgeEquivInvFun (rawPairToSum u v)).1 = s(u, v)
      rcases le_total u.val v.val with huv | hvu
      · exact suvakRawEdgeEquiv_left_inv_le huv he
      · rw [rawPairToSum_comm u v, Sym2.eq_swap]
        exact suvakRawEdgeEquiv_left_inv_le hvu he.symm
  right_inv z := by
    rcases z with ⟨x, y⟩ | k
    · change rawSortedToSum (min x.val (234 + y.val)) (max x.val (234 + y.val)) = Sum.inl (x, y)
      have hx : x.val < 234 := x.isLt
      have hy : y.val < 233 := y.isLt
      have hle : x.val ≤ 234 + y.val := by omega
      rw [min_eq_left hle, max_eq_right hle, rawSortedToSum_inl hx (by omega) (by omega)]
      apply congrArg Sum.inl
      apply Prod.ext
      · exact Fin.ext rfl
      · apply Fin.ext
        dsimp
        omega
    · change rawSortedToSum (min (2 * k.val) (2 * k.val + 1)) (max (2 * k.val) (2 * k.val + 1)) =
        Sum.inr k
      have hk : k.val < 117 := k.isLt
      have hle : 2 * k.val ≤ 2 * k.val + 1 := by omega
      rw [min_eq_left hle, max_eq_right hle, rawSortedToSum_inr (by omega) (by omega)]
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp
      omega

private theorem card_suvakRawConflictGraph_edgeFinset :
    suvakRawConflictGraph.edgeFinset.card = 54639 := by
  rw [SimpleGraph.edgeFinset_card, Fintype.card_congr suvakRawEdgeEquiv,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- Conflict relation on `Arc suvakWitnessDigraph` with `54,639` conflicting arc pairs and zero
conflicts incident to `suvakDirectArc`. -/
def suvakWitnessConflict : Arc suvakWitnessDigraph → Set (Arc suvakWitnessDigraph) :=
  fun a ↦ {b | suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b)}

theorem suvakWitnessConflict_def (a : Arc suvakWitnessDigraph) :
    suvakWitnessConflict a =
      {b | suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b)} := by
  rfl

@[simp]
theorem mem_suvakWitnessConflict_iff (a b : Arc suvakWitnessDigraph) :
    b ∈ suvakWitnessConflict a ↔
      suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b) :=
  Iff.rfl

/-- `suvakWitnessConflict` is symmetric and irreflexive. -/
theorem suvakWitnessIsSymmIrrefl : IsSymmetricIrreflConflict suvakWitnessConflict := by
  rw [isSymmetricIrreflConflict_def]
  refine ⟨fun a b ↦ ?_, fun a ha ↦ suvakRawConflictGraph.loopless.irrefl _ ha⟩
  change suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b) ↔
    suvakRawConflictGraph.Adj (suvakWitnessArcEquiv b) (suvakWitnessArcEquiv a)
  exact suvakRawConflictGraph.adj_comm _ _

/-- Conflict simple graph on `Arc suvakWitnessDigraph` induced by `suvakWitnessConflict`. -/
def suvakWitnessConflictGraph : SimpleGraph (Arc suvakWitnessDigraph) :=
  conflictSimpleGraph suvakWitnessConflict suvakWitnessIsSymmIrrefl

theorem suvakWitnessConflictGraph_def :
    suvakWitnessConflictGraph =
      conflictSimpleGraph suvakWitnessConflict suvakWitnessIsSymmIrrefl := by
  rfl

@[simp]
theorem suvakWitnessConflictGraph_adj (a b : Arc suvakWitnessDigraph) :
    suvakWitnessConflictGraph.Adj a b ↔
      suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b) := by
  rw [suvakWitnessConflictGraph_def, conflictSimpleGraph_adj, mem_suvakWitnessConflict_iff]

/-- Adjacency in `suvakWitnessConflictGraph` is decidable. -/
instance instDecidableRelSuvakWitnessConflictGraphAdj :
    DecidableRel suvakWitnessConflictGraph.Adj :=
  fun a b ↦ decidable_of_iff
    (suvakRawConflictGraph.Adj (suvakWitnessArcEquiv a) (suvakWitnessArcEquiv b))
    (suvakWitnessConflictGraph_adj a b).symm

/-- `suvakWitnessConflictGraph` has exactly `54,639` conflict edges. -/
theorem card_suvakWitnessConflictGraph_edgeFinset :
    suvakWitnessConflictGraph.edgeFinset.card = 54639 := by
  let iso : suvakWitnessConflictGraph ≃g suvakRawConflictGraph :=
    { toEquiv := suvakWitnessArcEquiv
      map_rel_iff' := fun {a b} ↦ (suvakWitnessConflictGraph_adj a b).symm }
  rw [SimpleGraph.Iso.card_edgeFinset_eq iso, card_suvakRawConflictGraph_edgeFinset]

/-- `suvakWitnessConflictGraph` has corrected conflict density `1 / 2`
(`0.5 ∈ benchmarkDensities`). -/
theorem conflictDensity_suvakWitnessConflictGraph :
    conflictDensity suvakWitnessConflictGraph = 1 / 2 := by
  rw [conflictDensity_def, card_suvakWitnessConflictGraph_edgeFinset, card_arc_suvakWitnessDigraph]
  norm_num

/-- No arc of `suvakWitnessDigraph` conflicts with `suvakDirectArc`. -/
theorem suvakDirectArc_notMem_conflict (b : Arc suvakWitnessDigraph) :
    b ∉ suvakWitnessConflict suvakDirectArc := by
  rw [mem_suvakWitnessConflict_iff, suvakWitnessArcEquiv_directArc]
  exact not_suvakRawConflictGraph_adj_467 _

private def suvakDirectHom : suvakWitnessDigraph.AdjHom 0 39 :=
  ⟨suvakDirectArc.2⟩

/-- Feasible conflict-free `0`–`39` flow on `suvakWitnessDigraph` routing `10` units along the
conflict-free direct arc `suvakDirectArc`. -/
noncomputable def suvakWitnessFlow :
    ConflictFlow suvakWitnessDigraph suvakWitnessCap suvakWitnessConflict 0 39 where
  toFun := TauCeti.Assignment.single suvakDirectHom 10
  mem_Icc := by
    refine ⟨fun i j e ↦ ?_, fun i j e ↦ ?_⟩
    · rw [TauCeti.Assignment.single_apply]
      split_ifs <;> norm_num
    · rw [TauCeti.Assignment.single_apply, capAssignment_apply]
      dsimp only [suvakWitnessCap]
      split_ifs <;> norm_num
  conserve v hv0 hv39 := by
    rw [TauCeti.excessAt_single]
    simp [hv0, hv39]
  excessAt_sink_nonneg := by
    rw [TauCeti.excessAt_single]
    simp
  conflictFree a b hab hpos := by
    have ha : a = suvakDirectArc := by
      by_contra hne
      have hsig :
          (⟨a.1.1, a.1.2, ⟨a.2⟩⟩ : Σ x y, suvakWitnessDigraph.AdjHom x y) ≠
            ⟨0, 39, suvakDirectHom⟩ := by
        intro hEq
        have hx : a.1.1 = 0 := congrArg Sigma.fst hEq
        have hy : a.1.2 = 39 := by
          have := congrArg (fun p : Σ x y, suvakWitnessDigraph.AdjHom x y ↦ p.2.1) hEq
          exact this
        exact hne (Subtype.ext (Prod.ext hx hy))
      have hzero : arcFlow (TauCeti.Assignment.single suvakDirectHom (10 : ℤ)) a = 0 := by
        rw [arcFlow_def]
        exact TauCeti.Assignment.single_apply_of_ne suvakDirectHom (10 : ℤ) hsig
      omega
    subst ha
    exact suvakDirectArc_notMem_conflict b hab

/-- `suvakWitnessFlow` carries strictly positive total flow `10`. -/
theorem suvakWitnessFlow_val : suvakWitnessFlow.val = 10 := by
  rw [ConflictFlow.val_eq_excessAt_sink]
  change TauCeti.excessAt (TauCeti.Assignment.single suvakDirectHom 10) 39 = 10
  rw [TauCeti.excessAt_single]
  simp

/-- `suvakWitnessDigraph` has a strictly positive maximum conflict-free flow value. -/
theorem pos_maxConflictFlowVal_suvakWitness :
    0 < maxConflictFlowVal suvakWitnessDigraph suvakWitnessCap suvakWitnessConflict 0 39 :=
  lt_of_lt_of_le (by rw [suvakWitnessFlow_val]; norm_num) suvakWitnessFlow.val_le_maxConflictFlowVal

/-- Complete 40-node, 468-arc, 54,639-conflict benchmark counterexample demonstrating that
`suvakWitnessDigraph` satisfies every standing MFPC and benchmark-suite requirement while the
printed formulas `printedArcDensity` and `printedConflictDensity` fail to lie in
`benchmarkDensities`. -/
theorem suvakWitness_errata_counterexample :
    Fintype.card (Fin 40) ∈ benchmarkNodeCounts ∧
    Std.Irrefl suvakWitnessDigraph.Adj ∧
    (1 ∈ benchmarkCapSettings ∧
      ∀ a : Arc suvakWitnessDigraph, suvakWitnessCap a ∈ benchmarkCapInterval 1) ∧
    (0 : Fin 40) ≠ 39 ∧
    0 < maxConflictFlowVal suvakWitnessDigraph suvakWitnessCap suvakWitnessConflict 0 39 ∧
    arcDensity suvakWitnessDigraph = 3 / 10 ∧
    arcDensity suvakWitnessDigraph ∈ benchmarkDensities ∧
    conflictDensity suvakWitnessConflictGraph = 1 / 2 ∧
    conflictDensity suvakWitnessConflictGraph ∈ benchmarkDensities ∧
    printedArcDensity (Fintype.card (Fin 40)) (Fintype.card (Arc suvakWitnessDigraph)) ∉
      benchmarkDensities ∧
    printedConflictDensity (Fintype.card (Arc suvakWitnessDigraph))
      suvakWitnessConflictGraph.edgeFinset.card ∉ benchmarkDensities := by
  refine ⟨?_, inferInstance, ⟨?_, suvakWitnessCap_mem_interval⟩, ?_,
    pos_maxConflictFlowVal_suvakWitness, arcDensity_suvakWitnessDigraph, ?_,
    conflictDensity_suvakWitnessConflictGraph, ?_,
    printedArcDensity_notMem_benchmarkDensities _ _,
    printedConflictDensity_notMem_benchmarkDensities _ _⟩
  · simp [benchmarkNodeCounts_def]
  · simp [benchmarkCapSettings_def]
  · simp [Fin.ext_iff]
  · rw [arcDensity_suvakWitnessDigraph]
    simp [benchmarkDensities_def]
  · rw [conflictDensity_suvakWitnessConflictGraph]
    simp [benchmarkDensities_def]

end DensityErratum

/-! ### Relative percentage bound-gap formulas -/

section BoundGaps

/-- Percentage lower-bound gap $100 \cdot (BK_{LB} - LB) / BK_{LB}$ relative to the
previously best-known lower bound `bkLB`. -/
noncomputable def lowerBoundGap (bkLB lb : ℝ) : ℝ :=
  100 * ((bkLB - lb) / bkLB)

theorem lowerBoundGap_def (bkLB lb : ℝ) :
    lowerBoundGap bkLB lb = 100 * ((bkLB - lb) / bkLB) := by
  rfl

/-- Percentage upper-bound gap $100 \cdot (UB - BK_{UB}) / BK_{UB}$ relative to the
previously best-known upper bound `bkUB`. -/
noncomputable def upperBoundGap (bkUB ub : ℝ) : ℝ :=
  100 * ((ub - bkUB) / bkUB)

theorem upperBoundGap_def (bkUB ub : ℝ) :
    upperBoundGap bkUB ub = 100 * ((ub - bkUB) / bkUB) := by
  rfl

/-- Matching the previously best-known lower bound produces gap `0`. -/
@[simp]
theorem lowerBoundGap_self (bkLB : ℝ) : lowerBoundGap bkLB bkLB = 0 := by
  rw [lowerBoundGap_def, sub_self, zero_div, mul_zero]

/-- Matching the previously best-known upper bound produces gap `0`. -/
@[simp]
theorem upperBoundGap_self (bkUB : ℝ) : upperBoundGap bkUB bkUB = 0 := by
  rw [upperBoundGap_def, sub_self, zero_div, mul_zero]

/-- For positive `bkLB`, the lower-bound gap is strictly negative if and only if `lb` strictly
improves `bkLB` (`bkLB < lb`). -/
theorem lowerBoundGap_neg_iff {bkLB lb : ℝ} (h : 0 < bkLB) :
    lowerBoundGap bkLB lb < 0 ↔ bkLB < lb := by
  rw [lowerBoundGap_def]
  constructor
  · intro hlt
    have hdiv : (bkLB - lb) / bkLB < 0 := by linarith
    rcases div_neg_iff.1 hdiv with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · intro hlt
    have hdiv : (bkLB - lb) / bkLB < 0 := div_neg_iff.2 (Or.inr ⟨by linarith, h⟩)
    linarith

/-- For positive `bkLB`, the lower-bound gap is strictly positive if and only if `lb < bkLB`. -/
theorem lowerBoundGap_pos_iff {bkLB lb : ℝ} (h : 0 < bkLB) :
    0 < lowerBoundGap bkLB lb ↔ lb < bkLB := by
  rw [lowerBoundGap_def, mul_pos_iff_of_pos_left (by norm_num), div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨by linarith, h⟩

/-- For positive `bkLB`, the lower-bound gap is nonpositive if and only if `bkLB ≤ lb`. -/
theorem lowerBoundGap_nonpos_iff {bkLB lb : ℝ} (h : 0 < bkLB) :
    lowerBoundGap bkLB lb ≤ 0 ↔ bkLB ≤ lb := by
  rw [← not_lt, lowerBoundGap_pos_iff h, not_lt]

/-- For positive `bkLB`, the lower-bound gap is nonnegative if and only if `lb ≤ bkLB`. -/
theorem lowerBoundGap_nonneg_iff {bkLB lb : ℝ} (h : 0 < bkLB) :
    0 ≤ lowerBoundGap bkLB lb ↔ lb ≤ bkLB := by
  rw [← not_lt, lowerBoundGap_neg_iff h, not_lt]

/-- For positive `bkLB`, the lower-bound gap equals `0` if and only if `lb = bkLB`. -/
theorem lowerBoundGap_eq_zero_iff {bkLB lb : ℝ} (h : 0 < bkLB) :
    lowerBoundGap bkLB lb = 0 ↔ lb = bkLB := by
  rw [lowerBoundGap_def, mul_eq_zero, div_eq_zero_iff]
  constructor
  · intro hzero
    rcases hzero with h100 | (hnum | hden)
    · norm_num at h100
    · linarith
    · exact absurd hden h.ne'
  · rintro rfl
    exact Or.inr (Or.inl (sub_self _))

/-- For positive `bkUB`, the upper-bound gap is strictly negative if and only if `ub` strictly
improves `bkUB` (`ub < bkUB`). -/
theorem upperBoundGap_neg_iff {bkUB ub : ℝ} (h : 0 < bkUB) :
    upperBoundGap bkUB ub < 0 ↔ ub < bkUB := by
  rw [upperBoundGap_def]
  constructor
  · intro hlt
    have hdiv : (ub - bkUB) / bkUB < 0 := by linarith
    rcases div_neg_iff.1 hdiv with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith
  · intro hlt
    have hdiv : (ub - bkUB) / bkUB < 0 := div_neg_iff.2 (Or.inr ⟨by linarith, h⟩)
    linarith

/-- For positive `bkUB`, the upper-bound gap is strictly positive if and only if `bkUB < ub`. -/
theorem upperBoundGap_pos_iff {bkUB ub : ℝ} (h : 0 < bkUB) :
    0 < upperBoundGap bkUB ub ↔ bkUB < ub := by
  rw [upperBoundGap_def, mul_pos_iff_of_pos_left (by norm_num), div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨by linarith, h⟩

/-- For positive `bkUB`, the upper-bound gap is nonpositive if and only if `ub ≤ bkUB`. -/
theorem upperBoundGap_nonpos_iff {bkUB ub : ℝ} (h : 0 < bkUB) :
    upperBoundGap bkUB ub ≤ 0 ↔ ub ≤ bkUB := by
  rw [← not_lt, upperBoundGap_pos_iff h, not_lt]

/-- For positive `bkUB`, the upper-bound gap is nonnegative if and only if `bkUB ≤ ub`. -/
theorem upperBoundGap_nonneg_iff {bkUB ub : ℝ} (h : 0 < bkUB) :
    0 ≤ upperBoundGap bkUB ub ↔ bkUB ≤ ub := by
  rw [← not_lt, upperBoundGap_neg_iff h, not_lt]

/-- For positive `bkUB`, the upper-bound gap equals `0` if and only if `ub = bkUB`. -/
theorem upperBoundGap_eq_zero_iff {bkUB ub : ℝ} (h : 0 < bkUB) :
    upperBoundGap bkUB ub = 0 ↔ ub = bkUB := by
  rw [upperBoundGap_def, mul_eq_zero, div_eq_zero_iff]
  constructor
  · intro hzero
    rcases hzero with h100 | (hnum | hden)
    · norm_num at h100
    · linarith
    · exact absurd hden h.ne'
  · rintro rfl
    exact Or.inr (Or.inl (sub_self _))

/-- Any strictly positive upper bound `ub` with respect to a positive `bkUB` has relative
upper-bound percentage gap strictly above `-100`. -/
theorem gt_neg_hundred_upperBoundGap {bkUB ub : ℝ} (hbk : 0 < bkUB) (hub : 0 < ub) :
    -100 < upperBoundGap bkUB ub := by
  rw [upperBoundGap_def, sub_div, div_self hbk.ne']
  have hpos : 0 < 100 * (ub / bkUB) := mul_pos (by norm_num) (div_pos hub hbk)
  linarith

/-- Whenever an exact optimum `opt` satisfies `bkLB ≤ opt ≤ bkUB` with `0 < bkLB`, both relative
percentage gaps are nonpositive, and the instance was previously open (`bkLB < bkUB`) if and only
if at least one of the two bounds strictly improved (`lowerBoundGap < 0 ∨ upperBoundGap < 0`). -/
theorem closed_instance_gap_iff {bkLB bkUB opt : ℝ} (hbkLB : 0 < bkLB)
    (hlb : bkLB ≤ opt) (hub : opt ≤ bkUB) :
    (lowerBoundGap bkLB opt ≤ 0 ∧ upperBoundGap bkUB opt ≤ 0) ∧
      (bkLB < bkUB ↔ lowerBoundGap bkLB opt < 0 ∨ upperBoundGap bkUB opt < 0) := by
  have hbkUB : 0 < bkUB := lt_of_lt_of_le hbkLB (hlb.trans hub)
  refine ⟨⟨(lowerBoundGap_nonpos_iff hbkLB).2 hlb, (upperBoundGap_nonpos_iff hbkUB).2 hub⟩, ?_⟩
  rw [lowerBoundGap_neg_iff hbkLB, upperBoundGap_neg_iff hbkUB]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    linarith
  · rintro (h | h)
    · exact lt_of_lt_of_le h hub
    · exact lt_of_le_of_lt hlb h

end BoundGaps

end Papers.arxiv_2503_19685
