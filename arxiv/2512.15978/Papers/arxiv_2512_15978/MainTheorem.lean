module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Halfpap, "A note on the rainbow
   Turán number of brooms with length 2 handles", arXiv:2512.15978,
   https://arxiv.org/abs/2512.15978. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_15978.EvenClaims
public import Papers.arxiv_2512_15978.GoodSubgraphColoring
public import Papers.arxiv_2512_15978.Structural

import PaperLib.Combinatorics.EdgeColoring.Plantholt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Rainbow Turán Theorem, Plantholt's Theorem, Refutation of JR, and Extremal Characterizations

This module assembles the full proof of Theorem 1.2 of
`arXiv:2512.15978` for all $k \ge 2$ under standard Lean axioms, formalizes Theorem 2.2
(Plantholt's Theorem, `main.tex`, lines 320–322) and its arbitrary-good-subgraph consequences
(`main.tex`, lines 340, 354, 369) via the allowlisted external pillar
`SimpleGraph.colorable_lineGraph_of_plantholt`, refutes Theorem 1.1 in the
two exceptional cases $k \in \{2, 4\}$, establishes the full divisible-case extremal
characterizations (`main.tex`, line 369), and provides a compiling counterexample for the
divisibility typo (`k ∣ n` vs `(k + 1) ∣ n`) in Section 2 (`main.tex`, line 330).

## Axiom profile

- Theorem 1.2 (`corrected_theorem`), all branch theorems and explicit error bounds, Claim 2
  (`claim_good_subgraphs`), the refutation of Theorem 1.1 (`not_jr_theorem_two`,
  `not_jr_theorem_four`), `isExtremal_two_or_four_of_regular_colorable`,
  `isExtremal_even_ge_six_broomGraph_two_iff`, and `odd_divisible_by_k_not_tight_counterexample`
  depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 2.2 (`plantholt_theorem`) and the arbitrary-good-subgraph consequences
  (`isKEdgeColorable_of_card_edges_eq_sq_div_two`, `isKEdgeColorable_of_isGoodSubgraph`,
  `hasRainbowFreeProperColoring_of_isGoodSubgraph`,
  `corrected_theorem_even_iff_exists_isGoodSubgraph`, and
  `isExtremal_even_ge_six_iff_components_isGoodSubgraph`) additionally use the allowlisted
  `PaperLib` pillar `SimpleGraph.colorable_lineGraph_of_plantholt` (Plantholt, 1981).

## Main declarations

- `Papers.arxiv_2512_15978.plantholt_theorem`,
  `Papers.arxiv_2512_15978.isKEdgeColorable_of_card_edges_eq_sq_div_two`,
  `Papers.arxiv_2512_15978.isKEdgeColorable_of_isGoodSubgraph`,
  `Papers.arxiv_2512_15978.hasRainbowFreeProperColoring_of_isGoodSubgraph`:
  Theorem 2.2 (Plantholt's Theorem) and rainbow-$B_{k,2}$-freeness of arbitrary good subgraphs.
- `Papers.arxiv_2512_15978.hasRainbowFreeProperColoring_goodCycleSubgraph`,
  `Papers.arxiv_2512_15978.div_mul_sq_div_two_le_rainbowExtremalNumber_of_even_ge_six`,
  `Papers.arxiv_2512_15978.two_mul_add_one_mul_rainbowExtremalNumber_le_of_even`,
  `Papers.arxiv_2512_15978.rainbowExtremalNumber_broomGraph_two_of_even_ge_six_of_dvd`:
  exact even-$k \ge 6$ lower, upper, and divisible-case bounds (under standard Lean axioms).
- `Papers.arxiv_2512_15978.two_mul_card_edgeFinset_le_sub_one_mul_of_no_good`,
  `Papers.arxiv_2512_15978.two_mul_card_edgeFinset_le_three_mul_of_four`,
  `Papers.arxiv_2512_15978.two_mul_rainbowExtremalNumber_broomGraph_four_two_le`,
  `Papers.arxiv_2512_15978.claim_good_subgraphs`,
  `Papers.arxiv_2512_15978.corrected_theorem_even_iff_exists_isGoodSubgraph`:
  no-good-subgraph density drop, exact $k = 4$ upper bound $2\,\mathrm{ex}^*(n, B_{4,2}) \le 3n$,
  combined Claim 2, and the good-subgraph asymptotic equivalence
  (`main.tex`, line 354).
- `Papers.arxiv_2512_15978.abs_rainbowExtremalNumber_sub_odd_le`,
  `Papers.arxiv_2512_15978.abs_rainbowExtremalNumber_sub_two_le`,
  `Papers.arxiv_2512_15978.abs_rainbowExtremalNumber_sub_four_le`,
  `Papers.arxiv_2512_15978.abs_rainbowExtremalNumber_sub_even_ge_six_le`,
  `Papers.arxiv_2512_15978.corrected_theorem_odd`,
  `Papers.arxiv_2512_15978.corrected_theorem_two_or_four`,
  `Papers.arxiv_2512_15978.corrected_theorem_even_ge_six`,
  `Papers.arxiv_2512_15978.corrected_theorem`: explicit error bounds and asymptotic Big-$O$
  statements of `\label{corrected theorem}` for all $k \ge 2$ (under standard Lean axioms).
- `Papers.arxiv_2512_15978.not_jr_theorem_two`,
  `Papers.arxiv_2512_15978.not_jr_theorem_four`: refutation of `\label{JR theorem}` for
  $k \in \{2, 4\}$.
- `Papers.arxiv_2512_15978.isExtremal_two_or_four_of_regular_colorable`,
  `Papers.arxiv_2512_15978.isExtremal_even_ge_six_broomGraph_two_iff`,
  `Papers.arxiv_2512_15978.isExtremal_even_ge_six_iff_components_isGoodSubgraph`: extremal
  characterizations from the concluding discussion (`main.tex`, line 369).
- `Papers.arxiv_2512_15978.odd_divisible_by_k_not_tight_counterexample`: compiling counterexample
  (`k = 3`, `n = 6`) for the `k ∣ n` divisibility typo on `main.tex`, line 330.

## Source correspondence

- `main.tex`, lines 152–172, lines 320–322 (Theorem 2.2, Plantholt's Theorem), lines 325–367
  (proof of `\label{corrected theorem}`), and line 369 (extremal
  constructions).

## Formalization Notes

- `main.tex`, line 330 states "If $n$ is divisible by $k$" where divisibility by $k + 1$ is needed
  (matching "taking $\frac{n}{k+1}$ disjoint ... copies of $K_{k+1}$" in the same sentence and
  line 369); disproved for $k = 3$, $n = 6$ in `odd_divisible_by_k_not_tight_counterexample`.
-/

public section

namespace Papers.arxiv_2512_15978

open Asymptotics Filter Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Good-subgraph rainbow-freeness and even-$k \ge 6$ bounds -/

section GoodSubgraphBounds

private lemma isKEdgeColoring_of_isProper_fin_of_degree_eq {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ}
    {c : H.EdgeLabeling (Fin k)} (hprop : H.IsProperEdgeColoring c)
    {v : U} (hdeg : H.degree v = k) :
    IsKEdgeColoring H k c := by
  classical
  rw [isKEdgeColoring_iff]
  refine ⟨Set.finite_range c, ?_⟩
  let f : H.neighborFinset v → Fin k := fun z ↦ c.get v z.1 ((H.mem_neighborFinset v z.1).1 z.2)
  have hfinj : Function.Injective f := by
    intro z₁ z₂ heq
    exact Subtype.ext ((isProperEdgeColoring_iff_forall_adj.1 hprop) v z₁.1 z₂.1
      ((H.mem_neighborFinset v z₁.1).1 z₁.2) ((H.mem_neighborFinset v z₂.1).1 z₂.2) heq)
  have hcard_eq : Fintype.card (H.neighborFinset v) = Fintype.card (Fin k) := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdeg, Fintype.card_fin]
  have hfsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard_eq⟩).2
  have hrange : Set.range (fun e : H.edgeSet ↦ c e) = Set.univ := by
    ext a
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨z, hz⟩ := hfsurj a
    exact ⟨⟨s(v, z.1), (H.mem_neighborFinset v z.1).1 z.2⟩, hz⟩
  have hrange' : Set.range c = Set.univ := hrange
  rw [hrange', Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Theorem 2.2 (Plantholt's Theorem)** (`main.tex`, lines 320–322): for even $k > 0$ and any
simple graph $G$ with $|V(G)| = k + 1$ and $\Delta(G) = k$, $G$ is properly $k$-edge-colorable if
and only if $|E(G)| \le k^2 / 2$. -/
theorem plantholt_theorem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (heven : Even k) (hk : 0 < k) (hcard : Fintype.card V = k + 1)
    (hmax : G.maxDegree = k) :
    IsKEdgeColorable G k ↔ #G.edgeFinset ≤ k ^ 2 / 2 := by
  rw [isKEdgeColorable_def]
  exact colorable_lineGraph_iff_card_edgeFinset_le_of_plantholt G heven hk hcard hmax

/-- Observation from `main.tex`, line 340: every subgraph $H$ of $K_{k+1}$ ($k > 0$ even) with
exactly $k^2 / 2$ edges has $\Delta(H) = k$ and is properly $k$-edge-colorable by Plantholt's
Theorem. -/
theorem isKEdgeColorable_of_card_edges_eq_sq_div_two {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hcard : Fintype.card U = k + 1)
    (hedges : #H.edgeFinset = k ^ 2 / 2) :
    IsKEdgeColorable H k := by
  rw [isKEdgeColorable_def]
  exact colorable_lineGraph_of_card_edgeFinset_eq_sq_div_two H heven hk hcard hedges

/-- Every good subgraph of $K_{k+1}$ ($k > 0$ even) is properly $k$-edge-colorable. -/
theorem isKEdgeColorable_of_isGoodSubgraph {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ}
    (heven : Even k) (hk : 0 < k) (hgood : IsGoodSubgraph k H) :
    IsKEdgeColorable H k := by
  obtain ⟨hcard, hedges, _⟩ := isGoodSubgraph_iff.1 hgood
  exact isKEdgeColorable_of_card_edges_eq_sq_div_two heven hk hcard hedges

private theorem hasRainbowFreeProperColoring_of_isGoodSubgraph_and_isKEdgeColorable {U : Type*}
    [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hgood : IsGoodSubgraph k H) (hcol : IsKEdgeColorable H k) :
    HasRainbowFreeProperColoring (broomGraph k 2) H := by
  obtain ⟨hcard, hedges, hno_deg⟩ := isGoodSubgraph_iff.1 hgood
  obtain ⟨c, hprop⟩ := isKEdgeColorable_iff.1 hcol
  obtain ⟨⟨v, hv⟩, _⟩ := exists_degree_eq_k_of_card_edges_eq_sq_div_two heven hcard hedges
  have hkcol : IsKEdgeColoring H k c :=
    isKEdgeColoring_of_isProper_fin_of_degree_eq hprop hv
  have hrf : IsRainbowFree (broomGraph k 2) H c := by
    intro f hf
    obtain ⟨u, hu⟩ :=
      (exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one
        heven hk hcard hedges hprop hkcol).1 ⟨f, hf⟩
    exact hno_deg u hu
  exact hasRainbowFreeProperColoring_of_color hprop hrf

/-- Combining Claim 1 with Plantholt's Theorem (`main.tex`, line 354):
every good subgraph of $K_{k+1}$ ($k \ge 4$ even) admits a rainbow-$B_{k,2}$-free proper
edge-coloring. -/
theorem hasRainbowFreeProperColoring_of_isGoodSubgraph {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ}
    (heven : Even k) (hk : 4 ≤ k) (hgood : IsGoodSubgraph k H) :
    HasRainbowFreeProperColoring (broomGraph k 2) H :=
  hasRainbowFreeProperColoring_of_isGoodSubgraph_and_isKEdgeColorable heven hk hgood
    (isKEdgeColorable_of_isGoodSubgraph heven (by omega) hgood)

/-- For every even $k \ge 6$, the canonical good subgraph `goodCycleSubgraph k`
($= K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$) admits a rainbow-$B_{k,2}$-free proper
edge-coloring (proved directly under standard Lean axioms via `isKEdgeColorable_goodCycleSubgraph`).
-/
theorem hasRainbowFreeProperColoring_goodCycleSubgraph {k : ℕ} (heven : Even k) (hk : 6 ≤ k) :
    HasRainbowFreeProperColoring (broomGraph k 2) (goodCycleSubgraph k) :=
  hasRainbowFreeProperColoring_of_isGoodSubgraph_and_isKEdgeColorable heven (by omega)
    (isGoodSubgraph_goodCycleSubgraph heven hk) (isKEdgeColorable_goodCycleSubgraph heven hk)

/-- Lower bound for even $k \ge 6$: taking $\lfloor n / (k + 1) \rfloor$ disjoint copies of
`goodCycleSubgraph k` yields
$\lfloor n / (k + 1) \rfloor \cdot \frac{k^2}{2} \le \mathrm{ex}^*(n, B_{k,2})$. -/
theorem div_mul_sq_div_two_le_rainbowExtremalNumber_of_even_ge_six {k : ℕ}
    (heven : Even k) (hk : 6 ≤ k) (n : ℕ) :
    (n / (k + 1)) * (k ^ 2 / 2) ≤ rainbowExtremalNumber n (broomGraph k 2) := by
  have h := div_mul_card_edgeFinset_le_rainbowExtremalNumber
    (broomGraph_connected k 2) (hasRainbowFreeProperColoring_goodCycleSubgraph heven hk) n
  have hedges : #(goodCycleSubgraph k).edgeFinset = k ^ 2 / 2 :=
    (isGoodSubgraph_iff.1 (isGoodSubgraph_goodCycleSubgraph heven hk)).2.1
  rw [Fintype.card_fin, hedges] at h
  exact h

/-- Upper bound for even $k \ge 4$: for all $n$,
$2(k + 1)\,\mathrm{ex}^*(n, B_{k,2}) \le k^2 n$. -/
theorem two_mul_add_one_mul_rainbowExtremalNumber_le_of_even {k : ℕ}
    (heven : Even k) (hk : 4 ≤ k) (n : ℕ) :
    2 * (k + 1) * rainbowExtremalNumber n (broomGraph k 2) ≤ k ^ 2 * n := by
  have hpos : 0 < 2 * (k + 1) := by omega
  have hle : rainbowExtremalNumber n (broomGraph k 2) ≤ k ^ 2 * n / (2 * (k + 1)) := by
    rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
    intro G _ hG
    have h2 := two_mul_add_one_mul_edges_le_of_even heven hk hG
    rw [Fintype.card_fin] at h2 ⊢
    exact (Nat.le_div_iff_mul_le hpos).2 (by linarith)
  have hmul := (Nat.le_div_iff_mul_le hpos).1 hle
  linarith

/-- Exact value for even $k \ge 6$ when $(k + 1) \mid n$:
$\mathrm{ex}^*(n, B_{k,2}) = \frac{n}{k + 1} \cdot \frac{k^2}{2}$ and
$2(k + 1)\,\mathrm{ex}^*(n, B_{k,2}) = k^2 n$. -/
theorem rainbowExtremalNumber_broomGraph_two_of_even_ge_six_of_dvd {k n : ℕ}
    (heven : Even k) (hk : 6 ≤ k) (hdvd : k + 1 ∣ n) :
    rainbowExtremalNumber n (broomGraph k 2) = (n / (k + 1)) * (k ^ 2 / 2) ∧
      2 * (k + 1) * rainbowExtremalNumber n (broomGraph k 2) = k ^ 2 * n := by
  have hlo := div_mul_sq_div_two_le_rainbowExtremalNumber_of_even_ge_six heven hk n
  have hup := two_mul_add_one_mul_rainbowExtremalNumber_le_of_even heven (by omega) n
  rcases heven with ⟨r, rfl⟩
  rcases hdvd with ⟨q, rfl⟩
  have hq : (r + r + 1) * q / (r + r + 1) = q :=
    Nat.mul_div_cancel_left q (Nat.succ_pos _)
  have hsq : (r + r) ^ 2 / 2 = 2 * r * r := by
    have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
    omega
  have hprod : 2 * (r + r + 1) * (q * (2 * r * r)) = (r + r) ^ 2 * ((r + r + 1) * q) := by
    ring
  rw [hq, hsq] at hlo ⊢
  have hmul_lo : 2 * (r + r + 1) * (q * (2 * r * r)) ≤
      2 * (r + r + 1) * rainbowExtremalNumber ((r + r + 1) * q) (broomGraph (r + r) 2) :=
    Nat.mul_le_mul_left _ hlo
  have hmul_eq :
      2 * (r + r + 1) * rainbowExtremalNumber ((r + r + 1) * q) (broomGraph (r + r) 2) =
        (r + r) ^ 2 * ((r + r + 1) * q) :=
    le_antisymm hup (hprod ▸ hmul_lo)
  have heq : rainbowExtremalNumber ((r + r + 1) * q) (broomGraph (r + r) 2) = q * (2 * r * r) := by
    have hpos : 0 < 2 * (r + r + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos (hmul_eq.trans hprod.symm)
  exact ⟨heq, hmul_eq⟩

end GoodSubgraphBounds

/-! ### 2. No-good-subgraph density drop, exact $k = 4$ upper bound, and Claim 2 -/

section NoGoodSubgraphAndFour

private lemma sum_card_edgeFinset_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C]
    [∀ C : G.ConnectedComponent, DecidableRel C.toSimpleGraph.Adj] :
    ∑ C : G.ConnectedComponent, 2 * #C.toSimpleGraph.edgeFinset = 2 * #G.edgeFinset := by
  classical
  have hdeg : ∀ (C : G.ConnectedComponent) (u : C), C.toSimpleGraph.degree u = G.degree u.1 := by
    intro C u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw; exact (G.mem_neighborFinset _ _).2 ((C.toSimpleGraph.mem_neighborFinset _ _).1 hw)
    · intro w hw
      have hw' : G.Adj u.1 w := (G.mem_neighborFinset _ _).1 hw
      have hwC : w ∈ C := (ConnectedComponent.connectedComponentMk_eq_of_adj hw').symm.trans u.2
      exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset u ⟨w, hwC⟩).2 hw', rfl⟩
  have h1 : ∀ C : G.ConnectedComponent,
      2 * #C.toSimpleGraph.edgeFinset = ∑ u : C, G.degree u.1 := by
    intro C
    rw [← sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun u _ ↦ hdeg C u
  simp_rw [h1]
  rw [← sum_degrees_eq_twice_card_edges]
  let e : (Σ C : G.ConnectedComponent, C) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hv⟩⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_sigma (fun p : Σ C : G.ConnectedComponent, C ↦ G.degree p.2.1)]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma sum_card_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C] :
    ∑ C : G.ConnectedComponent, Fintype.card C = Fintype.card V := by
  classical
  let e : (Σ C : G.ConnectedComponent, C) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hv⟩⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr e

/-- Density drop when $K_{k+1}$ has no good subgraph (`main.tex`, lines 340 and 354): for even
$k \ge 4$, if no subgraph of $K_{k+1}$ is good, then every rainbow-$B_{k,2}$-free graph $G$
satisfies $2 |E(G)| \le (k - 1) |V(G)|$. -/
theorem two_mul_card_edgeFinset_le_sub_one_mul_of_no_good {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hno : ∀ (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj], ¬ IsGoodSubgraph k H)
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    2 * #G.edgeFinset ≤ (k - 1) * Fintype.card V := by
  classical
  rw [← sum_card_edgeFinset_components G, ← sum_card_components G, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hprop, hrf⟩ := hG.connectedComponent C
  obtain ⟨hcard, hedges, hkcol⟩ :=
    even_densest_component_isKEdgeColoring heven hk C.connected_toSimpleGraph hprop hrf hlt
  have hno_deg : ∀ u : C, C.toSimpleGraph.degree u ≠ k - 1 := by
    intro u hu
    obtain ⟨f, hf⟩ :=
      (exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one
        heven hk hcard hedges hprop hkcol).2 ⟨u, hu⟩
    exact hrf f hf
  let eV : C ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin (k + 1)) := C.toSimpleGraph.map eV.toEmbedding
  let eIso : C.toSimpleGraph ≃g H := Iso.map eV C.toSimpleGraph
  have hgoodH : IsGoodSubgraph k H := by
    rw [isGoodSubgraph_iff]
    refine ⟨Fintype.card_fin (k + 1), ?_, ?_⟩
    · rw [← Iso.card_edgeFinset_eq eIso, hedges]
    · intro x hx
      have hdeg := eIso.degree_eq (eIso.symm x)
      rw [RelIso.apply_symm_apply] at hdeg
      exact hno_deg (eIso.symm x) (hdeg.symm.trans hx)
  exact hno H hgoodH

/-- Exact edge upper bound for $k = 4$: every rainbow-$B_{4,2}$-free graph $G$ satisfies
$2 |E(G)| \le 3 |V(G)|$. -/
theorem two_mul_card_edgeFinset_le_three_mul_of_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasRainbowFreeProperColoring (broomGraph 4 2) G) :
    2 * #G.edgeFinset ≤ 3 * Fintype.card V :=
  two_mul_card_edgeFinset_le_sub_one_mul_of_no_good (k := 4) (by decide) (by decide)
    (fun H _ ↦ not_isGoodSubgraph_four H) hG

/-- Exact rainbow Turán upper bound for $k = 4$: for every $n$,
$2\,\mathrm{ex}^*(n, B_{4,2}) \le 3 n$. -/
theorem two_mul_rainbowExtremalNumber_broomGraph_four_two_le (n : ℕ) :
    2 * rainbowExtremalNumber n (broomGraph 4 2) ≤ 3 * n := by
  have hle : rainbowExtremalNumber n (broomGraph 4 2) ≤ 3 * n / 2 := by
    rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
    intro G _ hG
    have h2 := two_mul_card_edgeFinset_le_three_mul_of_four hG
    rw [Fintype.card_fin] at h2 ⊢
    omega
  omega

/-- Combined Claim 2 (`main.tex`, lines 356–358): $K_{k+1}$ has a good
subgraph for every even $k \ge 6$, whereas neither $K_5$ nor $K_3$ has a good subgraph. -/
theorem claim_good_subgraphs :
    (∀ k : ℕ, Even k → 6 ≤ k →
      ∃ (H : SimpleGraph (Fin (k + 1))) (_ : DecidableRel H.Adj), IsGoodSubgraph k H) ∧
    (∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj], ¬ IsGoodSubgraph 4 H) ∧
    (∀ (H : SimpleGraph (Fin 3)) [DecidableRel H.Adj], ¬ IsGoodSubgraph 2 H) :=
  ⟨fun k heven hk ↦ ⟨goodCycleSubgraph k, inferInstance, isGoodSubgraph_goodCycleSubgraph heven hk⟩,
   fun H _ ↦ not_isGoodSubgraph_four H,
   fun H _ ↦ not_isGoodSubgraph_two H⟩

end NoGoodSubgraphAndFour

/-! ### 3. Explicit real error bounds and Theorem 1.2 -/

section MainTheoremAsymptotics

private lemma nat_div_mul_ge_sub (n a : ℕ) (ha : 0 < a) :
    n ≤ (n / a) * a + a := by
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.mod_lt n ha
  nlinarith

/-- Explicit non-asymptotic error bound for odd $k \ge 3$: for every $n$,
$|\mathrm{ex}^*(n, B_{k,2}) - \frac{k}{2} n| \le \frac{k(k + 1)}{2}$. -/
theorem abs_rainbowExtremalNumber_sub_odd_le {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) (n : ℕ) :
    |(rainbowExtremalNumber n (broomGraph k 2) : ℝ) - (k : ℝ) / 2 * (n : ℝ)| ≤
      (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hup := rainbowExtremalNumber_broomGraph_two_le_mul_div_two hk n
  have hlo := div_mul_card_edgeFinset_top_le_rainbowExtremalNumber_of_odd hodd hk n
  have hdiv : n ≤ (n / (k + 1)) * (k + 1) + (k + 1) := nat_div_mul_ge_sub n (k + 1) (Nat.succ_pos k)
  have h2top : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    rcases hodd with ⟨m, rfl⟩
    have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
    omega
  have hlo2 : k * n ≤ 2 * rainbowExtremalNumber n (broomGraph k 2) + k * (k + 1) := by
    have hmul : k * n ≤ k * ((n / (k + 1)) * (k + 1) + (k + 1)) := Nat.mul_le_mul_left k hdiv
    have heq : k * ((n / (k + 1)) * (k + 1)) = 2 * ((n / (k + 1)) * (k * (k + 1) / 2)) := by
      calc
        k * ((n / (k + 1)) * (k + 1)) = (n / (k + 1)) * (k * (k + 1)) := by ring
        _ = (n / (k + 1)) * (2 * (k * (k + 1) / 2)) := by rw [h2top]
        _ = 2 * ((n / (k + 1)) * (k * (k + 1) / 2)) := by ring
    nlinarith
  have hupR : 2 * (rainbowExtremalNumber n (broomGraph k 2) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
    exact_mod_cast hup
  have hloR : (k : ℝ) * (n : ℝ) ≤
      2 * (rainbowExtremalNumber n (broomGraph k 2) : ℝ) + (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hlo2
  rw [abs_le]
  constructor <;> linarith

/-- Explicit non-asymptotic error bound for $k = 2$: for every $n$,
$|\mathrm{ex}^*(n, B_{2,2}) - \frac{1}{2} n| \le \frac{1}{2}$. -/
theorem abs_rainbowExtremalNumber_sub_two_le (n : ℕ) :
    |(rainbowExtremalNumber n (broomGraph 2 2) : ℝ) - (1 : ℝ) / 2 * (n : ℝ)| ≤ (1 : ℝ) / 2 := by
  rw [rainbowExtremalNumber_broomGraph_two_two n]
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1R : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2R : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Explicit non-asymptotic error bound for $k = 4$: for every $n$,
$|\mathrm{ex}^*(n, B_{4,2}) - \frac{3}{2} n| \le 6$. -/
theorem abs_rainbowExtremalNumber_sub_four_le (n : ℕ) :
    |(rainbowExtremalNumber n (broomGraph 4 2) : ℝ) - (3 : ℝ) / 2 * (n : ℝ)| ≤ 6 := by
  have hup := two_mul_rainbowExtremalNumber_broomGraph_four_two_le n
  have hlo := div_mul_k_le_rainbowExtremalNumber_of_even (k := 4) (by decide) (by decide) n
  have hlo' : (n / 4) * 6 ≤ rainbowExtremalNumber n (broomGraph 4 2) := by
    simpa using hlo
  have hdiv : n ≤ (n / 4) * 4 + 4 := nat_div_mul_ge_sub n 4 (by decide)
  have hlo2 : 3 * n ≤ 2 * rainbowExtremalNumber n (broomGraph 4 2) + 12 := by omega
  have hupR : 2 * (rainbowExtremalNumber n (broomGraph 4 2) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast hup
  have hloR : 3 * (n : ℝ) ≤ 2 * (rainbowExtremalNumber n (broomGraph 4 2) : ℝ) + 12 := by
    exact_mod_cast hlo2
  rw [abs_le]
  constructor <;> linarith

/-- Explicit non-asymptotic error bound for even $k \ge 6$: for every $n$,
$|\mathrm{ex}^*(n, B_{k,2}) - \frac{k^2}{2(k + 1)} n| \le \frac{k^2}{2}$. -/
theorem abs_rainbowExtremalNumber_sub_even_ge_six_le {k : ℕ}
    (heven : Even k) (hk : 6 ≤ k) (n : ℕ) :
    |(rainbowExtremalNumber n (broomGraph k 2) : ℝ) -
        (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) * (n : ℝ)| ≤
      (k : ℝ) ^ 2 / 2 := by
  have hup := two_mul_add_one_mul_rainbowExtremalNumber_le_of_even heven (by omega) n
  have hlo := div_mul_sq_div_two_le_rainbowExtremalNumber_of_even_ge_six heven hk n
  have hdiv : n ≤ (n / (k + 1)) * (k + 1) + (k + 1) := nat_div_mul_ge_sub n (k + 1) (Nat.succ_pos k)
  have h2sq : 2 * (k ^ 2 / 2) = k ^ 2 := by
    rcases heven with ⟨r, rfl⟩
    have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
    omega
  have hlo2 : k ^ 2 * n ≤
      2 * (k + 1) * rainbowExtremalNumber n (broomGraph k 2) + k ^ 2 * (k + 1) := by
    have hmul : k ^ 2 * n ≤ k ^ 2 * ((n / (k + 1)) * (k + 1) + (k + 1)) :=
      Nat.mul_le_mul_left (k ^ 2) hdiv
    have heq : k ^ 2 * ((n / (k + 1)) * (k + 1)) =
        2 * (k + 1) * ((n / (k + 1)) * (k ^ 2 / 2)) := by
      calc
        k ^ 2 * ((n / (k + 1)) * (k + 1)) = (n / (k + 1)) * (k + 1) * k ^ 2 := by ring
        _ = (n / (k + 1)) * (k + 1) * (2 * (k ^ 2 / 2)) := by rw [h2sq]
        _ = 2 * (k + 1) * ((n / (k + 1)) * (k ^ 2 / 2)) := by ring
    have hmul_lo : 2 * (k + 1) * ((n / (k + 1)) * (k ^ 2 / 2)) ≤
        2 * (k + 1) * rainbowExtremalNumber n (broomGraph k 2) :=
      Nat.mul_le_mul_left _ hlo
    nlinarith
  have hupR : 2 * ((k : ℝ) + 1) * (rainbowExtremalNumber n (broomGraph k 2) : ℝ) ≤
      (k : ℝ) ^ 2 * (n : ℝ) := by
    exact_mod_cast hup
  have hloR : (k : ℝ) ^ 2 * (n : ℝ) ≤
      2 * ((k : ℝ) + 1) * (rainbowExtremalNumber n (broomGraph k 2) : ℝ) +
        (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
    exact_mod_cast hlo2
  have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hup_div : (rainbowExtremalNumber n (broomGraph k 2) : ℝ) ≤
      (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  have hlo_div : (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) * (n : ℝ) - (k : ℝ) ^ 2 / 2 ≤
      (rainbowExtremalNumber n (broomGraph k 2) : ℝ) := by
    have hmul_eq : (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) * (n : ℝ) * (2 * ((k : ℝ) + 1)) =
        (k : ℝ) ^ 2 * (n : ℝ) := by
      field_simp
    have hmul_c : (k : ℝ) ^ 2 / 2 * (2 * ((k : ℝ) + 1)) = (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
      ring
    nlinarith
  rw [abs_le]
  constructor
  · linarith
  · have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by positivity
    linarith

/-- Odd branch of Theorem 1.2: for every odd $k \ge 3$,
$\mathrm{ex}^*(n, B_{k,2}) = \frac{k}{2} n + O(1)$. -/
theorem corrected_theorem_odd {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (rainbowExtremalNumber n (broomGraph k 2) : ℝ) - (k : ℝ) / 2 * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_of_le' (c := (k : ℝ) * ((k : ℝ) + 1) / 2) atTop fun n ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact abs_rainbowExtremalNumber_sub_odd_le hodd hk n

/-- Exceptional even branch ($k \in \{2, 4\}$) of Theorem 1.2:
for $k \in \{2, 4\}$, $\mathrm{ex}^*(n, B_{k,2}) = \frac{k - 1}{2} n + O(1)$. -/
theorem corrected_theorem_two_or_four {k : ℕ} (hk : k = 2 ∨ k = 4) :
    (fun n : ℕ ↦ (rainbowExtremalNumber n (broomGraph k 2) : ℝ) - ((k : ℝ) - 1) / 2 * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rcases hk with rfl | rfl
  · refine Asymptotics.isBigO_of_le' (c := (1 : ℝ) / 2) atTop fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    convert abs_rainbowExtremalNumber_sub_two_le n using 2
    norm_num
  · refine Asymptotics.isBigO_of_le' (c := (6 : ℝ)) atTop fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    convert abs_rainbowExtremalNumber_sub_four_le n using 2
    norm_num

/-- Even-$k \ge 6$ branch of Theorem 1.2: for every even $k \ge 6$,
$\mathrm{ex}^*(n, B_{k,2}) = \frac{k^2}{2(k + 1)} n + O(1)$. -/
theorem corrected_theorem_even_ge_six {k : ℕ} (heven : Even k) (hk : 6 ≤ k) :
    (fun n : ℕ ↦
        (rainbowExtremalNumber n (broomGraph k 2) : ℝ) -
          (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_of_le' (c := (k : ℝ) ^ 2 / 2) atTop fun n ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact abs_rainbowExtremalNumber_sub_even_ge_six_le heven hk n

/-- Main Theorem (`main.tex`, lines 163–172): for every $k \ge 2$,
$$\mathrm{ex}^*(n, B_{k,2}) = \begin{cases}
  \frac{k}{2} n + O(1) & \text{if } k \text{ is odd}, \\
  \frac{k - 1}{2} n + O(1) & \text{if } k \in \{2, 4\}, \\
  \frac{k^2}{2(k + 1)} n + O(1) & \text{if } k \text{ is even and } k \ge 6.
\end{cases}$$ -/
theorem corrected_theorem {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (rainbowExtremalNumber n (broomGraph k 2) : ℝ) -
      (if Odd k then (k : ℝ) / 2
       else if k = 2 ∨ k = 4 then ((k : ℝ) - 1) / 2
       else (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    have hk3 : 3 ≤ k := by
      rcases hodd with ⟨m, rfl⟩
      omega
    exact corrected_theorem_odd hodd hk3
  · simp only [hodd, ↓reduceIte]
    have heven : Even k := Nat.not_odd_iff_even.1 hodd
    by_cases h24 : k = 2 ∨ k = 4
    · simp only [h24, ↓reduceIte]
      exact corrected_theorem_two_or_four h24
    · simp only [h24, ↓reduceIte]
      have hk6 : 6 ≤ k := by
        rcases heven with ⟨r, rfl⟩
        omega
      exact corrected_theorem_even_ge_six heven hk6

end MainTheoremAsymptotics

/-! ### 4. Refutation of Theorem 1.1 for $k \in \{2, 4\}$ -/

section RefutationJR

private lemma not_isBigO_one_of_linear_gap {f : ℕ → ℝ} {a b c : ℝ}
    (hba : a < b) (hup : ∀ n : ℕ, f n ≤ a * (n : ℝ) + c) :
    ¬ ((fun n : ℕ ↦ f n - b * (n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hpos : 0 < b - a := sub_pos.2 hba
  obtain ⟨M, hM⟩ := exists_nat_gt ((|C| + |c| + 1) / (b - a))
  let n : ℕ := max N M
  have hle := hN n (le_max_left N M)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hle
  have hfn := hup n
  have hC_le : C ≤ |C| := le_abs_self C
  have hc_le : c ≤ |c| := le_abs_self c
  have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
  have hgap : |C| + |c| + 1 < (b - a) * (n : ℝ) := by
    have h1 : (|C| + |c| + 1) / (b - a) < (n : ℝ) := lt_of_lt_of_le hM hMn
    exact (div_lt_iff₀ hpos).1 h1 |> fun h ↦ by linarith
  have habs : b * (n : ℝ) - f n ≤ |f n - b * (n : ℝ)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- Refutation of Theorem 1.1 (`main.tex`, lines 152–161) for $k = 2$:
$\mathrm{ex}^*(n, B_{2,2}) = \frac{1}{2} n + O(1) \ne \frac{2^2}{2(2+1)} n + O(1)$. -/
theorem not_jr_theorem_two :
    ¬ ((fun n : ℕ ↦
        (rainbowExtremalNumber n (broomGraph 2 2) : ℝ) -
          (2 : ℝ) ^ 2 / (2 * ((2 : ℝ) + 1)) * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  refine not_isBigO_one_of_linear_gap (a := (1 : ℝ) / 2)
    (b := (2 : ℝ) ^ 2 / (2 * ((2 : ℝ) + 1))) (c := (1 : ℝ) / 2) (by norm_num) fun n ↦ ?_
  have h := (abs_le.1 (abs_rainbowExtremalNumber_sub_two_le n)).2
  linarith

/-- Refutation of Theorem 1.1 (`main.tex`, lines 152–161) for $k = 4$:
$\mathrm{ex}^*(n, B_{4,2}) = \frac{3}{2} n + O(1) \ne \frac{4^2}{2(4+1)} n + O(1)$. -/
theorem not_jr_theorem_four :
    ¬ ((fun n : ℕ ↦
        (rainbowExtremalNumber n (broomGraph 4 2) : ℝ) -
          (4 : ℝ) ^ 2 / (2 * ((4 : ℝ) + 1)) * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  refine not_isBigO_one_of_linear_gap (a := (3 : ℝ) / 2)
    (b := (4 : ℝ) ^ 2 / (2 * ((4 : ℝ) + 1))) (c := (6 : ℝ)) (by norm_num) fun n ↦ ?_
  have h := (abs_le.1 (abs_rainbowExtremalNumber_sub_four_le n)).2
  linarith

/-- Good-subgraph equivalence from `main.tex`, line 354: for every even $k \ge 4$,
$\mathrm{ex}^*(n, B_{k,2}) = \frac{k^2}{2(k + 1)} n + O(1)$ if and only if $K_{k+1}$ contains a
good subgraph (and when no good subgraph exists, $\mathrm{ex}^*(n, B_{k,2}) = \frac{k - 1}{2} n +
O(1)$). -/
theorem corrected_theorem_even_iff_exists_isGoodSubgraph {k : ℕ}
    (heven : Even k) (hk : 4 ≤ k) :
    ((fun n : ℕ ↦
        (rainbowExtremalNumber n (broomGraph k 2) : ℝ) -
          ((k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1))) * (n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ↔
    ∃ (H : SimpleGraph (Fin (k + 1))) (_ : DecidableRel H.Adj), IsGoodSubgraph k H := by
  constructor
  · intro hbig
    by_contra hno
    push Not at hno
    have hup : ∀ n : ℕ,
        (rainbowExtremalNumber n (broomGraph k 2) : ℝ) ≤
          (((k : ℝ) - 1) / 2) * (n : ℝ) + 0 := by
      intro n
      have hnat : 2 * rainbowExtremalNumber n (broomGraph k 2) ≤ (k - 1) * n := by
        have hle : rainbowExtremalNumber n (broomGraph k 2) ≤ (k - 1) * n / 2 := by
          rw [← Fintype.card_fin n, rainbowExtremalNumber_le_iff]
          intro G _ hG
          have h2 := two_mul_card_edgeFinset_le_sub_one_mul_of_no_good heven hk
            (fun H _ ↦ hno H inferInstance) hG
          rw [Fintype.card_fin] at h2 ⊢
          omega
        omega
      have hreal : (2 : ℝ) * (rainbowExtremalNumber n (broomGraph k 2) : ℝ) ≤
          ((k : ℝ) - 1) * (n : ℝ) := by
        have hcast : ((2 * rainbowExtremalNumber n (broomGraph k 2) : ℕ) : ℝ) ≤
            (((k - 1) * n : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_ofNat,
          Nat.cast_one] at hcast
        exact hcast
      linarith
    have hlt : ((k : ℝ) - 1) / 2 < (k : ℝ) ^ 2 / (2 * ((k : ℝ) + 1)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact not_isBigO_one_of_linear_gap hlt hup hbig
  · rintro ⟨H, _, hgood⟩
    have hrf : HasRainbowFreeProperColoring (broomGraph k 2) H :=
      hasRainbowFreeProperColoring_of_isGoodSubgraph heven hk hgood
    have hedges : #H.edgeFinset = k ^ 2 / 2 := (isGoodSubgraph_iff.1 hgood).2.1
    refine isBigO_of_le' (c := ((k : ℝ) ^ 2 / 2)) atTop fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
    have hlo_nat : (n / (k + 1)) * (k ^ 2 / 2) ≤ rainbowExtremalNumber n (broomGraph k 2) := by
      have h := div_mul_card_edgeFinset_le_rainbowExtremalNumber (broomGraph_connected k 2) hrf n
      rwa [Fintype.card_fin, hedges] at h
    have hup_nat := two_mul_add_one_mul_rainbowExtremalNumber_le_of_even heven hk n
    have hdiv_nat := nat_div_mul_ge_sub n (k + 1) (Nat.succ_pos k)
    rcases heven with ⟨r, rfl⟩
    have hsq : 2 * ((r + r) ^ 2 / 2) = (r + r) ^ 2 := by
      have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
      omega
    have hlo_mul : (r + r) ^ 2 * n ≤
        2 * (r + r + 1) * rainbowExtremalNumber n (broomGraph (r + r) 2) +
          (r + r) ^ 2 * (r + r + 1) := by
      have h1 : (r + r) ^ 2 * n ≤ (r + r) ^ 2 * ((n / (r + r + 1)) * (r + r + 1) + (r + r + 1)) :=
        Nat.mul_le_mul_left _ hdiv_nat
      have h2 : 2 * (r + r + 1) * ((n / (r + r + 1)) * ((r + r) ^ 2 / 2)) ≤
          2 * (r + r + 1) * rainbowExtremalNumber n (broomGraph (r + r) 2) :=
        Nat.mul_le_mul_left _ hlo_nat
      have h3 : 2 * (r + r + 1) * ((n / (r + r + 1)) * ((r + r) ^ 2 / 2)) =
          (r + r) ^ 2 * ((n / (r + r + 1)) * (r + r + 1)) := by
        calc
          2 * (r + r + 1) * ((n / (r + r + 1)) * ((r + r) ^ 2 / 2))
              = (2 * ((r + r) ^ 2 / 2)) * ((n / (r + r + 1)) * (r + r + 1)) := by ring
          _ = (r + r) ^ 2 * ((n / (r + r + 1)) * (r + r + 1)) := by rw [hsq]
      linarith
    have hden_pos : (0 : ℝ) < 2 * (((r + r : ℕ) : ℝ) + 1) := by positivity
    have hlo_real : (((r + r : ℕ) : ℝ) ^ 2) * (n : ℝ) ≤
        2 * (((r + r : ℕ) : ℝ) + 1) * (rainbowExtremalNumber n (broomGraph (r + r) 2) : ℝ) +
          (((r + r : ℕ) : ℝ) ^ 2) * (((r + r : ℕ) : ℝ) + 1) := by exact_mod_cast hlo_mul
    have hup_real :
        2 * (((r + r : ℕ) : ℝ) + 1) * (rainbowExtremalNumber n (broomGraph (r + r) 2) : ℝ) ≤
          (((r + r : ℕ) : ℝ) ^ 2) * (n : ℝ) := by exact_mod_cast hup_nat
    constructor
    · have hmul : -(((r + r : ℕ) : ℝ) ^ 2 / 2) * (2 * (((r + r : ℕ) : ℝ) + 1)) ≤
          ((rainbowExtremalNumber n (broomGraph (r + r) 2) : ℝ) -
            ((r + r : ℕ) : ℝ) ^ 2 / (2 * (((r + r : ℕ) : ℝ) + 1)) * (n : ℝ)) *
              (2 * (((r + r : ℕ) : ℝ) + 1)) := by
        have hcancel : ((r + r : ℕ) : ℝ) ^ 2 / (2 * (((r + r : ℕ) : ℝ) + 1)) * (n : ℝ) *
            (2 * (((r + r : ℕ) : ℝ) + 1)) = ((r + r : ℕ) : ℝ) ^ 2 * (n : ℝ) := by
          field_simp
        linarith
      exact le_of_mul_le_mul_right hmul hden_pos
    · have hmul : ((rainbowExtremalNumber n (broomGraph (r + r) 2) : ℝ) -
            ((r + r : ℕ) : ℝ) ^ 2 / (2 * (((r + r : ℕ) : ℝ) + 1)) * (n : ℝ)) *
              (2 * (((r + r : ℕ) : ℝ) + 1)) ≤
          (((r + r : ℕ) : ℝ) ^ 2 / 2) * (2 * (((r + r : ℕ) : ℝ) + 1)) := by
        have hcancel : ((r + r : ℕ) : ℝ) ^ 2 / (2 * (((r + r : ℕ) : ℝ) + 1)) * (n : ℝ) *
            (2 * (((r + r : ℕ) : ℝ) + 1)) = ((r + r : ℕ) : ℝ) ^ 2 * (n : ℝ) := by
          field_simp
        have hnn : (0 : ℝ) ≤ (((r + r : ℕ) : ℝ) ^ 2) * (((r + r : ℕ) : ℝ) + 1) := by positivity
        linarith
      exact le_of_mul_le_mul_right hmul hden_pos

end RefutationJR

/-! ### 5. Extremal characterizations in divisible cases (`main.tex`, line 369) -/

section ExtremalCharacterizations

/-- Extremal construction characterization for $k \in \{2, 4\}$ (`main.tex`, line 369): every
$n$-vertex $(k - 1)$-regular graph admitting a proper $(k - 1)$-edge-coloring is
rainbow-$B_{k,2}$-free and achieves $|E(G)| = \mathrm{ex}^*(n, B_{k,2})$. -/
theorem isExtremal_two_or_four_of_regular_colorable {V : Type*} [Fintype V]
    {k : ℕ} (hk : k = 2 ∨ k = 4)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = k - 1)
    (hcol : IsKEdgeColorable G (k - 1)) :
    HasRainbowFreeProperColoring (broomGraph k 2) G ∧
      #G.edgeFinset = rainbowExtremalNumber (Fintype.card V) (broomGraph k 2) := by
  have hrf : HasRainbowFreeProperColoring (broomGraph k 2) G := by
    refine hasRainbowFreeProperColoring_of_colorable_lineGraph_lt
      (isKEdgeColorable_def G (k - 1) |>.1 hcol) ?_
    rw [ncard_edgeSet_broomGraph]
    omega
  refine ⟨hrf, le_antisymm (card_edgeFinset_le_rainbowExtremalNumber hrf) ?_⟩
  have hsum : 2 * #G.edgeFinset = (k - 1) * Fintype.card V := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp_rw [hreg]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hup : 2 * rainbowExtremalNumber (Fintype.card V) (broomGraph k 2) ≤
      (k - 1) * Fintype.card V := by
    rcases hk with rfl | rfl
    · rw [rainbowExtremalNumber_broomGraph_two_two]
      omega
    · exact two_mul_rainbowExtremalNumber_broomGraph_four_two_le (Fintype.card V)
  omega

/-- Extremal component characterization for even $k \ge 6$ and $(k + 1) \mid n$ (`main.tex`,
line 369): a rainbow-$B_{k,2}$-free graph $G$ on `Fin n` achieves
$|E(G)| = \mathrm{ex}^*(n, B_{k,2})$ if and only if every connected component of $G$ is a good
subgraph of $K_{k+1}$. -/
theorem isExtremal_even_ge_six_broomGraph_two_iff {k n : ℕ}
    (heven : Even k) (hk : 6 ≤ k) (hdvd : k + 1 ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    #G.edgeFinset = rainbowExtremalNumber n (broomGraph k 2) ↔
      ∀ C : G.ConnectedComponent,
        (by classical exact IsGoodSubgraph k C.toSimpleGraph) := by
  classical
  have hrex := (rainbowExtremalNumber_broomGraph_two_of_even_ge_six_of_dvd heven hk hdvd).2
  have hpos : 0 < 2 * (k + 1) := by omega
  have heq_iff : #G.edgeFinset = rainbowExtremalNumber n (broomGraph k 2) ↔
      2 * (k + 1) * #G.edgeFinset = k ^ 2 * n := by
    constructor
    · intro h; rw [h, hrex]
    · intro h; exact Nat.eq_of_mul_eq_mul_left hpos (h.trans hrex.symm)
  rw [heq_iff]
  constructor
  · intro heq C
    have hcomp_le : ∀ D : G.ConnectedComponent,
        2 * (k + 1) * #D.toSimpleGraph.edgeFinset ≤ k ^ 2 * Fintype.card D := fun D ↦
      two_mul_add_one_mul_edges_le_of_even heven (by omega) (hG.connectedComponent D)
    have hsum_eq :
        ∑ D : G.ConnectedComponent, 2 * (k + 1) * #D.toSimpleGraph.edgeFinset =
          ∑ D : G.ConnectedComponent, k ^ 2 * Fintype.card D := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_card_components G, Fintype.card_fin]
      have h2 := sum_card_edgeFinset_components G
      have hsum_e : ∑ D : G.ConnectedComponent, #D.toSimpleGraph.edgeFinset = #G.edgeFinset := by
        rw [← Finset.mul_sum] at h2
        omega
      rw [hsum_e]
      exact heq
    have hC_eq : 2 * (k + 1) * #C.toSimpleGraph.edgeFinset = k ^ 2 * Fintype.card C := by
      by_contra hne
      have hlt : 2 * (k + 1) * #C.toSimpleGraph.edgeFinset < k ^ 2 * Fintype.card C :=
        lt_of_le_of_ne (hcomp_le C) hne
      have hstrict := Finset.sum_lt_sum (fun D _ ↦ hcomp_le D) ⟨C, Finset.mem_univ C, hlt⟩
      exact (ne_of_lt hstrict) hsum_eq
    have hC_pos : 0 < Fintype.card C := Fintype.card_pos_iff.2 C.connected_toSimpleGraph.nonempty
    have hdense : (k - 1) * Fintype.card C < 2 * #C.toSimpleGraph.edgeFinset := by
      have hmul : (k + 1) * ((k - 1) * Fintype.card C) <
          (k + 1) * (2 * #C.toSimpleGraph.edgeFinset) := by
        have hlt_sq : (k + 1) * (k - 1) < k ^ 2 := by
          rcases heven with ⟨r, rfl⟩
          have hr : 1 ≤ r := by omega
          zify [show 1 ≤ r + r by omega]
          nlinarith
        have h1 : (k + 1) * ((k - 1) * Fintype.card C) =
            ((k + 1) * (k - 1)) * Fintype.card C := by ring
        have h2 : (k + 1) * (2 * #C.toSimpleGraph.edgeFinset) = k ^ 2 * Fintype.card C := by
          linarith
        rw [h1, h2]
        exact Nat.mul_lt_mul_of_pos_right hlt_sq hC_pos
      exact Nat.lt_of_mul_lt_mul_left hmul
    obtain ⟨c, hprop, hrf⟩ := hG.connectedComponent C
    obtain ⟨hcard, hedges, hkcol⟩ :=
      even_densest_component_isKEdgeColoring heven (by omega)
        C.connected_toSimpleGraph hprop hrf hdense
    rw [isGoodSubgraph_iff]
    refine ⟨hcard, hedges, fun u hu ↦ ?_⟩
    obtain ⟨f, hf⟩ :=
      (exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one
        heven (by omega) hcard hedges hprop hkcol).2 ⟨u, hu⟩
    exact hrf f hf
  · intro hgood
    have hcomp_eq : ∀ C : G.ConnectedComponent,
        2 * (k + 1) * #C.toSimpleGraph.edgeFinset = k ^ 2 * Fintype.card C := by
      intro C
      obtain ⟨hcard, hedges, _⟩ := isGoodSubgraph_iff.1 (hgood C)
      rw [hcard, hedges]
      rcases heven with ⟨r, rfl⟩
      have hsq : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
      have hdiv : (r + r) ^ 2 / 2 = 2 * r * r := by omega
      rw [hdiv]
      ring
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun C _ ↦ hcomp_eq C
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_card_components G, Fintype.card_fin] at hsum
    have h2 := sum_card_edgeFinset_components G
    have hsum_e : ∑ C : G.ConnectedComponent, #C.toSimpleGraph.edgeFinset = #G.edgeFinset := by
      rw [← Finset.mul_sum] at h2
      omega
    rwa [hsum_e] at hsum

/-- Full unconditional extremal characterization for even $k \ge 6$ and $(k + 1) \mid n$
(`main.tex`, line 369): a graph $G$ on `Fin n` admits a rainbow-$B_{k,2}$-free proper edge-coloring
and attains $|E(G)| = \mathrm{ex}^*(n, B_{k,2})$ if and only if every connected component of $G$ is
a good subgraph of $K_{k+1}$ (via Plantholt's Theorem and Claim 1). -/
theorem isExtremal_even_ge_six_iff_components_isGoodSubgraph {k n : ℕ}
    (heven : Even k) (hk : 6 ≤ k) (hdvd : k + 1 ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (HasRainbowFreeProperColoring (broomGraph k 2) G ∧
      #G.edgeFinset = rainbowExtremalNumber n (broomGraph k 2)) ↔
      ∀ C : G.ConnectedComponent,
        (by classical exact IsGoodSubgraph k C.toSimpleGraph) := by
  classical
  constructor
  · rintro ⟨hG, heq⟩
    exact (isExtremal_even_ge_six_broomGraph_two_iff heven hk hdvd G hG).1 heq
  · intro hcomp
    have hG : HasRainbowFreeProperColoring (broomGraph k 2) G :=
      hasRainbowFreeProperColoring_of_connectedComponents (broomGraph_connected k 2) fun C ↦
        hasRainbowFreeProperColoring_of_isGoodSubgraph heven (by omega) (hcomp C)
    exact ⟨hG, (isExtremal_even_ge_six_broomGraph_two_iff heven hk hdvd G hG).2 hcomp⟩

end ExtremalCharacterizations

/-! ### 6. Source discrepancy counterexample (`main.tex`, line 330) -/

section SourceErrataCounterexample

/-- Compiling counterexample for the divisibility typo on `main.tex`, line 330 ("If $n$ is
divisible by $k$, we can thus construct an $n$-vertex, rainbow-$B_{k,2}$-free graph with
$\frac{k}{2} n$ edges"): for $k = 3$ and $n = 6$, we have $k$ odd and $k \mid n$, yet
$\mathrm{ex}^*(6, B_{3,2}) < \frac{3 \cdot 6}{2} = 9$ because achieving $2 |E(G)| = 3 \cdot 6$
would force every connected component of $G$ to be isomorphic to $K_4$, contradicting $4 \nmid 6$.
-/
theorem odd_divisible_by_k_not_tight_counterexample :
    Odd 3 ∧ 3 ∣ 6 ∧ rainbowExtremalNumber 6 (broomGraph 3 2) < 3 * 6 / 2 := by
  classical
  refine ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  have hle : rainbowExtremalNumber 6 (broomGraph 3 2) ≤ 9 := by
    have h2 := rainbowExtremalNumber_broomGraph_two_le_mul_div_two (k := 3) le_rfl 6
    omega
  by_contra hnot
  have heq : rainbowExtremalNumber 6 (broomGraph 3 2) = 9 := by omega
  have hlt8 : 8 < rainbowExtremalNumber (Fintype.card (Fin 6)) (broomGraph 3 2) := by
    rw [Fintype.card_fin, heq]; omega
  obtain ⟨G, _, hG, hgt8⟩ := (lt_rainbowExtremalNumber_iff (V := Fin 6) (broomGraph 3 2) 8).1 hlt8
  have hle9 : #G.edgeFinset ≤ 9 := by
    have h := card_edgeFinset_le_rainbowExtremalNumber hG
    rwa [Fintype.card_fin, heq] at h
  have hG_edges : 2 * #G.edgeFinset = 3 * 6 := by omega
  have hiso := (two_mul_card_edgeFinset_eq_mul_iff_components_iso_top (k := 3) le_rfl G hG).1
    hG_edges
  have hsum : ∑ C : G.ConnectedComponent, Fintype.card C = 6 := by
    simpa [Fintype.card_fin] using sum_card_components G
  have hfour : ∀ C : G.ConnectedComponent, Fintype.card C = 4 := by
    intro C
    obtain ⟨e⟩ := hiso C
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  simp_rw [hfour] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

end SourceErrataCounterexample

end Papers.arxiv_2512_15978
