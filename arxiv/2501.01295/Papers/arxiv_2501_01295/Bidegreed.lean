module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hicham Saber, Tariq Alraqad, Akbar Ali,
   Abdulaziz M. Alanazi, Zahid Raza, "On a Conjecture Concerning the Complementary Second Zagreb
   Index", arXiv:2501.01295 (v1), https://arxiv.org/abs/2501.01295. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_01295.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected Bidegreed Graphs, Real Polynomial Unimodality, and Optimal Split Joins

Complete formalization (under standard Lean axioms) of the bidegreed extremal analysis,
continuous polynomial optimization, optimal split-join bounds, and tabulated optimal clique orders
from Section 2 (lines 304–383) of H. Saber, T. Alraqad, A. Ali, A. M. Alanazi, and Z. Raza,
*On a Conjecture Concerning the Complementary Second Zagreb Index* (`arXiv:2501.01295v1`):

1. **Connected bidegreed graphs of maximum degree $n - 1$**: exact degree-fiber formula
   $cM_2(G) = k (n - k) ((n - 1)^2 - \delta(G)^2)$, sharp upper bound
   $cM_2(G) \le k (n - k) ((n - 1)^2 - k^2)$ with $1 \le k$ and $k + 2 \le n$ for arbitrary $n$,
   and equality characterization both up to isomorphism ($G \simeq K_k + \overline{K}_{n - k}$)
   and as literal graph equality on `Fin k ⊕ Fin (n - k)`.
2. **Real polynomial analysis of $f(x, y) = x (y - x) ((y - 1)^2 - x^2)$**: derivative formula
   $\frac{\partial f}{\partial x} = 4x^3 - 3yx^2 - 2(y - 1)^2 x + y(y - 1)^2$, strict positivity on
   $[0, \frac{373}{1000} y]$ and strict negativity on $[\frac{391}{1000} y, y - 2]$ for $y \ge 11$,
   existence and uniqueness of the real maximizer $x_0 \in (\frac{373}{1000} y, \frac{391}{1000} y)$
   with strict unimodality on $[0, y - 2]$, and the resulting $\varepsilon$-parametrized upper bound
   on $cM_2(G)$ with $\frac{372}{1000} < \varepsilon < \frac{392}{1000}$.
3. **Optimal clique-order bounds and tridegreed comparison bridges**: computable optimal clique
   order `optimalSplitCliqueOrder`, boundary counterexamples and sharp characterizations of when all
   integer maximizers satisfy $\frac{3}{10} n < k < \frac{4}{10} n$, unconditional ceiling bound
   $k < \lceil n / 2 \rceil$ for all $n \ge 5$, and comparison lemmas dominating split joins by a
   parameter $t \in (\frac{3}{10} n, \frac{4}{10} n)$.
4. **Exact verification of tabulated optimal clique orders ($5 \le n \le 149$)**: agreement of
   `table1CliqueOrder` with `optimalSplitCliqueOrder`, optimality, strict ceiling inequality,
   characterization of the two tied orders $n = 12$ ($k \in \{4, 5\}$) and $n = 117$
   ($k \in \{45, 46\}$), and uniqueness for all remaining $5 \le n \le 149$.

## Main declarations

- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin`
- `Papers.arxiv_2501_01295.complementarySecondZagrebIndex_eq_iff_eq_splitCliqueIndepJoin`
- `Papers.arxiv_2501_01295.splitJoinPoly`, `Papers.arxiv_2501_01295.deriv_splitJoinPoly`,
  `Papers.arxiv_2501_01295.exists_unique_splitJoinPoly_maximizer_Icc`,
  `Papers.arxiv_2501_01295.bidegreed_maxDegree_cm2_bounds_and_eq_iff`
- `Papers.arxiv_2501_01295.optimalSplitCliqueOrder`,
  `Papers.arxiv_2501_01295.isFurtulaOzOptimalCliqueOrder_optimalSplitCliqueOrder`
- `Papers.arxiv_2501_01295.corollary2_counterexample_n15`,
  `Papers.arxiv_2501_01295.corollary2_counterexample_n12`,
  `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_bounds_of_ne`,
  `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le`,
  `Papers.arxiv_2501_01295.optimal_splitCliqueIndepJoin_weak_bounds`,
  `Papers.arxiv_2501_01295.exists_strict_three_tenths_four_tenths_splitCliqueIndepJoin_ge_of_ne`,
  `Papers.arxiv_2501_01295.exists_three_tenths_four_tenths_splitCliqueIndepJoin_gt_of_half_lt`
- `Papers.arxiv_2501_01295.table1CliqueOrder`,
  `Papers.arxiv_2501_01295.table1CliqueOrder_eq_optimalSplitCliqueOrder`,
  `Papers.arxiv_2501_01295.isFurtulaOzOptimalCliqueOrder_table1`,
  `Papers.arxiv_2501_01295.table1CliqueOrder_lt_ceil_half`,
  `Papers.arxiv_2501_01295.isFurtulaOzOptimalCliqueOrder_iff_eq_table1CliqueOrder`

## Source correspondence

- Section 2, Proposition 5 (Eqs. (3)–(5), lines 309–329):
  `complementarySecondZagrebIndex_eq_of_isBidegreed_maxDegree`,
  `complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree`,
  `complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin`,
  `complementarySecondZagrebIndex_eq_iff_eq_splitCliqueIndepJoin`,
  `splitJoinPoly`, `deriv_splitJoinPoly`, `deriv_splitJoinPoly_pos_of_le`,
  `deriv_splitJoinPoly_neg_of_ge`, `bidegreed_maxDegree_cm2_bounds_and_eq_iff`.
- Section 2, Corollary 2 (lines 331–335):
  `corollary2_counterexample_n15`, `corollary2_counterexample_n12`,
  `corollary2_counterexample_multiples_of_five`, `optimal_splitCliqueIndepJoin_bounds_of_ne`,
  `optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le`,
  `forall_optimal_splitCliqueIndepJoin_strict_bounds_iff`,
  `not_corollary2_literal`,
  `optimal_splitCliqueIndepJoin_weak_bounds`,
  `exists_strict_three_tenths_four_tenths_splitCliqueIndepJoin_ge_of_ne`,
  `exists_three_tenths_four_tenths_splitCliqueIndepJoin_gt_of_half_lt`.
- Section 2, Table 1 (lines 339–382):
  `optimalSplitCliqueOrder`, `table1CliqueOrders`, `table1CliqueOrder`,
  `table1CliqueOrder_eq_optimalSplitCliqueOrder`, `isFurtulaOzOptimalCliqueOrder_table1`,
  `table1CliqueOrder_lt_ceil_half`, `isFurtulaOzOptimalCliqueOrder_twelve_iff`,
  `isFurtulaOzOptimalCliqueOrder_oneHundredSeventeen_iff`,
  `isFurtulaOzOptimalCliqueOrder_iff_eq_table1CliqueOrder`, `bidegreed_maxDegree_le_table1`.

## Formalization Notes

- In `arXiv:2501.01295v1`, Corollary 2 (lines 333–335) states the strict upper
  bound $k < \frac{4}{10} n$ for every graph maximizing $cM_2$ over
  $\{K_k + \overline{K}_{n - k} : 1 \le k \le n - 2\}$ with $n \ge 11$. While the continuous peak of
  $x \mapsto f(x, n)$ lies strictly inside $(\frac{373}{1000} n, \frac{391}{1000} n)$ for all
  $n \ge 11$, rounding to an integer maximizer reaches or exceeds $\frac{4}{10} n$ at five small
  orders: at $n \in \{15, 20, 25, 30\}$, the unique integer maximizer is $k = \frac{2}{5} n \in
  \{6, 8, 10, 12\}$ (matching the entries in Table 1), where equality $k = \frac{4}{10} n$ holds
  (`corollary2_counterexample_n15`, `corollary2_counterexample_multiples_of_five`); and at $n = 12$,
  $k = 4$ and $k = 5$ tie at $cM_2 = 3360$, with $5 > \frac{4}{10} \cdot 12$
  (`corollary2_counterexample_n12`), refuting the universal strict claim (`not_corollary2_literal`).
  The strict bound $\frac{3}{10} n < k < \frac{4}{10} n$ holds
  for all $n \ge 11$ with $n \notin \{12, 15, 20, 25, 30\}$ (in particular for all $n \ge 31$; see
  `optimal_splitCliqueIndepJoin_bounds_of_ne` and
  `optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le`), and the non-strict bound
  $\frac{3}{10} n < k \le \frac{4}{10} n$ holds for all $n \ge 11$ with $n \ne 12$
  (`optimal_splitCliqueIndepJoin_weak_bounds`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_01295

/-! ### 1. Connected Bidegreed Graphs of Maximum Degree $n - 1$ -/

section BidegreedMaxDegree
variable {V : Type*} [Fintype V]

/-- Every bidegreed graph whose maximum degree is `Fintype.card V - 1` is connected. -/
theorem IsBidegreed.connected_of_maxDegree_eq_card_sub_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbi : IsBidegreed G) (hmax : G.maxDegree = Fintype.card V - 1) :
    G.Connected := by
  have : Nonempty V := hbi.nonempty
  obtain ⟨u₀, hu₀⟩ := maxDegreeVerts_nonempty G
  have hu₀_deg : G.degree u₀ = Fintype.card V - 1 :=
    ((mem_maxDegreeVerts_iff G u₀).mp hu₀).trans hmax
  have hreach : ∀ x : V, G.Reachable u₀ x := fun x ↦ by
    by_cases hxu : u₀ = x
    · rw [hxu]
    · exact SimpleGraph.Adj.reachable (((G.degree_eq_card_sub_one u₀).mp hu₀_deg) hxu)
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- In any finite graph `G` with `G.maxDegree = Fintype.card V - 1`, every vertex outside
`maxDegreeVerts G` is adjacent to every vertex inside `maxDegreeVerts G`. -/
theorem maxDegreeVerts_subset_neighborFinset_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree = Fintype.card V - 1) {w : V} (hw : w ∉ maxDegreeVerts G) :
    maxDegreeVerts G ⊆ G.neighborFinset w := by
  intro u hu
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
  have hu_deg : G.degree u = Fintype.card V - 1 :=
    ((mem_maxDegreeVerts_iff G u).mp hu).trans hmax
  exact (G.mem_neighborFinset w u).mpr
    ((((G.degree_eq_card_sub_one u).mp hu_deg) huw).symm)

/-- Degree-fiber cardinalities and parameter inequalities $1 \le k \le \delta(G) \le n - 2$ for a
bidegreed graph of order $n$ with maximum degree $n - 1$ and $|M(G)| = k$. -/
theorem IsBidegreed.bounds_and_fiber_cards_of_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hbi : IsBidegreed G) (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1)
    (hk : #(maxDegreeVerts G) = k) :
    1 ≤ k ∧ k ≤ G.minDegree ∧ G.minDegree ≤ n - 2 ∧ k + 2 ≤ n ∧
      #(degreeFiber G G.minDegree) = n - k ∧ #(degreeFiber G (n - 1)) = k := by
  have : Nonempty V := hbi.nonempty
  rcases hbi.minDegree_lt_maxDegree_and_degreeFinset_eq with ⟨hlt, hset⟩
  have hk1 : 1 ≤ k := hk ▸ one_le_card_maxDegreeVerts G
  have hfib_max : #(degreeFiber G (n - 1)) = k := by
    rw [← hmax, degreeFiber_maxDegree_eq_maxDegreeVerts, hk]
  have hsum := sum_degreeFinset_card_degreeFiber G
  rw [hset, Finset.sum_pair (ne_of_lt hlt), degreeFiber_maxDegree_eq_maxDegreeVerts, hk,
    hcard] at hsum
  obtain ⟨w, hw⟩ := (G.mem_degreeFinset_iff G.minDegree).mp G.minDegree_mem_degreeFinset
  have hw_notMem : w ∉ maxDegreeVerts G := by
    rw [mem_maxDegreeVerts_iff, hw]; exact ne_of_lt hlt
  have hsub := maxDegreeVerts_subset_neighborFinset_of_notMem G (hcard.symm ▸ hmax) hw_notMem
  have hk_le_min : k ≤ G.minDegree := by
    have hle := Finset.card_le_card hsub
    rwa [hk, G.card_neighborFinset_eq_degree, hw] at hle
  have hlt' : G.minDegree < n - 1 := hmax ▸ hlt
  refine ⟨hk1, hk_le_min, by omega, by omega, by omega, hfib_max⟩

/-- Natural-valued degree-fiber formula $cM_2(G) = k (n - k) ((n - 1)^2 - \delta(G)^2)$ for a
connected bidegreed graph of order $n$ with maximum degree $n - 1$ and $|M(G)| = k$. -/
theorem complementarySecondZagrebIndexNat_eq_of_isBidegreed_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hk : #(maxDegreeVerts G) = k) :
    complementarySecondZagrebIndexNat G = k * (n - k) * ((n - 1) ^ 2 - G.minDegree ^ 2) := by
  have : Nonempty V := hconn.nonempty
  rcases hbi.minDegree_lt_maxDegree_and_degreeFinset_eq with ⟨hlt, hset⟩
  rcases hbi.bounds_and_fiber_cards_of_maxDegree hcard hmax hk with
    ⟨_, _, _, _, hfib_min, hfib_max⟩
  have hlt' : G.minDegree < n - 1 := hmax ▸ hlt
  have hset' : G.degreeFinset = {G.minDegree, n - 1} := hmax ▸ hset
  rw [complementarySecondZagrebIndexNat_eq_of_degreeFinset_pair G hlt' hset']
  have hinter := interFiberEdgeCount_card_sub_one G (by rw [hcard]; exact hlt')
  rw [hcard, hfib_min, hfib_max] at hinter
  rw [hinter, Nat.mul_comm (n - k) k]

/-- Exact real-valued identity $cM_2(G) = k (n - k) ((n - 1)^2 - \delta(G)^2)$ for a connected
bidegreed graph of order $n$ with maximum degree $n - 1$ and $|M(G)| = k$. -/
theorem complementarySecondZagrebIndex_eq_of_isBidegreed_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hk : #(maxDegreeVerts G) = k) :
    complementarySecondZagrebIndex G =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (G.minDegree : ℝ) ^ 2) := by
  rcases hbi.bounds_and_fiber_cards_of_maxDegree hcard hmax hk with ⟨hk1, _, hmin_le, hk2, _, _⟩
  have hkn : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hsq : G.minDegree ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_eq_of_isBidegreed_maxDegree hconn hbi hcard hmax hk]
  push_cast [hkn, hn1, hsq]
  rfl

/-- For any connected bidegreed graph `G` of order `n` with maximum degree `n - 1` and
`#(maxDegreeVerts G) = k`, one has `1 ≤ k`, `k + 2 ≤ n`, and
$cM_2(G) \le k (n - k) ((n - 1)^2 - k^2)$. -/
theorem complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hk : #(maxDegreeVerts G) = k) :
    (1 ≤ k ∧ k + 2 ≤ n) ∧
      complementarySecondZagrebIndex G ≤
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) := by
  rcases hbi.bounds_and_fiber_cards_of_maxDegree hcard hmax hk with
    ⟨hk1, hk_le_min, _, hk2, _, _⟩
  refine ⟨⟨hk1, hk2⟩, ?_⟩
  rw [complementarySecondZagrebIndex_eq_of_isBidegreed_maxDegree hconn hbi hcard hmax hk]
  have hprod_nonneg : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
    exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hkn)
  have hsq_le : (k : ℝ) ^ 2 ≤ (G.minDegree : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk_le_min) 2
  exact mul_le_mul_of_nonneg_left (by linarith) hprod_nonneg

private lemma adj_iff_of_isBidegreed_minDegree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hbi : IsBidegreed G) (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1)
    (hk : #(maxDegreeVerts G) = k) (hmin : G.minDegree = k) (u v : V) :
    G.Adj u v ↔ u ≠ v ∧ (u ∈ maxDegreeVerts G ∨ v ∈ maxDegreeVerts G) := by
  by_cases hu : u ∈ maxDegreeVerts G
  · have hu_deg : G.degree u = Fintype.card V - 1 :=
      ((mem_maxDegreeVerts_iff G u).mp hu).trans (hcard.symm ▸ hmax)
    refine ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inl hu⟩,
      fun ⟨hne, _⟩ ↦ ((G.degree_eq_card_sub_one u).mp hu_deg) hne⟩
  · by_cases hv : v ∈ maxDegreeVerts G
    · have hv_deg : G.degree v = Fintype.card V - 1 :=
        ((mem_maxDegreeVerts_iff G v).mp hv).trans (hcard.symm ▸ hmax)
      refine ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inr hv⟩,
        fun ⟨hne, _⟩ ↦ (((G.degree_eq_card_sub_one v).mp hv_deg) hne.symm).symm⟩
    · simp only [hu, hv, or_self, and_false, iff_false]
      have hu_deg : G.degree u = k := by
        rcases hbi.degree_eq_minDegree_or_maxDegree u with h₁ | h₂
        · exact h₁.trans hmin
        · exact absurd ((mem_maxDegreeVerts_iff G u).mpr h₂) hu
      have hsub := maxDegreeVerts_subset_neighborFinset_of_notMem G (hcard.symm ▸ hmax) hu
      have heq : maxDegreeVerts G = G.neighborFinset u :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [G.card_neighborFinset_eq_degree, hu_deg, hk])
      intro hadj
      exact hv (heq.symm ▸ (G.mem_neighborFinset u v).mpr hadj)

/-- In a connected bidegreed graph `G` of order `n` with `G.maxDegree = n - 1` and
`#(maxDegreeVerts G) = k`, `G.minDegree = k` holds if and only if `G` is isomorphic to
`splitCliqueIndepJoin n k`. -/
theorem minDegree_eq_card_maxDegreeVerts_iff_iso_splitCliqueIndepJoin {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hk : #(maxDegreeVerts G) = k) :
    G.minDegree = k ↔ Nonempty (G ≃g splitCliqueIndepJoin n k) := by
  have : Nonempty V := hconn.nonempty
  rcases hbi.bounds_and_fiber_cards_of_maxDegree hcard hmax hk with ⟨hk1, _, _, hk2, _, _⟩
  refine ⟨fun hmin ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · classical
    let M : Finset V := maxDegreeVerts G
    have hM_card : Fintype.card {v : V // v ∈ M} = k := by
      rw [Fintype.card_coe, hk]
    have hMc_card : Fintype.card {v : V // v ∉ M} = n - k := by
      have hsum := Fintype.card_congr (Equiv.sumCompl (· ∈ M))
      rw [Fintype.card_sum, hM_card, hcard] at hsum; omega
    let eM : {v : V // v ∈ M} ≃ Fin k := Fintype.equivFinOfCardEq hM_card
    let eI : {v : V // v ∉ M} ≃ Fin (n - k) := Fintype.equivFinOfCardEq hMc_card
    let eqv : V ≃ Fin k ⊕ Fin (n - k) :=
      (Equiv.sumCompl (· ∈ M)).symm.trans (Equiv.sumCongr eM eI)
    refine ⟨⟨eqv, fun {u v} ↦ ?_⟩⟩
    rw [adj_iff_of_isBidegreed_minDegree_eq hbi hcard hmax hk hmin u v]
    by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
    · have h1 : eqv u = Sum.inl (eM ⟨u, hu⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_pos hu]
      have h2 : eqv v = Sum.inl (eM ⟨v, hv⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_pos hv]
      rw [h1, h2, splitCliqueIndepJoin_adj_inl]
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, M, hu, true_or, and_true]
    · have h1 : eqv u = Sum.inl (eM ⟨u, hu⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_pos hu]
      have h2 : eqv v = Sum.inr (eI ⟨v, hv⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_neg hv]
      rw [h1, h2]
      have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
      simp [splitCliqueIndepJoin_adj_inl_inr, hne, M, hu]
    · have h1 : eqv u = Sum.inr (eI ⟨u, hu⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_neg hu]
      have h2 : eqv v = Sum.inl (eM ⟨v, hv⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_pos hv]
      rw [h1, h2]
      have hne : u ≠ v := fun h ↦ hu (h.symm ▸ hv)
      simp [splitCliqueIndepJoin_adj_inr_inl, hne, M, hv]
    · have h1 : eqv u = Sum.inr (eI ⟨u, hu⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_neg hu]
      have h2 : eqv v = Sum.inr (eI ⟨v, hv⟩) := by simp [eqv, Equiv.sumCompl_symm_apply_of_neg hv]
      rw [h1, h2]
      simp [splitCliqueIndepJoin_adj_inr, M, hu, hv]
  · have hdeg := e.degreeFinset_eq
    rcases hbi.minDegree_lt_maxDegree_and_degreeFinset_eq with ⟨_, hsetG⟩
    rw [hsetG, hmax, degreeFinset_splitCliqueIndepJoin hk1 (by omega)] at hdeg
    have hmem : k ∈ ({G.minDegree, n - 1} : Finset ℕ) := by
      rw [hdeg]; exact Finset.mem_insert_self k _
    rcases Finset.mem_insert.mp hmem with hmin_eq | hk_eq
    · exact hmin_eq.symm
    · rw [Finset.mem_singleton] at hk_eq; omega

/-- Equality in $cM_2(G) \le k (n - k) ((n - 1)^2 - k^2)$ for a connected bidegreed graph `G` of
order `n` with `G.maxDegree = n - 1` and `#(maxDegreeVerts G) = k` holds if and only if `G` is
isomorphic to `splitCliqueIndepJoin n k`. -/
theorem complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hk : #(maxDegreeVerts G) = k) :
    complementarySecondZagrebIndex G =
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) ↔
      Nonempty (G ≃g splitCliqueIndepJoin n k) := by
  rcases hbi.bounds_and_fiber_cards_of_maxDegree hcard hmax hk with ⟨hk1, _, _, hk2, _, _⟩
  rw [← minDegree_eq_card_maxDegreeVerts_iff_iso_splitCliqueIndepJoin hconn hbi hcard hmax hk,
    complementarySecondZagrebIndex_eq_of_isBidegreed_maxDegree hconn hbi hcard hmax hk]
  refine ⟨fun heq ↦ ?_, fun hmin ↦ by rw [hmin]⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
    linarith
  have hprod_ne : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≠ 0 := ne_of_gt (mul_pos hk_pos hnk_pos)
  have hsub_eq := mul_left_cancel₀ hprod_ne heq
  have hsq_nat : G.minDegree ^ 2 = k ^ 2 := by exact_mod_cast (by linarith :
    (G.minDegree : ℝ) ^ 2 = (k : ℝ) ^ 2)
  nlinarith

/-- On `Fin k ⊕ Fin (n - k)`, a connected bidegreed graph `G` with `G.maxDegree = n - 1` and
`maxDegreeVerts G = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩` attains
$cM_2(G) = k (n - k) ((n - 1)^2 - k^2)$ if and only if literally `G = splitCliqueIndepJoin n k`. -/
theorem complementarySecondZagrebIndex_eq_iff_eq_splitCliqueIndepJoin {n k : ℕ}
    {G : SimpleGraph (Fin k ⊕ Fin (n - k))} [DecidableRel G.Adj] (hconn : G.Connected)
    (hbi : IsBidegreed G) (hmax : G.maxDegree = n - 1)
    (hM : maxDegreeVerts G = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) :
    complementarySecondZagrebIndex G =
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) ↔
      G = splitCliqueIndepJoin n k := by
  have : Nonempty (Fin k ⊕ Fin (n - k)) := hconn.nonempty
  have hk_card : #(maxDegreeVerts G) = k := by rw [hM, Finset.card_map, Finset.card_fin]
  have hkn : k ≤ n := by
    by_contra hgt
    have h0 : n - k = 0 := by omega
    have hall : ∀ x : Fin k ⊕ Fin (n - k), G.degree x = G.maxDegree := by
      rintro (i | j)
      · exact (mem_maxDegreeVerts_iff G (Sum.inl i)).mp
          (hM ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · exact Fin.elim0 (h0 ▸ j)
    have hreg : G.IsRegular := G.isRegular_iff.mpr ⟨G.maxDegree, hall⟩
    have h1 : HasNumDegrees G 1 := (hasNumDegrees_one_iff_isRegular G).mpr hreg
    rw [isBidegreed_iff] at hbi; rw [hasNumDegrees_iff] at h1; omega
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := card_verts_splitCliqueIndepJoin hkn
  refine ⟨fun heq ↦ ?_, fun hG ↦ by
    subst hG
    rw [complementarySecondZagrebIndex_congr_decidable _ _
      (instDecidableRelSplitCliqueIndepJoinAdj n k)]
    exact complementarySecondZagrebIndex_splitCliqueIndepJoin_real hkn⟩
  have hiso := (complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin hconn hbi hcard hmax
    hk_card).mp heq
  have hmin := (minDegree_eq_card_maxDegreeVerts_iff_iso_splitCliqueIndepJoin hconn hbi hcard hmax
    hk_card).mpr hiso
  ext x y
  rw [adj_iff_of_isBidegreed_minDegree_eq hbi hcard hmax hk_card hmin x y, hM]
  rcases x with i | j <;> rcases y with i' | j'
  · simp [splitCliqueIndepJoin_adj_inl]
  · simp [splitCliqueIndepJoin_adj_inl_inr]
  · simp [splitCliqueIndepJoin_adj_inr_inl]
  · simp [splitCliqueIndepJoin_adj_inr]

end BidegreedMaxDegree

/-! ### 2. Real Polynomial Unimodality and $\varepsilon$-Parametrized Bidegreed Bound -/

section PolynomialAnalysis

/-- Real polynomial $f(x, y) = x (y - x) ((y - 1)^2 - x^2)$ interpolating
$cM_2(K_k + \overline{K}_{n - k})$ for real variables $x$ and $y$. -/
@[nolint defsWithUnderscore]
def splitJoinPoly (x y : ℝ) : ℝ := x * (y - x) * ((y - 1) ^ 2 - x ^ 2)

/-- Definitional unfolding of `splitJoinPoly`. -/
theorem splitJoinPoly_def (x y : ℝ) :
    splitJoinPoly x y = x * (y - x) * ((y - 1) ^ 2 - x ^ 2) := by rfl

/-- Scale identity $f(\varepsilon y, y) = \varepsilon y^2 (1 - \varepsilon) ((y - 1)^2 -
\varepsilon^2 y^2)$. -/
theorem splitJoinPoly_mul_scale (ε y : ℝ) :
    splitJoinPoly (ε * y) y = ε * y ^ 2 * (1 - ε) * ((y - 1) ^ 2 - ε ^ 2 * y ^ 2) := by
  rw [splitJoinPoly_def]; ring

/-- For `k ≤ n`, `complementarySecondZagrebIndex (splitCliqueIndepJoin n k)` equals
`splitJoinPoly k n`. -/
theorem complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly {n k : ℕ}
    (hkn : k ≤ n) :
    complementarySecondZagrebIndex (splitCliqueIndepJoin n k) = splitJoinPoly (k : ℝ) (n : ℝ) := by
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin_real hkn, splitJoinPoly_def]

/-- Exact derivative `HasDerivAt` of $x \mapsto f(x, y)$:
$\frac{\partial f}{\partial x}(x, y) = 4 x^3 - 3 y x^2 - 2 (y - 1)^2 x + y (y - 1)^2$. -/
theorem hasDerivAt_splitJoinPoly (x y : ℝ) :
    HasDerivAt (fun t ↦ splitJoinPoly t y)
      (4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2) x := by
  convert (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul y)).sub
      ((hasDerivAt_pow 2 x).const_mul ((y - 1) ^ 2))).add
    ((hasDerivAt_id x).const_mul (y * (y - 1) ^ 2)) using 1
  · ext t; simp only [Pi.add_apply, Pi.sub_apply, id_eq, splitJoinPoly_def]; ring
  · norm_num; ring

/-- Formula for `deriv (fun t ↦ splitJoinPoly t y) x`. -/
theorem deriv_splitJoinPoly (x y : ℝ) :
    deriv (fun t ↦ splitJoinPoly t y) x =
      4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2 :=
  (hasDerivAt_splitJoinPoly x y).deriv

private lemma splitJoinDeriv_sub_eq (x a y : ℝ) :
    (4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2) -
      (4 * a ^ 3 - 3 * y * a ^ 2 - 2 * (y - 1) ^ 2 * a + y * (y - 1) ^ 2) =
    (a - x) * (2 * (y - 1) ^ 2 + 3 * (y - 2 * a) * (x + a) + 2 * (a - x) * (a + 2 * x)) := by
  ring

private lemma splitJoinDeriv_strictAnti_half {x a y : ℝ} (hx : 0 ≤ x) (hxa : x < a)
    (hay : 2 * a ≤ y) (hy : 1 < y) :
    4 * a ^ 3 - 3 * y * a ^ 2 - 2 * (y - 1) ^ 2 * a + y * (y - 1) ^ 2 <
      4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2 := by
  have hsub := splitJoinDeriv_sub_eq x a y
  have h1 : 0 < a - x := sub_pos.mpr hxa
  have ha0 : 0 ≤ a := le_of_lt (lt_of_le_of_lt hx hxa)
  have h2 : 0 < 2 * (y - 1) ^ 2 := by
    have : 0 < y - 1 := sub_pos.mpr hy
    positivity
  have h3 : 0 ≤ 3 * (y - 2 * a) * (x + a) + 2 * (a - x) * (a + 2 * x) := by
    have : 0 ≤ y - 2 * a := sub_nonneg.mpr hay
    have : 0 ≤ a - x := le_of_lt h1
    positivity
  have hprod : 0 < (a - x) *
      (2 * (y - 1) ^ 2 + 3 * (y - 2 * a) * (x + a) + 2 * (a - x) * (a + 2 * x)) :=
    mul_pos h1 (by linarith)
  linarith

/-- Strict positivity of $\frac{\partial f}{\partial x}(x, y)$ for $0 \le x \le \frac{373}{1000} y$
and $y \ge 11$. -/
theorem deriv_splitJoinPoly_pos_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ (373 / 1000 : ℝ) * y)
    (hy : 11 ≤ y) :
    0 < 4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2 := by
  let a : ℝ := (373 / 1000 : ℝ) * y
  have ha_pos : 0 < 4 * a ^ 3 - 3 * y * a ^ 2 - 2 * (y - 1) ^ 2 * a + y * (y - 1) ^ 2 := by
    have hid : 4 * a ^ 3 - 3 * y * a ^ 2 - 2 * (y - 1) ^ 2 * a + y * (y - 1) ^ 2 =
        (36876477 + 1280057221 * (y - 11) + 237596111 * (y - 11) ^ 2 +
          11048367 * (y - 11) ^ 3) / 250000000 := by
      dsimp only [a]; ring
    rw [hid]
    have hu : 0 ≤ y - 11 := sub_nonneg.mpr hy
    positivity
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ha_pos
  · exact ha_pos.trans (splitJoinDeriv_strictAnti_half (y := y) hx0 hlt (by dsimp [a]; linarith)
      (by linarith))

/-- Strict negativity of $\frac{\partial f}{\partial x}(x, y)$ for
$\frac{391}{1000} y \le x \le y - 2$ and $y \ge 11$. -/
theorem deriv_splitJoinPoly_neg_of_ge {x y : ℝ} (hxy : (391 / 1000 : ℝ) * y ≤ x)
    (hx_top : x ≤ y - 2) (hy : 11 ≤ y) :
    4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2 < 0 := by
  let a : ℝ := (391 / 1000 : ℝ) * y
  let b : ℝ := y - 2
  let g : ℝ → ℝ := fun t ↦ 4 * t ^ 3 - 3 * y * t ^ 2 - 2 * (y - 1) ^ 2 * t + y * (y - 1) ^ 2
  have hu : 0 ≤ y - 11 := sub_nonneg.mpr hy
  have hga : g a < 0 := by
    have hid : g a = -((13100975349 + 2482993277 * (y - 11) + 121681207 * (y - 11) ^ 2 +
        384279 * (y - 11) ^ 3) / 250000000) := by
      dsimp only [g, a]; ring
    rw [hid]
    have hpos : (0 : ℝ) < (13100975349 + 2482993277 * (y - 11) + 121681207 * (y - 11) ^ 2 +
        384279 * (y - 11) ^ 3) / 250000000 := by positivity
    linarith
  have hgb : g b < 0 := by
    have hid : g b = -(457 + 105 * (y - 11) + 6 * (y - 11) ^ 2) := by
      dsimp only [g, b]; ring
    rw [hid]
    have hpos : (0 : ℝ) < 457 + 105 * (y - 11) + 6 * (y - 11) ^ 2 := by positivity
    linarith
  have hconv_id : (b - a) * g x = (b - x) * g a + (x - a) * g b -
      (b - a) * (x - a) * (b - x) * (4 * (x + a + b) - 3 * y) := by
    dsimp only [g]; ring
  have hba : 0 < b - a := by dsimp only [a, b]; linarith
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hxy
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx_top
  have h3y : 0 ≤ 4 * (x + a + b) - 3 * y := by dsimp only [a, b] at hxy ⊢; linarith
  have hrem : 0 ≤ (b - a) * (x - a) * (b - x) * (4 * (x + a + b) - 3 * y) := by positivity
  let M : ℝ := max (g a) (g b)
  have hM_neg : M < 0 := max_lt hga hgb
  have hlin : (b - x) * g a + (x - a) * g b ≤ (b - a) * M := by
    have h1 : (b - x) * g a ≤ (b - x) * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hbx
    have h2 : (x - a) * g b ≤ (x - a) * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hxa
    linarith
  have hprod_neg : (b - a) * g x < 0 := by
    have hbm : (b - a) * M < 0 := mul_neg_of_pos_of_neg hba hM_neg
    linarith
  nlinarith

private lemma strictMonoOn_of_hasDerivAt_pos {u v y : ℝ}
    (hpos : ∀ c ∈ Set.Ioo u v,
      0 < 4 * c ^ 3 - 3 * y * c ^ 2 - 2 * (y - 1) ^ 2 * c + y * (y - 1) ^ 2) :
    StrictMonoOn (fun x ↦ splitJoinPoly x y) (Set.Icc u v) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hcont : ContinuousOn (fun x ↦ splitJoinPoly x y) (Set.Icc x₁ x₂) :=
    fun x _ ↦ (hasDerivAt_splitJoinPoly x y).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ splitJoinPoly x y)
    (fun x ↦ 4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2)
    hx₁₂ hcont (fun x _ ↦ hasDerivAt_splitJoinPoly x y)
  have hc_uv : c ∈ Set.Ioo u v := ⟨lt_of_le_of_lt hx₁.1 hc.1, lt_of_lt_of_le hc.2 hx₂.2⟩
  have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have hc_pos := hpos c hc_uv
  have hmul : splitJoinPoly x₂ y - splitJoinPoly x₁ y =
      (4 * c ^ 3 - 3 * y * c ^ 2 - 2 * (y - 1) ^ 2 * c + y * (y - 1) ^ 2) * (x₂ - x₁) := by
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hdiff_pos)]
  dsimp only
  nlinarith

private lemma strictAntiOn_of_hasDerivAt_neg {u v y : ℝ}
    (hneg : ∀ c ∈ Set.Ioo u v,
      4 * c ^ 3 - 3 * y * c ^ 2 - 2 * (y - 1) ^ 2 * c + y * (y - 1) ^ 2 < 0) :
    StrictAntiOn (fun x ↦ splitJoinPoly x y) (Set.Icc u v) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hcont : ContinuousOn (fun x ↦ splitJoinPoly x y) (Set.Icc x₁ x₂) :=
    fun x _ ↦ (hasDerivAt_splitJoinPoly x y).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ splitJoinPoly x y)
    (fun x ↦ 4 * x ^ 3 - 3 * y * x ^ 2 - 2 * (y - 1) ^ 2 * x + y * (y - 1) ^ 2)
    hx₁₂ hcont (fun x _ ↦ hasDerivAt_splitJoinPoly x y)
  have hc_uv : c ∈ Set.Ioo u v := ⟨lt_of_le_of_lt hx₁.1 hc.1, lt_of_lt_of_le hc.2 hx₂.2⟩
  have hdiff_pos : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have hc_neg := hneg c hc_uv
  have hmul : splitJoinPoly x₂ y - splitJoinPoly x₁ y =
      (4 * c ^ 3 - 3 * y * c ^ 2 - 2 * (y - 1) ^ 2 * c + y * (y - 1) ^ 2) * (x₂ - x₁) := by
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hdiff_pos)]
  dsimp only
  nlinarith

/-- For $y \ge 11$, $x \mapsto f(x, y)$ is strictly increasing on $[0, \frac{373}{1000} y]$. -/
theorem strictMonoOn_splitJoinPoly_Icc {y : ℝ} (hy : 11 ≤ y) :
    StrictMonoOn (fun x ↦ splitJoinPoly x y) (Set.Icc 0 ((373 / 1000 : ℝ) * y)) :=
  strictMonoOn_of_hasDerivAt_pos fun _ hc ↦
    deriv_splitJoinPoly_pos_of_le (le_of_lt hc.1) (le_of_lt hc.2) hy

/-- For $y \ge 11$, $x \mapsto f(x, y)$ is strictly decreasing on
$[\frac{391}{1000} y, y - 2]$. -/
theorem strictAntiOn_splitJoinPoly_Icc {y : ℝ} (hy : 11 ≤ y) :
    StrictAntiOn (fun x ↦ splitJoinPoly x y) (Set.Icc ((391 / 1000 : ℝ) * y) (y - 2)) :=
  strictAntiOn_of_hasDerivAt_neg fun _ hc ↦
    deriv_splitJoinPoly_neg_of_ge (le_of_lt hc.1) (le_of_lt hc.2) hy

/-- **Strict unimodality of `splitJoinPoly` on $[0, y - 2]$**: for every $y \ge 11$, there exists a
unique real peak $x_0 \in (\frac{373}{1000} y, \frac{391}{1000} y)$ such that $x \mapsto f(x, y)$ is
strictly increasing on $[0, x_0]$, strictly decreasing on $[x_0, y - 2]$, and uniquely maximized
over $[1, y - 2]$ at $x_0$. -/
theorem exists_unique_splitJoinPoly_maximizer_Icc {y : ℝ} (hy : 11 ≤ y) :
    ∃ x₀ : ℝ, (373 / 1000 : ℝ) * y < x₀ ∧ x₀ < (391 / 1000 : ℝ) * y ∧
      StrictMonoOn (fun x ↦ splitJoinPoly x y) (Set.Icc 0 x₀) ∧
      StrictAntiOn (fun x ↦ splitJoinPoly x y) (Set.Icc x₀ (y - 2)) ∧
      IsMaxOn (fun x ↦ splitJoinPoly x y) (Set.Icc 1 (y - 2)) x₀ ∧
      ∀ z ∈ Set.Icc 1 (y - 2),
        IsMaxOn (fun x ↦ splitJoinPoly x y) (Set.Icc 1 (y - 2)) z → z = x₀ := by
  let a : ℝ := (373 / 1000 : ℝ) * y
  let b : ℝ := (391 / 1000 : ℝ) * y
  let g : ℝ → ℝ := fun t ↦ 4 * t ^ 3 - 3 * y * t ^ 2 - 2 * (y - 1) ^ 2 * t + y * (y - 1) ^ 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hga : 0 < g a := deriv_splitJoinPoly_pos_of_le (by dsimp [a]; linarith) (le_refl a) hy
  have hgb : g b < 0 := deriv_splitJoinPoly_neg_of_ge (le_refl b) (by dsimp [b]; linarith) hy
  have hg_cont : ContinuousOn g (Set.Icc a b) := by fun_prop
  have h0_mem : (0 : ℝ) ∈ g '' Set.Icc a b :=
    intermediate_value_Icc' hab hg_cont ⟨le_of_lt hgb, le_of_lt hga⟩
  rcases h0_mem with ⟨x₀, hx₀_ab, hx₀_zero⟩
  have hx₀_gt : a < x₀ := lt_of_le_of_ne hx₀_ab.1 (fun h ↦ by subst h; linarith)
  have hx₀_lt : x₀ < b := lt_of_le_of_ne hx₀_ab.2 (fun h ↦ by subst h; linarith)
  have hmono : StrictMonoOn (fun x ↦ splitJoinPoly x y) (Set.Icc 0 x₀) :=
    strictMonoOn_of_hasDerivAt_pos fun c hc ↦ by
      have hlt := splitJoinDeriv_strictAnti_half (y := y) (le_of_lt hc.1) hc.2
        (by dsimp [b] at hx₀_lt; linarith) (by linarith)
      change g x₀ < g c at hlt; linarith
  have hanti : StrictAntiOn (fun x ↦ splitJoinPoly x y) (Set.Icc x₀ (y - 2)) :=
    strictAntiOn_of_hasDerivAt_neg fun c hc ↦ by
      by_cases hcb : c ≤ b
      · have hlt := splitJoinDeriv_strictAnti_half (y := y) (by dsimp [a] at hx₀_gt; linarith)
          hc.1 (by dsimp [b] at hcb; linarith) (by linarith)
        change g c < g x₀ at hlt; linarith
      · push Not at hcb
        exact deriv_splitJoinPoly_neg_of_ge (le_of_lt hcb) (le_of_lt hc.2) hy
  have hx₀_mem : x₀ ∈ Set.Icc 1 (y - 2) := by
    dsimp [a, b] at hx₀_gt hx₀_lt; exact ⟨by linarith, by linarith⟩
  have hstrict_max : ∀ z ∈ Set.Icc 1 (y - 2), z ≠ x₀ →
      splitJoinPoly z y < splitJoinPoly x₀ y := fun z hz hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨by linarith [hz.1], le_of_lt hlt⟩ ⟨by linarith [hx₀_mem.1], le_refl x₀⟩ hlt
    · exact hanti ⟨le_refl x₀, hx₀_mem.2⟩ ⟨le_of_lt hgt, hz.2⟩ hgt
  have hisMax : IsMaxOn (fun x ↦ splitJoinPoly x y) (Set.Icc 1 (y - 2)) x₀ := fun z hz ↦ by
    by_cases hne : z = x₀
    · rw [hne]; exact le_refl _
    · exact le_of_lt (hstrict_max z hz hne)
  refine ⟨x₀, hx₀_gt, hx₀_lt, hmono, hanti, hisMax, fun z hz hz_max ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hz_max hx₀_mem) (hstrict_max z hz hne)

/-- Complete bidegreed extremal theorem for $n \ge 11$: for any connected bidegreed graph `G` of
order `n` with `G.maxDegree = n - 1` and `#(maxDegreeVerts G) = k`, we have:
1. $cM_2(G) \le k (n - k) ((n - 1)^2 - k^2)$,
2. equality holds if and only if `G` is isomorphic to $K_k + \overline{K}_{n - k}$, and
3. $cM_2(G) \le \varepsilon n^2 (1 - \varepsilon) ((n - 1)^2 - \varepsilon^2 n^2)$ for some real
   $\varepsilon$ satisfying $\frac{372}{1000} < \varepsilon < \frac{392}{1000}$. -/
theorem bidegreed_maxDegree_cm2_bounds_and_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hconn : G.Connected) (hbi : IsBidegreed G)
    (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) (hn : 11 ≤ n)
    (hk : #(maxDegreeVerts G) = k) :
    complementarySecondZagrebIndex G ≤
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) ∧
      (complementarySecondZagrebIndex G =
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) ↔
        Nonempty (G ≃g splitCliqueIndepJoin n k)) ∧
      ∃ ε : ℝ, 372 / 1000 < ε ∧ ε < 392 / 1000 ∧
        complementarySecondZagrebIndex G ≤
          ε * (n : ℝ) ^ 2 * (1 - ε) * (((n : ℝ) - 1) ^ 2 - ε ^ 2 * (n : ℝ) ^ 2) := by
  obtain ⟨⟨hk1, hk2⟩, hle⟩ :=
    complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree hconn hbi hcard hmax hk
  have heq_iff :=
    complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin hconn hbi hcard hmax hk
  have hn_real : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨x₀, hx₀_lo, hx₀_hi, _, _, hisMax, _⟩ := exists_unique_splitJoinPoly_maximizer_Icc hn_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let ε : ℝ := x₀ / (n : ℝ)
  have hε_mul : ε * (n : ℝ) = x₀ := div_mul_cancel₀ x₀ (ne_of_gt hn_pos)
  have hk_mem : (k : ℝ) ∈ Set.Icc 1 ((n : ℝ) - 2) := by
    refine ⟨by exact_mod_cast hk1, ?_⟩
    have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk2
    linarith
  have hpoly_le : splitJoinPoly (k : ℝ) (n : ℝ) ≤ splitJoinPoly x₀ (n : ℝ) := hisMax hk_mem
  rw [← hε_mul, splitJoinPoly_mul_scale] at hpoly_le
  refine ⟨hle, heq_iff, ε, ?_, ?_, hle.trans (by rw [← splitJoinPoly_def]; exact hpoly_le)⟩
  · have : (373 / 1000 : ℝ) < ε := (lt_div_iff₀ hn_pos).mpr hx₀_lo
    linarith
  · have : ε < (391 / 1000 : ℝ) := (div_lt_iff₀ hn_pos).mpr hx₀_hi
    linarith

end PolynomialAnalysis

/-! ### 3. Computable Optimal Clique Order, Optimal Split-Join Bounds, and Tridegreed Bridges -/

section OptimalSplitJoinBounds

/-- For `3 ≤ n`, maximizing $cM_2(K_j + \overline{K}_{n - j})$ over `1 ≤ j ≤ n - 1`
(`IsFurtulaOzOptimalCliqueOrder n k`) is equivalent to maximizing over `1 ≤ j ≤ n - 2`. -/
theorem isFurtulaOzOptimalCliqueOrder_iff_le_sub_two {n k : ℕ} (hn : 3 ≤ n) :
    IsFurtulaOzOptimalCliqueOrder n k ↔
      1 ≤ k ∧ k ≤ n - 2 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
          complementarySecondZagrebIndex (splitCliqueIndepJoin n k) := by
  rw [isFurtulaOzOptimalCliqueOrder_def]
  have h1_pos : (0 : ℝ) < complementarySecondZagrebIndex (splitCliqueIndepJoin n 1) := by
    rw [complementarySecondZagrebIndex_splitCliqueIndepJoin (by omega : 1 ≤ n)]
    have hsub2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    push_cast
    nlinarith
  have hn1_zero : complementarySecondZagrebIndex (splitCliqueIndepJoin n (n - 1)) = 0 := by
    rw [complementarySecondZagrebIndex_splitCliqueIndepJoin (by omega : n - 1 ≤ n)]; ring
  refine ⟨fun ⟨hk1, hk_le, hmax⟩ ↦ ⟨hk1, ?_, fun j hj1 hj2 ↦ hmax j hj1 (by omega)⟩,
    fun ⟨hk1, hk2, hmax⟩ ↦ ⟨hk1, by omega, fun j hj1 hj_le ↦ ?_⟩⟩
  · by_contra hgt
    have hk_eq : k = n - 1 := by omega
    have hle := hmax 1 (le_refl 1) (by omega)
    rw [hk_eq, hn1_zero] at hle; linarith
  · rcases eq_or_lt_of_le hj_le with rfl | hlt
    · rw [hn1_zero]; exact complementarySecondZagrebIndex_nonneg _
    · exact hmax j hj1 (by omega)

/-- Natural-number polynomial $k (n - k) ((n - 1)^2 - k^2)$ giving
`complementarySecondZagrebIndexNat (splitCliqueIndepJoin n k)` for $k \le n$. -/
@[nolint defsWithUnderscore]
def splitJoinNatPoly (n k : ℕ) : ℕ := k * (n - k) * ((n - 1) ^ 2 - k ^ 2)

/-- Definitional unfolding of `splitJoinNatPoly`. -/
theorem splitJoinNatPoly_def (n k : ℕ) :
    splitJoinNatPoly n k = k * (n - k) * ((n - 1) ^ 2 - k ^ 2) := by rfl

/-- Computable optimal clique order $k \in \{1, \dots, n - 1\}$ maximizing
$cM_2(K_k + \overline{K}_{n - k})$ (breaking ties in favor of the smallest $k$, and returning `0`
for $n \le 1$). -/
@[nolint defsWithUnderscore]
def optimalSplitCliqueOrder (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else (List.range (n - 2)).foldl
    (fun best i ↦ if splitJoinNatPoly n best < splitJoinNatPoly n (i + 2) then i + 2 else best) 1

/-- Definitional unfolding of `optimalSplitCliqueOrder`. -/
theorem optimalSplitCliqueOrder_def (n : ℕ) :
    optimalSplitCliqueOrder n =
      if n ≤ 1 then 0
      else (List.range (n - 2)).foldl
        (fun best i ↦
          if splitJoinNatPoly n best < splitJoinNatPoly n (i + 2) then i + 2 else best) 1 := by
  rfl

private lemma foldl_optimalSplitCliqueOrder_spec (n m : ℕ) :
    let best := (List.range m).foldl
      (fun best i ↦
        if splitJoinNatPoly n best < splitJoinNatPoly n (i + 2) then i + 2 else best) 1
    1 ≤ best ∧ best ≤ m + 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → splitJoinNatPoly n j ≤ splitJoinNatPoly n best) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → splitJoinNatPoly n best ≤ splitJoinNatPoly n j → best ≤ j) := by
  induction m with
  | zero =>
    dsimp only [List.range_zero, List.foldl_nil]
    refine ⟨le_refl 1, le_refl 1, fun j hj1 hj2 ↦ ?_, fun j hj1 _ _ ↦ hj1⟩
    have : j = 1 := by omega
    subst this; exact le_refl _
  | succ m ih =>
    rcases ih with ⟨hb1, hbm, hmax, hmin⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hlt
    · refine ⟨by omega, by omega, fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 hge ↦ ?_⟩
      · rcases eq_or_lt_of_le hj2 with rfl | hj_lt
        · exact le_refl _
        · exact le_of_lt ((hmax j hj1 (by omega)).trans_lt hlt)
      · by_contra hgt
        have := (hmax j hj1 (by omega)).trans_lt hlt
        omega
    · refine ⟨hb1, by omega, fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 hge ↦ ?_⟩
      · rcases eq_or_lt_of_le hj2 with rfl | hj_lt
        · have h2 : m + 1 + 1 = m + 2 := by omega
          rw [h2]; omega
        · exact hmax j hj1 (by omega)
      · rcases eq_or_lt_of_le hj2 with rfl | hj_lt
        · omega
        · exact hmin j hj1 (by omega) hge

/-- For every `n ≥ 2` (and in particular every `n ≥ 3`), `optimalSplitCliqueOrder n` attains the
maximum of $cM_2(K_k + \overline{K}_{n - k})$ over `1 ≤ k ≤ n - 1`. -/
theorem isFurtulaOzOptimalCliqueOrder_optimalSplitCliqueOrder {n : ℕ} (hn : 2 ≤ n) :
    IsFurtulaOzOptimalCliqueOrder n (optimalSplitCliqueOrder n) := by
  rw [isFurtulaOzOptimalCliqueOrder_iff_poly, optimalSplitCliqueOrder_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rcases foldl_optimalSplitCliqueOrder_spec n (n - 2) with ⟨hb1, hbm, hmax, _⟩
  have hm : n - 2 + 1 = n - 1 := by omega
  refine ⟨hb1, hm ▸ hbm, fun j hj1 hj2 ↦ ?_⟩
  simpa [splitJoinNatPoly_def] using hmax j hj1 (hm.symm ▸ hj2)

/-- `optimalSplitCliqueOrder n` is the least clique order satisfying
`IsFurtulaOzOptimalCliqueOrder n j` for `2 ≤ n`. -/
theorem optimalSplitCliqueOrder_le_of_isFurtulaOzOptimalCliqueOrder {n j : ℕ} (hn : 2 ≤ n)
    (hj : IsFurtulaOzOptimalCliqueOrder n j) :
    optimalSplitCliqueOrder n ≤ j := by
  have hopt := isFurtulaOzOptimalCliqueOrder_optimalSplitCliqueOrder hn
  rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at hj hopt
  rw [optimalSplitCliqueOrder_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rcases foldl_optimalSplitCliqueOrder_spec n (n - 2) with ⟨hb1, hbm, _, hmin⟩
  have hm : n - 2 + 1 = n - 1 := by omega
  apply hmin j hj.1 (hm.symm ▸ hj.2.1)
  have hge := hj.2.2 _ hb1 (hm ▸ hbm)
  simpa [splitJoinNatPoly_def] using hge

/-- **Boundary counterexample at $n = 15$**: `splitCliqueIndepJoin 15 6` uniquely maximizes $cM_2$
over $\{K_j + \overline{K}_{15 - j} : 1 \le j \le 13\}$, while $k = 6 = \frac{4}{10} \cdot 15$
violates the strict inequality $k < \frac{4}{10} \cdot 15$. -/
theorem corollary2_counterexample_n15 :
    IsFurtulaOzOptimalCliqueOrder 15 6 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 13 → j ≠ 6 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin 15 j) <
          complementarySecondZagrebIndex (splitCliqueIndepJoin 15 6)) ∧
      ¬ ((6 : ℝ) < (4 / 10 : ℝ) * (15 : ℝ)) := by
  refine ⟨by decide, fun j hj1 hj2 hjne ↦ ?_, by norm_num⟩
  rw [complementarySecondZagrebIndex_lt_iff_nat_lt,
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by omega : j ≤ 15),
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by decide : 6 ≤ 15)]
  have hfin : ∀ j ∈ Finset.Icc 1 13, j ≠ 6 →
      j * (15 - j) * ((15 - 1) ^ 2 - j ^ 2) < 6 * (15 - 6) * ((15 - 1) ^ 2 - 6 ^ 2) := by decide
  exact hfin j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hjne

/-- **Boundary counterexample at $n = 12$**: `splitCliqueIndepJoin 12 5` maximizes $cM_2$ over
$\{K_j + \overline{K}_{12 - j} : 1 \le j \le 10\}$ (tying with $k = 4$ at $cM_2 = 3360$), while
$\frac{4}{10} \cdot 12 < 5$. -/
theorem corollary2_counterexample_n12 :
    IsFurtulaOzOptimalCliqueOrder 12 5 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin 12 j) ≤
          complementarySecondZagrebIndex (splitCliqueIndepJoin 12 5)) ∧
      (4 / 10 : ℝ) * (12 : ℝ) < (5 : ℝ) := by
  have hopt : IsFurtulaOzOptimalCliqueOrder 12 5 := by decide
  exact ⟨hopt, ((isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by decide)).mp hopt).2.2,
    by norm_num⟩

/-- **Boundary counterexamples at $n \in \{15, 20, 25, 30\}$**: for each of these four multiples of
`5`, $k = 2n / 5$ uniquely maximizes $cM_2$ over
$\{K_j + \overline{K}_{n - j} : 1 \le j \le n - 2\}$ and satisfies $k = \frac{4}{10} n$. -/
theorem corollary2_counterexample_multiples_of_five {n : ℕ}
    (hn : n ∈ ({15, 20, 25, 30} : Finset ℕ)) :
    1 ≤ 2 * n / 5 ∧ 2 * n / 5 ≤ n - 2 ∧
      IsFurtulaOzOptimalCliqueOrder n (2 * n / 5) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 2 → j ≠ 2 * n / 5 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin n j) <
          complementarySecondZagrebIndex (splitCliqueIndepJoin n (2 * n / 5))) ∧
      ((2 * n / 5 : ℕ) : ℝ) = (4 / 10 : ℝ) * (n : ℝ) := by
  have hfin : ∀ m ∈ ({15, 20, 25, 30} : Finset ℕ),
      1 ≤ 2 * m / 5 ∧ 2 * m / 5 ≤ m - 2 ∧ IsFurtulaOzOptimalCliqueOrder m (2 * m / 5) ∧
      (∀ j ∈ Finset.Icc 1 (m - 2), j ≠ 2 * m / 5 →
        j * (m - j) * ((m - 1) ^ 2 - j ^ 2) <
          (2 * m / 5) * (m - 2 * m / 5) * ((m - 1) ^ 2 - (2 * m / 5) ^ 2)) := by decide
  rcases hfin n hn with ⟨hk1, hk2, hopt, hstrict⟩
  refine ⟨hk1, hk2, hopt, fun j hj1 hj2 hjne ↦ ?_, ?_⟩
  · rw [complementarySecondZagrebIndex_lt_iff_nat_lt,
      complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by omega : j ≤ n),
      complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by omega : 2 * n / 5 ≤ n)]
    exact hstrict j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hjne
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> norm_num

/-- **Unconditional lower bound $\frac{3}{10} n < k$** for every optimal split join of order
$n \ge 11$. -/
theorem optimal_splitCliqueIndepJoin_lower_bound {n k : ℕ} (hn : 11 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2)
    (hmax : ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) :
    (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) := by
  by_cases hn14 : 14 ≤ n
  · by_contra hle
    push Not at hle
    have hn_real : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn14_real : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (373 / 1000 : ℝ) * (n : ℝ) := by push_cast; linarith
    have hk1_sub2 : k + 1 ≤ n - 2 := by
      have h3 : (k : ℝ) + 3 ≤ (n : ℝ) := by linarith
      have h3_nat : k + 3 ≤ n := by exact_mod_cast h3
      omega
    have hlt : splitJoinPoly (k : ℝ) (n : ℝ) < splitJoinPoly ((k + 1 : ℕ) : ℝ) (n : ℝ) :=
      strictMonoOn_splitJoinPoly_Icc hn_real
        ⟨Nat.cast_nonneg k, by linarith⟩ ⟨Nat.cast_nonneg (k + 1), hk1_le⟩
        (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega),
      ← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega)] at hlt
    exact not_lt_of_ge (hmax (k + 1) (by omega) hk1_sub2) hlt
  · have hopt : IsFurtulaOzOptimalCliqueOrder n k :=
      (isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by omega)).mpr ⟨hk1, hk2, hmax⟩
    have hfin : ∀ m ∈ Finset.Icc 11 13, ∀ j ∈ Finset.Icc 1 (m - 2),
        IsFurtulaOzOptimalCliqueOrder m j → 3 * m < 10 * j := by decide
    have hnat : 3 * n < 10 * k :=
      hfin n (Finset.mem_Icc.mpr ⟨hn, by omega⟩) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) hopt
    have hreal : 3 * (n : ℝ) < 10 * (k : ℝ) := by exact_mod_cast hnat
    linarith

private lemma splitJoinPoly_lt_pred_of_two_fifths_le {x y : ℝ} (hy : 35 ≤ y)
    (hx_lo : (2 / 5 : ℝ) * y ≤ x) (hx_hi : x ≤ y - 2) :
    splitJoinPoly x y < splitJoinPoly (x - 1) y := by
  by_cases hx_anti : (391 / 1000 : ℝ) * y ≤ x - 1
  · exact strictAntiOn_splitJoinPoly_Icc (by linarith)
      ⟨hx_anti, by linarith⟩ ⟨by linarith, hx_hi⟩ (by linarith)
  · push Not at hx_anti
    let a : ℝ := (2 / 5 : ℝ) * y
    let h : ℝ → ℝ := fun t ↦ splitJoinPoly t y - splitJoinPoly (t - 1) y
    have h_ha : h a < 0 := by
      have hid : h a = -(42 + (153 / 5) * (y - 35) + (42 / 25) * (y - 35) ^ 2 +
          (3 / 125) * (y - 35) ^ 3) := by
        dsimp only [h, a]; rw [splitJoinPoly_def, splitJoinPoly_def]; ring
      rw [hid]
      have hu : 0 ≤ y - 35 := sub_nonneg.mpr hy
      have hpos : (0 : ℝ) < 42 + (153 / 5) * (y - 35) + (42 / 25) * (y - 35) ^ 2 +
          (3 / 125) * (y - 35) ^ 3 := by positivity
      linarith
    have h_diff : h x - h a = -(x - a) *
        (2 * (y - 1) ^ 2 - 3 * y - 4 + 6 * (x + a) + 3 * (y - 2 * x) * (x + a) +
          2 * (x - a) * (x + 2 * a)) := by
      dsimp only [h]; rw [splitJoinPoly_def, splitJoinPoly_def, splitJoinPoly_def,
        splitJoinPoly_def]; ring
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx_lo
    have hy2x : 0 ≤ y - 2 * x := by linarith
    have ha_pos : 0 ≤ a := by dsimp [a]; positivity
    have hx_pos : 0 ≤ x := le_trans ha_pos hx_lo
    have hquad_pos : 0 ≤ 2 * (y - 1) ^ 2 - 3 * y - 4 := by nlinarith
    have hfac_nonneg : 0 ≤ 2 * (y - 1) ^ 2 - 3 * y - 4 + 6 * (x + a) +
        3 * (y - 2 * x) * (x + a) + 2 * (x - a) * (x + 2 * a) := by
      have : 0 ≤ 6 * (x + a) + 3 * (y - 2 * x) * (x + a) + 2 * (x - a) * (x + 2 * a) := by
        positivity
      linarith
    have hprod_nonneg : 0 ≤ (x - a) *
        (2 * (y - 1) ^ 2 - 3 * y - 4 + 6 * (x + a) + 3 * (y - 2 * x) * (x + a) +
          2 * (x - a) * (x + 2 * a)) := mul_nonneg hxa hfac_nonneg
    have h_hx : h x < 0 := by linarith
    dsimp only [h] at h_hx; linarith

/-- **Sharp optimal split-join bounds**: for every $n \ge 11$ with
$n \notin \{12, 15, 20, 25, 30\}$, if $K_k + \overline{K}_{n - k}$ ($1 \le k \le n - 2$) maximizes
$cM_2$ over $\{K_j + \overline{K}_{n - j} : 1 \le j \le n - 2\}$, then
$\frac{3}{10} n < k < \frac{4}{10} n$. -/
theorem optimal_splitCliqueIndepJoin_bounds_of_ne {n k : ℕ} (hn : 11 ≤ n)
    (hne : n ∉ ({12, 15, 20, 25, 30} : Finset ℕ)) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (hmax : ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) :
    (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) < (4 / 10 : ℝ) * (n : ℝ) := by
  have hlo := optimal_splitCliqueIndepJoin_lower_bound hn hk1 hk2 hmax
  refine ⟨hlo, ?_⟩
  by_cases hn35 : 35 ≤ n
  · by_contra hge
    push Not at hge
    have hk_ge2 : 2 ≤ k := by
      have : (3.3 : ℝ) < (k : ℝ) := by
        have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have : 3 < k := by exact_mod_cast (by linarith : (3 : ℝ) < (k : ℝ))
      omega
    have hn35_real : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn35
    have hk_hi : (k : ℝ) ≤ (n : ℝ) - 2 := by
      have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      linarith
    have hlt := splitJoinPoly_lt_pred_of_two_fifths_le hn35_real (by linarith) hk_hi
    have hpred : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hpred,
      ← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega),
      ← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega)] at hlt
    exact not_lt_of_ge (hmax (k - 1) (by omega) (by omega)) hlt
  · have hopt : IsFurtulaOzOptimalCliqueOrder n k :=
      (isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by omega)).mpr ⟨hk1, hk2, hmax⟩
    have hfin : ∀ m ∈ Finset.Icc 11 34, m ∉ ({12, 15, 20, 25, 30} : Finset ℕ) →
        ∀ j ∈ Finset.Icc 1 (m - 2), IsFurtulaOzOptimalCliqueOrder m j → 10 * j < 4 * m := by
      decide
    have hnat : 10 * k < 4 * n :=
      hfin n (Finset.mem_Icc.mpr ⟨hn, by omega⟩) hne k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) hopt
    have hreal : 10 * (k : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hnat
    linarith

/-- For all $n \ge 31$, every optimal split join $K_k + \overline{K}_{n - k}$ ($1 \le k \le n - 2$)
satisfies the strict inequality $\frac{3}{10} n < k < \frac{4}{10} n$. -/
theorem optimal_splitCliqueIndepJoin_bounds_of_thirty_one_le {n k : ℕ} (hn : 31 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (hmax : ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) :
    (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) < (4 / 10 : ℝ) * (n : ℝ) := by
  have hne : n ∉ ({12, 15, 20, 25, 30} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact optimal_splitCliqueIndepJoin_bounds_of_ne (by omega) hne hk1 hk2 hmax

/-- Exact characterization of the exceptional orders for $n \ge 11$: every maximizer over
$\{K_k + \overline{K}_{n - k} : 1 \le k \le n - 2\}$ satisfies $\frac{3}{10} n < k < \frac{4}{10} n$
if and only if $n \notin \{12, 15, 20, 25, 30\}$. -/
theorem forall_optimal_splitCliqueIndepJoin_strict_bounds_iff {n : ℕ} (hn : 11 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n - 2 →
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
          complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) →
      (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) < (4 / 10 : ℝ) * (n : ℝ)) ↔
      n ∉ ({12, 15, 20, 25, 30} : Finset ℕ) := by
  refine ⟨fun hall hmem ↦ ?_,
    fun hne k hk1 hk2 hmax ↦ optimal_splitCliqueIndepJoin_bounds_of_ne hn hne hk1 hk2 hmax⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | hmult
  · rcases corollary2_counterexample_n12 with ⟨_, hmax5, hgt5⟩
    have hlt5 := (hall 5 (by decide) (by decide) hmax5).2
    linarith
  · have hmem5 : n ∈ ({15, 20, 25, 30} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmult
    rcases corollary2_counterexample_multiples_of_five hmem5 with ⟨hk1, hk2, hopt, _, heq⟩
    have hmax := ((isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by omega)).mp hopt).2.2
    have hlt := (hall (2 * n / 5) hk1 hk2 hmax).2
    linarith

/-- Explicit refutation of the literal universal statement of Corollary 2 for all $n \ge 11$. -/
theorem not_corollary2_literal :
    ¬ (∀ n k : ℕ, 11 ≤ n → 1 ≤ k → k ≤ n - 2 →
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
        complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
          complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) →
      (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) < (4 / 10 : ℝ) * (n : ℝ)) := by
  intro hall
  have hiff := (forall_optimal_splitCliqueIndepJoin_strict_bounds_iff (n := 12) (by decide)).mp
    (fun k ↦ hall 12 k (by decide))
  exact hiff (by decide)

/-- Non-strict upper bound $\frac{3}{10} n < k \le \frac{4}{10} n$ for all $n \ge 11$ with
$n \ne 12$. -/
theorem optimal_splitCliqueIndepJoin_weak_bounds {n k : ℕ} (hn : 11 ≤ n) (hne12 : n ≠ 12)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2)
    (hmax : ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) :
    (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ (4 / 10 : ℝ) * (n : ℝ) := by
  by_cases hmem : n ∈ ({15, 20, 25, 30} : Finset ℕ)
  · refine ⟨optimal_splitCliqueIndepJoin_lower_bound hn hk1 hk2 hmax, ?_⟩
    rcases corollary2_counterexample_multiples_of_five hmem with ⟨_, _, _, hstrict, heq⟩
    have hk_eq : k = 2 * n / 5 := by
      by_contra hne
      exact not_lt_of_ge (hmax (2 * n / 5) (by simp at hmem; omega) (by simp at hmem; omega))
        (hstrict k hk1 hk2 hne)
    rw [hk_eq, heq]
  · have hnot : n ∉ ({12, 15, 20, 25, 30} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
    rcases optimal_splitCliqueIndepJoin_bounds_of_ne hn hnot hk1 hk2 hmax with ⟨hlo, hhi⟩
    exact ⟨hlo, le_of_lt hhi⟩

/-- Unconditional optimal split-join bounds $\frac{3}{10} n < k \le \frac{5}{12} n$ for all
$n \ge 11$ (including $n = 12$ and $n \in \{15, 20, 25, 30\}$). -/
theorem optimal_splitCliqueIndepJoin_unconditional_bounds {n k : ℕ} (hn : 11 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 2)
    (hmax : ∀ j : ℕ, 1 ≤ j → j ≤ n - 2 →
      complementarySecondZagrebIndex (splitCliqueIndepJoin n j) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n k)) :
    (3 / 10 : ℝ) * (n : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ (5 / 12 : ℝ) * (n : ℝ) := by
  by_cases h12 : n = 12
  · subst h12
    have hopt : IsFurtulaOzOptimalCliqueOrder 12 k :=
      (isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by decide)).mpr ⟨hk1, hk2, hmax⟩
    have h45 : ∀ j ∈ Finset.Icc 1 10, IsFurtulaOzOptimalCliqueOrder 12 j → j = 4 ∨ j = 5 := by
      decide
    rcases h45 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩) hopt with rfl | rfl <;> constructor <;> norm_num
  · rcases optimal_splitCliqueIndepJoin_weak_bounds hn h12 hk1 hk2 hmax with ⟨hlo, hhi⟩
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact ⟨hlo, by linarith⟩

/-- Every optimal clique order `k` (`IsFurtulaOzOptimalCliqueOrder n k`) for `n ≥ 5` satisfies the
ceiling inequality $k < \lceil n / 2 \rceil$ (`2 * k < n`). -/
theorem IsFurtulaOzOptimalCliqueOrder.lt_ceil_div_two {n k : ℕ} (hn : 5 ≤ n)
    (hopt : IsFurtulaOzOptimalCliqueOrder n k) :
    (k : ℤ) < ⌈(n : ℝ) / 2⌉ := by
  rw [natCast_lt_ceil_div_two_iff]
  by_cases hn11 : 11 ≤ n
  · rcases (isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by omega)).mp hopt with ⟨hk1, hk2, hmax⟩
    have hhi := (optimal_splitCliqueIndepJoin_unconditional_bounds hn11 hk1 hk2 hmax).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2 : 2 * (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2
  · have hopt' := hopt
    rw [isFurtulaOzOptimalCliqueOrder_def] at hopt'
    have hfin : ∀ m ∈ Finset.Icc 5 10, ∀ j ∈ Finset.Icc 1 (m - 1),
        IsFurtulaOzOptimalCliqueOrder m j → 2 * j < m := by decide
    exact hfin n (Finset.mem_Icc.mpr ⟨hn, by omega⟩) k
      (Finset.mem_Icc.mpr ⟨hopt'.1, hopt'.2.1⟩) hopt

/-- **Tridegreed comparison bridge (non-boundary case)**: for every $n \ge 11$ and
$1 \le s \le n - 2$ satisfying either $n \notin \{15, 20, 25, 30\}$ or $5 s \ne 2 n$, there exists
$t \in \mathbb{N}$ with $\frac{3}{10} n < t < \frac{4}{10} n$ and
$cM_2(K_s + \overline{K}_{n - s}) \le cM_2(K_t + \overline{K}_{n - t})$. -/
theorem exists_strict_three_tenths_four_tenths_splitCliqueIndepJoin_ge_of_ne {n s : ℕ}
    (hn : 11 ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2)
    (hcond : n ∉ ({15, 20, 25, 30} : Finset ℕ) ∨ 5 * s ≠ 2 * n) :
    ∃ t : ℕ, (3 / 10 : ℝ) * (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex (splitCliqueIndepJoin n s) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n t) := by
  by_cases h12 : n = 12
  · subst h12
    have hopt4 : IsFurtulaOzOptimalCliqueOrder 12 4 := by decide
    rw [isFurtulaOzOptimalCliqueOrder_def] at hopt4
    exact ⟨4, by norm_num, by norm_num, hopt4.2.2 s hs1 (by omega)⟩
  · by_cases hmem : n ∈ ({15, 20, 25, 30} : Finset ℕ)
    · have hs_ne : 5 * s ≠ 2 * n := hcond.resolve_left (not_not.mpr hmem)
      let t : ℕ := 2 * n / 5 - 1
      have hfin : ∀ m ∈ ({15, 20, 25, 30} : Finset ℕ),
          3 * m < 10 * (2 * m / 5 - 1) ∧ 10 * (2 * m / 5 - 1) < 4 * m ∧
          (∀ j ∈ Finset.Icc 1 (m - 2), 5 * j ≠ 2 * m →
            j * (m - j) * ((m - 1) ^ 2 - j ^ 2) ≤
              (2 * m / 5 - 1) * (m - (2 * m / 5 - 1)) *
                ((m - 1) ^ 2 - (2 * m / 5 - 1) ^ 2)) := by decide
      rcases hfin n hmem with ⟨hlo, hhi, hle_poly⟩
      have hlo_r : 3 * (n : ℝ) < 10 * (t : ℝ) := by exact_mod_cast hlo
      have hhi_r : 10 * (t : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hhi
      refine ⟨t, by linarith, by linarith, ?_⟩
      rw [complementarySecondZagrebIndex_le_iff_nat_le,
        complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by omega : s ≤ n),
        complementarySecondZagrebIndexNat_splitCliqueIndepJoin
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; dsimp [t]; omega)]
      exact hle_poly s (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) hs_ne
    · let t : ℕ := optimalSplitCliqueOrder n
      have hopt : IsFurtulaOzOptimalCliqueOrder n t :=
        isFurtulaOzOptimalCliqueOrder_optimalSplitCliqueOrder (by omega)
      rcases (isFurtulaOzOptimalCliqueOrder_iff_le_sub_two (by omega)).mp hopt with
        ⟨ht1, ht2, hmax⟩
      have hnot : n ∉ ({12, 15, 20, 25, 30} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; tauto
      rcases optimal_splitCliqueIndepJoin_bounds_of_ne hn hnot ht1 ht2 hmax with ⟨hlo, hhi⟩
      exact ⟨t, hlo, hhi, hmax s hs1 hs2⟩

/-- **Tridegreed comparison bridge ($s > n / 2$ strict case)**: for every $n \ge 11$ and
$s \le n - 2$ with $n / 2 < s$, there exists $t \in \mathbb{N}$ with
$\frac{3}{10} n < t < \frac{4}{10} n$ and
$cM_2(K_s + \overline{K}_{n - s}) < cM_2(K_t + \overline{K}_{n - t})$. -/
theorem exists_three_tenths_four_tenths_splitCliqueIndepJoin_gt_of_half_lt {n s : ℕ}
    (hn : 11 ≤ n) (hs_half : n / 2 < s) (hs2 : s ≤ n - 2) :
    ∃ t : ℕ, (3 / 10 : ℝ) * (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex (splitCliqueIndepJoin n s) <
        complementarySecondZagrebIndex (splitCliqueIndepJoin n t) := by
  have hs_two : n < 2 * s := by omega
  have hs1_ge : 1 ≤ s - 1 := by omega
  have hs1_ne : 5 * (s - 1) ≠ 2 * n := by omega
  obtain ⟨t, ht_lo, ht_hi, hle⟩ :=
    exists_strict_three_tenths_four_tenths_splitCliqueIndepJoin_ge_of_ne hn hs1_ge (by omega)
      (Or.inr hs1_ne)
  have hn_real : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_real : (n : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hs_two
  have hs_hi : (s : ℝ) ≤ (n : ℝ) - 2 := by
    have : (s : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ n)
    linarith
  have hlt : splitJoinPoly (s : ℝ) (n : ℝ) < splitJoinPoly ((s : ℝ) - 1) (n : ℝ) :=
    strictAntiOn_splitJoinPoly_Icc hn_real
      ⟨by linarith, by linarith⟩ ⟨by linarith, hs_hi⟩ (by linarith : (s : ℝ) - 1 < (s : ℝ))
  have hpred : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  rw [← hpred,
    ← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega),
    ← complementarySecondZagrebIndex_splitCliqueIndepJoin_eq_splitJoinPoly (by omega)] at hlt
  exact ⟨t, ht_lo, ht_hi, hlt.trans_le hle⟩

end OptimalSplitJoinBounds

/-! ### 4. Exact Verification of Tabulated Optimal Clique Orders ($5 \le n \le 149$) -/

section Table1Verification

/-- The 145 optimal clique orders $k$ for $5 \le n \le 149$ listed in the source table, grouped into
`10` rows of at most `15` entries (indexed by $(n - 5) / 15$ and $(n - 5) \bmod 15$). -/
@[nolint defsWithUnderscore]
def table1CliqueOrders : List (List ℕ) :=
  [[2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7],
   [8, 8, 8, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12, 13, 13],
   [13, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17, 18, 18, 19, 19],
   [19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 25],
   [25, 26, 26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 31],
   [31, 31, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37],
   [37, 37, 38, 38, 38, 39, 39, 40, 40, 40, 41, 41, 42, 42, 42],
   [43, 43, 44, 44, 44, 45, 45, 45, 46, 46, 47, 47, 47, 48, 48],
   [49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 54, 54],
   [54, 55, 55, 56, 56, 56, 57, 57, 58, 58]]

/-- Definitional unfolding of `table1CliqueOrders`. -/
theorem table1CliqueOrders_def :
    table1CliqueOrders =
      [[2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 7, 7],
       [8, 8, 8, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12, 13, 13],
       [13, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17, 18, 18, 19, 19],
       [19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 25],
       [25, 26, 26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 31],
       [31, 31, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37],
       [37, 37, 38, 38, 38, 39, 39, 40, 40, 40, 41, 41, 42, 42, 42],
       [43, 43, 44, 44, 44, 45, 45, 45, 46, 46, 47, 47, 47, 48, 48],
       [49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 54, 54],
       [54, 55, 55, 56, 56, 56, 57, 57, 58, 58]] := by rfl

/-- Tabulated optimal clique order $k$ for $5 \le n \le 149$ (returning `0` outside $[5, 149]$). -/
@[nolint defsWithUnderscore]
def table1CliqueOrder (n : ℕ) : ℕ :=
  if 5 ≤ n ∧ n ≤ 149 then
    (table1CliqueOrders.getD ((n - 5) / 15) []).getD ((n - 5) % 15) 0
  else 0

/-- Definitional unfolding of `table1CliqueOrder`. -/
theorem table1CliqueOrder_def (n : ℕ) :
    table1CliqueOrder n =
      if 5 ≤ n ∧ n ≤ 149 then
        (table1CliqueOrders.getD ((n - 5) / 15) []).getD ((n - 5) % 15) 0
      else 0 := by rfl

private def checkRangeAux (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi < lo then true else p lo
  | d + 1, lo, hi =>
    if hi < lo then true
    else if lo = hi then p lo
    else
      let mid := (lo + hi) / 2
      checkRangeAux p d lo mid && checkRangeAux p d (mid + 1) hi

private lemma of_checkRangeAux_eq_true {p : ℕ → Bool} :
    ∀ {d lo hi j : ℕ}, hi - lo < 2 ^ d → lo ≤ j → j ≤ hi →
      checkRangeAux p d lo hi = true → p j = true
  | 0, lo, hi, j, hspan, hlo, hhi, hchk => by
    simp only [Nat.pow_zero] at hspan
    have hj : j = lo := by omega
    subst hj
    dsimp only [checkRangeAux] at hchk
    split_ifs at hchk with hlt
    · omega
    · exact hchk
  | d + 1, lo, hi, j, hspan, hlo, hhi, hchk => by
    dsimp only [checkRangeAux] at hchk
    split_ifs at hchk with hlt heq
    · omega
    · have hj : j = lo := by omega
      exact hj ▸ hchk
    · rw [Bool.and_eq_true] at hchk
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      by_cases hj_mid : j ≤ (lo + hi) / 2
      · exact of_checkRangeAux_eq_true (by omega) hlo hj_mid hchk.1
      · exact of_checkRangeAux_eq_true (by omega) (by omega) hhi hchk.2

private def table1EntryOk (n : ℕ) : Bool :=
  let k := table1CliqueOrder n
  decide (1 ≤ k ∧ k ≤ n - 1) &&
    checkRangeAux (fun j ↦
      let pj := splitJoinNatPoly n j
      let pk := splitJoinNatPoly n k
      if j < k then decide (pj < pk)
      else if j = k then true
      else if (n = 12 ∧ j = 5) ∨ (n = 117 ∧ j = 46) then decide (pj = pk)
      else decide (pj < pk)) 8 1 (n - 1)

private lemma table1_all_ok : checkRangeAux table1EntryOk 8 5 149 = true := by decide

private lemma table1Entry_spec {n : ℕ} (hn5 : 5 ≤ n) (hn149 : n ≤ 149) :
    let k := table1CliqueOrder n
    1 ≤ k ∧ k ≤ n - 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        (j < k → splitJoinNatPoly n j < splitJoinNatPoly n k) ∧
        (k < j → ((n = 12 ∧ j = 5) ∨ (n = 117 ∧ j = 46) →
          splitJoinNatPoly n j = splitJoinNatPoly n k) ∧
          (¬ ((n = 12 ∧ j = 5) ∨ (n = 117 ∧ j = 46)) →
            splitJoinNatPoly n j < splitJoinNatPoly n k)) := by
  have hok := of_checkRangeAux_eq_true (by decide : 149 - 5 < 2 ^ 8) hn5 hn149 table1_all_ok
  dsimp only [table1EntryOk] at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨hok.1.1, hok.1.2, fun j hj1 hj2 ↦ ?_⟩
  have hj_ok := of_checkRangeAux_eq_true (d := 8) (by omega) hj1 hj2 hok.2
  split_ifs at hj_ok with h1 h2 h3
  · exact ⟨fun _ ↦ of_decide_eq_true hj_ok, fun hgt ↦ absurd hgt (by omega)⟩
  · exact ⟨fun hlt ↦ absurd hlt h1, fun hgt ↦ absurd hgt (by omega)⟩
  · exact ⟨fun hlt ↦ absurd hlt h1,
      fun _ ↦ ⟨fun _ ↦ of_decide_eq_true hj_ok, fun hnot ↦ absurd h3 hnot⟩⟩
  · exact ⟨fun hlt ↦ absurd hlt h1,
      fun _ ↦ ⟨fun htie ↦ absurd htie h3, fun _ ↦ of_decide_eq_true hj_ok⟩⟩

/-- Every tabulated entry `table1CliqueOrder n` for `5 ≤ n ≤ 149` is an optimal split-join clique
order (`IsFurtulaOzOptimalCliqueOrder n (table1CliqueOrder n)`). -/
theorem isFurtulaOzOptimalCliqueOrder_table1 {n : ℕ} (hn5 : 5 ≤ n) (hn149 : n ≤ 149) :
    IsFurtulaOzOptimalCliqueOrder n (table1CliqueOrder n) := by
  rcases table1Entry_spec hn5 hn149 with ⟨hk1, hk2, hj_spec⟩
  rw [isFurtulaOzOptimalCliqueOrder_iff_poly]
  refine ⟨hk1, hk2, fun j hj1 hj2 ↦ ?_⟩
  rcases hj_spec j hj1 hj2 with ⟨hlt_imp, hgt_imp⟩
  rcases lt_trichotomy j (table1CliqueOrder n) with hlt | rfl | hgt
  · have h := hlt_imp hlt; dsimp only [splitJoinNatPoly] at h; omega
  · exact le_refl _
  · by_cases htie : (n = 12 ∧ j = 5) ∨ (n = 117 ∧ j = 46)
    · have h := (hgt_imp hgt).1 htie; dsimp only [splitJoinNatPoly] at h; omega
    · have h := (hgt_imp hgt).2 htie; dsimp only [splitJoinNatPoly] at h; omega

/-- Exact agreement between `table1CliqueOrder` and `optimalSplitCliqueOrder` across all 145 orders
$5 \le n \le 149$. -/
theorem table1CliqueOrder_eq_optimalSplitCliqueOrder :
    ∀ n ∈ Finset.Icc 5 149, table1CliqueOrder n = optimalSplitCliqueOrder n := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn5, hn149⟩
  have hle := optimalSplitCliqueOrder_le_of_isFurtulaOzOptimalCliqueOrder (by omega)
    (isFurtulaOzOptimalCliqueOrder_table1 hn5 hn149)
  have hopt := isFurtulaOzOptimalCliqueOrder_optimalSplitCliqueOrder (n := n) (by omega)
  rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at hopt
  rcases table1Entry_spec hn5 hn149 with ⟨hk1, hk2, hj_spec⟩
  by_contra hne
  have hlt : optimalSplitCliqueOrder n < table1CliqueOrder n := by omega
  have hstrict := (hj_spec (optimalSplitCliqueOrder n) hopt.1 hopt.2.1).1 hlt
  have hge := hopt.2.2 (table1CliqueOrder n) hk1 hk2
  dsimp only [splitJoinNatPoly] at hstrict
  omega

/-- Every tabulated entry `table1CliqueOrder n` for `5 ≤ n ≤ 149` satisfies the ceiling bound
$k < \lceil n / 2 \rceil$. -/
theorem table1CliqueOrder_lt_ceil_half {n : ℕ} (hn5 : 5 ≤ n) (hn149 : n ≤ 149) :
    (table1CliqueOrder n : ℤ) < ⌈(n : ℝ) / 2⌉ :=
  (isFurtulaOzOptimalCliqueOrder_table1 hn5 hn149).lt_ceil_div_two hn5

/-- At $n = 12$, the optimal clique orders are precisely $k = 4$ and $k = 5$ (tied at
$cM_2 = 3360$). -/
theorem isFurtulaOzOptimalCliqueOrder_twelve_iff {k : ℕ} :
    IsFurtulaOzOptimalCliqueOrder 12 k ↔ k = 4 ∨ k = 5 := by
  have ht12 : table1CliqueOrder 12 = 4 := by decide
  rcases table1Entry_spec (n := 12) (by decide) (by decide) with ⟨_, _, hj_spec⟩
  refine ⟨fun hopt ↦ ?_, ?_⟩
  · rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at hopt
    by_contra hnot
    rcases hj_spec k hopt.1 hopt.2.1 with ⟨hlt_imp, hgt_imp⟩
    have hge := hopt.2.2 4 (by decide) (by decide)
    rcases lt_trichotomy k 4 with hlt | rfl | hgt
    · have h := hlt_imp (ht12.symm ▸ hlt); rw [ht12] at h; dsimp only [splitJoinNatPoly] at h; omega
    · exact hnot (Or.inl rfl)
    · have hnot' : ¬ ((12 = 12 ∧ k = 5) ∨ (12 = 117 ∧ k = 46)) := by omega
      have h := (hgt_imp (ht12.symm ▸ hgt)).2 hnot'
      rw [ht12] at h; dsimp only [splitJoinNatPoly] at h; omega
  · rintro (rfl | rfl)
    · exact ht12 ▸ isFurtulaOzOptimalCliqueOrder_table1 (by decide) (by decide)
    · exact corollary2_counterexample_n12.1

/-- At $n = 117$, the optimal clique orders are precisely $k = 45$ and $k = 46$ (tied at
$cM_2 = 37036440$). -/
theorem isFurtulaOzOptimalCliqueOrder_oneHundredSeventeen_iff {k : ℕ} :
    IsFurtulaOzOptimalCliqueOrder 117 k ↔ k = 45 ∨ k = 46 := by
  have ht117 : table1CliqueOrder 117 = 45 := by decide
  have h45_opt : IsFurtulaOzOptimalCliqueOrder 117 45 :=
    ht117 ▸ isFurtulaOzOptimalCliqueOrder_table1 (by decide) (by decide)
  rcases table1Entry_spec (n := 117) (by decide) (by decide) with ⟨_, _, hj_spec⟩
  refine ⟨fun hopt ↦ ?_, ?_⟩
  · rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at hopt
    by_contra hnot
    rcases hj_spec k hopt.1 hopt.2.1 with ⟨hlt_imp, hgt_imp⟩
    have hge := hopt.2.2 45 (by decide) (by decide)
    rcases lt_trichotomy k 45 with hlt | rfl | hgt
    · have h := hlt_imp (ht117.symm ▸ hlt)
      rw [ht117] at h; dsimp only [splitJoinNatPoly] at h; omega
    · exact hnot (Or.inl rfl)
    · have hnot' : ¬ ((117 = 12 ∧ k = 5) ∨ (117 = 117 ∧ k = 46)) := by omega
      have h := (hgt_imp (ht117.symm ▸ hgt)).2 hnot'
      rw [ht117] at h; dsimp only [splitJoinNatPoly] at h; omega
  · rintro (rfl | rfl)
    · exact h45_opt
    · rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at h45_opt ⊢
      have htie : splitJoinNatPoly 117 46 = splitJoinNatPoly 117 45 := by decide
      refine ⟨by decide, by decide, fun j hj1 hj2 ↦ ?_⟩
      have hle := h45_opt.2.2 j hj1 hj2
      dsimp only [splitJoinNatPoly] at htie
      omega

/-- For every `5 ≤ n ≤ 149` except the two tied orders `n = 12` and `n = 117`,
`table1CliqueOrder n` is the **unique** optimal clique order maximizing
$cM_2(K_k + \overline{K}_{n - k})$. -/
theorem isFurtulaOzOptimalCliqueOrder_iff_eq_table1CliqueOrder {n k : ℕ} (hn5 : 5 ≤ n)
    (hn149 : n ≤ 149) (hne12 : n ≠ 12) (hne117 : n ≠ 117) :
    IsFurtulaOzOptimalCliqueOrder n k ↔ k = table1CliqueOrder n := by
  refine ⟨fun hopt ↦ ?_, fun hk ↦ hk ▸ isFurtulaOzOptimalCliqueOrder_table1 hn5 hn149⟩
  rw [isFurtulaOzOptimalCliqueOrder_iff_poly] at hopt
  rcases table1Entry_spec hn5 hn149 with ⟨ht1, ht2, hj_spec⟩
  have hge := hopt.2.2 (table1CliqueOrder n) ht1 ht2
  rcases hj_spec k hopt.1 hopt.2.1 with ⟨hlt_imp, hgt_imp⟩
  rcases lt_trichotomy k (table1CliqueOrder n) with hlt | heq | hgt
  · have h := hlt_imp hlt; dsimp only [splitJoinNatPoly] at h; omega
  · exact heq
  · have hnot : ¬ ((n = 12 ∧ k = 5) ∨ (n = 117 ∧ k = 46)) := by omega
    have h := (hgt_imp hgt).2 hnot; dsimp only [splitJoinNatPoly] at h; omega

/-- Every connected bidegreed graph `G` of order `5 ≤ n ≤ 149` with `G.maxDegree = n - 1` satisfies
`complementarySecondZagrebIndex G ≤
complementarySecondZagrebIndex (splitCliqueIndepJoin n (table1CliqueOrder n))`, and when
`n ≠ 12 ∧ n ≠ 117` equality holds if and only if
`Nonempty (G ≃g splitCliqueIndepJoin n (table1CliqueOrder n))`. -/
theorem bidegreed_maxDegree_le_table1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn5 : 5 ≤ n) (hn149 : n ≤ 149) (hconn : G.Connected)
    (hbi : IsBidegreed G) (hcard : Fintype.card V = n) (hmax : G.maxDegree = n - 1) :
    complementarySecondZagrebIndex G ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n (table1CliqueOrder n)) ∧
      (n ≠ 12 → n ≠ 117 →
        (complementarySecondZagrebIndex G =
            complementarySecondZagrebIndex (splitCliqueIndepJoin n (table1CliqueOrder n)) ↔
          Nonempty (G ≃g splitCliqueIndepJoin n (table1CliqueOrder n)))) := by
  let k := #(maxDegreeVerts G)
  obtain ⟨⟨hk1, hk2⟩, hle⟩ :=
    complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree hconn hbi hcard hmax
      (rfl : #(maxDegreeVerts G) = k)
  rw [← complementarySecondZagrebIndex_splitCliqueIndepJoin_real (by omega : k ≤ n)] at hle
  have ht_opt := isFurtulaOzOptimalCliqueOrder_table1 hn5 hn149
  rw [isFurtulaOzOptimalCliqueOrder_def] at ht_opt
  have hkt : complementarySecondZagrebIndex (splitCliqueIndepJoin n k) ≤
      complementarySecondZagrebIndex (splitCliqueIndepJoin n (table1CliqueOrder n)) :=
    ht_opt.2.2 k hk1 (by omega)
  refine ⟨hle.trans hkt, fun hne12 hne117 ↦ ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hk_eq_val : complementarySecondZagrebIndex (splitCliqueIndepJoin n k) =
        complementarySecondZagrebIndex (splitCliqueIndepJoin n (table1CliqueOrder n)) :=
      le_antisymm hkt (heq ▸ hle)
    have hk_opt : IsFurtulaOzOptimalCliqueOrder n k :=
      (isFurtulaOzOptimalCliqueOrder_def n k).mpr
        ⟨hk1, by omega, fun j hj1 hj2 ↦ (ht_opt.2.2 j hj1 hj2).trans_eq hk_eq_val.symm⟩
    have hk_eq_t : k = table1CliqueOrder n :=
      (isFurtulaOzOptimalCliqueOrder_iff_eq_table1CliqueOrder hn5 hn149 hne12 hne117).mp hk_opt
    have hG_eq : complementarySecondZagrebIndex G =
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) := by
      rw [← complementarySecondZagrebIndex_splitCliqueIndepJoin_real (by omega : k ≤ n),
        heq, ← hk_eq_val]
    exact hk_eq_t ▸ (complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin hconn hbi
      hcard hmax rfl).mp hG_eq
  · exact iso_complementarySecondZagrebIndex_eq e

end Table1Verification

end Papers.arxiv_2501_01295
