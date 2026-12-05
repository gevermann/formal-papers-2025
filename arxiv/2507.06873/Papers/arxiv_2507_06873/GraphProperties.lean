module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_06873.CliqueIndepColoring
public import Papers.arxiv_2507_06873.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph-Theoretic Properties of Divisibility Relation Graphs

This file formalizes the structural, metric, and extremal properties of divisibility relation
graphs $D_n$ (`divisibilityGraph n`) under standard Lean axioms, re-exporting Section 2.4 from
`Papers.arxiv_2507_06873.CliqueIndepColoring`.

Starting from the isomorphism between $D_n$, products of finite chains
$\prod_{i} \{0, \ldots, a_i\}$, and integer exponent boxes `exponentBox a`, we establish:

1. **Vertex count, degree formula, and edge count**: exact formulas for $|V(D_n)|$, vertex degrees
   $f(\mathbf{x}) = \prod_i (a_i + 1 - x_i) + \prod_i (x_i + 1) - 2$ (`boxDegreeFormula`), and both
   the rational edge formula $v \bigl(\prod_i (a_i + 2) / 2^d - 1\bigr)$ and the natural-number
   binomial edge formula $\prod_i \binom{a_i + 2}{2} - v$.
2. **Minimal-degree vertices and extremal coordinates**: close vectors (`AreClose`), close chains
   (`IsCloseChain`), coordinatewise extremality (`IsExtremalCoord`, `IsExtremal`), directional
   differences $\Delta_i(\mathbf{x})$ (`degreeDelta`), coordinate lines (`coordChain`), the
   stability condition $\Delta_i(\mathbf{x}) = 0$ at non-extremal coordinates of minimal-degree
   vertices, constant-degree chains to extremal minimal-degree vertices, and the extremal
   minimization criterion.
3. **Connectedness, graph distance, induced proper-divisor subgraphs, and bipartiteness**:
   connectedness of $D_n$ for $n > 0$, the $\{0, 1, 2\}$ distance formula on $D_n$, characterization
   of preconnectedness and connectedness of $D_n \setminus \{1, n\}$ (`properDivisorsGraph n`), and
   characterization of bipartite divisibility relation graphs together with the boundary case
   $n = 1$.

## Main declarations

* `Papers.arxiv_2507_06873.card_divisors_eq_prod_succ`,
  `Papers.arxiv_2507_06873.card_divisors_eq_prod_factorizationType`,
  `Papers.arxiv_2507_06873.boxDegreeFormula`,
  `Papers.arxiv_2507_06873.degree_comparabilityGraph_exponentBox`,
  `Papers.arxiv_2507_06873.card_edgeFinset_divisibilityGraph_rat`,
  `Papers.arxiv_2507_06873.card_edgeFinset_divisibilityGraph_nat`: vertex count, degree, and edge
  count formulas.
* `Papers.arxiv_2507_06873.AreClose`, `Papers.arxiv_2507_06873.IsCloseChain`,
  `Papers.arxiv_2507_06873.IsExtremalCoord`, `Papers.arxiv_2507_06873.IsExtremal`,
  `Papers.arxiv_2507_06873.degreeDelta`, `Papers.arxiv_2507_06873.coordChain`,
  `Papers.arxiv_2507_06873.IsMinDegreeBox`,
  `Papers.arxiv_2507_06873.degreeDelta_eq_zero_of_isMinDegreeBox`,
  `Papers.arxiv_2507_06873.exists_isCloseChain_to_isExtremal_of_isMinDegreeBox`,
  `Papers.arxiv_2507_06873.exists_isExtremal_isMinDegreeBox`,
  `Papers.arxiv_2507_06873.isMinDegreeBox_iff_of_isExtremal`: minimal-degree vertex theory.
* `Papers.arxiv_2507_06873.connected_divisibilityGraph`,
  `Papers.arxiv_2507_06873.dist_divisibilityGraph_of_ne`,
  `Papers.arxiv_2507_06873.dist_divisibilityGraph`,
  `Papers.arxiv_2507_06873.preconnected_properDivisorsGraph_iff`,
  `Papers.arxiv_2507_06873.connected_properDivisorsGraph_iff`,
  `Papers.arxiv_2507_06873.isBipartite_divisibilityGraph_one_counterexample`,
  `Papers.arxiv_2507_06873.isBipartite_divisibilityGraph_iff`,
  `Papers.arxiv_2507_06873.isBipartite_divisibilityGraph_iff_prime_of_two_le`: connectedness,
  distance, proper-divisor subgraphs, and bipartiteness.

## Source correspondence

* Section 2.2, Proposition 2.6, Remark 2.9 (`arxiv_version.tex`, lines 426–471, 493–495):
  `card_divisors_eq_prod_succ`, `card_divisors_eq_prod_factorizationType`, `boxDegreeFormula`,
  `degree_comparabilityGraph_chainProd`, `degree_comparabilityGraph_exponentBox`,
  `degree_divisibilityGraph_eq_boxDegreeFormula`, `card_edgeFinset_divisibilityGraph_rat`,
  `card_edgeFinset_divisibilityGraph_nat`.
* Section 2.2.1, Definitions 2.7–2.8, Remark 2.9, Propositions 2.10–2.11 (`arxiv_version.tex`,
  lines 474–547): `AreClose`, `IsCloseChain`, `IsExtremalCoord`, `IsExtremal`, `degreeDelta`,
  `boxDegreeFormula_add_single_sub`, `degreeDelta_update_self`, `coordChain`, `IsMinDegreeBox`,
  `degreeDelta_eq_zero_of_isMinDegreeBox`, `exists_isCloseChain_to_isExtremal_of_isMinDegreeBox`,
  `exists_isExtremal_isMinDegreeBox`, `isMinDegreeBox_iff_of_isExtremal`.
* Section 2.3, Propositions 2.12–2.14 (`arxiv_version.tex`, lines 549–580):
  `connected_divisibilityGraph`, `dist_divisibilityGraph_of_ne`, `dist_divisibilityGraph`,
  `preconnected_properDivisorsGraph_iff`, `connected_properDivisorsGraph_iff`,
  `isBipartite_divisibilityGraph_one_counterexample`, `isBipartite_divisibilityGraph_iff`,
  `isBipartite_divisibilityGraph_iff_prime_of_two_le`.

## Formalization notes

* Proposition 2.14 (`arxiv_version.tex`, lines 574–579): At $n = 1$, $D_1$ is the edgeless graph on
  a single vertex and is therefore $2$-colorable (`IsBipartite`), whereas $1$ is not prime and
  $F(1) = [] \neq [1]$ (`isBipartite_divisibilityGraph_one_counterexample`). The equivalence between
  bipartiteness of $D_n$ and primality of $n$ (equivalently $F(n) = [1]$) holds for all $n \ge 2$
  (`isBipartite_divisibilityGraph_iff_prime_of_two_le`), and for all $n > 0$, $D_n$ is bipartite if
  and only if $n = 1$ or $n$ is prime (`isBipartite_divisibilityGraph_iff`).
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Papers.arxiv_2507_06873

/-! ### 1. Section 2.2: vertex count, degree formula, and edge count -/

section DegreesAndEdges

private theorem prod_fin_get_map {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (∏ i : Fin l.length, f (l.get i)) = (l.map f).prod := by
  rw [← List.prod_ofFn]
  exact congr_arg List.prod (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)

private theorem degree_iso_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  classical
  have hsub : H.neighborSet (e v) ⊆ Set.range e.toEmbedding := fun w _ ↦ ⟨e.symm w, by simp⟩
  exact SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := e.toEmbedding) hsub

private theorem card_edgeFinset_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = ∑ w : W, H.degree w :=
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦ (degree_iso_apply e v).symm
  omega

/-- For any factorization $n = \prod_i p_i^{a_i}$ into powers of distinct primes $p_i$, the number
of divisors of `n` is $\prod_i (a_i + 1)$. -/
theorem card_divisors_eq_prod_succ {d : ℕ} {p a : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    Fintype.card n.divisors = ∏ i, (a i + 1) := by
  rw [Fintype.card_congr (divisibilityGraphIsoChainProd hp hinj hn).toEquiv, Fintype.card_pi]
  simp

/-- For any positive integer `n`, the number of vertices of $D_n$ equals
$\prod_{a \in F(n)} (a + 1)$. -/
theorem card_divisors_eq_prod_factorizationType {n : ℕ} (hn : 0 < n) :
    Fintype.card n.divisors = ((factorizationType n).map (· + 1)).prod := by
  rw [Fintype.card_congr (divisibilityGraphIsoCanonicalChainProd hn).toEquiv, Fintype.card_pi]
  simpa only [Fintype.card_fin] using prod_fin_get_map (factorizationType n) (· + 1)

/-- Algebraic degree polynomial
$f(\mathbf{x}) = \prod_{i} (a_i + 1 - x_i) + \prod_{i} (x_i + 1) - 2$ for a vector
$\mathbf{x} \in \mathbb{Z}^d$ relative to box bounds $a : \mathrm{Fin}\, d \to \mathbb{N}$. -/
@[expose] def boxDegreeFormula {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) : ℤ :=
  (∏ i, ((a i : ℤ) + 1 - x i)) + (∏ i, (x i + 1)) - 2

/-- Explicit definition of `boxDegreeFormula`. -/
theorem boxDegreeFormula_def {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) :
    boxDegreeFormula a x = (∏ i, ((a i : ℤ) + 1 - x i)) + (∏ i, (x i + 1)) - 2 := rfl

private theorem card_filter_le_chainProd {d : ℕ} (a : Fin d → ℕ)
    (β : (i : Fin d) → Fin (a i + 1)) :
    #(Finset.univ.filter fun γ : (i : Fin d) → Fin (a i + 1) ↦ γ ≤ β) =
      ∏ i, ((β i : ℕ) + 1) := by
  let S := Finset.univ.filter fun γ : (i : Fin d) → Fin (a i + 1) ↦ γ ≤ β
  have hbij : S ≃ ((i : Fin d) → Fin ((β i : ℕ) + 1)) :=
    { toFun := fun γ i ↦ ⟨(γ.1 i : ℕ), Nat.lt_succ_of_le ((Finset.mem_filter.mp γ.2).2 i)⟩
      invFun := fun δ ↦ ⟨fun i ↦ ⟨(δ i : ℕ),
          lt_of_le_of_lt (Nat.le_of_lt_succ (δ i).isLt) (β i).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ Fin.le_def.mpr (Nat.le_of_lt_succ (δ i).isLt)⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_pi]
  simp

private theorem card_filter_ge_chainProd {d : ℕ} (a : Fin d → ℕ)
    (β : (i : Fin d) → Fin (a i + 1)) :
    #(Finset.univ.filter fun γ : (i : Fin d) → Fin (a i + 1) ↦ β ≤ γ) =
      ∏ i, (a i + 1 - (β i : ℕ)) := by
  let U := Finset.univ.filter fun γ : (i : Fin d) → Fin (a i + 1) ↦ β ≤ γ
  have hbij : U ≃ ((i : Fin d) → Fin (a i + 1 - (β i : ℕ))) :=
    { toFun := fun γ i ↦ ⟨(γ.1 i : ℕ) - (β i : ℕ), by
        have hle : (β i : ℕ) ≤ (γ.1 i : ℕ) := (Finset.mem_filter.mp γ.2).2 i
        have := (γ.1 i).isLt; omega⟩
      invFun := fun δ ↦ ⟨fun i ↦ ⟨(β i : ℕ) + (δ i : ℕ), by
          have := (δ i).isLt; have := (β i).isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Fin.le_def.mpr (Nat.le_add_right _ _)⟩⟩
      left_inv := fun γ ↦ by
        ext i; have hle : (β i : ℕ) ≤ (γ.1 i : ℕ) := (Finset.mem_filter.mp γ.2).2 i
        dsimp only; omega
      right_inv := fun _ ↦ by ext; dsimp only; omega }
  rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_pi]
  simp

/-- Exact natural-number vertex degree formula in the comparability graph of the chain product
`(i : Fin d) → Fin (a i + 1)`. -/
theorem degree_comparabilityGraph_chainProd {d : ℕ} (a : Fin d → ℕ)
    [DecidableRel (Order.comparabilityGraph ((i : Fin d) → Fin (a i + 1))).Adj]
    (β : (i : Fin d) → Fin (a i + 1)) :
    (Order.comparabilityGraph ((i : Fin d) → Fin (a i + 1))).degree β =
      (∏ i, (a i + 1 - (β i : ℕ))) + (∏ i, ((β i : ℕ) + 1)) - 2 := by
  classical
  let P := (i : Fin d) → Fin (a i + 1)
  let U : Finset P := Finset.univ.filter fun γ : P ↦ β ≤ γ
  let L : Finset P := Finset.univ.filter fun γ : P ↦ γ ≤ β
  have hnbhd : (Order.comparabilityGraph P).neighborFinset β = U.erase β ∪ L.erase β := by
    ext γ
    simp only [SimpleGraph.mem_neighborFinset, comparabilityGraph_adj_iff_le, Finset.mem_union,
      Finset.mem_erase, U, L, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (U.erase β) (L.erase β) := Finset.disjoint_left.mpr fun _ hU hL ↦ by
    rw [Finset.mem_erase, Finset.mem_filter] at hU hL
    exact hU.1 (le_antisymm hL.2.2 hU.2.2)
  have hβU : β ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hβL : β ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hcardU : #U = ∏ i, (a i + 1 - (β i : ℕ)) := card_filter_ge_chainProd a β
  have hcardL : #L = ∏ i, ((β i : ℕ) + 1) := card_filter_le_chainProd a β
  have hposU : 1 ≤ #U := Finset.card_pos.mpr ⟨β, hβU⟩
  have hposL : 1 ≤ #L := Finset.card_pos.mpr ⟨β, hβL⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hβU, Finset.card_erase_of_mem hβL]
  omega

/-- Exact natural-number vertex degree formula in `Order.comparabilityGraph (exponentBox a)`. -/
theorem degree_comparabilityGraph_exponentBox_nat {d : ℕ} (a : Fin d → ℕ) (x : exponentBox a) :
    (Order.comparabilityGraph (exponentBox a)).degree x =
      (∏ i, (a i + 1 - (x.1 i).toNat)) + (∏ i, ((x.1 i).toNat + 1)) - 2 := by
  let _ : DecidableRel (Order.comparabilityGraph ((i : Fin d) → Fin (a i + 1))).Adj :=
    Classical.decRel _
  let e := comparabilityGraphIsoOfOrderIso (exponentBoxOrderIsoChainProd a)
  rw [← degree_iso_apply e x, degree_comparabilityGraph_chainProd a (e x)]
  rfl

/-- Exact integer degree formula on `Order.comparabilityGraph (exponentBox a)`: the degree of
`x : exponentBox a` equals `boxDegreeFormula a x.1`. -/
theorem degree_comparabilityGraph_exponentBox {d : ℕ} (a : Fin d → ℕ) (x : exponentBox a) :
    ((Order.comparabilityGraph (exponentBox a)).degree x : ℤ) = boxDegreeFormula a x.1 := by
  rw [degree_comparabilityGraph_exponentBox_nat, boxDegreeFormula_def]
  have h1 : 1 ≤ ∏ i : Fin d, (a i + 1 - (x.1 i).toNat) :=
    Finset.one_le_prod fun i _ ↦ by have := x.2 i; omega
  have h2 : 1 ≤ ∏ i : Fin d, ((x.1 i).toNat + 1) :=
    Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
  have hcast1 : ((∏ i : Fin d, (a i + 1 - (x.1 i).toNat) : ℕ) : ℤ) =
      ∏ i : Fin d, ((a i : ℤ) + 1 - x.1 i) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by have := x.2 i; omega
  have hcast2 : ((∏ i : Fin d, ((x.1 i).toNat + 1) : ℕ) : ℤ) = ∏ i : Fin d, (x.1 i + 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by have := x.2 i; omega
  omega

/-- Vertex degree in `divisibilityGraph n` transported via `divisibilityGraphIsoExponentBox` to
`boxDegreeFormula`. -/
theorem degree_divisibilityGraph_eq_boxDegreeFormula {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (m : n.divisors) :
    ((divisibilityGraph n).degree m : ℤ) =
      boxDegreeFormula a (divisibilityGraphIsoExponentBox hp hinj hn m).1 := by
  rw [← degree_iso_apply (divisibilityGraphIsoExponentBox hp hinj hn) m]
  exact degree_comparabilityGraph_exponentBox a _

/-- Vertex degree in `divisibilityGraph n` transported via `divisibilityGraphIsoChainProd` to the
chain-product formula. -/
theorem degree_divisibilityGraph_eq_chainProd {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i)
    (m : n.divisors) :
    (divisibilityGraph n).degree m =
      (∏ i, (a i + 1 - ((divisibilityGraphIsoChainProd hp hinj hn m i : Fin (a i + 1)) : ℕ))) +
        (∏ i, (((divisibilityGraphIsoChainProd hp hinj hn m i : Fin (a i + 1)) : ℕ) + 1)) - 2 := by
  let _ : DecidableRel (Order.comparabilityGraph ((i : Fin d) → Fin (a i + 1))).Adj :=
    Classical.decRel _
  rw [← degree_iso_apply (divisibilityGraphIsoChainProd hp hinj hn) m]
  exact degree_comparabilityGraph_chainProd a _

private theorem sum_fin_succ_eq_choose_two (m : ℕ) :
    (∑ k : Fin (m + 1), ((k : ℕ) + 1)) = (m + 2).choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ (m + 2) 1,
      Nat.choose_one_right]
    ring

private theorem sum_fin_rev_eq_choose_two (m : ℕ) :
    (∑ k : Fin (m + 1), (m + 1 - (k : ℕ))) = (m + 2).choose 2 := by
  have hrev : (∑ k : Fin (m + 1), (m + 1 - (k : ℕ))) = ∑ k : Fin (m + 1), ((k : ℕ) + 1) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; have := k.isLt; omega
  rw [hrev, sum_fin_succ_eq_choose_two]

private theorem two_mul_choose_two_add_two (m : ℕ) :
    2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ (m + 2) 1,
      Nat.choose_one_right, Nat.left_distrib, ih]
    ring

private theorem card_edgeFinset_add_card_divisors_eq_prod_choose {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    (divisibilityGraph n).edgeFinset.card + Fintype.card n.divisors =
      ∏ i, (a i + 2).choose 2 := by
  let P := (i : Fin d) → Fin (a i + 1)
  let _ : DecidableRel (Order.comparabilityGraph P).Adj := Classical.decRel _
  have hedge : (divisibilityGraph n).edgeFinset.card =
      (Order.comparabilityGraph P).edgeFinset.card :=
    card_edgeFinset_iso (divisibilityGraphIsoChainProd hp hinj hn)
  have hhand := (Order.comparabilityGraph P).sum_degrees_eq_twice_card_edges
  have hdeg_add : ∀ β : P, (Order.comparabilityGraph P).degree β + 2 =
      (∏ i, (a i + 1 - (β i : ℕ))) + (∏ i, ((β i : ℕ) + 1)) := fun β ↦ by
    rw [degree_comparabilityGraph_chainProd a β]
    have h1 : 1 ≤ ∏ i : Fin d, (a i + 1 - (β i : ℕ)) :=
      Finset.one_le_prod fun i _ ↦ by have := (β i).isLt; omega
    have h2 : 1 ≤ ∏ i : Fin d, ((β i : ℕ) + 1) :=
      Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
    omega
  have hsum_lhs : (∑ β : P, ((Order.comparabilityGraph P).degree β + 2)) =
      2 * (Order.comparabilityGraph P).edgeFinset.card + 2 * Fintype.card P := by
    rw [Finset.sum_add_distrib, hhand, Finset.sum_const, Finset.card_univ]; ring
  have hsum_rhs1 : (∑ β : P, ∏ i : Fin d, (a i + 1 - (β i : ℕ))) = ∏ i, (a i + 2).choose 2 :=
    (Fintype.prod_sum fun i (k : Fin (a i + 1)) ↦ a i + 1 - (k : ℕ)).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ sum_fin_rev_eq_choose_two (a i))
  have hsum_rhs2 : (∑ β : P, ∏ i : Fin d, ((β i : ℕ) + 1)) = ∏ i, (a i + 2).choose 2 :=
    (Fintype.prod_sum fun i (k : Fin (a i + 1)) ↦ (k : ℕ) + 1).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ sum_fin_succ_eq_choose_two (a i))
  have hsum_eq : (∑ β : P, ((Order.comparabilityGraph P).degree β + 2)) =
      2 * ∏ i, (a i + 2).choose 2 := by
    simp_rw [hdeg_add, Finset.sum_add_distrib, hsum_rhs1, hsum_rhs2]; ring
  have hcardP : Fintype.card n.divisors = Fintype.card P :=
    Fintype.card_congr (divisibilityGraphIsoChainProd hp hinj hn).toEquiv
  rw [hedge, hcardP]; omega

private abbrev canonicalPrimeGet (n : ℕ) (i : Fin (factorizationType n).length) : ℕ :=
  (canonicalPrimeFactors n).get (i.cast (by rw [factorizationType_def, List.length_map]))

private theorem prime_canonicalPrimeGet (n : ℕ) (i : Fin (factorizationType n).length) :
    (canonicalPrimeGet n i).Prime :=
  prime_of_mem_canonicalPrimeFactors (n := n) (List.get_mem _ _)

private theorem injective_canonicalPrimeGet (n : ℕ) :
    Function.Injective (canonicalPrimeGet n) := fun _ _ hij ↦ by
  apply Fin.ext
  simpa using congr_arg Fin.val
    (List.nodup_iff_injective_get.mp (nodup_canonicalPrimeFactors n) hij)

/-- Exact natural-number binomial formula for the number of edges in $D_n$: for
$n = \prod_i p_i^{a_i}$ with distinct primes $p_i$,
$|E(D_n)| = \prod_i \binom{a_i + 2}{2} - |V(D_n)|$. -/
theorem card_edgeFinset_divisibilityGraph_nat {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    (divisibilityGraph n).edgeFinset.card =
      (∏ i, (a i + 2).choose 2) - Fintype.card n.divisors := by
  have h := card_edgeFinset_add_card_divisors_eq_prod_choose hp hinj hn; omega

/-- Binomial edge-count formula for $D_n$ ($n > 0$) in terms of `factorizationType n`. -/
theorem card_edgeFinset_divisibilityGraph_nat_factorizationType {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).edgeFinset.card =
      ((factorizationType n).map fun k ↦ (k + 2).choose 2).prod - Fintype.card n.divisors := by
  have h := card_edgeFinset_divisibilityGraph_nat (prime_canonicalPrimeGet n)
    (injective_canonicalPrimeGet n) (prod_canonicalPrimeFactors_fin hn)
  rwa [prod_fin_get_map (factorizationType n) fun k ↦ (k + 2).choose 2] at h

/-- Exact rational formula for the number of edges in $D_n$: for $n = \prod_i p_i^{a_i}$ with
distinct primes $p_i$, $|E(D_n)| = |V(D_n)| \bigl(\prod_i (a_i + 2) / 2^d - 1\bigr)$. -/
theorem card_edgeFinset_divisibilityGraph_rat {d : ℕ} {p a : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {n : ℕ} (hn : n = ∏ i, p i ^ a i) :
    ((divisibilityGraph n).edgeFinset.card : ℚ) =
      (Fintype.card n.divisors : ℚ) * (((∏ i, ((a i : ℚ) + 2)) / 2 ^ d) - 1) := by
  have hcast : ((divisibilityGraph n).edgeFinset.card : ℚ) + (Fintype.card n.divisors : ℚ) =
      ∏ i : Fin d, (((a i + 2).choose 2 : ℕ) : ℚ) := by
    exact_mod_cast card_edgeFinset_add_card_divisors_eq_prod_choose hp hinj hn
  have hchoose_rat : ∀ i : Fin d,
      (((a i + 2).choose 2 : ℕ) : ℚ) = ((a i : ℚ) + 1) * ((a i : ℚ) + 2) / 2 := fun i ↦ by
    have h2 : (2 : ℚ) * (((a i + 2).choose 2 : ℕ) : ℚ) = ((a i : ℚ) + 1) * ((a i : ℚ) + 2) := by
      exact_mod_cast two_mul_choose_two_add_two (a i)
    linarith
  have hprod_rat : (∏ i : Fin d, (((a i + 2).choose 2 : ℕ) : ℚ)) =
      (Fintype.card n.divisors : ℚ) * ((∏ i : Fin d, ((a i : ℚ) + 2)) / 2 ^ d) := by
    simp_rw [hchoose_rat, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hpow : (∏ _i : Fin d, (2 : ℚ)) = 2 ^ d := by simp
    have hv : (∏ i : Fin d, ((a i : ℚ) + 1)) = (Fintype.card n.divisors : ℚ) := by
      rw [card_divisors_eq_prod_succ hp hinj hn, Nat.cast_prod]; simp
    rw [hpow, hv, mul_div_assoc]
  linarith

/-- Rational edge-count formula for $D_n$ ($n > 0$) in terms of `factorizationType n`. -/
theorem card_edgeFinset_divisibilityGraph_rat_factorizationType {n : ℕ} (hn : 0 < n) :
    ((divisibilityGraph n).edgeFinset.card : ℚ) =
      (Fintype.card n.divisors : ℚ) *
        (((((factorizationType n).map fun k : ℕ ↦ ((k : ℚ) + 2)).prod) /
          2 ^ (factorizationType n).length) - 1) := by
  have h := card_edgeFinset_divisibilityGraph_rat (prime_canonicalPrimeGet n)
    (injective_canonicalPrimeGet n) (prod_canonicalPrimeFactors_fin hn)
  rwa [prod_fin_get_map (factorizationType n) fun k : ℕ ↦ ((k : ℚ) + 2)] at h

end DegreesAndEdges

/-! ### 2. Section 2.2.1: minimal-degree vertices, directional differences, and extremal chains -/

section MinDegreeVertices

/-- Two integer lattice vectors `x, y : Fin d → ℤ` are close if `y = x ± e_i` for some coordinate
`i : Fin d`. -/
@[expose] def AreClose {d : ℕ} (x y : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1

/-- Explicit definition of `AreClose`. -/
theorem areClose_def {d : ℕ} (x y : Fin d → ℤ) :
    AreClose x y = (∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1) := rfl

/-- Logical characterization of `AreClose`. -/
@[simp, grind =]
theorem areClose_iff {d : ℕ} {x y : Fin d → ℤ} :
    AreClose x y ↔ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := Iff.rfl

/-- Closeness on `Fin d → ℤ` is symmetric. -/
@[symm]
theorem AreClose.symm {d : ℕ} {x y : Fin d → ℤ} (h : AreClose x y) : AreClose y x := by
  rcases h with ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr (by abel)⟩
  · exact ⟨i, Or.inl (by abel)⟩

/-- A list of vectors in `Fin d → ℤ` is a close chain if consecutive entries satisfy `AreClose`. -/
@[expose] def IsCloseChain {d : ℕ} (c : List (Fin d → ℤ)) : Prop := c.IsChain AreClose

/-- Explicit definition of `IsCloseChain`. -/
theorem isCloseChain_def {d : ℕ} (c : List (Fin d → ℤ)) :
    IsCloseChain c = c.IsChain AreClose := rfl

/-- Logical characterization of `IsCloseChain`. -/
@[simp, grind =] theorem isCloseChain_iff {d : ℕ} {c : List (Fin d → ℤ)} :
    IsCloseChain c ↔ c.IsChain AreClose := Iff.rfl

/-- Concatenation of two close chains whose boundary vertices are close. -/
theorem IsCloseChain.append {d : ℕ} {c₁ c₂ : List (Fin d → ℤ)} (hc₁ : IsCloseChain c₁)
    (hc₂ : IsCloseChain c₂) (hlink : ∀ x ∈ c₁.getLast?, ∀ y ∈ c₂.head?, AreClose x y) :
    IsCloseChain (c₁ ++ c₂) := List.IsChain.append hc₁ hc₂ hlink

/-- Concatenation of a close chain `c₁` ending at `z` with the tail of a close chain `z :: t`
starting at `z`. -/
theorem IsCloseChain.append_tail {d : ℕ} {c₁ t : List (Fin d → ℤ)} {z : Fin d → ℤ}
    (hc₁ : IsCloseChain c₁) (hc₂ : IsCloseChain (z :: t)) (hlast : c₁.getLast? = some z) :
    IsCloseChain (c₁ ++ t) := by
  cases t with
  | nil => simpa using hc₁
  | cons w t' =>
    rw [isCloseChain_iff, List.isChain_cons_cons] at hc₂
    refine hc₁.append hc₂.2 fun x hx y hy ↦ ?_
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy; exact hc₂.1

/-- A vector `x : Fin d → ℤ` is extremal in coordinate `i` with respect to bounds `a` if
`x i = 0` or `x i = a i`. -/
@[expose] def IsExtremalCoord {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) : Prop :=
  x i = 0 ∨ x i = (a i : ℤ)

/-- Explicit definition of `IsExtremalCoord`. -/
theorem isExtremalCoord_def {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    IsExtremalCoord a x i = (x i = 0 ∨ x i = (a i : ℤ)) := rfl

/-- Logical characterization of `IsExtremalCoord`. -/
@[simp, grind =] theorem isExtremalCoord_iff {d : ℕ} {a : Fin d → ℕ} {x : Fin d → ℤ} {i : Fin d} :
    IsExtremalCoord a x i ↔ x i = 0 ∨ x i = (a i : ℤ) := Iff.rfl

/-- Scoped decidability of `IsExtremalCoord a x i`. -/
scoped instance instDecidableIsExtremalCoord {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    Decidable (IsExtremalCoord a x i) :=
  decidable_of_iff' (x i = 0 ∨ x i = (a i : ℤ)) isExtremalCoord_iff

/-- A vector `x : Fin d → ℤ` is extremal with respect to bounds `a` if it is extremal in every
coordinate `i : Fin d`. -/
@[expose] def IsExtremal {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ i, IsExtremalCoord a x i

/-- Explicit definition of `IsExtremal`. -/
theorem isExtremal_def {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) :
    IsExtremal a x = ∀ i, IsExtremalCoord a x i := rfl

/-- Logical characterization of `IsExtremal`. -/
@[simp, grind =] theorem isExtremal_iff {d : ℕ} {a : Fin d → ℕ} {x : Fin d → ℤ} :
    IsExtremal a x ↔ ∀ i, IsExtremalCoord a x i := Iff.rfl

/-- Directional degree difference
$\Delta_i(\mathbf{x}) = \prod_{j \neq i} (x_j + 1) - \prod_{j \neq i} (a_j + 1 - x_j)$. -/
@[expose] def degreeDelta {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (x : Fin d → ℤ) : ℤ :=
  (∏ j ∈ Finset.univ.erase i, (x j + 1)) - (∏ j ∈ Finset.univ.erase i, ((a j : ℤ) + 1 - x j))

/-- Explicit definition of `degreeDelta`. -/
theorem degreeDelta_def {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (x : Fin d → ℤ) :
    degreeDelta a i x = (∏ j ∈ Finset.univ.erase i, (x j + 1)) -
      (∏ j ∈ Finset.univ.erase i, ((a j : ℤ) + 1 - x j)) := rfl

/-- Independence of $\Delta_i(\mathbf{x})$ from the $i$-th coordinate $x_i$. -/
@[simp] theorem degreeDelta_update_self {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (x : Fin d → ℤ)
    (v : ℤ) : degreeDelta a i (Function.update x i v) = degreeDelta a i x := by
  rw [degreeDelta_def, degreeDelta_def]
  congr 1 <;> refine Finset.prod_congr rfl fun j hj ↦ ?_ <;>
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Affine linearity of `boxDegreeFormula` along coordinate `i`: updating `x i` to `k` shifts the
degree formula from its value at `0` by `k * degreeDelta a i x`. -/
theorem boxDegreeFormula_update {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (x : Fin d → ℤ) (k : ℤ) :
    boxDegreeFormula a (Function.update x i k) =
      boxDegreeFormula a (Function.update x i 0) + k * degreeDelta a i x := by
  rw [boxDegreeFormula_def, boxDegreeFormula_def, degreeDelta_def]
  have hp1 : ∀ v : ℤ, (∏ j : Fin d, ((a j : ℤ) + 1 - Function.update x i v j)) =
      ((a i : ℤ) + 1 - v) * ∏ j ∈ Finset.univ.erase i, ((a j : ℤ) + 1 - x j) := fun v ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congr_arg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hp2 : ∀ v : ℤ, (∏ j : Fin d, (Function.update x i v j + 1)) =
      (v + 1) * ∏ j ∈ Finset.univ.erase i, (x j + 1) := fun v ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    exact congr_arg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [hp1 k, hp2 k, hp1 0, hp2 0]; ring

private theorem boxDegreeFormula_self_eq_update_zero {d : ℕ} (a : Fin d → ℕ) (i : Fin d)
    (x : Fin d → ℤ) :
    boxDegreeFormula a x =
      boxDegreeFormula a (Function.update x i 0) + x i * degreeDelta a i x := by
  simpa only [Function.update_eq_self] using boxDegreeFormula_update a i x (x i)

/-- Forward first difference of `boxDegreeFormula` in coordinate `i` equals `degreeDelta a i x`. -/
theorem boxDegreeFormula_add_single_sub {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (x : Fin d → ℤ) :
    boxDegreeFormula a (x + Pi.single i 1) - boxDegreeFormula a x = degreeDelta a i x := by
  have hadd : x + Pi.single i 1 = Function.update x i (x i + 1) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;>
      simp [Pi.single_eq_of_ne, Function.update_of_ne, *]
  rw [hadd, boxDegreeFormula_update a i x (x i + 1), boxDegreeFormula_self_eq_update_zero a i x]
  ring

/-- The full coordinate line segment in `exponentBox a` passing through `x` along coordinate `i`,
from `Function.update x i 0` to `Function.update x i (a i)`. -/
@[expose] def coordChain {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) : List (Fin d → ℤ) :=
  (List.range (a i + 1)).map fun k : ℕ ↦ Function.update x i (k : ℤ)

/-- Explicit definition of `coordChain`. -/
theorem coordChain_def {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    coordChain a x i = (List.range (a i + 1)).map fun k : ℕ ↦ Function.update x i (k : ℤ) := rfl

/-- Length of `coordChain a x i`. -/
@[simp] theorem length_coordChain {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (coordChain a x i).length = a i + 1 := by simp [coordChain]

private theorem isChain_range_succ (n : ℕ) : (List.range n).IsChain (fun a b ↦ b = a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    cases n with
    | zero => simp
    | succ m =>
      refine ih.append (List.isChain_singleton _) fun x hx y hy ↦ ?_
      rw [List.range_succ, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      omega

/-- Every coordinate line `coordChain a x i` is a close chain. -/
theorem isCloseChain_coordChain {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    IsCloseChain (coordChain a x i) := by
  rw [isCloseChain_iff, coordChain_def, List.isChain_map]
  refine (isChain_range_succ (a i + 1)).imp fun k m hkm ↦ ?_
  subst hkm; refine ⟨i, Or.inl ?_⟩
  ext j; rcases eq_or_ne j i with rfl | hji <;>
    simp [Nat.cast_add, Pi.single_eq_of_ne, Function.update_of_ne, *]

/-- Every point of `coordChain a x i` lies in `exponentBox a` whenever `x ∈ exponentBox a`. -/
theorem mem_exponentBox_of_mem_coordChain {d : ℕ} {a : Fin d → ℕ} {x y : Fin d → ℤ} {i : Fin d}
    (hx : x ∈ exponentBox a) (hy : y ∈ coordChain a x i) : y ∈ exponentBox a := by
  rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  rw [mem_exponentBox] at hx ⊢
  intro j; rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self]; omega
  · rw [Function.update_of_ne hji]; exact hx j

/-- Any `x ∈ exponentBox a` belongs to `coordChain a x i`. -/
theorem self_mem_coordChain {d : ℕ} {a : Fin d → ℕ} {x : Fin d → ℤ} (hx : x ∈ exponentBox a)
    (i : Fin d) : x ∈ coordChain a x i := by
  rw [coordChain_def, List.mem_map]
  have hxi := (mem_exponentBox.mp hx) i
  exact ⟨(x i).toNat, List.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg hxi.1, Function.update_eq_self]⟩

/-- The first vertex of `coordChain a x i` is `Function.update x i 0`. -/
@[simp] theorem head?_coordChain {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (coordChain a x i).head? = some (Function.update x i 0) := by
  rw [coordChain_def, List.range_succ_eq_map]; simp

/-- The last vertex of `coordChain a x i` is `Function.update x i (a i)`. -/
@[simp] theorem getLast?_coordChain {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (coordChain a x i).getLast? = some (Function.update x i (a i : ℤ)) := by
  rw [coordChain_def, List.range_succ, List.map_append, List.map_singleton,
    List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]

/-- Updating coordinate `i` to `0` produces a vector extremal in coordinate `i`. -/
theorem isExtremalCoord_update_zero {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    IsExtremalCoord a (Function.update x i 0) i := by simp [IsExtremalCoord]

/-- Updating coordinate `i` to `a i` produces a vector extremal in coordinate `i`. -/
theorem isExtremalCoord_update_bound {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    IsExtremalCoord a (Function.update x i (a i : ℤ)) i := by simp [IsExtremalCoord]

/-- When `degreeDelta a i x < 0`, `boxDegreeFormula a` is strictly decreasing along
`coordChain a x i`. -/
theorem pairwise_gt_map_boxDegreeFormula_coordChain {d : ℕ} {a : Fin d → ℕ} {x : Fin d → ℤ}
    {i : Fin d} (hneg : degreeDelta a i x < 0) :
    ((coordChain a x i).map (boxDegreeFormula a)).Pairwise (· > ·) := by
  rw [coordChain_def, List.map_map, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {j k} hjk ↦ ?_
  dsimp only [Function.comp_def]
  rw [boxDegreeFormula_update a i x (j : ℤ), boxDegreeFormula_update a i x (k : ℤ)]
  have hlt : (j : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr hjk
  nlinarith

/-- When `0 < degreeDelta a i x`, `boxDegreeFormula a` is strictly increasing along
`coordChain a x i`. -/
theorem pairwise_lt_map_boxDegreeFormula_coordChain {d : ℕ} {a : Fin d → ℕ} {x : Fin d → ℤ}
    {i : Fin d} (hpos : 0 < degreeDelta a i x) :
    ((coordChain a x i).map (boxDegreeFormula a)).Pairwise (· < ·) := by
  rw [coordChain_def, List.map_map, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {j k} hjk ↦ ?_
  dsimp only [Function.comp_def]
  rw [boxDegreeFormula_update a i x (j : ℤ), boxDegreeFormula_update a i x (k : ℤ)]
  have hlt : (j : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr hjk
  nlinarith

/-- When `degreeDelta a i x = 0`, `boxDegreeFormula a` is constant along `coordChain a x i`. -/
theorem boxDegreeFormula_eq_of_mem_coordChain {d : ℕ} {a : Fin d → ℕ} {x y : Fin d → ℤ}
    {i : Fin d} (hzero : degreeDelta a i x = 0) (hy : y ∈ coordChain a x i) :
    boxDegreeFormula a y = boxDegreeFormula a x := by
  rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
  rw [boxDegreeFormula_update a i x (k : ℤ), boxDegreeFormula_self_eq_update_zero a i x, hzero]
  ring

/-- A vertex `x : exponentBox a` has minimal degree in `Order.comparabilityGraph (exponentBox a)`
if its degree is less than or equal to the degree of every vertex in `exponentBox a`. -/
@[expose] def IsMinDegreeBox {d : ℕ} (a : Fin d → ℕ) (x : exponentBox a) : Prop :=
  ∀ y : exponentBox a,
    (Order.comparabilityGraph (exponentBox a)).degree x ≤
      (Order.comparabilityGraph (exponentBox a)).degree y

/-- Explicit definition of `IsMinDegreeBox`. -/
theorem isMinDegreeBox_def {d : ℕ} (a : Fin d → ℕ) (x : exponentBox a) :
    IsMinDegreeBox a x = ∀ y : exponentBox a,
      (Order.comparabilityGraph (exponentBox a)).degree x ≤
        (Order.comparabilityGraph (exponentBox a)).degree y := rfl

/-- Logical characterization of `IsMinDegreeBox`. -/
@[simp, grind =]
theorem isMinDegreeBox_iff {d : ℕ} {a : Fin d → ℕ} {x : exponentBox a} :
    IsMinDegreeBox a x ↔ ∀ y : exponentBox a,
      (Order.comparabilityGraph (exponentBox a)).degree x ≤
        (Order.comparabilityGraph (exponentBox a)).degree y := Iff.rfl

private theorem isMinDegreeBox_iff_boxDegreeFormula {d : ℕ} {a : Fin d → ℕ} {x : exponentBox a} :
    IsMinDegreeBox a x ↔ ∀ y : exponentBox a, boxDegreeFormula a x.1 ≤ boxDegreeFormula a y.1 := by
  rw [isMinDegreeBox_iff]
  exact forall_congr' fun _ ↦ by
    rw [← Int.ofNat_le, degree_comparabilityGraph_exponentBox,
      degree_comparabilityGraph_exponentBox]

/-- Stability condition for minimal-degree vertices: if `x : exponentBox a` has minimal degree and
is non-extremal in coordinate `i`, then `degreeDelta a i x.1 = 0`. -/
theorem degreeDelta_eq_zero_of_isMinDegreeBox {d : ℕ} {a : Fin d → ℕ} {x : exponentBox a}
    {i : Fin d} (hx : IsMinDegreeBox a x) (hnot : ¬ IsExtremalCoord a x.1 i) :
    degreeDelta a i x.1 = 0 := by
  rw [isExtremalCoord_iff, not_or] at hnot
  have hxi := (mem_exponentBox.mp x.2) i
  have hy_plus : Function.update x.1 i (x.1 i + 1) ∈ exponentBox a := by
    rw [mem_exponentBox]; intro j; rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hji]; exact (mem_exponentBox.mp x.2) j
  have hy_minus : Function.update x.1 i (x.1 i - 1) ∈ exponentBox a := by
    rw [mem_exponentBox]; intro j; rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hji]; exact (mem_exponentBox.mp x.2) j
  have hmin := isMinDegreeBox_iff_boxDegreeFormula.mp hx
  have h1 := hmin ⟨Function.update x.1 i (x.1 i + 1), hy_plus⟩
  have h2 := hmin ⟨Function.update x.1 i (x.1 i - 1), hy_minus⟩
  dsimp only at h1 h2
  rw [boxDegreeFormula_self_eq_update_zero a i x.1,
    boxDegreeFormula_update a i x.1 (x.1 i + 1)] at h1
  rw [boxDegreeFormula_self_eq_update_zero a i x.1,
    boxDegreeFormula_update a i x.1 (x.1 i - 1)] at h2
  linarith

private def nonExtremalCoordFinset {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℤ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ ¬ IsExtremalCoord a x i

private theorem exists_closeChain_step_to_zero {d : ℕ} {a : Fin d → ℕ} (x : exponentBox a)
    (i : Fin d) (hx : IsMinDegreeBox a x) (hnot : ¬ IsExtremalCoord a x.1 i) :
    ∃ (x' : exponentBox a) (c₁ : List (exponentBox a)),
      c₁ ≠ [] ∧ x'.1 = Function.update x.1 i 0 ∧ IsMinDegreeBox a x' ∧
      c₁.head? = some x ∧ c₁.getLast? = some x' ∧
      IsCloseChain (c₁.map Subtype.val) ∧ ∀ z ∈ c₁, IsMinDegreeBox a z := by
  have hdelta : degreeDelta a i x.1 = 0 := degreeDelta_eq_zero_of_isMinDegreeBox hx hnot
  have hxi := (mem_exponentBox.mp x.2) i
  let k₀ : ℕ := (x.1 i).toNat
  have hk₀_cast : (k₀ : ℤ) = x.1 i := Int.toNat_of_nonneg hxi.1
  let z : ℕ → exponentBox a := fun r ↦
    ⟨Function.update x.1 i ((k₀ - r : ℕ) : ℤ), by
      rw [mem_exponentBox]; intro j; rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hji]; exact (mem_exponentBox.mp x.2) j⟩
  let c₁ : List (exponentBox a) := (List.range (k₀ + 1)).map z
  have hz0 : z 0 = x := by
    apply Subtype.ext; dsimp only [z]; rw [Nat.sub_zero, hk₀_cast, Function.update_eq_self]
  have hz_min : ∀ r : ℕ, IsMinDegreeBox a (z r) := fun r ↦ by
    rw [isMinDegreeBox_iff_boxDegreeFormula] at hx ⊢
    intro y
    have heq : boxDegreeFormula a (z r).1 = boxDegreeFormula a x.1 := by
      dsimp only [z]
      rw [boxDegreeFormula_update a i x.1 ((k₀ - r : ℕ) : ℤ),
        boxDegreeFormula_self_eq_update_zero a i x.1, hdelta, mul_zero, mul_zero]
    exact heq ▸ hx y
  refine ⟨z k₀, c₁, by simp [c₁], by simp [z], hz_min k₀, ?_, ?_, ?_, ?_⟩
  · simp [c₁, List.range_succ_eq_map, hz0]
  · simp [c₁, List.range_succ]
  · rw [isCloseChain_iff, List.isChain_iff_getElem]
    intro r hr
    simp only [c₁, List.length_map, List.length_range] at hr
    simp only [c₁, List.getElem_map, List.getElem_range, z]
    refine ⟨i, Or.inr ?_⟩
    ext j; rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  · intro w hw; rcases List.mem_map.mp hw with ⟨r, _, rfl⟩; exact hz_min r

/-- Every vertex `x : exponentBox a` of minimal degree admits a close chain in `exponentBox a` of
minimal-degree vertices connecting `x` to an extremal vertex `y` of minimal degree. -/
theorem exists_isCloseChain_to_isExtremal_of_isMinDegreeBox {d : ℕ} {a : Fin d → ℕ}
    {x : exponentBox a} (hx : IsMinDegreeBox a x) :
    ∃ (y : exponentBox a) (c : List (exponentBox a)),
      c ≠ [] ∧ IsExtremal a y.1 ∧ IsMinDegreeBox a y ∧ c.head? = some x ∧
      c.getLast? = some y ∧ IsCloseChain (c.map Subtype.val) ∧ ∀ z ∈ c, IsMinDegreeBox a z := by
  suffices ∀ m : ℕ, ∀ x : exponentBox a,
      #(nonExtremalCoordFinset a x.1) = m → IsMinDegreeBox a x →
      ∃ (y : exponentBox a) (c : List (exponentBox a)),
        c ≠ [] ∧ IsExtremal a y.1 ∧ IsMinDegreeBox a y ∧ c.head? = some x ∧
        c.getLast? = some y ∧ IsCloseChain (c.map Subtype.val) ∧ ∀ z ∈ c, IsMinDegreeBox a z by
    exact this #(nonExtremalCoordFinset a x.1) x rfl hx
  intro m
  induction m with
  | zero =>
    intro x hcard hx
    have hext : IsExtremal a x.1 := fun i ↦ by
      by_contra hnot
      have hmem : i ∈ nonExtremalCoordFinset a x.1 := by
        rw [nonExtremalCoordFinset, Finset.mem_filter]; exact ⟨Finset.mem_univ i, hnot⟩
      have hpos : 0 < #(nonExtremalCoordFinset a x.1) := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    refine ⟨x, [x], by simp, hext, hx, rfl, rfl, by simp [IsCloseChain], fun z hz ↦ ?_⟩
    rw [List.mem_singleton] at hz; exact hz ▸ hx
  | succ m ih =>
    intro x hcard hx
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (by omega : 0 < #(nonExtremalCoordFinset a x.1))
    have hnot : ¬ IsExtremalCoord a x.1 i := by
      rw [nonExtremalCoordFinset, Finset.mem_filter] at hi_mem; exact hi_mem.2
    obtain ⟨x', c₁, hc₁_ne, hx'_eq, hx'_min, hc₁_head, hc₁_last, hc₁_chain, hc₁_all⟩ :=
      exists_closeChain_step_to_zero x i hx hnot
    have hcard' : #(nonExtremalCoordFinset a x'.1) = m := by
      have heq_set : nonExtremalCoordFinset a x'.1 = (nonExtremalCoordFinset a x.1).erase i := by
        ext j
        simp only [nonExtremalCoordFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, hx'_eq]
        rcases eq_or_ne j i with rfl | hji
        · simp [IsExtremalCoord]
        · simp [hji]
      rw [heq_set, Finset.card_erase_of_mem hi_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨y, c₂, hc₂_ne, hy_ext, hy_min, hc₂_head, hc₂_last, hc₂_chain, hc₂_all⟩ :=
      ih x' hcard' hx'_min
    cases c₂ with
    | nil => exact absurd rfl hc₂_ne
    | cons w t =>
      rw [List.head?_cons, Option.some.injEq] at hc₂_head
      subst hc₂_head
      refine ⟨y, c₁ ++ t, List.append_ne_nil_of_left_ne_nil hc₁_ne t, hy_ext, hy_min,
        (List.head?_append_of_ne_nil c₁ hc₁_ne).trans hc₁_head, ?_, ?_, ?_⟩
      · cases t with
        | nil =>
          rw [List.getLast?_singleton, Option.some.injEq] at hc₂_last
          subst hc₂_last; simpa using hc₁_last
        | cons u t' =>
          rw [List.getLast?_append_of_ne_nil c₁ (List.cons_ne_nil u t')]
          simpa using hc₂_last
      · rw [List.map_append]
        exact hc₁_chain.append_tail (by simpa using hc₂_chain)
          (by rw [List.getLast?_map, hc₁_last]; rfl)
      · intro z hz
        exact (List.mem_append.mp hz).elim (hc₁_all z) fun hz2 ↦
          hc₂_all z (List.mem_cons_of_mem _ hz2)

/-- For any box bounds `a : Fin d → ℕ`, there exists an extremal vertex in `exponentBox a` of
minimal degree. -/
theorem exists_isExtremal_isMinDegreeBox {d : ℕ} (a : Fin d → ℕ) :
    ∃ y : exponentBox a, IsExtremal a y.1 ∧ IsMinDegreeBox a y := by
  let z0 : exponentBox a := ⟨0, fun i ↦ ⟨le_rfl, Nat.cast_nonneg (a i)⟩⟩
  have hne : (Finset.univ : Finset (exponentBox a)).Nonempty := ⟨z0, Finset.mem_univ z0⟩
  obtain ⟨x, _, hxmin⟩ := Finset.exists_min_image Finset.univ
    (fun z ↦ (Order.comparabilityGraph (exponentBox a)).degree z) hne
  obtain ⟨y, _, _, hy_ext, hy_min, _, _, _, _⟩ :=
    exists_isCloseChain_to_isExtremal_of_isMinDegreeBox fun z ↦ hxmin z (Finset.mem_univ z)
  exact ⟨y, hy_ext, hy_min⟩

private theorem degree_add_two_of_isExtremal {d : ℕ} {a : Fin d → ℕ} {x : exponentBox a}
    (hx : IsExtremal a x.1) :
    (Order.comparabilityGraph (exponentBox a)).degree x + 2 =
      (∏ i ∈ Finset.univ.filter (fun i ↦ x.1 i = (a i : ℤ)), (a i + 1)) +
        (∏ j ∈ Finset.univ.filter (fun j ↦ x.1 j = 0), (a j + 1)) := by
  have hint := degree_comparabilityGraph_exponentBox a x
  rw [boxDegreeFormula_def] at hint
  have hprodB : (∏ i : Fin d, ((a i : ℤ) + 1 - x.1 i)) =
      ((∏ j ∈ Finset.univ.filter (fun j ↦ x.1 j = 0), (a j + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with h0
    · simp [h0]
    · simp [(hx i).resolve_left h0]
  have hprodA : (∏ i : Fin d, (x.1 i + 1)) =
      ((∏ i ∈ Finset.univ.filter (fun i ↦ x.1 i = (a i : ℤ)), (a i + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with ha
    · simp [ha]
    · simp [(hx i).resolve_right ha]
  rw [hprodB, hprodA] at hint; omega

/-- Degree formula on `Order.comparabilityGraph (exponentBox a)` evaluated at any extremal vertex
`x`: $\deg(\mathbf{x}) = \prod_{x_i = a_i} (a_i + 1) + \prod_{x_j = 0} (a_j + 1) - 2$. -/
theorem degree_comparabilityGraph_exponentBox_of_isExtremal {d : ℕ} {a : Fin d → ℕ}
    {x : exponentBox a} (hx : IsExtremal a x.1) :
    (Order.comparabilityGraph (exponentBox a)).degree x =
      (∏ i ∈ Finset.univ.filter (fun i ↦ x.1 i = (a i : ℤ)), (a i + 1)) +
        (∏ j ∈ Finset.univ.filter (fun j ↦ x.1 j = 0), (a j + 1)) - 2 := by
  have h := degree_add_two_of_isExtremal hx; omega

/-- Extremal minimal-degree criterion: an extremal vertex `x : exponentBox a` has minimal degree in
`Order.comparabilityGraph (exponentBox a)` if and only if
$\prod_{x_i = a_i} (a_i + 1) + \prod_{x_j = 0} (a_j + 1)$ is minimal among all extremal vertices. -/
theorem isMinDegreeBox_iff_of_isExtremal {d : ℕ} {a : Fin d → ℕ} {x : exponentBox a}
    (hx : IsExtremal a x.1) :
    IsMinDegreeBox a x ↔
      ∀ y : exponentBox a, IsExtremal a y.1 →
        (∏ i ∈ Finset.univ.filter (fun i ↦ x.1 i = (a i : ℤ)), (a i + 1)) +
          (∏ j ∈ Finset.univ.filter (fun j ↦ x.1 j = 0), (a j + 1)) ≤
        (∏ i ∈ Finset.univ.filter (fun i ↦ y.1 i = (a i : ℤ)), (a i + 1)) +
          (∏ j ∈ Finset.univ.filter (fun j ↦ y.1 j = 0), (a j + 1)) := by
  have hx_deg := degree_add_two_of_isExtremal hx
  constructor
  · intro hmin y hy
    have hy_deg := degree_add_two_of_isExtremal hy
    have hle := hmin y; omega
  · intro hle_ext z
    obtain ⟨y₀, hy₀_ext, hy₀_min⟩ := exists_isExtremal_isMinDegreeBox a
    have hy₀_deg := degree_add_two_of_isExtremal hy₀_ext
    have h := hle_ext y₀ hy₀_ext
    have hxy₀ : (Order.comparabilityGraph (exponentBox a)).degree x ≤
        (Order.comparabilityGraph (exponentBox a)).degree y₀ := by omega
    exact hxy₀.trans (hy₀_min z)

end MinDegreeVertices

/-! ### 3. Section 2.3: connectedness, graph distance, proper divisors, and bipartiteness -/

section ConnectednessAndBipartiteness

private def oneDivisor {n : ℕ} (hn : 0 < n) : n.divisors := ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
private def topDivisor {n : ℕ} (hn : 0 < n) : n.divisors := ⟨n, Nat.mem_divisors_self n hn.ne'⟩

private theorem adj_oneDivisor_of_ne {n : ℕ} (hn : 0 < n) {d : n.divisors}
    (hd : oneDivisor hn ≠ d) : (divisibilityGraph n).Adj (oneDivisor hn) d :=
  divisibilityGraph_adj_iff_ne.mpr ⟨hd, Or.inl (one_dvd _)⟩

/-- For every positive integer `n`, the divisibility relation graph `divisibilityGraph n` is
connected. -/
theorem connected_divisibilityGraph {n : ℕ} (hn : 0 < n) : (divisibilityGraph n).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := oneDivisor hn) fun _ hd ↦ adj_oneDivisor_of_ne hn hd

/-- Distance between distinct vertices `a ≠ b` in `divisibilityGraph n` (`0 < n`): `1` if `a` and
`b` are adjacent, and `2` otherwise. -/
theorem dist_divisibilityGraph_of_ne {n : ℕ} (hn : 0 < n) {a b : n.divisors} (hab : a ≠ b) :
    (divisibilityGraph n).dist a b = if (divisibilityGraph n).Adj a b then 1 else 2 := by
  split_ifs with hadj
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · have hgt : 1 < (divisibilityGraph n).dist a b :=
      (connected_divisibilityGraph hn).one_lt_dist_of_ne_of_not_adj hab hadj
    have ha1 : a ≠ oneDivisor hn := fun h ↦ hadj (h ▸ adj_oneDivisor_of_ne hn (h ▸ hab))
    have h1b : oneDivisor hn ≠ b := fun h ↦ hadj ((h ▸ adj_oneDivisor_of_ne hn (h ▸ hab.symm)).symm)
    let w : (divisibilityGraph n).Walk a b :=
      SimpleGraph.Walk.cons (adj_oneDivisor_of_ne hn ha1.symm).symm
        (SimpleGraph.Walk.cons (adj_oneDivisor_of_ne hn h1b) SimpleGraph.Walk.nil)
    have hle : (divisibilityGraph n).dist a b ≤ 2 := SimpleGraph.dist_le w
    omega

/-- Full distance formula in `divisibilityGraph n` (`0 < n`) for arbitrary vertices `a, b`. -/
theorem dist_divisibilityGraph {n : ℕ} (hn : 0 < n) (a b : n.divisors) :
    (divisibilityGraph n).dist a b =
      if a = b then 0 else if (divisibilityGraph n).Adj a b then 1 else 2 := by
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, dist_divisibilityGraph_of_ne hn hab]

/-- A positive integer `n` has `factorizationType n = [1, 1]` if and only if `n = p * q` for two
distinct primes `p` and `q`. -/
theorem factorizationType_eq_one_one_iff {n : ℕ} (hn : 0 < n) :
    factorizationType n = [1, 1] ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  constructor
  · intro hF
    have hlen : (canonicalPrimeFactors n).length = 2 := by
      simpa [factorizationType_def] using congr_arg List.length hF
    rcases hpq_list : canonicalPrimeFactors n with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
    · simp [hpq_list] at hlen
    · simp [hpq_list] at hlen
    · have hp : p.Prime :=
        prime_of_mem_canonicalPrimeFactors (n := n) (by rw [hpq_list]; simp)
      have hq : q.Prime :=
        prime_of_mem_canonicalPrimeFactors (n := n) (by rw [hpq_list]; simp)
      have hnd := nodup_canonicalPrimeFactors n
      rw [hpq_list, List.nodup_cons] at hnd
      have hpq : p ≠ q := by simpa using hnd.1
      rw [factorizationType_def, hpq_list] at hF
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hF
      have hprod := prod_canonicalPrimeFactors_pow_factorization hn
      rw [hpq_list] at hprod
      simp only [List.map_cons, List.map_nil, hF.1, hF.2, pow_one, List.prod_cons, List.prod_nil,
        mul_one] at hprod
      exact ⟨p, q, hp, hq, hpq, hprod.symm⟩
    · simp [hpq_list] at hlen
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    exact factorizationType_mul_primes hp hq hpq

private theorem cardFactors_lt_of_dvd_of_ne {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) (hne : a ≠ b) :
    ArithmeticFunction.cardFactors a < ArithmeticFunction.cardFactors b := by
  rcases hab with ⟨k, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hb
  have hk_pos : 0 < ArithmeticFunction.cardFactors k :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      (by have hk1 : k ≠ 1 := fun h1 ↦ hne (by rw [h1, mul_one]); omega)
  rw [ArithmeticFunction.cardFactors_mul ha0 hk0]; omega

private theorem cardFactors_pos_and_lt_of_mem_properDivisorsSet {n : ℕ}
    (u : properDivisorsSet n) :
    0 < ArithmeticFunction.cardFactors (u.1 : ℕ) ∧
      ArithmeticFunction.cardFactors (u.1 : ℕ) < ArithmeticFunction.cardFactors n := by
  have hu_pos : 0 < (u.1 : ℕ) := Nat.pos_of_mem_divisors u.1.2
  exact ⟨ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (lt_of_le_of_ne hu_pos u.2.1.symm),
    cardFactors_lt_of_dvd_of_ne (Nat.mem_divisors.mp u.1.2).2 (Nat.dvd_of_mem_divisors u.1.2)
      u.2.2⟩

private theorem two_le_cardFactors_of_mem_properDivisorsSet {n : ℕ}
    (u : properDivisorsSet n) : 2 ≤ ArithmeticFunction.cardFactors n := by
  have h := cardFactors_pos_and_lt_of_mem_properDivisorsSet u; omega

private theorem nonempty_properDivisorsSet_iff {n : ℕ} (hn : 0 < n) :
    Nonempty (properDivisorsSet n) ↔ 2 ≤ ArithmeticFunction.cardFactors n := by
  refine ⟨fun ⟨u⟩ ↦ two_le_cardFactors_of_mem_properDivisorsSet u, fun h2 ↦ ?_⟩
  have hn_gt1 : 1 < n := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp (by omega)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn_gt1.ne'
  have hpn_ne : p ≠ n := fun heq ↦ by
    rw [← heq, ArithmeticFunction.cardFactors_apply_prime hp] at h2; omega
  exact ⟨⟨⟨p, Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, hn.ne'⟩⟩, hp.ne_one, hpn_ne⟩⟩

/-- For `0 < n`, the induced subgraph `properDivisorsGraph n` on $D_n \setminus \{1, n\}$ is
preconnected if and only if `factorizationType n ≠ [1, 1]`. -/
theorem preconnected_properDivisorsGraph_iff {n : ℕ} (hn : 0 < n) :
    (properDivisorsGraph n).Preconnected ↔ factorizationType n ≠ [1, 1] := by
  constructor
  · intro hpre hF
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := (factorizationType_eq_one_one_iff hn).mp hF
    have hsum : ArithmeticFunction.cardFactors (p * q) = 2 := by
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp,
        ArithmeticFunction.cardFactors_apply_prime hq]
    have hbot : properDivisorsGraph (p * q) = ⊥ := by
      ext u v
      simp only [properDivisorsGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hne hdvd
      have hprime : ∀ w : properDivisorsSet (p * q), (w.1 : ℕ).Prime := fun w ↦ by
        have hw := cardFactors_pos_and_lt_of_mem_properDivisorsSet w
        exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)
      exact hdvd.elim (fun huv ↦ hne (((hprime v).dvd_iff_eq (hprime u).ne_one).mp huv).symm)
        fun hvu ↦ hne (((hprime u).dvd_iff_eq (hprime v).ne_one).mp hvu)
    let vp : properDivisorsSet (p * q) :=
      ⟨⟨p, Nat.mem_divisors.mpr ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩⟩,
        hp.ne_one, by have := hq.two_le; have := hp.pos; nlinarith⟩
    let vq : properDivisorsSet (p * q) :=
      ⟨⟨q, Nat.mem_divisors.mpr ⟨dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩⟩,
        hq.ne_one, by have := hp.two_le; have := hq.pos; nlinarith⟩
    have hreach := hpre vp vq
    rw [hbot, SimpleGraph.reachable_bot] at hreach
    exact hpq (congr_arg (fun z : properDivisorsSet (p * q) ↦ (z.1 : ℕ)) hreach)
  · intro hF u v
    have h2 : 2 ≤ ArithmeticFunction.cardFactors n := two_le_cardFactors_of_mem_properDivisorsSet u
    have hu_gt1 : 1 < (u.1 : ℕ) := lt_of_le_of_ne (Nat.pos_of_mem_divisors u.1.2) u.2.1.symm
    have hv_gt1 : 1 < (v.1 : ℕ) := lt_of_le_of_ne (Nat.pos_of_mem_divisors v.1.2) v.2.1.symm
    let p := (u.1 : ℕ).minFac
    let q := (v.1 : ℕ).minFac
    have hp : p.Prime := Nat.minFac_prime hu_gt1.ne'
    have hq : q.Prime := Nat.minFac_prime hv_gt1.ne'
    have hpu : p ∣ (u.1 : ℕ) := Nat.minFac_dvd (u.1 : ℕ)
    have hqv : q ∣ (v.1 : ℕ) := Nat.minFac_dvd (v.1 : ℕ)
    have hpn : p ∣ n := hpu.trans (Nat.dvd_of_mem_divisors u.1.2)
    have hqn : q ∣ n := hqv.trans (Nat.dvd_of_mem_divisors v.1.2)
    have hp_ne_n : p ≠ n := fun heq ↦ by
      rw [← heq, ArithmeticFunction.cardFactors_apply_prime hp] at h2; omega
    have hq_ne_n : q ≠ n := fun heq ↦ by
      rw [← heq, ArithmeticFunction.cardFactors_apply_prime hq] at h2; omega
    let vp : properDivisorsSet n := ⟨⟨p, Nat.mem_divisors.mpr ⟨hpn, hn.ne'⟩⟩, hp.ne_one, hp_ne_n⟩
    let vq : properDivisorsSet n := ⟨⟨q, Nat.mem_divisors.mpr ⟨hqn, hn.ne'⟩⟩, hq.ne_one, hq_ne_n⟩
    have hreach_u_vp : (properDivisorsGraph n).Reachable u vp := by
      rcases eq_or_ne (u.1 : ℕ) p with heq | hne
      · have huvp : u = vp := Subtype.ext (Subtype.ext heq); rw [huvp]
      · exact SimpleGraph.Adj.reachable (properDivisorsGraph_adj.mpr ⟨hne, Or.inr hpu⟩)
    have hreach_vq_v : (properDivisorsGraph n).Reachable vq v := by
      rcases eq_or_ne q (v.1 : ℕ) with heq | hne
      · have hvqv : vq = v := Subtype.ext (Subtype.ext heq); rw [hvqv]
      · exact SimpleGraph.Adj.reachable (properDivisorsGraph_adj.mpr ⟨hne, Or.inl hqv⟩)
    have hreach_vp_vq : (properDivisorsGraph n).Reachable vp vq := by
      rcases eq_or_ne p q with heq | hpq
      · have hvpq : vp = vq := Subtype.ext (Subtype.ext heq); rw [hvpq]
      · have hpq_dvd : p * q ∣ n :=
          ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpn hqn
        have hpq_ne_n : p * q ≠ n := fun heq ↦ hF (heq ▸ factorizationType_mul_primes hp hq hpq)
        have hpq_ne_1 : p * q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
        let vpq : properDivisorsSet n :=
          ⟨⟨p * q, Nat.mem_divisors.mpr ⟨hpq_dvd, hn.ne'⟩⟩, hpq_ne_1, hpq_ne_n⟩
        have hadj1 : (properDivisorsGraph n).Adj vp vpq := properDivisorsGraph_adj.mpr
          ⟨by dsimp [vp, vpq]; have := hq.two_le; have := hp.pos; nlinarith,
            Or.inl (dvd_mul_right p q)⟩
        have hadj2 : (properDivisorsGraph n).Adj vpq vq := properDivisorsGraph_adj.mpr
          ⟨by dsimp [vpq, vq]; have := hp.two_le; have := hq.pos; nlinarith,
            Or.inr (dvd_mul_left q p)⟩
        exact hadj1.reachable.trans hadj2.reachable
    exact (hreach_u_vp.trans hreach_vp_vq).trans hreach_vq_v

/-- For `0 < n`, `properDivisorsGraph n` is connected (nonempty and preconnected) if and only if
`2 ≤ ArithmeticFunction.cardFactors n` and `factorizationType n ≠ [1, 1]`. -/
theorem connected_properDivisorsGraph_iff {n : ℕ} (hn : 0 < n) :
    (properDivisorsGraph n).Connected ↔
      2 ≤ ArithmeticFunction.cardFactors n ∧ factorizationType n ≠ [1, 1] := by
  rw [SimpleGraph.connected_iff, preconnected_properDivisorsGraph_iff hn,
    nonempty_properDivisorsSet_iff hn, and_comm]

/-- Counterexample at `n = 1` for the unguarded primality phrasing of bipartiteness: `0 < 1` and
`divisibilityGraph 1` is bipartite, while `1` is not prime and `factorizationType 1 ≠ [1]`. -/
theorem isBipartite_divisibilityGraph_one_counterexample :
    0 < 1 ∧ (divisibilityGraph 1).IsBipartite ∧ ¬ Nat.Prime 1 ∧ factorizationType 1 ≠ [1] := by
  refine ⟨Nat.one_pos, ?_, Nat.not_prime_one, by simp⟩
  have hbot : divisibilityGraph 1 = ⊥ := by
    ext a b
    have ha : (a : ℕ) = 1 := by simpa using a.2
    have hb : (b : ℕ) = 1 := by simpa using b.2
    simp [divisibilityGraph_adj, ha, hb]
  exact hbot ▸ SimpleGraph.IsBipartite.bot _

/-- For `0 < n`, `divisibilityGraph n` is bipartite if and only if `n = 1` or `n` is prime. -/
theorem isBipartite_divisibilityGraph_iff {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsBipartite ↔ n = 1 ∨ n.Prime := by
  constructor
  · intro hbip
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hnotp⟩
    have hn_gt1 : 1 < n := lt_of_le_of_ne hn hne1.symm
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn_gt1.ne'
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp_ne_n : p ≠ n := fun h ↦ hnotp (h ▸ hp)
    let v1 : n.divisors := oneDivisor hn
    let vp : n.divisors := ⟨p, Nat.mem_divisors.mpr ⟨hpn, hn.ne'⟩⟩
    let vn : n.divisors := topDivisor hn
    obtain ⟨C⟩ := hbip
    have hc1p : (C v1 : ℕ) ≠ (C vp : ℕ) :=
      Fin.val_ne_of_ne (C.valid (divisibilityGraph_adj.mpr ⟨hp.ne_one.symm, Or.inl (one_dvd p)⟩))
    have hc1n : (C v1 : ℕ) ≠ (C vn : ℕ) :=
      Fin.val_ne_of_ne (C.valid (divisibilityGraph_adj.mpr ⟨hne1.symm, Or.inl (one_dvd n)⟩))
    have hcpn : (C vp : ℕ) ≠ (C vn : ℕ) :=
      Fin.val_ne_of_ne (C.valid (divisibilityGraph_adj.mpr ⟨hp_ne_n, Or.inl hpn⟩))
    have := (C v1).isLt; have := (C vp).isLt; have := (C vn).isLt; omega
  · rintro (rfl | hp)
    · exact isBipartite_divisibilityGraph_one_counterexample.2.1
    · refine ⟨SimpleGraph.Coloring.mk (fun d ↦ if (d : ℕ) = 1 then 0 else 1) fun hadj ↦ ?_⟩
      rename_i a b
      rw [divisibilityGraph_adj] at hadj
      have ha := hp.eq_one_or_self_of_dvd (a : ℕ) (Nat.dvd_of_mem_divisors a.2)
      have hb := hp.eq_one_or_self_of_dvd (b : ℕ) (Nat.dvd_of_mem_divisors b.2)
      rcases ha with ha1 | han <;> rcases hb with hb1 | hbn
      · exact absurd (ha1.trans hb1.symm) hadj.1
      · simp [ha1, hbn, hp.ne_one]
      · simp [han, hb1, hp.ne_one]
      · exact absurd (han.trans hbn.symm) hadj.1

/-- Equivalently, for `0 < n`, `divisibilityGraph n` is bipartite if and only if
`ArithmeticFunction.cardFactors n ≤ 1`. -/
theorem isBipartite_divisibilityGraph_iff_cardFactors_le_one {n : ℕ} (hn : 0 < n) :
    (divisibilityGraph n).IsBipartite ↔ ArithmeticFunction.cardFactors n ≤ 1 := by
  rw [isBipartite_divisibilityGraph_iff hn]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ by simp [h1]) fun hp ↦ by simp [hp], fun hle ↦ ?_⟩
  rcases show ArithmeticFunction.cardFactors n = 0 ∨ ArithmeticFunction.cardFactors n = 1
      by omega with h0 | h1
  · exact Or.inl ((ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h0).resolve_left
      hn.ne')
  · exact Or.inr (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1)

/-- For `0 < n`, `factorizationType n = [1]` if and only if `n` is prime. -/
theorem factorizationType_eq_singleton_one_iff {n : ℕ} (hn : 0 < n) :
    factorizationType n = [1] ↔ n.Prime := by
  constructor
  · intro hF
    have hlen : (canonicalPrimeFactors n).length = 1 := by
      simpa [factorizationType_def] using congr_arg List.length hF
    rcases hp_list : canonicalPrimeFactors n with _ | ⟨p, _ | _⟩
    · simp [hp_list] at hlen
    · have hp : p.Prime :=
        prime_of_mem_canonicalPrimeFactors (n := n) (by rw [hp_list]; simp)
      rw [factorizationType_def, hp_list] at hF
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hF
      have hprod := prod_canonicalPrimeFactors_pow_factorization hn
      rw [hp_list] at hprod
      simp only [List.map_cons, List.map_nil, hF, pow_one, List.prod_cons, List.prod_nil,
        mul_one] at hprod
      exact hprod ▸ hp
    · simp [hp_list] at hlen
  · exact factorizationType_prime

/-- For `2 ≤ n`, `divisibilityGraph n` is bipartite if and only if `n` is prime. -/
theorem isBipartite_divisibilityGraph_iff_prime_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (divisibilityGraph n).IsBipartite ↔ n.Prime := by
  rw [isBipartite_divisibilityGraph_iff (by omega)]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

/-- For `2 ≤ n`, `divisibilityGraph n` is bipartite if and only if `factorizationType n = [1]`. -/
theorem isBipartite_divisibilityGraph_iff_factorizationType_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (divisibilityGraph n).IsBipartite ↔ factorizationType n = [1] := by
  rw [isBipartite_divisibilityGraph_iff_prime_of_two_le hn,
    factorizationType_eq_singleton_one_iff (by omega)]

end ConnectednessAndBipartiteness

end Papers.arxiv_2507_06873
