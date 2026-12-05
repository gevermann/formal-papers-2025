module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Rat.Defs
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Heuristics and Pruning Bounds for Dominating $H$-Patterns

Formalizes the algorithmic heuristics and lower-bound pruning arguments of Section 2.1
(`ssec:heuristics`, `main.tex:234-256`) of
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `IsThreeScattered`: a vertex subset `S` whose distinct vertices have pairwise extended hop
  distance at least `3` (`main.tex:247`).
- `undominatedThreeScattered`: the subset `S_P = S \ N_G[P]` of vertices in a `3`-scattered set `S`
  not dominated by a partial solution `P` (`main.tex:251`).
- `greedyThreeScattered`: computable greedy construction of a maximal `3`-scattered set
  (`main.tex:250`).

## Main results

- `dominatingSet_inter_closedNeighbor_nonempty`, `exists_mem_closedNeighbor_of_dominatingPattern`:
  correctness of the low-degree-dominator start (`main.tex:238-239`).
- `minDegree_mul_card_le_twice_card_edges`, `minDegree_le_two_mul_edges_div_card`: the average
  degree bound `δ ≤ 2m / n` (`main.tex:240`).
- `exists_vertex_high_degree_in_dominatingSet`, `exists_vertex_high_degree_rat`: every
  `k`-dominating set contains a vertex of degree at least `n / k - 1` (`main.tex:241`).
- `exists_mem_closedNeighbor_undominated`: repeated undominated-vertex domination rule
  (`main.tex:242`).
- `isThreeScattered_iff_pairwise_disjoint_closedNeighbor`,
  `threeScattered_closedNeighbor_subsingleton`, `card_threeScattered_le_card_dominatingSet`:
  `3`-scattered set lower bound on the domination number (`main.tex:247`).
- `no_dominatingSet_of_undominated_threeScattered_gt`,
  `not_isExtendable_of_undominated_threeScattered_gt`: partial-solution pruning bound
  `|S_P| > k - ℓ` (`main.tex:251-253`).
- `isThreeScattered_greedyThreeScattered`, `isMaximal_greedyThreeScattered`: correctness and
  maximality of the greedy `3`-scattered set preprocessing step (`main.tex:250`).
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section LowDegreeDominator

variable {V W : Type*}

/-- Any dominating set `S` of `G` meets the closed neighborhood `N_G[v]` of every vertex `v`
(`main.tex:238-239`). -/
theorem dominatingSet_inter_closedNeighbor_nonempty {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) (v : V) :
    (S ∩ closedNeighborSetOf G v).Nonempty := by
  rcases SimpleGraph.isDominatingSet_iff.1 hS v with hv | ⟨u, hu, hadj⟩
  · exact ⟨v, hv, self_mem_closedNeighborSetOf G v⟩
  · exact ⟨u, hu, (mem_closedNeighborSetOf G v u).2 (Or.inr hadj)⟩

/-- Any dominating `H`-pattern embedding `σ : H ↪g G` maps at least one pattern vertex into
`N_G[v]` (`main.tex:238-239`). -/
theorem exists_mem_closedNeighbor_of_dominatingPattern {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : H ↪g G} (hσ : IsDominatingPatternEmb G H σ) (v : V) :
    ∃ u : W, σ u ∈ closedNeighborSetOf G v := by
  obtain ⟨w, ⟨u, rfl⟩, hw⟩ :=
    dominatingSet_inter_closedNeighbor_nonempty (isDominatingPatternEmb_iff.1 hσ) v
  exact ⟨u, hw⟩

/-- In a finite graph `G` with `n` vertices and `m` edges, `n * δ(G) ≤ 2 * m` (`main.tex:240`). -/
theorem minDegree_mul_card_le_twice_card_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
  calc
    Fintype.card V * G.minDegree
        = ∑ _v : V, G.minDegree := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- Rational form of the minimum-degree bound `δ(G) ≤ 2m / n` (`main.tex:240`). -/
theorem minDegree_le_two_mul_edges_div_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.minDegree : ℚ) ≤ (2 * (G.edgeFinset.card : ℚ)) / (Fintype.card V : ℚ) := by
  have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  rw [le_div_iff₀ hn]
  have hnat := minDegree_mul_card_le_twice_card_edges G
  have hrat : ((Fintype.card V * G.minDegree : ℕ) : ℚ) ≤ ((2 * G.edgeFinset.card : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hrat
  linarith

/-- Any dominating set `S` in a finite nonempty graph `G` contains a vertex `u ∈ S` satisfying
`n ≤ |S| * (deg(u) + 1)` (`main.tex:241`). -/
theorem exists_vertex_high_degree_in_dominatingSet [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) :
    ∃ u ∈ S, Fintype.card V ≤ S.card * (G.degree u + 1) := by
  classical
  have hne : S.Nonempty := by
    have := hS.nonempty
    simpa [Finset.coe_nonempty] using this
  obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun x ↦ G.degree x + 1) hne
  refine ⟨u, huS, ?_⟩
  have huniv : Finset.univ ⊆ S.biUnion (fun x ↦ closedNeighborFinsetOf G x) := by
    intro v _
    rcases SimpleGraph.isDominatingSet_iff.1 hS v with hv | ⟨x, hx, hadj⟩
    · exact Finset.mem_biUnion.2 ⟨v, hv, (mem_closedNeighborFinsetOf G v v).2 (Or.inl rfl)⟩
    · exact Finset.mem_biUnion.2
        ⟨x, hx, (mem_closedNeighborFinsetOf G x v).2 (Or.inr hadj.symm)⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ (S.biUnion (fun x ↦ closedNeighborFinsetOf G x)).card := Finset.card_le_card huniv
    _ ≤ ∑ x ∈ S, (closedNeighborFinsetOf G x).card := Finset.card_biUnion_le
    _ = ∑ x ∈ S, (G.degree x + 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact card_closedNeighborFinsetOf G x
    _ ≤ ∑ _x ∈ S, (G.degree u + 1) := Finset.sum_le_sum fun x hx ↦ hmax x hx
    _ = S.card * (G.degree u + 1) := by simp

/-- Rational form of the high-degree vertex remark (`main.tex:241`): every dominating set `S` of
size `k` contains a vertex of degree at least `n / k - 1`. -/
theorem exists_vertex_high_degree_rat [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    ∃ u ∈ S, (Fintype.card V : ℚ) / (S.card : ℚ) - 1 ≤ (G.degree u : ℚ) := by
  obtain ⟨u, huS, hbound⟩ := exists_vertex_high_degree_in_dominatingSet hS
  refine ⟨u, huS, ?_⟩
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by
    have hne : S.Nonempty := by simpa [Finset.coe_nonempty] using hS.nonempty
    exact_mod_cast hne.card_pos
  have hrat : (Fintype.card V : ℚ) ≤ (S.card : ℚ) * ((G.degree u : ℚ) + 1) := by
    exact_mod_cast hbound
  have hdiv : (Fintype.card V : ℚ) / (S.card : ℚ) ≤ (G.degree u : ℚ) + 1 :=
    (div_le_iff₀ hSpos).2 (by linarith)
  linarith

/-- If `v'` is undominated by a partial solution `P`, then `N_G[v']` is disjoint from `P`, and
every dominating set `D ⊇ P` contains a vertex of `(D \ P) ∩ N_G[v']` (`main.tex:242`). -/
theorem exists_mem_closedNeighbor_undominated {G : SimpleGraph V} {P D : Set V} {v' : V}
    (hv' : v' ∉ closedNeighborSetOfSet G P) (hD : G.IsDominatingSet D) :
    Disjoint (closedNeighborSetOf G v') P ∧
      ((D \ P) ∩ closedNeighborSetOf G v').Nonempty := by
  have hdisj : Disjoint (closedNeighborSetOf G v') P := by
    rw [Set.disjoint_left]
    intro u huv huP
    apply hv'
    rw [mem_closedNeighborSetOfSet_iff]
    rcases (mem_closedNeighborSetOf G v' u).1 huv with rfl | hadj
    · exact Or.inl huP
    · exact Or.inr ⟨u, huP, hadj⟩
  refine ⟨hdisj, ?_⟩
  obtain ⟨u, huD, huv⟩ := dominatingSet_inter_closedNeighbor_nonempty hD v'
  exact ⟨u, ⟨huD, Set.disjoint_left.1 hdisj huv⟩, huv⟩

/-- In a finite graph, whenever a partial solution `P` is not yet dominating, there exists an
undominated vertex `v'` minimizing `G.degree` among all undominated vertices (`main.tex:242`). -/
theorem exists_minDegree_undominated [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset V} (hnotdom : ¬ G.IsDominatingSet (P : Set V)) :
    ∃ v' : V, v' ∉ closedNeighborFinsetOfSet G P ∧
      ∀ w : V, w ∉ closedNeighborFinsetOfSet G P → G.degree v' ≤ G.degree w := by
  let U : Finset V := Finset.univ.filter fun w ↦ w ∉ closedNeighborFinsetOfSet G P
  have hU : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnotdom
    rw [SimpleGraph.isDominatingSet_iff]
    intro v
    have hv : v ∉ U := by simp [hemp]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
    simpa [mem_closedNeighborFinsetOfSet_iff, Finset.mem_coe] using hv
  obtain ⟨v', hv'U, hmin⟩ := U.exists_min_image (fun w ↦ G.degree w) hU
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv'U
  refine ⟨v', hv'U, fun w hw ↦ ?_⟩
  exact hmin w (by simp [U, hw])

end LowDegreeDominator

section ThreeScatteredSet

variable {V W : Type*}

/-- A **3-scattered set** of `G` is a vertex subset `S` whose distinct vertices have pairwise
extended hop-distance at least `3` (`main.tex:247`). -/
def IsThreeScattered (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → (3 : ℕ∞) ≤ G.edist u v

/-- A vertex belongs to `N_G[u]` iff its extended distance to `u` is at most `1`. -/
theorem mem_closedNeighborSetOf_iff_edist_le_one {G : SimpleGraph V} {u w : V} :
    w ∈ closedNeighborSetOf G u ↔ G.edist u w ≤ 1 := by
  rw [mem_closedNeighborSetOf, SimpleGraph.edist_le_one_iff_adj_or_eq]
  tauto

/-- Two vertices have extended distance at least `3` iff their closed neighborhoods are
disjoint (`main.tex:247`). -/
theorem three_le_edist_iff_disjoint_closedNeighbor {G : SimpleGraph V} {u v : V} :
    (3 : ℕ∞) ≤ G.edist u v ↔
      Disjoint (closedNeighborSetOf G u) (closedNeighborSetOf G v) := by
  constructor
  · intro hdist
    rw [Set.disjoint_left]
    intro w hwu hwv
    have h1 : G.edist u w ≤ 1 := mem_closedNeighborSetOf_iff_edist_le_one.1 hwu
    have h2 : G.edist w v ≤ 1 := by
      rw [SimpleGraph.edist_comm]
      exact mem_closedNeighborSetOf_iff_edist_le_one.1 hwv
    have htri : G.edist u v ≤ 2 := by
      calc
        G.edist u v ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have h32 : (3 : ℕ∞) ≤ 2 := le_trans hdist htri
    exact absurd h32 (by decide)
  · intro hdisj
    by_contra hlt
    have hle2 : G.edist u v ≤ ((1 + 1 : ℕ) : ℕ∞) := by
      have hlt3 : G.edist u v < (3 : ℕ∞) := lt_of_not_ge hlt
      cases hd : G.edist u v with
      | top =>
        rw [hd] at hlt3
        exact absurd hlt3 (by decide)
      | coe n =>
        rw [hd] at hlt3
        have hn : n < 3 := by exact_mod_cast hlt3
        have hn2 : n ≤ 2 := by omega
        exact_mod_cast hn2
    obtain ⟨w, hwu, hwv⟩ := SimpleGraph.exists_edist_le_of_edist_le_add hle2
    have hwu' : w ∈ closedNeighborSetOf G u :=
      mem_closedNeighborSetOf_iff_edist_le_one.2 (by simpa using hwu)
    have hwv' : w ∈ closedNeighborSetOf G v := by
      rw [mem_closedNeighborSetOf_iff_edist_le_one, SimpleGraph.edist_comm]
      simpa using hwv
    exact Set.disjoint_left.1 hdisj hwu' hwv'

/-- A subset `S` is `3`-scattered iff the closed neighborhoods `{N_G[u] | u ∈ S}` are pairwise
disjoint (`main.tex:247`). -/
theorem isThreeScattered_iff_pairwise_disjoint_closedNeighbor {G : SimpleGraph V} {S : Set V} :
    IsThreeScattered G S ↔
      S.Pairwise (fun u v ↦ Disjoint (closedNeighborSetOf G u) (closedNeighborSetOf G v)) := by
  constructor
  · intro h u hu v hv hne
    exact three_le_edist_iff_disjoint_closedNeighbor.1 (h hu hv hne)
  · intro h u hu v hv hne
    exact three_le_edist_iff_disjoint_closedNeighbor.2 (h hu hv hne)

/-- No vertex `v` can dominate more than one vertex in a `3`-scattered set `S` (`main.tex:247`). -/
theorem threeScattered_closedNeighbor_subsingleton {G : SimpleGraph V} {S : Set V}
    (hS : IsThreeScattered G S) (v : V) :
    (closedNeighborSetOf G v ∩ S).Subsingleton := by
  intro x ⟨hvx, hxS⟩ y ⟨hvy, hyS⟩
  by_contra hne
  have hdisj := (isThreeScattered_iff_pairwise_disjoint_closedNeighbor.1 hS) hxS hyS hne
  have hxv : v ∈ closedNeighborSetOf G x := by
    rw [mem_closedNeighborSetOf] at hvx ⊢
    rcases hvx with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj.symm
  have hyv : v ∈ closedNeighborSetOf G y := by
    rw [mem_closedNeighborSetOf] at hvy ⊢
    rcases hvy with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj.symm
  exact Set.disjoint_left.1 hdisj hxv hyv

/-- The cardinality of any finite `3`-scattered set `S` is a lower bound on the cardinality of any
finite dominating set `D` (`main.tex:247`). -/
theorem card_threeScattered_le_card_dominatingSet {G : SimpleGraph V} {S D : Finset V}
    (hS : IsThreeScattered G (S : Set V)) (hD : G.IsDominatingSet (D : Set V)) :
    S.card ≤ D.card := by
  classical
  have hdom : ∀ s ∈ S, ∃ d ∈ D, s ∈ closedNeighborSetOf G d := by
    intro s _
    rcases SimpleGraph.isDominatingSet_iff.1 hD s with hs | ⟨d, hd, hadj⟩
    · exact ⟨s, hs, self_mem_closedNeighborSetOf G s⟩
    · exact ⟨d, hd, (mem_closedNeighborSetOf G d s).2 (Or.inr hadj.symm)⟩
  refine Finset.card_le_card_of_injOn
    (fun s ↦ if hs : s ∈ S then Classical.choose (hdom s hs) else s)
    (fun s hs ↦ by
      simp only [Finset.mem_coe] at hs ⊢
      simp only [hs, dite_true]
      exact (Classical.choose_spec (hdom s hs)).1)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      simp only [Finset.mem_coe] at hs₁ hs₂
      simp only [hs₁, hs₂, dite_true] at heq
      set d := Classical.choose (hdom s₁ hs₁)
      have h1 : s₁ ∈ closedNeighborSetOf G d := (Classical.choose_spec (hdom s₁ hs₁)).2
      have h2 : s₂ ∈ closedNeighborSetOf G d := by
        rw [heq]
        exact (Classical.choose_spec (hdom s₂ hs₂)).2
      exact threeScattered_closedNeighbor_subsingleton hS d ⟨h1, hs₁⟩ ⟨h2, hs₂⟩)

/-- The subset `S_P = S \ N_G[P]` of vertices in a `3`-scattered set `S` not dominated by a partial
solution `P` (`main.tex:251`). -/
def undominatedThreeScattered [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S P : Finset V) : Finset V :=
  S.filter fun s ↦ s ∉ closedNeighborFinsetOfSet G P

/-- Membership in `undominatedThreeScattered G S P`. -/
@[simp]
theorem mem_undominatedThreeScattered_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S P : Finset V} {s : V} :
    s ∈ undominatedThreeScattered G S P ↔ s ∈ S ∧ s ∉ closedNeighborFinsetOfSet G P := by
  simp [undominatedThreeScattered]

/-- **3-Scattered Set Pruning Bound** (`main.tex:251-253`): if `S` is a `3`-scattered set, `P` is a
partial solution of size `ℓ = |P|`, and `S_P = S \ N_G[P]` satisfies `|P| + |S_P| > k` (i.e.
`|S_P| > k - ℓ`), then no dominating set `D` of size at most `k` contains `P`. -/
theorem no_dominatingSet_of_undominated_threeScattered_gt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S P : Finset V} {k : ℕ}
    (hS : IsThreeScattered G (S : Set V))
    (hgt : k < P.card + (undominatedThreeScattered G S P).card) :
    ¬ ∃ D : Finset V, P ⊆ D ∧ D.card ≤ k ∧ G.IsDominatingSet (D : Set V) := by
  classical
  rintro ⟨D, hPD, hDcard, hDdom⟩
  let SP := undominatedThreeScattered G S P
  have hdomNew : ∀ s ∈ SP, ∃ d ∈ D \ P, s ∈ closedNeighborSetOf G d := by
    intro s hsSP
    obtain ⟨_, hsnotP⟩ := mem_undominatedThreeScattered_iff.1 hsSP
    rcases SimpleGraph.isDominatingSet_iff.1 hDdom s with hsD | ⟨d, hdD, hadj⟩
    · refine ⟨s, Finset.mem_sdiff.2 ⟨hsD, fun hsP ↦ hsnotP ?_⟩, self_mem_closedNeighborSetOf G s⟩
      exact mem_closedNeighborFinsetOfSet_iff.2 (Or.inl hsP)
    · refine ⟨d, Finset.mem_sdiff.2 ⟨hdD, fun hdP ↦ hsnotP ?_⟩,
        (mem_closedNeighborSetOf G d s).2 (Or.inr hadj.symm)⟩
      exact mem_closedNeighborFinsetOfSet_iff.2 (Or.inr ⟨d, hdP, hadj⟩)
  have hcard : SP.card ≤ (D \ P).card := by
    refine Finset.card_le_card_of_injOn
      (fun s ↦ if hs : s ∈ SP then Classical.choose (hdomNew s hs) else s)
      (fun s hs ↦ by
        simp only [Finset.mem_coe] at hs ⊢
        simp only [hs, dite_true]
        exact (Classical.choose_spec (hdomNew s hs)).1)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        simp only [Finset.mem_coe] at hs₁ hs₂
        simp only [hs₁, hs₂, dite_true] at heq
        set d := Classical.choose (hdomNew s₁ hs₁)
        have h1 : s₁ ∈ closedNeighborSetOf G d := (Classical.choose_spec (hdomNew s₁ hs₁)).2
        have h2 : s₂ ∈ closedNeighborSetOf G d := by
          rw [heq]
          exact (Classical.choose_spec (hdomNew s₂ hs₂)).2
        exact threeScattered_closedNeighbor_subsingleton hS d
          ⟨h1, (mem_undominatedThreeScattered_iff.1 hs₁).1⟩
          ⟨h2, (mem_undominatedThreeScattered_iff.1 hs₂).1⟩)
  have hdiff : P.card + (D \ P).card = D.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hPD]
  change k < P.card + SP.card at hgt
  omega

/-- Pruning corollary for partial assignments (`main.tex:253`): if `σ` is a valid partial embedding
of a pattern `H` with `|V(H)| = k` into `G` and `|σ.dom| + |S \ N_G[σ.img]| > k`, then `σ` cannot
be extended to a dominating `H`-pattern. -/
theorem not_isExtendable_of_undominated_threeScattered_gt [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {S : Finset V}
    {σ : PartialAssignment W V} (hS : IsThreeScattered G (S : Set V))
    (hgt : Fintype.card W <
      σ.imgFinset.card + (undominatedThreeScattered G S σ.imgFinset).card) :
    ¬ σ.IsExtendable G H := by
  intro hext
  obtain ⟨τ, hτdom, hτext⟩ := PartialAssignment.isExtendable_iff.1 hext
  let D : Finset V := Finset.univ.image τ
  have hsub : σ.imgFinset ⊆ D := by
    intro v hv
    obtain ⟨u, hu⟩ := PartialAssignment.mem_imgFinset_iff.1 hv
    exact Finset.mem_image.2
      ⟨u, Finset.mem_univ u, PartialAssignment.extendsToEmb_iff.1 hτext u v hu⟩
  have hDcard : D.card ≤ Fintype.card W := by
    calc
      D.card ≤ (Finset.univ : Finset W).card := Finset.card_image_le
      _ = Fintype.card W := Finset.card_univ
  have hDcoe : (D : Set V) = Set.range τ := by
    ext v
    simp [D]
  have hDdom' : G.IsDominatingSet (D : Set V) := by
    rw [hDcoe]
    exact isDominatingPatternEmb_iff.1 hτdom
  exact no_dominatingSet_of_undominated_threeScattered_gt hS hgt ⟨D, hsub, hDcard, hDdom'⟩

/-- Greedy preprocessing algorithm computing a `3`-scattered set by scanning vertices in a given
list `order` (`main.tex:250`). -/
def greedyThreeScattered [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) : Finset V :=
  order.foldl
    (fun S v ↦
      if ∀ s ∈ S, Disjoint (closedNeighborFinsetOf G s) (closedNeighborFinsetOf G v) then
        insert v S
      else S)
    ∅

private lemma greedyThreeScattered_foldl_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (S₀ : Finset V)
    (hS₀ : IsThreeScattered G (S₀ : Set V)) :
    let R := l.foldl
      (fun S v ↦
        if ∀ s ∈ S, Disjoint (closedNeighborFinsetOf G s) (closedNeighborFinsetOf G v) then
          insert v S
        else S)
      S₀
    IsThreeScattered G (R : Set V) ∧ S₀ ⊆ R ∧
      ∀ v ∈ l, (∀ s ∈ R, Disjoint (closedNeighborFinsetOf G s) (closedNeighborFinsetOf G v)) →
        v ∈ R := by
  induction l generalizing S₀ with
  | nil =>
    exact ⟨hS₀, Finset.Subset.refl S₀, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons u rest ih =>
    simp only [List.foldl_cons]
    set S₁ : Finset V :=
      if ∀ s ∈ S₀, Disjoint (closedNeighborFinsetOf G s) (closedNeighborFinsetOf G u) then
        insert u S₀
      else S₀
    have hS₀S₁ : S₀ ⊆ S₁ := by
      dsimp [S₁]
      split_ifs
      · exact Finset.subset_insert u S₀
      · exact Finset.Subset.refl S₀
    have hS₁ : IsThreeScattered G (S₁ : Set V) := by
      dsimp [S₁]
      split_ifs with hu
      · rw [isThreeScattered_iff_pairwise_disjoint_closedNeighbor]
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact False.elim (hne rfl)
        · have hd := hu b hb
          rw [← coe_closedNeighborFinsetOf, ← coe_closedNeighborFinsetOf]
          exact (Finset.disjoint_coe.2 hd).symm
        · have hd := hu a ha
          rw [← coe_closedNeighborFinsetOf, ← coe_closedNeighborFinsetOf]
          exact Finset.disjoint_coe.2 hd
        · exact isThreeScattered_iff_pairwise_disjoint_closedNeighbor.1 hS₀ ha hb hne
      · exact hS₀
    obtain ⟨hRsc, hS₁R, hRmax⟩ := ih S₁ hS₁
    refine ⟨hRsc, Finset.Subset.trans hS₀S₁ hS₁R, fun v hv hfar ↦ ?_⟩
    rcases List.mem_cons.1 hv with rfl | hvrest
    · have hu0 : ∀ s ∈ S₀, Disjoint (closedNeighborFinsetOf G s) (closedNeighborFinsetOf G v) :=
        fun s hs ↦ hfar s (hS₁R (hS₀S₁ hs))
      have hvS₁ : v ∈ S₁ := by
        dsimp [S₁]
        split_ifs
        exact Finset.mem_insert_self v S₀
      exact hS₁R hvS₁
    · exact hRmax v hvrest hfar

/-- The greedy preprocessing step outputs a valid `3`-scattered set (`main.tex:250`). -/
theorem isThreeScattered_greedyThreeScattered [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (order : List V) :
    IsThreeScattered G (greedyThreeScattered G order : Set V) := by
  have hemp : IsThreeScattered G ((∅ : Finset V) : Set V) := by
    intro u hu
    simp at hu
  exact (greedyThreeScattered_foldl_spec G order ∅ hemp).1

/-- When `order` enumerates all vertices of `G`, `greedyThreeScattered G order` is inclusion-maximal
among `3`-scattered sets (`main.tex:250`). -/
theorem isMaximal_greedyThreeScattered [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {order : List V} (horder : ∀ v : V, v ∈ order) (v : V)
    (hfar : ∀ s ∈ greedyThreeScattered G order, (3 : ℕ∞) ≤ G.edist s v) :
    v ∈ greedyThreeScattered G order := by
  have hemp : IsThreeScattered G ((∅ : Finset V) : Set V) := by
    intro u hu
    simp at hu
  have hmax := (greedyThreeScattered_foldl_spec G order ∅ hemp).2.2 v (horder v)
  apply hmax
  intro s hs
  have hdisj := three_le_edist_iff_disjoint_closedNeighbor.1 (hfar s hs)
  rw [← coe_closedNeighborFinsetOf, ← coe_closedNeighborFinsetOf] at hdisj
  exact Finset.disjoint_coe.1 hdisj

end ThreeScatteredSet

end Papers.arxiv_2510_12232
