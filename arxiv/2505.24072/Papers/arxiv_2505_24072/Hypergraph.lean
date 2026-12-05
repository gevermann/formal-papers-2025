module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, "Code-based
   $[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$", arXiv:2505.24072,
   https://arxiv.org/abs/2505.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Papers.arxiv_2505_24072.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hypergraph and Graph $[k, 1]$-Avoiders

This module formalizes Subsection 3.1 of Benedek Kovács, *Code-based $[3,1]$-avoiders in finite
affine spaces $\mathrm{AG}(n,2)$* (`arXiv:2505.24072`), constructing basic $[k,1]$-avoiders in
$\mathrm{AG}(n, 2)$ from the independent sets of bounded-rank hypergraphs and simple graphs in
standard Lean axioms.

## Main declarations

* Hypergraph independent-set count and edge-flat avoider construction:
  `hypergraphIndepCount`, `hypergraphIndepCount_le`, `edgeFlat`, `isKFlat_edgeFlat`,
  `isKTAvoider_edgeFlat`, `hypergraphAvoiderSet`, `ncard_hypergraphAvoiderSet`,
  `isKTAvoider_hypergraphAvoiderSet`, `hypergraphAvoiderSet_isKTAvoider_and_ncard`,
  `prop_hypergraph_example`.
* Graph-to-hypergraph bridge and $[3, 1]$-avoiders from simple graphs:
  `graphToHypergraph`, `isStrongIndep_graphToHypergraph_iff`, `maxRank_graphToHypergraph_le`,
  `hypergraphIndepCount_graphToHypergraph`, `corollary_graph_avoider`.
* Concrete non-vacuity witness on a single-edge graph/hypergraph on `Fin 4`:
  `singleEdgeGraph4`, `singleEdgeHypergraph4`, `exists_nontrivial_hypergraph_avoider`.

## Source correspondence

* `main.tex`, Subsection 3.1 (Obtaining $[k,1]$-avoiders from
  hypergraphs):
  * Independent sets $i(H)$ and hypergraph rank $r(H)$: `hypergraphIndepCount`,
    `Hypergraph.IsStrongIndep`, `Hypergraph.maxRank`.
  * Proposition: `edgeFlat`, `isKFlat_edgeFlat`,
    `hypergraphAvoiderSet`, `ncard_hypergraphAvoiderSet`,
    `hypergraphAvoiderSet_isKTAvoider_and_ncard`, `prop_hypergraph_example`.
  * Graph corollary: `graphToHypergraph`, `isStrongIndep_graphToHypergraph_iff`,
    `maxRank_graphToHypergraph_le`, `hypergraphIndepCount_graphToHypergraph`,
    `corollary_graph_avoider`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_24072

open Set
open scoped Hypergraph

/-! ### 1. Strong independent sets and $i(H)$ -/

section HypergraphIndepCount

/-- The number $i(H)$ of strong independent sets of a hypergraph $H$ on vertex type
$\mathrm{Fin}\,n$, i.e., subsets $W \subseteq \mathrm{Fin}\,n$ containing no hyperedge
$e \in E(H)$. -/
def hypergraphIndepCount {n : ℕ} (H : Hypergraph (Fin n)) : ℕ :=
  {W : Set (Fin n) | H.IsStrongIndep W}.ncard

/-- Definitional formula for `hypergraphIndepCount`. -/
theorem hypergraphIndepCount_def {n : ℕ} (H : Hypergraph (Fin n)) :
    hypergraphIndepCount H = {W : Set (Fin n) | H.IsStrongIndep W}.ncard :=
  (rfl)

/-- The number of strong independent sets of a hypergraph on $\mathrm{Fin}\,n$ is at most
$2^n$. -/
theorem hypergraphIndepCount_le {n : ℕ} (H : Hypergraph (Fin n)) :
    hypergraphIndepCount H ≤ 2 ^ n := by
  classical
  rw [hypergraphIndepCount_def]
  calc {W : Set (Fin n) | H.IsStrongIndep W}.ncard
      ≤ (Set.univ : Set (Set (Fin n))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 2 ^ n := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end HypergraphIndepCount

/-! ### 2. Hyperedge flats and hypergraph avoider sets -/

section HypergraphAvoider

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- The affine subspace $F_e = \{x \in \mathbb{F}_2^n \mid \forall v \in e,\; x_v = 1\}$
associated with a vertex subset $e \subseteq \mathrm{Fin}\,n$. -/
def edgeFlat {n : ℕ} (e : Set (Fin n)) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∀ v ∈ e, x v = 1}
  smul_vsub_vadd_mem' := fun r x₁ x₂ x₃ hx₁ hx₂ hx₃ v hv ↦ by
    have h1 : x₁ v = 1 := hx₁ v hv
    have h2 : x₂ v = 1 := hx₂ v hv
    have h3 : x₃ v = 1 := hx₃ v hv
    simp [vsub_eq_sub, vadd_eq_add, h1, h2, h3]

/-- Definitional carrier formula for `edgeFlat`. -/
theorem edgeFlat_def {n : ℕ} (e : Set (Fin n)) :
    (edgeFlat e : Set (Fin n → ZMod 2)) = {x | ∀ v ∈ e, x v = 1} :=
  (rfl)

/-- Membership characterization for `edgeFlat`. -/
@[simp, grind =]
theorem mem_edgeFlat_iff {n : ℕ} (e : Set (Fin n)) (x : Fin n → ZMod 2) :
    x ∈ edgeFlat e ↔ ∀ v ∈ e, x v = 1 :=
  (Iff.rfl)

/-- For any $e \subseteq \mathrm{Fin}\,n$, `edgeFlat e` is an $(n - \lvert e\rvert)$-flat in
$\mathbb{F}_2^n$. -/
theorem isKFlat_edgeFlat {n : ℕ} (e : Set (Fin n)) :
    IsKFlat (n - e.ncard) (edgeFlat e) := by
  classical
  let x₀ : Fin n → ZMod 2 := fun _ ↦ 1
  have hx₀ : x₀ ∈ edgeFlat e := fun _ _ ↦ rfl
  let eqv : (edgeFlat e).direction ≃ₗ[ZMod 2] ({v : Fin n // v ∉ e} → ZMod 2) :=
    { toFun := fun w v ↦ w.1 v.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun v ↦ if hv : v ∉ e then g ⟨v, hv⟩ else 0, by
          rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀, vadd_eq_add]
          intro v hv
          simp [x₀, hv]⟩
      left_inv := fun w ↦ by
        ext v
        have hw : w.1 +ᵥ x₀ ∈ edgeFlat e :=
          AffineSubspace.vadd_mem_of_mem_direction w.2 hx₀
        by_cases hv : v ∈ e
        · have hv1 : w.1 v + 1 = 1 := by simpa [x₀, vadd_eq_add] using hw v hv
          have hv0 : w.1 v = 0 := add_eq_right.mp hv1
          simp [hv, hv0]
        · simp [hv]
      right_inv := fun g ↦ by ext v; simp [v.2] }
  rw [isKFlat_iff]
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Any subset $e \subseteq \mathrm{Fin}\,n$ with $\lvert e\rvert \le k - 1$ ($k \ge 1$) yields an
edge flat `edgeFlat e` that is a $[k, 1]$-avoider in $\mathbb{F}_2^n$. -/
theorem isKTAvoider_edgeFlat {n k : ℕ} (hk : 1 ≤ k) {e : Set (Fin n)} (he : e.ncard ≤ k - 1) :
    IsKTAvoider k 1 (edgeFlat e : Set (Fin n → ZMod 2)) := by
  by_cases hkn : k ≤ n
  · have hd : n - k + 1 ≤ n - e.ncard := by omega
    have hcov := isKFlat_subset_iUnion_of_le hd (isKFlat_edgeFlat e)
    choose F hF_flat hx_mem hF_sub using hcov
    have heq : (edgeFlat e : Set (Fin n → ZMod 2)) =
        ⋃ p : ↥(edgeFlat e : Set (Fin n → ZMod 2)), (F p.1 p.2 : Set (Fin n → ZMod 2)) := by
      ext y
      constructor
      · intro hy
        exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem y hy⟩
      · intro hy
        rcases Set.mem_iUnion.mp hy with ⟨p, hp⟩
        exact hF_sub p.1 p.2 hp
    rw [heq]
    exact basic_avoider_iUnion_flats hk hkn fun p ↦ hF_flat p.1 p.2
  · rw [isKTAvoider_iff_forall]
    intro F hF
    exact absurd hF.le_dim hkn

/-- The $[k, 1]$-avoider $S_H = \bigcup_{e \in E(H)} F_e \subseteq \mathbb{F}_2^n$ associated
with a hypergraph $H$ on $\mathrm{Fin}\,n$. -/
def hypergraphAvoiderSet {n : ℕ} (H : Hypergraph (Fin n)) : Set (Fin n → ZMod 2) :=
  ⋃ e ∈ E(H), (edgeFlat e : Set (Fin n → ZMod 2))

/-- Definitional formula for `hypergraphAvoiderSet`. -/
theorem hypergraphAvoiderSet_def {n : ℕ} (H : Hypergraph (Fin n)) :
    hypergraphAvoiderSet H = ⋃ e ∈ E(H), (edgeFlat e : Set (Fin n → ZMod 2)) :=
  (rfl)

/-- Membership characterization for `hypergraphAvoiderSet`. -/
@[simp, grind =]
theorem mem_hypergraphAvoiderSet_iff {n : ℕ} (H : Hypergraph (Fin n)) (x : Fin n → ZMod 2) :
    x ∈ hypergraphAvoiderSet H ↔ ∃ e ∈ E(H), ∀ v ∈ e, x v = 1 := by
  simp [hypergraphAvoiderSet]

private def complHypergraphAvoiderEquiv {n : ℕ} (H : Hypergraph (Fin n)) :
    ↥(hypergraphAvoiderSet H)ᶜ ≃ {W : Set (Fin n) | H.IsStrongIndep W} where
  toFun x := ⟨{v : Fin n | x.1 v = 1}, fun e he hsub ↦
    x.2 ((mem_hypergraphAvoiderSet_iff H x.1).mpr ⟨e, he, fun v hv ↦ hsub hv⟩)⟩
  invFun W := ⟨Set.indicator W.1 (1 : Fin n → ZMod 2), fun hx ↦ by
    rcases (mem_hypergraphAvoiderSet_iff H _).mp hx with ⟨e, he, hval⟩
    refine W.2 e he fun v hv ↦ ?_
    by_contra hvW
    have h1 := hval v hv
    rw [Set.indicator_of_notMem hvW] at h1
    exact zero_ne_one h1⟩
  left_inv x := Subtype.ext <| by
    ext v
    dsimp only
    rcases zmod2_eq_zero_or_one (x.1 v) with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0]
    · rw [Set.indicator_of_mem (by simp [h1]), Pi.one_apply, h1]
  right_inv W := Subtype.ext <| by
    ext v
    dsimp only
    by_cases hv : v ∈ W.1
    · simp [hv]
    · simp [hv]

/-- The cardinality of `hypergraphAvoiderSet H` equals $2^n - i(H)$, established via the
characteristic-vector bijection between `(hypergraphAvoiderSet H)ᶜ` and the strong independent
sets of `H`. -/
theorem ncard_hypergraphAvoiderSet {n : ℕ} (H : Hypergraph (Fin n)) :
    (hypergraphAvoiderSet H).ncard = 2 ^ n - hypergraphIndepCount H := by
  have hcompl : (hypergraphAvoiderSet H)ᶜ.ncard = hypergraphIndepCount H := by
    rw [hypergraphIndepCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (complHypergraphAvoiderEquiv H)
  have hsum := Set.ncard_add_ncard_compl (hypergraphAvoiderSet H) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcompl] at hsum
  omega

/-- If `H.maxRank ≤ k - 1` ($k \ge 1$), then `hypergraphAvoiderSet H` is a $[k, 1]$-avoider in
$\mathbb{F}_2^n$. -/
theorem isKTAvoider_hypergraphAvoiderSet {n k : ℕ} (hk : 1 ≤ k) {H : Hypergraph (Fin n)}
    (hr : H.maxRank ≤ k - 1) : IsKTAvoider k 1 (hypergraphAvoiderSet H) := by
  have hunion : hypergraphAvoiderSet H = ⋃ e : E(H), (edgeFlat e.1 : Set (Fin n → ZMod 2)) := by
    ext x
    simp [hypergraphAvoiderSet]
  rw [hunion]
  refine isKTAvoider_one_iUnion fun e ↦ isKTAvoider_edgeFlat hk ?_
  exact (Hypergraph.le_maxRank_of_mem (Set.toFinite E(H)) e.2).trans hr

/-- Explicit form of the hypergraph construction: for $k \ge 3$ and a hypergraph $H$ on
$\mathrm{Fin}\,n$ with $r(H) \le k - 1$, `hypergraphAvoiderSet H` is a $[k, 1]$-avoider of
cardinality $2^n - i(H)$. -/
theorem hypergraphAvoiderSet_isKTAvoider_and_ncard {n k : ℕ} (hk : 3 ≤ k)
    (H : Hypergraph (Fin n)) (hr : H.maxRank ≤ k - 1) :
    IsKTAvoider k 1 (hypergraphAvoiderSet H) ∧
      (hypergraphAvoiderSet H).ncard = 2 ^ n - hypergraphIndepCount H :=
  ⟨isKTAvoider_hypergraphAvoiderSet (by omega) hr, ncard_hypergraphAvoiderSet H⟩

/-- For any $k \ge 3$ and any hypergraph $H$ on $\mathrm{Fin}\,n$ with maximum rank
$r(H) \le k - 1$, there exists a $[k, 1]$-avoider $S \subseteq \mathbb{F}_2^n$ with
$\lvert S\rvert = 2^n - i(H)$. -/
theorem prop_hypergraph_example {n k : ℕ} (hk : 3 ≤ k) (H : Hypergraph (Fin n))
    (hr : H.maxRank ≤ k - 1) :
    ∃ S : Set (Fin n → ZMod 2),
      IsKTAvoider k 1 S ∧ S.ncard = 2 ^ n - hypergraphIndepCount H :=
  ⟨hypergraphAvoiderSet H, hypergraphAvoiderSet_isKTAvoider_and_ncard hk H hr⟩

end HypergraphAvoider

/-! ### 3. Simple graphs as hypergraphs and $[3, 1]$-avoiders -/

section GraphAvoider

/-- View a simple graph `G` on `V` as a `2`-uniform hypergraph with vertex set `Set.univ` and
hyperedges `{u, v}` corresponding to edges `G.Adj u v`. -/
def graphToHypergraph {V : Type*} (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ u v, G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `graphToHypergraph G` is `Set.univ`. -/
@[simp]
theorem graphToHypergraph_vertexSet {V : Type*} (G : SimpleGraph V) :
    V(graphToHypergraph G) = Set.univ :=
  (rfl)

/-- Definitional edge-set formula for `graphToHypergraph G`. -/
theorem graphToHypergraph_edgeSet {V : Type*} (G : SimpleGraph V) :
    E(graphToHypergraph G) = {e | ∃ u v, G.Adj u v ∧ e = {u, v}} :=
  (rfl)

/-- Membership characterization for hyperedges of `graphToHypergraph G`. -/
@[simp, grind =]
theorem mem_graphToHypergraph_edgeSet_iff {V : Type*} (G : SimpleGraph V) (e : Set V) :
    e ∈ E(graphToHypergraph G) ↔ ∃ u v, G.Adj u v ∧ e = {u, v} :=
  (Iff.rfl)

/-- A pair `{u, v}` is a hyperedge of `graphToHypergraph G` if and only if `G.Adj u v`. -/
theorem pair_mem_graphToHypergraph_edgeSet_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    {u, v} ∈ E(graphToHypergraph G) ↔ G.Adj u v := by
  refine ⟨?_, fun h ↦ ⟨u, v, h, rfl⟩⟩
  rintro ⟨u', v', hadj, heq⟩
  have huv : u ≠ v := by
    rintro rfl
    have hu' : u' = u := by simpa [← heq] using Set.mem_insert u' {v'}
    have hv' : v' = u := by
      simpa [← heq] using Set.mem_insert_of_mem u' (Set.mem_singleton v')
    rw [hu', hv'] at hadj
    exact G.loopless.irrefl u hadj
  have hu : u = u' ∨ u = v' := by simpa [heq] using Set.mem_insert u {v}
  have hv : v = u' ∨ v = v' := by
    simpa [heq] using Set.mem_insert_of_mem u (Set.mem_singleton v)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hadj
  · exact hadj.symm
  · exact absurd rfl huv

/-- Strong independent sets of `graphToHypergraph G` coincide with independent sets of `G`. -/
theorem isStrongIndep_graphToHypergraph_iff {V : Type*} (G : SimpleGraph V) (W : Set V) :
    (graphToHypergraph G).IsStrongIndep W ↔ G.IsIndepSet W := by
  rw [Hypergraph.isStrongIndep_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv huv hadj
    exact h {u, v} ⟨u, v, hadj, rfl⟩ (Set.pair_subset hu hv)
  · rintro h e ⟨u, v, hadj, rfl⟩ hsub
    have hu : u ∈ W := hsub (Set.mem_insert u {v})
    have hv : v ∈ W := hsub (Set.mem_insert_of_mem u (Set.mem_singleton v))
    exact h hu hv (G.ne_of_adj hadj) hadj

/-- Every hyperedge of `graphToHypergraph G` has cardinality `2`, so its maximum rank is at most
`2`. -/
theorem maxRank_graphToHypergraph_le {V : Type*} (G : SimpleGraph V) :
    (graphToHypergraph G).maxRank ≤ 2 := by
  rw [Hypergraph.maxRank_def]
  refine csSup_le' ?_
  rintro k ⟨e, ⟨u, v, hadj, rfl⟩, rfl⟩
  rw [Set.ncard_pair (G.ne_of_adj hadj)]

/-- For any simple graph `G` on `Fin n`, `hypergraphIndepCount (graphToHypergraph G)` equals the
Merrifield–Simmons index `G.merrifieldSimmonsIndex`. -/
theorem hypergraphIndepCount_graphToHypergraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    hypergraphIndepCount (graphToHypergraph G) = G.merrifieldSimmonsIndex := by
  classical
  rw [hypergraphIndepCount_def, SimpleGraph.merrifieldSimmonsIndex_def, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  have hset : {W : Set (Fin n) | (graphToHypergraph G).IsStrongIndep W} =
      {W : Set (Fin n) | G.IsIndepSet W} := by
    ext W
    exact isStrongIndep_graphToHypergraph_iff G W
  rw [hset]
  refine Nat.card_congr ?_
  exact
    { toFun := fun W ↦ ⟨(Set.toFinite W.1).toFinset,
        (G.mem_indepFinsets _).mpr (by rw [Set.Finite.coe_toFinset]; exact W.2)⟩
      invFun := fun I ↦ ⟨(I.1 : Set (Fin n)), (G.mem_indepFinsets I.1).mp I.2⟩
      left_inv := fun W ↦ Subtype.ext (by ext v; simp)
      right_inv := fun I ↦ Subtype.ext (by ext v; simp) }

/-- For any simple graph $G$ on $\mathrm{Fin}\,n$, there exists a $[3, 1]$-avoider
$S \subseteq \mathbb{F}_2^n$ with $\lvert S\rvert = 2^n - i(G)$. -/
theorem corollary_graph_avoider {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Set (Fin n → ZMod 2),
      IsKTAvoider 3 1 S ∧ S.ncard = 2 ^ n - G.merrifieldSimmonsIndex := by
  have h := prop_hypergraph_example (n := n) (k := 3) (le_refl 3) (graphToHypergraph G)
    (maxRank_graphToHypergraph_le G)
  simpa [hypergraphIndepCount_graphToHypergraph] using h

end GraphAvoider

/-! ### 4. Concrete non-vacuity witness on `Fin 4` -/

section NonVacuity

/-- Simple graph on `Fin 4` with a single edge between `0` and `1`. -/
def singleEdgeGraph4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun u v h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Adjacency characterization for `singleEdgeGraph4`. -/
@[simp, grind =]
theorem singleEdgeGraph4_adj (u v : Fin 4) :
    singleEdgeGraph4.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
  (Iff.rfl)

/-- Hypergraph on `Fin 4` with vertex set `Set.univ` and single hyperedge `{0, 1}`. -/
def singleEdgeHypergraph4 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `singleEdgeHypergraph4` is `Set.univ`. -/
@[simp]
theorem singleEdgeHypergraph4_vertexSet : V(singleEdgeHypergraph4) = Set.univ :=
  (rfl)

/-- The edge set of `singleEdgeHypergraph4` is `{{0, 1}}`. -/
@[simp]
theorem singleEdgeHypergraph4_edgeSet : E(singleEdgeHypergraph4) = {{0, 1}} :=
  (rfl)

/-- `graphToHypergraph singleEdgeGraph4` coincides with `singleEdgeHypergraph4`. -/
theorem graphToHypergraph_singleEdgeGraph4 :
    graphToHypergraph singleEdgeGraph4 = singleEdgeHypergraph4 := by
  ext e
  · simp
  · simp only [mem_graphToHypergraph_edgeSet_iff, singleEdgeGraph4_adj,
      singleEdgeHypergraph4_edgeSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
      · rfl
      · exact Set.pair_comm 1 0
    · rintro rfl
      exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩

/-- `hypergraphAvoiderSet singleEdgeHypergraph4` coincides with `quarterSpace4`. -/
theorem hypergraphAvoiderSet_singleEdgeHypergraph4_eq :
    hypergraphAvoiderSet singleEdgeHypergraph4 = (quarterSpace4 : Set (Fin 4 → ZMod 2)) := by
  ext x
  simp only [mem_hypergraphAvoiderSet_iff, singleEdgeHypergraph4_edgeSet,
    Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff, forall_eq_or_imp, forall_eq,
    SetLike.mem_coe, mem_quarterSpace4_iff]

/-- The maximum rank of `singleEdgeHypergraph4` is `2`. -/
theorem maxRank_singleEdgeHypergraph4 : singleEdgeHypergraph4.maxRank = 2 := by
  have himg : Set.ncard '' E(singleEdgeHypergraph4) = {2} := by
    rw [singleEdgeHypergraph4_edgeSet, Set.image_singleton, Set.ncard_pair (by decide)]
  rw [Hypergraph.maxRank_def, himg, csSup_singleton]

/-- The strong independent-set count of `singleEdgeHypergraph4` is `12`. -/
theorem hypergraphIndepCount_singleEdgeHypergraph4 :
    hypergraphIndepCount singleEdgeHypergraph4 = 12 := by
  have hncard := ncard_hypergraphAvoiderSet singleEdgeHypergraph4
  rw [hypergraphAvoiderSet_singleEdgeHypergraph4_eq, ncard_quarterSpace4] at hncard
  have hle := hypergraphIndepCount_le singleEdgeHypergraph4
  omega

/-- The Merrifield–Simmons index of `singleEdgeGraph4` is `12`. -/
theorem singleEdgeGraph4_merrifieldSimmonsIndex :
    singleEdgeGraph4.merrifieldSimmonsIndex = 12 := by
  rw [← hypergraphIndepCount_graphToHypergraph, graphToHypergraph_singleEdgeGraph4,
    hypergraphIndepCount_singleEdgeHypergraph4]

/-- Concrete non-vacuity witness: on `singleEdgeHypergraph4` (a $2$-rank hypergraph on `Fin 4`
corresponding to `singleEdgeGraph4`), `hypergraphAvoiderSet singleEdgeHypergraph4` is nonempty,
proper, a $[3, 1]$-avoider, and has cardinality $2^4 - 12 = 4$. -/
theorem exists_nontrivial_hypergraph_avoider :
    (hypergraphAvoiderSet singleEdgeHypergraph4).Nonempty ∧
      hypergraphAvoiderSet singleEdgeHypergraph4 ≠ Set.univ ∧
      IsKTAvoider 3 1 (hypergraphAvoiderSet singleEdgeHypergraph4) ∧
      (hypergraphAvoiderSet singleEdgeHypergraph4).ncard = 4 := by
  have hspec := hypergraphAvoiderSet_isKTAvoider_and_ncard (n := 4) (k := 3) (le_refl 3)
    singleEdgeHypergraph4 (by rw [maxRank_singleEdgeHypergraph4])
  rw [hypergraphIndepCount_singleEdgeHypergraph4] at hspec
  refine ⟨?_, ?_, hspec.1, hspec.2⟩
  · rw [hypergraphAvoiderSet_singleEdgeHypergraph4_eq]
    exact isKFlat_quarterSpace4.nonempty
  · intro h
    have h0 : (0 : Fin 4 → ZMod 2) ∈ quarterSpace4 := by
      change (0 : Fin 4 → ZMod 2) ∈ (quarterSpace4 : Set (Fin 4 → ZMod 2))
      rw [← hypergraphAvoiderSet_singleEdgeHypergraph4_eq, h]
      trivial
    exact zero_ne_one ((mem_quarterSpace4_iff _).mp h0).1

end NonVacuity

end Papers.arxiv_2505_24072
