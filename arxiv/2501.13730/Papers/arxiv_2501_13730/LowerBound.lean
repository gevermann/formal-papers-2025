/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2501_13730.CombinatorialEmbedding

import PaperLib.Combinatorics.EdgeColoring.Vizing
import PaperLib.Combinatorics.SimpleGraph.HammingBurning
import Mathlib.Data.Nat.Log
import Papers.arxiv_2501_13730.BoxPermutation

/-!
# Minor-Universality Lower Bounds for Product Graphs and Hypercubes

This module formalizes the minor-universality lower bounds for products of finite connected graphs
and binary hypercubes from `main.tex`:

1. **Matching graphs (`SimpleGraph.IsMatchingGraph`)**: simple graphs in which every vertex has at
   most one neighbor, equivalent to maximum degree at most $1$ for locally finite graphs.
2. **Piecewise embeddings (`SimpleGraph.HasPiecewiseEmbeddingOn`,
   `SimpleGraph.HasPiecewiseEmbedding`)**: injective vertex maps together with $N$-piece edge walks
   whose $i$-th pieces are pairwise vertex-disjoint for non-adjacent edges.
3. **Step 1 (`SimpleGraph.hasPiecewiseEmbeddingOn_boxProd_piBoxProd`)**: using the box
   permutation decomposition into $2n - 1$ one-dimensional permutations (for $n \ge 1$), every
   matching graph with an injective vertex placement in $P_0 = \square_{i : \mathrm{Fin}\,n} G_i$
   admits a $(6n - 3)$-piecewise embedding into $P_1 = H_k \mathbin{\square} P_0$.
4. **Step 2 (`hasCombinatorialEmbeddingOn_cycleGraph_boxProd_of_hasPiecewiseEmbeddingOn`,
   `SimpleGraph.hasCombinatorialEmbeddingOn_cycleGraph_boxProd_piBoxProd`)**: lifting any
   $N$-piecewise embedding into $Y$ to a combinatorial embedding into $C_{N+1} \mathbin{\square} Y$,
   yielding combinatorial embeddings of matching graphs into
   $P_2 = C_{6n - 2} \mathbin{\square} P_1$.
5. **Step 3 (`SimpleGraph.isMinor_product_of_degree_le_three`)**: via simple subdivisions and
   Vizing's $4$-edge-coloring theorem for graphs of maximum degree at most $3$, every finite graph
   of maximum degree at most $3$ with at most $\frac{1}{4}\prod_i |V_i|$ vertices is a minor of
   $P_3 = H_4 \mathbin{\square} P_2$ (for $n \ge 1$).
6. **Reduction and product-graph minor-universality (`SimpleGraph.exists_degree_le_three_isMinor`,
   `SimpleGraph.isMinorUniversal_product_lower_bound`)**: splitting every finite graph without
   isolated vertices into a minor-supergraph of maximum degree at most $3$ on $2|E|$ vertices,
   deducing that for $n \ge 1$, $H_4 \mathbin{\square} C_{6n - 2} \mathbin{\square} H_k
   \mathbin{\square} \square_i G_i$ is $\frac{1}{16}\prod_i |V_i|$-minor-universal.
7. **Hypercube minor-universality lower bound (`SimpleGraph.cycleGraph_isMinor_cycleGraph_of_le`,
   `SimpleGraph.cycleGraph_isMinor_hypercubeGraph`, `SimpleGraph.hypercubeGraph_isMinor_of_le`,
   `SimpleGraph.exists_const_isMinorUniversal_hypercubeGraph`)**: realizing every cycle $C_m$ with
   $3 \le m \le 2^r$ as a minor of $Q_r$ (for $r \ge 2$) and deducing that there exists an absolute
   constant $c > 0$ such that $Q_d$ is $c \cdot (2^d / d)$-minor-universal for all $d \ge 1$.

## Main declarations

* `SimpleGraph.IsMatchingGraph`, `SimpleGraph.isMatchingGraph_def`,
  `SimpleGraph.isMatchingGraph_iff`, `SimpleGraph.isMatchingGraph_iff_degree_le_one`.
* `SimpleGraph.HasPiecewiseEmbeddingOn`, `SimpleGraph.hasPiecewiseEmbeddingOn_def`,
  `SimpleGraph.hasPiecewiseEmbeddingOn_iff`, `SimpleGraph.HasPiecewiseEmbedding`,
  `SimpleGraph.hasPiecewiseEmbedding_def`, `SimpleGraph.hasPiecewiseEmbedding_iff`.
* `SimpleGraph.hasPiecewiseEmbeddingOn_boxProd_piBoxProd`.
* `SimpleGraph.hasCombinatorialEmbeddingOn_cycleGraph_boxProd_of_hasPiecewiseEmbeddingOn`,
  `SimpleGraph.hasCombinatorialEmbeddingOn_cycleGraph_boxProd_piBoxProd`.
* `SimpleGraph.isMinor_product_of_degree_le_three`.
* `SimpleGraph.exists_degree_le_three_isMinor`,
  `SimpleGraph.isMinorUniversal_product_lower_bound`.
* `SimpleGraph.cycleGraph_isMinor_cycleGraph_of_le`,
  `SimpleGraph.cycleGraph_isMinor_hypercubeGraph`, `SimpleGraph.hypercubeGraph_isMinor_of_le`,
  `SimpleGraph.exists_const_isMinorUniversal_hypercubeGraph`.

## Source correspondence

Corresponds to `main.tex`:

* `\label{sec: Introduction}` (matching graph notation) — `SimpleGraph.IsMatchingGraph`,
  `SimpleGraph.isMatchingGraph_iff_degree_le_one`.
* `\label{thm: minors in hypercube}` (lower bound) —
  `SimpleGraph.exists_const_isMinorUniversal_hypercubeGraph`.
* `\label{thm: product graph minor-universality}` (part 1) and
  `\label{thm: generalized lower bound}` — `SimpleGraph.isMinorUniversal_product_lower_bound`.
* `\label{thm: reduced lower bound}` — `SimpleGraph.isMinor_product_of_degree_le_three`.
* `\label{sec: Lower bound - minors in the hypercube}` (reduction, piecewise embeddings, and cycle
  minors in hypercubes) — `SimpleGraph.exists_degree_le_three_isMinor`,
  `SimpleGraph.HasPiecewiseEmbeddingOn`, `SimpleGraph.HasPiecewiseEmbedding`,
  `SimpleGraph.hasCombinatorialEmbeddingOn_cycleGraph_boxProd_of_hasPiecewiseEmbeddingOn`,
  `SimpleGraph.cycleGraph_isMinor_cycleGraph_of_le`,
  `SimpleGraph.cycleGraph_isMinor_hypercubeGraph`, `SimpleGraph.hypercubeGraph_isMinor_of_le`.
* `\label{lemma: step 1}` — `SimpleGraph.hasPiecewiseEmbeddingOn_boxProd_piBoxProd`.
* `\label{lemma: step 2}` —
  `SimpleGraph.hasCombinatorialEmbeddingOn_cycleGraph_boxProd_piBoxProd`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13730

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### 1. Matching graphs -/

section MatchingGraph

variable {V : Type*}

/-- A simple graph `G` is a *matching graph* if every vertex has at most one neighbor. -/
def IsMatchingGraph (G : SimpleGraph V) : Prop :=
  ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂

/-- Definitional expansion of `SimpleGraph.IsMatchingGraph`. -/
lemma isMatchingGraph_def (G : SimpleGraph V) :
    IsMatchingGraph G = ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := rfl

@[simp, grind =]
lemma isMatchingGraph_iff (G : SimpleGraph V) :
    IsMatchingGraph G ↔ ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂ := Iff.rfl

/-- A locally finite simple graph is a matching graph if and only if every vertex has degree at
most `1`. -/
theorem isMatchingGraph_iff_degree_le_one (G : SimpleGraph V) [G.LocallyFinite] :
    IsMatchingGraph G ↔ ∀ v : V, G.degree v ≤ 1 := by
  constructor
  · intro hG v
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    exact hG v w₁ w₂ ((mem_neighborFinset G v w₁).mp hw₁) ((mem_neighborFinset G v w₂).mp hw₂)
  · intro hdeg v w₁ w₂ h₁ h₂
    have hcard : (G.neighborFinset v).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree]
      exact hdeg v
    exact Finset.card_le_one.mp hcard w₁ ((mem_neighborFinset G v w₁).mpr h₁)
      w₂ ((mem_neighborFinset G v w₂).mpr h₂)

end MatchingGraph

/-! ### 2. Piecewise embeddings -/

section PiecewiseEmbedding

variable {V W : Type*}

/-- An `N`-piecewise embedding of a simple graph `G` on `V` into a simple graph `Y` on `W` with
prescribed vertex placement `f : V → W`: `f` is injective, and each edge `e` of `G` has `N + 1`
waypoints `p e : Fin (N + 1) → W` whose outer endpoints match `Sym2.map f e.1` together with `N`
connecting walks `γ e i : Y.Walk (p e i.castSucc) (p e i.succ)` such that for any two non-adjacent
edges `e₁, e₂` and every index `i : Fin N`, the walks `γ e₁ i` and `γ e₂ i` are vertex-disjoint. -/
def HasPiecewiseEmbeddingOn (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) (f : V → W) : Prop :=
  Function.Injective f ∧
    ∃ (p : G.edgeSet → Fin (N + 1) → W)
      (γ : ∀ (e : G.edgeSet) (i : Fin N), Y.Walk (p e i.castSucc) (p e i.succ)),
      (∀ e : G.edgeSet, s(p e 0, p e (Fin.last N)) = Sym2.map f e.1) ∧
      (∀ (e₁ e₂ : G.edgeSet), (∀ v : V, ¬ (v ∈ e₁.1 ∧ v ∈ e₂.1)) →
        ∀ i : Fin N, ∀ y : W, y ∈ (γ e₁ i).support → y ∉ (γ e₂ i).support)

/-- Definitional expansion of `SimpleGraph.HasPiecewiseEmbeddingOn`. -/
lemma hasPiecewiseEmbeddingOn_def (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) (f : V → W) :
    HasPiecewiseEmbeddingOn G N Y f =
      (Function.Injective f ∧
        ∃ (p : G.edgeSet → Fin (N + 1) → W)
          (γ : ∀ (e : G.edgeSet) (i : Fin N), Y.Walk (p e i.castSucc) (p e i.succ)),
          (∀ e : G.edgeSet, s(p e 0, p e (Fin.last N)) = Sym2.map f e.1) ∧
          (∀ (e₁ e₂ : G.edgeSet), (∀ v : V, ¬ (v ∈ e₁.1 ∧ v ∈ e₂.1)) →
            ∀ i : Fin N, ∀ y : W, y ∈ (γ e₁ i).support → y ∉ (γ e₂ i).support)) := rfl

@[simp, grind =]
lemma hasPiecewiseEmbeddingOn_iff (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) (f : V → W) :
    HasPiecewiseEmbeddingOn G N Y f ↔
      Function.Injective f ∧
        ∃ (p : G.edgeSet → Fin (N + 1) → W)
          (γ : ∀ (e : G.edgeSet) (i : Fin N), Y.Walk (p e i.castSucc) (p e i.succ)),
          (∀ e : G.edgeSet, s(p e 0, p e (Fin.last N)) = Sym2.map f e.1) ∧
          (∀ (e₁ e₂ : G.edgeSet), (∀ v : V, ¬ (v ∈ e₁.1 ∧ v ∈ e₂.1)) →
            ∀ i : Fin N, ∀ y : W, y ∈ (γ e₁ i).support → y ∉ (γ e₂ i).support) := Iff.rfl

/-- A simple graph `G` has an `N`-piecewise embedding into `Y` if there exists a vertex map
`f : V → W` admitting an `N`-piecewise embedding of `G` into `Y`. -/
def HasPiecewiseEmbedding (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) : Prop :=
  ∃ f : V → W, HasPiecewiseEmbeddingOn G N Y f

/-- Definitional expansion of `SimpleGraph.HasPiecewiseEmbedding`. -/
lemma hasPiecewiseEmbedding_def (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) :
    HasPiecewiseEmbedding G N Y = ∃ f : V → W, HasPiecewiseEmbeddingOn G N Y f := rfl

@[simp, grind =]
lemma hasPiecewiseEmbedding_iff (G : SimpleGraph V) (N : ℕ) (Y : SimpleGraph W) :
    HasPiecewiseEmbedding G N Y ↔ ∃ f : V → W, HasPiecewiseEmbeddingOn G N Y f := Iff.rfl

end PiecewiseEmbedding

/-! ### 3. Step 1: Piecewise embedding of matching graphs -/

section Step1

private def walkBoxLeft {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    {a b : V₁} (w : G₁.Walk a b) (y : V₂) : (G₁ □ G₂).Walk (a, y) (b, y) :=
  w.map { toFun := fun x ↦ (x, y), map_rel' := fun h ↦ boxProd_adj.mpr (Or.inl ⟨h, rfl⟩) }

private lemma snd_eq_of_mem_support_walkBoxLeft {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) {a b : V₁} (w : G₁.Walk a b) (y : V₂)
    {z : V₁ × V₂} (hz : z ∈ (walkBoxLeft G₂ w y).support) : z.2 = y := by
  rw [walkBoxLeft, Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨x, _, hxz⟩
  exact congrArg Prod.snd hxz.symm

private def walkBoxRight {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    (x : V₁) {a b : V₂} (w : G₂.Walk a b) : (G₁ □ G₂).Walk (x, a) (x, b) :=
  w.map { toFun := fun y ↦ (x, y), map_rel' := fun h ↦ boxProd_adj.mpr (Or.inr ⟨h, rfl⟩) }

private lemma fst_eq_of_mem_support_walkBoxRight {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    {G₂ : SimpleGraph V₂} (x : V₁) {a b : V₂} (w : G₂.Walk a b)
    {z : V₁ × V₂} (hz : z ∈ (walkBoxRight G₁ x w).support) : z.1 = x := by
  rw [walkBoxRight, Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨y, _, hyz⟩
  exact congrArg Prod.fst hyz.symm

private lemma snd_mem_support_of_mem_support_walkBoxRight {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    {G₂ : SimpleGraph V₂} (x : V₁) {a b : V₂} (w : G₂.Walk a b)
    {z : V₁ × V₂} (hz : z ∈ (walkBoxRight G₁ x w).support) : z.2 ∈ w.support := by
  rw [walkBoxRight, Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨y, hy, hyz⟩
  have : z.2 = y := congrArg Prod.snd hyz.symm
  rwa [this]

private noncomputable def walkPiBoxCoord {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (j : ι) (hGj : (G j).Connected)
    (x y : ∀ i, V i) (hagree : ∀ i, i ≠ j → x i = y i) : (piBoxProd G).Walk x y :=
  let q : (G j).Walk (x j) (y j) := (hGj.preconnected (x j) (y j)).some
  let φ : G j →g piBoxProd G :=
    { toFun := Function.update x j
      map_rel' := fun {a b} hab ↦ by
        rw [piBoxProd_adj]
        exact ⟨j, by simpa using hab, fun i hi ↦ by simp [Function.update_of_ne hi]⟩ }
  have hx : φ (x j) = x := Function.update_eq_self j x
  have hy : φ (y j) = y := funext fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp [φ]
    · simpa [φ, Function.update_of_ne hij] using hagree i hij
  (q.map φ).copy hx hy

private lemma coord_eq_of_mem_support_walkPiBoxCoord {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (j : ι) (hGj : (G j).Connected)
    (x y : ∀ i, V i) (hagree : ∀ i, i ≠ j → x i = y i)
    {z : ∀ i, V i} (hz : z ∈ (walkPiBoxCoord j hGj x y hagree).support)
    {i : ι} (hij : i ≠ j) : z i = x i := by
  rw [walkPiBoxCoord, Walk.support_copy, Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨a, _, rfl⟩
  exact Function.update_of_ne hij a x

private lemma exists_perm_of_isMatchingGraph {U X : Type*} {Γ : SimpleGraph U}
    (hΓ : IsMatchingGraph Γ) {f : U → X} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm X, ∀ u v : U, Γ.Adj u v → σ (f u) = f v := by
  classical
  let g : X → X := fun x ↦
    if h : ∃ u v : U, f u = x ∧ Γ.Adj u v then f h.choose_spec.choose else x
  have hg_adj : ∀ u v : U, Γ.Adj u v → g (f u) = f v := by
    intro u v huv
    have hex : ∃ u' v' : U, f u' = f u ∧ Γ.Adj u' v' := ⟨u, v, rfl, huv⟩
    simp only [g, hex, ↓reduceDIte]
    let u' : U := hex.choose
    have hu'_spec : ∃ v' : U, f u' = f u ∧ Γ.Adj u' v' := hex.choose_spec
    let v' : U := hu'_spec.choose
    have hv'_spec : f u' = f u ∧ Γ.Adj u' v' := hu'_spec.choose_spec
    have hu : u' = u := hf hv'_spec.1
    have hadj : Γ.Adj u v' := hu ▸ hv'_spec.2
    exact congrArg f (hΓ u v' v hadj huv)
  have hinv : Function.Involutive g := by
    intro x
    by_cases hex : ∃ u v : U, f u = x ∧ Γ.Adj u v
    · rcases hex with ⟨u, v, rfl, huv⟩
      rw [hg_adj u v huv, hg_adj v u huv.symm]
    · simp only [g, hex, ↓reduceDIte]
  exact ⟨hinv.toPerm g, hg_adj⟩

private def prefixPerm {α : Type*} {m : ℕ} (σs : Fin m → Equiv.Perm α) : ℕ → Equiv.Perm α
  | 0 => 1
  | r + 1 => if hr : r < m then σs ⟨r, hr⟩ * prefixPerm σs r else prefixPerm σs r

private lemma prefixPerm_eq_drop_prod {α : Type*} {m : ℕ} (σs₀ : Fin m → Equiv.Perm α) :
    ∀ r : ℕ, r ≤ m →
      prefixPerm (fun t : Fin m ↦ σs₀ t.rev) r = ((List.ofFn σs₀).drop (m - r)).prod := by
  intro r
  induction r with
  | zero =>
    intro _
    have hdrop : (List.ofFn σs₀).drop m = [] :=
      List.drop_eq_nil_of_le (by simp)
    simp [prefixPerm, hdrop]
  | succ r ih =>
    intro hr
    have hr_lt : r < m := by omega
    have hidx : m - (r + 1) < (List.ofFn σs₀).length := by
      rw [List.length_ofFn]; omega
    have hdrop : (List.ofFn σs₀).drop (m - (r + 1)) =
        (List.ofFn σs₀)[m - (r + 1)] :: (List.ofFn σs₀).drop (m - r) := by
      have hsucc : m - (r + 1) + 1 = m - r := by omega
      rw [List.drop_eq_getElem_cons hidx, hsucc]
    simp only [prefixPerm, hr_lt, ↓reduceDIte]
    rw [ih (by omega), hdrop, List.prod_cons, List.getElem_ofFn]
    congr 2

private lemma hasPiecewiseEmbeddingOn_congr_nat {U W : Type*} {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {G : SimpleGraph U} {Y : SimpleGraph W} {f : U → W}
    (h : HasPiecewiseEmbeddingOn G N₁ Y f) : HasPiecewiseEmbeddingOn G N₂ Y f := by
  subst hN
  exact h

private noncomputable def step1Piece {U Wₖ : Type*} {n m : ℕ}
    {Hₖ : SimpleGraph Wₖ} (hHk : Hₖ.Connected)
    {V : Fin n → Type*} {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected)
    (w₀ : Wₖ) (Γ : SimpleGraph U) (f : U → ∀ i, V i)
    (coord : Fin m → Fin n) (τ : Fin (m + 1) → Equiv.Perm (∀ i, V i))
    (hτ_agree : ∀ (t : Fin m) (x : ∀ i, V i) (i : Fin n),
      i ≠ coord t → τ t.castSucc x i = τ t.succ x i)
    (ι : ∀ j : Fin n, V j → Wₖ) (u₀ : Γ.edgeSet → U)
    (p : Γ.edgeSet → Fin (3 * m + 1) → Wₖ × (∀ i, V i))
    (hp_mod0 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 0 →
      p e i.castSucc = (w₀, τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))))
    (hp_mod0_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 0 →
      p e i.succ = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))))
    (hp_mod1 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 1 →
      p e i.castSucc = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))))
    (hp_mod1_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 1 →
      p e i.succ = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))))
    (hp_mod2 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 2 →
      p e i.castSucc = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))))
    (hp_mod2_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 2 →
      p e i.succ = (w₀, τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))))
    (e : Γ.edgeSet) (i : Fin (3 * m)) :
    (Hₖ □ piBoxProd G).Walk (p e i.castSucc) (p e i.succ) :=
  let t : Fin m := ⟨i.1 / 3, by omega⟩
  let x := τ t.castSucc (f (u₀ e))
  let y := τ t.succ (f (u₀ e))
  let w := ι (coord t) (x (coord t))
  if h0 : i.1 % 3 = 0 then
    (walkBoxLeft (piBoxProd G) (hHk.preconnected w₀ w).some x).copy
      (hp_mod0 e i h0).symm (hp_mod0_succ e i h0).symm
  else if h1 : i.1 % 3 = 1 then
    (walkBoxRight Hₖ w (walkPiBoxCoord (coord t) (hG (coord t)) x y
      (hτ_agree t (f (u₀ e))))).copy
      (hp_mod1 e i h1).symm (hp_mod1_succ e i h1).symm
  else
    have h2 : i.1 % 3 = 2 := by omega
    (walkBoxLeft (piBoxProd G) (hHk.preconnected w w₀).some y).copy
      (hp_mod2 e i h2).symm (hp_mod2_succ e i h2).symm

/-- For `n ≥ 1`, any matching graph `Γ`, and any injective placement `f : U → ∀ i, V i` into a
finite box product `piBoxProd G` of connected graphs of order at most `k`, there is a
`(6 * n - 3)`-piecewise embedding of `Γ` into `Hₖ □ piBoxProd G` extending `u ↦ (w₀, f u)` for
any connected `k`-vertex graph `Hₖ` and basepoint `w₀ : Wₖ`. -/
theorem hasPiecewiseEmbeddingOn_boxProd_piBoxProd
    {U : Type*} {n k : ℕ} (hn : 1 ≤ n)
    {Wₖ : Type*} [Fintype Wₖ] {Hₖ : SimpleGraph Wₖ}
    (hHk : Hₖ.Connected) (hcardHk : Fintype.card Wₖ = k)
    {V : Fin n → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hcardG : ∀ i, Fintype.card (V i) ≤ k)
    (w₀ : Wₖ) {Γ : SimpleGraph U} (hΓ : IsMatchingGraph Γ)
    {f : U → ∀ i, V i} (hf : Function.Injective f) :
    HasPiecewiseEmbeddingOn Γ (6 * n - 3) (Hₖ □ piBoxProd G) (fun u ↦ (w₀, f u)) := by
  classical
  let m : ℕ := 2 * n - 1
  have hm_pos : 1 ≤ m := by omega
  have hN : 3 * m = 6 * n - 3 := by omega
  refine hasPiecewiseEmbeddingOn_congr_nat hN ?_
  obtain ⟨σ, hσ⟩ := exists_perm_of_isMatchingGraph hΓ hf
  obtain ⟨σs₀, hσs₀_dim, hσs₀_prod⟩ := Equiv.Perm.exists_ofFn_isOneDimPerm_prod n hn V σ
  let σs : Fin m → Equiv.Perm (∀ i, V i) := fun t ↦ σs₀ t.rev
  have hσs_dim : ∀ t : Fin m, Equiv.Perm.IsOneDimPerm (σs t) := fun t ↦ hσs₀_dim t.rev
  let coord : Fin m → Fin n := fun t ↦ (hσs_dim t).choose
  have hcoord : ∀ t : Fin m, Equiv.Perm.IsCoordPerm (coord t) (σs t) :=
    fun t ↦ (hσs_dim t).choose_spec
  let τ : Fin (m + 1) → Equiv.Perm (∀ i, V i) := fun r ↦ prefixPerm σs r.1
  have hτ_zero : τ 0 = 1 := rfl
  have hτ_last : τ (Fin.last m) = σ := by
    change prefixPerm (fun t : Fin m ↦ σs₀ t.rev) m = σ
    rw [prefixPerm_eq_drop_prod σs₀ m le_rfl, Nat.sub_self, List.drop_zero]
    exact hσs₀_prod
  have hτ_succ : ∀ t : Fin m, τ t.succ = σs t * τ t.castSucc := fun t ↦ by
    change prefixPerm σs (t.1 + 1) = σs t * prefixPerm σs t.1
    simp only [prefixPerm, t.2, ↓reduceDIte]
  have hτ_agree : ∀ (t : Fin m) (x : ∀ i, V i) (i : Fin n),
      i ≠ coord t → τ t.castSucc x i = τ t.succ x i := by
    intro t x i hi
    rw [hτ_succ t, Equiv.Perm.mul_apply]
    exact (hcoord t (τ t.castSucc x) i hi).symm
  let ι : ∀ j : Fin n, V j → Wₖ := fun j ↦
    (Fintype.equivFin Wₖ).symm ∘
      Fin.castLE (by rw [hcardHk]; exact hcardG j) ∘ Fintype.equivFin (V j)
  have hι_inj : ∀ j : Fin n, Function.Injective (ι j) := fun j ↦
    (Fintype.equivFin Wₖ).symm.injective.comp
      ((Fin.castLE_injective _).comp (Fintype.equivFin (V j)).injective)
  let u₀ : Γ.edgeSet → U := fun e ↦ e.1.out.1
  let v₀ : Γ.edgeSet → U := fun e ↦ e.1.out.2
  have huv_eq : ∀ e : Γ.edgeSet, s(u₀ e, v₀ e) = e.1 := fun e ↦ Quot.out_eq e.1
  have huv_adj : ∀ e : Γ.edgeSet, Γ.Adj (u₀ e) (v₀ e) := fun e ↦ by
    have hmem : s(u₀ e, v₀ e) ∈ Γ.edgeSet := by rw [huv_eq]; exact e.2
    exact Γ.mem_edgeSet.mp hmem
  let p : Γ.edgeSet → Fin (3 * m + 1) → Wₖ × (∀ i, V i) := fun e r ↦
    if hr : r.1 < 3 * m then
      let t : Fin m := ⟨r.1 / 3, by omega⟩
      match r.1 % 3 with
      | 0 => (w₀, τ t.castSucc (f (u₀ e)))
      | 1 => (ι (coord t) (τ t.castSucc (f (u₀ e)) (coord t)), τ t.castSucc (f (u₀ e)))
      | _ => (ι (coord t) (τ t.castSucc (f (u₀ e)) (coord t)), τ t.succ (f (u₀ e)))
    else
      (w₀, τ (Fin.last m) (f (u₀ e)))
  have hp_zero : ∀ e : Γ.edgeSet, p e 0 = (w₀, f (u₀ e)) := fun e ↦ by
    have h0 : (0 : ℕ) < 3 * m := by omega
    simp only [p, Fin.val_zero, h0, ↓reduceDIte, Nat.zero_mod, Nat.zero_div]
    change (w₀, τ 0 (f (u₀ e))) = (w₀, f (u₀ e))
    rw [hτ_zero, Equiv.Perm.one_apply]
  have hp_last : ∀ e : Γ.edgeSet, p e (Fin.last (3 * m)) = (w₀, f (v₀ e)) := fun e ↦ by
    simp only [p, Fin.val_last, lt_self_iff_false, ↓reduceDIte, hτ_last,
      hσ (u₀ e) (v₀ e) (huv_adj e)]
  have hp_mod0 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 0 →
      p e i.castSucc = (w₀, τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))) := fun e i h0 ↦ by
    simp only [p, Fin.val_castSucc, i.2, ↓reduceDIte, h0]
  have hp_mod0_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 0 →
      p e i.succ = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))) := fun e i h0 ↦ by
    have hlt : i.succ.1 < 3 * m := by simp; omega
    have hmod : i.succ.1 % 3 = 1 := by simp; omega
    have hdiv : i.succ.1 / 3 = i.1 / 3 := by simp; omega
    simp only [p, hlt, ↓reduceDIte, hmod]
    have hfin : (⟨i.succ.1 / 3, by omega⟩ : Fin m) = ⟨i.1 / 3, by omega⟩ := Fin.ext hdiv
    rw [hfin]
  have hp_mod1 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 1 →
      p e i.castSucc = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e))) := fun e i h1 ↦ by
    simp only [p, Fin.val_castSucc, i.2, ↓reduceDIte, h1]
  have hp_mod1_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 1 →
      p e i.succ = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))) := fun e i h1 ↦ by
    have hlt : i.succ.1 < 3 * m := by simp; omega
    have hmod : i.succ.1 % 3 = 2 := by simp; omega
    have hdiv : i.succ.1 / 3 = i.1 / 3 := by simp; omega
    simp only [p, hlt, ↓reduceDIte, hmod]
    have hfin : (⟨i.succ.1 / 3, by omega⟩ : Fin m) = ⟨i.1 / 3, by omega⟩ := Fin.ext hdiv
    rw [hfin]
  have hp_mod2 : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 2 →
      p e i.castSucc = (ι (coord ⟨i.1 / 3, by omega⟩)
        (τ (⟨i.1 / 3, by omega⟩ : Fin m).castSucc (f (u₀ e)) (coord ⟨i.1 / 3, by omega⟩)),
        τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))) := fun e i h2 ↦ by
    simp only [p, Fin.val_castSucc, i.2, ↓reduceDIte, h2]
  have hp_mod2_succ : ∀ (e : Γ.edgeSet) (i : Fin (3 * m)), i.1 % 3 = 2 →
      p e i.succ = (w₀, τ (⟨i.1 / 3, by omega⟩ : Fin m).succ (f (u₀ e))) := by
    intro e i hmod
    by_cases hlt : i.succ.1 < 3 * m
    · have hmod' : i.succ.1 % 3 = 0 := by simp; omega
      have hdiv' : i.succ.1 / 3 = i.1 / 3 + 1 := by simp; omega
      simp only [p, hlt, ↓reduceDIte, hmod']
      have hidx : (⟨i.succ.1 / 3, by omega⟩ : Fin m).castSucc =
          (⟨i.1 / 3, by omega⟩ : Fin m).succ := by
        apply Fin.ext
        simpa using hdiv'
      rw [hidx]
    · have hlast : i.succ = Fin.last (3 * m) := Fin.ext (by simp at hlt ⊢; omega)
      have ht_last : (⟨i.1 / 3, by omega⟩ : Fin m).succ = Fin.last m :=
        Fin.ext (by simp at hlt ⊢; omega)
      rw [hlast, ht_last]
      simp only [p, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  let piece := step1Piece hHk hG w₀ Γ f coord τ hτ_agree ι u₀ p
    hp_mod0 hp_mod0_succ hp_mod1 hp_mod1_succ hp_mod2 hp_mod2_succ
  rw [hasPiecewiseEmbeddingOn_iff]
  refine ⟨fun u₁ u₂ h ↦ hf (congrArg Prod.snd h), p, piece, ?_, ?_⟩
  · intro e
    rw [hp_zero e, hp_last e, ← huv_eq e]
    rfl
  · intro e₁ e₂ hdisj i z hz₁ hz₂
    have hu_ne : u₀ e₁ ≠ u₀ e₂ := fun heq ↦ by
      have hm₁ : u₀ e₁ ∈ e₁.1 := by rw [← huv_eq e₁]; exact Sym2.mem_mk_left _ _
      have hm₂ : u₀ e₁ ∈ e₂.1 := by rw [heq, ← huv_eq e₂]; exact Sym2.mem_mk_left _ _
      exact hdisj (u₀ e₁) ⟨hm₁, hm₂⟩
    have hf_ne : f (u₀ e₁) ≠ f (u₀ e₂) := hf.ne hu_ne
    let t : Fin m := ⟨i.1 / 3, by omega⟩
    by_cases h0 : i.1 % 3 = 0
    · dsimp only [piece, step1Piece] at hz₁ hz₂
      simp only [h0, ↓reduceDIte, Walk.support_copy] at hz₁ hz₂
      have hs₁ := snd_eq_of_mem_support_walkBoxLeft _ _ _ hz₁
      have hs₂ := snd_eq_of_mem_support_walkBoxLeft _ _ _ hz₂
      exact hf_ne ((τ t.castSucc).injective (hs₁.symm.trans hs₂))
    · by_cases h1 : i.1 % 3 = 1
      · dsimp only [piece, step1Piece] at hz₁ hz₂
        simp only [h0, ↓reduceDIte] at hz₁ hz₂
        simp only [h1, ↓reduceDIte, Walk.support_copy] at hz₁ hz₂
        have hf₁ := fst_eq_of_mem_support_walkBoxRight _ _ _ hz₁
        have hf₂ := fst_eq_of_mem_support_walkBoxRight _ _ _ hz₂
        have hEq_coord :
            τ t.castSucc (f (u₀ e₁)) (coord t) = τ t.castSucc (f (u₀ e₂)) (coord t) :=
          hι_inj (coord t) (hf₁.symm.trans hf₂)
        have hs₁ := snd_mem_support_of_mem_support_walkBoxRight _ _ _ hz₁
        have hs₂ := snd_mem_support_of_mem_support_walkBoxRight _ _ _ hz₂
        have hEq_all : τ t.castSucc (f (u₀ e₁)) = τ t.castSucc (f (u₀ e₂)) := by
          funext j
          by_cases hj : j = coord t
          · subst hj; exact hEq_coord
          · exact (coord_eq_of_mem_support_walkPiBoxCoord _ _ _ _ _ hs₁ hj).symm.trans
              (coord_eq_of_mem_support_walkPiBoxCoord _ _ _ _ _ hs₂ hj)
        exact hf_ne ((τ t.castSucc).injective hEq_all)
      · dsimp only [piece, step1Piece] at hz₁ hz₂
        simp only [h0, ↓reduceDIte] at hz₁ hz₂
        simp only [h1, ↓reduceDIte, Walk.support_copy] at hz₁ hz₂
        have hs₁ := snd_eq_of_mem_support_walkBoxLeft _ _ _ hz₁
        have hs₂ := snd_eq_of_mem_support_walkBoxLeft _ _ _ hz₂
        exact hf_ne ((τ t.succ).injective (hs₁.symm.trans hs₂))

end Step1

/-! ### 4. Step 2: From piecewise embeddings to combinatorial embeddings -/

section Step2

private lemma cycleGraph_adj_castSucc_succ {M : ℕ} (i : Fin (M + 1)) :
    (cycleGraph (M + 2)).Adj i.castSucc i.succ := by
  rw [cycleGraph_adj]
  right
  ext
  simp only [Fin.val_sub, Fin.val_succ, Fin.val_castSucc, Fin.val_one']
  have hsum : M + 2 - i.1 + (i.1 + 1) = (M + 2) + 1 := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_adj_last_zero (M : ℕ) :
    (cycleGraph (M + 2)).Adj (Fin.last (M + 1)) 0 := by
  rw [cycleGraph_adj]
  right
  ext
  simp

private def pieceChainWalk {W : Type*} {M : ℕ} {Y : SimpleGraph W}
    (p : Fin (M + 2) → W) (γ : ∀ i : Fin (M + 1), Y.Walk (p i.castSucc) (p i.succ)) :
    ∀ (k : ℕ) (hk : k ≤ M + 1),
      (cycleGraph (M + 2) □ Y).Walk (0, p 0) (⟨k, by omega⟩, p ⟨k, by omega⟩)
  | 0, _ => Walk.nil
  | k + 1, hk =>
    let prev := pieceChainWalk p γ k (by omega)
    let i : Fin (M + 1) := ⟨k, by omega⟩
    have hadj : (cycleGraph (M + 2) □ Y).Adj
        (⟨k, by omega⟩, p ⟨k, by omega⟩) (⟨k + 1, by omega⟩, p ⟨k, by omega⟩) :=
      boxProd_adj.mpr (Or.inl ⟨cycleGraph_adj_castSucc_succ i, rfl⟩)
    let step : (cycleGraph (M + 2) □ Y).Walk
        (⟨k, by omega⟩, p ⟨k, by omega⟩) (⟨k + 1, by omega⟩, p ⟨k + 1, by omega⟩) :=
      Walk.cons hadj (walkBoxRight (cycleGraph (M + 2)) ⟨k + 1, by omega⟩ (γ i))
    prev.append step

private lemma mem_support_pieceChainWalk {W : Type*} {M : ℕ} {Y : SimpleGraph W}
    (p : Fin (M + 2) → W) (γ : ∀ i : Fin (M + 1), Y.Walk (p i.castSucc) (p i.succ)) :
    ∀ (k : ℕ) (hk : k ≤ M + 1) (c : Fin (M + 2)) (y : W),
      (c, y) ∈ (pieceChainWalk p γ k hk).support →
        (c = 0 ∧ y = p 0) ∨ ∃ (i : Fin (M + 1)), c = i.succ ∧ y ∈ (γ i).support
  | 0, hk, c, y, hmem => by
    change (c, y) ∈ (Walk.nil : (cycleGraph (M + 2) □ Y).Walk (0, p 0) (0, p 0)).support at hmem
    exact Or.inl (Prod.mk.inj (Walk.mem_support_nil_iff.mp hmem))
  | k + 1, hk, c, y, hmem => by
    simp only [pieceChainWalk] at hmem
    rcases (Walk.mem_support_append_iff _ _).mp hmem with hprev | hstep
    · exact mem_support_pieceChainWalk p γ k (by omega) c y hprev
    · rcases List.mem_cons.mp hstep with hhead | htail
      · have hpair : (c, y) = (⟨k, by omega⟩, p ⟨k, by omega⟩) := hhead
        have hmem_end : (c, y) ∈ (pieceChainWalk p γ k (by omega)).support := by
          rw [hpair]
          exact Walk.end_mem_support (pieceChainWalk p γ k (by omega))
        exact mem_support_pieceChainWalk p γ k (by omega) c y hmem_end
      · have hc : c = (⟨k, by omega⟩ : Fin (M + 1)).succ :=
          fst_eq_of_mem_support_walkBoxRight _ _ _ htail
        have hy : y ∈ (γ ⟨k, by omega⟩).support :=
          snd_mem_support_of_mem_support_walkBoxRight _ _ _ htail
        exact Or.inr ⟨⟨k, by omega⟩, hc, hy⟩

/-- Lifting an `N`-piecewise embedding into `Y` to a combinatorial embedding into
`cycleGraph (N + 1) □ Y` extending `v ↦ (0, f v)`. -/
theorem hasCombinatorialEmbeddingOn_cycleGraph_boxProd_of_hasPiecewiseEmbeddingOn
    {U W : Type*} {N : ℕ} {G : SimpleGraph U} {Y : SimpleGraph W} {f : U → W}
    (h : HasPiecewiseEmbeddingOn G N Y f) :
    HasCombinatorialEmbeddingOn G (cycleGraph (N + 1) □ Y)
      (fun v ↦ (⟨0, Nat.succ_pos N⟩, f v)) := by
  classical
  rcases (hasPiecewiseEmbeddingOn_iff G N Y f).mp h with ⟨hf, p, γ, hend, hdisj⟩
  have hf' : Function.Injective (fun v : U ↦ ((⟨0, Nat.succ_pos N⟩ : Fin (N + 1)), f v)) :=
    fun _ _ heq ↦ hf (congrArg Prod.snd heq)
  cases N with
  | zero =>
    have hno_adj : ∀ ⦃u v : U⦄, ¬ G.Adj u v := by
      intro u v huv
      have he := hend ⟨s(u, v), huv⟩
      have hlast : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hlast] at he
      have hsym : s(p ⟨s(u, v), huv⟩ 0, p ⟨s(u, v), huv⟩ 0) = s(f u, f v) := he
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv.ne (hf (h1.symm.trans h2))
      · exact huv.ne (hf (h2.symm.trans h1))
    exact IsCombinatorialEmbedding.of_unsymmetrized
      (fun {_ _} huv ↦ False.elim (hno_adj huv)) hf'
      (fun {_ _ _ _} h₁ _ _ _ _ _ _ _ _ ↦ False.elim (hno_adj h₁))
      (fun {_ _} huv _ _ _ _ ↦ False.elim (hno_adj huv))
  | succ M =>
    let fullWalk : ∀ e : G.edgeSet,
        (cycleGraph (M + 2) □ Y).Walk (0, p e 0) (0, p e (Fin.last (M + 1))) := fun e ↦
      have hadj : (cycleGraph (M + 2) □ Y).Adj
          (Fin.last (M + 1), p e (Fin.last (M + 1))) (0, p e (Fin.last (M + 1))) :=
        boxProd_adj.mpr (Or.inl ⟨cycleGraph_adj_last_zero M, rfl⟩)
      (pieceChainWalk (p e) (γ e) (M + 1) le_rfl).append (Walk.cons hadj Walk.nil)
    have hfull_mem : ∀ (e : G.edgeSet) (c : Fin (M + 2)) (y : W),
        (c, y) ∈ (fullWalk e).support →
          (c = 0 ∧ y ∈ Sym2.map f e.1) ∨
            ∃ i : Fin (M + 1), c = i.succ ∧ y ∈ (γ e i).support := by
      intro e c y hmem
      rcases (Walk.mem_support_append_iff _ _).mp hmem with hchain | hwrap
      · rcases mem_support_pieceChainWalk (p e) (γ e) (M + 1) le_rfl c y hchain with
          ⟨rfl, rfl⟩ | hpiece
        · refine Or.inl ⟨rfl, ?_⟩
          rw [← hend e]
          exact Sym2.mem_mk_left _ _
        · exact Or.inr hpiece
      · rcases List.mem_cons.mp hwrap with h1 | h2
        · have hpair : (c, y) = (Fin.last (M + 1), p e (Fin.last (M + 1))) := h1
          have hend_mem : (c, y) ∈ (pieceChainWalk (p e) (γ e) (M + 1) le_rfl).support := by
            rw [hpair]
            exact Walk.end_mem_support (pieceChainWalk (p e) (γ e) (M + 1) le_rfl)
          rcases mem_support_pieceChainWalk (p e) (γ e) (M + 1) le_rfl c y hend_mem with
            ⟨rfl, rfl⟩ | hpiece
          · refine Or.inl ⟨rfl, ?_⟩
            rw [← hend e]
            exact Sym2.mem_mk_left _ _
          · exact Or.inr hpiece
        · have hpair : (c, y) = (0, p e (Fin.last (M + 1))) := Walk.mem_support_nil_iff.mp h2
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine Or.inl ⟨rfl, ?_⟩
          rw [← hend e]
          exact Sym2.mem_mk_right _ _
    have hex_road : ∀ ⦃u v : U⦄ (huv : G.Adj u v),
        ∃ w : (cycleGraph (M + 2) □ Y).Walk (0, f u) (0, f v),
          ∀ z ∈ w.support, z ∈ (fullWalk ⟨s(u, v), huv⟩).support := by
      intro u v huv
      let e : G.edgeSet := ⟨s(u, v), huv⟩
      have he : s(p e 0, p e (Fin.last (M + 1))) = s(f u, f v) := hend e
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(fullWalk e).copy (Prod.ext rfl h1) (Prod.ext rfl h2), fun z hz ↦ ?_⟩
        rwa [Walk.support_copy] at hz
      · refine ⟨(fullWalk e).reverse.copy (Prod.ext rfl h2) (Prod.ext rfl h1), fun z hz ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
        exact hz
    let road₀ : ∀ ⦃u v : U⦄, G.Adj u v → (cycleGraph (M + 2) □ Y).Walk (0, f u) (0, f v) :=
      fun {_ _} huv ↦ (hex_road huv).choose
    have hroad₀_sub : ∀ ⦃u v : U⦄ (huv : G.Adj u v) {z},
        z ∈ (road₀ huv).support → z ∈ (fullWalk ⟨s(u, v), huv⟩).support :=
      fun {_ _} huv _ hz ↦ (hex_road huv).choose_spec _ hz
    refine IsCombinatorialEmbedding.of_unsymmetrized road₀ hf' ?_ ?_
    · intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22 z hz₁ hz₂
      rcases z with ⟨c, y⟩
      have hm₁ := hfull_mem ⟨s(u₁, v₁), h₁⟩ c y (hroad₀_sub h₁ hz₁)
      have hm₂ := hfull_mem ⟨s(u₂, v₂), h₂⟩ c y (hroad₀_sub h₂ hz₂)
      rcases hm₁ with ⟨rfl, hy₁⟩ | ⟨i₁, hc₁, hy₁⟩
      · rcases hm₂ with ⟨_, hy₂⟩ | ⟨i₂, hc₂, _⟩
        · have hy₁' : y = f u₁ ∨ y = f v₁ := Sym2.mem_iff.mp hy₁
          have hy₂' : y = f u₂ ∨ y = f v₂ := Sym2.mem_iff.mp hy₂
          rcases hy₁' with rfl | rfl <;> rcases hy₂' with h | h
          · exact h11 (hf h)
          · exact h12 (hf h)
          · exact h21 (hf h)
          · exact h22 (hf h)
        · exact (Fin.succ_ne_zero i₂) hc₂.symm
      · rcases hm₂ with ⟨rfl, _⟩ | ⟨i₂, hc₂, hy₂⟩
        · exact (Fin.succ_ne_zero i₁) hc₁.symm
        · have hi : i₁ = i₂ := Fin.succ_injective _ (hc₁.symm.trans hc₂)
          subst hi
          have hnonadj : ∀ w : U, ¬ (w ∈ (⟨s(u₁, v₁), h₁⟩ : G.edgeSet).1 ∧
              w ∈ (⟨s(u₂, v₂), h₂⟩ : G.edgeSet).1) := by
            intro w ⟨hw₁, hw₂⟩
            simp only [Sym2.mem_iff] at hw₁ hw₂
            rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
            · exact h11 h
            · exact h12 h
            · exact h21 h
            · exact h22 h
          exact hdisj ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ hnonadj i₁ y hy₁ hy₂
    · intro u v huv w hwu hwv hmem
      rcases hfull_mem ⟨s(u, v), huv⟩ 0 (f w) (hroad₀_sub huv hmem) with ⟨_, hy⟩ | ⟨i, hc, _⟩
      · have hy' : f w = f u ∨ f w = f v := Sym2.mem_iff.mp hy
        rcases hy' with h | h
        · exact hwu (hf h)
        · exact hwv (hf h)
      · exact (Fin.succ_ne_zero i) hc.symm

private lemma hasCombinatorialEmbeddingOn_cycleGraph_congr {U W : Type*} {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (hm₁ : 0 < m₁) {G : SimpleGraph U} {Y : SimpleGraph W} {f : U → W}
    (h : HasCombinatorialEmbeddingOn G (cycleGraph m₁ □ Y) (fun v ↦ (⟨0, hm₁⟩, f v))) :
    HasCombinatorialEmbeddingOn G (cycleGraph m₂ □ Y) (fun v ↦ (⟨0, hm ▸ hm₁⟩, f v)) := by
  subst hm
  exact h

/-- For `n ≥ 1`, any matching graph `Γ`, and any injective placement `f : U → ∀ i, V i` into a
finite box product `piBoxProd G` of connected graphs of order at most `k`, there is a
combinatorial embedding of `Γ` into `cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G)` extending
`u ↦ (0, (w₀, f u))`. -/
theorem hasCombinatorialEmbeddingOn_cycleGraph_boxProd_piBoxProd
    {U : Type*} {n k : ℕ} (hn : 1 ≤ n)
    {Wₖ : Type*} [Fintype Wₖ] {Hₖ : SimpleGraph Wₖ}
    (hHk : Hₖ.Connected) (hcardHk : Fintype.card Wₖ = k)
    {V : Fin n → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hcardG : ∀ i, Fintype.card (V i) ≤ k)
    (w₀ : Wₖ) {Γ : SimpleGraph U} (hΓ : IsMatchingGraph Γ)
    {f : U → ∀ i, V i} (hf : Function.Injective f) :
    HasCombinatorialEmbeddingOn Γ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G))
      (fun u ↦ (⟨0, by omega⟩, (w₀, f u))) := by
  have hm : 6 * n - 3 + 1 = 6 * n - 2 := by omega
  have h1 := hasPiecewiseEmbeddingOn_boxProd_piBoxProd hn hHk hcardHk hG hcardG w₀ hΓ hf
  have h2 := hasCombinatorialEmbeddingOn_cycleGraph_boxProd_of_hasPiecewiseEmbeddingOn h1
  exact hasCombinatorialEmbeddingOn_cycleGraph_congr hm (Nat.succ_pos _) h2

end Step2

/-! ### 5. Step 3: Reduced lower bound for graphs of maximum degree at most 3 -/

section Step3

/-- For `1 ≤ n`, every finite simple graph `Γ` of maximum degree at most `3` with at most
`(1 / 4) * ∏ i, |V i|` vertices is a minor of
`H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G))`, where `H₄` is a connected `4`-vertex graph,
`Hₖ` is a connected `k`-vertex graph, and each `G i` is connected with at most `k` vertices. -/
theorem isMinor_product_of_degree_le_three
    {n k : ℕ} (hn : 1 ≤ n) {W₄ Wₖ : Type*} [Fintype W₄] [Fintype Wₖ]
    {H₄ : SimpleGraph W₄} {Hₖ : SimpleGraph Wₖ}
    (hH4 : H₄.Connected) (hcardH4 : Fintype.card W₄ = 4)
    (hHk : Hₖ.Connected) (hcardHk : Fintype.card Wₖ = k)
    {V : Fin n → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hcardG : ∀ i, Fintype.card (V i) ≤ k)
    {U : Type*} [Fintype U] {Γ : SimpleGraph U} [Γ.LocallyFinite]
    (hdeg : ∀ u : U, Γ.degree u ≤ 3)
    (hcardU : (Fintype.card U : ℝ) ≤ (1 / 4 : ℝ) * ∏ i : Fin n, (Fintype.card (V i) : ℝ)) :
    Γ.IsMinor (H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G))) := by
  classical
  have hprod_nat : 4 * Fintype.card U ≤ Fintype.card (∀ i : Fin n, V i) := by
    rw [Fintype.card_pi]
    have hreal : ((4 * Fintype.card U : ℕ) : ℝ) ≤
        ((∏ i : Fin n, Fintype.card (V i) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hcard_sub : Fintype.card (SimpleSubdivVert Γ) ≤ Fintype.card (∀ i : Fin n, V i) :=
    (card_simpleSubdivVert_le hdeg).trans hprod_nat
  let f : SimpleSubdivVert Γ → ∀ i : Fin n, V i :=
    (Fintype.equivFin (∀ i : Fin n, V i)).symm ∘
      Fin.castLE hcard_sub ∘ Fintype.equivFin (SimpleSubdivVert Γ)
  have hf : Function.Injective f :=
    (Fintype.equivFin (∀ i : Fin n, V i)).symm.injective.comp
      ((Fin.castLE_injective hcard_sub).comp (Fintype.equivFin (SimpleSubdivVert Γ)).injective)
  let Γ' := simpleSubdivision Γ
  have hdeg' : ∀ x : SimpleSubdivVert Γ, Γ'.degree x ≤ 3 :=
    degree_simpleSubdivision_le_three hdeg
  have hcol4 : Γ'.lineGraph.Colorable 4 :=
    Γ'.colorable_lineGraph_add_one_of_forall_degree_le 3 hdeg'
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol4
  let M : Fin 4 → SimpleGraph (SimpleSubdivVert Γ) := fun j ↦
    { Adj := fun x y ↦ ∃ h : Γ'.Adj x y, c ⟨s(x, y), h⟩ = j
      symm.symm := fun x y ⟨h, hcj⟩ ↦ ⟨h.symm, by
        have hs : (⟨s(y, x), h.symm⟩ : Γ'.edgeSet) = ⟨s(x, y), h⟩ := Subtype.ext Sym2.eq_swap
        rwa [hs]⟩
      loopless.irrefl := fun x ⟨h, _⟩ ↦ Γ'.loopless.irrefl x h }
  have hM_match : ∀ j : Fin 4, IsMatchingGraph (M j) := by
    intro j v w₁ w₂ ⟨h₁, hc₁⟩ ⟨h₂, hc₂⟩
    exact (isProperEdgeColoring_iff_forall_adj.mp hc) v w₁ w₂ h₁ h₂ (hc₁.trans hc₂.symm)
  let w₀ : Wₖ := hHk.nonempty.some
  let z₀ : W₄ := hH4.nonempty.some
  let P₂ := cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G)
  let f₂ : SimpleSubdivVert Γ → Fin (6 * n - 2) × (Wₖ × (∀ i : Fin n, V i)) :=
    fun x ↦ (⟨0, by omega⟩, (w₀, f x))
  have hstep2 : ∀ j : Fin 4, HasCombinatorialEmbeddingOn (M j) P₂ f₂ := fun j ↦
    hasCombinatorialEmbeddingOn_cycleGraph_boxProd_piBoxProd hn hHk hcardHk hG hcardG w₀
      (hM_match j) hf
  let roadM : ∀ (j : Fin 4) ⦃u v : SimpleSubdivVert Γ⦄,
      (M j).Adj u v → P₂.Walk (f₂ u) (f₂ v) := fun j ↦ (hstep2 j).choose
  have hceM : ∀ j : Fin 4, IsCombinatorialEmbedding (M j) P₂ f₂ (roadM j) :=
    fun j ↦ (hstep2 j).choose_spec
  let e₄ : Fin 4 ≃ W₄ := (Fintype.equivFinOfCardEq hcardH4).symm
  let walkH4 : ∀ j : Fin 4, H₄.Walk z₀ (e₄ j) := fun j ↦ (hH4.preconnected z₀ (e₄ j)).some
  let f₃ : SimpleSubdivVert Γ → W₄ × (Fin (6 * n - 2) × (Wₖ × (∀ i : Fin n, V i))) :=
    fun x ↦ (z₀, f₂ x)
  have hf₃ : Function.Injective f₃ :=
    fun _ _ heq ↦ (hceM 0).injective (congrArg Prod.snd heq)
  let road₀ : ∀ ⦃u v : SimpleSubdivVert Γ⦄,
      Γ'.Adj u v → (H₄ □ P₂).Walk (f₃ u) (f₃ v) := fun {u v} huv ↦
    let j : Fin 4 := c ⟨s(u, v), huv⟩
    let hMj : (M j).Adj u v := ⟨huv, rfl⟩
    ((walkBoxLeft P₂ (walkH4 j) (f₂ u)).append
      (walkBoxRight H₄ (e₄ j) (roadM j hMj))).append
      (walkBoxLeft P₂ (walkH4 j).reverse (f₂ v))
  have hroad₀_cases : ∀ ⦃u v : SimpleSubdivVert Γ⦄ (huv : Γ'.Adj u v) (a : W₄) (b),
      (a, b) ∈ (road₀ huv).support →
        b = f₂ u ∨
          (a = e₄ (c ⟨s(u, v), huv⟩) ∧
            b ∈ (roadM (c ⟨s(u, v), huv⟩) ⟨huv, rfl⟩).support) ∨
          b = f₂ v := by
    intro u v huv a b hmem
    dsimp only [road₀] at hmem
    rcases (Walk.mem_support_append_iff _ _).mp hmem with h12 | h3
    · rcases (Walk.mem_support_append_iff _ _).mp h12 with h1 | h2
      · exact Or.inl (snd_eq_of_mem_support_walkBoxLeft P₂ _ _ h1)
      · exact Or.inr (Or.inl ⟨fst_eq_of_mem_support_walkBoxRight H₄ _ _ h2,
          snd_mem_support_of_mem_support_walkBoxRight H₄ _ _ h2⟩)
    · exact Or.inr (Or.inr (snd_eq_of_mem_support_walkBoxLeft P₂ _ _ h3))
  have hroad₀_snd : ∀ ⦃u v : SimpleSubdivVert Γ⦄ (huv : Γ'.Adj u v) (a : W₄) (b),
      (a, b) ∈ (road₀ huv).support →
        b ∈ (roadM (c ⟨s(u, v), huv⟩) ⟨huv, rfl⟩).support := by
    intro u v huv a b hmem
    rcases hroad₀_cases huv a b hmem with rfl | ⟨_, hb⟩ | rfl
    · exact Walk.start_mem_support _
    · exact hb
    · exact Walk.end_mem_support _
  have hce_sub : HasCombinatorialEmbedding Γ' (H₄ □ P₂) := by
    refine ⟨f₃, IsCombinatorialEmbedding.of_unsymmetrized road₀ hf₃ ?_ ?_⟩
    · intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22 z hz₁ hz₂
      rcases z with ⟨a, b⟩
      have hb₁ := hroad₀_snd h₁ a b hz₁
      have hb₂ := hroad₀_snd h₂ a b hz₂
      rcases hroad₀_cases h₁ a b hz₁ with rfl | ⟨ha₁, _⟩ | rfl
      · exact (hceM (c ⟨s(u₂, v₂), h₂⟩)).vertex_notMem_road ⟨h₂, rfl⟩ h11 h12 hb₂
      · rcases hroad₀_cases h₂ a b hz₂ with rfl | ⟨ha₂, _⟩ | rfl
        · exact (hceM (c ⟨s(u₁, v₁), h₁⟩)).vertex_notMem_road ⟨h₁, rfl⟩ h11.symm h21.symm hb₁
        · have hj : c ⟨s(u₁, v₁), h₁⟩ = c ⟨s(u₂, v₂), h₂⟩ := e₄.injective (ha₁.symm.trans ha₂)
          have hdisj_aux : ∀ (j₁ j₂ : Fin 4) (heq : j₁ = j₂)
              (hM₁ : (M j₁).Adj u₁ v₁) (hM₂ : (M j₂).Adj u₂ v₂),
              b ∈ (roadM j₁ hM₁).support → b ∈ (roadM j₂ hM₂).support → False := by
            rintro j₁ _ rfl hM₁ hM₂ hm₁ hm₂
            exact (hceM j₁).roads_disjoint hM₁ hM₂ h11 h12 h21 h22 hm₁ hm₂
          exact hdisj_aux _ _ hj ⟨h₁, rfl⟩ ⟨h₂, rfl⟩ hb₁ hb₂
        · exact (hceM (c ⟨s(u₁, v₁), h₁⟩)).vertex_notMem_road ⟨h₁, rfl⟩ h12.symm h22.symm hb₁
      · exact (hceM (c ⟨s(u₂, v₂), h₂⟩)).vertex_notMem_road ⟨h₂, rfl⟩ h21 h22 hb₂
    · intro u v huv w hwu hwv hmem
      exact (hceM (c ⟨s(u, v), huv⟩)).vertex_notMem_road ⟨huv, rfl⟩ hwu hwv
        (hroad₀_snd huv z₀ (f₂ w) hmem)
  exact IsMinor.of_hasCombinatorialEmbedding_simpleSubdivision hce_sub

end Step3

/-! ### 6. Reduction and product-graph minor-universality lower bound -/

section ProductLowerBound

/-- Every finite simple graph `Γ` without isolated vertices is a minor of a finite simple graph
`Γ'` of maximum degree at most `3` on exactly `2 * Γ.edgeSet.ncard` vertices (obtained by replacing
each vertex of `Γ` with a path of length `deg(v) - 1` whose vertices correspond to its incident
half-edges). -/
theorem exists_degree_le_three_isMinor.{u} {U : Type u} [Finite U] (Γ : SimpleGraph U)
    (hiso : ∀ u : U, ∃ v : U, Γ.Adj u v) :
    ∃ (U' : Type u) (_ : Fintype U') (Γ' : SimpleGraph U') (_ : Γ'.LocallyFinite),
      Γ.IsMinor Γ' ∧ (∀ x : U', Γ'.degree x ≤ 3) ∧ Fintype.card U' = 2 * Γ.edgeSet.ncard := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  let U' : Type u := {p : U × U // Γ.Adj p.1 p.2}
  let enum : ∀ u : U, Γ.neighborSet u ≃ Fin (Γ.degree u) := fun u ↦
    Fintype.equivFinOfCardEq (Γ.card_neighborSet_eq_degree u)
  let idx : U' → ℕ := fun p ↦ (enum p.1.1 ⟨p.1.2, p.2⟩).1
  let Γ' : SimpleGraph U' :=
    { Adj := fun p q ↦
        (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) ∨
          (p.1.1 = q.1.1 ∧ (idx p + 1 = idx q ∨ idx q + 1 = idx p))
      symm.symm := fun p q h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h2.symm, h1.symm⟩
        · exact Or.inr ⟨h1.symm, Or.inr h2⟩
        · exact Or.inr ⟨h1.symm, Or.inl h2⟩
      loopless.irrefl := fun p h ↦ by
        rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
        · exact p.2.ne h1
        · omega
        · omega }
  refine ⟨U', inferInstance, Γ', inferInstance, ?_, ?_, ?_⟩
  · -- Minor model: branch set `B u` is the path of half-edges leaving `u`.
    let B : U → Set U' := fun u ↦ {p : U' | p.1.1 = u}
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro u
      obtain ⟨v, huv⟩ := hiso u
      exact ⟨⟨(u, v), huv⟩, rfl⟩
    · intro u
      obtain ⟨v₀, hv₀⟩ := hiso u
      have hdeg_pos : 0 < Γ.degree u := by
        rw [← card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
      let vertAt : ∀ k : Fin (Γ.degree u), B u := fun k ↦
        ⟨⟨(u, ((enum u).symm k).1), ((enum u).symm k).2⟩, rfl⟩
      have hidx_vertAt : ∀ k : Fin (Γ.degree u), idx (vertAt k).1 = k.1 := fun k ↦ by
        change (enum u ((enum u).symm k)).1 = k.1
        rw [Equiv.apply_symm_apply]
      have hreach_zero : ∀ k : Fin (Γ.degree u),
          (Γ'.induce (B u)).Reachable (vertAt ⟨0, hdeg_pos⟩) (vertAt k) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact .refl _
        | succ k ih =>
          have hstep : (Γ'.induce (B u)).Adj
              (vertAt ⟨k, by omega⟩) (vertAt ⟨k + 1, hk⟩) := by
            rw [induce_adj]
            exact Or.inr ⟨rfl, Or.inl (by rw [hidx_vertAt, hidx_vertAt])⟩
          exact (ih (by omega)).trans hstep.reachable
      have hvertAt_surj : ∀ x : B u, ∃ k : Fin (Γ.degree u), vertAt k = x := by
        intro ⟨⟨⟨u', v'⟩, h'⟩, hu'⟩
        have hu'' : u' = u := hu'
        subst hu''
        refine ⟨enum u' ⟨v', h'⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        simp [vertAt]
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨vertAt ⟨0, hdeg_pos⟩⟩⟩
      obtain ⟨kx, rfl⟩ := hvertAt_surj x
      obtain ⟨ky, rfl⟩ := hvertAt_surj y
      exact (hreach_zero kx).symm.trans (hreach_zero ky)
    · intro u₁ u₂ hne
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
    · intro u v huv
      exact ⟨⟨(u, v), huv⟩, rfl, ⟨(v, u), huv.symm⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · -- Degree at most `3` via an injection of `Γ'.neighborSet p` into `Fin 3`.
    intro p
    rw [← card_neighborSet_eq_degree]
    let tag : Γ'.neighborSet p → Fin 3 := fun q ↦
      if p.1.1 = q.1.1.2 ∧ p.1.2 = q.1.1.1 then 0
      else if idx p + 1 = idx q.1 then 1
      else 2
    have hidx_eq : ∀ {q₁ q₂ : U'}, q₁.1.1 = p.1.1 → q₂.1.1 = p.1.1 →
        idx q₁ = idx q₂ → q₁ = q₂ := by
      rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hu₁ hu₂ hidx
      dsimp only at hu₁ hu₂
      have hu12 : u₁ = u₂ := hu₁.trans hu₂.symm
      subst hu12
      have heq : enum u₁ ⟨v₁, h₁⟩ = enum u₁ ⟨v₂, h₂⟩ := Fin.ext hidx
      have hv : v₁ = v₂ := congrArg Subtype.val ((enum u₁).injective heq)
      subst hv
      rfl
    have htag_inj : Function.Injective tag := by
      intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ htag
      have hq₁' : Γ'.Adj p q₁ := hq₁
      have hq₂' : Γ'.Adj p q₂ := hq₂
      apply Subtype.ext
      by_cases h1c : p.1.1 = q₁.1.2 ∧ p.1.2 = q₁.1.1
      · by_cases h2c : p.1.1 = q₂.1.2 ∧ p.1.2 = q₂.1.1
        · apply Subtype.ext
          exact Prod.ext (h1c.2.symm.trans h2c.2) (h1c.1.symm.trans h2c.1)
        · exfalso
          have ht1 : tag ⟨q₁, hq₁⟩ = 0 := by simp [tag, h1c]
          have ht2 : tag ⟨q₂, hq₂⟩ ≠ 0 := by
            simp only [tag, h2c, ↓reduceIte]
            split_ifs <;> decide
          exact ht2 (htag.symm.trans ht1)
      · by_cases h2c : p.1.1 = q₂.1.2 ∧ p.1.2 = q₂.1.1
        · exfalso
          have ht1 : tag ⟨q₁, hq₁⟩ ≠ 0 := by
            simp only [tag, h1c, ↓reduceIte]
            split_ifs <;> decide
          have ht2 : tag ⟨q₂, hq₂⟩ = 0 := by simp [tag, h2c]
          exact ht1 (htag.trans ht2)
        · rcases hq₁' with h1bad | ⟨hu₁, hinc₁ | hdec₁⟩
          · exact False.elim (h1c h1bad)
          · rcases hq₂' with h2bad | ⟨hu₂, hinc₂ | hdec₂⟩
            · exact False.elim (h2c h2bad)
            · exact hidx_eq hu₁.symm hu₂.symm (hinc₁.symm.trans hinc₂)
            · exfalso
              have ht1 : tag ⟨q₁, hq₁⟩ = 1 := by simp [tag, h1c, hinc₁]
              have ht2 : tag ⟨q₂, hq₂⟩ = 2 := by
                have hne : idx p + 1 ≠ idx q₂ := by omega
                simp [tag, h2c, hne]
              have h12 : (1 : Fin 3) = 2 := ht1.symm.trans (htag.trans ht2)
              exact (by decide : (1 : Fin 3) ≠ 2) h12
          · rcases hq₂' with h2bad | ⟨hu₂, hinc₂ | hdec₂⟩
            · exact False.elim (h2c h2bad)
            · exfalso
              have ht1 : tag ⟨q₁, hq₁⟩ = 2 := by
                have hne : idx p + 1 ≠ idx q₁ := by omega
                simp [tag, h1c, hne]
              have ht2 : tag ⟨q₂, hq₂⟩ = 1 := by simp [tag, h2c, hinc₂]
              have h21 : (2 : Fin 3) = 1 := ht1.symm.trans (htag.trans ht2)
              exact (by decide : (2 : Fin 3) ≠ 1) h21
            · have hq12 : idx q₁ = idx q₂ := by omega
              exact hidx_eq hu₁.symm hu₂.symm hq12
    calc
      Fintype.card (Γ'.neighborSet p) ≤ Fintype.card (Fin 3) :=
        Fintype.card_le_of_injective tag htag_inj
      _ = 3 := Fintype.card_fin 3
  · -- Exact vertex count `|U'| = ∑ deg(u) = 2 * |E(Γ)|`.
    let e : U' ≃ Σ u : U, Γ.neighborSet u :=
      { toFun := fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨u, ⟨v, huv⟩⟩
        invFun := fun ⟨u, ⟨v, huv⟩⟩ ↦ ⟨(u, v), huv⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [card_neighborSet_eq_degree]
    rw [sum_degrees_eq_twice_card_edges]
    congr 1
    rw [← coe_edgeFinset, Set.ncard_coe_finset]

/-- Generalized product-graph minor-universality lower bound: for any `1 ≤ n`, `k : ℕ`,
connected `4`-vertex graph `H₄`, connected `k`-vertex graph `Hₖ`, and family
`G : ∀ i : Fin n, SimpleGraph (V i)` of connected graphs each on at most `k` vertices, the
Cartesian box product `H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G))` is
`(1 / 16) * ∏ i, |V i|`-minor-universal. -/
theorem isMinorUniversal_product_lower_bound
    {n k : ℕ} (hn : 1 ≤ n) {W₄ Wₖ : Type*} [Fintype W₄] [Fintype Wₖ]
    {H₄ : SimpleGraph W₄} {Hₖ : SimpleGraph Wₖ}
    (hH4 : H₄.Connected) (hcardH4 : Fintype.card W₄ = 4)
    (hHk : Hₖ.Connected) (hcardHk : Fintype.card Wₖ = k)
    {V : Fin n → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) (hcardG : ∀ i, Fintype.card (V i) ≤ k) :
    IsMinorUniversal (H₄ □ (cycleGraph (6 * n - 2) □ (Hₖ □ piBoxProd G)))
      ((1 / 16 : ℝ) * ∏ i : Fin n, (Fintype.card (V i) : ℝ)) := by
  rw [isMinorUniversal_iff]
  intro m Γ hiso hedge
  obtain ⟨U', _, Γ', _, hminor, hdeg, hcard⟩ := exists_degree_le_three_isMinor Γ hiso
  have hprod_nonneg : (0 : ℝ) ≤ ∏ i : Fin n, (Fintype.card (V i) : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hcard' : (Fintype.card U' : ℝ) ≤ (1 / 4 : ℝ) * ∏ i : Fin n, (Fintype.card (V i) : ℝ) := by
    rw [hcard]
    push_cast
    linarith
  exact hminor.trans
    (isMinor_product_of_degree_le_three hn hH4 hcardH4 hHk hcardHk hG hcardG hdeg hcard')

end ProductLowerBound

/-! ### 7. Hypercube minor-universality lower bound -/

section HypercubeLowerBound

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    (b - a).val = 1 ↔ b.val = a.val + 1 ∨ (a.val = n - 1 ∧ b.val = 0) := by
  rw [Fin.val_sub]
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  constructor
  · intro h
    by_cases hlt : a.val + 1 < n
    · left
      by_cases hab : a.val ≤ b.val
      · have hmod : (n - a.val + b.val) % n = b.val - a.val := by
          have : n - a.val + b.val = n + (b.val - a.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod : (n - a.val + b.val) % n = n - a.val + b.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
    · right
      have ha_last : a.val = n - 1 := by omega
      have hmod : (n - a.val + b.val) % n = (1 + b.val) % n := by
        have : n - a.val + b.val = 1 + b.val := by omega
        rw [this]
      rw [hmod] at h
      by_cases hb_last : b.val + 1 = n
      · rw [show 1 + b.val = n by omega, Nat.mod_self] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        exact ⟨ha_last, by omega⟩
  · rintro (hb_eq | ⟨ha_last, hb0⟩)
    · have : n - a.val + b.val = n + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : n - a.val + b.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Every cycle graph `cycleGraph m` of length `3 ≤ m ≤ M` is a minor of `cycleGraph M`, obtained
by contracting the tail arc `{m - 1, m, ..., M - 1}` into a single vertex. -/
theorem cycleGraph_isMinor_cycleGraph_of_le {m M : ℕ} (hm : 3 ≤ m) (hM : m ≤ M) :
    (cycleGraph m).IsMinor (cycleGraph M) := by
  let B : Fin m → Set (Fin M) := fun i ↦
    if i.1 + 1 < m then {⟨i.1, by omega⟩} else {j : Fin M | m - 1 ≤ j.1}
  have hadj_step : ∀ (a : ℕ) (ha : a + 1 < M),
      (cycleGraph M).Adj ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
    intro a ha
    rw [cycleGraph_adj']
    right
    exact (fin_sub_val_eq_one_iff (by omega) ⟨a, by omega⟩ ⟨a + 1, ha⟩).mpr (Or.inl rfl)
  have hadj_wrap : (cycleGraph M).Adj ⟨M - 1, by omega⟩ ⟨0, by omega⟩ := by
    rw [cycleGraph_adj']
    right
    exact (fin_sub_val_eq_one_iff (by omega) ⟨M - 1, by omega⟩ ⟨0, by omega⟩).mpr
      (Or.inr ⟨rfl, rfl⟩)
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    by_cases hlt : i.1 + 1 < m
    · simp only [B, hlt, ↓reduceIte]
      exact Set.singleton_nonempty _
    · simp only [B, hlt, ↓reduceIte]
      exact ⟨⟨m - 1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩
  · intro i
    by_cases hlt : i.1 + 1 < m
    · have hBi : B i = {⟨i.1, by omega⟩} := by simp [B, hlt]
      rw [hBi, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨⟨i.1, by omega⟩, Set.mem_singleton _⟩⟩⟩
    · have hBi : B i = {j : Fin M | m - 1 ≤ j.1} := by simp [B, hlt]
      rw [hBi]
      have hreach : ∀ (t : ℕ) (ht : m - 1 + t < M),
          ((cycleGraph M).induce {j : Fin M | m - 1 ≤ j.1}).Reachable
            ⟨⟨m - 1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩
            ⟨⟨m - 1 + t, ht⟩, by simp only [Set.mem_ofPred_eq]; omega⟩ := by
        intro t
        induction t with
        | zero => intro _; exact .refl _
        | succ t ih =>
          intro ht
          have hstep : ((cycleGraph M).induce {j : Fin M | m - 1 ≤ j.1}).Adj
              ⟨⟨m - 1 + t, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩
              ⟨⟨m - 1 + (t + 1), ht⟩, by simp only [Set.mem_ofPred_eq]; omega⟩ := by
            rw [induce_adj]
            exact hadj_step (m - 1 + t) ht
          exact (ih (by omega)).trans hstep.reachable
      rw [connected_iff]
      refine ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ↦ ?_,
        ⟨⟨⟨m - 1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩⟩⟩
      have hj₁_le : m - 1 ≤ j₁.1 := hj₁
      have hj₂_le : m - 1 ≤ j₂.1 := hj₂
      have hj₁_eq : (⟨j₁, hj₁⟩ : {j : Fin M | m - 1 ≤ j.1}) =
          ⟨⟨m - 1 + (j₁.1 - (m - 1)), by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩ := by
        apply Subtype.ext; apply Fin.ext; dsimp only; omega
      have hj₂_eq : (⟨j₂, hj₂⟩ : {j : Fin M | m - 1 ≤ j.1}) =
          ⟨⟨m - 1 + (j₂.1 - (m - 1)), by omega⟩, by simp only [Set.mem_ofPred_eq]; omega⟩ := by
        apply Subtype.ext; apply Fin.ext; dsimp only; omega
      rw [hj₁_eq, hj₂_eq]
      exact (hreach _ _).symm.trans (hreach _ _)
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro j hj₁ hj₂
    dsimp only [B] at hj₁ hj₂
    split_ifs at hj₁ hj₂ with h₁ h₂
    · have heq : j.1 = i₁.1 := congrArg Fin.val (Set.mem_singleton_iff.mp hj₁)
      have heq' : j.1 = i₂.1 := congrArg Fin.val (Set.mem_singleton_iff.mp hj₂)
      exact hne (Fin.ext (heq.symm.trans heq'))
    · have heq : j.1 = i₁.1 := congrArg Fin.val (Set.mem_singleton_iff.mp hj₁)
      have hge : m - 1 ≤ j.1 := hj₂
      omega
    · have heq : j.1 = i₂.1 := congrArg Fin.val (Set.mem_singleton_iff.mp hj₂)
      have hge : m - 1 ≤ j.1 := hj₁
      omega
    · exact hne (Fin.ext (by omega))
  · have hdir : ∀ ⦃i₁ i₂ : Fin m⦄, (i₂ - i₁).val = 1 →
        ∃ x ∈ B i₁, ∃ y ∈ B i₂, (cycleGraph M).Adj x y := by
      intro i₁ i₂ hdiff
      rcases (fin_sub_val_eq_one_iff (by omega) i₁ i₂).mp hdiff with hi₂ | ⟨hi₁, hi₂⟩
      · have hlt : i₁.1 + 1 < m := by omega
        refine ⟨⟨i₁.1, by omega⟩, ?_, ⟨i₁.1 + 1, by omega⟩, ?_, hadj_step i₁.1 (by omega)⟩
        · simp [B, hlt]
        · by_cases hlt₂ : i₂.1 + 1 < m
          · have hBi₂ : B i₂ = {⟨i₁.1 + 1, by omega⟩} := by
              simp only [B, hlt₂, ↓reduceIte]
              congr 1; ext; exact hi₂
            rw [hBi₂]
            exact Set.mem_singleton _
          · simp only [B, hlt₂, ↓reduceIte, Set.mem_ofPred_eq]
            omega
      · have hlt : ¬ i₁.1 + 1 < m := by omega
        refine ⟨⟨M - 1, by omega⟩, ?_, ⟨0, by omega⟩, ?_, hadj_wrap⟩
        · simp only [B, hlt, ↓reduceIte, Set.mem_ofPred_eq]
          omega
        · have h0lt : i₂.1 + 1 < m := by omega
          have hBi₂ : B i₂ = {⟨0, by omega⟩} := by
            simp only [B, h0lt, ↓reduceIte]
            congr 1
            ext
            exact hi₂
          rw [hBi₂]
          exact Set.mem_singleton _
    intro i₁ i₂ hadj
    rcases cycleGraph_adj'.mp hadj with h1 | h2
    · obtain ⟨y, hy, x, hx, hxy⟩ := hdir h1
      exact ⟨x, hx, y, hy, hxy.symm⟩
    · exact hdir h2

private lemma cycleGraph_double_isMinor_boxProd_hypercubeOne {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph (2 * n)).IsMinor (cycleGraph n □ hypercubeGraph 1) := by
  let φ : Fin (2 * n) → Fin n × (Fin 1 → Bool) := fun k ↦
    if hk : k.1 < n then (⟨k.1, hk⟩, fun _ ↦ false)
    else (⟨2 * n - 1 - k.1, by omega⟩, fun _ ↦ true)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hEq
    dsimp only [φ] at hEq
    split_ifs at hEq with h₁ h₂
    · exact Fin.ext (congrArg (fun p : Fin n × (Fin 1 → Bool) ↦ p.1.1) hEq)
    · have hb : (false : Bool) = true := congrFun (congrArg Prod.snd hEq) 0
      exact False.elim (Bool.false_ne_true hb)
    · have hb : (true : Bool) = false := congrFun (congrArg Prod.snd hEq) 0
      exact False.elim (Bool.false_ne_true hb.symm)
    · have hval : 2 * n - 1 - k₁.1 = 2 * n - 1 - k₂.1 :=
        congrArg (fun p : Fin n × (Fin 1 → Bool) ↦ p.1.1) hEq
      exact Fin.ext (by omega)
  have hbool_adj : (hypercubeGraph 1).Adj (fun _ : Fin 1 ↦ false) (fun _ : Fin 1 ↦ true) := by
    rw [hypercubeGraph_adj]
    exact ⟨0, Bool.false_ne_true, fun j hj ↦ False.elim (hj (Fin.eq_zero j))⟩
  have hdir : ∀ ⦃k₁ k₂ : Fin (2 * n)⦄, (k₂ - k₁).val = 1 →
      (cycleGraph n □ hypercubeGraph 1).Adj (φ k₁) (φ k₂) := by
    intro k₁ k₂ hdiff
    rcases (fin_sub_val_eq_one_iff (by omega) k₁ k₂).mp hdiff with hk₂ | ⟨hk₁, hk₂⟩
    · by_cases h1 : k₁.1 + 1 < n
      · have h1' : k₁.1 < n := by omega
        have h2' : k₂.1 < n := by omega
        have hφ1 : φ k₁ = (⟨k₁.1, h1'⟩, fun _ ↦ false) := by simp [φ, h1']
        have hφ2 : φ k₂ = (⟨k₂.1, h2'⟩, fun _ ↦ false) := by simp [φ, h2']
        rw [hφ1, hφ2, boxProd_adj]
        left
        refine ⟨?_, rfl⟩
        rw [cycleGraph_adj']
        right
        exact (fin_sub_val_eq_one_iff hn ⟨k₁.1, h1'⟩ ⟨k₂.1, h2'⟩).mpr (Or.inl hk₂)
      · by_cases h2 : k₁.1 + 1 = n
        · have h1' : k₁.1 < n := by omega
          have h2' : ¬ k₂.1 < n := by omega
          have hφ1 : φ k₁ = (⟨k₁.1, h1'⟩, fun _ ↦ false) := by simp [φ, h1']
          have hφ2 : φ k₂ = (⟨2 * n - 1 - k₂.1, by omega⟩, fun _ ↦ true) := by simp [φ, h2']
          rw [hφ1, hφ2, boxProd_adj]
          right
          exact ⟨hbool_adj, Fin.ext (by dsimp only; omega)⟩
        · have h1' : ¬ k₁.1 < n := by omega
          have h2' : ¬ k₂.1 < n := by omega
          have hφ1 : φ k₁ = (⟨2 * n - 1 - k₁.1, by omega⟩, fun _ ↦ true) := by simp [φ, h1']
          have hφ2 : φ k₂ = (⟨2 * n - 1 - k₂.1, by omega⟩, fun _ ↦ true) := by simp [φ, h2']
          rw [hφ1, hφ2, boxProd_adj]
          left
          refine ⟨?_, rfl⟩
          rw [cycleGraph_adj']
          left
          exact (fin_sub_val_eq_one_iff hn ⟨2 * n - 1 - k₂.1, by omega⟩
            ⟨2 * n - 1 - k₁.1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
    · have h1' : ¬ k₁.1 < n := by omega
      have h2' : k₂.1 < n := by omega
      have hφ1 : φ k₁ = (⟨2 * n - 1 - k₁.1, by omega⟩, fun _ ↦ true) := by simp [φ, h1']
      have hφ2 : φ k₂ = (⟨k₂.1, h2'⟩, fun _ ↦ false) := by simp [φ, h2']
      rw [hφ1, hφ2, boxProd_adj]
      right
      exact ⟨hbool_adj.symm, Fin.ext (by dsimp only; omega)⟩
  refine _root_.SimpleGraph.IsMinor.of_injective_of_adj hφ_inj fun k₁ k₂ hadj ↦ ?_
  rcases cycleGraph_adj'.mp hadj with h1 | h2
  · exact (hdir h1).symm
  · exact hdir h2

private lemma cycleGraph_two_pow_isMinor_hypercubeGraph :
    ∀ r : ℕ, 2 ≤ r → (cycleGraph (2 ^ r)).IsMinor (hypercubeGraph r) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr2 : r = 1
    · subst hr2
      exact (hypercubeGraphTwoIsoCycleGraphFour.isMinor_congr_right).mpr
        (_root_.SimpleGraph.IsMinor.refl _)
    · have hr' : 2 ≤ r := by omega
      have hpow : 2 ≤ 2 ^ r := by
        calc 2 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr'
      have heq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [heq]
      have h1 : (cycleGraph (2 * 2 ^ r)).IsMinor (cycleGraph (2 ^ r) □ hypercubeGraph 1) :=
        cycleGraph_double_isMinor_boxProd_hypercubeOne hpow
      have h2 : (cycleGraph (2 ^ r) □ hypercubeGraph 1).IsMinor
          (hypercubeGraph r □ hypercubeGraph 1) :=
        IsMinor.boxProd_left (ih hr')
      exact (hypercubeGraphAddIsoBoxProd r 1).isMinor_congr_right.mpr (h1.trans h2)

/-- For every `r ≥ 2` and every `3 ≤ m ≤ 2 ^ r`, the cycle graph `cycleGraph m` is a minor of the
`r`-dimensional hypercube `hypercubeGraph r`. -/
theorem cycleGraph_isMinor_hypercubeGraph {r m : ℕ} (hr : 2 ≤ r) (hm : 3 ≤ m) (hle : m ≤ 2 ^ r) :
    (cycleGraph m).IsMinor (hypercubeGraph r) :=
  (cycleGraph_isMinor_cycleGraph_of_le hm hle).trans
    (cycleGraph_two_pow_isMinor_hypercubeGraph r hr)

/-- Dimension monotonicity of hypercube minors: if `a ≤ b`, then `hypercubeGraph a` is a minor of
`hypercubeGraph b`. -/
theorem hypercubeGraph_isMinor_of_le {a b : ℕ} (h : a ≤ b) :
    (hypercubeGraph a).IsMinor (hypercubeGraph b) := by
  let φ : (Fin a → Bool) → (Fin b → Bool) := fun x i ↦
    if hi : i.1 < a then x ⟨i.1, hi⟩ else false
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    funext i
    have hi : i.1 < a := i.2
    have hval := congrFun hxy ⟨i.1, by omega⟩
    simpa [φ, hi] using hval
  refine _root_.SimpleGraph.IsMinor.of_injective_of_adj hφ_inj fun x y hadj ↦ ?_
  rw [hypercubeGraph_adj] at hadj ⊢
  rcases hadj with ⟨i, hne, heq⟩
  refine ⟨⟨i.1, by omega⟩, by simpa [φ, i.2] using hne, fun j hj ↦ ?_⟩
  dsimp only [φ]
  split_ifs with hj_lt
  · exact heq ⟨j.1, hj_lt⟩ (fun hji ↦ hj (Fin.ext (show j.1 = i.1 from congrArg Fin.val hji)))
  · rfl

private def piBoxProdHypercubeOneIso (n : ℕ) :
    piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1) ≃g hypercubeGraph n where
  toFun x i := x i 0
  invFun y i _ := y i
  left_inv x := funext fun i ↦ funext fun j ↦ by rw [Fin.eq_zero j]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, piBoxProd_adj]
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨i, ⟨0, hne, fun t ht ↦ False.elim (ht (Fin.eq_zero t))⟩, fun j hj ↦ ?_⟩
      funext t
      rw [Fin.eq_zero t]
      exact heq j hj
    · rintro ⟨i, ⟨t, hne, _⟩, heq⟩
      refine ⟨i, by rwa [Fin.eq_zero t] at hne, fun j hj ↦ congrFun (heq j hj) 0⟩

private lemma add_eight_le_two_pow : ∀ k : ℕ, 4 ≤ k → k + 8 ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3
      decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ]
      omega

private lemma isMinorUniversal_of_lt_one {V : Type*} (G : SimpleGraph V) {m : ℝ} (hm : m < 1) :
    IsMinorUniversal G m := by
  rw [isMinorUniversal_iff]
  intro k H hiso hedge
  have hzero : H.edgeSet.ncard = 0 := by
    by_contra hne
    have hge : (1 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := hiso ⟨0, Nat.pos_of_ne_zero hne⟩
    have hpos : 0 < H.edgeSet.ncard :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(⟨0, Nat.pos_of_ne_zero hne⟩, w), hw⟩
    omega
  subst hk0
  exact _root_.SimpleGraph.IsMinor.of_injective_of_adj (f := Fin.elim0)
    (fun u ↦ u.elim0) (fun {u} ↦ u.elim0)

/-- Lower bound for hypercube minor-universality: there exists an absolute constant `c > 0` such
that for every `d ≥ 1`, the `d`-dimensional hypercube `hypercubeGraph d` is
`c * (2 ^ d / d)`-minor-universal. -/
theorem exists_const_isMinorUniversal_hypercubeGraph :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
      IsMinorUniversal (hypercubeGraph d) (c * ((2 : ℝ) ^ d / (d : ℝ))) := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 16, by positivity, fun d hd ↦ ?_⟩
  by_cases hd16 : d < 16
  · refine isMinorUniversal_of_lt_one (hypercubeGraph d) ?_
    have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ 15 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : (2 : ℝ) ^ d / (d : ℝ) ≤ (2 : ℝ) ^ 15 := by
      calc
        (2 : ℝ) ^ d / (d : ℝ) ≤ (2 : ℝ) ^ d / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hd_pos
        _ = (2 : ℝ) ^ d := div_one _
        _ ≤ (2 : ℝ) ^ 15 := hpow
    calc
      (1 : ℝ) / (2 : ℝ) ^ 16 * ((2 : ℝ) ^ d / (d : ℝ))
          ≤ (1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ 15 := by
            exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ < 1 := by norm_num
  · let k : ℕ := Nat.log 2 d
    have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ d)
    have hpow_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) d
    have hk8 : k + 8 ≤ d := (add_eight_le_two_pow k hk4).trans hpow_le
    let r : ℕ := k + 4
    let n : ℕ := d - r - 3
    have hn1 : 1 ≤ n := by omega
    have hr2 : 2 ≤ r := by omega
    have hsum_d : 2 + (r + (1 + n)) = d := by omega
    have hcycle_ge : 3 ≤ 6 * n - 2 := by omega
    have hcycle_le : 6 * n - 2 ≤ 2 ^ r := by
      have h8 : 2 ^ r = 8 * 2 ^ (k + 1) := by
        have : r = (k + 1) + 3 := by omega
        rw [this, Nat.pow_add]
        ring
      omega
    have hcardQ2 : Fintype.card (Fin 2 → Bool) = 4 := by simp
    have hcardQ1 : Fintype.card (Fin 1 → Bool) = 2 := by simp
    have huniv_prod := isMinorUniversal_product_lower_bound hn1
      (n := n) (k := 2)
      (H₄ := hypercubeGraph 2) (Hₖ := hypercubeGraph 1)
      (G := fun _ : Fin n ↦ hypercubeGraph 1)
      (connected_hypercubeGraph 2) hcardQ2
      (connected_hypercubeGraph 1) hcardQ1
      (fun _ ↦ connected_hypercubeGraph 1) (fun _ ↦ by simp)
    have hminor_prod :
        (hypercubeGraph 2 □
          (cycleGraph (6 * n - 2) □
            (hypercubeGraph 1 □ piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1)))).IsMinor
          (hypercubeGraph d) := by
      have hm1 : (piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1)).IsMinor (hypercubeGraph n) :=
        (piBoxProdHypercubeOneIso n).isMinor_congr_left.mpr (_root_.SimpleGraph.IsMinor.refl _)
      have hm2 : (hypercubeGraph 1 □ piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1)).IsMinor
          (hypercubeGraph (1 + n)) :=
        (hypercubeGraphAddIsoBoxProd 1 n).isMinor_congr_right.mpr (IsMinor.boxProd_right hm1)
      have hm3 : (cycleGraph (6 * n - 2)).IsMinor (hypercubeGraph r) :=
        cycleGraph_isMinor_hypercubeGraph hr2 hcycle_ge hcycle_le
      have hm4 : (cycleGraph (6 * n - 2) □
          (hypercubeGraph 1 □ piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1))).IsMinor
          (hypercubeGraph (r + (1 + n))) :=
        (hypercubeGraphAddIsoBoxProd r (1 + n)).isMinor_congr_right.mpr (IsMinor.boxProd hm3 hm2)
      have hm5 : (hypercubeGraph 2 □
          (cycleGraph (6 * n - 2) □
            (hypercubeGraph 1 □ piBoxProd (fun _ : Fin n ↦ hypercubeGraph 1)))).IsMinor
          (hypercubeGraph (2 + (r + (1 + n)))) :=
        (hypercubeGraphAddIsoBoxProd 2 (r + (1 + n))).isMinor_congr_right.mpr
          (IsMinor.boxProd_right hm4)
      exact hm5.trans (hypercubeGraph_isMinor_of_le (le_of_eq hsum_d))
    have huniv_Q : IsMinorUniversal (hypercubeGraph d) ((1 / 16 : ℝ) * (2 : ℝ) ^ n) := by
      have hprod_eq : (∏ _i : Fin n, (Fintype.card (Fin 1 → Bool) : ℝ)) = (2 : ℝ) ^ n := by
        simp [hcardQ1]
      rw [hprod_eq] at huniv_prod
      exact huniv_prod.of_isMinor hminor_prod
    refine huniv_Q.mono ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpow_real : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast hpow_le
    have hd_split : d = n + k + 7 := by omega
    have hmul : (1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ d ≤
        (1 / 16 : ℝ) * (2 : ℝ) ^ n * (d : ℝ) := by
      have hpow_d : (2 : ℝ) ^ d = (2 : ℝ) ^ n * (2 : ℝ) ^ k * (2 : ℝ) ^ 7 := by
        rw [hd_split, pow_add, pow_add]
      have hconst : (1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ 7 ≤ (1 / 16 : ℝ) := by norm_num
      calc
        (1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ d
            = ((1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ 7) * (2 : ℝ) ^ n * (2 : ℝ) ^ k := by
              rw [hpow_d]; ring
        _ ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ n * (d : ℝ) := by gcongr
    have hrew : (1 : ℝ) / (2 : ℝ) ^ 16 * ((2 : ℝ) ^ d / (d : ℝ)) =
        ((1 : ℝ) / (2 : ℝ) ^ 16 * (2 : ℝ) ^ d) / (d : ℝ) := by ring
    rw [hrew]
    exact (div_le_iff₀ hd_pos).mpr hmul

end HypercubeLowerBound

end SimpleGraph

end Papers.arxiv_2501_13730
