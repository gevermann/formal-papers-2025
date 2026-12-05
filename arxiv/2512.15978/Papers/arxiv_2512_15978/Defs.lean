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

public import PaperLib.Combinatorics.ExtremalGraphTheory.RainbowTuran
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Set.Card

/-!
# Brooms, Edge-Coloring Predicates, and Good Subgraphs

This module defines the broom graph $B_{k,\ell}$ with length-$\ell$ handle and $k$ total edges
(`broomGraph k ℓ`), the $k$-edge-colored and $k$-edge-colorable predicates from Section 1.1 of
`arXiv:2512.15978`, good and bad subgraphs of $K_{k+1}$ from Section 2, and bidirectional
characterizations of rainbow copies of $B_{k,2}$ via a length-$2$ handle $w\text{-}u\text{-}v$
together with $k - 2$ distinct-colored bristles at $v$. All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_15978.broomGraph`: the broom $B_{k,\ell}$ on `Fin (k + 1)` with handle
  $0 - 1 - \dots - \ell$ (`0 < j = i + 1 ≤ ℓ`) and bristles $\{\ell, j\}$ for $\ell < j \le k$.
- `Papers.arxiv_2512_15978.broomGraph_isTree`,
  `Papers.arxiv_2512_15978.card_edgeFinset_broomGraph`,
  `Papers.arxiv_2512_15978.broomGraph_two_two_iso_pathGraph_three`: tree property, exact edge
  count $k$, and isomorphism $B_{2,2} \cong P_2$ (`pathGraph 3`).
- `Papers.arxiv_2512_15978.IsKEdgeColoring`, `Papers.arxiv_2512_15978.IsKEdgeColorable`:
  exact-image-size $k$-edge-coloring predicate and proper $k$-edge-colorability from Section 1.1.
- `Papers.arxiv_2512_15978.IsGoodSubgraph`, `Papers.arxiv_2512_15978.IsBadSubgraph`:
  $\frac{k^2}{2}$-edge subgraphs of $K_{k+1}$ without (respectively with) a vertex of degree
  $k - 1$.
- `Papers.arxiv_2512_15978.exists_rainbowCopy_broomGraph_two_of_handle_bristles`,
  `Papers.arxiv_2512_15978.exists_handle_bristles_of_rainbowCopy_broomGraph_two`: exact
  vertex-and-color characterization of rainbow $B_{k,2}$ copies.

## Source correspondence

- `main.tex`, lines 88–95, 177–188, 193–236, and 354:
  broom definition $B_{k,\ell}$, Figure 1, Figure 2,
  Section 1.1 notation, and good/bad subgraphs of $K_{k+1}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_15978

open Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Broom graphs $B_{k,\ell}$ -/

section BroomGraph

private def broomAdjProp (k ℓ : ℕ) (i j : Fin (k + 1)) : Prop :=
  (i.val + 1 = j.val ∧ j.val ≤ ℓ) ∨
  (j.val + 1 = i.val ∧ i.val ≤ ℓ) ∨
  (i.val = ℓ ∧ ℓ < j.val) ∨
  (j.val = ℓ ∧ ℓ < i.val)

/-- The broom $B_{k,\ell}$ on `Fin (k + 1)` with length-$\ell$ handle $0 - 1 - \dots - \ell$ and
$k - \ell$ pendant bristles attached to vertex $\ell$ (for $\ell \le k$, $B_{k,\ell}$ has $k$
total edges). -/
def broomGraph (k ℓ : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj i j := broomAdjProp k ℓ i j
  symm := ⟨fun {_ _} h ↦ by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega⟩

/-- Propositional unfolding of `broomGraph` adjacency. -/
lemma broomGraph_adj_def (k ℓ : ℕ) (i j : Fin (k + 1)) :
    (broomGraph k ℓ).Adj i j ↔
      (i.val + 1 = j.val ∧ j.val ≤ ℓ) ∨
      (j.val + 1 = i.val ∧ i.val ≤ ℓ) ∨
      (i.val = ℓ ∧ ℓ < j.val) ∨
      (j.val = ℓ ∧ ℓ < i.val) :=
  Iff.rfl

@[simp]
theorem broomGraph_adj {k ℓ : ℕ} {i j : Fin (k + 1)} :
    (broomGraph k ℓ).Adj i j ↔
      (i.val + 1 = j.val ∧ j.val ≤ ℓ) ∨
      (j.val + 1 = i.val ∧ i.val ≤ ℓ) ∨
      (i.val = ℓ ∧ ℓ < j.val) ∨
      (j.val = ℓ ∧ ℓ < i.val) :=
  Iff.rfl

instance instDecidableRelBroomGraphAdj (k ℓ : ℕ) : DecidableRel (broomGraph k ℓ).Adj :=
  fun i j ↦ decidable_of_iff' _ (broomGraph_adj (k := k) (ℓ := ℓ) (i := i) (j := j))

/-- Parent vertex on the rooted tree `broomGraph k ℓ` (for `0 < m ≤ k`). -/
private def broomParent (ℓ m : ℕ) : ℕ :=
  if m ≤ ℓ then m - 1 else ℓ

private lemma broomParent_lt {ℓ m : ℕ} (hm : 0 < m) : broomParent ℓ m < m := by
  dsimp [broomParent]
  split_ifs with h <;> omega

private def broomParentFin {k ℓ : ℕ} (j : Fin k) : Fin (k + 1) :=
  ⟨broomParent ℓ (j.val + 1), by
    have hlt : broomParent ℓ (j.val + 1) < j.val + 1 := broomParent_lt (Nat.succ_pos j.val)
    exact lt_trans hlt (Nat.succ_lt_succ j.isLt)⟩

private def broomChildFin {k : ℕ} (j : Fin k) : Fin (k + 1) :=
  ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private lemma broomGraph_adj_parent {k ℓ : ℕ} (j : Fin k) :
    (broomGraph k ℓ).Adj (broomParentFin (ℓ := ℓ) j) (broomChildFin j) := by
  rw [broomGraph_adj]
  dsimp [broomParentFin, broomChildFin, broomParent]
  split_ifs with h
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))

private theorem mem_edgeSet_broomGraph_iff {k ℓ : ℕ} {e : Sym2 (Fin (k + 1))} :
    e ∈ (broomGraph k ℓ).edgeSet ↔
      ∃ j : Fin k, e = s(broomParentFin (ℓ := ℓ) j, broomChildFin j) := by
  refine Sym2.ind (fun a b ↦ ?_) e
  constructor
  · intro h
    rw [mem_edgeSet, broomGraph_adj] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      have hb : b.val - 1 + 1 = b.val := by omega
      have hp : broomParent ℓ (b.val - 1 + 1) = a.val := by
        rw [hb]; dsimp [broomParent]; rw [ite_eq_left_iff.2 (fun h' ↦ absurd h2 h')]; omega
      rw [Sym2.eq_iff]
      exact Or.inl ⟨Fin.ext hp.symm, Fin.ext hb.symm⟩
    · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
      have ha : a.val - 1 + 1 = a.val := by omega
      have hp : broomParent ℓ (a.val - 1 + 1) = b.val := by
        rw [ha]; dsimp [broomParent]; rw [ite_eq_left_iff.2 (fun h' ↦ absurd h2 h')]; omega
      rw [Sym2.eq_iff]
      exact Or.inr ⟨Fin.ext ha.symm, Fin.ext hp.symm⟩
    · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      have hb : b.val - 1 + 1 = b.val := by omega
      have hp : broomParent ℓ (b.val - 1 + 1) = a.val := by
        rw [hb]; dsimp [broomParent]; rw [ite_eq_right_iff.2 (by omega)]; exact h1.symm
      rw [Sym2.eq_iff]
      exact Or.inl ⟨Fin.ext hp.symm, Fin.ext hb.symm⟩
    · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
      have ha : a.val - 1 + 1 = a.val := by omega
      have hp : broomParent ℓ (a.val - 1 + 1) = b.val := by
        rw [ha]; dsimp [broomParent]; rw [ite_eq_right_iff.2 (by omega)]; exact h1.symm
      rw [Sym2.eq_iff]
      exact Or.inr ⟨Fin.ext ha.symm, Fin.ext hp.symm⟩
  · rintro ⟨j, heq⟩
    have hadj : s(broomParentFin (ℓ := ℓ) j, broomChildFin j) ∈ (broomGraph k ℓ).edgeSet :=
      broomGraph_adj_parent j
    rwa [heq]

/-- For all `k, ℓ : ℕ`, `broomGraph k ℓ` has exactly $k$ edges (when `ℓ ≤ k`, this is the broom
$B_{k,\ell}$; when `ℓ > k`, it degenerates to the $k$-edge path on `Fin (k + 1)`). -/
theorem card_edgeFinset_broomGraph {k ℓ : ℕ} :
    #(broomGraph k ℓ).edgeFinset = k := by
  let emb : Fin k → Sym2 (Fin (k + 1)) := fun j ↦
    s(broomParentFin (ℓ := ℓ) j, broomChildFin j)
  have hinj : Function.Injective emb := by
    intro j₁ j₂ h
    dsimp [emb] at h
    rw [Sym2.eq_iff] at h
    have hlt₁ : broomParent ℓ (j₁.val + 1) < j₁.val + 1 := broomParent_lt (Nat.succ_pos j₁.val)
    have hlt₂ : broomParent ℓ (j₂.val + 1) < j₂.val + 1 := broomParent_lt (Nat.succ_pos j₂.val)
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val h2
      dsimp [broomChildFin] at hv
      exact Fin.ext (by omega)
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp [broomParentFin, broomChildFin] at hv1 hv2
      omega
  have himg : Finset.univ.image emb = (broomGraph k ℓ).edgeFinset := by
    ext e
    rw [Finset.mem_image, mem_edgeFinset, mem_edgeSet_broomGraph_iff]
    exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, hj.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Set-cardinality form of `card_edgeFinset_broomGraph`: `(broomGraph k ℓ).edgeSet.ncard = k`. -/
theorem ncard_edgeSet_broomGraph {k ℓ : ℕ} :
    (broomGraph k ℓ).edgeSet.ncard = k := by
  classical
  rw [Set.ncard_eq_toFinset_card' (broomGraph k ℓ).edgeSet, Set.toFinset_card,
    ← edgeFinset_card]
  convert card_edgeFinset_broomGraph (k := k) (ℓ := ℓ)

private lemma broomGraph_reachable_zero (k ℓ : ℕ) :
    ∀ m : ℕ, (hm : m < k + 1) → (broomGraph k ℓ).Reachable ⟨0, Nat.succ_pos k⟩ ⟨m, hm⟩
  | 0, _ => Reachable.refl _
  | m + 1, hm => by
    have hlt : broomParent ℓ (m + 1) < m + 1 := broomParent_lt (Nat.succ_pos m)
    have hp_reach := broomGraph_reachable_zero k ℓ (broomParent ℓ (m + 1)) (lt_trans hlt hm)
    have hadj := broomGraph_adj_parent (ℓ := ℓ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    exact hp_reach.trans hadj.reachable
termination_by m => m

/-- For all `k` and `ℓ`, `broomGraph k ℓ` is connected. -/
theorem broomGraph_connected (k ℓ : ℕ) : (broomGraph k ℓ).Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  exact (broomGraph_reachable_zero k ℓ u.val u.isLt).symm.trans
    (broomGraph_reachable_zero k ℓ v.val v.isLt)

/-- For all `k, ℓ : ℕ`, `broomGraph k ℓ` is a tree. -/
theorem broomGraph_isTree {k ℓ : ℕ} : (broomGraph k ℓ).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨broomGraph_connected k ℓ, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_broomGraph, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The degenerate broom $B_{2,2}$ is isomorphic to the $2$-edge path `pathGraph 3`. -/
def broomGraph_two_two_iso_pathGraph_three : broomGraph 2 2 ≃g pathGraph 3 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    revert a b
    decide

end BroomGraph

/-! ### 2. $k$-edge-colorings, $k$-edge-colorability, and good/bad subgraphs -/

section EdgeColoringAndGoodSubgraphs

variable {V α : Type*}

/-- An edge-coloring `c : G.EdgeLabeling α` is a *$k$-edge-coloring* of `G` if the image
`Set.range c` is finite and has size `k` (Section 1.1 of `arXiv:2512.15978`). -/
def IsKEdgeColoring (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) : Prop :=
  (Set.range c).Finite ∧ (Set.range c).ncard = k

/-- Propositional unfolding of `IsKEdgeColoring`. -/
lemma isKEdgeColoring_def (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) :
    IsKEdgeColoring G k c ↔ (Set.range c).Finite ∧ (Set.range c).ncard = k :=
  Iff.rfl

@[simp]
theorem isKEdgeColoring_iff {G : SimpleGraph V} {k : ℕ} {c : G.EdgeLabeling α} :
    IsKEdgeColoring G k c ↔ (Set.range c).Finite ∧ (Set.range c).ncard = k :=
  Iff.rfl

/-- A graph `G` is *$k$-edge-colorable* if `G` admits a proper edge-coloring using at most `k`
colors, i.e. `G.lineGraph.Colorable k` (equivalently, a proper coloring
`G.EdgeLabeling (Fin k)`). -/
def IsKEdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.lineGraph.Colorable k

/-- Propositional unfolding of `IsKEdgeColorable`. -/
lemma isKEdgeColorable_def (G : SimpleGraph V) (k : ℕ) :
    IsKEdgeColorable G k ↔ G.lineGraph.Colorable k :=
  Iff.rfl

@[simp]
theorem isKEdgeColorable_iff {G : SimpleGraph V} {k : ℕ} :
    IsKEdgeColorable G k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring

/-- A subgraph $H$ of $K_{k+1}$ (represented as a simple graph on a vertex type $V$ of size
$k + 1$) is *good* if $|E(H)| = k^2 / 2$ and $H$ has no vertex of degree $k - 1$ (`main.tex`,
line 354). -/
def IsGoodSubgraph [Fintype V] (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∀ v : V, H.degree v ≠ k - 1

/-- Propositional unfolding of `IsGoodSubgraph`. -/
lemma isGoodSubgraph_def [Fintype V] (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsGoodSubgraph k H ↔
      Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∀ v : V, H.degree v ≠ k - 1 :=
  Iff.rfl

@[simp]
theorem isGoodSubgraph_iff [Fintype V] {k : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] :
    IsGoodSubgraph k H ↔
      Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∀ v : V, H.degree v ≠ k - 1 :=
  Iff.rfl

/-- A $\frac{k^2}{2}$-edge subgraph $H$ of $K_{k+1}$ is *bad* if it contains at least one vertex
of degree $k - 1$ (`main.tex`, line 354). -/
def IsBadSubgraph [Fintype V] (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∃ v : V, H.degree v = k - 1

/-- Propositional unfolding of `IsBadSubgraph`. -/
lemma isBadSubgraph_def [Fintype V] (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsBadSubgraph k H ↔
      Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∃ v : V, H.degree v = k - 1 :=
  Iff.rfl

@[simp]
theorem isBadSubgraph_iff [Fintype V] {k : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] :
    IsBadSubgraph k H ↔
      Fintype.card V = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ ∃ v : V, H.degree v = k - 1 :=
  Iff.rfl

end EdgeColoringAndGoodSubgraphs

/-! ### 3. Rainbow $B_{k,2}$ handle-and-bristles characterization -/

section RainbowBroomTwo

variable {V α : Type*}

private def broomTwoMap {k : ℕ} {S : Finset V} (w u v : V) (eS : Fin (k - 2) ≃ S) :
    Fin (k + 1) → V
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => v
  | ⟨n + 3, hn⟩ => (eS ⟨n, by omega⟩).1

private def broomTwoEdgeColor {G : SimpleGraph V} {α : Type*} (c : G.EdgeLabeling α)
    {k : ℕ} {w u v : V} (hwu : G.Adj w u) (huv : G.Adj u v)
    {S : Finset V} (eS : Fin (k - 2) ≃ S) (hS_adj : ∀ z ∈ S, G.Adj v z) : Fin k → α
  | ⟨0, _⟩ => c.get w u hwu
  | ⟨1, _⟩ => c.get u v huv
  | ⟨n + 2, hn⟩ => c.get v (eS ⟨n, by omega⟩).1 (hS_adj _ (eS _).2)

/-- Constructing a rainbow copy of $B_{k,2}$ ($k \ge 2$) in $(G, c)$ under a proper edge-coloring
$c$: given a length-$2$ path $w - u - v$ (`w ≠ v`, `G.Adj w u`, `G.Adj u v`) and a set $S$ of
$k - 2$ neighbors of $v$ disjoint from $\{w, u\}$ none of whose edges to $v$ has color $c(wu)$,
properness of $c$ at $u$ and $v$ automatically ensures all $k$ edges of the resulting $B_{k,2}$
copy have pairwise distinct colors. -/
theorem exists_rainbowCopy_broomGraph_two_of_handle_bristles {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hprop : G.IsProperEdgeColoring c) {k : ℕ} (hk : 2 ≤ k)
    {w u v : V} (hwv : w ≠ v) (hwu : G.Adj w u) (huv : G.Adj u v)
    (S : Finset V) (hS_card : #S = k - 2)
    (hS_adj : ∀ z ∈ S, G.Adj v z)
    (hw_not : w ∉ S) (hu_not : u ∉ S)
    (hcol_ne : ∀ z ∈ S, (hz : G.Adj v z) → c.get v z hz ≠ c.get w u hwu) :
    ∃ f : Copy (broomGraph k 2) G, IsRainbowCopy c f := by
  classical
  let eS : Fin (k - 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  have hw_ne_u : w ≠ u := hwu.ne
  have hu_ne_v : u ≠ v := huv.ne
  have hv_not : v ∉ S := fun hvS ↦ (hS_adj v hvS).ne rfl
  have hφ_inj : Function.Injective (broomTwoMap w u v eS) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hij
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b
    · rfl
    · exact False.elim (hw_ne_u hij)
    · exact False.elim (hwv hij)
    · change w = (eS ⟨b, _⟩).1 at hij
      exact False.elim (hw_not (hij ▸ (eS ⟨b, by omega⟩).2))
    · exact False.elim (hw_ne_u hij.symm)
    · rfl
    · exact False.elim (hu_ne_v hij)
    · change u = (eS ⟨b, _⟩).1 at hij
      exact False.elim (hu_not (hij ▸ (eS ⟨b, by omega⟩).2))
    · exact False.elim (hwv hij.symm)
    · exact False.elim (hu_ne_v hij.symm)
    · rfl
    · change v = (eS ⟨b, _⟩).1 at hij
      exact False.elim (hv_not (hij ▸ (eS ⟨b, by omega⟩).2))
    · change (eS ⟨a, _⟩).1 = w at hij
      exact False.elim (hw_not (hij.symm ▸ (eS ⟨a, by omega⟩).2))
    · change (eS ⟨a, _⟩).1 = u at hij
      exact False.elim (hu_not (hij.symm ▸ (eS ⟨a, by omega⟩).2))
    · change (eS ⟨a, _⟩).1 = v at hij
      exact False.elim (hv_not (hij.symm ▸ (eS ⟨a, by omega⟩).2))
    · change (eS ⟨a, _⟩).1 = (eS ⟨b, _⟩).1 at hij
      have heq := eS.injective (Subtype.ext hij)
      have hval : a = b := congrArg Fin.val heq
      subst hval
      rfl
  have hφ_hom : ∀ {i j : Fin (k + 1)},
      (broomGraph k 2).Adj i j → G.Adj (broomTwoMap w u v eS i) (broomTwoMap w u v eS j) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    rw [broomGraph_adj] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp at h1 h2
      rcases a with _ | _ | a
      · have hb1 : b = 1 := by omega
        subst hb1; exact hwu
      · have hb2 : b = 2 := by omega
        subst hb2; exact huv
      · omega
    · dsimp at h1 h2
      rcases b with _ | _ | b
      · have ha1 : a = 1 := by omega
        subst ha1; exact hwu.symm
      · have ha2 : a = 2 := by omega
        subst ha2; exact huv.symm
      · omega
    · dsimp at h1 h2
      subst h1
      rcases b with _ | _ | _ | b
      · omega
      · omega
      · omega
      · exact hS_adj _ (eS ⟨b, by omega⟩).2
    · dsimp at h1 h2
      subst h1
      rcases a with _ | _ | _ | a
      · omega
      · omega
      · omega
      · exact (hS_adj _ (eS ⟨a, by omega⟩).2).symm
  let f : Copy (broomGraph k 2) G := ⟨⟨broomTwoMap w u v eS, hφ_hom⟩, hφ_inj⟩
  refine ⟨f, ?_⟩
  intro e₁ e₂ heq
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  obtain ⟨j₁, rfl⟩ := mem_edgeSet_broomGraph_iff.1 he₁
  obtain ⟨j₂, rfl⟩ := mem_edgeSet_broomGraph_iff.1 he₂
  have hcol_eval : ∀ (j : Fin k)
      (hj : s(broomParentFin (ℓ := 2) j, broomChildFin j) ∈ (broomGraph k 2).edgeSet),
      c.pullback f.toHom ⟨s(broomParentFin (ℓ := 2) j, broomChildFin j), hj⟩ =
      broomTwoEdgeColor c hwu huv eS hS_adj j := by
    rintro ⟨m, hm⟩ hj
    rcases m with _ | _ | m
    · rfl
    · rfl
    · have hp : broomParent 2 (m + 2 + 1) = 2 := rfl
      have hp_fin : broomParentFin (k := k) (ℓ := 2) ⟨m + 2, hm⟩ = ⟨2, by omega⟩ :=
        Fin.ext hp
      have hpair : s(broomTwoMap w u v eS (broomParentFin (ℓ := 2) ⟨m + 2, hm⟩),
          broomTwoMap w u v eS (broomChildFin ⟨m + 2, hm⟩)) =
          s(v, (eS ⟨m, by omega⟩).1) := by
        rw [hp_fin]
        rfl
      change c ⟨s(broomTwoMap w u v eS (broomParentFin (ℓ := 2) ⟨m + 2, hm⟩),
          broomTwoMap w u v eS (broomChildFin ⟨m + 2, hm⟩)), _⟩ =
        c ⟨s(v, (eS ⟨m, by omega⟩).1), _⟩
      exact congrArg c (Subtype.ext hpair)
  have hceq : broomTwoEdgeColor c hwu huv eS hS_adj j₁ =
      broomTwoEdgeColor c hwu huv eS hS_adj j₂ := by
    rw [← hcol_eval j₁ he₁, ← hcol_eval j₂ he₂]
    exact heq
  have hp_prop := isProperEdgeColoring_iff_forall_adj.1 hprop
  have h_wu_ne_uv : c.get w u hwu ≠ c.get u v huv := by
    intro hc
    have hc' : c ⟨s(u, w), hwu.symm⟩ = c ⟨s(u, v), huv⟩ :=
      (congrArg c (Subtype.ext Sym2.eq_swap)).trans hc
    exact hwv (hp_prop u w v hwu.symm huv hc')
  have h_uv_ne_vz : ∀ z ∈ S, (hz : G.Adj v z) → c.get u v huv ≠ c.get v z hz := by
    intro z hzS hz hc
    have hc' : c ⟨s(v, u), huv.symm⟩ = c ⟨s(v, z), hz⟩ :=
      (congrArg c (Subtype.ext Sym2.eq_swap)).trans hc
    exact hu_not ((hp_prop v u z huv.symm hz hc') ▸ hzS)
  have hj_eq : j₁ = j₂ := by
    rcases j₁ with ⟨m₁, hm₁⟩
    rcases j₂ with ⟨m₂, hm₂⟩
    rcases m₁ with _ | _ | m₁ <;> rcases m₂ with _ | _ | m₂
    · rfl
    · exact False.elim (h_wu_ne_uv hceq)
    · exact False.elim (hcol_ne _ (eS _).2 _ hceq.symm)
    · exact False.elim (h_wu_ne_uv hceq.symm)
    · rfl
    · exact False.elim (h_uv_ne_vz _ (eS _).2 _ hceq)
    · exact False.elim (hcol_ne _ (eS _).2 _ hceq)
    · exact False.elim (h_uv_ne_vz _ (eS _).2 _ hceq.symm)
    · have hz_eq := hp_prop v _ _ (hS_adj _ (eS _).2) (hS_adj _ (eS _).2) hceq
      have heS_eq := eS.injective (Subtype.ext hz_eq)
      have hval : m₁ = m₂ := congrArg Fin.val heS_eq
      subst hval
      rfl
  subst hj_eq
  rfl

/-- Converse extraction from a rainbow copy of $B_{k,2}$ ($k \ge 2$) in $(G, c)$: yields
pairwise distinct vertices $w, u, v$, handle edges $wu, uv$, and a $(k - 2)$-element bristle set
$S \subseteq N_G(v) \setminus \{w, u\}$ such that all $k$ edges $\{wu, uv\} \cup \{vz : z \in S\}$
receive pairwise distinct colors under $c$. -/
theorem exists_handle_bristles_of_rainbowCopy_broomGraph_two {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {k : ℕ} (hk : 2 ≤ k)
    {f : Copy (broomGraph k 2) G} (hf : IsRainbowCopy c f) :
    ∃ (w u v : V) (hwu : G.Adj w u) (huv : G.Adj u v) (S : Finset V),
      w ≠ u ∧ u ≠ v ∧ w ≠ v ∧
      #S = k - 2 ∧ w ∉ S ∧ u ∉ S ∧ v ∉ S ∧
      (∀ z ∈ S, G.Adj v z) ∧
      c.get w u hwu ≠ c.get u v huv ∧
      (∀ z ∈ S, (hz : G.Adj v z) →
        c.get v z hz ≠ c.get w u hwu ∧ c.get v z hz ≠ c.get u v huv) ∧
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, (hz₁ : G.Adj v z₁) → (hz₂ : G.Adj v z₂) →
        c.get v z₁ hz₁ = c.get v z₂ hz₂ → z₁ = z₂) := by
  classical
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let i2 : Fin (k + 1) := ⟨2, by omega⟩
  let w := f i0
  let u := f i1
  let v := f i2
  have hadj01 : (broomGraph k 2).Adj i0 i1 := by
    rw [broomGraph_adj]; exact Or.inl ⟨rfl, le_of_lt (by decide : 1 < 2)⟩
  have hadj12 : (broomGraph k 2).Adj i1 i2 := by
    rw [broomGraph_adj]; exact Or.inl ⟨rfl, le_rfl⟩
  have hwu : G.Adj w u := f.toHom.map_rel hadj01
  have huv : G.Adj u v := f.toHom.map_rel hadj12
  let bIdx : Fin (k - 2) ↪ Fin (k + 1) :=
    { toFun := fun t ↦ ⟨t.val + 3, by have := t.isLt; omega⟩
      inj' := fun t₁ t₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
  let S : Finset V := Finset.univ.map (bIdx.trans f.toEmbedding)
  have hS_card : #S = k - 2 := by simp [S]
  have hmemS : ∀ z : V, z ∈ S ↔ ∃ t : Fin (k - 2), f (bIdx t) = z := by
    intro z
    simp [S, Copy.toEmbedding]
  have hw_not : w ∉ S := by
    rw [hmemS]; rintro ⟨t, ht⟩
    have hval := congrArg Fin.val (f.injective ht)
    change t.val + 3 = 0 at hval; omega
  have hu_not : u ∉ S := by
    rw [hmemS]; rintro ⟨t, ht⟩
    have hval := congrArg Fin.val (f.injective ht)
    change t.val + 3 = 1 at hval; omega
  have hv_not : v ∉ S := by
    rw [hmemS]; rintro ⟨t, ht⟩
    have hval := congrArg Fin.val (f.injective ht)
    change t.val + 3 = 2 at hval; omega
  have hadj_b : ∀ t : Fin (k - 2), (broomGraph k 2).Adj i2 (bIdx t) := by
    intro t
    rw [broomGraph_adj]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by change 2 < t.val + 3; omega⟩))
  have hS_adj : ∀ z ∈ S, G.Adj v z := by
    intro z hz
    obtain ⟨t, rfl⟩ := (hmemS z).1 hz
    exact f.toHom.map_rel (hadj_b t)
  have hi01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; change 0 = 1 at hv; omega
  have hi12 : i1 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; change 1 = 2 at hv; omega
  have hi02 : i0 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; change 0 = 2 at hv; omega
  refine ⟨w, u, v, hwu, huv, S, f.injective.ne hi01, f.injective.ne hi12,
    f.injective.ne hi02, hS_card, hw_not, hu_not, hv_not, hS_adj, ?_, ?_, ?_⟩
  · intro heq
    have hpul : c.pullback f.toHom ⟨s(i0, i1), hadj01⟩ =
        c.pullback f.toHom ⟨s(i1, i2), hadj12⟩ := heq
    have hinj := hf hpul
    have hval := congrArg Subtype.val hinj
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hi01 h1
    · exact hi02 h1
  · intro z hzS hz
    obtain ⟨t, rfl⟩ := (hmemS z).1 hzS
    constructor
    · intro heq
      have hpul : c.pullback f.toHom ⟨s(i2, bIdx t), hadj_b t⟩ =
          c.pullback f.toHom ⟨s(i0, i1), hadj01⟩ := heq
      have hinj := hf hpul
      have hval := congrArg Subtype.val hinj
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hi02 h1.symm
      · exact hi12 h1.symm
    · intro heq
      have hpul : c.pullback f.toHom ⟨s(i2, bIdx t), hadj_b t⟩ =
          c.pullback f.toHom ⟨s(i1, i2), hadj12⟩ := heq
      have hinj := hf hpul
      have hval := congrArg Subtype.val hinj
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hi12 h1.symm
      · have hv2 := congrArg Fin.val h2
        change t.val + 3 = 1 at hv2; omega
  · intro z₁ hz₁S z₂ hz₂S hz₁ hz₂ heq
    obtain ⟨t₁, rfl⟩ := (hmemS z₁).1 hz₁S
    obtain ⟨t₂, rfl⟩ := (hmemS z₂).1 hz₂S
    have hpul : c.pullback f.toHom ⟨s(i2, bIdx t₁), hadj_b t₁⟩ =
        c.pullback f.toHom ⟨s(i2, bIdx t₂), hadj_b t₂⟩ := heq
    have hinj := hf hpul
    have hval := congrArg Subtype.val hinj
    rw [Sym2.eq_iff] at hval
    rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h2]
    · have hv1 := congrArg Fin.val h1
      change 2 = t₂.val + 3 at hv1
      omega

end RainbowBroomTwo

end Papers.arxiv_2512_15978
