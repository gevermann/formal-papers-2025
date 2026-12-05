module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Schneider, Torsten Ueckerdt,
"Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods", arXiv:2511.10717 (v1),
https://arxiv.org/abs/2511.10717. Original paper copyright (c) 2025 Samuel Schneider,
Torsten Ueckerdt, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Rat.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith

/-!
# Vertex-to-Clique Replacement and Cubic Graph Counting

This module formalizes under standard Lean axioms the vertex-to-clique replacement operation
`cliqueReplacement` used in the proof of `\label{thm:lower_bound}` in Samuel Schneider and Torsten
Ueckerdt, *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods* (`arXiv:2511.10717v1`).

Given a simple graph `H` on `W`, `cliqueReplacement H` replaces each vertex `w : W` by a complete
graph on `Option (H.neighborSet w)` (one internal vertex `none` and one port vertex `some u` for
each neighbor `u` of `w`), joining `⟨w, some ⟨u, h⟩⟩` to `⟨u, some ⟨w, h.symm⟩⟩` along each edge of
`H`. This operation preserves `k`-vertex-connectivity for every threshold `k`. When `H` is finite
with minimum degree at least `3`, every open neighborhood in `cliqueReplacement H` contains a
triangle; when `H` is `3`-regular, `cliqueReplacement H` has `4 * |V(H)|` vertices and
`|E(H)| + 6 * |V(H)| = (15 / 2) * |V(H)| = (15 / 8) * |V(cliqueReplacement H)|` edges.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_10717`:

- **Clique-replacement graph and cluster isomorphisms**:
  - `cliqueReplacement`, `cliqueReplacement_adj_def`, `cliqueReplacement_adj`,
    `cliqueReplacement_adj_same`, `cliqueReplacement_adj_port`,
    `instDecidableRelCliqueReplacementAdj`
  - `cliqueReplacementClusterEmb`, `cliqueReplacementClusterEmb_apply`,
    `cliqueReplacementClusterIso`, `cliqueReplacementClusterIso_apply_mk`,
    `cliqueReplacementClusterIso_symm_apply`, `nonempty_cliqueReplacement_cluster_iso_top_fin4`,
    `isNClique_four_cliqueReplacement_cluster`
- **Connectivity and cyclic neighborhoods**:
  - `isVertexConnected_cliqueReplacement`, `isVertexConnected_three_cliqueReplacement`
  - `exists_isCycle_neighborSet_of_mem_isNClique_four`,
    `exists_isCycle_neighborSet_of_top_fin4_embedding`,
    `exists_isCycle_neighborSet_cliqueReplacement`,
    `not_isAcyclic_neighborSet_cliqueReplacement`
- **Vertex and edge counts for `3`-regular base graphs**:
  - `natCard_cliqueReplacement_of_cubic`, `ncard_edgeSet_cliqueReplacement_of_cubic`,
    `eight_mul_ncard_edgeSet_cliqueReplacement_of_cubic`,
    `ncard_edgeSet_cliqueReplacement_eq_fifteen_halves`,
    `ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths`
  - `natCard_cliqueReplacement_of_isRegularOfDegree_three`,
    `ncard_edgeSet_cliqueReplacement_of_isRegularOfDegree_three`,
    `eight_mul_ncard_edgeSet_cliqueReplacement_of_isRegularOfDegree_three`,
    `ncard_edgeSet_cliqueReplacement_eq_fifteen_halves_of_isRegularOfDegree_three`,
    `ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths_of_isRegularOfDegree_three`,
    `isVertexConnected_three_and_edge_eq_cliqueReplacement`

## Source correspondence

- Proof of `\label{thm:lower_bound}`: $K_4$-substitution, preservation
  of $3$-connectivity, triangles in open neighborhoods, and vertex/edge counting
  $|V(G)| = 4|V(H)|$, $|E(G)| = |E(H)| + 6|V(H)| = \frac{15}{2}|V(H)| = \frac{15}{8}|V(G)|$ in
  `main.tex` (lines 153–170 of `arXiv:2511.10717v1`).
-/

public section

namespace Papers.arxiv_2511_10717

open SimpleGraph

/-! ### 1. General vertex-to-clique replacement -/

private lemma isCycle_three_verts {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h20 : G.Adj v₂ v₀) :
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [h12.ne, h01.ne', h20.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, Sym2.eq_iff]
    refine ⟨?_, ?_⟩ <;> grind [G.ne_of_adj h01, G.ne_of_adj h12, G.ne_of_adj h20]

private lemma exists_cycle_of_three_neighbors_clique {V : Type*} {G : SimpleGraph V} {v : V}
    (a b c : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ (u : G.neighborSet v) (w : (G.induce (G.neighborSet v)).Walk u u), w.IsCycle :=
  ⟨⟨a, hva⟩, _, isCycle_three_verts (v₁ := ⟨b, hvb⟩) (v₂ := ⟨c, hvc⟩) hab hbc hca⟩

section CliqueReplacementBasic

variable {W : Type*}

/-- The vertex-to-clique replacement of a simple graph `H`: each vertex `w : W` is replaced by a
clique on `Option (H.neighborSet w)` consisting of one internal vertex `none` and one port vertex
`some ⟨u, h⟩` for each neighbor `u` of `w`, and each edge `H.Adj u v` joins the corresponding port
vertices `⟨u, some ⟨v, h⟩⟩` and `⟨v, some ⟨u, h.symm⟩⟩`. -/
def cliqueReplacement (H : SimpleGraph W) :
    SimpleGraph (Σ w : W, Option (H.neighborSet w)) where
  Adj x y :=
    (x.1 = y.1 ∧ x ≠ y) ∨
      ∃ h : H.Adj x.1 y.1, x.2 = some ⟨y.1, h⟩ ∧ y.2 = some ⟨x.1, h.symm⟩
  symm := ⟨fun _ _ hxy ↦ by
    rcases hxy with ⟨h1, h2⟩ | ⟨h, hx, hy⟩
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ hx ↦ by
    rcases hx with ⟨-, hne⟩ | ⟨h, -, -⟩
    · exact hne rfl
    · exact H.loopless.irrefl _ h⟩

/-- Explicit characterization of adjacency in `cliqueReplacement H`. -/
theorem cliqueReplacement_adj_def (H : SimpleGraph W)
    (x y : Σ w : W, Option (H.neighborSet w)) :
    (cliqueReplacement H).Adj x y ↔
      (x.1 = y.1 ∧ x ≠ y) ∨
        ∃ h : H.Adj x.1 y.1, x.2 = some ⟨y.1, h⟩ ∧ y.2 = some ⟨x.1, h.symm⟩ :=
  Iff.rfl

/-- Simp characterization of adjacency in `cliqueReplacement H`. -/
@[simp]
theorem cliqueReplacement_adj {H : SimpleGraph W}
    {x y : Σ w : W, Option (H.neighborSet w)} :
    (cliqueReplacement H).Adj x y ↔
      (x.1 = y.1 ∧ x ≠ y) ∨
        ∃ h : H.Adj x.1 y.1, x.2 = some ⟨y.1, h⟩ ∧ y.2 = some ⟨x.1, h.symm⟩ :=
  Iff.rfl

/-- Two vertices in the same cluster `w` of `cliqueReplacement H` are adjacent if and only if they
are distinct ports in `Option (H.neighborSet w)`. -/
theorem cliqueReplacement_adj_same {H : SimpleGraph W} {w : W}
    {p q : Option (H.neighborSet w)} :
    (cliqueReplacement H).Adj ⟨w, p⟩ ⟨w, q⟩ ↔ p ≠ q := by
  simp only [cliqueReplacement_adj, true_and, ne_eq, Sigma.mk.inj_iff, heq_eq_eq]
  exact or_iff_left fun ⟨h, _, _⟩ ↦ H.loopless.irrefl w h

/-- Along an edge `huv : H.Adj u v`, two vertices in clusters `u` and `v` are adjacent in
`cliqueReplacement H` if and only if they are the matching port vertices `some ⟨v, huv⟩` and
`some ⟨u, huv.symm⟩`. -/
theorem cliqueReplacement_adj_port {H : SimpleGraph W} {u v : W} (huv : H.Adj u v)
    {p : Option (H.neighborSet u)} {q : Option (H.neighborSet v)} :
    (cliqueReplacement H).Adj ⟨u, p⟩ ⟨v, q⟩ ↔
      p = some ⟨v, huv⟩ ∧ q = some ⟨u, huv.symm⟩ := by
  simp only [cliqueReplacement_adj, huv.ne, false_and, false_or]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ ⟨hp, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨huv, hp, hq⟩⟩

/-- Adjacency in `cliqueReplacement H` is decidable when equality on `W` and adjacency in `H` are
decidable. -/
instance instDecidableRelCliqueReplacementAdj (H : SimpleGraph W) [DecidableEq W]
    [DecidableRel H.Adj] : DecidableRel (cliqueReplacement H).Adj := fun x y ↦
  decidable_of_iff
    ((x.1 = y.1 ∧ x ≠ y) ∨
      ∃ h : H.Adj x.1 y.1, x.2 = some ⟨y.1, h⟩ ∧ y.2 = some ⟨x.1, h.symm⟩)
    cliqueReplacement_adj.symm

/-- Graph embedding of the complete graph on `Option (H.neighborSet w)` as the cluster of `w`
inside `cliqueReplacement H`. -/
def cliqueReplacementClusterEmb (H : SimpleGraph W) (w : W) :
    (⊤ : SimpleGraph (Option (H.neighborSet w))) ↪g cliqueReplacement H where
  toFun p := ⟨w, p⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj h).2
  map_rel_iff' {a b} := by
    change (cliqueReplacement H).Adj ⟨w, a⟩ ⟨w, b⟩ ↔ _
    simp

/-- Evaluation of `cliqueReplacementClusterEmb`. -/
@[simp]
theorem cliqueReplacementClusterEmb_apply (H : SimpleGraph W) (w : W)
    (p : Option (H.neighborSet w)) :
    cliqueReplacementClusterEmb H w p = ⟨w, p⟩ := by
  rfl

/-- Graph isomorphism between the subgraph induced on the cluster `{x | x.1 = w}` of
`cliqueReplacement H` and the complete graph on `Option (H.neighborSet w)`. -/
def cliqueReplacementClusterIso (H : SimpleGraph W) (w : W) :
    (cliqueReplacement H).induce {x | x.1 = w} ≃g
      (⊤ : SimpleGraph (Option (H.neighborSet w))) where
  toFun x := (show x.1.1 = w from x.2) ▸ x.1.2
  invFun p := ⟨⟨w, p⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨u, p⟩, hu⟩
    dsimp at hu
    subst hu
    rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨u₁, p₁⟩, hu₁⟩
    rcases y with ⟨⟨u₂, p₂⟩, hu₂⟩
    dsimp at hu₁ hu₂
    subst u₁
    subst u₂
    change (⊤ : SimpleGraph (Option (H.neighborSet w))).Adj p₁ p₂ ↔
      (cliqueReplacement H).Adj ⟨w, p₁⟩ ⟨w, p₂⟩
    simp

/-- Forward evaluation of `cliqueReplacementClusterIso`. -/
@[simp]
theorem cliqueReplacementClusterIso_apply_mk (H : SimpleGraph W) (w : W)
    (p : Option (H.neighborSet w)) :
    cliqueReplacementClusterIso H w ⟨⟨w, p⟩, rfl⟩ = p := by
  rfl

/-- Inverse evaluation of `cliqueReplacementClusterIso`. -/
@[simp]
theorem cliqueReplacementClusterIso_symm_apply (H : SimpleGraph W) (w : W)
    (p : Option (H.neighborSet w)) :
    (cliqueReplacementClusterIso H w).symm p = ⟨⟨w, p⟩, rfl⟩ := by
  rfl

/-- When `W` is finite and `w` has `3` neighbors in `H`, the cluster `{x | x.1 = w}` in
`cliqueReplacement H` induces a copy of `K_4`. -/
theorem nonempty_cliqueReplacement_cluster_iso_top_fin4 [Finite W] {H : SimpleGraph W} {w : W}
    (hw : (H.neighborSet w).ncard = 3) :
    Nonempty ((cliqueReplacement H).induce {x | x.1 = w} ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have _ := Fintype.ofFinite (H.neighborSet w)
  have hcard : Nat.card (Option (H.neighborSet w)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Set.fintypeCard_eq_ncard, hw]
  let e : Option (H.neighborSet w) ≃ Fin 4 := Finite.equivFinOfCardEq hcard
  exact ⟨(cliqueReplacementClusterIso H w).trans ⟨e, by simp⟩⟩

end CliqueReplacementBasic

/-! ### 2. Preservation of vertex connectivity under clique replacement -/

section CliqueReplacementConnectivity

private lemma le_encard_neighborSet_of_isVertexConnected_enat {W : Type*} {H : SimpleGraph W}
    {k : ℕ∞} (hH : H.IsVertexConnected k) (w : W) :
    k ≤ (H.neighborSet w).encard := by
  by_contra! hlt
  have hlt1 : (H.neighborSet w).encard + 1 < k + 1 := by
    cases k with
    | top => exact WithTop.add_lt_top.mpr ⟨hlt, ENat.one_lt_top⟩
    | coe n => exact (ENat.add_lt_add_iff_right ENat.one_ne_top).mpr hlt
  have hins : (insert w (H.neighborSet w)).encard < (Set.univ : Set W).encard := by
    calc (insert w (H.neighborSet w)).encard
        ≤ (H.neighborSet w).encard + 1 := Set.encard_insert_le _ _
      _ < k + 1 := hlt1
      _ ≤ ENat.card W := hH.add_one_le_card
      _ = (Set.univ : Set W).encard := (Set.encard_univ W).symm
  have hne_univ : insert w (H.neighborSet w) ≠ Set.univ := fun heq ↦
    hins.ne (congrArg Set.encard heq)
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr hne_univ
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hz
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (hH.isVertexReachable w z) hlt
    (by simp) hz.2
  cases p with
  | nil => exact hz.1 rfl
  | @cons _ y _ hwy _ =>
    exact hp y (by simp) hwy

private lemma reachable_none_cliqueReplacement_of_walk {W : Type*} {H : SimpleGraph W}
    {S : Set (Σ w : W, Option (H.neighborSet w))} {u v : ↥(Sigma.fst '' S)ᶜ}
    (p : (H.induce (Sigma.fst '' S)ᶜ).Walk u v) :
    ((cliqueReplacement H).induce Sᶜ).Reachable
      ⟨⟨u.1, none⟩, fun h ↦ u.2 ⟨_, h, rfl⟩⟩
      ⟨⟨v.1, none⟩, fun h ↦ v.2 ⟨_, h, rfl⟩⟩ := by
  induction p with
  | nil => exact .rfl
  | @cons a b _ hab rest ih =>
    have hab' : H.Adj a.1 b.1 := hab
    let x₀ : ↥Sᶜ := ⟨⟨a.1, none⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩
    let x₁ : ↥Sᶜ := ⟨⟨a.1, some ⟨b.1, hab'⟩⟩, fun h ↦ a.2 ⟨_, h, rfl⟩⟩
    let x₂ : ↥Sᶜ := ⟨⟨b.1, some ⟨a.1, hab'.symm⟩⟩, fun h ↦ b.2 ⟨_, h, rfl⟩⟩
    let x₃ : ↥Sᶜ := ⟨⟨b.1, none⟩, fun h ↦ b.2 ⟨_, h, rfl⟩⟩
    have h01 : ((cliqueReplacement H).induce Sᶜ).Adj x₀ x₁ := by
      simp [x₀, x₁]
    have h12 : ((cliqueReplacement H).induce Sᶜ).Adj x₁ x₂ := by
      change (cliqueReplacement H).Adj x₁.1 x₂.1
      exact (cliqueReplacement_adj_port hab').mpr ⟨rfl, rfl⟩
    have h23 : ((cliqueReplacement H).induce Sᶜ).Adj x₂ x₃ := by
      simp [x₂, x₃]
    exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans ih))

/-- Vertex-to-clique replacement preserves `k`-vertex-connectivity for every threshold `k`. -/
theorem isVertexConnected_cliqueReplacement {W : Type*} {H : SimpleGraph W} {k : ℕ∞}
    (hH : H.IsVertexConnected k) :
    (cliqueReplacement H).IsVertexConnected k := by
  refine isVertexConnected_iff.mpr ⟨?_, fun S hS ↦ ?_⟩
  · have hinj : Function.Injective
        (fun w : W ↦ (⟨w, none⟩ : Σ w : W, Option (H.neighborSet w))) :=
      fun _ _ h ↦ (Sigma.mk.inj h).1
    have hle : ENat.card W ≤ ENat.card (Σ w : W, Option (H.neighborSet w)) := by
      rw [← Set.encard_univ, ← hinj.encard_image Set.univ]
      exact Set.encard_le_card
    exact hH.add_one_le_card.trans hle
  · let B : Set W := Sigma.fst '' S
    have hB : B.encard < k := (Set.encard_image_le Sigma.fst S).trans_lt hS
    have hpreH : (H.induce Bᶜ).Preconnected := (isVertexConnected_iff.mp hH).2 hB
    have hreach_none (x : ↥Sᶜ) :
        ∃ (u : W) (hu : u ∉ B),
          ((cliqueReplacement H).induce Sᶜ).Reachable x
            ⟨⟨u, none⟩, fun h ↦ hu ⟨_, h, rfl⟩⟩ := by
      rcases x with ⟨⟨v, p⟩, hvp⟩
      by_cases hv : v ∉ B
      · refine ⟨v, hv, ?_⟩
        by_cases hp : p = none
        · subst hp
          exact .rfl
        · exact Adj.reachable (by simp [hp])
      · have hk_deg : k ≤ (H.neighborSet v).encard :=
          le_encard_neighborSet_of_isVertexConnected_enat hH v
        let Q (u : H.neighborSet v) : Set (Σ w : W, Option (H.neighborSet w)) :=
          insert ⟨v, some u⟩ {y | y.1 = u.1}
        have hex : ∃ u : H.neighborSet v, Disjoint (Q u) S := by
          by_contra! hall
          have hex_mem : ∀ u : H.neighborSet v, ∃ y, y ∈ Q u ∧ y ∈ S :=
            fun u ↦ Set.not_disjoint_iff.mp (hall u)
          let g (u : H.neighborSet v) : ↥S :=
            ⟨(hex_mem u).choose, (hex_mem u).choose_spec.2⟩
          have hginj : Function.Injective g := by
            intro u₁ u₂ heq
            have hy : (g u₁).1 = (g u₂).1 := congrArg Subtype.val heq
            have h₁ : (g u₁).1 ∈ Q u₁ := (hex_mem u₁).choose_spec.1
            have h₂ : (g u₁).1 ∈ Q u₂ := hy ▸ (hex_mem u₂).choose_spec.1
            have hne₁ : v ≠ u₁.1 := H.ne_of_adj u₁.2
            have hne₂ : v ≠ u₂.1 := H.ne_of_adj u₂.2
            rcases h₁ with h₁ | hu₁ <;> rcases h₂ with h₂ | hu₂
            · exact Option.some.inj (eq_of_heq (Sigma.mk.inj (h₁.symm.trans h₂)).2)
            · rw [h₁] at hu₂
              exact (hne₂ hu₂).elim
            · rw [h₂] at hu₁
              exact (hne₁ hu₁).elim
            · exact Subtype.ext (hu₁.symm.trans hu₂)
          have hle : (H.neighborSet v).encard ≤ S.encard := by
            rw [← ENat.card_coe_set_eq (H.neighborSet v), ← ENat.card_coe_set_eq S,
              ← Set.encard_univ (α := ↥(H.neighborSet v)), ← hginj.encard_image Set.univ]
            exact Set.encard_le_card
          exact (hS.trans_le hk_deg).not_ge hle
        obtain ⟨u, hdisj⟩ := hex
        have hvuS : (⟨v, some u⟩ : Σ w : W, Option (H.neighborSet w)) ∉ S :=
          Set.disjoint_left.mp hdisj (Set.mem_insert _ _)
        have huB : u.1 ∉ B := by
          rintro ⟨y, hyS, hyu⟩
          exact Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem _ hyu) hyS
        let z₁ : ↥Sᶜ := ⟨⟨v, some u⟩, hvuS⟩
        let z₂ : ↥Sᶜ := ⟨⟨u.1, some ⟨v, u.2.symm⟩⟩, fun h ↦ huB ⟨_, h, rfl⟩⟩
        let z₃ : ↥Sᶜ := ⟨⟨u.1, none⟩, fun h ↦ huB ⟨_, h, rfl⟩⟩
        have hr01 : ((cliqueReplacement H).induce Sᶜ).Reachable ⟨⟨v, p⟩, hvp⟩ z₁ := by
          by_cases hp : p = some u
          · subst hp
            exact .rfl
          · exact Adj.reachable (by simp [z₁, hp])
        have h12 : ((cliqueReplacement H).induce Sᶜ).Adj z₁ z₂ := by
          change (cliqueReplacement H).Adj z₁.1 z₂.1
          exact (cliqueReplacement_adj_port u.2).mpr ⟨rfl, rfl⟩
        have h23 : ((cliqueReplacement H).induce Sᶜ).Adj z₂ z₃ := by
          simp [z₂, z₃]
        exact ⟨u.1, huB, hr01.trans (h12.reachable.trans h23.reachable)⟩
    intro x y
    obtain ⟨u₁, hu₁, hxu₁⟩ := hreach_none x
    obtain ⟨u₂, hu₂, hyu₂⟩ := hreach_none y
    obtain ⟨p⟩ := hpreH ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact hxu₁.trans ((reachable_none_cliqueReplacement_of_walk p).trans hyu₂.symm)

/-- Specialization of `isVertexConnected_cliqueReplacement` to `3`-vertex-connectivity. -/
theorem isVertexConnected_three_cliqueReplacement {W : Type*} {H : SimpleGraph W}
    (hH : H.IsVertexConnected 3) :
    (cliqueReplacement H).IsVertexConnected 3 :=
  isVertexConnected_cliqueReplacement hH

end CliqueReplacementConnectivity

/-! ### 3. Cyclic open neighborhoods in clique replacements -/

/-- If a vertex `v` belongs to a `4`-clique `K` in a simple graph `G`, then the subgraph induced
by its open neighborhood `G.neighborSet v` contains a cycle. -/
theorem exists_isCycle_neighborSet_of_mem_isNClique_four
    {V : Type*} {G : SimpleGraph V} {K : Finset V} {v : V}
    (hK : G.IsNClique 4 K) (hv : v ∈ K) :
    ∃ (u : G.neighborSet v) (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle := by
  classical
  have h3 : G.IsNClique 3 (K.erase v) := hK.erase_of_mem hv
  rw [is3Clique_iff] at h3
  obtain ⟨a, b, c, hab, hac, hbc, hKeq⟩ := h3
  have hmem (x : V) (hx : x ∈ ({a, b, c} : Finset V)) : G.Adj v x := by
    rw [← hKeq, Finset.mem_erase] at hx
    exact hK.isClique hv hx.2 hx.1.symm
  exact exists_cycle_of_three_neighbors_clique a b c
    (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) hab hbc hac.symm

/-- If `f` embeds `K_4` into a simple graph `G`, then for every vertex `i : Fin 4`, the subgraph
induced by the open neighborhood of `f i` contains a cycle. -/
theorem exists_isCycle_neighborSet_of_top_fin4_embedding
    {V : Type*} {G : SimpleGraph V} (f : (⊤ : SimpleGraph (Fin 4)) ↪g G) (i : Fin 4) :
    ∃ (u : G.neighborSet (f i))
      (c : (G.induce (G.neighborSet (f i))).Walk u u),
      c.IsCycle := by
  let K : Finset V := Finset.univ.map f.toEmbedding
  have hK : G.IsNClique 4 K := by
    rw [isNClique_iff]
    refine ⟨?_, by simp [K]⟩
    intro x hx y hy hxy
    simp only [K, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      RelEmbedding.coe_toEmbedding] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact f.map_rel_iff.mpr (fun h ↦ hxy (congrArg f h))
  exact exists_isCycle_neighborSet_of_mem_isNClique_four hK (by simp [K])

/-- When `W` is finite and `w` has `3` neighbors in `H`, the cluster of `w` in
`cliqueReplacement H` forms a `4`-clique containing `⟨w, p⟩` for every
`p : Option (H.neighborSet w)`. -/
theorem isNClique_four_cliqueReplacement_cluster
    {W : Type*} [Finite W] {H : SimpleGraph W} {w : W}
    (hw : (H.neighborSet w).ncard = 3) :
    ∃ K : Finset (Σ v : W, Option (H.neighborSet v)),
      (cliqueReplacement H).IsNClique 4 K ∧
        ∀ p : Option (H.neighborSet w),
          (⟨w, p⟩ : Σ v : W, Option (H.neighborSet v)) ∈ K := by
  have _ := Fintype.ofFinite (H.neighborSet w)
  let f := cliqueReplacementClusterEmb H w
  refine ⟨Finset.univ.map f.toEmbedding, ?_, fun p ↦ by simp [f]⟩
  rw [isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      RelEmbedding.coe_toEmbedding] at hx hy
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact f.map_rel_iff.mpr (fun h ↦ hxy (congrArg f h))
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_option, Set.fintypeCard_eq_ncard, hw]

section CliqueReplacementNeighborhood

variable {W : Type*} [Finite W] {H : SimpleGraph W}

/-- If every vertex of a finite graph `H` has at least `3` neighbors, then the open neighborhood of
every vertex in `cliqueReplacement H` induces a subgraph containing a cycle. -/
theorem exists_isCycle_neighborSet_cliqueReplacement
    (hdeg : ∀ w : W, 3 ≤ (H.neighborSet w).ncard)
    (x : Σ w : W, Option (H.neighborSet w)) :
    ∃ (u : (cliqueReplacement H).neighborSet x)
      (c : ((cliqueReplacement H).induce ((cliqueReplacement H).neighborSet x)).Walk u u),
      c.IsCycle := by
  rcases x with ⟨w, p⟩
  let S : Set (Option (H.neighborSet w)) := Set.univ \ {p}
  have hcardS : 3 ≤ Nat.card S := by
    rw [Nat.card_coe_set_eq]
    have hadd : S.ncard + 1 = (Set.univ : Set (Option (H.neighborSet w))).ncard :=
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ p)
    have huniv : (Set.univ : Set (Option (H.neighborSet w))).ncard =
        (H.neighborSet w).ncard + 1 := by
      have _ := Fintype.ofFinite (H.neighborSet w)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, Set.fintypeCard_eq_ncard]
    have h3 := hdeg w
    omega
  let e := (Finite.equivFin S).symm
  let q₀ : S := e ⟨0, by omega⟩
  let q₁ : S := e ⟨1, by omega⟩
  let q₂ : S := e ⟨2, by omega⟩
  have hne {i j : Fin (Nat.card S)} (hij : i.val ≠ j.val) : (e i).1 ≠ (e j).1 := fun h ↦
    hij (congrArg Fin.val (e.injective (Subtype.ext h)))
  have hp₀ : q₀.1 ≠ p := q₀.2.2
  have hp₁ : q₁.1 ≠ p := q₁.2.2
  have hp₂ : q₂.1 ≠ p := q₂.2.2
  exact exists_cycle_of_three_neighbors_clique
    ⟨w, q₀.1⟩ ⟨w, q₁.1⟩ ⟨w, q₂.1⟩
    (cliqueReplacement_adj_same.mpr hp₀.symm)
    (cliqueReplacement_adj_same.mpr hp₁.symm)
    (cliqueReplacement_adj_same.mpr hp₂.symm)
    (cliqueReplacement_adj_same.mpr (hne (by dsimp; omega)))
    (cliqueReplacement_adj_same.mpr (hne (by dsimp; omega)))
    (cliqueReplacement_adj_same.mpr (hne (by dsimp; omega)))

/-- If every vertex of a finite graph `H` has at least `3` neighbors, then no open neighborhood in
`cliqueReplacement H` induces an acyclic graph. -/
theorem not_isAcyclic_neighborSet_cliqueReplacement
    (hdeg : ∀ w : W, 3 ≤ (H.neighborSet w).ncard)
    (x : Σ w : W, Option (H.neighborSet w)) :
    ¬ ((cliqueReplacement H).induce ((cliqueReplacement H).neighborSet x)).IsAcyclic :=
  not_isAcyclic_iff_exists_isCycle.mpr (exists_isCycle_neighborSet_cliqueReplacement hdeg x)

end CliqueReplacementNeighborhood

/-! ### 4. Vertex and edge counts for cubic base graphs -/

section CliqueReplacementNeighborhoodSets

variable {W : Type*} {H : SimpleGraph W}

private lemma neighborSet_cliqueReplacement_none (w : W) :
    (cliqueReplacement H).neighborSet ⟨w, none⟩ =
      (fun u : H.neighborSet w ↦
        (⟨w, some u⟩ : Σ v : W, Option (H.neighborSet v))) '' Set.univ := by
  ext ⟨v, q⟩
  simp only [mem_neighborSet, cliqueReplacement_adj, reduceCtorEq, false_and, exists_false,
    or_false, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨rfl, hne⟩
    cases q with
    | none => exact (hne rfl).elim
    | some u => exact ⟨u, rfl⟩
  · rintro ⟨u, h⟩
    cases h
    simp

private lemma neighborSet_cliqueReplacement_some (w : W) (u : H.neighborSet w) :
    (cliqueReplacement H).neighborSet ⟨w, some u⟩ =
      insert ⟨u.1, some ⟨w, u.2.symm⟩⟩
        ((fun p : Option (H.neighborSet w) ↦
          (⟨w, p⟩ : Σ v : W, Option (H.neighborSet v))) '' (Set.univ \ {some u})) := by
  ext ⟨v, q⟩
  simp only [mem_neighborSet, cliqueReplacement_adj, Option.some.injEq, Set.mem_insert_iff,
    Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro (⟨rfl, hne⟩ | ⟨h, hu, hq⟩)
    · refine .inr ⟨q, ?_, rfl⟩
      intro hqu
      exact hne (by simp [hqu])
    · have hv : v = u.1 := (congrArg Subtype.val hu).symm
      subst hv
      exact .inl (by rw [hq])
  · rintro (heq | ⟨p, hp, heq⟩)
    · cases heq
      exact .inr ⟨u.2, rfl, rfl⟩
    · cases heq
      exact .inl ⟨rfl, fun h ↦ hp (Sigma.mk.inj h |>.2 |> eq_of_heq).symm⟩

end CliqueReplacementNeighborhoodSets

section CliqueReplacementCountingFinite

variable {W : Type*} [Finite W] {H : SimpleGraph W}

/-- For a finite graph `H` in which every vertex has `3` neighbors, `cliqueReplacement H` has
`4 * Nat.card W` vertices. -/
theorem natCard_cliqueReplacement_of_cubic
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    Nat.card (Σ w : W, Option (H.neighborSet w)) = 4 * Nat.card W := by
  classical
  have _ := Fintype.ofFinite W
  let _ (w : W) : Fintype (H.neighborSet w) := Fintype.ofFinite (H.neighborSet w)
  have hopt (w : W) : Fintype.card (Option (H.neighborSet w)) = 4 := by
    rw [Fintype.card_option, Set.fintypeCard_eq_ncard, hcubic w]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hopt, mul_comm]

private lemma two_mul_ncard_edgeSet_of_cubic
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    2 * H.edgeSet.ncard = 3 * Nat.card W ∧
      2 * (cliqueReplacement H).edgeSet.ncard = 15 * Nat.card W := by
  classical
  have _ := Fintype.ofFinite W
  have hdegH (w : W) : H.degree w = 3 := by
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hcubic w]
  have hedgeH : 2 * H.edgeSet.ncard = 3 * Nat.card W := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hefin : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [hefin, ← hsum]
    simp [hdegH, Nat.card_eq_fintype_card, mul_comm]
  let G := cliqueReplacement H
  have hdeg_none (w : W) : G.degree ⟨w, none⟩ = 3 := by
    let fn : H.neighborSet w → Σ v : W, Option (H.neighborSet v) := fun u ↦ ⟨w, some u⟩
    have hfn : Function.Injective fn :=
      fun _ _ h ↦ Option.some.inj (eq_of_heq (Sigma.mk.inj h).2)
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard,
      neighborSet_cliqueReplacement_none, Set.ncard_image_of_injective Set.univ hfn,
      Set.ncard_univ, Nat.card_coe_set_eq, hcubic w]
  have hdeg_some (w : W) (u : H.neighborSet w) : G.degree ⟨w, some u⟩ = 4 := by
    let fn : Option (H.neighborSet w) → Σ v : W, Option (H.neighborSet v) := fun p ↦ ⟨w, p⟩
    have hfn : Function.Injective fn := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    let img := fn '' (Set.univ \ {some u})
    have hnotMem : (⟨u.1, some ⟨w, u.2.symm⟩⟩ : Σ v : W, Option (H.neighborSet v)) ∉ img := by
      rintro ⟨p, -, hp⟩
      exact H.ne_of_adj u.2 (Sigma.mk.inj hp).1
    have himg : img.ncard = 3 := by
      dsimp only [img]
      rw [Set.ncard_image_of_injective _ hfn]
      have hadd : (Set.univ \ {some u} : Set (Option (H.neighborSet w))).ncard + 1 =
          (Set.univ : Set (Option (H.neighborSet w))).ncard :=
        Set.ncard_sdiff_singleton_add_one (Set.mem_univ (some u))
      have huniv : (Set.univ : Set (Option (H.neighborSet w))).ncard = 4 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
          Set.fintypeCard_eq_ncard, hcubic w]
      omega
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard,
      neighborSet_cliqueReplacement_some, Set.ncard_insert_of_notMem hnotMem, himg]
  have hedgeG : 2 * G.edgeSet.ncard = 15 * Nat.card W := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hefin : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [hefin, ← hsum, Fintype.sum_sigma]
    have hcluster (w : W) : (∑ p : Option (H.neighborSet w), G.degree ⟨w, p⟩) = 15 := by
      rw [Fintype.sum_option, hdeg_none w,
        Finset.sum_congr rfl fun u _ ↦ hdeg_some w u,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, card_neighborSet_eq_degree, hdegH w]
    rw [Finset.sum_congr rfl fun w _ ↦ hcluster w]
    simp [Nat.card_eq_fintype_card, mul_comm]
  exact ⟨hedgeH, hedgeG⟩

/-- For a finite graph `H` in which every vertex has `3` neighbors, `cliqueReplacement H` has
`H.edgeSet.ncard + 6 * Nat.card W` edges (`|E(H)|` port edges plus `6` clique edges per cluster). -/
theorem ncard_edgeSet_cliqueReplacement_of_cubic
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    (cliqueReplacement H).edgeSet.ncard = H.edgeSet.ncard + 6 * Nat.card W := by
  obtain ⟨hH, hG⟩ := two_mul_ncard_edgeSet_of_cubic hcubic
  omega

/-- Over `ℚ`, for a finite graph `H` in which every vertex has `3` neighbors, the edge count of
`cliqueReplacement H` equals `(15 / 2) * Nat.card W`. -/
theorem ncard_edgeSet_cliqueReplacement_eq_fifteen_halves
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    ((cliqueReplacement H).edgeSet.ncard : ℚ) = (15 / 2 : ℚ) * (Nat.card W : ℚ) := by
  have h2 : (2 : ℚ) * ((cliqueReplacement H).edgeSet.ncard : ℚ) =
      (15 : ℚ) * (Nat.card W : ℚ) := by
    exact_mod_cast (two_mul_ncard_edgeSet_of_cubic hcubic).2
  linarith

/-- For a finite graph `H` in which every vertex has `3` neighbors, eight times the edge count of
`cliqueReplacement H` equals fifteen times its vertex count. -/
theorem eight_mul_ncard_edgeSet_cliqueReplacement_of_cubic
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    8 * (cliqueReplacement H).edgeSet.ncard =
      15 * Nat.card (Σ w : W, Option (H.neighborSet w)) := by
  obtain ⟨-, hG⟩ := two_mul_ncard_edgeSet_of_cubic hcubic
  have hv := natCard_cliqueReplacement_of_cubic hcubic
  omega

/-- Over `ℚ`, for a finite graph `H` in which every vertex has `3` neighbors, the edge count of
`cliqueReplacement H` is `(15 / 8)` times its vertex count. -/
theorem ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths
    (hcubic : ∀ w : W, (H.neighborSet w).ncard = 3) :
    ((cliqueReplacement H).edgeSet.ncard : ℚ) =
      (15 / 8 : ℚ) * (Nat.card (Σ w : W, Option (H.neighborSet w)) : ℚ) := by
  have h8 : (8 : ℚ) * ((cliqueReplacement H).edgeSet.ncard : ℚ) =
      (15 : ℚ) * (Nat.card (Σ w : W, Option (H.neighborSet w)) : ℚ) := by
    exact_mod_cast eight_mul_ncard_edgeSet_cliqueReplacement_of_cubic hcubic
  linarith

end CliqueReplacementCountingFinite

section CliqueReplacementRegular

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]

private lemma ncard_neighborSet_eq_of_isRegularOfDegree {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (w : W) :
    (H.neighborSet w).ncard = d := by
  rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree, hreg w]

/-- Vertex count of `cliqueReplacement H` for a `3`-regular finite graph `H`. -/
theorem natCard_cliqueReplacement_of_isRegularOfDegree_three
    (hreg : H.IsRegularOfDegree 3) :
    Nat.card (Σ w : W, Option (H.neighborSet w)) = 4 * Nat.card W :=
  natCard_cliqueReplacement_of_cubic (ncard_neighborSet_eq_of_isRegularOfDegree hreg)

/-- Edge count of `cliqueReplacement H` for a `3`-regular finite graph `H`. -/
theorem ncard_edgeSet_cliqueReplacement_of_isRegularOfDegree_three
    (hreg : H.IsRegularOfDegree 3) :
    (cliqueReplacement H).edgeSet.ncard = H.edgeSet.ncard + 6 * Nat.card W :=
  ncard_edgeSet_cliqueReplacement_of_cubic (ncard_neighborSet_eq_of_isRegularOfDegree hreg)

/-- Rational `(15 / 2) * |V(H)|` edge-count identity for `cliqueReplacement H` when `H` is
`3`-regular. -/
theorem ncard_edgeSet_cliqueReplacement_eq_fifteen_halves_of_isRegularOfDegree_three
    (hreg : H.IsRegularOfDegree 3) :
    ((cliqueReplacement H).edgeSet.ncard : ℚ) = (15 / 2 : ℚ) * (Nat.card W : ℚ) :=
  ncard_edgeSet_cliqueReplacement_eq_fifteen_halves
    (ncard_neighborSet_eq_of_isRegularOfDegree hreg)

/-- Integral `(15 / 8)` edge-to-vertex identity for `cliqueReplacement H` when `H` is
`3`-regular. -/
theorem eight_mul_ncard_edgeSet_cliqueReplacement_of_isRegularOfDegree_three
    (hreg : H.IsRegularOfDegree 3) :
    8 * (cliqueReplacement H).edgeSet.ncard =
      15 * Nat.card (Σ w : W, Option (H.neighborSet w)) :=
  eight_mul_ncard_edgeSet_cliqueReplacement_of_cubic
    (ncard_neighborSet_eq_of_isRegularOfDegree hreg)

/-- Rational `(15 / 8)` edge-to-vertex identity for `cliqueReplacement H` when `H` is
`3`-regular. -/
theorem ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths_of_isRegularOfDegree_three
    (hreg : H.IsRegularOfDegree 3) :
    ((cliqueReplacement H).edgeSet.ncard : ℚ) =
      (15 / 8 : ℚ) * (Nat.card (Σ w : W, Option (H.neighborSet w)) : ℚ) :=
  ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths
    (ncard_neighborSet_eq_of_isRegularOfDegree hreg)

/-- Bundled extremal properties of `cliqueReplacement H` for any finite `3`-vertex-connected
`3`-regular graph `H`: `3`-vertex-connectivity, cyclic induced open neighborhoods, `4 * |V(H)|`
vertices, and `(15 / 8) * |V(G)|` edges. -/
theorem isVertexConnected_three_and_edge_eq_cliqueReplacement
    (hconn : H.IsVertexConnected 3) (hreg : H.IsRegularOfDegree 3) :
    (cliqueReplacement H).IsVertexConnected 3 ∧
      (∀ x : Σ w : W, Option (H.neighborSet w),
        ∃ (u : (cliqueReplacement H).neighborSet x)
          (c : ((cliqueReplacement H).induce ((cliqueReplacement H).neighborSet x)).Walk u u),
          c.IsCycle) ∧
      Nat.card (Σ w : W, Option (H.neighborSet w)) = 4 * Nat.card W ∧
      ((cliqueReplacement H).edgeSet.ncard : ℚ) =
        (15 / 8 : ℚ) * (Nat.card (Σ w : W, Option (H.neighborSet w)) : ℚ) := by
  have hcubic := ncard_neighborSet_eq_of_isRegularOfDegree hreg
  refine ⟨isVertexConnected_three_cliqueReplacement hconn,
    exists_isCycle_neighborSet_cliqueReplacement (fun w ↦ by rw [hcubic]),
    natCard_cliqueReplacement_of_cubic hcubic,
    ncard_edgeSet_cliqueReplacement_eq_fifteen_eighths hcubic⟩

end CliqueReplacementRegular

end Papers.arxiv_2511_10717
