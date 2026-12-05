module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2503_21672.HypergraphOps

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Structural Graph Classification for Rank-2 Avoider–Enforcer Games

Elementary graphs (`twoP3Graph`, `bullGraph`, `threeSunletGraph`, `IsPseudoStar`), component
predicates (`IsP1OrP2Graph`, `IsSLComponentGraph`), and forbidden-subgraph structural
classifications on `SimpleGraph V` for Section 3 of `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.twoP3Graph`, `Papers.arxiv_2503_21672.bullGraph`,
  `Papers.arxiv_2503_21672.threeSunletGraph`, `Papers.arxiv_2503_21672.IsPseudoStar`
- `Papers.arxiv_2503_21672.IsP1OrP2Graph`, `Papers.arxiv_2503_21672.IsSLComponentGraph`
- `Papers.arxiv_2503_21672.not_pathGraph_three_isContained_iff_components`
- `Papers.arxiv_2503_21672.lem_graphs`,
  `Papers.arxiv_2503_21672.not_forbidden_rank2_isContained_iff_components`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, Section 3, lines 484–591):
  elementary graphs, $P_3$-free component characterization, Lemma `lem:graphs` (lines 546–578 and
  Figure `fig:cases_bull`), and Proposition `prop:graphs_E` component structure (lines 580–591).

## Formalization Notes

None.
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2503_21672

section ElementaryGraphs

variable {V W : Type*}

/-- The graph $2P_3$ formed by two vertex-disjoint copies of the 3-vertex path $P_3$. -/
abbrev twoP3Graph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3

/-- The 5-vertex *bull* graph: a triangle on `{0, 1, 2}` plus pendant edges `{0, 3}` and
`{1, 4}`. -/
def bullGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `bullGraph`. -/
lemma bullGraph_def :
    bullGraph =
      { Adj := fun u v ↦
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ } := by rfl

/-- Adjacency characterization of `bullGraph`. -/
@[simp, grind =]
theorem bullGraph_adj (u v : Fin 5) :
    bullGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by exact Iff.rfl

instance instDecidableRelBullGraphAdj : DecidableRel bullGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
     (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)))

/-- The bull graph is connected. -/
theorem bullGraph_connected : bullGraph.Connected := by
  have hr (v : Fin 5) : bullGraph.Reachable 0 v := by
    fin_cases v <;> first
      | exact .refl 0 | exact SimpleGraph.Adj.reachable (by decide)
      | exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- The 6-vertex *3-sunlet* graph: a triangle on `{0, 1, 2}` plus pendant edges `{0, 3}`, `{1, 4}`,
and `{2, 5}`. -/
def threeSunletGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `threeSunletGraph`. -/
lemma threeSunletGraph_def :
    threeSunletGraph =
      { Adj := fun u v ↦
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ } := by rfl

/-- Adjacency characterization of `threeSunletGraph`. -/
@[simp, grind =]
theorem threeSunletGraph_adj (u v : Fin 6) :
    threeSunletGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) := by exact Iff.rfl

instance instDecidableRelThreeSunletGraphAdj : DecidableRel threeSunletGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
     (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)))

/-- The 3-sunlet graph is connected. -/
theorem threeSunletGraph_connected : threeSunletGraph.Connected := by
  have hr (v : Fin 6) : threeSunletGraph.Reachable 0 v := by
    fin_cases v <;> first
      | exact .refl 0 | exact SimpleGraph.Adj.reachable (by decide)
      | exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      | exact (SimpleGraph.Adj.reachable (v := 2) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- A finite connected graph `G` on at least 3 vertices is a *pseudo-star* if there exists a vertex
`y` whose deletion `G.induce {v | v ≠ y}` has only connected components of size 1 or 2. -/
def IsPseudoStar (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Finite V ∧ 3 ≤ Nat.card V ∧
    ∃ y : V, ∀ C : (G.induce {v : V | v ≠ y}).ConnectedComponent,
      C.supp.ncard = 1 ∨ C.supp.ncard = 2

/-- Definitional unfolding of `IsPseudoStar`. -/
lemma isPseudoStar_def (G : SimpleGraph V) :
    IsPseudoStar G ↔
      G.Connected ∧ Finite V ∧ 3 ≤ Nat.card V ∧
        ∃ y : V, ∀ C : (G.induce {v : V | v ≠ y}).ConnectedComponent,
          C.supp.ncard = 1 ∨ C.supp.ncard = 2 := by exact Iff.rfl

private def induceNeIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (y : V) :
    G₁.induce {v : V | v ≠ y} ≃g G₂.induce {w : W | w ≠ e y} where
  toFun v := ⟨e v.1, fun h ↦ v.2 (e.injective h)⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (by simpa using congrArg e h)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := e.map_rel_iff

/-- `IsPseudoStar` is preserved along graph isomorphisms. -/
theorem IsPseudoStar.of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (h : IsPseudoStar G₁) : IsPseudoStar G₂ := by
  rcases h with ⟨hconn, hfin, hcard, y, hy⟩
  refine ⟨e.connected_iff.mp hconn, Finite.of_equiv V e.toEquiv,
    Nat.card_congr e.toEquiv ▸ hcard, e y, fun C ↦ ?_⟩
  let e' := induceNeIso e y
  have heq : C.supp.ncard = ((e'.symm.connectedComponentEquiv C).supp).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (C.isoEquivSupp e'.symm)
  exact heq ▸ hy _

/-- `IsPseudoStar` is invariant under graph isomorphism. -/
theorem iso_isPseudoStar_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsPseudoStar G₁ ↔ IsPseudoStar G₂ := ⟨IsPseudoStar.of_iso e, IsPseudoStar.of_iso e.symm⟩

/-- A graph `G` is isomorphic to $P_1$ or $P_2$. -/
def IsP1OrP2Graph (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.pathGraph 1) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 2)

/-- Definitional unfolding of `IsP1OrP2Graph`. -/
lemma isP1OrP2Graph_def (G : SimpleGraph V) :
    IsP1OrP2Graph G ↔
      Nonempty (G ≃g SimpleGraph.pathGraph 1) ∨ Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  exact Iff.rfl

/-- `IsP1OrP2Graph` is preserved along graph isomorphisms. -/
theorem IsP1OrP2Graph.of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (h : IsP1OrP2Graph G₁) : IsP1OrP2Graph G₂ :=
  h.elim (fun ⟨f⟩ ↦ Or.inl ⟨e.symm.trans f⟩) (fun ⟨f⟩ ↦ Or.inr ⟨e.symm.trans f⟩)

/-- `IsP1OrP2Graph` is invariant under graph isomorphism. -/
theorem iso_isP1OrP2Graph_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsP1OrP2Graph G₁ ↔ IsP1OrP2Graph G₂ := ⟨IsP1OrP2Graph.of_iso e, IsP1OrP2Graph.of_iso e.symm⟩

/-- A connected component graph of outcome $\mathsf{SL}$ in rank 2: isomorphic to $C_5$, isomorphic
to the bull graph, or a pseudo-star. -/
def IsSLComponentGraph (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.cycleGraph 5) ∨ Nonempty (G ≃g bullGraph) ∨ IsPseudoStar G

/-- Definitional unfolding of `IsSLComponentGraph`. -/
lemma isSLComponentGraph_def (G : SimpleGraph V) :
    IsSLComponentGraph G ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph 5) ∨ Nonempty (G ≃g bullGraph) ∨ IsPseudoStar G := by
  exact Iff.rfl

/-- `IsSLComponentGraph` is preserved along graph isomorphisms. -/
theorem IsSLComponentGraph.of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (h : IsSLComponentGraph G₁) : IsSLComponentGraph G₂ :=
  h.elim (fun ⟨f⟩ ↦ Or.inl ⟨e.symm.trans f⟩) fun h' ↦
    Or.inr (h'.imp (fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩) (IsPseudoStar.of_iso e))

/-- `IsSLComponentGraph` is invariant under graph isomorphism. -/
theorem iso_isSLComponentGraph_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsSLComponentGraph G₁ ↔ IsSLComponentGraph G₂ :=
  ⟨IsSLComponentGraph.of_iso e, IsSLComponentGraph.of_iso e.symm⟩

/-- No graph satisfies both `IsP1OrP2Graph` and `IsSLComponentGraph`. -/
theorem not_isP1OrP2Graph_and_isSLComponentGraph {G : SimpleGraph V} :
    ¬ (IsP1OrP2Graph G ∧ IsSLComponentGraph G) := by
  rintro ⟨hp, hsl⟩
  have hle : Nat.card V ≤ 2 :=
    hp.elim (fun ⟨e⟩ ↦ by rw [Nat.card_congr e.toEquiv, Nat.card_fin]; omega)
      (fun ⟨e⟩ ↦ by rw [Nat.card_congr e.toEquiv, Nat.card_fin])
  have hge : 3 ≤ Nat.card V :=
    hsl.elim (fun ⟨e⟩ ↦ by rw [Nat.card_congr e.toEquiv, Nat.card_fin]; omega) fun h' ↦
      h'.elim (fun ⟨e⟩ ↦ by rw [Nat.card_congr e.toEquiv, Nat.card_fin]; omega) (·.2.2.1)
  omega

/-- Explicit characterization of $P_3$ subgraph containment. -/
theorem pathGraph_three_isContained_iff (G : SimpleGraph V) :
    SimpleGraph.pathGraph 3 ⊑ G ↔ ∃ v u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 1, f 0, f 2, fun h ↦ absurd (f.injective h) (by decide),
    f.toHom.map_rel (by decide), f.toHom.map_rel (by decide)⟩, ?_⟩
  rintro ⟨v, u, w, huw, hvu, hvw⟩
  have hp : (SimpleGraph.Walk.cons hvu.symm (.cons hvw .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, G.ne_of_adj hvu.symm, G.ne_of_adj hvw, huw]
  exact hp.isContained_pathGraph

private lemma toSimpleGraph_isContained {G : SimpleGraph V} (C : G.ConnectedComponent) :
    C.toSimpleGraph ⊑ G := ⟨⟨C.toSimpleGraph_hom, Subtype.val_injective⟩⟩

private lemma isContained_iff_exists_component {H : SimpleGraph W} (hH : H.Connected)
    (G : SimpleGraph V) : H ⊑ G ↔ ∃ C : G.ConnectedComponent, H ⊑ C.toSimpleGraph := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ hC.trans (toSimpleGraph_isContained C)⟩
  obtain ⟨w₀⟩ := hH.nonempty; let C := G.connectedComponentMk (f w₀)
  have hmem (w : W) : f w ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr
    (SimpleGraph.ConnectedComponent.sound ((hH.preconnected w w₀).map f.toHom))
  exact ⟨C, ⟨⟨⟨fun w ↦ ⟨f w, hmem w⟩, fun hadj ↦ f.toHom.map_rel hadj⟩,
    fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩⟩

private lemma isP1OrP2Graph_iff_card [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsP1OrP2Graph G ↔ Nat.card V = 1 ∨ Nat.card V = 2 := by
  refine ⟨fun h ↦ h.elim (fun ⟨e⟩ ↦ Or.inl (by rw [Nat.card_congr e.toEquiv, Nat.card_fin]))
    (fun ⟨e⟩ ↦ Or.inr (by rw [Nat.card_congr e.toEquiv, Nat.card_fin])), ?_⟩
  rintro (h1 | h2)
  · let e : V ≃ Fin 1 := Finite.equivFinOfCardEq h1; refine Or.inl ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    have huv : e u = e v := Subsingleton.elim _ _
    rw [huv, e.injective huv]; simp [SimpleGraph.irrefl]
  · let e : V ≃ Fin 2 := Finite.equivFinOfCardEq h2; refine Or.inr ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    rw [SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj]
    refine ⟨fun hne ↦ ?_, fun huv huveq ↦ G.ne_of_adj huv (e.injective huveq)⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg e h)
    have huniv : ({u, v} : Set V) = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ, h2, Set.ncard_pair huv]) (Set.toFinite _)
    obtain ⟨p⟩ := hconn.preconnected u v
    have hadj : G.Adj u p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne huv)
    rcases (huniv.symm ▸ Set.mem_univ p.snd : p.snd ∈ ({u, v} : Set V)) with hsu | hsv
    · exact False.elim (G.ne_of_adj hadj hsu.symm)
    · exact Set.mem_singleton_iff.mp hsv ▸ hadj

private lemma closed_eq_univ_of_connected {G : SimpleGraph V} (hconn : G.Connected) {S : Set V}
    {v₀ : V} (hv₀ : v₀ ∈ S) (hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S) (v : V) :
    v ∈ S := by
  obtain ⟨p⟩ := hconn.preconnected v₀ v
  induction p with
  | nil => exact hv₀
  | @cons a b _ hadj _ ih => exact ih (hclosed a hv₀ b hadj)

/-- A finite graph avoids $P_3$ as a subgraph iff every connected component is $P_1$ or $P_2$. -/
theorem not_pathGraph_three_isContained_iff_components [Finite V] (G : SimpleGraph V) :
    ¬ (SimpleGraph.pathGraph 3 ⊑ G) ↔
      ∀ C : G.ConnectedComponent, IsP1OrP2Graph C.toSimpleGraph := by
  rw [isContained_iff_exists_component (SimpleGraph.connected_pathGraph_add_one 2), not_exists]
  refine forall_congr' fun C ↦ ?_; rw [isP1OrP2Graph_iff_card C.connected_toSimpleGraph]
  refine ⟨fun hno ↦ ?_, ?_⟩
  · rw [pathGraph_three_isContained_iff] at hno; push Not at hno
    obtain ⟨x₀⟩ := C.connected_toSimpleGraph.nonempty
    by_cases hex : ∃ x₁ : C, C.toSimpleGraph.Adj x₀ x₁
    · obtain ⟨x₁, hx₀₁⟩ := hex
      have hsub (v : C) : v ∈ ({x₀, x₁} : Set C) :=
        closed_eq_univ_of_connected C.connected_toSimpleGraph (Set.mem_insert x₀ {x₁}) (by
          rintro u (rfl | rfl) w huw
          · exact Set.mem_insert_of_mem u (Set.mem_singleton_iff.mpr
              (by by_contra hne; exact hno u w x₁ hne huw hx₀₁))
          · exact (by by_contra hne; exact hno u w x₀ hne huw hx₀₁.symm : w = x₀) ▸
              Set.mem_insert x₀ {u}) v
      exact Or.inr (by rw [← Set.ncard_univ, (Set.eq_univ_of_forall hsub).symm,
        Set.ncard_pair (C.toSimpleGraph.ne_of_adj hx₀₁)])
    · push Not at hex
      have hsub (v : C) : v ∈ ({x₀} : Set C) :=
        closed_eq_univ_of_connected C.connected_toSimpleGraph (Set.mem_singleton x₀)
          (fun u hu w h ↦ False.elim (hex w (Set.mem_singleton_iff.mp hu ▸ h))) v
      exact Or.inl (by
        rw [← Set.ncard_univ, (Set.eq_univ_of_forall hsub).symm, Set.ncard_singleton])
  · rintro (h1 | h2) ⟨f⟩ <;>
    · have hle := Nat.card_le_card_of_injective f f.injective; rw [Nat.card_fin] at hle; omega

private lemma not_pathGraph_three_isContained_induce_iff (G : SimpleGraph V) (y : V) :
    ¬ (SimpleGraph.pathGraph 3 ⊑ G.induce {v : V | v ≠ y}) ↔
      ∀ v u w : V, v ≠ y → u ≠ y → w ≠ y → G.Adj v u → G.Adj v w → u = w := by
  rw [pathGraph_three_isContained_iff]; push Not
  exact ⟨fun h v u w hv hu hw hvu hvw ↦ by
      by_contra huw
      exact h ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ (fun heq ↦ huw (congrArg Subtype.val heq)) hvu hvw,
    fun h ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ huw hvu hvw ↦ huw (Subtype.ext (h v u w hv hu hw hvu hvw))⟩

private lemma isPseudoStar_iff_induce (G : SimpleGraph V) :
    IsPseudoStar G ↔ G.Connected ∧ Finite V ∧ 3 ≤ Nat.card V ∧
      ∃ y : V, ¬ (SimpleGraph.pathGraph 3 ⊑ G.induce {v : V | v ≠ y}) := by
  rw [isPseudoStar_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hfin ↦ and_congr_right fun _ ↦ ?_
  have : Finite V := hfin
  refine exists_congr fun y ↦ ?_; rw [not_pathGraph_three_isContained_iff_components]
  refine forall_congr' fun C ↦ ?_
  rw [isP1OrP2Graph_iff_card C.connected_toSimpleGraph,
    show Nat.card C = C.supp.ncard from Nat.card_coe_set_eq C.supp]

/-- Every pseudo-star has a vertex `y` whose deletion leaves only $P_1$ or $P_2$ components. -/
theorem IsPseudoStar.exists_components_isP1OrP2Graph {G : SimpleGraph V} (h : IsPseudoStar G) :
    ∃ y : V, ∀ C : (G.induce {v : V | v ≠ y}).ConnectedComponent,
      IsP1OrP2Graph C.toSimpleGraph := by
  have : Finite V := h.2.1; obtain ⟨y, hy⟩ := (isPseudoStar_iff_induce G).mp h |>.2.2.2
  exact ⟨y, (not_pathGraph_three_isContained_iff_components _).mp hy⟩

/-- $C_3$ is a pseudo-star. -/
theorem isPseudoStar_cycleGraph_three : IsPseudoStar (SimpleGraph.cycleGraph 3) :=
  (isPseudoStar_iff_induce _).mpr ⟨SimpleGraph.connected_cycleGraph_add_one, inferInstance,
    by simp, 0, (not_pathGraph_three_isContained_induce_iff _ _).mpr (by decide)⟩

/-- $P_3$ is a pseudo-star. -/
theorem isPseudoStar_pathGraph_three : IsPseudoStar (SimpleGraph.pathGraph 3) :=
  (isPseudoStar_iff_induce _).mpr ⟨SimpleGraph.connected_pathGraph_add_one 2, inferInstance,
    by simp, 1, (not_pathGraph_three_isContained_induce_iff _ _).mpr (by decide)⟩

/-- $P_4$ is a pseudo-star. -/
theorem isPseudoStar_pathGraph_four : IsPseudoStar (SimpleGraph.pathGraph 4) :=
  (isPseudoStar_iff_induce _).mpr ⟨SimpleGraph.connected_pathGraph_add_one 3, inferInstance,
    by simp, 1, (not_pathGraph_three_isContained_induce_iff _ _).mpr (by decide)⟩

/-- $P_5$ is a pseudo-star. -/
theorem isPseudoStar_pathGraph_five : IsPseudoStar (SimpleGraph.pathGraph 5) :=
  (isPseudoStar_iff_induce _).mpr ⟨SimpleGraph.connected_pathGraph_add_one 4, inferInstance,
    by simp, 2, (not_pathGraph_three_isContained_induce_iff _ _).mpr (by decide)⟩

/-- The bull graph contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_bullGraph : SimpleGraph.pathGraph 3 ⊑ bullGraph :=
  (pathGraph_three_isContained_iff bullGraph).mpr ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- $C_4$ contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_cycleGraph_four :
    SimpleGraph.pathGraph 3 ⊑ SimpleGraph.cycleGraph 4 :=
  (pathGraph_three_isContained_iff _).mpr ⟨1, 0, 2, by decide, by decide, by decide⟩

/-- $C_5$ contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_cycleGraph_five :
    SimpleGraph.pathGraph 3 ⊑ SimpleGraph.cycleGraph 5 :=
  (pathGraph_three_isContained_iff _).mpr ⟨1, 0, 2, by decide, by decide, by decide⟩

/-- The 3-sunlet graph contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_threeSunletGraph :
    SimpleGraph.pathGraph 3 ⊑ threeSunletGraph :=
  (pathGraph_three_isContained_iff _).mpr ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Every pseudo-star contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_of_isPseudoStar {G : SimpleGraph V} (h : IsPseudoStar G) :
    SimpleGraph.pathGraph 3 ⊑ G := by
  rcases h with ⟨hconn, hfin, hcard, -⟩; have : Finite V := hfin
  by_contra hno; obtain ⟨v₀⟩ := hconn.nonempty; let C := G.connectedComponentMk v₀
  have hC := (not_pathGraph_three_isContained_iff_components G).mp hno C
  have hsupp : C.supp = Set.univ := Set.eq_univ_of_forall fun v ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mpr
      (SimpleGraph.ConnectedComponent.sound (hconn.preconnected v v₀))
  have hc : Nat.card C = Nat.card V := by
    rw [show Nat.card C = C.supp.ncard from Nat.card_coe_set_eq C.supp, hsupp, Set.ncard_univ]
  rcases (isP1OrP2Graph_iff_card C.connected_toSimpleGraph).mp hC with h1 | h2 <;> omega

/-- Every `IsSLComponentGraph` contains $P_3$ as a subgraph. -/
theorem pathGraph_three_isContained_of_isSLComponentGraph {G : SimpleGraph V}
    (h : IsSLComponentGraph G) : SimpleGraph.pathGraph 3 ⊑ G :=
  h.elim (fun ⟨e⟩ ↦ (SimpleGraph.isContained_congr_right e).mpr
    pathGraph_three_isContained_cycleGraph_five) fun h' ↦
    h'.elim (fun ⟨e⟩ ↦ (SimpleGraph.isContained_congr_right e).mpr
      pathGraph_three_isContained_bullGraph) pathGraph_three_isContained_of_isPseudoStar

end ElementaryGraphs

section StructuralClassification

variable {V W : Type*}

private def copyP3OfVertices {G : SimpleGraph V} {v u w : V} (huw : u ≠ w)
    (hvu : G.Adj v u) (hvw : G.Adj v w) : SimpleGraph.Copy (SimpleGraph.pathGraph 3) G where
  toHom :=
    { toFun := fun i ↦ if i = 0 then u else if i = 1 then v else w
      map_rel' := fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [SimpleGraph.pathGraph_adj] at hij
        all_goals first
          | exact False.elim (by omega) | exact hvu.symm | exact hvu | exact hvw | exact hvw.symm }
  injective' := fun i j hij ↦ by
    have hvu_ne := G.ne_of_adj hvu; have hvw_ne := G.ne_of_adj hvw
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first
      | rfl | exact False.elim (hvu_ne.symm hij) | exact False.elim (huw hij)
      | exact False.elim (hvu_ne hij) | exact False.elim (hvw_ne hij)
      | exact False.elim (huw.symm hij) | exact False.elim (hvw_ne.symm hij)

private def copyTwoP3OfDisjoint {G : SimpleGraph V}
    (c₁ c₂ : SimpleGraph.Copy (SimpleGraph.pathGraph 3) G)
    (hdisj : Disjoint (Set.range c₁) (Set.range c₂)) : SimpleGraph.Copy twoP3Graph G where
  toHom :=
    { toFun := Sum.elim c₁ c₂
      map_rel' := by
        rintro (a | a) (b | b) hab
        · exact c₁.toHom.map_rel (SimpleGraph.sum_adj_inl.mp hab)
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr a b hab)
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr b a hab.symm)
        · exact c₂.toHom.map_rel (SimpleGraph.sum_adj_inr.mp hab) }
  injective' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (c₁.injective h)
    · exact False.elim (Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hdisj ⟨b, rfl⟩ ⟨a, h⟩)
    · exact congrArg Sum.inr (c₂.injective h)

private lemma twoP3Graph_isContained_of_disjoint_p3 {G : SimpleGraph V}
    {v₁ u₁ w₁ v₂ u₂ w₂ : V} (h₁ : u₁ ≠ w₁) (ha₁ : G.Adj v₁ u₁) (hb₁ : G.Adj v₁ w₁)
    (h₂ : u₂ ≠ w₂) (ha₂ : G.Adj v₂ u₂) (hb₂ : G.Adj v₂ w₂)
    (hdisj : Disjoint ({u₁, v₁, w₁} : Set V) {u₂, v₂, w₂}) : twoP3Graph ⊑ G := by
  have hmem (v u w : V) (h : u ≠ w) (ha : G.Adj v u) (hb : G.Adj v w) (i : Fin 3) :
      copyP3OfVertices h ha hb i ∈ ({u, v, w} : Set V) := by
    change (if i = 0 then u else if i = 1 then v else w) ∈ ({u, v, w} : Set V)
    fin_cases i <;> simp
  exact ⟨copyTwoP3OfDisjoint (copyP3OfVertices h₁ ha₁ hb₁) (copyP3OfVertices h₂ ha₂ hb₂)
    (hdisj.mono (Set.range_subset_iff.mpr (hmem v₁ u₁ w₁ h₁ ha₁ hb₁))
      (Set.range_subset_iff.mpr (hmem v₂ u₂ w₂ h₂ ha₂ hb₂)))⟩

private lemma cycleGraph_four_isContained_iff (G : SimpleGraph V) :
    SimpleGraph.cycleGraph 4 ⊑ G ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f 0, f 1, f 2, f 3, fun h ↦ absurd (f.injective h) (by decide),
    fun h ↦ absurd (f.injective h) (by decide), f.toHom.map_rel (by decide),
    f.toHom.map_rel (by decide), f.toHom.map_rel (by decide), f.toHom.map_rel (by decide)⟩, ?_⟩
  rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  rw [SimpleGraph.cycleGraph_isContained_iff (by omega)]
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by simp [SimpleGraph.Walk.cons_isPath_iff, G.ne_of_adj hbc, G.ne_of_adj hcd,
    G.ne_of_adj hda, G.ne_of_adj hab.symm, hac.symm, hbd], by simp⟩

private lemma induce_ne_isContained_of_copy {H : SimpleGraph W} {G : SimpleGraph V}
    (f : SimpleGraph.Copy H G) (y : V) (hH : SimpleGraph.pathGraph 3 ⊑ H)
    (hdel : ∀ w₀ : W, SimpleGraph.pathGraph 3 ⊑ H.induce {w : W | w ≠ w₀}) :
    SimpleGraph.pathGraph 3 ⊑ G.induce {v : V | v ≠ y} := by
  by_cases hy : ∃ w₀ : W, f w₀ = y
  · obtain ⟨w₀, rfl⟩ := hy
    exact (hdel w₀).trans ⟨⟨⟨fun w ↦ ⟨f w.1, fun h ↦ w.2 (f.injective h)⟩,
      fun hadj ↦ f.toHom.map_rel hadj⟩,
      fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h))⟩⟩
  · push Not at hy
    exact hH.trans ⟨⟨⟨fun w ↦ ⟨f w, hy w⟩, fun hadj ↦ f.toHom.map_rel hadj⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩

private lemma not_forbidden_of_isPseudoStar {G : SimpleGraph V} (h : IsPseudoStar G) :
    ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G) := by
  obtain ⟨y, hy⟩ := (isPseudoStar_iff_induce G).mp h |>.2.2.2
  have hp10 : (SimpleGraph.pathGraph 3).Adj 1 0 := by decide
  have hp12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  refine ⟨fun ⟨f⟩ ↦ hy ?_, fun ⟨f⟩ ↦ hy ?_, fun ⟨f⟩ ↦ hy ?_⟩
  · refine induce_ne_isContained_of_copy f y
      ((SimpleGraph.Embedding.sumInl (G := SimpleGraph.pathGraph 3)).isContained) fun w₀ ↦ ?_
    rw [pathGraph_three_isContained_iff]
    cases w₀ with
    | inl _ => exact ⟨⟨.inr 1, by simp⟩, ⟨.inr 0, by simp⟩, ⟨.inr 2, by simp⟩,
        fun h ↦ absurd (Sum.inr.inj (congrArg Subtype.val h)) (by decide),
        (SimpleGraph.sum_adj_inr (G := SimpleGraph.pathGraph 3)).mpr hp10,
        (SimpleGraph.sum_adj_inr (G := SimpleGraph.pathGraph 3)).mpr hp12⟩
    | inr _ => exact ⟨⟨.inl 1, by simp⟩, ⟨.inl 0, by simp⟩, ⟨.inl 2, by simp⟩,
        fun h ↦ absurd (Sum.inl.inj (congrArg Subtype.val h)) (by decide),
        (SimpleGraph.sum_adj_inl (H := SimpleGraph.pathGraph 3)).mpr hp10,
        (SimpleGraph.sum_adj_inl (H := SimpleGraph.pathGraph 3)).mpr hp12⟩
  · refine induce_ne_isContained_of_copy f y pathGraph_three_isContained_cycleGraph_four fun w₀ ↦ ?_
    rw [pathGraph_three_isContained_iff]; fin_cases w₀
    · exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
  · refine induce_ne_isContained_of_copy f y pathGraph_three_isContained_threeSunletGraph
      fun w₀ ↦ ?_
    rw [pathGraph_three_isContained_iff]; fin_cases w₀
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide⟩
    all_goals
      exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩

private lemma ncard_neighborSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet i).ncard = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_neighborSet, Set.ncard_pair]
  simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]; exact ne_of_beq_false rfl

private lemma connected_iso_path_or_cycle_of_deg_le_two [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2) :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃g SimpleGraph.pathGraph n)) ∨
      (∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g SimpleGraph.cycleGraph n)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hmax' {u v : V} (q : G.Walk u v) (hq : q.IsPath) : q.length ≤ p.length := hmax u v q hq
  have hint {u v : V} {q : G.Walk u v} (hq : q.IsPath) {i : ℕ} (hi0 : i ≠ 0)
      (hilt : i < q.length) :
      q.toSubgraph.neighborSet (q.getVert i) = G.neighborSet (q.getVert i) :=
    Set.eq_of_subset_of_ncard_le (SimpleGraph.Subgraph.neighborSet_subset q.toSubgraph _)
      (by rw [hq.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt]; exact hdeg _)
      (Set.toFinite _)
  have hend {u v : V} {q : G.Walk u v} (hq : q.IsPath) (hqlen : q.length = p.length) {w : V}
      (huw : G.Adj u w) : w = q.getVert 1 ∨ w = v := by
    have hws : w ∈ q.support := by
      by_contra hnw
      have hlt := hmax' (.cons huw.symm q) ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq, hnw⟩)
      simp [hqlen] at hlt
    obtain ⟨i, rfl, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hws
    have hi0 : i ≠ 0 := fun h0 ↦ G.ne_of_adj huw (by simp [h0])
    rcases Nat.eq_or_lt_of_le hile with rfl | hilt
    · exact Or.inr q.getVert_length
    · have humem : q.getVert 0 ∈ q.toSubgraph.neighborSet (q.getVert i) := by
        rw [hint hq hi0 hilt]; simpa using huw.symm
      rw [hq.neighborSet_toSubgraph_internal hi0 hilt] at humem
      rcases humem with h1 | h2
      · have := hq.getVert_injOn (by simp) (by simp; omega) h1; exact Or.inl (by congr 1; omega)
      · have := hq.getVert_injOn (by simp) (by simp; omega) h2; omega
  by_cases hcyc : G.Adj a b ∧ 2 ≤ p.length
  · let c : G.Walk b b := .cons hcyc.1.symm p
    have hc : c.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]; refine ⟨hp, fun hmem ↦ ?_⟩
      obtain ⟨i, hs, hilt⟩ := p.toSubgraph_adj_iff.mp
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hmem)
      rw [show s(b, a) = s(p.getVert p.length, p.getVert 0) by simp, Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := hp.getVert_injOn (by simp; omega) (by simp) h1; omega
      · have := hp.getVert_injOn (by simp; omega) (by simp) h2
        have := hp.getVert_injOn (by simp; omega) (by simp) h1; omega
    have hcnb (v : V) (hv : v ∈ c.support) : c.toSubgraph.neighborSet v = G.neighborSet v :=
      Set.eq_of_subset_of_ncard_le (c.toSubgraph.neighborSet_subset v)
        (by rw [hc.ncard_neighborSet_toSubgraph_eq_two hv]; exact hdeg v) (Set.toFinite _)
    have huniv (v : V) : v ∈ ({x : V | x ∈ c.support} : Set V) :=
      closed_eq_univ_of_connected hconn c.start_mem_support (fun u hu w huw ↦
        SimpleGraph.Walk.mem_support_of_adj_toSubgraph
          (show c.toSubgraph.Adj u w by
            change w ∈ c.toSubgraph.neighborSet u; rw [hcnb u hu]; exact huw).symm) v
    let n := c.length; have hn : 3 ≤ n := by dsimp [n, c]; omega
    let f : Fin n → V := fun i ↦ c.getVert i.val
    have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext <|
      hc.getVert_injOn' (by simp [n]; omega) (by simp [n]; omega) hij
    have hfsurj : Function.Surjective f := fun v ↦ by
      obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (huniv v)
      exact (Nat.eq_or_lt_of_le hk).elim (fun h ↦ ⟨⟨0, by omega⟩, by simp [f, h]⟩)
        fun hklt ↦ ⟨⟨k, hklt⟩, rfl⟩
    let e : Fin n ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    have key {i j : Fin n} (h : (j - i).val = 1) : G.Adj (e i) (e j) := by
      rcases Nat.lt_or_ge j.val i.val with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        change G.Adj (c.getVert i.val) (c.getVert j.val)
        rw [show i.val = c.length - 1 by omega, show j.val = 0 by omega,
          SimpleGraph.Walk.getVert_zero]; exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le hij] at h; change G.Adj (c.getVert i.val) (c.getVert j.val)
        rw [show j.val = i.val + 1 by omega]; exact c.adj_getVert_succ (by omega)
    have hfwd (i j : Fin n) (h : (SimpleGraph.cycleGraph n).Adj i j) : G.Adj (e i) (e j) :=
      (SimpleGraph.cycleGraph_adj'.mp h).elim (fun h1 ↦ (key h1).symm) key
    have hbwd (i j : Fin n) (hij : G.Adj (e i) (e j)) : (SimpleGraph.cycleGraph n).Adj i j := by
      have hsub : e '' (SimpleGraph.cycleGraph n).neighborSet i ⊆ G.neighborSet (e i) := by
        rintro _ ⟨k, hk, rfl⟩; exact hfwd i k hk
      have heq := Set.eq_of_subset_of_ncard_le hsub
        (by rw [Set.ncard_image_of_injective _ e.injective, ncard_neighborSet_cycleGraph hn];
            exact hdeg (e i)) (Set.toFinite _)
      rcases (heq.symm ▸ hij : e j ∈ e '' (SimpleGraph.cycleGraph n).neighborSet i) with ⟨k, hk, h⟩
      exact e.injective h ▸ hk
    exact Or.inr ⟨n, hn, ⟨(⟨e, fun {i j} ↦ ⟨hbwd i j, hfwd i j⟩⟩ : _ ≃g G).symm⟩⟩
  · have hend_sub {u v : V} (q : G.Walk u v) (hq : q.IsPath) (hqlen : q.length = p.length)
        (hnq : ¬ (G.Adj u v ∧ 2 ≤ q.length)) (hpos : 0 < q.length) {w : V} (hadj : G.Adj u w) :
        q.toSubgraph.Adj u w := by
      rcases hend hq hqlen hadj with hw1 | hwv
      · rw [hw1]; simpa using q.toSubgraph_adj_getVert (i := 0) hpos
      · have hlen1 : q.length = 1 := by
          have : ¬ (2 ≤ q.length) := fun h2 ↦ hnq ⟨hwv ▸ hadj, h2⟩; omega
        rw [hwv.trans (hlen1 ▸ q.getVert_length).symm]
        simpa using q.toSubgraph_adj_getVert (i := 0) hpos
    have hsub (v : V) (hv : v ∈ p.support) : G.neighborSet v ⊆ p.toSubgraph.neighborSet v := by
      intro w hvw
      obtain ⟨i, rfl, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
      rcases Nat.eq_zero_or_pos p.length with h0 | hpos
      · have hi0 : i = 0 := by omega
        subst hi0
        have hp0 : p.getVert 0 = a := p.getVert_zero
        have hab : b = a := p.getVert_length.symm.trans (h0 ▸ p.getVert_zero)
        have hp1 : p.getVert 1 = a :=
          (p.getVert_of_length_le (by omega)).trans hab
        rw [hp0] at hvw
        rcases hend hp rfl hvw with hw1 | hwb
        · exact False.elim (G.ne_of_adj hvw (hw1.trans hp1).symm)
        · exact False.elim (G.ne_of_adj hvw (hwb.trans hab).symm)
      · by_cases hi0 : i = 0
        · subst hi0; rw [p.getVert_zero] at hvw ⊢
          exact (p.toSubgraph.mem_neighborSet _ _).mpr (hend_sub p hp rfl hcyc hpos hvw)
        · rcases Nat.eq_or_lt_of_le hile with hilen | hilt
          · rw [hilen, p.getVert_length] at hvw ⊢; change p.toSubgraph.Adj b w
            rw [← p.toSubgraph_reverse]
            exact hend_sub p.reverse hp.reverse (by simp)
              (fun ⟨h1, h2⟩ ↦ hcyc ⟨h1.symm, by simpa using h2⟩) (by simp; omega) hvw
          · rw [hint hp hi0 hilt]; exact hvw
    have huniv (v : V) : v ∈ p.toSubgraph.verts :=
      closed_eq_univ_of_connected hconn p.start_mem_verts_toSubgraph
        (fun u hu w huw ↦ p.toSubgraph.edge_vert (hsub u (p.mem_verts_toSubgraph.mp hu) huw).symm) v
    let e_sub : p.toSubgraph.coe ≃g G :=
      { toEquiv := Equiv.ofBijective Subtype.val
          ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, huniv v⟩, rfl⟩⟩
        map_rel_iff' := fun {u w} ↦
          ⟨fun h ↦ hsub u.1 (p.mem_verts_toSubgraph.mp u.2) h, fun h ↦ h.adj_sub⟩ }
    exact Or.inl ⟨p.length + 1, by omega, ⟨e_sub.symm.trans hp.pathGraphIsoToSubgraph.symm⟩⟩

private lemma twoP3Graph_isContained_pathGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    twoP3Graph ⊑ SimpleGraph.pathGraph n := by
  let c₁ : SimpleGraph.Copy (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph n) :=
    ⟨⟨fun i ↦ ⟨i.val, by omega⟩, fun {i j} h ↦ by simpa [SimpleGraph.pathGraph_adj] using h⟩,
      fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let c₂ : SimpleGraph.Copy (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph n) :=
    ⟨⟨fun i ↦ ⟨i.val + 3, by omega⟩, fun {i j} h ↦ by
        simp only [SimpleGraph.pathGraph_adj] at h ⊢; omega⟩,
      fun i j h ↦ Fin.ext (by have : i.val + 3 = j.val + 3 := congrArg Fin.val h; omega)⟩
  refine ⟨copyTwoP3OfDisjoint c₁ c₂ (Set.disjoint_left.mpr ?_)⟩
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; have : j.val + 3 = i.val := congrArg Fin.val hj; omega

private lemma twoP3_of_six {G : SimpleGraph V} (g : Fin 6 → V) (hginj : Function.Injective g)
    (b₁ a₁ c₁ b₂ a₂ c₂ : Fin 6) (hnodup : ([a₁, b₁, c₁, a₂, b₂, c₂] : List (Fin 6)).Nodup)
    (h1a : G.Adj (g b₁) (g a₁)) (h1b : G.Adj (g b₁) (g c₁))
    (h2a : G.Adj (g b₂) (g a₂)) (h2b : G.Adj (g b₂) (g c₂)) : twoP3Graph ⊑ G := by
  have hm := hnodup.map hginj
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hm
  rcases hm with ⟨⟨_, hac₁, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, hac₂⟩, _, _⟩
  refine twoP3Graph_isContained_of_disjoint_p3 hac₁ h1a h1b hac₂ h2a h2b (Set.disjoint_left.mpr ?_)
  rintro _ (rfl | rfl | rfl) (h | h | h) <;> contradiction

private lemma iso_bullGraph_of_bull_copy_in_forbidden_free {G : SimpleGraph V}
    (hconn : G.Connected) (hno2P3 : ¬ (twoP3Graph ⊑ G))
    (hnoC4 : ¬ (SimpleGraph.cycleGraph 4 ⊑ G)) (hnoSun : ¬ (threeSunletGraph ⊑ G))
    (f : Fin 5 → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i j : Fin 5, bullGraph.Adj i j → G.Adj (f i) (f j)) :
    Nonempty (G ≃g bullGraph) := by
  have hne5 {i j : Fin 5} (hne : i ≠ j) : f i ≠ f j := fun h ↦ hne (hfinj h)
  have hchord {i j : Fin 5} (hij : i < j) (hnadj : ¬ bullGraph.Adj i j) : ¬ G.Adj (f i) (f j) := by
    intro hadj; refine hnoC4 ((cycleGraph_four_isContained_iff G).mpr ?_)
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij hnadj; decide)
    · exact ⟨f 0, f 2, f 1, f 4, hne5 (by decide), hne5 (by decide),
        hfadj 0 2 (by decide), hfadj 2 1 (by decide), hfadj 1 4 (by decide), hadj.symm⟩
    · exact ⟨f 1, f 2, f 0, f 3, hne5 (by decide), hne5 (by decide),
        hfadj 1 2 (by decide), hfadj 2 0 (by decide), hfadj 0 3 (by decide), hadj.symm⟩
    · exact ⟨f 0, f 1, f 2, f 3, hne5 (by decide), hne5 (by decide),
        hfadj 0 1 (by decide), hfadj 1 2 (by decide), hadj, hfadj 3 0 (by decide)⟩
    · exact ⟨f 1, f 0, f 2, f 4, hne5 (by decide), hne5 (by decide),
        hfadj 1 0 (by decide), hfadj 0 2 (by decide), hadj, hfadj 4 1 (by decide)⟩
    · exact ⟨f 0, f 1, f 4, f 3, hne5 (by decide), hne5 (by decide),
        hfadj 0 1 (by decide), hfadj 1 4 (by decide), hadj.symm, hfadj 3 0 (by decide)⟩
  have hiff (i j : Fin 5) : G.Adj (f i) (f j) ↔ bullGraph.Adj i j :=
    ⟨fun hij ↦ by
      by_contra hnadj; rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hchord hlt hnadj hij
      · exact G.ne_of_adj hij rfl
      · exact hchord hgt (fun h ↦ hnadj h.symm) hij.symm, hfadj i j⟩
  have hno_ext (k : Fin 5) (w : V) (hw : w ∉ Set.range f) (hadj : G.Adj (f k) w) : False := by
    let g : Fin 6 → V := fun i ↦ if h : i.val < 5 then f ⟨i.val, h⟩ else w
    have hginj : Function.Injective g := fun a b hab ↦ by
      by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5 <;>
        simp only [g, ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (by simpa using congrArg Fin.val (hfinj hab))
      · exact False.elim (hw ⟨⟨a.val, ha⟩, hab⟩)
      · exact False.elim (hw ⟨⟨b.val, hb⟩, hab.symm⟩)
      · omega
    have hbg (a b : Fin 6) (ha : a.val < 5) (hb : b.val < 5)
        (hab : bullGraph.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩) : G.Adj (g a) (g b) := by
      simp only [g, ha, hb, ↓reduceDIte]; exact hfadj _ _ hab
    fin_cases k
    · exact hno2P3 (twoP3_of_six g hginj 0 3 5 1 2 4 (by decide)
        (hbg 0 3 (by decide) (by decide) (by decide)) (by simpa [g] using hadj)
        (hbg 1 2 (by decide) (by decide) (by decide)) (hbg 1 4 (by decide) (by decide) (by decide)))
    · exact hno2P3 (twoP3_of_six g hginj 1 4 5 0 2 3 (by decide)
        (hbg 1 4 (by decide) (by decide) (by decide)) (by simpa [g] using hadj)
        (hbg 0 2 (by decide) (by decide) (by decide)) (hbg 0 3 (by decide) (by decide) (by decide)))
    · refine hnoSun ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hginj⟩⟩
      have hadj' : G.Adj (f 2) (g 5) := by simpa [g] using hadj
      rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      all_goals first
        | exact hbg _ _ (by decide) (by decide) (by decide) | exact hadj' | exact hadj'.symm
    · exact hno2P3 (twoP3_of_six g hginj 3 0 5 1 2 4 (by decide)
        (hbg 3 0 (by decide) (by decide) (by decide)) (by simpa [g] using hadj)
        (hbg 1 2 (by decide) (by decide) (by decide)) (hbg 1 4 (by decide) (by decide) (by decide)))
    · exact hno2P3 (twoP3_of_six g hginj 4 1 5 0 2 3 (by decide)
        (hbg 4 1 (by decide) (by decide) (by decide)) (by simpa [g] using hadj)
        (hbg 0 2 (by decide) (by decide) (by decide)) (hbg 0 3 (by decide) (by decide) (by decide)))
  have hsurj : Function.Surjective f := fun v ↦
    closed_eq_univ_of_connected (S := Set.range f) hconn ⟨0, rfl⟩
      (fun _ ⟨k, hk⟩ w huw ↦ by by_contra hw; exact hno_ext k w hw (hk ▸ huw)) v
  exact ⟨(⟨Equiv.ofBijective f ⟨hfinj, hsurj⟩, fun {i j} ↦ hiff i j⟩ : bullGraph ≃g G).symm⟩

private lemma forbidden_free_of_card_le_five [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Nat.card V ≤ 5) (hnoC4 : ¬ (SimpleGraph.cycleGraph 4 ⊑ G)) :
    G.Connected ∧ ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧
      ¬ (threeSunletGraph ⊑ G) := by
  refine ⟨hconn, fun ⟨f⟩ ↦ ?_, hnoC4, fun ⟨f⟩ ↦ ?_⟩
  · have hle := Nat.card_le_card_of_injective f f.injective
    have hc6 : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    omega
  · have hle := Nat.card_le_card_of_injective f f.injective; rw [Nat.card_fin] at hle; omega

/-- Lemma `lem:graphs`: a finite graph is connected and avoids $2P_3$, $C_4$, and the 3-sunlet as
subgraphs if and only if it is $P_1$, $P_2$, $C_5$, the bull, or a pseudo-star. -/
theorem lem_graphs [Finite V] (G : SimpleGraph V) :
    (G.Connected ∧ ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧
      ¬ (threeSunletGraph ⊑ G)) ↔ (IsP1OrP2Graph G ∨ IsSLComponentGraph G) := by
  constructor
  · rintro ⟨hconn, hno2P3, hnoC4, hnoSun⟩
    by_cases hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 2
    · rcases connected_iso_path_or_cycle_of_deg_le_two hconn hdeg with
        ⟨n, hn1, ⟨e⟩⟩ | ⟨n, hn3, ⟨e⟩⟩
      · have hn5 : n ≤ 5 := by
          by_contra hlt
          exact hno2P3 ((SimpleGraph.isContained_congr_right e).mpr
            (twoP3Graph_isContained_pathGraph_of_six_le (by omega)))
        rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
          rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨e⟩)
        · exact Or.inl (Or.inr ⟨e⟩)
        · exact Or.inr (Or.inr (Or.inr (isPseudoStar_pathGraph_three.of_iso e.symm)))
        · exact Or.inr (Or.inr (Or.inr (isPseudoStar_pathGraph_four.of_iso e.symm)))
        · exact Or.inr (Or.inr (Or.inr (isPseudoStar_pathGraph_five.of_iso e.symm)))
      · have hn5 : n ≤ 5 := by
          by_contra hlt
          exact hno2P3 ((SimpleGraph.isContained_congr_right e).mpr
            ((twoP3Graph_isContained_pathGraph_of_six_le (by omega)).mono_right
              SimpleGraph.pathGraph_le_cycleGraph))
        rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (isPseudoStar_cycleGraph_three.of_iso e.symm)))
        · exact False.elim (hnoC4 e.symm.isContained)
        · exact Or.inr (Or.inl ⟨e⟩)
    · push Not at hdeg; obtain ⟨x, hxdeg⟩ := hdeg
      have hcard3 : 3 ≤ Nat.card V := by
        have hle := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet x))
        rw [Set.ncard_univ] at hle; omega
      by_cases hp3x : SimpleGraph.pathGraph 3 ⊑ G.induce {v : V | v ≠ x}
      · obtain ⟨⟨p₂, hp₂x⟩, ⟨p₁, hp₁x⟩, ⟨p₃, hp₃x⟩, hp₁₃_sub, hp₂₁, hp₂₃⟩ :=
          (pathGraph_three_isContained_iff _).mp hp3x
        have hp₁₃ : p₁ ≠ p₃ := fun h ↦ hp₁₃_sub (Subtype.ext h)
        change G.Adj p₂ p₁ at hp₂₁; change G.Adj p₂ p₃ at hp₂₃
        have hend : ¬ (G.Adj x p₁ ∧ G.Adj x p₃) := fun ⟨hx₁, hx₃⟩ ↦
          hnoC4 ((cycleGraph_four_isContained_iff G).mpr
            ⟨x, p₁, p₂, p₃, hp₂x.symm, hp₁₃, hx₁, hp₂₁.symm, hp₂₃, hx₃.symm⟩)
        let N : Set V := G.neighborSet x; let S : Set V := {p₁, p₂, p₃}
        have hxS : x ∉ S := by
          rintro (rfl | rfl | rfl) <;> first | exact hp₁x rfl | exact hp₂x rfl | exact hp₃x rfl
        have hNS_le : (N \ S).ncard ≤ 1 := by
          by_contra hgt
          obtain ⟨u, w, ⟨huN, huS⟩, ⟨hwN, hwS⟩, huw⟩ :=
            (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < (N \ S).ncard)
          refine hno2P3 (twoP3Graph_isContained_of_disjoint_p3 huw huN hwN hp₁₃ hp₂₁ hp₂₃ ?_)
          rw [Set.disjoint_left]; intro z hz₁ hz₂
          rcases (by simpa using hz₁ : z = u ∨ z = x ∨ z = w) with rfl | rfl | rfl
          · exact huS hz₂
          · exact hxS hz₂
          · exact hwS hz₂
        have hN_le : N.ncard ≤ (N ∩ S).ncard + (N \ S).ncard := by
          nth_rw 1 [← Set.inter_union_sdiff N S]; exact Set.ncard_union_le (N ∩ S) (N \ S)
        have hNI_ge : 2 ≤ (N ∩ S).ncard := by change 2 < N.ncard at hxdeg; omega
        have hbull_case {e₁ e₂ : V} (he₁₂ : e₁ ≠ e₂) (hp₂e₁ : G.Adj p₂ e₁) (hp₂e₂ : G.Adj p₂ e₂)
            (hSeq : S = {e₁, p₂, e₂}) (he₂N : e₂ ∉ N) : Nonempty (G ≃g bullGraph) := by
          have hsub : N ∩ S ⊆ {e₁, p₂} := fun v ⟨hvN, hvS⟩ ↦ by
            rw [hSeq] at hvS; rcases hvS with rfl | rfl | rfl
            · exact Set.mem_insert v {p₂}
            · exact Set.mem_insert_of_mem e₁ (Set.mem_singleton v)
            · exact False.elim (he₂N hvN)
          have hle2 : ({e₁, p₂} : Set V).ncard ≤ 2 := by
            have := Set.ncard_insert_le e₁ {p₂}; rw [Set.ncard_singleton] at this; omega
          have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
          have hNI_le : (N ∩ S).ncard ≤ 2 := heq ▸ hle2
          have hxp₂ : G.Adj x p₂ :=
            (heq.symm ▸ Set.mem_insert_of_mem e₁ (Set.mem_singleton p₂)).1
          have hxe₁ : G.Adj x e₁ := (heq.symm ▸ Set.mem_insert e₁ {p₂}).1
          obtain ⟨t, htN, htS⟩ := Set.nonempty_of_ncard_ne_zero
            (by change 2 < N.ncard at hxdeg; omega : (N \ S).ncard ≠ 0)
          rw [hSeq] at htS hxS; let L : List V := [x, p₂, e₁, t, e₂]
          have hL : L.Nodup := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htS hxS
            simp [L, hxS.1, hxS.2.1, hxS.2.2, htS.2.2, Ne.symm htS.1, Ne.symm htS.2.1,
              G.ne_of_adj htN, G.ne_of_adj hp₂e₁, G.ne_of_adj hp₂e₂, he₁₂]
          let f : Fin 5 → V := fun i ↦ L[i.val]
          have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (hL.getElem_inj_iff.mp h)
          refine iso_bullGraph_of_bull_copy_in_forbidden_free hconn hno2P3 hnoC4 hnoSun f hfinj ?_
          intro a b hab
          rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          all_goals first
            | exact hxp₂ | exact hxp₂.symm | exact hp₂e₁ | exact hp₂e₁.symm
            | exact hxe₁ | exact hxe₁.symm | exact htN | exact htN.symm
            | exact hp₂e₂ | exact hp₂e₂.symm
        by_cases hxp₃ : p₃ ∈ N
        · have hSeq : S = {p₃, p₂, p₁} := by ext v; simp [S, or_comm, or_left_comm]
          exact Or.inr (Or.inr (Or.inl
            (hbull_case hp₁₃.symm hp₂₃ hp₂₁ hSeq (fun h ↦ hend ⟨h, hxp₃⟩))))
        · exact Or.inr (Or.inr (Or.inl (hbull_case hp₁₃ hp₂₁ hp₂₃ rfl hxp₃)))
      · exact Or.inr (Or.inr (Or.inr
          ((isPseudoStar_iff_induce G).mpr ⟨hconn, inferInstance, hcard3, x, hp3x⟩)))
  · have htrans {U : Type} {H : SimpleGraph U} [Finite U] (e : G ≃g H)
        (h : H.Connected ∧ ¬ (twoP3Graph ⊑ H) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ H) ∧
          ¬ (threeSunletGraph ⊑ H)) :
        G.Connected ∧ ¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧
          ¬ (threeSunletGraph ⊑ G) :=
      ⟨e.connected_iff.mpr h.1, mt (SimpleGraph.isContained_congr_right e).mp h.2.1,
        mt (SimpleGraph.isContained_congr_right e).mp h.2.2.1,
        mt (SimpleGraph.isContained_congr_right e).mp h.2.2.2⟩
    rintro ((h1 | h2) | (h5 | hbull | hps))
    · obtain ⟨e⟩ := h1; refine htrans e (forbidden_free_of_card_le_five
        (G := SimpleGraph.pathGraph 1) (SimpleGraph.connected_pathGraph_add_one 0) (by simp)
        fun ⟨f⟩ ↦ by have := Nat.card_le_card_of_injective f f.injective; simp at this)
    · obtain ⟨e⟩ := h2; refine htrans e (forbidden_free_of_card_le_five
        (G := SimpleGraph.pathGraph 2) (SimpleGraph.connected_pathGraph_add_one 1) (by simp)
        fun ⟨f⟩ ↦ by have := Nat.card_le_card_of_injective f f.injective; simp at this)
    · obtain ⟨e⟩ := h5; refine htrans e (forbidden_free_of_card_le_five
        (G := SimpleGraph.cycleGraph 5) SimpleGraph.connected_cycleGraph_add_one (by simp) ?_)
      rw [cycleGraph_four_isContained_iff]; decide
    · obtain ⟨e⟩ := hbull; refine htrans e (forbidden_free_of_card_le_five (G := bullGraph)
        bullGraph_connected (by simp) ?_); rw [cycleGraph_four_isContained_iff]; decide
    · exact ⟨hps.1, not_forbidden_of_isPseudoStar hps⟩

private lemma twoP3Graph_isContained_iff_components (G : SimpleGraph V) :
    twoP3Graph ⊑ G ↔
      (∃ C : G.ConnectedComponent, twoP3Graph ⊑ C.toSimpleGraph) ∨
        ∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ ∧
          SimpleGraph.pathGraph 3 ⊑ C₁.toSimpleGraph ∧
          SimpleGraph.pathGraph 3 ⊑ C₂.toSimpleGraph := by
  have hc3 : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  refine ⟨fun ⟨f⟩ ↦ ?_, ?_⟩
  · let f₁ := f.comp (SimpleGraph.Embedding.sumInl (G := SimpleGraph.pathGraph 3)).toCopy
    let f₂ := f.comp (SimpleGraph.Embedding.sumInr (H := SimpleGraph.pathGraph 3)).toCopy
    let C₁ := G.connectedComponentMk (f₁ 0); let C₂ := G.connectedComponentMk (f₂ 0)
    have hm₁ (i : Fin 3) : f₁ i ∈ C₁.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ _).mpr
      (SimpleGraph.ConnectedComponent.sound ((hc3.preconnected i 0).map f₁.toHom))
    have hm₂ (i : Fin 3) : f₂ i ∈ C₂.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ _).mpr
      (SimpleGraph.ConnectedComponent.sound ((hc3.preconnected i 0).map f₂.toHom))
    by_cases hC : C₁ = C₂
    · refine Or.inl ⟨C₁, ⟨⟨⟨fun w ↦ ⟨f w, ?_⟩, fun h ↦ f.toHom.map_rel h⟩,
        fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩⟩⟩
      cases w with | inl i => exact hm₁ i | inr i => exact hC ▸ hm₂ i
    · exact Or.inr ⟨C₁, C₂, hC,
        ⟨⟨⟨fun i ↦ ⟨f₁ i, hm₁ i⟩, fun h ↦ f₁.toHom.map_rel h⟩,
          fun _ _ h ↦ f₁.injective (congrArg Subtype.val h)⟩⟩,
        ⟨⟨⟨fun i ↦ ⟨f₂ i, hm₂ i⟩, fun h ↦ f₂.toHom.map_rel h⟩,
          fun _ _ h ↦ f₂.injective (congrArg Subtype.val h)⟩⟩⟩
  · rintro (⟨C, hC⟩ | ⟨C₁, C₂, hne, ⟨g₁⟩, ⟨g₂⟩⟩)
    · exact hC.trans (toSimpleGraph_isContained C)
    · let c₁ : SimpleGraph.Copy _ G :=
        (⟨C₁.toSimpleGraph_hom, Subtype.val_injective⟩ : SimpleGraph.Copy _ G).comp g₁
      let c₂ : SimpleGraph.Copy _ G :=
        (⟨C₂.toSimpleGraph_hom, Subtype.val_injective⟩ : SimpleGraph.Copy _ G).comp g₂
      exact ⟨copyTwoP3OfDisjoint c₁ c₂ ((G.pairwise_disjoint_supp_connectedComponent hne).mono
        (by rintro _ ⟨i, rfl⟩; exact (g₁ i).2) (by rintro _ ⟨i, rfl⟩; exact (g₂ i).2))⟩

/-- Multi-component forbidden-subgraph characterization for Proposition `prop:graphs_E`: a finite
graph avoids $2P_3$, $C_4$, and the 3-sunlet as subgraphs iff every connected component is
`IsP1OrP2Graph` or `IsSLComponentGraph`, with at most one `IsSLComponentGraph` component. -/
theorem not_forbidden_rank2_isContained_iff_components [Finite V] (G : SimpleGraph V) :
    (¬ (twoP3Graph ⊑ G) ∧ ¬ (SimpleGraph.cycleGraph 4 ⊑ G) ∧ ¬ (threeSunletGraph ⊑ G)) ↔
      (∀ C : G.ConnectedComponent,
        IsP1OrP2Graph C.toSimpleGraph ∨ IsSLComponentGraph C.toSimpleGraph) ∧
      {C : G.ConnectedComponent | IsSLComponentGraph C.toSimpleGraph}.Subsingleton := by
  rw [twoP3Graph_isContained_iff_components,
    isContained_iff_exists_component SimpleGraph.connected_cycleGraph_add_one,
    isContained_iff_exists_component threeSunletGraph_connected]
  refine ⟨fun ⟨h2P3, hC4, hSun⟩ ↦ ⟨fun C ↦ (lem_graphs C.toSimpleGraph).mp
    ⟨C.connected_toSimpleGraph, fun h ↦ h2P3 (Or.inl ⟨C, h⟩), fun h ↦ hC4 ⟨C, h⟩,
      fun h ↦ hSun ⟨C, h⟩⟩, fun C₁ h₁ C₂ h₂ ↦ ?_⟩, fun ⟨hcomp, hsub⟩ ↦ ?_⟩
  · by_contra hne
    exact h2P3 (Or.inr ⟨C₁, C₂, hne, pathGraph_three_isContained_of_isSLComponentGraph h₁,
      pathGraph_three_isContained_of_isSLComponentGraph h₂⟩)
  · have hforb (C : G.ConnectedComponent) := ((lem_graphs C.toSimpleGraph).mpr (hcomp C)).2
    refine ⟨?_, fun ⟨C, h⟩ ↦ (hforb C).2.1 h, fun ⟨C, h⟩ ↦ (hforb C).2.2 h⟩
    rintro (⟨C, h⟩ | ⟨C₁, C₂, hne, hp₁, hp₂⟩)
    · exact (hforb C).1 h
    · have hsl {C : G.ConnectedComponent} (hp : SimpleGraph.pathGraph 3 ⊑ C.toSimpleGraph) :
          IsSLComponentGraph C.toSimpleGraph :=
        (hcomp C).resolve_left fun hp12 ↦ by
          obtain ⟨f⟩ := hp; have hle := Nat.card_le_card_of_injective f f.injective
          rw [Nat.card_fin] at hle
          rcases (isP1OrP2Graph_iff_card C.connected_toSimpleGraph).mp hp12 with h1 | h2 <;> omega
      exact hne (hsub (hsl hp₁) (hsl hp₂))

end StructuralClassification

end Papers.arxiv_2503_21672
