module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.WeaklyBipartitive
public import Papers.arxiv_2512_02617.ModularDecomp
import Mathlib.Tactic

/-!
# MSO-Transduction for Split Decompositions of Directed and Undirected Graphs

This module formalizes Item 3 of Corollary `cor:graphDecompositions` (`main.tex:224-232`):
a counting-free `MSO`-transduction `splitDecompTransduction` (`τ₃`) mapping any finite nonempty
directed (or undirected) graph `G` to a split decomposition `(T, F)` of `G`, together with:

- Cunningham's weakly-bipartitive split system `Digraph.splitSystem` for strongly connected
  directed graphs (and connected undirected graphs),
- the laminar strong-split tree `Digraph.splitLaminar` for arbitrary finite nonempty digraphs, and
- exact reconstruction `Digraph.edge_iff_of_splitDecomp` of `G.edge` from `(T, F)`.

## Main definitions

- `Digraph.IsSplit`, `Digraph.IsStrongSplit`, `Digraph.IsStronglyConnected`: Cunningham splits,
  strong splits, and strong connectivity of directed graphs.
- `Digraph.splitSystem`: the weakly-bipartitive system of splits of a strongly connected digraph
  (and connected undirected graph).
- `Digraph.splitLaminar`: the laminar system of strong splits avoiding a chosen root `r`.
- `SplitDecompRelSym`, `splitDecompVocab`, `Digraph.splitBagEdge`, `Digraph.splitDecompStruct`:
  split decomposition `(T, F)` as a `{desc, bagEdge}`-structure.
- `Digraph.SplitUpAccessible`, `Digraph.SplitDownAccessible`: directed accessibility along the
  tree path in `(T, F)`.
- `splitDecompTransduction`: counting-free `MSO`-transduction `τ₃` from `{E}` to
  `{desc, bagEdge}`.

## Main results

- `Digraph.isSplit_iff_biclique`: equivalence between the 4-vertex condition and biclique
  factorization of crossing arcs.
- `Digraph.splitLaminar_eq_strongLaminar_of_stronglyConnected`: agreement with the strong laminar
  tree of `Digraph.splitSystem.rootedWeaklyPartitive r`.
- `Digraph.edge_iff_of_splitDecomp`: exact reconstruction of `G.edge` from `(T, F)`.
- `cor_graphDecompositions_split`, `cor_graphDecompositions_split_simple`: Item 3 of
  Corollary `cor:graphDecompositions` (`main.tex:232`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Cunningham Splits and Weakly-Bipartitive Split Systems -/

namespace Digraph

/-- A subset `A : Set V` defines a *directed split* `(A, Aᶜ)` of `G` (Cunningham 1982) if `A` is
proper and nonempty, the forward arcs `A → Aᶜ` form a biclique, and the backward arcs `Aᶜ → A`
form a biclique. -/
def IsSplit {V : Type u} (G : Digraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ A ≠ Set.univ ∧
  (∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∉ A → v₂ ∉ A →
    G.edge u₁ v₁ → G.edge u₂ v₂ → G.edge u₁ v₂) ∧
  (∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∉ A → v₂ ∉ A →
    G.edge v₁ u₁ → G.edge v₂ u₂ → G.edge v₂ u₁)

theorem isSplit_iff {V : Type u} (G : Digraph V) (A : Set V) :
    G.IsSplit A ↔
      A.Nonempty ∧ A ≠ Set.univ ∧
      (∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∉ A → v₂ ∉ A →
        G.edge u₁ v₁ → G.edge u₂ v₂ → G.edge u₁ v₂) ∧
      (∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∉ A → v₂ ∉ A →
        G.edge v₁ u₁ → G.edge v₂ u₂ → G.edge v₂ u₁) := Iff.rfl

/-- Exact biclique-factorization equivalence for directed splits. -/
theorem isSplit_iff_biclique {V : Type u} (G : Digraph V) (A : Set V) :
    G.IsSplit A ↔
      A.Nonempty ∧ A ≠ Set.univ ∧
      (∃ A_out B_in : Set V, ∀ u ∈ A, ∀ v ∉ A, G.edge u v ↔ u ∈ A_out ∧ v ∈ B_in) ∧
      (∃ B_out A_in : Set V, ∀ u ∈ A, ∀ v ∉ A, G.edge v u ↔ v ∈ B_out ∧ u ∈ A_in) := by
  constructor
  · rintro ⟨hne, hneU, hfwd, hbwd⟩
    refine ⟨hne, hneU,
      ⟨{u | ∃ v ∉ A, G.edge u v}, {v | ∃ u ∈ A, G.edge u v}, fun u hu v hv ↦
        ⟨fun h ↦ ⟨⟨v, hv, h⟩, ⟨u, hu, h⟩⟩,
          fun ⟨⟨v₁, hv₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩ ↦ hfwd hu hu₂ hv₁ hv h1 h2⟩⟩,
      ⟨{v | ∃ u ∈ A, G.edge v u}, {u | ∃ v ∉ A, G.edge v u}, fun u hu v hv ↦
        ⟨fun h ↦ ⟨⟨u, hu, h⟩, ⟨v, hv, h⟩⟩,
          fun ⟨⟨u₂, hu₂, h2⟩, ⟨v₁, hv₁, h1⟩⟩ ↦ hbwd hu hu₂ hv₁ hv h1 h2⟩⟩⟩
  · rintro ⟨hne, hneU, ⟨A_out, B_in, hfwd⟩, ⟨B_out, A_in, hbwd⟩⟩
    exact ⟨hne, hneU,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦
        (hfwd u₁ hu₁ v₂ hv₂).2 ⟨((hfwd u₁ hu₁ v₁ hv₁).1 h1).1, ((hfwd u₂ hu₂ v₂ hv₂).1 h2).2⟩,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦
        (hbwd u₁ hu₁ v₂ hv₂).2 ⟨((hbwd u₂ hu₂ v₂ hv₂).1 h2).1, ((hbwd u₁ hu₁ v₁ hv₁).1 h1).2⟩⟩

theorem isSplit_compl {V : Type u} (G : Digraph V) (A : Set V) :
    G.IsSplit Aᶜ ↔ G.IsSplit A := by
  have hAux : ∀ {S : Set V}, G.IsSplit S → G.IsSplit Sᶜ := fun {S} ⟨hne, hneU, hfwd, hbwd⟩ ↦ by
    refine ⟨?_, ?_, fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ ?_,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ ?_⟩
    · by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h; exact hneU h
    · intro h; rcases hne with ⟨x, hx⟩
      have : x ∈ Sᶜ := h ▸ Set.mem_univ x; exact this hx
    · exact hbwd (not_not.1 hv₂) (not_not.1 hv₁) hu₂ hu₁ h2 h1
    · exact hfwd (not_not.1 hv₂) (not_not.1 hv₁) hu₂ hu₁ h2 h1
  exact ⟨fun h ↦ compl_compl A ▸ hAux h, hAux⟩

theorem isSplit_singleton {V : Type u} [Fintype V] (G : Digraph V) (hcard : 2 ≤ Fintype.card V)
    (u : V) : G.IsSplit ({u} : Set V) := by
  refine ⟨Set.singleton_nonempty u, ?_, fun u₁ u₂ hu₁ hu₂ _ _ _ _ _ h2 ↦ ?_,
    fun u₁ u₂ hu₁ hu₂ _ _ _ _ _ h2 ↦ ?_⟩
  · intro hU
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨v, hvu⟩ := exists_ne u
    exact hvu (Set.mem_singleton_iff.1 (hU ▸ Set.mem_univ v))
  · rw [Set.mem_singleton_iff.1 hu₁, ← Set.mem_singleton_iff.1 hu₂]; exact h2
  · rw [Set.mem_singleton_iff.1 hu₁, ← Set.mem_singleton_iff.1 hu₂]; exact h2

/-- A directed graph `G` is *strongly connected* if every vertex can reach every other vertex
along a directed walk (`Relation.ReflTransGen G.edge`). -/
def IsStronglyConnected {V : Type u} (G : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.edge u v

theorem isStronglyConnected_iff {V : Type u} (G : Digraph V) :
    G.IsStronglyConnected ↔ ∀ u v : V, Relation.ReflTransGen G.edge u v := Iff.rfl

/-- Every directed walk starting outside `S` and ending in `S` contains an arc entering `S`. -/
private theorem exists_arc_entering {V : Type u} {G : Digraph V} {S : Set V}
    {a b : V} (hwalk : Relation.ReflTransGen G.edge a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ z w : V, z ∉ S ∧ w ∈ S ∧ G.edge z w := by
  induction hwalk with
  | refl => exact (ha hb).elim
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ S
    · exact ih hc
    · exact ⟨c, d, hc, hb, hcd⟩

/-- Every directed walk starting in `S` and ending outside `S` contains an arc leaving `S`. -/
private theorem exists_arc_leaving {V : Type u} {G : Digraph V} {S : Set V}
    {a b : V} (hwalk : Relation.ReflTransGen G.edge a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ w z : V, w ∈ S ∧ z ∉ S ∧ G.edge w z := by
  induction hwalk with
  | refl => exact (hb ha).elim
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ S
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

/-- Crossing splits of a strongly connected digraph are closed under intersection. -/
theorem IsSplit.inter_of_crosses_of_stronglyConnected {V : Type u} [DecidableEq V]
    {G : Digraph V} (hconn : G.IsStronglyConnected) {A B : Finset V}
    (hA : G.IsSplit (A : Set V)) (hB : G.IsSplit (B : Set V)) (hcr : Finset.Crosses A B) :
    G.IsSplit ((A ∩ B : Finset V) : Set V) := by
  rcases (Finset.crosses_def.1 hcr) with ⟨⟨q11, hq11A, hq11B⟩, _, _, ⟨q00, hq00A, hq00B⟩⟩
  let Q00 : Set V := {x | x ∉ A ∧ x ∉ B}
  have hq00_mem : q00 ∈ Q00 := ⟨hq00A, hq00B⟩
  have hq11_not : q11 ∉ Q00 := fun h ↦ h.1 hq11A
  obtain ⟨z_in, w_in, hz_in, hw_in, h_in⟩ :=
    exists_arc_entering (hconn q11 q00) hq11_not hq00_mem
  obtain ⟨w_out, z_out, hw_out, hz_out, h_out⟩ :=
    exists_arc_leaving (hconn q00 q11) hq00_mem hq11_not
  refine ⟨⟨q11, Finset.mem_inter.2 ⟨hq11A, hq11B⟩⟩, ?_, ?_, ?_⟩
  · intro hU
    have : q00 ∈ ((A ∩ B : Finset V) : Set V) := hU ▸ Set.mem_univ q00
    exact hq00A (Finset.mem_inter.1 (Finset.mem_coe.1 this)).1
  · intro u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₁) with ⟨hu₁A, hu₁B⟩
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₂) with ⟨hu₂A, hu₂B⟩
    by_cases hv₁A : v₁ ∈ A
    · have hv₁B : v₁ ∉ B := fun h ↦ hv₁ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hv₁A, h⟩))
      by_cases hv₂B : v₂ ∈ B
      · have hv₂A : v₂ ∉ A := fun h ↦ hv₂ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨h, hv₂B⟩))
        -- Critical case: `v₁ ∈ A \ B`, `v₂ ∈ B \ A`. Bridge via `z_in → w_in` into `Q00`.
        have hu₂w : G.edge u₂ w_in := by
          by_cases hzA : z_in ∈ A
          · exact hA.2.2.1 hu₂A hzA hv₂A hw_in.1 h2 h_in
          · have hzB : z_in ∈ B := by
              by_contra hzB; exact hz_in ⟨hzA, hzB⟩
            have hu₁w : G.edge u₁ w_in := hB.2.2.1 hu₁B hzB hv₁B hw_in.2 h1 h_in
            exact hA.2.2.1 hu₂A hu₁A hv₂A hw_in.1 h2 hu₁w
        have hu₁w : G.edge u₁ w_in := by
          by_cases hzB : z_in ∈ B
          · exact hB.2.2.1 hu₁B hzB hv₁B hw_in.2 h1 h_in
          · exact hB.2.2.1 hu₁B hu₂B hv₁B hw_in.2 h1 hu₂w
        exact hA.2.2.1 hu₁A hu₂A hw_in.1 hv₂A hu₁w h2
      · exact hB.2.2.1 hu₁B hu₂B hv₁B hv₂B h1 h2
    · by_cases hv₂A : v₂ ∈ A
      · have hv₂B : v₂ ∉ B := fun h ↦ hv₂ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hv₂A, h⟩))
        -- Symmetric critical case: `v₁ ∈ B \ A` (or `Q00`), `v₂ ∈ A \ B`.
        have hu₁w : G.edge u₁ w_in := by
          by_cases hzA : z_in ∈ A
          · exact hA.2.2.1 hu₁A hzA hv₁A hw_in.1 h1 h_in
          · have hzB : z_in ∈ B := by
              by_contra hzB; exact hz_in ⟨hzA, hzB⟩
            have hu₂w : G.edge u₂ w_in := hB.2.2.1 hu₂B hzB hv₂B hw_in.2 h2 h_in
            exact hA.2.2.1 hu₁A hu₂A hv₁A hw_in.1 h1 hu₂w
        exact hB.2.2.1 hu₁B hu₂B hw_in.2 hv₂B hu₁w h2
      · exact hA.2.2.1 hu₁A hu₂A hv₁A hv₂A h1 h2
  · intro u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₁) with ⟨hu₁A, hu₁B⟩
    rcases Finset.mem_inter.1 (Finset.mem_coe.1 hu₂) with ⟨hu₂A, hu₂B⟩
    by_cases hv₁A : v₁ ∈ A
    · have hv₁B : v₁ ∉ B := fun h ↦ hv₁ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hv₁A, h⟩))
      by_cases hv₂B : v₂ ∈ B
      · have hv₂A : v₂ ∉ A := fun h ↦ hv₂ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨h, hv₂B⟩))
        have hw_u₁ : G.edge w_out u₁ := by
          by_cases hzB : z_out ∈ B
          · exact hB.2.2.2 hu₁B hzB hv₁B hw_out.2 h1 h_out
          · have hzA : z_out ∈ A := by
              by_contra hzA; exact hz_out ⟨hzA, hzB⟩
            have hw_u₂ : G.edge w_out u₂ := hA.2.2.2 hu₂A hzA hv₂A hw_out.1 h2 h_out
            exact hB.2.2.2 hu₁B hu₂B hv₁B hw_out.2 h1 hw_u₂
        exact hA.2.2.2 hu₁A hu₂A hw_out.1 hv₂A hw_u₁ h2
      · exact hB.2.2.2 hu₁B hu₂B hv₁B hv₂B h1 h2
    · by_cases hv₂A : v₂ ∈ A
      · have hv₂B : v₂ ∉ B := fun h ↦ hv₂ (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hv₂A, h⟩))
        have hw_u₁ : G.edge w_out u₁ := by
          by_cases hzA : z_out ∈ A
          · exact hA.2.2.2 hu₁A hzA hv₁A hw_out.1 h1 h_out
          · have hzB : z_out ∈ B := by
              by_contra hzB; exact hz_out ⟨hzA, hzB⟩
            have hw_u₂ : G.edge w_out u₂ := hB.2.2.2 hu₂B hzB hv₂B hw_out.2 h2 h_out
            exact hA.2.2.2 hu₁A hu₂A hv₁A hw_out.1 h1 hw_u₂
        exact hB.2.2.2 hu₁B hu₂B hw_out.2 hv₂B hw_u₁ h2
      · exact hA.2.2.2 hu₁A hu₂A hv₁A hv₂A h1 h2

/-- The weakly-bipartitive system of all Cunningham splits of a strongly connected finite directed
graph on at least 2 vertices. -/
noncomputable def splitSystem {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    (hcard : 2 ≤ Fintype.card V) (hconn : G.IsStronglyConnected) :
    WeaklyBipartitiveSystem V where
  sides := by
    classical
    exact Finset.univ.filter fun F : Finset V ↦ G.IsSplit (F : Set V)
  nontrivial_card := hcard
  nonempty_of_mem {F} hF := by
    classical
    exact Finset.coe_nonempty.1 (Finset.mem_filter.1 hF).2.1
  ne_univ_of_mem {F} hF hU := by
    classical
    exact (Finset.mem_filter.1 hF).2.2.1 (by rw [hU, Finset.coe_univ])
  compl_mem {F} hF := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_compl]
    exact (G.isSplit_compl (F : Set V)).2 (Finset.mem_filter.1 hF).2
  singleton_mem u := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_singleton]
    exact G.isSplit_singleton hcard u
  inter_mem {A B} hA hB hcr := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      IsSplit.inter_of_crosses_of_stronglyConnected hconn
        (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hB).2 hcr⟩

theorem mem_splitSystem_iff {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    (hcard : 2 ≤ Fintype.card V) (hconn : G.IsStronglyConnected) (F : Finset V) :
    F ∈ (G.splitSystem hcard hconn).sides ↔ G.IsSplit (F : Set V) := by
  classical
  simp [splitSystem]

/-- A finite subset `F : Finset V` is a *strong split* of `G` if `F` is a split of `G` and crosses
no other split of `G`. -/
def IsStrongSplit {V : Type u} (G : Digraph V) (F : Finset V) : Prop :=
  G.IsSplit (F : Set V) ∧ ∀ H : Finset V, G.IsSplit (H : Set V) → ¬ Finset.Crosses F H

theorem isStrongSplit_iff {V : Type u} (G : Digraph V)
    (F : Finset V) :
    G.IsStrongSplit F ↔
      G.IsSplit (F : Set V) ∧ ∀ H : Finset V, G.IsSplit (H : Set V) → ¬ Finset.Crosses F H :=
  Iff.rfl

/-- For **any** finite nonempty directed graph `G` and root `r : V`, the strong splits avoiding
`r` together with `univ` and `{r}` form a laminar set system `G.splitLaminar r`. -/
noncomputable def splitLaminar {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (r : V) : LaminarSystem V where
  family := by
    classical
    exact Finset.univ.filter fun F : Finset V ↦
      F = Finset.univ ∨ F = {r} ∨ (r ∉ F ∧ G.IsStrongSplit F)
  univ_mem := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
  nonempty_of_mem F hF := by
    classical
    rcases (Finset.mem_filter.1 hF).2 with rfl | rfl | ⟨_, hS⟩
    · exact Finset.univ_nonempty
    · exact Finset.singleton_nonempty r
    · exact Finset.coe_nonempty.1 hS.1.1
  singleton_mem u := by
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hur : u = r
    · subst hur; exact Or.inr (Or.inl rfl)
    · have hcard : 2 ≤ Fintype.card V :=
        Fintype.one_lt_card_iff.2 ⟨u, r, hur⟩
      refine Or.inr (Or.inr ⟨by simp [Ne.symm hur], ?_, fun H _ hcr ↦ ?_⟩)
      · rw [Finset.coe_singleton]; exact G.isSplit_singleton hcard u
      · rcases Finset.crosses_def.1 hcr with ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩, _, _⟩
        rw [Finset.mem_singleton.1 hx1] at hx2
        rw [Finset.mem_singleton.1 hy1] at hy2
        exact hy2 hx2
  laminar F₁ hF₁ F₂ hF₂ := by
    classical
    rcases (Finset.mem_filter.1 hF₁).2 with rfl | rfl | ⟨hr₁, hS₁⟩
    · exact Finset.NestedOrDisjoint.of_superset (Finset.subset_univ F₂)
    · by_cases hr : r ∈ F₂
      · exact Finset.NestedOrDisjoint.of_subset (Finset.singleton_subset_iff.2 hr)
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_left.2 hr)
    · rcases (Finset.mem_filter.1 hF₂).2 with rfl | rfl | ⟨hr₂, hS₂⟩
      · exact Finset.NestedOrDisjoint.of_subset (Finset.subset_univ F₁)
      · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_singleton_right.2 hr₁)
      · exact (Finset.not_crosses_iff_nestedOrDisjoint hr₁ hr₂).1 (hS₁.2 F₂ hS₂.1)

theorem mem_splitLaminar_iff {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (r : V) (F : Finset V) :
    F ∈ (G.splitLaminar r).family ↔
      F = Finset.univ ∨ F = {r} ∨ (r ∉ F ∧ G.IsStrongSplit F) := by
  classical
  simp [splitLaminar]

/-- Every non-root node of `G.splitLaminar r` is a Cunningham split of `G`. -/
theorem isSplit_of_ne_root {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (r : V) {N : (G.splitLaminar r).Node}
    (hne : N ≠ (G.splitLaminar r).laminarTree.root) : G.IsSplit (N.1 : Set V) := by
  have hneU : N.1 ≠ Finset.univ := fun h ↦ hne (Subtype.ext h)
  rcases (G.mem_splitLaminar_iff r N.1).1 N.2 with hU | hR | ⟨_, hS⟩
  · exact (hneU hU).elim
  · have hcard : 2 ≤ Fintype.card V := by
      have hlt : ({r} : Finset V).card < (Finset.univ : Finset V).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 (hR ▸ hneU))
      have hlt' : 1 < Fintype.card V := by simpa using hlt
      omega
    rw [hR, Finset.coe_singleton]; exact G.isSplit_singleton hcard r
  · exact hS.1

/-- On any strongly connected digraph (`2 ≤ |V|`), `G.splitLaminar r` agrees identically with the
strong laminar tree of `(G.splitSystem hcard hconn).rootedWeaklyPartitive r`. -/
theorem splitLaminar_eq_strongLaminar_of_stronglyConnected {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hcard : 2 ≤ Fintype.card V) (hconn : G.IsStronglyConnected) (r : V) :
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    (G.splitLaminar r).family =
      ((G.splitSystem hcard hconn).rootedWeaklyPartitive r).strongLaminar.family := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let B := G.splitSystem hcard hconn
  let S := B.rootedWeaklyPartitive r
  ext F
  rw [G.mem_splitLaminar_iff r F, S.mem_strongLaminar_iff, S.isStrong_iff,
    B.mem_rootedWeaklyPartitive_iff r F]
  constructor
  · rintro (rfl | rfl | ⟨hrF, hFsp, hFnc⟩)
    · exact ⟨Or.inl rfl, fun H _ ↦ not_overlaps_univ_left H⟩
    · exact ⟨Or.inr (Or.inl rfl), fun H _ ↦ not_overlaps_singleton_left r H⟩
    · refine ⟨Or.inr (Or.inr ⟨(G.mem_splitSystem_iff hcard hconn F).2 hFsp, hrF⟩),
        fun H hH hov ↦ ?_⟩
      rcases (B.mem_rootedWeaklyPartitive_iff r H).1 hH with rfl | rfl | ⟨hHside, hrH⟩
      · exact not_overlaps_univ_left F hov.symm
      · exact not_overlaps_singleton_left r F hov.symm
      · refine hFnc H ((G.mem_splitSystem_iff hcard hconn H).1 hHside) ?_
        rw [Finset.crosses_def]
        rcases overlaps_iff.1 hov with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
        exact ⟨⟨a, (Finset.mem_inter.1 ha).1, (Finset.mem_inter.1 ha).2⟩,
          ⟨b, (Finset.mem_sdiff.1 hb).1, (Finset.mem_sdiff.1 hb).2⟩,
          ⟨c, (Finset.mem_sdiff.1 hc).1, (Finset.mem_sdiff.1 hc).2⟩, ⟨r, hrF, hrH⟩⟩
  · rintro ⟨rfl | rfl | ⟨hFside, hrF⟩, hnov⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨hrF, (G.mem_splitSystem_iff hcard hconn F).1 hFside,
        fun H hHsp hcr ↦ ?_⟩)
      have hHside : H ∈ B.sides := (G.mem_splitSystem_iff hcard hconn H).2 hHsp
      let H' := Finset.sideAvoiding r H
      have hH'mem : H' ∈ S.family := (B.mem_sides_iff_sideAvoiding r H).1 hHside
      have hcr' : Finset.Crosses F H' := by
        by_cases hrH : r ∈ H
        · simp only [H', Finset.sideAvoiding_of_mem hrH]
          exact Finset.crosses_compl_right.2 hcr
        · simp only [H', Finset.sideAvoiding_of_notMem hrH]; exact hcr
      rcases Finset.crosses_def.1 hcr' with ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩, ⟨c, hc1, hc2⟩, _⟩
      exact hnov H' hH'mem (overlaps_iff.2 ⟨⟨a, Finset.mem_inter.2 ⟨ha1, ha2⟩⟩,
        ⟨b, Finset.mem_sdiff.2 ⟨hb1, hb2⟩⟩, ⟨c, Finset.mem_sdiff.2 ⟨hc1, hc2⟩⟩⟩)

end Digraph

/-! ### Split Decomposition Structure `(T, F)` and Exact Graph Reconstruction -/

/-- Relation symbols for a split decomposition `(T, F)` (`main.tex:232`). -/
inductive SplitDecompRelSym : ℕ → Type
  /-- Tree descendant relation `desc(x, y)` of the split-decomposition tree `T`. -/
  | desc : SplitDecompRelSym 2
  /-- Directed bag-graph edge relation `bagEdge(x, y)` encoding all bag graphs `F`. -/
  | bagEdge : SplitDecompRelSym 2

/-- Extended relational vocabulary `{desc, bagEdge}` for split decompositions `(T, F)`. -/
@[expose] def splitDecompVocab : ExtVocab where
  Rel := SplitDecompRelSym
  SetPred := fun _ ↦ PEmpty

namespace Digraph

section SplitDecompStruct

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V) (r : V)

/-- Directed bag-graph edge relation `F` on nodes of the split-decomposition tree
`T = (G.splitLaminar r).laminarTree`:
- between distinct siblings `c₁, c₂`: `∃ u ∈ c₁, ∃ v ∈ c₂, G.edge u v`,
- upward along a tree-edge `c → p` (`p ≠ root`): `∃ u ∈ c, ∃ v ∉ p, G.edge u v`,
- downward along a tree-edge `p → c` (`p ≠ root`): `∃ u ∉ p, ∃ v ∈ c, G.edge u v`. -/
def splitBagEdge (x y : (G.splitLaminar r).Node) : Prop :=
  (x ≠ y ∧
    (∃ p : (G.splitLaminar r).Node,
      (G.splitLaminar r).laminarTree.IsChild x p ∧
      (G.splitLaminar r).laminarTree.IsChild y p) ∧
    (∃ u ∈ x.1, ∃ v ∈ y.1, G.edge u v)) ∨
  ((G.splitLaminar r).laminarTree.IsChild x y ∧
    y ≠ (G.splitLaminar r).laminarTree.root ∧
    (∃ u ∈ x.1, ∃ v ∉ y.1, G.edge u v)) ∨
  ((G.splitLaminar r).laminarTree.IsChild y x ∧
    x ≠ (G.splitLaminar r).laminarTree.root ∧
    (∃ u ∉ x.1, ∃ v ∈ y.1, G.edge u v))

/-- The split decomposition `(T, F)` of a finite nonempty directed graph `G` rooted at `r`,
modelled as a `{desc, bagEdge}`-structure (`main.tex:232`). -/
@[expose] noncomputable def splitDecompStruct : ExtStructure.{u} splitDecompVocab where
  Univ := (G.splitLaminar r).Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => (G.splitLaminar r).laminarTree.desc (xs 0) (xs 1)
    | .bagEdge, xs => G.splitBagEdge r (xs 0) (xs 1)
  setPredMap P := nomatch P

/-- Directed upward accessibility along parent edges in `(T, F)`. -/
def SplitUpAccessible (a b : (G.splitLaminar r).Node) : Prop :=
  Relation.ReflTransGen
    (fun x y ↦ (G.splitLaminar r).laminarTree.IsChild x y ∧ G.splitBagEdge r x y) a b

/-- Directed downward accessibility along child edges in `(T, F)`. -/
def SplitDownAccessible (a b : (G.splitLaminar r).Node) : Prop :=
  Relation.ReflTransGen
    (fun x y ↦ (G.splitLaminar r).laminarTree.IsChild y x ∧ G.splitBagEdge r x y) a b

/-- Helper: extract the upward witness from `splitBagEdge r x y` when `IsChild x y`. -/
private theorem splitBagEdge_of_isChild {x y : (G.splitLaminar r).Node}
    (hxy : (G.splitLaminar r).laminarTree.IsChild x y) (hbe : G.splitBagEdge r x y) :
    y ≠ (G.splitLaminar r).laminarTree.root ∧ ∃ u ∈ x.1, ∃ v ∉ y.1, G.edge u v := by
  let T := (G.splitLaminar r).laminarTree
  rcases hbe with ⟨_, ⟨p, hxp, hyp⟩, _⟩ | ⟨_, hyr, hex⟩ | ⟨hyx, _, _⟩
  · exfalso
    have hpy : p = y := T.isChild_unique_parent hxp hxy
    exact hyp.ne hpy.symm
  · exact ⟨hyr, hex⟩
  · exact (hxy.ne (T.desc_antisymm hxy.desc hyx.desc)).elim

/-- Helper: extract the downward witness from `splitBagEdge r x y` when `IsChild y x`. -/
private theorem splitBagEdge_of_isParent {x y : (G.splitLaminar r).Node}
    (hyx : (G.splitLaminar r).laminarTree.IsChild y x) (hbe : G.splitBagEdge r x y) :
    x ≠ (G.splitLaminar r).laminarTree.root ∧ ∃ u ∉ x.1, ∃ v ∈ y.1, G.edge u v := by
  let T := (G.splitLaminar r).laminarTree
  rcases hbe with ⟨_, ⟨p, hxp, hyp⟩, _⟩ | ⟨hxy, _, _⟩ | ⟨_, hxr, hex⟩
  · exfalso
    have hpx : p = x := T.isChild_unique_parent hyp hyx
    exact hxp.ne hpx.symm
  · exact (hyx.ne (T.desc_antisymm hyx.desc hxy.desc)).elim
  · exact ⟨hxr, hex⟩

/-- Helper: extract the sibling witness from `splitBagEdge r c₁ c₂` for distinct siblings. -/
private theorem splitBagEdge_of_siblings {c₁ c₂ p : (G.splitLaminar r).Node}
    (hc₁ : (G.splitLaminar r).laminarTree.IsChild c₁ p)
    (hc₂ : (G.splitLaminar r).laminarTree.IsChild c₂ p) (hne : c₁ ≠ c₂)
    (hbe : G.splitBagEdge r c₁ c₂) : ∃ u ∈ c₁.1, ∃ v ∈ c₂.1, G.edge u v := by
  let T := (G.splitLaminar r).laminarTree
  rcases hbe with ⟨_, _, hex⟩ | ⟨h12, _, _⟩ | ⟨h21, _, _⟩
  · exact hex
  · exact (hne (T.isChild_unique_parent hc₁ h12 |> fun hp ↦ (hc₂.ne hp.symm).elim)).elim
  · exact (hne (T.isChild_unique_parent hc₂ h21 |> fun hp ↦ (hc₁.ne hp.symm).elim)).elim

/-- **Exact graph reconstruction from a split decomposition `(T, F)`**: for any finite nonempty
directed graph `G`, any root `r : V`, and any distinct vertices `u ≠ v`, `G.edge u v` holds if and
only if the unique tree path in `T` from `leafEmb u` to `leafEmb v` is a directed path in `F`. -/
theorem edge_iff_of_splitDecomp {u v : V} (huv : u ≠ v) :
    G.edge u v ↔
      ∃ c₁ c₂ : (G.splitLaminar r).Node,
        c₁ ≠ c₂ ∧
        (∃ p : (G.splitLaminar r).Node,
          (G.splitLaminar r).laminarTree.IsChild c₁ p ∧
          (G.splitLaminar r).laminarTree.IsChild c₂ p) ∧
        G.SplitUpAccessible r ((G.splitLaminar r).leafEmb u) c₁ ∧
        G.splitBagEdge r c₁ c₂ ∧
        G.SplitDownAccessible r c₂ ((G.splitLaminar r).leafEmb v) := by
  classical
  let L := G.splitLaminar r
  let T := L.laminarTree
  constructor
  · intro huv_e
    -- Find LCA `p` and distinct children `c₁, c₂` containing `u, v`.
    let C : Finset L.Node := Finset.univ.filter fun N : L.Node ↦ u ∈ N.1 ∧ v ∈ N.1
    have hCne : C.Nonempty := ⟨T.root, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_univ u, Finset.mem_univ v⟩⟩
    obtain ⟨p, hpC, hpMin⟩ := Finset.exists_min_image C (fun N : L.Node ↦ N.1.card) hCne
    have hpuv := (Finset.mem_filter.1 hpC).2
    have hpInner : T.IsInner p :=
      T.isInner_iff_exists_properDesc.2 ⟨L.leafEmb u, T.properDesc_iff.2
        ⟨(L.desc_leafEmb_iff u p).2 hpuv.1, fun h ↦ by
          have hp_eq : p.1 = {u} := congrArg Subtype.val h.symm
          rw [hp_eq] at hpuv
          exact huv (Finset.mem_singleton.1 hpuv.2).symm⟩⟩
    obtain ⟨c₁, hc₁p, huc₁⟩ := L.exists_child_mem hpInner hpuv.1
    obtain ⟨c₂, hc₂p, hvc₂⟩ := L.exists_child_mem hpInner hpuv.2
    have hne : c₁ ≠ c₂ := by
      intro heq
      have hc₁C : c₁ ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, huc₁, heq ▸ hvc₂⟩
      have hle : p.1.card ≤ c₁.1.card := hpMin c₁ hc₁C
      have hlt : c₁.1.card < p.1.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hc₁p.desc, fun h ↦ hc₁p.ne (Subtype.ext h)⟩)
      omega
    have hdisj : Disjoint c₁.1 c₂.1 := L.disjoint_of_isChild_ne hc₁p hc₂p hne
    -- Build upward accessibility from `leafEmb u` to `c₁` by induction on `depth a - depth c₁`.
    have hup : ∀ d : ℕ, ∀ a : L.Node, T.desc a c₁ → u ∈ a.1 → T.depth a - T.depth c₁ = d →
        G.SplitUpAccessible r a c₁ := by
      intro d
      induction d with
      | zero =>
        intro a hac _ hd
        have haeq : a = c₁ := by
          by_contra hane
          have hlt := T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hac, hane⟩)
          omega
        subst haeq; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro a hac hua hd
        have hane : a ≠ c₁ := fun h ↦ by rw [h, Nat.sub_self] at hd; omega
        have haroot : a ≠ T.root := fun h ↦
          hane (T.desc_antisymm hac (h ▸ T.desc_root c₁))
        let a' := T.parent a
        have haa' : T.IsChild a a' := T.isChild_parent haroot
        have ha'c₁ : T.desc a' c₁ := by
          rcases T.anc_total haa'.desc hac with h1 | h2
          · exact h1
          · rcases haa'.between hac h2 with h | h
            · exact (hane h.symm).elim
            · exact h ▸ T.desc_refl a'
        have ha'root : a' ≠ T.root := fun h ↦ by
          have hc₁r : c₁ = T.root := T.desc_antisymm (T.desc_root c₁) (h ▸ ha'c₁)
          exact hc₁p.ne (T.desc_antisymm hc₁p.desc (hc₁r ▸ T.desc_root p))
        have hvnot : v ∉ a'.1 := fun hva' ↦
          Finset.disjoint_left.1 hdisj (ha'c₁ hva') hvc₂
        have hstep : G.splitBagEdge r a a' :=
          Or.inr (Or.inl ⟨haa', ha'root, u, hua, v, hvnot, huv_e⟩)
        have hda : T.depth a = T.depth a' + 1 := T.depth_of_isChild haa'
        have hd' : T.depth a' - T.depth c₁ = d := by
          have hle := T.depth_le_of_desc ha'c₁; omega
        exact Relation.ReflTransGen.head ⟨haa', hstep⟩ (ih a' ha'c₁ (haa'.desc hua) hd')
    -- Build downward accessibility from `c₂` to `leafEmb v` by induction on `depth b - depth c₂`.
    have hdn : ∀ d : ℕ, ∀ b : L.Node, T.desc b c₂ → v ∈ b.1 → T.depth b - T.depth c₂ = d →
        G.SplitDownAccessible r c₂ b := by
      intro d
      induction d with
      | zero =>
        intro b hbc _ hd
        have hbeq : b = c₂ := by
          by_contra hbne
          have hlt := T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hbc, hbne⟩)
          omega
        subst hbeq; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro b hbc hvb hd
        have hbne : b ≠ c₂ := fun h ↦ by rw [h, Nat.sub_self] at hd; omega
        have hbroot : b ≠ T.root := fun h ↦
          hbne (T.desc_antisymm hbc (h ▸ T.desc_root c₂))
        let b' := T.parent b
        have hbb' : T.IsChild b b' := T.isChild_parent hbroot
        have hb'c₂ : T.desc b' c₂ := by
          rcases T.anc_total hbb'.desc hbc with h1 | h2
          · exact h1
          · rcases hbb'.between hbc h2 with h | h
            · exact (hbne h.symm).elim
            · exact h ▸ T.desc_refl b'
        have hb'root : b' ≠ T.root := fun h ↦ by
          have hc₂r : c₂ = T.root := T.desc_antisymm (T.desc_root c₂) (h ▸ hb'c₂)
          exact hc₂p.ne (T.desc_antisymm hc₂p.desc (hc₂r ▸ T.desc_root p))
        have hunot : u ∉ b'.1 := fun hub' ↦
          Finset.disjoint_right.1 hdisj (hb'c₂ hub') huc₁
        have hstep : G.splitBagEdge r b' b :=
          Or.inr (Or.inr ⟨hbb', hb'root, u, hunot, v, hvb, huv_e⟩)
        have hdb : T.depth b = T.depth b' + 1 := T.depth_of_isChild hbb'
        have hd' : T.depth b' - T.depth c₂ = d := by
          have hle := T.depth_le_of_desc hb'c₂; omega
        exact Relation.ReflTransGen.tail (ih b' hb'c₂ (hbb'.desc hvb) hd') ⟨hbb', hstep⟩
    exact ⟨c₁, c₂, hne, ⟨p, hc₁p, hc₂p⟩,
      hup _ (L.leafEmb u) ((L.desc_leafEmb_iff u c₁).2 huc₁) (Finset.mem_singleton_self u) rfl,
      Or.inl ⟨hne, ⟨p, hc₁p, hc₂p⟩, u, huc₁, v, hvc₂, huv_e⟩,
      hdn _ (L.leafEmb v) ((L.desc_leafEmb_iff v c₂).2 hvc₂) (Finset.mem_singleton_self v) rfl⟩
  · rintro ⟨c₁, c₂, hne, ⟨p, hc₁p, hc₂p⟩, hup, hmid, hdn⟩
    -- Lemma 1: upward accessibility preserves `u ∈ b` and `b = leafEmb u ∨ ∃ y ∉ b, G.edge u y`.
    have hup_prop : ∀ b : L.Node, G.SplitUpAccessible r (L.leafEmb u) b →
        u ∈ b.1 ∧ (b = L.leafEmb u ∨ ∃ y ∉ b.1, G.edge u y) := fun b hb ↦ by
      induction hb with
      | refl => exact ⟨Finset.mem_singleton_self u, Or.inl rfl⟩
      | @tail a b _ hstep ih =>
        obtain ⟨hab, hbe⟩ := hstep
        obtain ⟨_, x, hxa, y', hy'b, hxy'⟩ := G.splitBagEdge_of_isChild r hab hbe
        refine ⟨hab.desc ih.1, Or.inr ⟨y', hy'b, ?_⟩⟩
        rcases ih.2 with rfl | ⟨y, hya, huy⟩
        · have hxu : x = u := Finset.mem_singleton.1 hxa
          exact hxu ▸ hxy'
        · have haroot : a ≠ T.root := fun h ↦
            hab.ne (T.desc_antisymm hab.desc (h ▸ T.desc_root b))
          have hsp := G.isSplit_of_ne_root r haroot
          have hy'a : y' ∉ a.1 := fun h ↦ hy'b (hab.desc h)
          exact hsp.2.2.1 ih.1 hxa hya hy'a huy hxy'
    obtain ⟨huc₁, hc₁_or⟩ := hup_prop c₁ hup
    obtain ⟨x₀, hx₀c₁, y₀, hy₀c₂, hx₀y₀⟩ := G.splitBagEdge_of_siblings r hc₁p hc₂p hne hmid
    have hdisj : Disjoint c₁.1 c₂.1 := L.disjoint_of_isChild_ne hc₁p hc₂p hne
    have huy₀ : G.edge u y₀ := by
      rcases hc₁_or with rfl | ⟨y, hyc₁, huy⟩
      · exact (Finset.mem_singleton.1 hx₀c₁) ▸ hx₀y₀
      · have hc₁root : c₁ ≠ T.root := fun h ↦
          hc₁p.ne (T.desc_antisymm hc₁p.desc (h ▸ T.desc_root p))
        have hsp := G.isSplit_of_ne_root r hc₁root
        have hy₀not : y₀ ∉ c₁.1 := Finset.disjoint_right.1 hdisj hy₀c₂
        exact hsp.2.2.1 huc₁ hx₀c₁ hyc₁ hy₀not huy hx₀y₀
    have huc₂_not : u ∉ c₂.1 := Finset.disjoint_left.1 hdisj huc₁
    -- Lemma 2: downward accessibility preserves `b ⊆ c₂` and `∃ y ∈ b, G.edge u y`.
    have hdn_prop : ∀ b : L.Node, G.SplitDownAccessible r c₂ b →
        T.desc b c₂ ∧ ∃ y ∈ b.1, G.edge u y := fun b hb ↦ by
      induction hb with
      | refl => exact ⟨T.desc_refl c₂, y₀, hy₀c₂, huy₀⟩
      | @tail a b _ hstep ih =>
        obtain ⟨hba, hbe⟩ := hstep
        obtain ⟨haroot, x', hx'a, y', hy'b, hx'y'⟩ := G.splitBagEdge_of_isParent r hba hbe
        obtain ⟨y, hya, huy⟩ := ih.2
        have hsp := G.isSplit_of_ne_root r haroot
        have hua_not : u ∉ a.1 := fun h ↦ huc₂_not (ih.1 h)
        exact ⟨T.desc_trans hba.desc ih.1, y', hy'b,
          hsp.2.2.2 (hba.desc hy'b) hya hx'a hua_not hx'y' huy⟩
    obtain ⟨_, y, hyv, huy⟩ := hdn_prop (L.leafEmb v) hdn
    exact (Finset.mem_singleton.1 hyv) ▸ huy

end SplitDecompStruct

end Digraph

/-! ### Counting-Free MSO-Transduction for Split Decompositions (`cor:graphDecompositions`, Item 3)
-/

private def sp_subtypeTopEquiv {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} L₁)
    (I : MSOInterpretation L₁ L₂) (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun x := ⟨x, by rw [hdom]; exact (MSOFormula.realize_top A ![x] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem sp_realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) : φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

private def spCol0 {m n : ℕ} (i : Fin m) : MSOFormula (digraphVocab.addColors 1) m n :=
  .rel (.col 0) ![i]

private theorem realize_spCol0 (A : ExtStructure.{u} (digraphVocab.addColors 1)) {m n : ℕ}
    (i : Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (spCol0 i).Realize A v V ↔ A.relMap (.col 0) ![v i] := by
  have h : v ∘ ![i] = ![v i] := by funext k; fin_cases k; rfl
  exact (MSOFormula.realize_rel A (.col 0) ![i] v V).trans (by rw [h])

private def spEdge1 {m n : ℕ} (i j : Fin m) : MSOFormula (digraphVocab.addColors 1) m n :=
  .rel (.old .edge) ![i, j]

private theorem realize_spEdge1 (A : ExtStructure.{u} (digraphVocab.addColors 1)) {m n : ℕ}
    (i j : Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (spEdge1 i j).Realize A v V ↔ A.relMap (.old .edge) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  exact (MSOFormula.realize_rel A (.old .edge) ![i, j] v V).trans (by rw [h])

/-- Filter sentence on `digraphVocab.addColors 1` enforcing that color `0` is a singleton `{r}`. -/
private def splitRootFilterSentence : MSOSentence (digraphVocab.addColors 1) :=
  .ex (.and (spCol0 0)
    (.all (.imp (spCol0 1) (.eq 1 0))))

private theorem models_splitRootFilterSentence {V : Type u} [Fintype V] (G : Digraph V)
    (cs : Fin 1 → Set V) :
    splitRootFilterSentence.Models (G.toExtStructure.withColors cs) ↔ ∃ r : V, cs 0 = {r} := by
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)),
      splitRootFilterSentence.Models A ↔
        ∃ r : A.Univ, A.relMap (.col 0) ![r] ∧ ∀ x : A.Univ, A.relMap (.col 0) ![x] → x = r :=
    fun A ↦ by
      simp only [MSOFormula.models_iff_realize, splitRootFilterSentence, MSOFormula.realize_ex,
        MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_imp,
        MSOFormula.realize_eq, realize_spCol0]
      have h0 : ∀ r : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r 0 = r := fun _ ↦ rfl
      have hv0 : ∀ r x : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 0 = r :=
        fun _ _ ↦ rfl
      have hv1 : ∀ r x : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 1 = x :=
        fun _ _ ↦ rfl
      simp only [h0, hv0, hv1]
  refine (hgen (G.toExtStructure.withColors cs)).trans ?_
  constructor
  · rintro ⟨r, hr, huniq⟩
    exact ⟨r, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hr⟩⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by change r ∈ cs 0; rw [hr]; rfl,
      fun x hx ↦ by change x ∈ cs 0 at hx; rw [hr] at hx; exact hx⟩

/-- `MSOFormula (digraphVocab.addColors 1) 0 n` asserting that set variable `i : Fin n` is a
Cunningham directed split of the graph. -/
private def isSplitFormulaAt {n : ℕ} (i : Fin n) : MSOFormula (digraphVocab.addColors 1) 0 n :=
  .and (.ex (.mem 0 i))
    (.and (.ex (.not (.mem 0 i)))
      (.and
        (.all (.imp (.mem 0 i)
          (.all (.imp (.mem 1 i)
            (.all (.imp (.not (.mem 2 i))
              (.all (.imp (.not (.mem 3 i))
                (.imp (spEdge1 0 2)
                  (.imp (spEdge1 1 3) (spEdge1 0 3)))))))))))
        (.all (.imp (.mem 0 i)
          (.all (.imp (.mem 1 i)
            (.all (.imp (.not (.mem 2 i))
              (.all (.imp (.not (.mem 3 i))
                (.imp (spEdge1 2 0)
                  (.imp (spEdge1 3 1) (spEdge1 3 0)))))))))))))

private theorem realize_isSplitFormulaAt {V : Type u} [Fintype V] (G : Digraph V)
    (cs : Fin 1 → Set V) {n : ℕ} (i : Fin n) (Vs : Fin n → Set V) :
    (isSplitFormulaAt i).Realize (G.toExtStructure.withColors cs) Fin.elim0 Vs ↔
      G.IsSplit (Vs i) := by
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)) (Ws : Fin n → Set A.Univ),
      (isSplitFormulaAt i).Realize A Fin.elim0 Ws ↔
        (∃ x : A.Univ, x ∈ Ws i) ∧ (∃ x : A.Univ, x ∉ Ws i) ∧
        (∀ u₁ ∈ Ws i, ∀ u₂ ∈ Ws i, ∀ v₁ ∉ Ws i, ∀ v₂ ∉ Ws i,
          A.relMap (.old .edge) ![u₁, v₁] → A.relMap (.old .edge) ![u₂, v₂] →
            A.relMap (.old .edge) ![u₁, v₂]) ∧
        (∀ u₁ ∈ Ws i, ∀ u₂ ∈ Ws i, ∀ v₁ ∉ Ws i, ∀ v₂ ∉ Ws i,
          A.relMap (.old .edge) ![v₁, u₁] → A.relMap (.old .edge) ![v₂, u₂] →
            A.relMap (.old .edge) ![v₂, u₁]) := fun A Ws ↦ by
    simp only [isSplitFormulaAt, MSOFormula.realize_and, MSOFormula.realize_ex,
      MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_not,
      MSOFormula.realize_mem, realize_spEdge1]
    have h0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x := fun _ ↦ rfl
    have h1 : ∀ x y : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) y 1 = y :=
      fun _ _ ↦ rfl
    have h2 : ∀ x y z : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) y) z 2 =
          z := fun _ _ _ ↦ rfl
    have h40 : ∀ a b c d : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c) d
          0 = a := fun _ _ _ _ ↦ rfl
    have h41 : ∀ a b c d : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c) d
          1 = b := fun _ _ _ _ ↦ rfl
    have h42 : ∀ a b c d : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c) d
          2 = c := fun _ _ _ _ ↦ rfl
    have h43 : ∀ a b c d : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c) d
          3 = d := fun _ _ _ _ ↦ rfl
    simp only [h0, h1, h2, h40, h41, h42, h43]
  refine (hgen (G.toExtStructure.withColors cs) Vs).trans ?_
  rw [G.isSplit_iff]
  constructor
  · rintro ⟨hne, ⟨x, hx⟩, hfwd, hbwd⟩
    refine ⟨hne, fun hU ↦ hx (hU ▸ Set.mem_univ x),
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ hfwd u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ hbwd u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2⟩
  · rintro ⟨hne, hneU, hfwd, hbwd⟩
    refine ⟨hne, ?_,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ hfwd hu₁ hu₂ hv₁ hv₂ h1 h2,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ hbwd hu₁ hu₂ hv₁ hv₂ h1 h2⟩
    by_contra hall; push Not at hall
    exact hneU (Set.eq_univ_iff_forall.2 hall)

/-- `MSOFormula (digraphVocab.addColors 1) 0 1` defining the rooted strong-split laminar family:
`X = univ ∨ X = R ∨ (Disjoint X R ∧ IsSplit X ∧ ∀ Y, IsSplit Y → ¬ Crosses X Y)`. -/
private def strongSplitSetFormula : MSOFormula (digraphVocab.addColors 1) 0 1 :=
  .or (.all (.mem 0 0))
    (.or (.all (.iff (.mem 0 0) (spCol0 0)))
      (.and (.all (.imp (spCol0 0) (.not (.mem 0 0))))
        (.and (isSplitFormulaAt (0 : Fin 1))
          (.allSet (.imp (isSplitFormulaAt (1 : Fin 2))
            (.not (.and (.ex (.and (.mem 0 0) (.mem 0 1)))
              (.and (.ex (.and (.mem 0 0) (.not (.mem 0 1))))
                (.and (.ex (.and (.not (.mem 0 0)) (.mem 0 1)))
                  (.ex (.and (.not (.mem 0 0)) (.not (.mem 0 1)))))))))))))

private theorem realize_strongSplitSetFormula {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (r : V) (X : Set V) :
    strongSplitSetFormula.Realize (G.toExtStructure.withColors ![{r}]) Fin.elim0 ![X] ↔
      ∃ F ∈ (G.splitLaminar r).family, (F : Set V) = X := by
  classical
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)) (Y : Set A.Univ),
      strongSplitSetFormula.Realize A Fin.elim0 ![Y] ↔
        (∀ x : A.Univ, x ∈ Y) ∨
        (∀ x : A.Univ, x ∈ Y ↔ A.relMap (.col 0) ![x]) ∨
        ((∀ x : A.Univ, A.relMap (.col 0) ![x] → x ∉ Y) ∧
          (isSplitFormulaAt (0 : Fin 1)).Realize A Fin.elim0 ![Y] ∧
          ∀ Z : Set A.Univ, (isSplitFormulaAt (1 : Fin 2)).Realize A Fin.elim0 ![Y, Z] →
            ¬ ((∃ x, x ∈ Y ∧ x ∈ Z) ∧ (∃ x, x ∈ Y ∧ x ∉ Z) ∧
              (∃ x, x ∉ Y ∧ x ∈ Z) ∧ (∃ x, x ∉ Y ∧ x ∉ Z))) := fun A Y ↦ by
    simp only [strongSplitSetFormula, MSOFormula.realize_or, MSOFormula.realize_all,
      MSOFormula.realize_mem, MSOFormula.realize_iff, MSOFormula.realize_and,
      MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_allSet,
      MSOFormula.realize_ex, realize_spCol0]
    have h0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x := fun _ ↦ rfl
    have hsnoc : ∀ Z : Set A.Univ, Fin.snoc (α := fun _ ↦ Set A.Univ) ![Y] Z = ![Y, Z] :=
      fun Z ↦ by funext j; fin_cases j <;> rfl
    simp only [h0, hsnoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine (hgen (G.toExtStructure.withColors ![{r}]) X).trans ?_
  have h1 : (isSplitFormulaAt (0 : Fin 1)).Realize
      (G.toExtStructure.withColors ![{r}]) Fin.elim0 ![X] ↔ G.IsSplit X :=
    realize_isSplitFormulaAt G ![{r}] (0 : Fin 1) ![X]
  have h2 : ∀ Z : Set V,
      (isSplitFormulaAt (1 : Fin 2)).Realize (G.toExtStructure.withColors ![{r}]) Fin.elim0
        ![X, Z] ↔ G.IsSplit Z := fun Z ↦ realize_isSplitFormulaAt G ![{r}] (1 : Fin 2) ![X, Z]
  have hcol : ∀ x : V,
      (G.toExtStructure.withColors ![{r}]).relMap (.col 0) ![x] ↔ x = r := fun _ ↦
    Set.mem_singleton_iff
  let Xf : Finset V := Finset.univ.filter fun u ↦ u ∈ X
  have hXf_coe : (Xf : Set V) = X := by ext u; simp [Xf]
  constructor
  · rintro (hall | hsing | ⟨hnotr, hsp, hnc⟩)
    · exact ⟨Finset.univ, (G.splitLaminar r).univ_mem,
        by ext x; simp only [Finset.coe_univ, Set.mem_univ, true_iff]; exact hall x⟩
    · refine ⟨{r}, (G.splitLaminar r).singleton_mem r, ?_⟩
      ext x; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      exact ((hsing x).trans (hcol x)).symm
    · refine ⟨Xf, (G.mem_splitLaminar_iff r Xf).2 (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)), hXf_coe⟩
      · intro hr
        exact hnotr r ((hcol r).2 rfl) (hXf_coe ▸ Finset.mem_coe.2 hr)
      · exact hXf_coe.symm ▸ h1.1 hsp
      · intro H hHsp hcr
        rcases Finset.crosses_def.1 hcr with ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩,
          ⟨c, hc1, hc2⟩, ⟨d, hd1, hd2⟩⟩
        refine hnc (H : Set V) ((h2 (H : Set V)).2 hHsp)
          ⟨⟨a, hXf_coe ▸ Finset.mem_coe.2 ha1, ha2⟩,
          ⟨b, hXf_coe ▸ Finset.mem_coe.2 hb1, hb2⟩,
          ⟨c, fun h ↦ hc2 (Finset.mem_coe.1 (hXf_coe.symm ▸ h)), hc1⟩,
          ⟨d, fun h ↦ hd1 (Finset.mem_coe.1 (hXf_coe.symm ▸ h)), hd2⟩⟩
  · rintro ⟨F, hF, rfl⟩
    rcases (G.mem_splitLaminar_iff r F).1 hF with rfl | rfl | ⟨hrF, hFsp, hFnc⟩
    · exact Or.inl fun x ↦ Finset.mem_univ x
    · exact Or.inr (Or.inl fun x ↦ (Finset.mem_singleton).trans (hcol x).symm)
    · refine Or.inr (Or.inr ⟨fun x hx ↦ ?_, h1.2 hFsp, fun Z hZsp ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩,
        ⟨c, hc1, hc2⟩, ⟨d, hd1, hd2⟩⟩ ↦ ?_⟩)
      · have hxr : x = r := (hcol x).1 hx; exact hxr ▸ hrF
      · let Zf : Finset V := Finset.univ.filter fun u ↦ u ∈ Z
        have hZf_coe : (Zf : Set V) = Z := by
          ext u
          exact (Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))))
        refine hFnc Zf (hZf_coe.symm ▸ (h2 Z).1 hZsp) (Finset.crosses_def.2 ?_)
        exact ⟨⟨a, ha1, Finset.mem_coe.1 (hZf_coe.symm ▸ ha2)⟩,
          ⟨b, hb1, fun h ↦ hb2 (hZf_coe ▸ Finset.mem_coe.2 h)⟩,
          ⟨c, Finset.mem_coe.1 (hZf_coe.symm ▸ hc2), hc1⟩,
          ⟨d, hd1, fun h ↦ hd2 (hZf_coe ▸ Finset.mem_coe.2 h)⟩⟩

/-- Interpretation adding `SET` for the rooted strong-split laminar family to a 1-colored graph. -/
private def addStrongSplitSetInterp :
    MSOInterpretation (digraphVocab.addColors 1) (setVocab.sum digraphVocab) where
  domain := .top
  relFormula
    | .inl R => nomatch R
    | .inr .edge => .rel (.old .edge) _root_.id
  setPredFormula
    | .inl .set => strongSplitSetFormula
    | .inr P => nomatch P

private def spDesc {k : ℕ} (i j : Fin k) :
    MSOFormula ((setVocab.sum digraphVocab).sum treeLeaderVocab) k 0 :=
  .rel (.inr .desc) ![i, j]

private theorem realize_spDesc
    (D : ExtStructure.{u} ((setVocab.sum digraphVocab).sum treeLeaderVocab)) {k : ℕ}
    (i j : Fin k) (v : Fin k → D.Univ) :
    (spDesc i j).Realize D v Fin.elim0 ↔ D.relMap (.inr .desc) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel D (.inr .desc) ![i, j] v Fin.elim0).trans (by rw [h])

private def spEdge {k : ℕ} (i j : Fin k) :
    MSOFormula ((setVocab.sum digraphVocab).sum treeLeaderVocab) k 0 :=
  .rel (.inl (.inr .edge)) ![i, j]

private theorem realize_spEdge
    (D : ExtStructure.{u} ((setVocab.sum digraphVocab).sum treeLeaderVocab)) {k : ℕ}
    (i j : Fin k) (v : Fin k → D.Univ) :
    (spEdge i j).Realize D v Fin.elim0 ↔ D.relMap (.inl (.inr .edge)) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel D (.inl (.inr .edge)) ![i, j] v Fin.elim0).trans (by rw [h])

/-- Helper `isChild(i, j)` in `(setVocab ⊕ digraphVocab) ⊕ treeLeaderVocab`. -/
private def spIsChild {k : ℕ} (i j : Fin k) :
    MSOFormula ((setVocab.sum digraphVocab).sum treeLeaderVocab) k 0 :=
  .and (.and (spDesc i j) (.not (.eq i j)))
    (.all (.imp (.and (spDesc i.castSucc (Fin.last k))
      (spDesc (Fin.last k) j.castSucc))
      (.or (.eq (Fin.last k) i.castSucc) (.eq (Fin.last k) j.castSucc))))

/-- Helper `isNotRoot(i)` in `(setVocab ⊕ digraphVocab) ⊕ treeLeaderVocab`. -/
private def spIsNotRoot {k : ℕ} (i : Fin k) :
    MSOFormula ((setVocab.sum digraphVocab).sum treeLeaderVocab) k 0 :=
  .ex (.and (spDesc i.castSucc (Fin.last k)) (.not (.eq i.castSucc (Fin.last k))))

/-- Formula defining `bagEdge(x₀, x₁)` in `(setVocab ⊕ digraphVocab) ⊕ treeLeaderVocab`. -/
private def spBagEdgeFormula :
    MSOFormula ((setVocab.sum digraphVocab).sum treeLeaderVocab) 2 0 :=
  .or
    (.and (.not (.eq 0 1))
      (.and (.ex (.and (spIsChild (0 : Fin 3) (2 : Fin 3)) (spIsChild (1 : Fin 3) (2 : Fin 3))))
        (.ex (.ex (.and (spDesc 2 0)
          (.and (spDesc 3 1) (spEdge 2 3)))))))
    (.or
      (.and (spIsChild (0 : Fin 2) (1 : Fin 2))
        (.and (spIsNotRoot (1 : Fin 2))
          (.ex (.ex (.and (spDesc 2 0)
            (.and (.not (spDesc 3 1)) (spEdge 2 3)))))))
      (.and (spIsChild (1 : Fin 2) (0 : Fin 2))
        (.and (spIsNotRoot (0 : Fin 2))
          (.ex (.ex (.and (.not (spDesc 2 0))
            (.and (spDesc 3 1) (spEdge 2 3))))))))

private theorem realize_spBagEdgeFormula
    (D : ExtStructure.{u} ((setVocab.sum digraphVocab).sum treeLeaderVocab))
    (x₀ x₁ : D.Univ) :
    spBagEdgeFormula.Realize D ![x₀, x₁] Fin.elim0 ↔
      (x₀ ≠ x₁ ∧
        (∃ p : D.Univ,
          ((D.relMap (.inr .desc) ![x₀, p] ∧ x₀ ≠ p) ∧
            ∀ z, D.relMap (.inr .desc) ![x₀, z] ∧ D.relMap (.inr .desc) ![z, p] →
              z = x₀ ∨ z = p) ∧
          ((D.relMap (.inr .desc) ![x₁, p] ∧ x₁ ≠ p) ∧
            ∀ z, D.relMap (.inr .desc) ![x₁, z] ∧ D.relMap (.inr .desc) ![z, p] →
              z = x₁ ∨ z = p)) ∧
        (∃ u v : D.Univ, D.relMap (.inr .desc) ![u, x₀] ∧ D.relMap (.inr .desc) ![v, x₁] ∧
          D.relMap (.inl (.inr .edge)) ![u, v])) ∨
      (((D.relMap (.inr .desc) ![x₀, x₁] ∧ x₀ ≠ x₁) ∧
          ∀ z, D.relMap (.inr .desc) ![x₀, z] ∧ D.relMap (.inr .desc) ![z, x₁] →
            z = x₀ ∨ z = x₁) ∧
        (∃ w : D.Univ, D.relMap (.inr .desc) ![x₁, w] ∧ x₁ ≠ w) ∧
        (∃ u v : D.Univ, D.relMap (.inr .desc) ![u, x₀] ∧ ¬ D.relMap (.inr .desc) ![v, x₁] ∧
          D.relMap (.inl (.inr .edge)) ![u, v])) ∨
      (((D.relMap (.inr .desc) ![x₁, x₀] ∧ x₁ ≠ x₀) ∧
          ∀ z, D.relMap (.inr .desc) ![x₁, z] ∧ D.relMap (.inr .desc) ![z, x₀] →
            z = x₁ ∨ z = x₀) ∧
        (∃ w : D.Univ, D.relMap (.inr .desc) ![x₀, w] ∧ x₀ ≠ w) ∧
        (∃ u v : D.Univ, ¬ D.relMap (.inr .desc) ![u, x₀] ∧ D.relMap (.inr .desc) ![v, x₁] ∧
          D.relMap (.inl (.inr .edge)) ![u, v])) := by
  simp only [spBagEdgeFormula, spIsChild, spIsNotRoot, MSOFormula.realize_or,
    MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq, MSOFormula.realize_ex,
    MSOFormula.realize_all, MSOFormula.realize_imp, realize_spDesc, realize_spEdge,
    Fin.snoc_castSucc, Fin.snoc_last]
  have h20 : (![x₀, x₁] : Fin 2 → D.Univ) 0 = x₀ := rfl
  have h21 : (![x₀, x₁] : Fin 2 → D.Univ) 1 = x₁ := rfl
  have h30 : ∀ p : D.Univ, Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] p 0 = x₀ := fun _ ↦ rfl
  have h31 : ∀ p : D.Univ, Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] p 1 = x₁ := fun _ ↦ rfl
  have h32 : ∀ p : D.Univ, Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] p 2 = p := fun _ ↦ rfl
  have h40 : ∀ u v : D.Univ,
      Fin.snoc (α := fun _ ↦ D.Univ) (Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] u) v 0 = x₀ :=
    fun _ _ ↦ rfl
  have h41 : ∀ u v : D.Univ,
      Fin.snoc (α := fun _ ↦ D.Univ) (Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] u) v 1 = x₁ :=
    fun _ _ ↦ rfl
  have h42 : ∀ u v : D.Univ,
      Fin.snoc (α := fun _ ↦ D.Univ) (Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] u) v 2 = u :=
    fun _ _ ↦ rfl
  have h43 : ∀ u v : D.Univ,
      Fin.snoc (α := fun _ ↦ D.Univ) (Fin.snoc (α := fun _ ↦ D.Univ) ![x₀, x₁] u) v 3 = v :=
    fun _ _ ↦ rfl
  simp only [h20, h21, h30, h31, h32, h40, h41, h42, h43]

private def projectToSplitDecompInterp :
    MSOInterpretation ((setVocab.sum digraphVocab).sum treeLeaderVocab) splitDecompVocab where
  domain := .top
  relFormula
    | .desc => .rel (.inr .desc) _root_.id
    | .bagEdge => spBagEdgeFormula
  setPredFormula P := nomatch P

/-- Non-deterministic counting-free `MSO`-transduction `τ₃` from `{E}` to `{desc, bagEdge}`
mapping any finite nonempty directed (or undirected) graph `G` to a split decomposition `(T, F)`
of `G` (`\label{cor:graphDecompositions}`, Item 3, `main.tex:232`). -/
def splitDecompTransduction : MSOTransduction digraphVocab splitDecompVocab :=
  MSOTransduction.cons (.colouring digraphVocab 1)
    (.cons (.filtering splitRootFilterSentence)
      (.comp (.single (.interpretation addStrongSplitSetInterp))
        (.comp (laminarOverlayWithLeaderTransduction digraphVocab)
          (.single (.interpretation projectToSplitDecompInterp)))))

private def sp_finsetMapEmb {α β : Type*} (e : α ≃ β) :
    Finset α ↪ Finset β where
  toFun F := F.map e.toEmbedding
  inj' F₁ F₂ h := by
    ext u
    have hu := Finset.ext_iff.1 h (e u)
    simpa using hu

private theorem sp_finsetMapEmb_apply {α β : Type*} (e : α ≃ β) (F : Finset α) :
    sp_finsetMapEmb e F = F.map e.toEmbedding := rfl

/-- Transport a `LaminarSystem` along an equivalence `e : U ≃ W`. -/
private def sp_laminarMapEquiv {U W : Type u} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (L : LaminarSystem U) (e : U ≃ W) : LaminarSystem W where
  family := L.family.map (sp_finsetMapEmb e)
  univ_mem := by
    refine Finset.mem_map.2 ⟨Finset.univ, L.univ_mem, ?_⟩
    rw [sp_finsetMapEmb_apply]
    ext w; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  nonempty_of_mem F hF := by
    rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
    rw [sp_finsetMapEmb_apply]
    rcases L.nonempty_of_mem G hG with ⟨u, hu⟩
    exact ⟨e u, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩
  singleton_mem w := by
    refine Finset.mem_map.2 ⟨{e.symm w}, L.singleton_mem _, ?_⟩
    rw [sp_finsetMapEmb_apply]; simp
  laminar F₁ hF₁ F₂ hF₂ := by
    rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
    rw [sp_finsetMapEmb_apply, sp_finsetMapEmb_apply, Finset.nestedOrDisjoint_def]
    rcases Finset.nestedOrDisjoint_def.1 (L.laminar G₁ hG₁ G₂ hG₂) with h | h | h
    · exact Or.inl (Finset.map_subset_map.2 h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.2 h))
    · exact Or.inr (Or.inr (Finset.disjoint_map _ |>.2 h))

/-- **Corollary** (`\label{cor:graphDecompositions}`, Item 3, `main.tex:232`):
`splitDecompTransduction` maps every finite nonempty directed graph `G` to a nonempty set of
outputs, every one of which is isomorphic to the split decomposition `(T, F) = G.splitDecompStruct
r` for some root `r : V` (completely recovering `G` via `Digraph.edge_iff_of_splitDecomp`). -/
theorem cor_graphDecompositions_split {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) :
    (∃ C, splitDecompTransduction.Relates G.toExtStructure C) ∧
    (∀ C, splitDecompTransduction.Relates G.toExtStructure C →
      ∃ r : V, Nonempty (ExtIso (G.splitDecompStruct r) C)) := by
  classical
  have hStep : ∀ r : V,
      let A₁ := addStrongSplitSetInterp.apply (G.toExtStructure.withColors ![{r}])
      let e₁ : V ≃ A₁.Univ := sp_subtypeTopEquiv (G.toExtStructure.withColors ![{r}])
        addStrongSplitSetInterp rfl
      let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
      let L₁ := sp_laminarMapEquiv (G.splitLaminar r) e₁
      ∀ X : Set A₁.Univ, A₁.setPredMap (.inl .set) ![X] ↔
        ∃ F ∈ L₁.family, (F : Set A₁.Univ) = X := by
    intro r A₁ e₁ _ L₁ X
    change strongSplitSetFormula.Realize (G.toExtStructure.withColors ![{r}]) Fin.elim0
      (fun i ↦ Subtype.val '' (![X] i)) ↔ _
    have hV : (fun i : Fin 1 ↦ Subtype.val '' (![X] i)) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    refine (sp_realize_congr_vec (G.toExtStructure.withColors ![{r}])
      strongSplitSetFormula rfl hV).trans
      ((realize_strongSplitSetFormula G r (Subtype.val '' X)).trans ?_)
    constructor
    · rintro ⟨F, hF, hFX⟩
      refine ⟨F.map e₁.toEmbedding, Finset.mem_map.2 ⟨F, hF, rfl⟩, ?_⟩
      ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, hux⟩
        rcases (hFX ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' X) with ⟨y, hy, hyu⟩
        exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
      · intro hx; exact ⟨x.1, Finset.mem_coe.1 (hFX.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rcases Finset.mem_map.1 hF with ⟨Gfin, hGfin, rfl⟩
      rw [sp_finsetMapEmb_apply]
      refine ⟨Gfin, hGfin, ?_⟩
      ext u; simp only [Finset.coe_map, Equiv.coe_toEmbedding]
      exact ⟨fun hu ↦ ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨v, hv, rfl⟩, hvu⟩ ↦ hvu ▸ hv⟩
  constructor
  · obtain ⟨r₀⟩ := ‹Nonempty V›
    let A₁ := addStrongSplitSetInterp.apply (G.toExtStructure.withColors ![{r₀}])
    let e₁ : V ≃ A₁.Univ := sp_subtypeTopEquiv (G.toExtStructure.withColors ![{r₀}])
      addStrongSplitSetInterp rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let L₁ := sp_laminarMapEquiv (G.splitLaminar r₀) e₁
    have hfilt : splitRootFilterSentence.Models (G.toExtStructure.withColors ![{r₀}]) :=
      (models_splitRootFilterSentence G ![{r₀}]).2 ⟨r₀, rfl⟩
    rcases (laminarOverlayWithLeader_spec A₁ L₁ (hStep r₀)).1 with ⟨B₁, hB₁⟩
    refine ⟨projectToSplitDecompInterp.apply B₁, ?_⟩
    simp only [splitDecompTransduction, MSOTransduction.relates_cons, MSOTransduction.relates_comp,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_interpretation]
    exact ⟨G.toExtStructure.withColors ![{r₀}], ⟨![{r₀}], rfl⟩,
      G.toExtStructure.withColors ![{r₀}], ⟨hfilt, rfl⟩,
      A₁, rfl, B₁, hB₁, rfl⟩
  · intro C hrel
    simp only [splitDecompTransduction, MSOTransduction.relates_cons, MSOTransduction.relates_comp,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_interpretation] at hrel
    rcases hrel with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, B₁, hB₁, rfl⟩
    rcases (models_splitRootFilterSentence G cs).1 hfilt with ⟨r, hr⟩
    have hcs : cs = ![{r}] := by funext i; fin_cases i; exact hr
    subst hcs
    let A₁ := addStrongSplitSetInterp.apply (G.toExtStructure.withColors ![{r}])
    let e₁ : V ≃ A₁.Univ := sp_subtypeTopEquiv (G.toExtStructure.withColors ![{r}])
      addStrongSplitSetInterp rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let L := G.splitLaminar r
    let L₁ := sp_laminarMapEquiv L e₁
    rcases (laminarOverlayWithLeader_spec A₁ L₁ (hStep r)).2 B₁ hB₁ with
      ⟨lead₁, _, _, ⟨eIso⟩⟩
    let D₁ := A₁.overlay (laminarTreeWithLeaderStruct L₁ lead₁) L₁.leafEmb
    let nodeEquiv : L.Node ≃ L₁.Node :=
      { toFun := fun N ↦ ⟨N.1.map e₁.toEmbedding, Finset.mem_map.2 ⟨N.1, N.2, rfl⟩⟩
        invFun := fun N ↦ ⟨N.1.map e₁.symm.toEmbedding, by
          rcases Finset.mem_map.1 N.2 with ⟨F, hF, hFN⟩
          rw [sp_finsetMapEmb_apply] at hFN
          have heq : N.1.map e₁.symm.toEmbedding = F := by
            rw [← hFN]; ext u; simp
          exact heq ▸ hF⟩
        left_inv := fun N ↦ Subtype.ext (by ext u; simp)
        right_inv := fun N ↦ Subtype.ext (by ext x; simp) }
    have hdesc_iff : ∀ a b : L.Node,
        L₁.laminarTree.desc (nodeEquiv a) (nodeEquiv b) ↔ L.laminarTree.desc a b := fun a b ↦ by
      change a.1.map e₁.toEmbedding ⊆ b.1.map e₁.toEmbedding ↔ a.1 ⊆ b.1
      exact Finset.map_subset_map
    have hchild_iff : ∀ a b : L.Node,
        L₁.laminarTree.IsChild (nodeEquiv a) (nodeEquiv b) ↔ L.laminarTree.IsChild a b :=
      fun a b ↦ by
        rw [L₁.laminarTree.isChild_iff, L.laminarTree.isChild_iff, nodeEquiv.injective.ne_iff,
          hdesc_iff]
        refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
        constructor
        · intro h z haz hzb
          have h1 := h (nodeEquiv z) ((hdesc_iff a z).2 haz) ((hdesc_iff z b).2 hzb)
          exact h1.imp (fun h ↦ nodeEquiv.injective h) (fun h ↦ nodeEquiv.injective h)
        · intro h z₁ haz₁ hz₁b
          obtain ⟨z, rfl⟩ := nodeEquiv.surjective z₁
          exact (h z ((hdesc_iff a z).1 haz₁) ((hdesc_iff z b).1 hz₁b)).imp
            (congrArg nodeEquiv) (congrArg nodeEquiv)
    have hleaf_comm : ∀ u : V, nodeEquiv (L.leafEmb u) = L₁.leafEmb (e₁ u) := fun u ↦
      Subtype.ext (by change ({u} : Finset V).map e₁.toEmbedding = {e₁ u}; simp)
    have hroot_eq : nodeEquiv L.laminarTree.root = L₁.laminarTree.root := by
      apply Subtype.ext
      change (Finset.univ : Finset V).map e₁.toEmbedding = Finset.univ
      ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨e₁.symm x, e₁.apply_symm_apply x⟩
    have hmem_of_desc : ∀ (y : A₁.Univ) (N : L.Node),
        L₁.laminarTree.desc (L₁.leafEmb y) (nodeEquiv N) ↔ e₁.symm y ∈ N.1 := fun y N ↦ by
      have h1 : L₁.leafEmb y = nodeEquiv (L.leafEmb (e₁.symm y)) := by
        rw [hleaf_comm, e₁.apply_symm_apply]
      rw [h1, hdesc_iff]
      exact L.desc_leafEmb_iff (e₁.symm y) N
    let eTop := sp_subtypeTopEquiv B₁ projectToSplitDecompInterp rfl
    refine ⟨r, ⟨{
      toEquiv := (nodeEquiv.trans eIso.toEquiv).trans eTop
      map_rel := fun R xs ↦ by
        cases R with
        | desc =>
          exact (eIso.map_rel (.inr .desc) (fun i ↦ nodeEquiv (xs i))).trans
            (hdesc_iff (xs 0) (xs 1))
        | bagEdge =>
          change spBagEdgeFormula.Realize B₁ (fun i ↦ eIso.toEquiv (nodeEquiv (xs i)))
            Fin.elim0 ↔ G.splitBagEdge r (xs 0) (xs 1)
          have hvec : (fun i : Fin 2 ↦ nodeEquiv (xs i)) = ![nodeEquiv (xs 0), nodeEquiv (xs 1)] :=
            by funext i; fin_cases i <;> rfl
          have hreal : spBagEdgeFormula.Realize B₁ (fun i ↦ eIso.toEquiv (nodeEquiv (xs i)))
              Fin.elim0 ↔
              spBagEdgeFormula.Realize D₁ ![nodeEquiv (xs 0), nodeEquiv (xs 1)] Fin.elim0 := by
            have h0 := MSOFormula.realize_iff_of_iso eIso spBagEdgeFormula
              (fun i ↦ nodeEquiv (xs i)) Fin.elim0
            have hE : (fun i : Fin 0 ↦ eIso.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
              funext i; exact i.elim0
            rw [hE] at h0
            exact h0.trans (sp_realize_congr_vec D₁ spBagEdgeFormula hvec rfl)
          refine hreal.trans ((realize_spBagEdgeFormula D₁ (nodeEquiv (xs 0))
            (nodeEquiv (xs 1))).trans ?_)
          have hIsChildD : ∀ a b : L.Node,
              ((D₁.relMap (.inr .desc) ![nodeEquiv a, nodeEquiv b] ∧ nodeEquiv a ≠ nodeEquiv b) ∧
                ∀ z : D₁.Univ, D₁.relMap (.inr .desc) ![nodeEquiv a, z] ∧
                  D₁.relMap (.inr .desc) ![z, nodeEquiv b] →
                    z = nodeEquiv a ∨ z = nodeEquiv b) ↔ L.laminarTree.IsChild a b :=
            fun a b ↦ by
              rw [← hchild_iff a b, L₁.laminarTree.isChild_iff]
              exact ⟨fun ⟨⟨hd, hne⟩, hm⟩ ↦ ⟨hne, hd, fun z h1 h2 ↦ hm z ⟨h1, h2⟩⟩,
                fun ⟨hne, hd, hm⟩ ↦ ⟨⟨hd, hne⟩, fun z ⟨h1, h2⟩ ↦ hm z h1 h2⟩⟩
          have hNotRootD : ∀ a : L.Node,
              (∃ w : D₁.Univ, D₁.relMap (.inr .desc) ![nodeEquiv a, w] ∧ nodeEquiv a ≠ w) ↔
                a ≠ L.laminarTree.root := fun a ↦ by
            constructor
            · rintro ⟨w, hdw, hne⟩ har
              have h1 : nodeEquiv a = L₁.laminarTree.root := har ▸ hroot_eq
              exact hne (L₁.laminarTree.desc_antisymm hdw (h1 ▸ L₁.laminarTree.desc_root w))
            · intro hne
              refine ⟨L₁.laminarTree.root, L₁.laminarTree.desc_root _, fun h ↦ hne ?_⟩
              exact nodeEquiv.injective (h.trans hroot_eq.symm)
          have hEdgeD : ∀ (P Q : L₁.Node → Prop) (P' Q' : V → Prop),
              (∀ y : A₁.Univ, P (L₁.leafEmb y) ↔ P' (e₁.symm y)) →
              (∀ y : A₁.Univ, Q (L₁.leafEmb y) ↔ Q' (e₁.symm y)) →
              ((∃ u v : D₁.Univ, P u ∧ Q v ∧ D₁.relMap (.inl (.inr .edge)) ![u, v]) ↔
                ∃ u : V, P' u ∧ ∃ v : V, Q' v ∧ G.edge u v) := fun P Q P' Q' hP hQ ↦ by
            constructor
            · rintro ⟨u₁, v₁, hu1, hv1, ys, hys, hedge⟩
              have hu1_eq : u₁ = L₁.leafEmb (ys 0) := (congr_fun hys 0).symm
              have hv1_eq : v₁ = L₁.leafEmb (ys 1) := (congr_fun hys 1).symm
              exact ⟨e₁.symm (ys 0), (hP (ys 0)).1 (hu1_eq ▸ hu1),
                e₁.symm (ys 1), (hQ (ys 1)).1 (hv1_eq ▸ hv1), hedge⟩
            · rintro ⟨u, hu, v, hv, huv⟩
              refine ⟨L₁.leafEmb (e₁ u), L₁.leafEmb (e₁ v),
                (hP (e₁ u)).2 (by simpa using hu), (hQ (e₁ v)).2 (by simpa using hv),
                ![e₁ u, e₁ v], ?_, huv⟩
              funext i; fin_cases i <;> rfl
          refine or_congr ?_ (or_congr ?_ ?_)
          · refine and_congr nodeEquiv.injective.ne_iff (and_congr ?_ ?_)
            · constructor
              · rintro ⟨p₁, h1, h2⟩
                obtain ⟨p, rfl⟩ := nodeEquiv.surjective p₁
                exact ⟨p, (hIsChildD (xs 0) p).1 h1, (hIsChildD (xs 1) p).1 h2⟩
              · rintro ⟨p, h1, h2⟩
                exact ⟨nodeEquiv p, (hIsChildD (xs 0) p).2 h1, (hIsChildD (xs 1) p).2 h2⟩
            · exact hEdgeD (fun u ↦ D₁.relMap (.inr .desc) ![u, nodeEquiv (xs 0)])
                (fun v ↦ D₁.relMap (.inr .desc) ![v, nodeEquiv (xs 1)])
                (fun u ↦ u ∈ (xs 0).1) (fun v ↦ v ∈ (xs 1).1)
                (fun y ↦ hmem_of_desc y (xs 0)) (fun y ↦ hmem_of_desc y (xs 1))
          · refine and_congr (hIsChildD (xs 0) (xs 1)) (and_congr (hNotRootD (xs 1)) ?_)
            exact hEdgeD (fun u ↦ D₁.relMap (.inr .desc) ![u, nodeEquiv (xs 0)])
              (fun v ↦ ¬ D₁.relMap (.inr .desc) ![v, nodeEquiv (xs 1)])
              (fun u ↦ u ∈ (xs 0).1) (fun v ↦ v ∉ (xs 1).1)
              (fun y ↦ hmem_of_desc y (xs 0)) (fun y ↦ (hmem_of_desc y (xs 1)).not)
          · refine and_congr (hIsChildD (xs 1) (xs 0)) (and_congr (hNotRootD (xs 0)) ?_)
            exact hEdgeD (fun u ↦ ¬ D₁.relMap (.inr .desc) ![u, nodeEquiv (xs 0)])
              (fun v ↦ D₁.relMap (.inr .desc) ![v, nodeEquiv (xs 1)])
              (fun u ↦ u ∉ (xs 0).1) (fun v ↦ v ∈ (xs 1).1)
              (fun y ↦ (hmem_of_desc y (xs 0)).not) (fun y ↦ hmem_of_desc y (xs 1))
      map_setPred := fun P _ ↦ nomatch P }⟩⟩

/-- Undirected specialization of Item 3 of Corollary `cor:graphDecompositions` (`main.tex:232`). -/
theorem cor_graphDecompositions_split_simple {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    (∃ C, splitDecompTransduction.Relates (simpleGraphExtStructure G) C) ∧
    (∀ C, splitDecompTransduction.Relates (simpleGraphExtStructure G) C →
      ∃ r : V, Nonempty (ExtIso ((Digraph.ofSimpleGraph G).splitDecompStruct r) C)) :=
  cor_graphDecompositions_split (Digraph.ofSimpleGraph G)

end Papers.arxiv_2512_02617
