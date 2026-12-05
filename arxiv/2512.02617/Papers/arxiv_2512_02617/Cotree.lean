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

public import Papers.arxiv_2512_02617.ModularDecomp
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Tactic

/-!
# MSO-Transduction for Cotrees of Directed and Undirected Cographs

This module formalizes Item 2 of Corollary `cor:graphDecompositions` (`main.tex:224-230`):
a counting-free `MSO`-transduction `cotreeTransduction` (`τ₂`) mapping any finite nonempty directed
cograph (or undirected cograph `SimpleGraph.IsCograph` from
`PaperLib.Combinatorics.StructuralDecomposition.Cograph`) to its canonical cotree `(T, λ)`.

## Main definitions

- `Digraph.IsDirectedCograph`: inductive predicate generating directed cographs via disjoint
  union, series join, and directed order composition.
- `Digraph.{IsParallelNode,IsSeriesNode,IsOrderNode}`: cotree node labels on inner modular nodes.
- `CotreeRelSym`, `cotreeVocab`, `Digraph.cotreeStruct`, `cotreeTransduction`: cotree structure
  `(T, λ)` and its counting-free `MSO`-transduction `τ₂`.

## Main results

- `Digraph.isDirectedCograph_iff_modularQuotients`: exact characterization of directed cographs
  via parallel/series/order modular quotients.
- `isCograph_iff_ofSimpleGraph_isDirectedCograph`: exact bridge to `PaperLib`'s
  `SimpleGraph.IsCograph`.
- `Digraph.edge_iff_of_cotree`, `adj_iff_of_cotree`: exact graph reconstruction from the cotree.
- `cor_graphDecompositions_cotree`, `cor_graphDecompositions_cotree_simple`: Item 2 of
  Corollary `cor:graphDecompositions` (`main.tex:230`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u

namespace Digraph

/-! ### Directed Cographs and Their Modular Quotient Characterization -/

/-- Universe-polymorphic inductive predicate generating *directed cographs*: the smallest
isomorphism-closed class of loopless directed graphs containing all graphs on subsingleton vertex
types and closed under disjoint union (`⊕`), series join (`⊗`), and directed order composition
(`▷`). -/
inductive IsDirectedCograph : ∀ {V : Type u}, Digraph V → Prop
  | of_subsingleton {V : Type u} [Subsingleton V] (G : Digraph V) : IsDirectedCograph G
  | disjointUnion {V W : Type u} {G : Digraph V} {H : Digraph W} :
      IsDirectedCograph G → IsDirectedCograph H → IsDirectedCograph (G.disjointUnion H)
  | seriesJoin {V W : Type u} {G : Digraph V} {H : Digraph W} :
      IsDirectedCograph G → IsDirectedCograph H → IsDirectedCograph (G.seriesJoin H)
  | orderComp {V W : Type u} {G : Digraph V} {H : Digraph W} :
      IsDirectedCograph G → IsDirectedCograph H → IsDirectedCograph (G.orderComp H)
  | of_iso {V W : Type u} {G : Digraph V} {H : Digraph W} (e : G.Iso H) :
      IsDirectedCograph G → IsDirectedCograph H

/-- Helper: transport a complementary module split across a digraph isomorphism. -/
private theorem module_split_of_iso {V W : Type u} {G : Digraph V} {H : Digraph W}
    (e : G.Iso H)
    (h : ∃ M : Set V, G.IsModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧ G.IsModule Mᶜ) :
    ∃ M : Set W, H.IsModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧ H.IsModule Mᶜ := by
  rcases h with ⟨M, hM, hne, hneU, hMc⟩
  refine ⟨e.toEquiv '' M, (e.isModule_image_iff M).2 hM, hne.image _, ?_, ?_⟩
  · intro hU; apply hneU; ext x; simp only [Set.mem_univ, iff_true]
    have : e.toEquiv x ∈ e.toEquiv '' M := hU ▸ Set.mem_univ _
    rcases this with ⟨y, hy, hyx⟩; exact (e.toEquiv.injective hyx) ▸ hy
  · have hcompl : (e.toEquiv '' M)ᶜ = e.toEquiv '' Mᶜ :=
      (Set.image_compl_eq e.toEquiv.bijective).symm
    rw [hcompl]; exact (e.isModule_image_iff Mᶜ).2 hMc

/-- Helper: when both summands are nonempty, `Set.range Sum.inl` is a complementary module split
for any uniform binary sum operation (`disjointUnion`, `seriesJoin`, or `orderComp`). -/
private theorem module_split_sum_nonempty {V W : Type u} (K : Digraph (V ⊕ W))
    [Nonempty V] [Nonempty W]
    (hLR : ∀ a₁ a₂ : V, ∀ b₁ b₂ : W,
      (K.edge (.inl a₁) (.inr b₁) ↔ K.edge (.inl a₂) (.inr b₂)) ∧
      (K.edge (.inr b₁) (.inl a₁) ↔ K.edge (.inr b₂) (.inl a₂))) :
    ∃ M : Set (V ⊕ W), K.IsModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧ K.IsModule Mᶜ := by
  refine ⟨Set.range Sum.inl, ?_, ?_, ?_, ?_⟩
  · rw [K.isModule_iff]
    intro x hx u v hu hv
    rcases hu with ⟨u', rfl⟩; rcases hv with ⟨v', rfl⟩
    cases x with
    | inl a => exact (hx ⟨a, rfl⟩).elim
    | inr b => exact ⟨(hLR u' v' b b).2, (hLR u' v' b b).1⟩
  · obtain ⟨a⟩ := ‹Nonempty V›; exact ⟨.inl a, ⟨a, rfl⟩⟩
  · intro hU; obtain ⟨b⟩ := ‹Nonempty W›
    have : Sum.inr b ∈ Set.range (Sum.inl : V → V ⊕ W) := hU ▸ Set.mem_univ _
    rcases this with ⟨a, ha⟩; cases ha
  · rw [K.isModule_iff]
    intro x hx u v hu hv
    cases x with
    | inl a =>
      cases u with
      | inl u' => exact (hu ⟨u', rfl⟩).elim
      | inr u' =>
        cases v with
        | inl v' => exact (hv ⟨v', rfl⟩).elim
        | inr v' => exact ⟨(hLR a a u' v').1, (hLR a a u' v').2⟩
    | inr b => exact (hx (by rintro ⟨a, ha⟩; cases ha)).elim

/-- Directed cographs are hereditary under induced sub-digraphs. -/
theorem IsDirectedCograph.induce {V : Type u} {G : Digraph V} (hG : G.IsDirectedCograph)
    (S : Set V) : (G.induce S).IsDirectedCograph := by
  let sumSubEquiv : ∀ {A B : Type u} (T : Set (A ⊕ B)),
      (↥(Sum.inl ⁻¹' T) ⊕ ↥(Sum.inr ⁻¹' T)) ≃ ↥T := fun T ↦
    { toFun
        | .inl x => ⟨.inl x.1, x.2⟩
        | .inr y => ⟨.inr y.1, y.2⟩
      invFun
        | ⟨.inl x, hx⟩ => .inl ⟨x, hx⟩
        | ⟨.inr y, hy⟩ => .inr ⟨y, hy⟩
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl }
  induction hG with
  | of_subsingleton G => exact .of_subsingleton (G.induce S)
  | disjointUnion _ _ ihG ihH =>
    exact .of_iso ⟨sumSubEquiv S, fun a b ↦ by cases a <;> cases b <;> simp [sumSubEquiv]⟩
      (.disjointUnion (ihG _) (ihH _))
  | seriesJoin _ _ ihG ihH =>
    exact .of_iso ⟨sumSubEquiv S, fun a b ↦ by cases a <;> cases b <;> simp [sumSubEquiv]⟩
      (.seriesJoin (ihG _) (ihH _))
  | orderComp _ _ ihG ihH =>
    exact .of_iso ⟨sumSubEquiv S, fun a b ↦ by cases a <;> cases b <;> simp [sumSubEquiv]⟩
      (.orderComp (ihG _) (ihH _))
  | @of_iso V' W' G' H' e _ ih =>
    let S' : Set V' := e.toEquiv ⁻¹' S
    let e' : (G'.induce S').Iso (H'.induce S) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨e.toEquiv x.1, x.2⟩
            invFun := fun y ↦ ⟨e.toEquiv.symm y.1, by
              change e.toEquiv (e.toEquiv.symm y.1) ∈ S
              rw [Equiv.apply_symm_apply]; exact y.2⟩
            left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1) }
        map_edge_iff := fun x y ↦ by simp [e.map_edge_iff] }
    exact .of_iso e' (ih S')

/-- Every directed cograph on `≥ 2` vertices splits into two complementary nonempty modules. -/
theorem IsDirectedCograph.exists_module_split {V : Type u} {G : Digraph V}
    (hG : G.IsDirectedCograph) (hnt : Nontrivial V) :
    ∃ M : Set V, G.IsModule M ∧ M.Nonempty ∧ M ≠ Set.univ ∧ G.IsModule Mᶜ := by
  induction hG with
  | of_subsingleton _ =>
    rcases hnt with ⟨a, b, hab⟩
    exact (hab (Subsingleton.elim a b)).elim
  | @disjointUnion V W G H _ _ ihG ihH =>
    by_cases hV : Nonempty V
    · by_cases hW : Nonempty W
      · exact module_split_sum_nonempty (G.disjointUnion H) fun _ _ _ _ ↦ by simp
      · have : IsEmpty W := not_nonempty_iff.1 hW
        let e : G.Iso (G.disjointUnion H) := ⟨(Equiv.sumEmpty V W).symm, fun _ _ ↦ by simp⟩
        exact module_split_of_iso e (ihG (e.toEquiv.nontrivial_congr.2 hnt))
    · have : IsEmpty V := not_nonempty_iff.1 hV
      let e : H.Iso (G.disjointUnion H) := ⟨(Equiv.emptySum V W).symm, fun _ _ ↦ by simp⟩
      exact module_split_of_iso e (ihH (e.toEquiv.nontrivial_congr.2 hnt))
  | @seriesJoin V W G H _ _ ihG ihH =>
    by_cases hV : Nonempty V
    · by_cases hW : Nonempty W
      · exact module_split_sum_nonempty (G.seriesJoin H) fun _ _ _ _ ↦ by simp
      · have : IsEmpty W := not_nonempty_iff.1 hW
        let e : G.Iso (G.seriesJoin H) := ⟨(Equiv.sumEmpty V W).symm, fun _ _ ↦ by simp⟩
        exact module_split_of_iso e (ihG (e.toEquiv.nontrivial_congr.2 hnt))
    · have : IsEmpty V := not_nonempty_iff.1 hV
      let e : H.Iso (G.seriesJoin H) := ⟨(Equiv.emptySum V W).symm, fun _ _ ↦ by simp⟩
      exact module_split_of_iso e (ihH (e.toEquiv.nontrivial_congr.2 hnt))
  | @orderComp V W G H _ _ ihG ihH =>
    by_cases hV : Nonempty V
    · by_cases hW : Nonempty W
      · exact module_split_sum_nonempty (G.orderComp H) fun _ _ _ _ ↦ by simp
      · have : IsEmpty W := not_nonempty_iff.1 hW
        let e : G.Iso (G.orderComp H) := ⟨(Equiv.sumEmpty V W).symm, fun _ _ ↦ by simp⟩
        exact module_split_of_iso e (ihG (e.toEquiv.nontrivial_congr.2 hnt))
    · have : IsEmpty V := not_nonempty_iff.1 hV
      let e : H.Iso (G.orderComp H) := ⟨(Equiv.emptySum V W).symm, fun _ _ ↦ by simp⟩
      exact module_split_of_iso e (ihH (e.toEquiv.nontrivial_congr.2 hnt))
  | of_iso e _ ih =>
    exact module_split_of_iso e (ih (e.toEquiv.nontrivial_congr.2 hnt))

section CotreeCharacterization

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)

/-- An inner strong node `N` is *parallel* if no arcs run between distinct children of `N`. -/
def IsParallelNode (N : G.moduleSystem.strongLaminar.Node) : Prop :=
  G.moduleSystem.strongLaminar.laminarTree.IsInner N ∧
  ∀ c₁ c₂ : G.moduleSystem.strongLaminar.Node,
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ N →
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ N →
    c₁ ≠ c₂ → ¬ G.quotEdge c₁ c₂

/-- An inner strong node `N` is *series* if all arcs run between distinct children of `N`. -/
def IsSeriesNode (N : G.moduleSystem.strongLaminar.Node) : Prop :=
  G.moduleSystem.strongLaminar.laminarTree.IsInner N ∧
  ∀ c₁ c₂ : G.moduleSystem.strongLaminar.Node,
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ N →
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ N →
    c₁ ≠ c₂ → G.quotEdge c₁ c₂

/-- An inner strong node `N` is *order* if `quotEdge` is a strict linear order on its children. -/
def IsOrderNode (N : G.moduleSystem.strongLaminar.Node) : Prop :=
  G.moduleSystem.strongLaminar.laminarTree.IsInner N ∧
  (∀ c₁ c₂ : G.moduleSystem.strongLaminar.Node,
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ N →
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ N →
    c₁ ≠ c₂ → (G.quotEdge c₁ c₂ ↔ ¬ G.quotEdge c₂ c₁)) ∧
  (∀ c₁ c₂ c₃ : G.moduleSystem.strongLaminar.Node,
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ N →
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ N →
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₃ N →
    G.quotEdge c₁ c₂ → G.quotEdge c₂ c₃ → G.quotEdge c₁ c₃)

/-- Auxiliary lemma: if `G.quotDigraph N` has a Complete module system on `≥ 3` children, then
`N` is either parallel or series. -/
private theorem isParallel_or_isSeries_of_quotComplete {N : G.moduleSystem.strongLaminar.Node}
    (hN : G.moduleSystem.strongLaminar.laminarTree.IsInner N)
    (hcard : 3 ≤ Fintype.card (G.moduleSystem.ChildType N))
    (hComp : (G.moduleSystem.quotSystem N hN).IsComplete) :
    G.IsParallelNode N ∨ G.IsSeriesNode N := by
  classical
  let H := G.quotDigraph N
  have hComp' := (G.moduleSystem.quotSystem N hN).isComplete_iff.1 hComp
  have hpair : ∀ a b c : G.moduleSystem.ChildType N, a ≠ b → a ≠ c → b ≠ c →
      (H.edge a b ↔ H.edge c b) ∧ (H.edge b a ↔ H.edge b c) ∧
      (H.edge c b ↔ H.edge c a) := fun a b c hab hac hbc ↦ by
    have hac_mod : H.IsModule (({a, c} : Finset _) : Set _) :=
      ((G.mem_quotSystem_iff_isModule hN {a, c}).1 (hComp' {a, c} (Finset.insert_nonempty _ _))).2
    have hab_mod : H.IsModule (({a, b} : Finset _) : Set _) :=
      ((G.mem_quotSystem_iff_isModule hN {a, b}).1 (hComp' {a, b} (Finset.insert_nonempty _ _))).2
    have hb_not : b ∉ (({a, c} : Finset _) : Set _) := by simp [hab.symm, hbc]
    have hc_not : c ∉ (({a, b} : Finset _) : Set _) := by simp [hac.symm, hbc.symm]
    have ha_ac : a ∈ (({a, c} : Finset _) : Set _) := by simp
    have hc_ac : c ∈ (({a, c} : Finset _) : Set _) := by simp
    have ha_ab : a ∈ (({a, b} : Finset _) : Set _) := by simp
    have hb_ab : b ∈ (({a, b} : Finset _) : Set _) := by simp
    have h1 := (H.isModule_iff _).1 hac_mod hb_not ha_ac hc_ac
    have h2 := (H.isModule_iff _).1 hab_mod hc_not ha_ab hb_ab
    exact ⟨h1.2, h1.1, h2.1.symm⟩
  have hunif : ∀ a b c d : G.moduleSystem.ChildType N, a ≠ b → c ≠ d →
      (H.edge a b ↔ H.edge c d) := fun a b c d hab hcd ↦ by
    have hsymm : ∀ x y : G.moduleSystem.ChildType N, x ≠ y → (H.edge x y ↔ H.edge y x) :=
      fun x y hxy ↦ by
        obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset (G.moduleSystem.ChildType N)) := by
          have hlt : ({x, y} : Finset (G.moduleSystem.ChildType N)).card <
              Fintype.card (G.moduleSystem.ChildType N) := by
            have := Finset.card_le_two (a := x) (b := y); omega
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by simpa using hlt : ({x, y} : Finset _).card < Finset.univ.card)
          exact ⟨z, hz⟩
        have hxz : x ≠ z := fun h ↦ hz (by simp [h])
        have hyz : y ≠ z := fun h ↦ hz (by simp [h])
        have p1 := hpair x y z hxy hxz hyz
        have p2 := hpair y x z hxy.symm hyz hxz
        exact p1.1.trans (p1.2.2.trans p2.1.symm)
    have hstep : ∀ x y z : G.moduleSystem.ChildType N, x ≠ y → x ≠ z → y ≠ z →
        (H.edge x y ↔ H.edge x z) := fun x y z hxy hxz hyz ↦ by
      have p := hpair x y z hxy hxz hyz
      have q := hpair x z y hxz hxy hyz.symm
      exact (hsymm x y hxy).trans (p.2.1.trans q.1.symm)
    by_cases hbc : b = c
    · subst hbc
      by_cases had : a = d
      · subst had; exact hsymm a b hab
      · exact (hsymm a b hab).trans (hstep b a d hab.symm hcd had)
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd; exact Iff.rfl
        · exact hstep a b d hab hcd hbd
      · by_cases hbd : b = d
        · subst hbd
          exact (hsymm a b hab).trans ((hstep b a c hab.symm hbc hac).trans (hsymm b c hbc))
        · have hcb : c ≠ b := fun h ↦ hbc h.symm
          have h1 := (hpair a b c hab hac hbc).1
          exact h1.trans (hstep c b d hcb hcd hbd)
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : G.moduleSystem.ChildType N, a ≠ b := by
    have : Nontrivial (G.moduleSystem.ChildType N) :=
      Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact exists_pair_ne _
  by_cases h0 : H.edge a₀ b₀
  · right
    refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
    let c₁' : G.moduleSystem.ChildType N :=
      ⟨c₁, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₁⟩
    let c₂' : G.moduleSystem.ChildType N :=
      ⟨c₂, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₂⟩
    exact (G.quotDigraph_edge N c₁' c₂').1
      ((hunif a₀ b₀ c₁' c₂' hab₀ (fun h ↦ hne (congrArg Subtype.val h))).1 h0)
  · left
    refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
    let c₁' : G.moduleSystem.ChildType N :=
      ⟨c₁, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₁⟩
    let c₂' : G.moduleSystem.ChildType N :=
      ⟨c₂, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₂⟩
    exact fun h ↦ h0 ((hunif a₀ b₀ c₁' c₂' hab₀ (fun h' ↦ hne (congrArg Subtype.val h'))).2
      ((G.quotDigraph_edge N c₁' c₂').2 h))

/-- Auxiliary lemma: if `G.quotDigraph N` has a Linear module system on `≥ 3` children, then `N` is
an order node. -/
private theorem isOrder_of_quotLinear {N : G.moduleSystem.strongLaminar.Node}
    (hN : G.moduleSystem.strongLaminar.laminarTree.IsInner N)
    (hcard : 3 ≤ Fintype.card (G.moduleSystem.ChildType N))
    (hLin : (G.moduleSystem.quotSystem N hN).IsLinear) :
    G.IsOrderNode N := by
  classical
  let H := G.quotDigraph N
  let n := Fintype.card (G.moduleSystem.ChildType N)
  rcases (G.moduleSystem.quotSystem N hN).isLinear_iff.1 hLin with ⟨hNotComp, e, hLinOrd⟩
  have hLinOrd' := (G.moduleSystem.quotSystem N hN).isLinearOrder_iff e |>.1 hLinOrd
  have hint_mod : ∀ a b : Fin n, a ≤ b →
      H.IsModule ((Finset.univ.filter fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b : Finset _) : Set _) :=
    fun a b hab ↦
      ((G.mem_quotSystem_iff_isModule hN _).1 ((hLinOrd' _).2 ⟨a, b, hab, rfl⟩)).2
  have hfwd_eq : ∀ i j : Fin n, i < j →
      (H.edge (e i) (e j) ↔ H.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)) ∧
      (H.edge (e j) (e i) ↔ H.edge (e ⟨1, by omega⟩) (e ⟨0, by omega⟩)) := by
    have hstep_r : ∀ i j : Fin n, (hi : i.1 + 1 < n) → i < j →
        (H.edge (e i) (e j) ↔ H.edge (e i) (e ⟨i.1 + 1, hi⟩)) ∧
        (H.edge (e j) (e i) ↔ H.edge (e ⟨i.1 + 1, hi⟩) (e i)) := fun i j hi hij ↦ by
      have hle : (⟨i.1 + 1, hi⟩ : Fin n) ≤ j := Fin.mk_le_mk.2 hij
      have hmod := (H.isModule_iff _).1 (hint_mod ⟨i.1 + 1, hi⟩ j hle)
      have hi_not : e i ∉ ((Finset.univ.filter fun x ↦
          (⟨i.1 + 1, hi⟩ : Fin n) ≤ e.symm x ∧ e.symm x ≤ j : Finset _) : Set _) := by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Fin.le_iff_val_le_val]
        omega
      have hmem1 : e ⟨i.1 + 1, hi⟩ ∈ ((Finset.univ.filter fun x ↦
          (⟨i.1 + 1, hi⟩ : Fin n) ≤ e.symm x ∧ e.symm x ≤ j : Finset _) : Set _) := by
        simp [hle]
      have hmem2 : e j ∈ ((Finset.univ.filter fun x ↦
          (⟨i.1 + 1, hi⟩ : Fin n) ≤ e.symm x ∧ e.symm x ≤ j : Finset _) : Set _) := by
        simp [hle]
      exact hmod hi_not hmem2 hmem1
    have hstep_l : ∀ i j : Fin n, (hj : 0 < j.1) → i < j →
        (H.edge (e i) (e j) ↔ H.edge (e ⟨j.1 - 1, by omega⟩) (e j)) ∧
        (H.edge (e j) (e i) ↔ H.edge (e j) (e ⟨j.1 - 1, by omega⟩)) := fun i j hj hij ↦ by
      have hle : i ≤ ⟨j.1 - 1, by omega⟩ := Fin.mk_le_mk.2 (by omega)
      have hmod := (H.isModule_iff _).1 (hint_mod i ⟨j.1 - 1, by omega⟩ hle)
      have hj_not : e j ∉ ((Finset.univ.filter fun x ↦
          i ≤ e.symm x ∧ e.symm x ≤ ⟨j.1 - 1, by omega⟩ : Finset _) : Set _) := by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply, Fin.le_iff_val_le_val]
        omega
      have hmem1 : e i ∈ ((Finset.univ.filter fun x ↦
          i ≤ e.symm x ∧ e.symm x ≤ ⟨j.1 - 1, by omega⟩ : Finset _) : Set _) := by
        simp [hle]
      have hmem2 : e ⟨j.1 - 1, by omega⟩ ∈ ((Finset.univ.filter fun x ↦
          i ≤ e.symm x ∧ e.symm x ≤ ⟨j.1 - 1, by omega⟩ : Finset _) : Set _) := by
        simp [hle]
      have hm := hmod hj_not hmem1 hmem2
      exact ⟨hm.2, hm.1⟩
    have hadj : ∀ k : ℕ, (hk : k + 1 < n) →
        (H.edge (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩) ↔
          H.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)) ∧
        (H.edge (e ⟨k + 1, hk⟩) (e ⟨k, by omega⟩) ↔
          H.edge (e ⟨1, by omega⟩) (e ⟨0, by omega⟩)) := fun k ↦ by
      induction k with
      | zero => intro _; exact ⟨Iff.rfl, Iff.rfl⟩
      | succ m ih =>
        intro hk
        have hm1 : m + 1 < n := by omega
        have hlt : (⟨m, by omega⟩ : Fin n) < ⟨m + 2, hk⟩ := Fin.mk_lt_mk.2 (by omega)
        have hr := hstep_r ⟨m, by omega⟩ ⟨m + 2, hk⟩ hm1 hlt
        have hl := hstep_l ⟨m, by omega⟩ ⟨m + 2, hk⟩ (by omega) hlt
        have hm_ih := ih hm1
        have hsub : (⟨m + 2 - 1, by omega⟩ : Fin n) = ⟨m + 1, hm1⟩ :=
          Fin.ext (show m + 2 - 1 = m + 1 by omega)
        rw [hsub] at hl
        exact ⟨hl.1.symm.trans (hr.1.trans hm_ih.1), hl.2.symm.trans (hr.2.trans hm_ih.2)⟩
    intro i j hij
    have hi : i.1 + 1 < n := by omega
    have hr := hstep_r i j hi hij
    have ha := hadj i.1 hi
    exact ⟨hr.1.trans ha.1, hr.2.trans ha.2⟩
  have hneq_pq : ¬ (H.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) ↔
      H.edge (e ⟨1, by omega⟩) (e ⟨0, by omega⟩)) := by
    intro hpq
    apply hNotComp
    refine (G.moduleSystem.quotSystem N hN).isComplete_iff.2 fun F hFne ↦ ?_
    refine (G.mem_quotSystem_iff_isModule hN F).2
      ⟨hFne, (H.isModule_iff _).2 fun x hx u v hu hv ↦ ?_⟩
    have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    have hall_iff : ∀ a b : G.moduleSystem.ChildType N, a ≠ b →
        (H.edge a b ↔ H.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)) := fun a b hab ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ hab (e.symm.injective h)) with hlt | hlt
      · simpa only [Equiv.apply_symm_apply] using (hfwd_eq (e.symm a) (e.symm b) hlt).1
      · simpa only [Equiv.apply_symm_apply] using
          (hfwd_eq (e.symm b) (e.symm a) hlt).2.trans hpq.symm
    exact ⟨(hall_iff x u hxu).trans (hall_iff x v hxv).symm,
      (hall_iff u x hxu.symm).trans (hall_iff v x hxv.symm).symm⟩
  have hiff_lt :
      (∀ x y : G.moduleSystem.ChildType N, H.edge x y ↔ e.symm x < e.symm y) ∨
      (∀ x y : G.moduleSystem.ChildType N, H.edge x y ↔ e.symm y < e.symm x) := by
    by_cases hp : H.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)
    · have hq : ¬ H.edge (e ⟨1, by omega⟩) (e ⟨0, by omega⟩) :=
        fun h ↦ hneq_pq ⟨fun _ ↦ h, fun _ ↦ hp⟩
      left; intro x y
      rcases lt_trichotomy (e.symm x) (e.symm y) with hlt | heq | hgt
      · exact ⟨fun _ ↦ hlt, fun _ ↦ by
          have h1 := (hfwd_eq (e.symm x) (e.symm y) hlt).1.2 hp
          simpa only [Equiv.apply_symm_apply] using h1⟩
      · have hxy : x = y := e.symm.injective heq
        subst hxy; exact ⟨fun h ↦ (H.loopless _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩
      · exact ⟨fun h ↦ by
          have h1 := (hfwd_eq (e.symm y) (e.symm x) hgt).2.1
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          exact (hq (h1 h)).elim, fun h ↦ (lt_asymm h hgt).elim⟩
    · have hq : H.edge (e ⟨1, by omega⟩) (e ⟨0, by omega⟩) := by
        by_contra h; exact hneq_pq ⟨fun h' ↦ (hp h').elim, fun h' ↦ (h h').elim⟩
      right; intro x y
      rcases lt_trichotomy (e.symm x) (e.symm y) with hlt | heq | hgt
      · exact ⟨fun h ↦ by
          have h1 := (hfwd_eq (e.symm x) (e.symm y) hlt).1.1
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
          exact (hp (h1 h)).elim, fun h ↦ (lt_asymm h hlt).elim⟩
      · have hxy : x = y := e.symm.injective heq
        subst hxy; exact ⟨fun h ↦ (H.loopless _ h).elim, fun h ↦ (lt_irrefl _ h).elim⟩
      · exact ⟨fun _ ↦ hgt, fun _ ↦ by
          have h1 := (hfwd_eq (e.symm y) (e.symm x) hgt).2.2 hq
          simpa only [Equiv.apply_symm_apply] using h1⟩
  refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_, fun c₁ c₂ c₃ hc₁ hc₂ hc₃ h12 h23 ↦ ?_⟩
  · let a : G.moduleSystem.ChildType N :=
      ⟨c₁, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₁⟩
    let b : G.moduleSystem.ChildType N :=
      ⟨c₂, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₂⟩
    have hab : e.symm a ≠ e.symm b := fun h ↦ hne (congrArg Subtype.val (e.symm.injective h))
    rw [← G.quotDigraph_edge N a b, ← G.quotDigraph_edge N b a]
    rcases hiff_lt with h | h
    · rw [h a b, h b a]; exact ⟨lt_asymm, fun hna ↦ lt_of_le_of_ne (le_of_not_gt hna) hab⟩
    · rw [h a b, h b a]; exact ⟨lt_asymm, fun hna ↦ lt_of_le_of_ne (le_of_not_gt hna) hab.symm⟩
  · let a : G.moduleSystem.ChildType N :=
      ⟨c₁, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₁⟩
    let b : G.moduleSystem.ChildType N :=
      ⟨c₂, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₂⟩
    let c : G.moduleSystem.ChildType N :=
      ⟨c₃, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc₃⟩
    rw [← G.quotDigraph_edge N a c]
    have h12' : H.edge a b := (G.quotDigraph_edge N a b).2 h12
    have h23' : H.edge b c := (G.quotDigraph_edge N b c).2 h23
    rcases hiff_lt with h | h
    · exact (h a c).2 (((h a b).1 h12').trans ((h b c).1 h23'))
    · exact (h a c).2 (((h b c).1 h23').trans ((h a b).1 h12'))

/-- Auxiliary lemma: any inner node with exactly 2 children is parallel, series, or order. -/
private theorem isParallel_or_series_or_order_of_card_eq_two
    {N : G.moduleSystem.strongLaminar.Node}
    (hN : G.moduleSystem.strongLaminar.laminarTree.IsInner N)
    (hcard_eq2 : Fintype.card (G.moduleSystem.ChildType N) = 2) :
    G.IsParallelNode N ∨ G.IsSeriesNode N ∨ G.IsOrderNode N := by
  classical
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.1 (by simpa using hcard_eq2 :
    (Finset.univ : Finset (G.moduleSystem.ChildType N)).card = 2)
  have hall2 : ∀ c : G.moduleSystem.strongLaminar.Node,
      G.moduleSystem.strongLaminar.laminarTree.IsChild c N → c = a.1 ∨ c = b.1 := fun c hc ↦ by
    let c' : G.moduleSystem.ChildType N :=
      ⟨c, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hc⟩
    have hm : c' ∈ ({a, b} : Finset _) := hpair ▸ Finset.mem_univ c'
    rcases Finset.mem_insert.1 hm with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.1 h))
  by_cases hab_e : G.quotEdge a.1 b.1
  · by_cases hba_e : G.quotEdge b.1 a.1
    · right; left
      refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
      rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hab_e
      · exact hba_e
      · exact (hne rfl).elim
    · right; right
      refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_, fun c₁ c₂ c₃ hc₁ hc₂ hc₃ h12 h23 ↦ ?_⟩
      · rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨fun _ ↦ hba_e, fun _ ↦ hab_e⟩
        · exact ⟨fun h ↦ (hba_e h).elim, fun h ↦ (h hab_e).elim⟩
        · exact (hne rfl).elim
      · rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl <;>
          rcases hall2 c₃ hc₃ with rfl | rfl
        all_goals first | exact (G.quotEdge_ne h12 rfl).elim | exact (G.quotEdge_ne h23 rfl).elim |
          exact (hba_e h12).elim | exact (hba_e h23).elim
  · by_cases hba_e : G.quotEdge b.1 a.1
    · right; right
      refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_, fun c₁ c₂ c₃ hc₁ hc₂ hc₃ h12 h23 ↦ ?_⟩
      · rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨fun h ↦ (hab_e h).elim, fun h ↦ (h hba_e).elim⟩
        · exact ⟨fun _ ↦ hab_e, fun _ ↦ hba_e⟩
        · exact (hne rfl).elim
      · rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl <;>
          rcases hall2 c₃ hc₃ with rfl | rfl
        all_goals first | exact (G.quotEdge_ne h12 rfl).elim | exact (G.quotEdge_ne h23 rfl).elim |
          exact (hab_e h12).elim | exact (hab_e h23).elim
    · left
      refine ⟨hN, fun c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
      rcases hall2 c₁ hc₁ with rfl | rfl <;> rcases hall2 c₂ hc₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hab_e
      · exact hba_e
      · exact (hne rfl).elim

/-- Disjoint-sum equivalence `↥A ⊕ ↥B ≃ ↥(A ∪ B)` for disjoint finsets `A, B`. -/
private def disjointUnionEquiv {α : Type u} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) : (↥(A : Set α) ⊕ ↥(B : Set α)) ≃ ↥((A ∪ B : Finset α) : Set α) where
  toFun
    | .inl x => ⟨x.1, Finset.mem_union_left B x.2⟩
    | .inr y => ⟨y.1, Finset.mem_union_right A y.2⟩
  invFun z :=
    if h : z.1 ∈ A then .inl ⟨z.1, h⟩
    else .inr ⟨z.1, (Finset.mem_union.1 z.2).resolve_left h⟩
  left_inv z := by
    cases z with
    | inl x => simp
    | inr y =>
      have hnot : y.1 ∉ A := Finset.disjoint_right.1 hdisj y.2
      simp [hnot]
  right_inv z := by by_cases h : z.1 ∈ A <;> simp [h]

private theorem disjointUnionEquiv_inl {α : Type u} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) (x : ↥(A : Set α)) :
    (disjointUnionEquiv hdisj (.inl x)).1 = x.1 := rfl

private theorem disjointUnionEquiv_inr {α : Type u} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) (y : ↥(B : Set α)) :
    (disjointUnionEquiv hdisj (.inr y)).1 = y.1 := rfl

/-- Exact characterization of finite nonempty directed cographs via their modular decomposition:
`G` is a directed cograph iff every inner node of its modular decomposition tree is parallel,
series, or order. -/
theorem isDirectedCograph_iff_modularQuotients :
    G.IsDirectedCograph ↔
      ∀ N : G.moduleSystem.strongLaminar.Node,
        G.moduleSystem.strongLaminar.laminarTree.IsInner N →
          G.IsParallelNode N ∨ G.IsSeriesNode N ∨ G.IsOrderNode N := by
  classical
  constructor
  · intro hG N hN
    have hcard2 : 2 ≤ Fintype.card (G.moduleSystem.ChildType N) := by
      have hge := G.moduleSystem.strongLaminar.obs_atLeastTwoChildren hN
      simpa only [Fintype.card_coe] using hge
    by_cases hcard3 : 3 ≤ Fintype.card (G.moduleSystem.ChildType N)
    · let rep : G.moduleSystem.ChildType N → V := fun c ↦
        (G.moduleSystem.strongLaminar.nonempty_of_mem c.1.1 c.1.2).choose
      have hrep_mem : ∀ c : G.moduleSystem.ChildType N, rep c ∈ c.1.1 := fun c ↦
        (G.moduleSystem.strongLaminar.nonempty_of_mem c.1.1 c.1.2).choose_spec
      have hrep_inj : Function.Injective rep := fun c₁ c₂ heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.1 (G.moduleSystem.children_disjoint hne)
          (hrep_mem c₁) (heq ▸ hrep_mem c₂)
      let eQ : (G.quotDigraph N).Iso (G.induce (Set.range rep)) :=
        { toEquiv := Equiv.ofInjective rep hrep_inj
          map_edge_iff := fun c₁ c₂ ↦ by
            rw [G.induce_edge, G.quotDigraph_edge_iff]
            change G.edge (rep c₁) (rep c₂) ↔ _
            constructor
            · intro hedge
              have hne : c₁ ≠ c₂ := fun h ↦ G.loopless _ (h ▸ hedge)
              refine ⟨hne, fun u hu v hv ↦ ?_⟩
              exact ((G.isModule_node c₁.1).edge_uniform (G.isModule_node c₂.1)
                (Finset.disjoint_coe.2 (G.moduleSystem.children_disjoint hne))
                (hrep_mem c₁) hu (hrep_mem c₂) hv).1 hedge
            · rintro ⟨_, hall⟩; exact hall _ (hrep_mem c₁) _ (hrep_mem c₂) }
      have hQcograph : (G.quotDigraph N).IsDirectedCograph :=
        .of_iso eQ.symm (hG.induce (Set.range rep))
      have hnt : Nontrivial (G.moduleSystem.ChildType N) :=
        Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      rcases hQcograph.exists_module_split hnt with ⟨M, hM, hMne, hMneU, hMc⟩
      let Mf : Finset (G.moduleSystem.ChildType N) := Finset.univ.filter fun c ↦ c ∈ M
      have hMfcoe : (Mf : Set (G.moduleSystem.ChildType N)) = M := by ext c; simp [Mf]
      have hMcfcoe : ((Mfᶜ : Finset _) : Set (G.moduleSystem.ChildType N)) = Mᶜ := by
        rw [Finset.coe_compl, hMfcoe]
      have hMf_ne : Mf.Nonempty := by
        rcases hMne with ⟨c, hc⟩; exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
      have hMcf_ne : Mfᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        apply hMneU; rw [← hMfcoe, h, Finset.coe_univ]
      have hNotPrime : ¬ (G.moduleSystem.quotSystem N hN).IsPrime := by
        intro hP
        have hP' := (G.moduleSystem.quotSystem N hN).isPrime_iff.1 hP
        have hsum : Mf.card + Mfᶜ.card = Fintype.card (G.moduleSystem.ChildType N) :=
          Finset.card_add_card_compl Mf
        have h1 : Mf ∈ (G.moduleSystem.quotSystem N hN).family :=
          (G.mem_quotSystem_iff_isModule hN Mf).2 ⟨hMf_ne, hMfcoe.symm ▸ hM⟩
        have h2 : Mfᶜ ∈ (G.moduleSystem.quotSystem N hN).family :=
          (G.mem_quotSystem_iff_isModule hN Mfᶜ).2 ⟨hMcf_ne, hMcfcoe.symm ▸ hMc⟩
        have hMf_neU : Mf ≠ Finset.univ := fun h ↦ hMneU (by rw [← hMfcoe, h, Finset.coe_univ])
        have hMcf_neU : Mfᶜ ≠ Finset.univ := by
          intro h; rw [Finset.compl_eq_univ_iff] at h
          rcases hMf_ne with ⟨c, hc⟩; exact absurd (h ▸ hc) (Finset.notMem_empty c)
        have hcard1 : Mf.card = 1 := (hP'.2 Mf h1).resolve_right hMf_neU
        have hcard2 : Mfᶜ.card = 1 := (hP'.2 Mfᶜ h2).resolve_right hMcf_neU
        omega
      rcases (G.moduleSystem.quotSystem N hN).thm_chein_habib_maurer
          hcard2 (G.moduleSystem.quotSystem_isPrimitive hN) with hC | hL | hP
      · rcases G.isParallel_or_isSeries_of_quotComplete hN hcard3 hC with hPar | hSer
        · exact Or.inl hPar
        · exact Or.inr (Or.inl hSer)
      · exact Or.inr (Or.inr (G.isOrder_of_quotLinear hN hcard3 hL))
      · exact (hNotPrime hP).elim
    · exact G.isParallel_or_series_or_order_of_card_eq_two hN (by omega)
  · intro hall
    have hind : ∀ k : ℕ, ∀ N : G.moduleSystem.strongLaminar.Node, N.1.card = k →
        (G.induce (N.1 : Set V)).IsDirectedCograph := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro N hk
        by_cases hleaf : G.moduleSystem.strongLaminar.laminarTree.IsLeaf N
        · rcases (G.moduleSystem.strongLaminar.isLeaf_laminarTree_iff N).1 hleaf with ⟨w, rfl⟩
          have : Subsingleton ↥((G.moduleSystem.strongLaminar.leafEmb w).1 : Set V) :=
            ⟨fun x y ↦ Subtype.ext ((Finset.mem_singleton.1 x.2).trans
              (Finset.mem_singleton.1 y.2).symm)⟩
          exact .of_subsingleton _
        · have hN : G.moduleSystem.strongLaminar.laminarTree.IsInner N :=
            G.moduleSystem.strongLaminar.laminarTree.isInner_iff.2 hleaf
          have hchild_cog : ∀ c : G.moduleSystem.ChildType N,
              (G.induce (c.1.1 : Set V)).IsDirectedCograph := fun c ↦ by
            have hlt : c.1.1.card < k := by
              rw [← hk]
              have hc := G.moduleSystem.childType_isChild c
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hc.desc, fun h ↦ hc.ne (Subtype.ext h)⟩)
            exact ih c.1.1.card hlt c.1 rfl
          have hN_eq : G.moduleSystem.childUnion N Finset.univ = N.1 :=
            G.moduleSystem.childUnion_univ hN
          have hdisj_ins : ∀ {c : G.moduleSystem.ChildType N}
              {I : Finset (G.moduleSystem.ChildType N)}, c ∉ I →
              Disjoint c.1.1 (G.moduleSystem.childUnion N I) := fun {c I} hc ↦
            Finset.disjoint_left.2 fun u huc huI ↦ by
              rcases (G.moduleSystem.mem_childUnion_iff I u).1 huI with ⟨d, hd, hud⟩
              exact Finset.disjoint_left.1
                (G.moduleSystem.children_disjoint (fun (h : c = d) ↦ hc (h ▸ hd))) huc hud
          rcases hall N hN with hPar | hSer | hOrd
          · have hfold : ∀ I : Finset (G.moduleSystem.ChildType N),
                (G.induce (G.moduleSystem.childUnion N I : Set V)).IsDirectedCograph := fun I ↦ by
              induction I using Finset.induction with
              | empty =>
                have : Subsingleton ↥((G.moduleSystem.childUnion N ∅ : Finset V) : Set V) := by
                  rw [G.moduleSystem.childUnion_empty]; simp
                exact .of_subsingleton _
              | @insert c I hc ihI =>
                have hdisj := hdisj_ins hc
                have hno : ∀ u ∈ c.1.1, ∀ v ∈ G.moduleSystem.childUnion N I,
                    ¬ G.edge u v ∧ ¬ G.edge v u := fun u hu v hv ↦ by
                  rcases (G.moduleSystem.mem_childUnion_iff I v).1 hv with ⟨d, hd, hvd⟩
                  have hcN := G.moduleSystem.childType_isChild c
                  have hdN := G.moduleSystem.childType_isChild d
                  have hne_val : c.1 ≠ d.1 := fun h ↦ hc ((Subtype.ext h) ▸ hd)
                  exact ⟨fun h ↦ hPar.2 c.1 d.1 hcN hdN hne_val
                      ((G.quotEdge_iff_exists c.1 d.1).2
                        ⟨hne_val, ⟨N, hcN, hdN⟩, u, hu, v, hvd, h⟩),
                    fun h ↦ hPar.2 d.1 c.1 hdN hcN hne_val.symm
                      ((G.quotEdge_iff_exists d.1 c.1).2
                        ⟨hne_val.symm, ⟨N, hdN, hcN⟩, v, hvd, u, hu, h⟩)⟩
                rw [G.moduleSystem.childUnion_insert c I]
                refine .of_iso ⟨disjointUnionEquiv hdisj, fun a b ↦ ?_⟩
                  (.disjointUnion (hchild_cog c) ihI)
                cases a with
                | inl x => cases b with
                  | inl y => simp [disjointUnionEquiv]
                  | inr y => simp [disjointUnionEquiv, hno x.1 x.2 y.1 y.2]
                | inr x => cases b with
                  | inl y => simp [disjointUnionEquiv, hno y.1 y.2 x.1 x.2]
                  | inr y => simp [disjointUnionEquiv]
            rw [← hN_eq]; exact hfold Finset.univ
          · have hfold : ∀ I : Finset (G.moduleSystem.ChildType N),
                (G.induce (G.moduleSystem.childUnion N I : Set V)).IsDirectedCograph := fun I ↦ by
              induction I using Finset.induction with
              | empty =>
                have : Subsingleton ↥((G.moduleSystem.childUnion N ∅ : Finset V) : Set V) := by
                  rw [G.moduleSystem.childUnion_empty]; simp
                exact .of_subsingleton _
              | @insert c I hc ihI =>
                have hdisj := hdisj_ins hc
                have hall' : ∀ u ∈ c.1.1, ∀ v ∈ G.moduleSystem.childUnion N I,
                    G.edge u v ∧ G.edge v u := fun u hu v hv ↦ by
                  rcases (G.moduleSystem.mem_childUnion_iff I v).1 hv with ⟨d, hd, hvd⟩
                  have hcN := G.moduleSystem.childType_isChild c
                  have hdN := G.moduleSystem.childType_isChild d
                  have hne_val : c.1 ≠ d.1 := fun h ↦ hc ((Subtype.ext h) ▸ hd)
                  exact ⟨G.quotEdge_edge (hSer.2 c.1 d.1 hcN hdN hne_val) hu hvd,
                    G.quotEdge_edge (hSer.2 d.1 c.1 hdN hcN hne_val.symm) hvd hu⟩
                rw [G.moduleSystem.childUnion_insert c I]
                refine .of_iso ⟨disjointUnionEquiv hdisj, fun a b ↦ ?_⟩
                  (.seriesJoin (hchild_cog c) ihI)
                cases a with
                | inl x => cases b with
                  | inl y => simp [disjointUnionEquiv]
                  | inr y => simp [disjointUnionEquiv, (hall' x.1 x.2 y.1 y.2).1]
                | inr x => cases b with
                  | inl y => simp [disjointUnionEquiv, (hall' y.1 y.2 x.1 x.2).2]
                  | inr y => simp [disjointUnionEquiv]
            rw [← hN_eq]; exact hfold Finset.univ
          · have hfold : ∀ m : ℕ, ∀ I : Finset (G.moduleSystem.ChildType N), I.card = m →
                (G.induce (G.moduleSystem.childUnion N I : Set V)).IsDirectedCograph := by
              intro m
              induction m with
              | zero =>
                intro I hI
                rw [Finset.card_eq_zero.1 hI]
                have : Subsingleton ↥((G.moduleSystem.childUnion N ∅ : Finset V) : Set V) := by
                  rw [G.moduleSystem.childUnion_empty]; simp
                exact .of_subsingleton _
              | succ m ihM =>
                intro I hI
                have hmin_exists : ∀ J : Finset (G.moduleSystem.ChildType N), J.Nonempty →
                    ∃ c ∈ J, ∀ d ∈ J, c ≠ d → G.quotEdge c.1 d.1 := fun J ↦ by
                  induction J using Finset.induction with
                  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
                  | @insert x J hx ihJ =>
                    intro _
                    by_cases hJne : J.Nonempty
                    · rcases ihJ hJne with ⟨c, hcJ, hcmin⟩
                      have hxc : x.1 ≠ c.1 := fun h ↦ hx ((Subtype.ext h) ▸ hcJ)
                      have hxN := G.moduleSystem.childType_isChild x
                      have hcN := G.moduleSystem.childType_isChild c
                      by_cases hq : G.quotEdge x.1 c.1
                      · refine ⟨x, Finset.mem_insert_self x J, fun d hd hxd ↦ ?_⟩
                        rcases Finset.mem_insert.1 hd with rfl | hdJ
                        · exact (hxd rfl).elim
                        · by_cases hdc : d = c
                          · exact hdc ▸ hq
                          · exact hOrd.2.2 x.1 c.1 d.1 hxN hcN (G.moduleSystem.childType_isChild d)
                              hq (hcmin d hdJ (Ne.symm hdc))
                      · have hcx : G.quotEdge c.1 x.1 :=
                          (hOrd.2.1 c.1 x.1 hcN hxN hxc.symm).2 hq
                        refine ⟨c, Finset.mem_insert_of_mem hcJ, fun d hd hcd ↦ ?_⟩
                        rcases Finset.mem_insert.1 hd with rfl | hdJ
                        · exact hcx
                        · exact hcmin d hdJ hcd
                    · rw [Finset.not_nonempty_iff_eq_empty] at hJne; subst hJne
                      exact ⟨x, Finset.mem_singleton_self x, fun d hd hxd ↦
                        (hxd (Finset.mem_singleton.1 hd).symm).elim⟩
                obtain ⟨c, hcI, hcmin⟩ := hmin_exists I (Finset.card_pos.1 (by omega))
                let I' := I.erase c
                have hI'card : I'.card = m := by
                  dsimp [I']; rw [Finset.card_erase_of_mem hcI, hI]; rfl
                have hdisj : Disjoint c.1.1 (G.moduleSystem.childUnion N I') :=
                  hdisj_ins (Finset.notMem_erase c I)
                have hdir : ∀ u ∈ c.1.1, ∀ v ∈ G.moduleSystem.childUnion N I',
                    G.edge u v ∧ ¬ G.edge v u := fun u hu v hv ↦ by
                  rcases (G.moduleSystem.mem_childUnion_iff I' v).1 hv with ⟨d, hd, hvd⟩
                  have hcd : c ≠ d := Ne.symm (Finset.ne_of_mem_erase hd)
                  have hq := hcmin d (Finset.mem_of_mem_erase hd) hcd
                  have hcN := G.moduleSystem.childType_isChild c
                  have hdN := G.moduleSystem.childType_isChild d
                  have hne_val : c.1 ≠ d.1 := fun h ↦ hcd (Subtype.ext h)
                  have hnq : ¬ G.quotEdge d.1 c.1 := (hOrd.2.1 c.1 d.1 hcN hdN hne_val).1 hq
                  exact ⟨G.quotEdge_edge hq hu hvd, fun hvu ↦ hnq
                    ((G.quotEdge_iff_exists d.1 c.1).2 ⟨hne_val.symm, ⟨N, hdN, hcN⟩,
                      v, hvd, u, hu, hvu⟩)⟩
                have hun : c.1.1 ∪ G.moduleSystem.childUnion N I' =
                    G.moduleSystem.childUnion N I := by
                  have hins : insert c I' = I := Finset.insert_erase hcI
                  rw [← hins, G.moduleSystem.childUnion_insert c I']
                rw [← hun]
                refine .of_iso ⟨disjointUnionEquiv hdisj, fun a b ↦ ?_⟩
                  (.orderComp (hchild_cog c) (ihM I' hI'card))
                cases a with
                | inl x => cases b with
                  | inl y => simp [disjointUnionEquiv]
                  | inr y => simp [disjointUnionEquiv, (hdir x.1 x.2 y.1 y.2).1]
                | inr x => cases b with
                  | inl y => simp [disjointUnionEquiv, (hdir y.1 y.2 x.1 x.2).2]
                  | inr y => simp [disjointUnionEquiv]
            rw [← hN_eq]; exact hfold Finset.univ.card Finset.univ rfl
    have hroot := hind G.moduleSystem.strongLaminar.laminarTree.root.1.card
      G.moduleSystem.strongLaminar.laminarTree.root rfl
    let eRoot : (G.induce (G.moduleSystem.strongLaminar.laminarTree.root.1 : Set V)).Iso G :=
      { toEquiv :=
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        map_edge_iff := fun _ _ ↦ by simp }
    exact .of_iso eRoot hroot

end CotreeCharacterization

end Digraph

/-! ### Exact Bridge to `PaperLib`'s `SimpleGraph.IsCograph` -/

/-- No inner node of an undirected graph's modular decomposition can be an order node. -/
theorem not_isOrderNode_ofSimpleGraph {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (N : (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.Node) :
    ¬ (Digraph.ofSimpleGraph G).IsOrderNode N := by
  intro hO
  let D := Digraph.ofSimpleGraph G
  have h2 := D.moduleSystem.strongLaminar.obs_atLeastTwoChildren hO.1
  have hcard : 2 ≤ Fintype.card (D.moduleSystem.ChildType N) := by
    simpa only [Fintype.card_coe] using h2
  have : Nontrivial (D.moduleSystem.ChildType N) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne (D.moduleSystem.ChildType N)
  have haN := D.moduleSystem.childType_isChild a
  have hbN := D.moduleSystem.childType_isChild b
  have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
  have hsymm : D.quotEdge a.1 b.1 ↔ D.quotEdge b.1 a.1 := by
    rw [D.quotEdge_iff, D.quotEdge_iff]
    exact ⟨fun ⟨_, ⟨p, hp1, hp2⟩, h⟩ ↦ ⟨hne.symm, ⟨p, hp2, hp1⟩,
        fun v hv u hu ↦ SimpleGraph.Adj.symm (h u hu v hv)⟩,
      fun ⟨_, ⟨p, hp1, hp2⟩, h⟩ ↦ ⟨hne, ⟨p, hp2, hp1⟩,
        fun u hu v hv ↦ SimpleGraph.Adj.symm (h v hv u hu)⟩⟩
  exact iff_not_self (hsymm.symm.trans (hO.2.1 a.1 b.1 haN hbN hne))

/-- Exact bridge between `PaperLib`'s undirected `SimpleGraph.IsCograph` and
`Digraph.IsDirectedCograph` on finite nonempty graphs. -/
theorem isCograph_iff_ofSimpleGraph_isDirectedCograph {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.IsCograph ↔ (Digraph.ofSimpleGraph G).IsDirectedCograph := by
  classical
  constructor
  · intro hG
    have hcot : G.IsCotree := hG.isCotree
    clear hG
    induction hcot with
    | of_subsingleton H => exact .of_subsingleton (Digraph.ofSimpleGraph H)
    | @sum V' W' G' H' _ _ ihG ihH =>
      let e : ((Digraph.ofSimpleGraph G').disjointUnion (Digraph.ofSimpleGraph H')).Iso
          (Digraph.ofSimpleGraph (G' ⊕g H')) :=
        ⟨Equiv.refl _, fun x y ↦ by cases x <;> cases y <;> simp⟩
      exact .of_iso e (.disjointUnion ihG ihH)
    | @join V' W' G' H' _ _ ihG ihH =>
      let e : ((Digraph.ofSimpleGraph G').seriesJoin (Digraph.ofSimpleGraph H')).Iso
          (Digraph.ofSimpleGraph (G'.join H')) :=
        ⟨Equiv.refl _, fun x y ↦ by
          cases x <;> cases y <;>
            simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
              SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl]⟩
      exact .of_iso e (.seriesJoin ihG ihH)
    | @of_iso V' W' G' H' e _ ih =>
      exact .of_iso (G := Digraph.ofSimpleGraph G') (H := Digraph.ofSimpleGraph H')
        ⟨e.toEquiv, fun _ _ ↦ e.map_adj_iff⟩ ih
  · intro hdir
    have : Fintype V := Fintype.ofFinite V
    let D := Digraph.ofSimpleGraph G
    have hall := D.isDirectedCograph_iff_modularQuotients.1 hdir
    have hind : ∀ k : ℕ, ∀ N : D.moduleSystem.strongLaminar.Node, N.1.card = k →
        (G.induce (N.1 : Set V)).IsCotree := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro N hk
        by_cases hleaf : D.moduleSystem.strongLaminar.laminarTree.IsLeaf N
        · rcases (D.moduleSystem.strongLaminar.isLeaf_laminarTree_iff N).1 hleaf with ⟨w, rfl⟩
          have : Subsingleton ↥((D.moduleSystem.strongLaminar.leafEmb w).1 : Set V) :=
            ⟨fun x y ↦ Subtype.ext ((Finset.mem_singleton.1 x.2).trans
              (Finset.mem_singleton.1 y.2).symm)⟩
          exact .of_subsingleton _
        · have hN : D.moduleSystem.strongLaminar.laminarTree.IsInner N :=
            D.moduleSystem.strongLaminar.laminarTree.isInner_iff.2 hleaf
          have hchild_cot : ∀ c : D.moduleSystem.ChildType N,
              (G.induce (c.1.1 : Set V)).IsCotree := fun c ↦ by
            have hlt : c.1.1.card < k := by
              rw [← hk]
              have hc := D.moduleSystem.childType_isChild c
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hc.desc, fun h ↦ hc.ne (Subtype.ext h)⟩)
            exact ih c.1.1.card hlt c.1 rfl
          have hN_eq : D.moduleSystem.childUnion N Finset.univ = N.1 :=
            D.moduleSystem.childUnion_univ hN
          have hdisj_ins : ∀ {c : D.moduleSystem.ChildType N}
              {I : Finset (D.moduleSystem.ChildType N)}, c ∉ I →
              Disjoint c.1.1 (D.moduleSystem.childUnion N I) := fun {c I} hc ↦
            Finset.disjoint_left.2 fun u huc huI ↦ by
              rcases (D.moduleSystem.mem_childUnion_iff I u).1 huI with ⟨d, hd, hud⟩
              exact Finset.disjoint_left.1
                (D.moduleSystem.children_disjoint (fun (h : c = d) ↦ hc (h ▸ hd))) huc hud
          rcases hall N hN with hPar | hSer | hOrd
          · have hfold : ∀ I : Finset (D.moduleSystem.ChildType N),
                (G.induce (D.moduleSystem.childUnion N I : Set V)).IsCotree := fun I ↦ by
              induction I using Finset.induction with
              | empty =>
                have : Subsingleton ↥((D.moduleSystem.childUnion N ∅ : Finset V) : Set V) := by
                  rw [D.moduleSystem.childUnion_empty]; simp
                exact .of_subsingleton _
              | @insert c I hc ihI =>
                have hdisj := hdisj_ins hc
                have hno : ∀ u ∈ c.1.1, ∀ v ∈ D.moduleSystem.childUnion N I, ¬ G.Adj u v :=
                  fun u hu v hv h ↦ by
                    rcases (D.moduleSystem.mem_childUnion_iff I v).1 hv with ⟨d, hd, hvd⟩
                    have hcN := D.moduleSystem.childType_isChild c
                    have hdN := D.moduleSystem.childType_isChild d
                    have hne_val : c.1 ≠ d.1 := fun h' ↦ hc ((Subtype.ext h') ▸ hd)
                    exact hPar.2 c.1 d.1 hcN hdN hne_val
                      ((D.quotEdge_iff_exists c.1 d.1).2
                        ⟨hne_val, ⟨N, hcN, hdN⟩, u, hu, v, hvd, h⟩)
                rw [D.moduleSystem.childUnion_insert c I]
                refine .of_iso ⟨Digraph.disjointUnionEquiv hdisj, fun {a b} ↦ ?_⟩
                  (.sum (hchild_cot c) ihI)
                cases a with
                | inl x => cases b with
                  | inl y => simp [Digraph.disjointUnionEquiv]
                  | inr y => simp [Digraph.disjointUnionEquiv, hno x.1 x.2 y.1 y.2]
                | inr x => cases b with
                  | inl y =>
                    simp only [SimpleGraph.induce_adj, SimpleGraph.sum_adj,
                      Digraph.disjointUnionEquiv_inr, Digraph.disjointUnionEquiv_inl]
                    exact ⟨fun h ↦ hno y.1 y.2 x.1 x.2 (SimpleGraph.Adj.symm h), False.elim⟩
                  | inr y => simp [Digraph.disjointUnionEquiv]
            rw [← hN_eq]; exact hfold Finset.univ
          · have hfold : ∀ I : Finset (D.moduleSystem.ChildType N),
                (G.induce (D.moduleSystem.childUnion N I : Set V)).IsCotree := fun I ↦ by
              induction I using Finset.induction with
              | empty =>
                have : Subsingleton ↥((D.moduleSystem.childUnion N ∅ : Finset V) : Set V) := by
                  rw [D.moduleSystem.childUnion_empty]; simp
                exact .of_subsingleton _
              | @insert c I hc ihI =>
                have hdisj := hdisj_ins hc
                have hall' : ∀ u ∈ c.1.1, ∀ v ∈ D.moduleSystem.childUnion N I, G.Adj u v :=
                  fun u hu v hv ↦ by
                    rcases (D.moduleSystem.mem_childUnion_iff I v).1 hv with ⟨d, hd, hvd⟩
                    have hcN := D.moduleSystem.childType_isChild c
                    have hdN := D.moduleSystem.childType_isChild d
                    have hne_val : c.1 ≠ d.1 := fun h' ↦ hc ((Subtype.ext h') ▸ hd)
                    exact D.quotEdge_edge (hSer.2 c.1 d.1 hcN hdN hne_val) hu hvd
                rw [D.moduleSystem.childUnion_insert c I]
                refine .of_iso ⟨Digraph.disjointUnionEquiv hdisj, fun {a b} ↦ ?_⟩
                  (.join (hchild_cot c) ihI)
                cases a with
                | inl x => cases b with
                  | inl y => simp [SimpleGraph.join_adj_inl, Digraph.disjointUnionEquiv]
                  | inr y => simp [SimpleGraph.join_adj_inl_inr, Digraph.disjointUnionEquiv,
                      hall' x.1 x.2 y.1 y.2]
                | inr x => cases b with
                  | inl y => simp [SimpleGraph.join_adj_inr_inl, Digraph.disjointUnionEquiv,
                      SimpleGraph.Adj.symm (hall' y.1 y.2 x.1 x.2)]
                  | inr y => simp [SimpleGraph.join_adj_inr, Digraph.disjointUnionEquiv]
            rw [← hN_eq]; exact hfold Finset.univ
          · exact (not_isOrderNode_ofSimpleGraph G N hOrd).elim
    have hroot := hind D.moduleSystem.strongLaminar.laminarTree.root.1.card
      D.moduleSystem.strongLaminar.laminarTree.root rfl
    let eRoot : G.induce (D.moduleSystem.strongLaminar.laminarTree.root.1 : Set V) ≃g G :=
      { toEquiv :=
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (SimpleGraph.IsCotree.of_iso eRoot hroot).isCograph

/-! ### Cotree Structure `(T, λ)` and Counting-Free MSO-Transduction (`cor:graphDecompositions`,
Item 2) -/

/-- Relation symbols for the cotree `(T, λ)` of a (directed) cograph (`main.tex:230`). -/
inductive CotreeRelSym : ℕ → Type
  /-- Tree descendant relation `desc(x, y)`. -/
  | desc : CotreeRelSym 2
  /-- Unary label for parallel (`⊕`) inner nodes. -/
  | isParallel : CotreeRelSym 1
  /-- Unary label for series (`⊗`) inner nodes. -/
  | isSeries : CotreeRelSym 1
  /-- Unary label for directed order (`▷`) inner nodes (empty on undirected cographs). -/
  | isOrder : CotreeRelSym 1
  /-- Strict linear order on children of each order node (empty on undirected cographs). -/
  | orderLt : CotreeRelSym 2

/-- Extended relational vocabulary `{desc, isParallel, isSeries, isOrder, orderLt}` for cotrees. -/
@[expose] def cotreeVocab : ExtVocab where
  Rel := CotreeRelSym
  SetPred := fun _ ↦ PEmpty

namespace Digraph

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)

/-- The canonical cotree `(T, λ)` of a finite nonempty (directed) cograph `G` (`main.tex:230`). -/
@[expose] noncomputable def cotreeStruct : ExtStructure.{u} cotreeVocab where
  Univ := G.moduleSystem.strongLaminar.Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => G.moduleSystem.strongLaminar.laminarTree.desc (xs 0) (xs 1)
    | .isParallel, xs => G.IsParallelNode (xs 0)
    | .isSeries, xs => G.IsSeriesNode (xs 0)
    | .isOrder, xs => G.IsOrderNode (xs 0)
    | .orderLt, xs =>
      G.quotEdge (xs 0) (xs 1) ∧
        ∃ p : G.moduleSystem.strongLaminar.Node,
          G.moduleSystem.strongLaminar.laminarTree.IsChild (xs 0) p ∧
          G.moduleSystem.strongLaminar.laminarTree.IsChild (xs 1) p ∧
          G.IsOrderNode p
  setPredMap P := nomatch P

/-- Exact reconstruction of a directed cograph `G` from its cotree `(T, λ)`. -/
theorem edge_iff_of_cotree (hG : G.IsDirectedCograph) {u v : V} (huv : u ≠ v) :
    G.edge u v ↔
      ∃ p c₁ c₂ : G.moduleSystem.strongLaminar.Node,
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ p ∧
        c₁ ≠ c₂ ∧
        G.moduleSystem.strongLaminar.laminarTree.desc
          (G.moduleSystem.strongLaminar.leafEmb u) c₁ ∧
        G.moduleSystem.strongLaminar.laminarTree.desc
          (G.moduleSystem.strongLaminar.leafEmb v) c₂ ∧
        (G.IsSeriesNode p ∨ (G.IsOrderNode p ∧ G.quotEdge c₁ c₂)) := by
  have hall := G.isDirectedCograph_iff_modularQuotients.1 hG
  constructor
  · intro huv_e
    obtain ⟨p, c₁, c₂, hc₁p, hc₂p, hne, huc₁, hvc₂⟩ := G.exists_lca_children huv
    have hq : G.quotEdge c₁ c₂ :=
      (G.quotEdge_iff_exists c₁ c₂).2 ⟨hne, ⟨p, hc₁p, hc₂p⟩, u, huc₁, v, hvc₂, huv_e⟩
    have hpInner : G.moduleSystem.strongLaminar.laminarTree.IsInner p :=
      G.moduleSystem.strongLaminar.laminarTree.isInner_iff_exists_child.2 ⟨c₁, hc₁p⟩
    refine ⟨p, c₁, c₂, hc₁p, hc₂p, hne,
      (G.moduleSystem.strongLaminar.desc_leafEmb_iff u c₁).2 huc₁,
      (G.moduleSystem.strongLaminar.desc_leafEmb_iff v c₂).2 hvc₂, ?_⟩
    rcases hall p hpInner with hPar | hSer | hOrd
    · exact (hPar.2 c₁ c₂ hc₁p hc₂p hne hq).elim
    · exact Or.inl hSer
    · exact Or.inr ⟨hOrd, hq⟩
  · rintro ⟨p, c₁, c₂, hc₁p, hc₂p, hne, hd₁, hd₂, hSer | ⟨_, hq⟩⟩
    · exact G.quotEdge_edge (hSer.2 c₁ c₂ hc₁p hc₂p hne)
        ((G.moduleSystem.strongLaminar.desc_leafEmb_iff u c₁).1 hd₁)
        ((G.moduleSystem.strongLaminar.desc_leafEmb_iff v c₂).1 hd₂)
    · exact G.quotEdge_edge hq
        ((G.moduleSystem.strongLaminar.desc_leafEmb_iff u c₁).1 hd₁)
        ((G.moduleSystem.strongLaminar.desc_leafEmb_iff v c₂).1 hd₂)

end Digraph

/-- Exact reconstruction of an undirected cograph `G : SimpleGraph V` from its cotree `(T, λ)`:
distinct vertices `u ≠ v` are adjacent iff their LCA in the cotree is labeled `isSeries`. -/
theorem adj_iff_of_cotree {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsCograph) {u v : V} (huv : u ≠ v) :
    G.Adj u v ↔
      ∃ p c₁ c₂ : (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.Node,
        (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
        (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.laminarTree.IsChild c₂ p ∧
        c₁ ≠ c₂ ∧
        (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.laminarTree.desc
          ((Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.leafEmb u) c₁ ∧
        (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.laminarTree.desc
          ((Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.leafEmb v) c₂ ∧
        (Digraph.ofSimpleGraph G).IsSeriesNode p := by
  have hdir := (isCograph_iff_ofSimpleGraph_isDirectedCograph G).1 hG
  rw [show G.Adj u v ↔ (Digraph.ofSimpleGraph G).edge u v from Iff.rfl,
    (Digraph.ofSimpleGraph G).edge_iff_of_cotree hdir huv]
  refine exists_congr fun p ↦ exists_congr fun c₁ ↦ exists_congr fun c₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ h.elim id fun ⟨hOrd, _⟩ ↦ (not_isOrderNode_ofSimpleGraph G p hOrd).elim, Or.inl⟩

/-! ### MSO-Interpretation from Modular Decomposition `(T, F)` to Cotree `(T, λ)` -/

private def cot_subtypeTopEquiv {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} L₁)
    (I : MSOInterpretation L₁ L₂) (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun x := ⟨x, by rw [hdom]; exact (MSOFormula.realize_top A ![x] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def cotRel {k : ℕ} (R : ModDecompRelSym 2) (i j : Fin k) : MSOFormula modDecompVocab k 0 :=
  .rel R ![i, j]

private theorem realize_cotRel (M : ExtStructure.{u} modDecompVocab) {k : ℕ}
    (R : ModDecompRelSym 2) (i j : Fin k) (w : Fin k → M.Univ) :
    (cotRel R i j).Realize M w Fin.elim0 ↔ M.relMap R ![w i, w j] := by
  have h : w ∘ ![i, j] = ![w i, w j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel M R ![i, j] w Fin.elim0).trans (by rw [h])

private def cotIsChild {k : ℕ} (i j : Fin k) : MSOFormula modDecompVocab k 0 :=
  .and (.and (cotRel .desc i j) (.not (.eq i j)))
    (.all (.imp (.and (cotRel .desc i.castSucc (Fin.last k))
      (cotRel .desc (Fin.last k) j.castSucc))
      (.or (.eq (Fin.last k) i.castSucc) (.eq (Fin.last k) j.castSucc))))

private def cotIsInner {k : ℕ} (i : Fin k) : MSOFormula modDecompVocab k 0 :=
  .ex (.and (cotRel .desc (Fin.last k) i.castSucc) (.not (.eq (Fin.last k) i.castSucc)))

private def cotIsParallelFormula : MSOFormula modDecompVocab 1 0 :=
  .and (cotIsInner (0 : Fin 1))
    (.all (.all
      (.imp (cotIsChild (1 : Fin 3) (0 : Fin 3))
        (.imp (cotIsChild (2 : Fin 3) (0 : Fin 3))
          (.imp (.not (.eq (1 : Fin 3) (2 : Fin 3)))
            (.not (cotRel .quotEdge 1 2)))))))

private def cotIsSeriesFormula : MSOFormula modDecompVocab 1 0 :=
  .and (cotIsInner (0 : Fin 1))
    (.all (.all
      (.imp (cotIsChild (1 : Fin 3) (0 : Fin 3))
        (.imp (cotIsChild (2 : Fin 3) (0 : Fin 3))
          (.imp (.not (.eq (1 : Fin 3) (2 : Fin 3)))
            (cotRel .quotEdge 1 2))))))

private def cotIsOrderAt {k : ℕ} (p : Fin k) : MSOFormula modDecompVocab k 0 :=
  .and (cotIsInner p)
    (.and
      (.all (.all
        (.imp (cotIsChild (Fin.last k).castSucc p.castSucc.castSucc)
          (.imp (cotIsChild (Fin.last (k + 1)) p.castSucc.castSucc)
            (.imp (.not (.eq (Fin.last k).castSucc (Fin.last (k + 1))))
              (.iff (cotRel .quotEdge (Fin.last k).castSucc (Fin.last (k + 1)))
                (.not (cotRel .quotEdge (Fin.last (k + 1)) (Fin.last k).castSucc))))))))
      (.all (.all (.all
        (.imp (cotIsChild (Fin.last k).castSucc.castSucc p.castSucc.castSucc.castSucc)
          (.imp (cotIsChild (Fin.last (k + 1)).castSucc p.castSucc.castSucc.castSucc)
            (.imp (cotIsChild (Fin.last (k + 2)) p.castSucc.castSucc.castSucc)
              (.imp (cotRel .quotEdge (Fin.last k).castSucc.castSucc (Fin.last (k + 1)).castSucc)
                (.imp (cotRel .quotEdge (Fin.last (k + 1)).castSucc (Fin.last (k + 2)))
                  (cotRel .quotEdge (Fin.last k).castSucc.castSucc (Fin.last (k + 2))))))))))))

private def cotOrderLtFormula : MSOFormula modDecompVocab 2 0 :=
  .and (cotRel .quotEdge 0 1)
    (.ex
      (.and (cotIsChild (0 : Fin 3) (2 : Fin 3))
        (.and (cotIsChild (1 : Fin 3) (2 : Fin 3))
          (cotIsOrderAt (2 : Fin 3)))))

private def modDecompToCotreeInterp : MSOInterpretation modDecompVocab cotreeVocab where
  domain := .top
  relFormula
    | .desc => .rel .desc _root_.id
    | .isParallel => cotIsParallelFormula
    | .isSeries => cotIsSeriesFormula
    | .isOrder => cotIsOrderAt (0 : Fin 1)
    | .orderLt => cotOrderLtFormula
  setPredFormula P := nomatch P

private theorem realize_cotIsChild_gen (M : ExtStructure.{u} modDecompVocab) {k : ℕ} (i j : Fin k)
    (w : Fin k → M.Univ) :
    (cotIsChild i j).Realize M w Fin.elim0 ↔
      (M.relMap .desc ![w i, w j] ∧ w i ≠ w j) ∧
      ∀ z : M.Univ, M.relMap .desc ![w i, z] ∧ M.relMap .desc ![z, w j] →
        z = w i ∨ z = w j := by
  simp only [cotIsChild, MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or, realize_cotRel,
    Fin.snoc_castSucc, Fin.snoc_last]

private theorem realize_cotIsInner_gen (M : ExtStructure.{u} modDecompVocab) {k : ℕ} (i : Fin k)
    (w : Fin k → M.Univ) :
    (cotIsInner i).Realize M w Fin.elim0 ↔
      ∃ z : M.Univ, M.relMap .desc ![z, w i] ∧ z ≠ w i := by
  simp only [cotIsInner, MSOFormula.realize_ex, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_eq, realize_cotRel, Fin.snoc_castSucc, Fin.snoc_last]

private theorem realize_cotIsChild {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) {k : ℕ} (i j : Fin k) (v : Fin k → G.modularDecompStruct.Univ) :
    (cotIsChild i j).Realize G.modularDecompStruct v Fin.elim0 ↔
      G.moduleSystem.strongLaminar.laminarTree.IsChild (v i) (v j) := by
  refine (realize_cotIsChild_gen G.modularDecompStruct i j v).trans ?_
  refine Iff.trans ?_ (G.moduleSystem.strongLaminar.laminarTree.isChild_iff).symm
  exact ⟨fun ⟨⟨hd, hne⟩, hm⟩ ↦ ⟨hne, hd, fun z h1 h2 ↦ hm z ⟨h1, h2⟩⟩,
    fun ⟨hne, hd, hm⟩ ↦ ⟨⟨hd, hne⟩, fun z ⟨h1, h2⟩ ↦ hm z h1 h2⟩⟩

private theorem realize_cotIsInner {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) {k : ℕ} (i : Fin k) (v : Fin k → G.modularDecompStruct.Univ) :
    (cotIsInner i).Realize G.modularDecompStruct v Fin.elim0 ↔
      G.moduleSystem.strongLaminar.laminarTree.IsInner (v i) := by
  refine (realize_cotIsInner_gen G.modularDecompStruct i v).trans ?_
  refine Iff.trans ?_ (G.moduleSystem.strongLaminar.laminarTree.isInner_iff_exists_properDesc).symm
  exact exists_congr fun _ ↦ G.moduleSystem.strongLaminar.laminarTree.properDesc_iff.symm

private theorem realize_cotIsOrderAt_gen (M : ExtStructure.{u} modDecompVocab) {k : ℕ} (p : Fin k)
    (w : Fin k → M.Univ) :
    (cotIsOrderAt p).Realize M w Fin.elim0 ↔
      (cotIsInner p).Realize M w Fin.elim0 ∧
      (∀ c₁ c₂ : M.Univ,
        (cotIsChild (Fin.last k).castSucc p.castSucc.castSucc).Realize M
          (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        (cotIsChild (Fin.last (k + 1)) p.castSucc.castSucc).Realize M
          (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        c₁ ≠ c₂ → (M.relMap .quotEdge ![c₁, c₂] ↔ ¬ M.relMap .quotEdge ![c₂, c₁])) ∧
      (∀ c₁ c₂ c₃ : M.Univ,
        (cotIsChild (Fin.last k).castSucc.castSucc p.castSucc.castSucc.castSucc).Realize M
          (Fin.snoc (Fin.snoc (Fin.snoc w c₁) c₂) c₃) Fin.elim0 →
        (cotIsChild (Fin.last (k + 1)).castSucc p.castSucc.castSucc.castSucc).Realize M
          (Fin.snoc (Fin.snoc (Fin.snoc w c₁) c₂) c₃) Fin.elim0 →
        (cotIsChild (Fin.last (k + 2)) p.castSucc.castSucc.castSucc).Realize M
          (Fin.snoc (Fin.snoc (Fin.snoc w c₁) c₂) c₃) Fin.elim0 →
        M.relMap .quotEdge ![c₁, c₂] → M.relMap .quotEdge ![c₂, c₃] →
        M.relMap .quotEdge ![c₁, c₃]) := by
  simp only [cotIsOrderAt, MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_imp,
    MSOFormula.realize_not, MSOFormula.realize_eq, MSOFormula.realize_iff, realize_cotRel,
    Fin.snoc_castSucc, Fin.snoc_last]

private theorem realize_cotIsOrderAt {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) {k : ℕ} (p : Fin k) (v : Fin k → G.modularDecompStruct.Univ) :
    (cotIsOrderAt p).Realize G.modularDecompStruct v Fin.elim0 ↔ G.IsOrderNode (v p) := by
  refine (realize_cotIsOrderAt_gen G.modularDecompStruct p v).trans ?_
  simp only [realize_cotIsInner, realize_cotIsChild, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem realize_cotIsParallel_gen (M : ExtStructure.{u} modDecompVocab)
    (w : Fin 1 → M.Univ) :
    cotIsParallelFormula.Realize M w Fin.elim0 ↔
      (cotIsInner (0 : Fin 1)).Realize M w Fin.elim0 ∧
      ∀ c₁ c₂ : M.Univ,
        (cotIsChild (1 : Fin 3) (0 : Fin 3)).Realize M (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        (cotIsChild (2 : Fin 3) (0 : Fin 3)).Realize M (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        c₁ ≠ c₂ → ¬ M.relMap .quotEdge ![c₁, c₂] := by
  simp only [cotIsParallelFormula, MSOFormula.realize_and, MSOFormula.realize_all,
    MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_eq, realize_cotRel]
  have h1 : ∀ c₁ c₂ : M.Univ, Fin.snoc (α := fun _ ↦ M.Univ)
      (Fin.snoc (α := fun _ ↦ M.Univ) w c₁) c₂ 1 = c₁ := fun _ _ ↦ rfl
  have h2 : ∀ c₁ c₂ : M.Univ, Fin.snoc (α := fun _ ↦ M.Univ)
      (Fin.snoc (α := fun _ ↦ M.Univ) w c₁) c₂ 2 = c₂ := fun _ _ ↦ rfl
  simp only [h1, h2]

private theorem realize_cotIsSeries_gen (M : ExtStructure.{u} modDecompVocab) (w : Fin 1 → M.Univ) :
    cotIsSeriesFormula.Realize M w Fin.elim0 ↔
      (cotIsInner (0 : Fin 1)).Realize M w Fin.elim0 ∧
      ∀ c₁ c₂ : M.Univ,
        (cotIsChild (1 : Fin 3) (0 : Fin 3)).Realize M (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        (cotIsChild (2 : Fin 3) (0 : Fin 3)).Realize M (Fin.snoc (Fin.snoc w c₁) c₂) Fin.elim0 →
        c₁ ≠ c₂ → M.relMap .quotEdge ![c₁, c₂] := by
  simp only [cotIsSeriesFormula, MSOFormula.realize_and, MSOFormula.realize_all,
    MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_eq, realize_cotRel]
  have h1 : ∀ c₁ c₂ : M.Univ, Fin.snoc (α := fun _ ↦ M.Univ)
      (Fin.snoc (α := fun _ ↦ M.Univ) w c₁) c₂ 1 = c₁ := fun _ _ ↦ rfl
  have h2 : ∀ c₁ c₂ : M.Univ, Fin.snoc (α := fun _ ↦ M.Univ)
      (Fin.snoc (α := fun _ ↦ M.Univ) w c₁) c₂ 2 = c₂ := fun _ _ ↦ rfl
  simp only [h1, h2]

private theorem realize_cotOrderLt_gen (M : ExtStructure.{u} modDecompVocab) (w : Fin 2 → M.Univ) :
    cotOrderLtFormula.Realize M w Fin.elim0 ↔
      M.relMap .quotEdge ![w 0, w 1] ∧
      ∃ p : M.Univ,
        (cotIsChild (0 : Fin 3) (2 : Fin 3)).Realize M (Fin.snoc w p) Fin.elim0 ∧
        (cotIsChild (1 : Fin 3) (2 : Fin 3)).Realize M (Fin.snoc w p) Fin.elim0 ∧
        (cotIsOrderAt (2 : Fin 3)).Realize M (Fin.snoc w p) Fin.elim0 := by
  simp only [cotOrderLtFormula, MSOFormula.realize_and, MSOFormula.realize_ex, realize_cotRel]

/-- Non-deterministic counting-free `MSO`-transduction `τ₂` from `{E}` to
`{desc, isParallel, isSeries, isOrder, orderLt}` mapping any finite nonempty (directed) cograph `G`
to its canonical cotree `(T, λ)` (`\label{cor:graphDecompositions}`, Item 2, `main.tex:230`). -/
def cotreeTransduction : MSOTransduction digraphVocab cotreeVocab :=
  modularDecompTransduction.comp (.single (.interpretation modDecompToCotreeInterp))

/-- **Corollary** (`\label{cor:graphDecompositions}`, Item 2, `main.tex:230`):
`cotreeTransduction` maps every finite nonempty directed cograph `G` to a nonempty set of outputs,
every one of which is isomorphic to the canonical cotree `(T, λ)` of `G`, whose inner nodes are
exhaustively labeled parallel, series, or order (completely recovering `G` via
`Digraph.edge_iff_of_cotree`). -/
theorem cor_graphDecompositions_cotree {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (hG : G.IsDirectedCograph) :
    (∀ N : G.moduleSystem.strongLaminar.Node,
      G.moduleSystem.strongLaminar.laminarTree.IsInner N →
        G.IsParallelNode N ∨ G.IsSeriesNode N ∨ G.IsOrderNode N) ∧
    (∃ C, cotreeTransduction.Relates G.toExtStructure C) ∧
    (∀ C, cotreeTransduction.Relates G.toExtStructure C →
      Nonempty (ExtIso G.cotreeStruct C)) := by
  refine ⟨G.isDirectedCograph_iff_modularQuotients.1 hG, ?_⟩
  have hmod := cor_graphDecompositions_modular G
  constructor
  · rcases hmod.1 with ⟨M, hM⟩
    refine ⟨modDecompToCotreeInterp.apply M, ?_⟩
    rw [cotreeTransduction, MSOTransduction.relates_comp]
    exact ⟨M, hM, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl)⟩
  · intro C hrel
    rw [cotreeTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨M, hM, hC⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hC
    subst hC
    rcases hmod.2 M hM with ⟨eIso⟩
    let eTop := cot_subtypeTopEquiv M modDecompToCotreeInterp rfl
    have hiso : ∀ {m : ℕ} (φ : MSOFormula modDecompVocab m 0)
        (xs : Fin m → G.moduleSystem.strongLaminar.Node),
        φ.Realize M (fun i ↦ eIso.toEquiv (xs i)) Fin.elim0 ↔
          φ.Realize G.modularDecompStruct xs Fin.elim0 := fun φ xs ↦ by
      have h0 := MSOFormula.realize_iff_of_iso eIso φ xs Fin.elim0
      have hE : (fun i : Fin 0 ↦ eIso.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
        funext i; exact i.elim0
      rw [hE] at h0; exact h0
    refine ⟨{
      toEquiv := eIso.toEquiv.trans eTop
      map_rel := fun R xs ↦ by
        cases R with
        | desc => exact eIso.map_rel .desc xs
        | isParallel =>
          change cotIsParallelFormula.Realize M (fun i ↦ eIso.toEquiv (xs i)) Fin.elim0 ↔
            G.IsParallelNode (xs 0)
          refine (hiso cotIsParallelFormula xs).trans
            ((realize_cotIsParallel_gen G.modularDecompStruct xs).trans ?_)
          refine and_congr (realize_cotIsInner G 0 xs) ?_
          simp only [realize_cotIsChild]
          have h0 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 0 = xs 0 :=
            fun _ _ ↦ rfl
          have h1 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 1 = a :=
            fun _ _ ↦ rfl
          have h2 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 2 = b :=
            fun _ _ ↦ rfl
          simp only [h0, h1, h2]; rfl
        | isSeries =>
          change cotIsSeriesFormula.Realize M (fun i ↦ eIso.toEquiv (xs i)) Fin.elim0 ↔
            G.IsSeriesNode (xs 0)
          refine (hiso cotIsSeriesFormula xs).trans
            ((realize_cotIsSeries_gen G.modularDecompStruct xs).trans ?_)
          refine and_congr (realize_cotIsInner G 0 xs) ?_
          simp only [realize_cotIsChild]
          have h0 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 0 = xs 0 :=
            fun _ _ ↦ rfl
          have h1 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 1 = a :=
            fun _ _ ↦ rfl
          have h2 : ∀ a b : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ)
                (Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs a) b 2 = b :=
            fun _ _ ↦ rfl
          simp only [h0, h1, h2]; rfl
        | isOrder =>
          change (cotIsOrderAt (0 : Fin 1)).Realize M (fun i ↦ eIso.toEquiv (xs i)) Fin.elim0 ↔
            G.IsOrderNode (xs 0)
          exact (hiso (cotIsOrderAt (0 : Fin 1)) xs).trans (realize_cotIsOrderAt G 0 xs)
        | orderLt =>
          change cotOrderLtFormula.Realize M (fun i ↦ eIso.toEquiv (xs i)) Fin.elim0 ↔ _
          refine (hiso cotOrderLtFormula xs).trans
            ((realize_cotOrderLt_gen G.modularDecompStruct xs).trans ?_)
          simp only [realize_cotIsChild, realize_cotIsOrderAt]
          have h0 : ∀ p : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs p 0 = xs 0 :=
            fun _ ↦ rfl
          have h1 : ∀ p : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs p 1 = xs 1 :=
            fun _ ↦ rfl
          have h2 : ∀ p : G.modularDecompStruct.Univ,
              Fin.snoc (α := fun _ ↦ G.modularDecompStruct.Univ) xs p 2 = p :=
            fun _ ↦ rfl
          simp only [h0, h1, h2]; rfl
      map_setPred := fun P _ ↦ nomatch P }⟩

/-- Undirected specialization of Item 2 of Corollary `cor:graphDecompositions` (`main.tex:230`) on
`PaperLib`'s `SimpleGraph.IsCograph`: `cotreeTransduction` outputs the canonical cotree `(T, λ)`
whose inner nodes are exhaustively labeled parallel or series (never order), recovering `G.Adj`
via `adj_iff_of_cotree`. -/
theorem cor_graphDecompositions_cotree_simple {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsCograph) :
    (∀ N : (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.Node,
      (Digraph.ofSimpleGraph G).moduleSystem.strongLaminar.laminarTree.IsInner N →
        (Digraph.ofSimpleGraph G).IsParallelNode N ∨ (Digraph.ofSimpleGraph G).IsSeriesNode N) ∧
    (∃ C, cotreeTransduction.Relates (simpleGraphExtStructure G) C) ∧
    (∀ C, cotreeTransduction.Relates (simpleGraphExtStructure G) C →
      Nonempty (ExtIso (Digraph.ofSimpleGraph G).cotreeStruct C)) := by
  have hc := cor_graphDecompositions_cotree (Digraph.ofSimpleGraph G)
    ((isCograph_iff_ofSimpleGraph_isDirectedCograph G).1 hG)
  refine ⟨fun N hN ↦ ?_, hc.2⟩
  rcases hc.1 N hN with hP | hS | hO
  · exact Or.inl hP
  · exact Or.inr hS
  · exact (not_isOrderNode_ofSimpleGraph G N hO).elim

end Papers.arxiv_2512_02617
