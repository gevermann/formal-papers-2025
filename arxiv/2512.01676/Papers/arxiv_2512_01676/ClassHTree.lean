module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Component Counter $h(D)$, Bridge-Tree Characterization, and Pure-$H_1$ Bounds

This module defines the $\mathcal{H}$-component counter `hCount` ($h(D)$), proves its basic
properties and cut-arc bounds, characterizes $\mathcal{H}$ as bridge trees of base SCCs, proves
SCC-replacement stability, and establishes counting and distance bounds for pure-$H_1$ members of
$\mathcal{H}$.

## Main declarations

- `hCount`, `hCount_def`, `hCount_eq_card_filter`, `hCount_of_isEmpty`, `hCount_iso`,
  `hCount_reverse`, `hCount_le_one_of_connected`, `hCount_eq_one_iff_of_connected`,
  `hCount_eq_one_of_inClassH`, `hCount_eq_zero_iff_of_connected`, `connected_induce_wcc`,
  `hCount_eq_sum_wcc`, `exists_arc_between_of_connected_wcc_induce_compl`,
  `hCount_induce_compl_le_arcCountBetween`, `sum_totalDegree_sub_induce_eq_arcCountBetween`.
- `inClassH_iff_scc_tree`, `inClassH_of_replace_scc`.
- `InClassH.forall_scc_iso_H1_of_no_transitive_triangle`,
  `InClassH.card_eq_three_mul_scc_of_all_H1`, `InClassH.arcCount_eq_of_all_H1`,
  `InClassH.card_totalDegree_eq_two_ge_of_all_H1`,
  `InClassH.dist_le_three_of_all_H1_of_card_scc_le_two`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  $h(D)$ definition and structural properties of $\mathcal{H}$ used in Claims A–P.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u v

/-! ### Private Helpers -/

section Helpers

private def isoToSimpleGraphInclusive {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, φ.injective.ne_iff,
      φ.map_rel_iff]

private def isoInduceUniv {V : Type u} (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun v := v.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; exact Digraph.induce_adj.symm

private def isoInduceOfEq {V : Type u} (D : Digraph V) {S T : Set V} (h : S = T) :
    (D.induce S).Iso (D.induce T) where
  toEquiv := Set.equivOfEq h
  map_rel_iff' := by intro _ _; subst h; rfl

private noncomputable def isoInduceImage {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) : (D.induce S).Iso (E.induce (φ '' S)) where
  toEquiv := Equiv.Set.image φ S φ.injective
  map_rel_iff' := by
    intro _ _; simp only [Digraph.induce_adj, Equiv.Set.image_apply]; exact φ.map_rel_iff

private noncomputable def isoInduceSubtypeImage {V : Type u} (D : Digraph V) (S : Set V)
    (T : Set S) : ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
  map_rel_iff' := by intro _ _; simp only [Digraph.induce_adj, Equiv.Set.image_apply]

private lemma isStronglyConnected_of_iso {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hE : E.IsStronglyConnected) : D.IsStronglyConnected := by
  intro a b
  have hback : ∀ {x y : W}, ReflTransGen E.Adj x y →
      ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
    intro _ _ hxy; induction hxy with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
  simpa using hback (hE (φ a) (φ b))

private lemma card_scc_eq_one_of_isStronglyConnected {V : Type u} {D : Digraph V} [Nonempty V]
    (h : D.IsStronglyConnected) : Nat.card D.SCC = 1 := by
  have hsub : Subsingleton D.SCC := ⟨fun C₁ C₂ ↦ by
    obtain ⟨a, rfl⟩ := D.toSCC_surjective C₁
    obtain ⟨b, rfl⟩ := D.toSCC_surjective C₂
    exact Digraph.toSCC_eq_iff.mpr ⟨h a b, h b a⟩⟩
  have : Nonempty D.SCC := ⟨D.toSCC (Classical.arbitrary V)⟩
  exact Nat.card_unique


private lemma reachable_toSimpleGraphInclusive_induce_val {V : Type u} {D : Digraph V} {S : Set V}
    {a b : S} (h : (D.induce S).toSimpleGraphInclusive.Reachable a b) :
    D.toSimpleGraphInclusive.Reachable a.1 b.1 := by
  obtain ⟨w⟩ := h; induction w with
  | nil => exact .refl _
  | cons hadj _ ih =>
    have hadj' : D.toSimpleGraphInclusive.Adj _ _ :=
      ⟨Subtype.coe_ne_coe.mpr hadj.1, hadj.2.elim (fun h ↦ .inl (Digraph.induce_adj.mp h))
        (fun h ↦ .inr (Digraph.induce_adj.mp h))⟩
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private lemma lift_reflTransGen_induce {V : Type u} {D : Digraph V} {S : Set V} {a b : S}
    (h : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mp hxy)

private lemma lift_pair_image_ncard {V : Type u} {S : Set V} (Q : Set (S × S)) :
    ((fun p : S × S ↦ (p.1.1, p.2.1)) '' Q).ncard = Q.ncard :=
  Set.ncard_image_of_injective _ fun _ _ h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end Helpers

/-! ### Section 5: Component Counter `hCount` and Cut-Arc Identities -/

section HCountSection

/-- The number `h(D)` of weakly connected components of `D` belonging to `InClassH`. -/
noncomputable def hCount {V : Type u} (D : Digraph V) : ℕ :=
  {W : D.WCC | InClassH (D.induce W.carrier)}.ncard

/-- Definitional unfolding of `hCount`. -/
lemma hCount_def {V : Type u} (D : Digraph V) :
    hCount D = {W : D.WCC | InClassH (D.induce W.carrier)}.ncard := by rfl

/-- On a finite type of components, `hCount D` equals the filtered cardinality over `D.WCC`. -/
theorem hCount_eq_card_filter {V : Type u} (D : Digraph V) [Fintype D.WCC]
    [DecidablePred fun W : D.WCC ↦ InClassH (D.induce W.carrier)] :
    hCount D = (Finset.univ.filter fun W : D.WCC ↦ InClassH (D.induce W.carrier)).card := by
  rw [hCount_def, ← Set.ncard_coe_finset]; congr 1; ext W; simp

/-- Every digraph on an empty vertex type has `hCount D = 0`. -/
@[simp] theorem hCount_of_isEmpty {V : Type u} [IsEmpty V] (D : Digraph V) : hCount D = 0 := by
  rw [hCount_def]
  have hempty : {W : D.WCC | InClassH (D.induce W.carrier)} = ∅ := by
    ext W; obtain ⟨v, _⟩ := W.carrier_nonempty; exact isEmptyElim v
  rw [hempty, Set.ncard_empty]

/-- Digraph isomorphism preserves `hCount` across universes. -/
theorem hCount_iso {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    hCount E = hCount D := by
  let g := isoToSimpleGraphInclusive φ
  let e : D.WCC ≃ E.WCC :=
    { toFun := fun C ↦ C.map g.toHom
      invFun := fun C ↦ C.map g.symm.toHom
      left_inv := fun C ↦ C.ind fun x ↦ by simp [g]
      right_inv := fun C ↦ C.ind fun x ↦ by simp [g] }
  have hcar : ∀ C : D.WCC, (e C).carrier = φ '' C.carrier := by
    intro C; obtain ⟨x, rfl⟩ := D.toWCC_surjective C; ext y; obtain ⟨z, rfl⟩ := φ.surjective y
    simp only [Digraph.WCC.mem_carrier, Set.mem_image, e]
    change E.toSimpleGraphInclusive.connectedComponentMk (φ z) =
        E.toSimpleGraphInclusive.connectedComponentMk (φ x) ↔ _
    rw [SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun hr ↦ ⟨z, SimpleGraph.ConnectedComponent.eq.mpr ((g.reachable_iff).mp hr), rfl⟩,
      fun ⟨w, hw, hwf⟩ ↦ g.reachable_iff.mpr (SimpleGraph.ConnectedComponent.eq.mp
        (φ.injective hwf ▸ hw))⟩
  have himg : e '' {C : D.WCC | InClassH (D.induce C.carrier)} =
      {C : E.WCC | InClassH (E.induce C.carrier)} := by
    ext C'; obtain ⟨C, rfl⟩ := e.surjective C'; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨C₀, hC₀, hEq⟩ ↦ (e.injective hEq) ▸ hC₀.iso
        ((isoInduceImage φ C₀.carrier).trans (isoInduceOfEq E (hcar C₀).symm)),
      fun hC ↦ ⟨C, hC.iso ((isoInduceImage φ C.carrier).trans (isoInduceOfEq E (hcar C).symm)).symm,
        rfl⟩⟩
  rw [hCount_def, hCount_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Arc reversal preserves `hCount`. -/
@[simp] theorem hCount_reverse {V : Type u} (D : Digraph V) : hCount D.reverse = hCount D := by
  let e : D.reverse.WCC ≃ D.WCC := D.wccReverseEquiv
  have himg : e '' {W : D.reverse.WCC | InClassH (D.reverse.induce W.carrier)} =
      {W : D.WCC | InClassH (D.induce W.carrier)} := by
    ext W'; obtain ⟨W, rfl⟩ := e.surjective W'; simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hiff : InClassH (D.induce (e W).carrier) ↔ InClassH (D.reverse.induce W.carrier) := by
      rw [D.carrier_wccReverseEquiv W, ← Digraph.reverse_induce, inClassH_reverse_iff]
    exact ⟨fun ⟨W₀, hW₀, hEq⟩ ↦ hiff.mpr (e.injective hEq ▸ hW₀), fun hW ↦ ⟨W, hiff.mp hW, rfl⟩⟩
  rw [hCount_def, hCount_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Every weakly connected digraph satisfies `hCount D ≤ 1`. -/
theorem hCount_le_one_of_connected {V : Type u} {D : Digraph V}
    (hc : D.toSimpleGraphInclusive.Connected) : hCount D ≤ 1 := by
  rw [hCount_def]
  have hsub : ({W : D.WCC | InClassH (D.induce W.carrier)} : Set D.WCC).Subsingleton := by
    intro W₁ _ W₂ _
    obtain ⟨u, rfl⟩ := D.toWCC_surjective W₁; obtain ⟨v, rfl⟩ := D.toWCC_surjective W₂
    exact Digraph.toWCC_eq_iff_reachable.mpr (hc.preconnected u v)
  have : Finite {W : D.WCC | InClassH (D.induce W.carrier)} := hsub.finite.to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mpr hsub

/-- A weakly connected digraph has `hCount D = 1` if and only if `InClassH D`. -/
theorem hCount_eq_one_iff_of_connected {V : Type u} {D : Digraph V}
    (hc : D.toSimpleGraphInclusive.Connected) : hCount D = 1 ↔ InClassH D := by
  obtain ⟨v₀⟩ := hc.nonempty
  have huniq : ∀ W : D.WCC, W = D.toWCC v₀ := fun W ↦ by
    obtain ⟨v, rfl⟩ := D.toWCC_surjective W
    exact Digraph.toWCC_eq_iff_reachable.mpr (hc.preconnected v v₀)
  have hcar : (D.toWCC v₀).carrier = Set.univ := by
    ext v; simp [Digraph.WCC.mem_carrier, huniq (D.toWCC v)]
  have hiff : InClassH (D.induce (D.toWCC v₀).carrier) ↔ InClassH D :=
    inClassH_iso_iff ((isoInduceOfEq D hcar).trans (isoInduceUniv D))
  rw [hCount_def]
  refine ⟨fun h1 ↦ ?_, fun hD ↦ ?_⟩
  · obtain ⟨W, hW⟩ := Set.nonempty_of_ncard_ne_zero (h1.symm ▸ Nat.one_ne_zero)
    exact hiff.mp (huniq W ▸ hW)
  · have hset : {W : D.WCC | InClassH (D.induce W.carrier)} = {D.toWCC v₀} := by
      ext W; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ huniq W, fun h ↦ h ▸ hiff.mpr hD⟩
    rw [hset, Set.ncard_singleton]

/-- Every digraph in `InClassH` has `hCount D = 1`. -/
theorem hCount_eq_one_of_inClassH {V : Type u} {D : Digraph V} (hD : InClassH D) :
    hCount D = 1 :=
  (hCount_eq_one_iff_of_connected hD.connected).mpr hD

/-- A weakly connected digraph has `hCount D = 0` if and only if `¬ InClassH D`. -/
theorem hCount_eq_zero_iff_of_connected {V : Type u} {D : Digraph V}
    (hc : D.toSimpleGraphInclusive.Connected) : hCount D = 0 ↔ ¬ InClassH D := by
  have hle := hCount_le_one_of_connected hc
  have h1 := hCount_eq_one_iff_of_connected hc
  exact ⟨fun h0 hD ↦ absurd (h0.symm.trans (h1.mpr hD)) Nat.zero_ne_one,
    fun hn ↦ by by_contra hne; exact hn (h1.mp (le_antisymm hle (Nat.pos_of_ne_zero hne)))⟩

/-- Every induced weakly connected component `D.induce W.carrier` is weakly connected. -/
theorem connected_induce_wcc {V : Type u} (D : Digraph V) (W : D.WCC) :
    (D.induce W.carrier).toSimpleGraphInclusive.Connected := by
  have : Nonempty W.carrier := W.carrier_nonempty.to_subtype
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨w⟩ := Digraph.toWCC_eq_iff_reachable.mp (a.2.trans b.2.symm)
  have hlift : ∀ {x y : V} (p : D.toSimpleGraphInclusive.Walk x y)
      (hx : x ∈ W.carrier) (hy : y ∈ W.carrier),
      (D.induce W.carrier).toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p; induction p with
    | nil => intro hx hy; exact .refl _
    | @cons x z y hadj _ ih =>
      intro hx hy
      have hz : z ∈ W.carrier := hadj.2.elim
        (Digraph.WCC.mem_carrier_of_adj_left hx) (Digraph.WCC.mem_carrier_of_adj_right hx)
      have hadj' : (D.induce W.carrier).toSimpleGraphInclusive.Adj ⟨x, hx⟩ ⟨z, hz⟩ :=
        ⟨fun h ↦ hadj.1 (congrArg Subtype.val h), hadj.2.elim
          (fun h ↦ .inl (Digraph.induce_adj.mpr h))
          (fun h ↦ .inr (Digraph.induce_adj.mpr h))⟩
      exact hadj'.reachable.trans (ih hz hy)
  exact hlift w a.2 b.2

/-- `hCount` decomposes additively over weakly connected components. -/
theorem hCount_eq_sum_wcc {V : Type u} (D : Digraph V) [Fintype D.WCC] :
    hCount D = ∑ W : D.WCC, hCount (D.induce W.carrier) := by
  classical
  have hterm : ∀ W : D.WCC,
      hCount (D.induce W.carrier) = if InClassH (D.induce W.carrier) then 1 else 0 := by
    intro W; have hc := connected_induce_wcc D W
    split_ifs with h
    · exact (hCount_eq_one_iff_of_connected hc).mpr h
    · exact (hCount_eq_zero_iff_of_connected hc).mpr h
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]; exact hCount_eq_card_filter D

/-- If `D` is weakly connected and `S` is nonempty, then every weakly connected component `W` of
`D.induce Sᶜ` is joined to `S` by at least one arc of `D`. -/
theorem exists_arc_between_of_connected_wcc_induce_compl {V : Type u} {D : Digraph V}
    (hc : D.toSimpleGraphInclusive.Connected) {S : Set V} (hS : S.Nonempty)
    (W : (D.induce Sᶜ).WCC) :
    ∃ u ∈ S, ∃ v : (Sᶜ : Set V), v ∈ W.carrier ∧ (D.Adj u v.1 ∨ D.Adj v.1 u) := by
  let T : Set V := Subtype.val '' W.carrier
  have hTne : T.Nonempty := W.carrier_nonempty.image Subtype.val
  have hTnu : T ≠ Set.univ := fun huniv ↦ by
    obtain ⟨s, hs⟩ := hS
    rcases (huniv.symm ▸ Set.mem_univ s : s ∈ T) with ⟨⟨_, hw⟩, _, rfl⟩; exact hw hs
  obtain ⟨_, ⟨v, hvW, rfl⟩, b, hb, hab⟩ :=
    Digraph.exists_adj_mem_notMem_of_preconnected hc.preconnected hTne hTnu
  have hbS : b ∈ S := by
    by_contra hbSc
    have hadj : (D.induce Sᶜ).Adj v ⟨b, hbSc⟩ ∨ (D.induce Sᶜ).Adj ⟨b, hbSc⟩ v :=
      hab.elim (fun h ↦ .inl (Digraph.induce_adj.mpr h)) (fun h ↦ .inr (Digraph.induce_adj.mpr h))
    exact hb ⟨⟨b, hbSc⟩, hadj.elim (Digraph.WCC.mem_carrier_of_adj_left hvW)
      (Digraph.WCC.mem_carrier_of_adj_right hvW), rfl⟩
  exact ⟨b, hbS, v, hvW, hab.symm⟩

/-- If `D` is weakly connected and `S` is nonempty, then `hCount (D.induce Sᶜ)` is at most the
number of arcs of `D` between `S` and `Sᶜ`. -/
theorem hCount_induce_compl_le_arcCountBetween {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hc : D.toSimpleGraphInclusive.Connected) {S : Finset V} (hS : S.Nonempty) :
    hCount (D.induce (S : Set V)ᶜ) ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  have : Fintype (D.induce (S : Set V)ᶜ).WCC := Fintype.ofFinite _
  let E : Finset (V × V) :=
    (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ Sᶜ) ∪
    (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∈ Sᶜ ∧ p.2 ∈ S)
  have hEcard : E.card ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Digraph.arcCountBetween_eq_card_filter, Digraph.arcCountBetween_eq_card_filter]
    refine Nat.add_le_add ?_ ?_ <;> refine Finset.card_le_card fun p hp ↦ ?_ <;>
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩
  have hchoose : ∀ W : (D.induce (S : Set V)ᶜ).WCC,
      ∃ p : V × V, p ∈ E ∧
        ((p.1 ∈ S ∧ ∃ h : p.2 ∈ (S : Set V)ᶜ, (⟨p.2, h⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.carrier) ∨
         (p.2 ∈ S ∧ ∃ h : p.1 ∈ (S : Set V)ᶜ, (⟨p.1, h⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.carrier)) :=
    fun W ↦ by
    obtain ⟨u, huS, v, hvW, huv | hvu⟩ := exists_arc_between_of_connected_wcc_induce_compl hc hS W
    · exact ⟨(u, v.1), Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, huS, Finset.mem_compl.mpr v.2⟩),
        .inl ⟨huS, v.2, hvW⟩⟩
    · exact ⟨(v.1, u), Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, Finset.mem_compl.mpr v.2, huS⟩),
        .inr ⟨huS, v.2, hvW⟩⟩
  choose f hfE hfW using hchoose
  have hfinj : Injective f := fun W₁ W₂ hEq ↦ by
    rcases hfW W₁ with ⟨h1S, h2c, hW₁⟩ | ⟨h2S, h1c, hW₁⟩ <;>
      rcases hfW W₂ with ⟨h1S', h2c', hW₂⟩ | ⟨h2S', h1c', hW₂⟩
    · exact hW₁.symm.trans ((Subtype.ext (congrArg Prod.snd hEq) :
        (⟨(f W₁).2, h2c⟩ : ((S : Set V)ᶜ : Set V)) = ⟨(f W₂).2, h2c'⟩) ▸ hW₂)
    · exact (h2c (hEq ▸ h2S')).elim
    · exact (h1c (hEq ▸ h1S')).elim
    · exact hW₁.symm.trans ((Subtype.ext (congrArg Prod.fst hEq) :
        (⟨(f W₁).1, h1c⟩ : ((S : Set V)ᶜ : Set V)) = ⟨(f W₂).1, h1c'⟩) ▸ hW₂)
  have hle_wcc : hCount (D.induce (S : Set V)ᶜ) ≤ Fintype.card (D.induce (S : Set V)ᶜ).WCC := by
    rw [hCount_eq_card_filter]; exact Finset.card_filter_le _ _
  exact hle_wcc.trans ((Finset.card_le_card_of_injOn f (fun W _ ↦ hfE W)
    fun _ _ _ _ h ↦ hfinj h).trans hEcard)

private lemma filter_sub_induce_split {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V)
    (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun w : (S : Set V) ↦ P w.1).card + #{w ∈ Sᶜ | P w} := by
  let A := Finset.univ.filter P
  have hsplit : A.card = (A.filter (· ∈ S)).card + (A.filter (· ∉ S)).card :=
    (Finset.card_filter_add_card_filter_not (s := A) (· ∈ S)).symm
  rw [show #{w : V | P w} = A.card from rfl, hsplit]; congr 1
  · refine Finset.card_bij (fun w hw ↦ (⟨w, (Finset.mem_filter.mp hw).2⟩ : (S : Set V)))
      (fun w hw ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, by simp [A, Finset.mem_filter.mp hw], rfl⟩)
  · congr 1; ext w; simp [A, and_comm]

/-- For any finite vertex subset `S`, summing the degree drops `d_D(v) - d_{D[S]}(v)` over `v ∈ S`
equals the total number of arcs of `D` between `S` and `Sᶜ`. -/
theorem sum_totalDegree_sub_induce_eq_arcCountBetween {V : Type u} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) :
    ∑ v : (S : Set V), (D.totalDegree v.1 - (D.induce (S : Set V)).totalDegree v) =
      D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  have hterm : ∀ v : (S : Set V),
      D.totalDegree v.1 - (D.induce (S : Set V)).totalDegree v =
        #{w ∈ Sᶜ | D.Adj v.1 w} + #{u ∈ Sᶜ | D.Adj u v.1} := fun v ↦ by
    have ho : D.outDegree v.1 = (D.induce (S : Set V)).outDegree v + #{w ∈ Sᶜ | D.Adj v.1 w} := by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      simpa [Digraph.induce_adj] using filter_sub_induce_split S (fun w ↦ D.Adj v.1 w)
    have hi : D.inDegree v.1 = (D.induce (S : Set V)).inDegree v + #{u ∈ Sᶜ | D.Adj u v.1} := by
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      simpa [Digraph.induce_adj] using filter_sub_induce_split S (fun u ↦ D.Adj u v.1)
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def, ho, hi]; omega
  simp_rw [hterm, Finset.sum_add_distrib, Digraph.arcCountBetween_eq_card_filter]
  congr 1
  · have hcoe : ∑ x : (S : Set V), #{w ∈ Sᶜ | D.Adj x.1 w} =
        ∑ v ∈ S, #{w ∈ Sᶜ | D.Adj v w} :=
      Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcoe, ← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ (p.1, p.2))
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hp ⊢
                     exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simp at hp; simp [hp], rfl⟩)
  · have hcoe : ∑ x : (S : Set V), #{u ∈ Sᶜ | D.Adj u x.1} =
        ∑ v ∈ S, #{u ∈ Sᶜ | D.Adj u v} :=
      Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcoe, ← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hp ⊢
                     exact ⟨⟨hp.2.1, hp.1⟩, hp.2.2⟩)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h)))
      (fun p hp ↦ ⟨⟨p.2, p.1⟩, by simp at hp; simp [hp], rfl⟩)

end HCountSection

/-! ### Section 6: Bridge-Tree Characterization, SCC Replacement, and Pure-`H1` Bounds -/

section TreeCharacterization

private lemma interSccArcCount_add_one_eq_card_scc {V : Type u} {D : Digraph V} (hD : InClassH D) :
    interSccArcCount D + 1 = Nat.card D.SCC := by
  induction hD with
  | of_iso_H1 h =>
    have hsc := isStronglyConnected_of_iso h.some H1_isStronglyConnected
    have : Nonempty _ := ⟨h.some.symm 0⟩
    rw [interSccArcCount_eq_zero_of_isStronglyConnected hsc,
      card_scc_eq_one_of_isStronglyConnected hsc]
  | of_iso_H2 h =>
    have hsc := isStronglyConnected_of_iso h.some H2_isStronglyConnected
    have : Nonempty _ := ⟨h.some.symm 0⟩
    rw [interSccArcCount_eq_zero_of_isStronglyConnected hsc,
      card_scc_eq_one_of_isStronglyConnected hsc]
  | of_iso_H3 h =>
    have hsc := isStronglyConnected_of_iso h.some H3_isStronglyConnected
    have : Nonempty _ := ⟨h.some.symm 0⟩
    rw [interSccArcCount_eq_zero_of_isStronglyConnected hsc,
      card_scc_eq_one_of_isStronglyConnected hsc]
  | @join V' D' S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂ ih₁ ih₂ =>
    have : Finite V' := (InClassH.join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂).finite
    have hcard : Nat.card D'.SCC =
        Nat.card (D'.induce S₁).SCC + Nat.card (D'.induce S₂).SCC := by
      rw [← Nat.card_sum]; exact (Nat.card_congr (bridgeSccEquiv hdisj hcov hu hcross)).symm
    rw [bridge_interSccArcCount_eq hdisj hcov hu hv huv hcross, hcard]; omega

/-- **Bridge-tree characterization of `InClassH`**: a finite digraph `D` belongs to `InClassH` if
and only if `D` is weakly connected, every strong component of `D` is isomorphic to `H1`, `H2`, or
`H3`, and `interSccArcCount D + 1 = Nat.card D.SCC`. -/
theorem inClassH_iff_scc_tree {V : Type u} [Finite V] {D : Digraph V} :
    InClassH D ↔
      D.toSimpleGraphInclusive.Connected ∧
      (∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1) ∨
        Nonempty ((D.induce C.carrier).Iso H2) ∨
        Nonempty ((D.induce C.carrier).Iso H3)) ∧
      interSccArcCount D + 1 = Nat.card D.SCC := by
  refine ⟨fun hD ↦ ⟨hD.connected, hD.scc_iso, interSccArcCount_add_one_eq_card_scc hD⟩, ?_⟩
  rintro ⟨hconn, hscc, hinter⟩
  have hmain : ∀ k : ℕ, ∀ {W : Type u} [Finite W] {E : Digraph W},
      Nat.card E.SCC = k → E.toSimpleGraphInclusive.Connected →
      (∀ C : E.SCC, Nonempty ((E.induce C.carrier).Iso H1) ∨
        Nonempty ((E.induce C.carrier).Iso H2) ∨
        Nonempty ((E.induce C.carrier).Iso H3)) →
      interSccArcCount E + 1 = Nat.card E.SCC → InClassH E := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro W _ E hk hEc hEscc hEinter; classical
      have : Fintype W := Fintype.ofFinite W
      have : Fintype E.SCC := Fintype.ofFinite E.SCC
      have hk_pos : 1 ≤ k := by omega
      by_cases hk1 : k = 1
      · have hcard1 : Fintype.card E.SCC = 1 := by simpa [Nat.card_eq_fintype_card, hk1] using hk
        have hsub : Subsingleton E.SCC := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        obtain ⟨v₀⟩ := hEc.nonempty; let C₀ := E.toSCC v₀
        have hcar : C₀.carrier = Set.univ := by
          ext x; simp [Digraph.SCC.mem_carrier, Subsingleton.elim (E.toSCC x) C₀]
        have ψ : E.Iso (E.induce C₀.carrier) :=
          ((isoInduceOfEq E hcar).trans (isoInduceUniv E)).symm
        rcases hEscc C₀ with h1 | h2 | h3
        · exact .of_iso_H1 ⟨ψ.trans h1.some⟩
        · exact .of_iso_H2 ⟨ψ.trans h2.some⟩
        · exact .of_iso_H3 ⟨ψ.trans h3.some⟩
      · have hk2 : 2 ≤ k := by omega
        have hnt : Nontrivial E.SCC :=
          Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card, hk]; omega)
        let G : SimpleGraph E.SCC := E.condensation.toSimpleGraphInclusive
        have hG_conn : G.Connected := by
          obtain ⟨w₀⟩ := hEc.nonempty; have : Nonempty E.SCC := ⟨E.toSCC w₀⟩
          refine ⟨fun C₁ C₂ ↦ ?_⟩
          obtain ⟨x, rfl⟩ := E.toSCC_surjective C₁; obtain ⟨y, rfl⟩ := E.toSCC_surjective C₂
          obtain ⟨w⟩ := hEc.preconnected x y; induction w with
          | nil => exact .refl _
          | @cons a b c hadj _ ihw =>
            by_cases heq : E.toSCC a = E.toSCC b
            · exact heq ▸ ihw
            · have hadj' : G.Adj (E.toSCC a) (E.toSCC b) :=
                ⟨heq, hadj.2.elim (fun hab ↦ .inl ⟨heq, a, b, rfl, rfl, hab⟩)
                  (fun hba ↦ .inr ⟨Ne.symm heq, b, a, rfl, rfl, hba⟩)⟩
              exact hadj'.reachable.trans ihw
        let I : Set (W × W) := {p | E.Adj p.1 p.2 ∧ E.toSCC p.1 ≠ E.toSCC p.2}
        let π : I → G.edgeSet := fun p ↦ ⟨s(E.toSCC p.1.1, E.toSCC p.1.2), by
          rw [SimpleGraph.mem_edgeSet]; exact ⟨p.2.2, .inl ⟨p.2.2, p.1.1, p.1.2, rfl, rfl, p.2.1⟩⟩⟩
        have hπ_surj : Surjective π := by
          rintro ⟨e, he⟩; induction e using Sym2.ind with
          | _ C₁ C₂ =>
            rw [SimpleGraph.mem_edgeSet] at he
            rcases he.2 with ⟨hne, a, b, rfl, rfl, hab⟩ | ⟨hne, a, b, rfl, rfl, hab⟩
            · exact ⟨⟨(a, b), hab, hne⟩, rfl⟩
            · exact ⟨⟨(a, b), hab, hne⟩, Subtype.ext Sym2.eq_swap⟩
        have hcard_le := Nat.card_le_card_of_surjective π hπ_surj
        have hI_eq : Nat.card I = interSccArcCount E := by
          rw [interSccArcCount_def, Nat.card_coe_set_eq]
        have hconn_lb := hG_conn.card_vert_le_card_edgeSet_add_one
        have hcard_eq : Nat.card G.edgeSet + 1 = Nat.card E.SCC := by omega
        have hI_eq_edge : Nat.card I = Nat.card G.edgeSet := by omega
        have : Fintype I := Fintype.ofFinite _
        have : Fintype G.edgeSet := Fintype.ofFinite _
        have hπ_bij : Bijective π := ⟨(Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hI_eq_edge))).mpr
          hπ_surj, hπ_surj⟩
        have hG_tree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hG_conn, hcard_eq⟩
        obtain ⟨L, hLdeg⟩ := hG_tree.exists_vert_degree_one_of_nontrivial
        have hGL_conn : (G.induce ({L}ᶜ : Set E.SCC)).Connected :=
          hG_conn.induce_compl_singleton_of_degree_eq_one hLdeg
        obtain ⟨N, hLN⟩ : ∃ N : E.SCC, G.Adj L N := by
          obtain ⟨N, hN⟩ := Finset.card_pos.mp
            (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := L), hLdeg]
                exact Nat.one_pos)
          exact ⟨N, (G.mem_neighborFinset L N).mp hN⟩
        have hL_uniq : ∀ C : E.SCC, G.Adj L C → C = N := fun C hLC ↦
          Finset.card_le_one.mp
            (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := L), hLdeg])
            _ ((G.mem_neighborFinset L C).mpr hLC) _ ((G.mem_neighborFinset L N).mpr hLN)
        obtain ⟨⟨⟨u, v⟩, huv, huv_ne⟩, hπuv⟩ := hπ_surj ⟨s(L, N), (G.mem_edgeSet).mpr hLN⟩
        have huv_sym : s(E.toSCC u, E.toSCC v) = s(L, N) := congrArg Subtype.val hπuv
        have huniq_arc : ∀ a b : W, E.Adj a b →
            ((a ∈ L.carrier ∧ b ∉ L.carrier) ∨ (a ∉ L.carrier ∧ b ∈ L.carrier)) →
            a = u ∧ b = v := by
          intro a b hab hside
          have hab_ne : E.toSCC a ≠ E.toSCC b := by
            rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact fun h ↦ hb (h.symm.trans ha)
            · exact fun h ↦ ha (h.trans hb)
          have hGab : G.Adj (E.toSCC a) (E.toSCC b) :=
            ⟨hab_ne, .inl ⟨hab_ne, a, b, rfl, rfl, hab⟩⟩
          have hs_eq : s(E.toSCC a, E.toSCC b) = s(L, N) := by
            rcases hside with ⟨ha, _⟩ | ⟨_, hb⟩
            · have haL : E.toSCC a = L := ha; rw [haL] at hGab ⊢; rw [hL_uniq _ hGab]
            · have hbL : E.toSCC b = L := hb; rw [hbL] at hGab ⊢
              rw [Sym2.eq_swap, hL_uniq _ hGab.symm]
          have hIeq : (⟨(a, b), hab, hab_ne⟩ : I) = ⟨(u, v), huv, huv_ne⟩ :=
            hπ_bij.1 (Subtype.ext (hs_eq.trans huv_sym.symm))
          exact Prod.mk.inj (congrArg Subtype.val hIeq)
        have hL_inH : InClassH (E.induce L.carrier) := by
          rcases hEscc L with h1 | h2 | h3
          exacts [.of_iso_H1 h1, .of_iso_H2 h2, .of_iso_H3 h3]
        have hLc_conn : (E.induce L.carrierᶜ).toSimpleGraphInclusive.Connected := by
          obtain ⟨N₀, hN₀⟩ := N.carrier_nonempty
          have : Nonempty (L.carrierᶜ : Set W) := ⟨⟨N₀, fun h ↦ hLN.ne (h.symm.trans hN₀)⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          have hreach_scc : ∀ {C : E.SCC} (hCL : C ≠ L) {x y : (L.carrierᶜ : Set W)},
              x.1 ∈ C.carrier → y.1 ∈ C.carrier →
              (E.induce L.carrierᶜ).toSimpleGraphInclusive.Reachable x y := by
            intro C hCL x y hx hy
            have hsc := Digraph.isStronglyConnected_induce_scc (D := E) C
            have hliftC : ∀ {p₁ p₂ : C.carrier},
                (E.induce C.carrier).toSimpleGraphInclusive.Reachable p₁ p₂ →
                (E.induce L.carrierᶜ).toSimpleGraphInclusive.Reachable
                  ⟨p₁.1, fun h ↦ hCL (p₁.2.symm.trans h)⟩
                  ⟨p₂.1, fun h ↦ hCL (p₂.2.symm.trans h)⟩ := by
              intro p₁ p₂ hr; obtain ⟨p⟩ := hr; induction p with
              | nil => exact .refl _
              | @cons q₁ q₂ _ hadj _ ihp =>
                have hadj' : (E.induce L.carrierᶜ).toSimpleGraphInclusive.Adj
                    ⟨q₁.1, fun h ↦ hCL (q₁.2.symm.trans h)⟩
                    ⟨q₂.1, fun h ↦ hCL (q₂.2.symm.trans h)⟩ := by
                  refine ⟨fun h ↦ hadj.1 (Subtype.ext
                    (congrArg (fun z : (L.carrierᶜ : Set W) ↦ z.1) h)), ?_⟩
                  rcases hadj.2 with h12 | h21
                  · have h12' : E.Adj q₁.1 q₂.1 := Digraph.induce_adj.mp h12
                    exact .inl (Digraph.induce_adj.mpr h12')
                  · have h21' : E.Adj q₂.1 q₁.1 := Digraph.induce_adj.mp h21
                    exact .inr (Digraph.induce_adj.mpr h21')
                exact hadj'.reachable.trans ihp
            exact hliftC (hsc.preconnected ⟨x.1, hx⟩ ⟨y.1, hy⟩)
          obtain ⟨p⟩ := hGL_conn.preconnected ⟨E.toSCC a.1, a.2⟩ ⟨E.toSCC b.1, b.2⟩
          have hwalk : ∀ {X Y : ({L}ᶜ : Set E.SCC)}
              (q : (G.induce ({L}ᶜ : Set E.SCC)).Walk X Y) {x y : (L.carrierᶜ : Set W)},
              x.1 ∈ X.1.carrier → y.1 ∈ Y.1.carrier →
              (E.induce L.carrierᶜ).toSimpleGraphInclusive.Reachable x y := by
            intro X Y q; induction q with
            | @nil X => intro x y hx hy; exact hreach_scc X.2 hx hy
            | @cons X Z Y hadj _ ihq =>
              intro x y hx hy
              have hadjG : G.Adj X.1 Z.1 := SimpleGraph.induce_adj.mp hadj
              have step : ∀ {r s : W} (hr : E.toSCC r = X.1) (hs : E.toSCC s = Z.1)
                  (hadjE : (E.induce L.carrierᶜ).toSimpleGraphInclusive.Adj
                    ⟨r, fun h ↦ X.2 (hr.symm.trans h)⟩ ⟨s, fun h ↦ Z.2 (hs.symm.trans h)⟩),
                  (E.induce L.carrierᶜ).toSimpleGraphInclusive.Reachable x y := by
                intro r s hr hs hadjE
                exact (hreach_scc X.2 (y := ⟨r, fun h ↦ X.2 (hr.symm.trans h)⟩) hx hr).trans
                  (hadjE.reachable.trans (ihq hs hy))
              rcases hadjG.2 with ⟨_, r, s, hr, hs, hrs⟩ | ⟨_, s, r, hs, hr, hsr⟩
              · exact step hr hs ⟨fun h ↦ hadjG.1 (hr.symm.trans
                    ((congrArg (fun z : (L.carrierᶜ : Set W) ↦ E.toSCC z.1) h).trans hs)),
                  .inl (Digraph.induce_adj.mpr hrs)⟩
              · exact step hr hs ⟨fun h ↦ hadjG.1 (hr.symm.trans
                    ((congrArg (fun z : (L.carrierᶜ : Set W) ↦ E.toSCC z.1) h).trans hs)),
                  .inr (Digraph.induce_adj.mpr hsr)⟩
          exact hwalk p rfl rfl
        have hL_card_scc : Nat.card (E.induce L.carrier).SCC = 1 := by
          have : Nonempty L.carrier := L.carrier_nonempty.to_subtype
          exact card_scc_eq_one_of_isStronglyConnected (Digraph.isStronglyConnected_induce_scc L)
        have hL_inter : interSccArcCount (E.induce L.carrier) = 0 :=
          interSccArcCount_eq_zero_of_isStronglyConnected (Digraph.isStronglyConnected_induce_scc L)
        rcases Sym2.eq_iff.mp huv_sym with ⟨huL, hvN⟩ | ⟨huN, hvL⟩
        · have hvLc : v ∈ L.carrierᶜ := fun h ↦ hLN.ne (h.symm.trans hvN)
          have hcross' : ∀ a b : W,
              ((a ∈ L.carrier ∧ b ∈ L.carrierᶜ) ∨ (a ∈ L.carrierᶜ ∧ b ∈ L.carrier)) →
              E.Adj a b → a = u ∧ b = v := fun a b hside hab ↦ huniq_arc a b hab hside
          have hcard_sum : Nat.card E.SCC =
              Nat.card (E.induce L.carrier).SCC + Nat.card (E.induce L.carrierᶜ).SCC := by
            rw [← Nat.card_sum]; exact (Nat.card_congr
              (bridgeSccEquiv disjoint_compl_right (Set.union_compl_self _) huL hcross')).symm
          have hinter_sum := bridge_interSccArcCount_eq disjoint_compl_right
            (Set.union_compl_self _) huL hvLc huv hcross'
          have hLc_scc : ∀ C : (E.induce L.carrierᶜ).SCC,
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H1) ∨
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H2) ∨
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H3) := by
            intro C
            obtain ⟨ψ⟩ := (bridge_scc_carrier_iso disjoint_compl_right
              (Set.union_compl_self _) huL hcross').2 C
            rcases hEscc (bridgeSccEquiv disjoint_compl_right
              (Set.union_compl_self _) huL hcross' (Sum.inr C)) with h1 | h2 | h3
            · exact .inl ⟨ψ.trans h1.some⟩
            · exact .inr (.inl ⟨ψ.trans h2.some⟩)
            · exact .inr (.inr ⟨ψ.trans h3.some⟩)
          exact .join L.carrier L.carrierᶜ disjoint_compl_right (Set.union_compl_self _)
            u v huL hvLc huv hcross' hL_inH
            (ih (Nat.card (E.induce L.carrierᶜ).SCC) (by omega) rfl hLc_conn hLc_scc (by omega))
        · have huLc : u ∈ L.carrierᶜ := fun h ↦ hLN.ne (h.symm.trans huN)
          have hcross' : ∀ a b : W,
              ((a ∈ L.carrierᶜ ∧ b ∈ L.carrier) ∨ (a ∈ L.carrier ∧ b ∈ L.carrierᶜ)) →
              E.Adj a b → a = u ∧ b = v := fun a b hside hab ↦ huniq_arc a b hab hside.symm
          have hcard_sum : Nat.card E.SCC =
              Nat.card (E.induce L.carrierᶜ).SCC + Nat.card (E.induce L.carrier).SCC := by
            rw [← Nat.card_sum]; exact (Nat.card_congr
              (bridgeSccEquiv disjoint_compl_left (Set.compl_union_self _) huLc hcross')).symm
          have hinter_sum := bridge_interSccArcCount_eq disjoint_compl_left
            (Set.compl_union_self _) huLc hvL huv hcross'
          have hLc_scc : ∀ C : (E.induce L.carrierᶜ).SCC,
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H1) ∨
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H2) ∨
              Nonempty (((E.induce L.carrierᶜ).induce C.carrier).Iso H3) := by
            intro C
            obtain ⟨ψ⟩ := (bridge_scc_carrier_iso disjoint_compl_left
              (Set.compl_union_self _) huLc hcross').1 C
            rcases hEscc (bridgeSccEquiv disjoint_compl_left
              (Set.compl_union_self _) huLc hcross' (Sum.inl C)) with h1 | h2 | h3
            · exact .inl ⟨ψ.trans h1.some⟩
            · exact .inr (.inl ⟨ψ.trans h2.some⟩)
            · exact .inr (.inr ⟨ψ.trans h3.some⟩)
          exact .join L.carrierᶜ L.carrier disjoint_compl_left (Set.compl_union_self _)
            u v huLc hvL huv hcross'
            (ih (Nat.card (E.induce L.carrierᶜ).SCC) (by omega) rfl hLc_conn hLc_scc (by omega))
            hL_inH
  exact hmain (Nat.card D.SCC) rfl hconn hscc hinter

/-- **SCC replacement stability**: if `D.induce Sᶜ ∈ ℋ`, `C` is a strong component of `D.induce Sᶜ`,
every neighbor of `S` in `D` lies in `K = C ∪ S`, and `D.induce K` is isomorphic to `H1`, `H2`, or
`H3`, then `D ∈ ℋ`. -/
theorem inClassH_of_replace_scc {V : Type u} [Finite V] {D : Digraph V} {S : Set V}
    (hD' : InClassH (D.induce Sᶜ)) (C : (D.induce Sᶜ).SCC)
    (hno : ∀ a ∈ S, ∀ b : V, b ∉ (Subtype.val '' C.carrier ∪ S) → ¬ D.Adj a b ∧ ¬ D.Adj b a)
    (hK : Nonempty ((D.induce (Subtype.val '' C.carrier ∪ S)).Iso H1) ∨
      Nonempty ((D.induce (Subtype.val '' C.carrier ∪ S)).Iso H2) ∨
      Nonempty ((D.induce (Subtype.val '' C.carrier ∪ S)).Iso H3)) :
    InClassH D := by
  let D' := D.induce Sᶜ
  let K : Set V := Subtype.val '' C.carrier ∪ S
  obtain ⟨c₀, hc₀⟩ := C.carrier_nonempty
  have hK_sc : (D.induce K).IsStronglyConnected := by
    rcases hK with h1 | h2 | h3
    · exact isStronglyConnected_of_iso h1.some H1_isStronglyConnected
    · exact isStronglyConnected_of_iso h2.some H2_isStronglyConnected
    · exact isStronglyConnected_of_iso h3.some H3_isStronglyConnected
  have hreach_K : ∀ {a b : V}, a ∈ K → b ∈ K → ReflTransGen D.Adj a b := fun ha hb ↦
    lift_reflTransGen_induce (hK_sc ⟨_, ha⟩ ⟨_, hb⟩)
  have hreach_C : ∀ {a b : (Sᶜ : Set V)}, a ∈ C.carrier → b ∈ C.carrier →
      ReflTransGen D'.Adj a b := fun ha hb ↦ Digraph.SCC.reflTransGen_of_mem_carrier ha hb
  have hwalk : ∀ {a b : V}, ReflTransGen D.Adj a b →
      (∀ (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ), ReflTransGen D'.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∧
      (∀ (ha : a ∈ Sᶜ), b ∈ S → ReflTransGen D'.Adj ⟨a, ha⟩ c₀) := by
    intro a b hab; induction hab with
    | refl => exact ⟨fun _ _ ↦ .refl, fun ha ha' ↦ (ha ha').elim⟩
    | @tail x y _ hxy ih =>
      rcases ih with ⟨ih_cc, ih_cS⟩
      by_cases hx : x ∈ S
      · refine ⟨fun ha hy ↦ ?_, fun ha _ ↦ ih_cS ha hx⟩
        have hyK : y ∈ K := by by_contra hny; exact (hno x hx y hny).1 hxy
        have hyC : (⟨y, hy⟩ : (Sᶜ : Set V)) ∈ C.carrier := by
          rcases hyK with ⟨⟨y', hy'⟩, hy'C, hy'eq⟩ | hyS
          · exact (Subtype.ext hy'eq : (⟨y', hy'⟩ : (Sᶜ : Set V)) = ⟨y, hy⟩) ▸ hy'C
          · exact (hy hyS).elim
        exact (ih_cS ha hx).trans (hreach_C hc₀ hyC)
      · refine ⟨fun ha hy ↦ (ih_cc ha hx).tail (Digraph.induce_adj.mpr hxy), fun ha hy ↦ ?_⟩
        have hxK : x ∈ K := by by_contra hnx; exact (hno y hy x hnx).2 hxy
        have hxC : (⟨x, hx⟩ : (Sᶜ : Set V)) ∈ C.carrier := by
          rcases hxK with ⟨⟨x', hx'⟩, hx'C, hx'eq⟩ | hxS
          · exact (Subtype.ext hx'eq : (⟨x', hx'⟩ : (Sᶜ : Set V)) = ⟨x, hx⟩) ▸ hx'C
          · exact (hx hxS).elim
        exact (ih_cc ha hx).trans (hreach_C hxC hc₀)
  have htoSCC_iff : ∀ {a b : (Sᶜ : Set V)},
      D.toSCC a.1 = D.toSCC b.1 ↔ D'.toSCC a = D'.toSCC b := by
    intro a b; rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hwalk h1).1 a.2 b.2, (hwalk h2).1 b.2 a.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨lift_reflTransGen_induce h1, lift_reflTransGen_induce h2⟩⟩
  have hS_scc : ∀ s ∈ S, D.toSCC s = D.toSCC c₀.1 := fun s hs ↦
    Digraph.toSCC_eq_iff.mpr
      ⟨hreach_K (.inr hs) (.inl ⟨c₀, hc₀, rfl⟩), hreach_K (.inl ⟨c₀, hc₀, rfl⟩) (.inr hs)⟩
  have hconn_D : D.toSimpleGraphInclusive.Connected := by
    have : Nonempty V := ⟨c₀.1⟩; have hD'c := hD'.connected
    have hto_c0 : ∀ x : V, D.toSimpleGraphInclusive.Reachable x c₀.1 := fun x ↦ by
      by_cases hx : x ∈ S
      · exact reachable_toSimpleGraphInclusive_induce_val
          (hK_sc.preconnected ⟨x, .inr hx⟩ ⟨c₀.1, .inl ⟨c₀, hc₀, rfl⟩⟩)
      · exact reachable_toSimpleGraphInclusive_induce_val (hD'c.preconnected ⟨x, hx⟩ c₀)
    exact ⟨fun x y ↦ (hto_c0 x).trans (hto_c0 y).symm⟩
  let e : D'.SCC ≃ D.SCC := by
    refine Equiv.ofBijective
      (fun C' ↦ Quotient.liftOn C' (fun x : (Sᶜ : Set V) ↦ D.toSCC x.1) fun a b h ↦
        htoSCC_iff.mpr (Digraph.toSCC_eq_iff.mpr
          ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
           Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)) ⟨?_, ?_⟩
    · intro C₁ C₂ hEq
      obtain ⟨a, rfl⟩ := D'.toSCC_surjective C₁; obtain ⟨b, rfl⟩ := D'.toSCC_surjective C₂
      exact htoSCC_iff.mp hEq
    · intro C₀; obtain ⟨x, rfl⟩ := D.toSCC_surjective C₀
      by_cases hx : x ∈ S
      · exact ⟨D'.toSCC c₀, (hS_scc x hx).symm⟩
      · exact ⟨D'.toSCC ⟨x, hx⟩, rfl⟩
  have heC_car : (e C).carrier = K := by
    have heC : e C = D.toSCC c₀.1 := by have : C = D'.toSCC c₀ := hc₀.symm; rw [this]; rfl
    ext x; rw [heC, Digraph.SCC.mem_carrier]; constructor
    · intro hx; by_cases hxS : x ∈ S
      · exact .inr hxS
      · exact .inl ⟨⟨x, hxS⟩, (htoSCC_iff.mp hx).trans hc₀, rfl⟩
    · rintro (⟨y, hyC, rfl⟩ | hxS)
      · exact htoSCC_iff.mpr (hyC.trans hc₀.symm)
      · exact hS_scc x hxS
  have heOther_car : ∀ C' : D'.SCC, C' ≠ C → (e C').carrier = Subtype.val '' C'.carrier := by
    intro C' hne; obtain ⟨a, rfl⟩ := D'.toSCC_surjective C'
    ext x; simp only [Digraph.SCC.mem_carrier, Set.mem_image, Subtype.exists]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hya, hyx⟩ ↦ hyx ▸ htoSCC_iff.mpr hya⟩
    have hxS : x ∉ S := fun hxS ↦
      hne ((htoSCC_iff.mp ((hS_scc x hxS).symm.trans hx)).symm.trans hc₀)
    exact ⟨x, hxS, htoSCC_iff.mp hx, rfl⟩
  have hscc_D : ∀ C₀ : D.SCC, Nonempty ((D.induce C₀.carrier).Iso H1) ∨
      Nonempty ((D.induce C₀.carrier).Iso H2) ∨ Nonempty ((D.induce C₀.carrier).Iso H3) := by
    intro C₀; obtain ⟨C', rfl⟩ := e.surjective C₀
    by_cases hC' : C' = C
    · subst hC'; have ψ : (D.induce (e C').carrier).Iso (D.induce K) := isoInduceOfEq D heC_car
      rcases hK with h1 | h2 | h3
      · exact .inl ⟨ψ.trans h1.some⟩
      · exact .inr (.inl ⟨ψ.trans h2.some⟩)
      · exact .inr (.inr ⟨ψ.trans h3.some⟩)
    · have ψ : (D.induce (e C').carrier).Iso (D'.induce C'.carrier) :=
        (isoInduceOfEq D (heOther_car C' hC')).trans (isoInduceSubtypeImage D Sᶜ C'.carrier).symm
      rcases hD'.scc_iso C' with h1 | h2 | h3
      · exact .inl ⟨ψ.trans h1.some⟩
      · exact .inr (.inl ⟨ψ.trans h2.some⟩)
      · exact .inr (.inr ⟨ψ.trans h3.some⟩)
  have hinter_D : interSccArcCount D = interSccArcCount D' := by
    rw [interSccArcCount_def, interSccArcCount_def]
    have himg : (fun p : (Sᶜ : Set V) × (Sᶜ : Set V) ↦ (p.1.1, p.2.1)) ''
        {p : (Sᶜ : Set V) × (Sᶜ : Set V) | D'.Adj p.1 p.2 ∧ D'.toSCC p.1 ≠ D'.toSCC p.2} =
        {p : V × V | D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2} := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists,
        Prod.mk.injEq]
      refine ⟨fun ⟨x, hx, y, hy, ⟨hxy, hne⟩, hxa, hyb⟩ ↦
          ⟨hxa ▸ hyb ▸ Digraph.induce_adj.mp hxy, fun h ↦ hne (htoSCC_iff.mp (hxa ▸ hyb ▸ h))⟩,
        fun ⟨hab, hne⟩ ↦ ?_⟩
      have haS : a ∉ S := fun haS ↦ by
        have hbK : b ∈ K := by by_contra hnb; exact (hno a haS b hnb).1 hab
        exact hne (Digraph.toSCC_eq_iff.mpr ⟨hreach_K (.inr haS) hbK, hreach_K hbK (.inr haS)⟩)
      have hbS : b ∉ S := fun hbS ↦ by
        have haK : a ∈ K := by by_contra hna; exact (hno b hbS a hna).2 hab
        exact hne (Digraph.toSCC_eq_iff.mpr ⟨hreach_K haK (.inr hbS), hreach_K (.inr hbS) haK⟩)
      exact ⟨a, haS, b, hbS,
        ⟨Digraph.induce_adj.mpr hab, fun h ↦ hne (htoSCC_iff.mpr h)⟩, rfl, rfl⟩
    rw [← himg, lift_pair_image_ncard
      {p : (Sᶜ : Set V) × (Sᶜ : Set V) | D'.Adj p.1 p.2 ∧ D'.toSCC p.1 ≠ D'.toSCC p.2}]
  have ⟨_, _, hD'inter⟩ := inClassH_iff_scc_tree.mp hD'
  exact inClassH_iff_scc_tree.mpr
    ⟨hconn_D, hscc_D, by rw [hinter_D, ← Nat.card_congr e]; exact hD'inter⟩

/-- If `H ∈ ℋ` contains no transitive triangle, then every strong component of `H` is isomorphic
to `H1`. -/
theorem InClassH.forall_scc_iso_H1_of_no_transitive_triangle {V : Type u} {D : Digraph V}
    (hD : InClassH D) (hnt : ∀ a b c : V, D.Adj a b → D.Adj b c → ¬ D.Adj a c) (C : D.SCC) :
    Nonempty ((D.induce C.carrier).Iso H1) := by
  rcases hD.scc_iso C with h1 | h2 | h3
  · exact h1
  · obtain ⟨φ⟩ := h2
    obtain ⟨a, b, c, hab, hbc, hac⟩ := H2_has_transitive_triangle
    exact (hnt (φ.symm a).1 (φ.symm b).1 (φ.symm c).1
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hab))
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hbc))
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hac))).elim
  · obtain ⟨φ⟩ := h3
    obtain ⟨a, b, c, hab, hbc, hac⟩ := H3_has_transitive_triangle
    exact (hnt (φ.symm a).1 (φ.symm b).1 (φ.symm c).1
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hab))
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hbc))
      (Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hac))).elim

/-- If every strong component of `H ∈ ℋ` is isomorphic to `H1`, then `|V(H)| = 3 * |H.SCC|`. -/
theorem InClassH.card_eq_three_mul_scc_of_all_H1 {V : Type u} [Fintype V] {D : Digraph V}
    (hH1 : ∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1)) :
    Fintype.card V = 3 * Nat.card D.SCC := by
  classical
  have : Fintype D.SCC := Fintype.ofFinite D.SCC
  rw [← Digraph.SCC.sum_card_finset (D := D), Nat.card_eq_fintype_card]
  have h3 : ∀ C : D.SCC, C.finset.card = 3 := fun C ↦ by
    obtain ⟨φ⟩ := hH1 C; have : Fintype C.carrier := Fintype.ofFinite _
    rw [Digraph.SCC.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  simp [h3, mul_comm]

/-- If every strong component of `H ∈ ℋ` is isomorphic to `H1`, then `|A(H)| + 1 = 4 * |H.SCC|`. -/
theorem InClassH.arcCount_eq_of_all_H1 {V : Type u} [Fintype V] {D : Digraph V}
    (hD : InClassH D) (hH1 : ∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1)) :
    D.arcCount + 1 = 4 * Nat.card D.SCC := by
  classical
  have : Fintype D.SCC := Fintype.ofFinite D.SCC
  have ⟨_, _, hinter⟩ := inClassH_iff_scc_tree.mp hD
  rw [arcCount_eq_sum_scc_add_interSccArcCount D]
  have h3 : ∀ C : D.SCC, (D.induce C.carrier).arcSet.ncard = 3 := fun C ↦ by
    obtain ⟨φ⟩ := hH1 C; have : Fintype C.carrier := Fintype.ofFinite _
    rw [← Digraph.arcCount_def, ← φ.arcCount_eq, H1_arcCount]
  simp only [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  omega

/-- If every strong component of `H ∈ ℋ` is isomorphic to `H1`, then `H` has at least
`|H.SCC| + 2` vertices of total degree `2`. -/
theorem InClassH.card_totalDegree_eq_two_ge_of_all_H1 {V : Type u} [Fintype V] {D : Digraph V}
    (hD : InClassH D) (hH1 : ∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1)) :
    Nat.card D.SCC + 2 ≤ {v : V | D.totalDegree v = 2}.ncard := by
  classical
  let A : Finset V := Finset.univ.filter fun v : V ↦ D.totalDegree v = 2
  let B : Finset V := Finset.univ.filter fun v : V ↦ ¬ D.totalDegree v = 2
  have hAB : A.card + B.card = Fintype.card V := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun v : V ↦ D.totalDegree v = 2)
  have hsum : 2 * A.card + 3 * B.card ≤ ∑ v : V, D.totalDegree v := by
    have hunion : A ∪ B = Finset.univ := by ext v; simp [A, B, em]
    rw [← hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    refine Nat.add_le_add ?_ ?_
    · calc 2 * A.card = ∑ _v ∈ A, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ A, D.totalDegree v :=
          Finset.sum_le_sum fun v hv ↦ ((Finset.mem_filter.mp hv).2).ge
    · calc 3 * B.card = ∑ _v ∈ B, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ B, D.totalDegree v := Finset.sum_le_sum fun v hv ↦ by
          have := hD.two_le_totalDegree v; have := (Finset.mem_filter.mp hv).2; omega
  rw [D.sum_totalDegree_eq_two_mul_arcCount] at hsum
  have := InClassH.card_eq_three_mul_scc_of_all_H1 hH1; have := hD.arcCount_eq_of_all_H1 hH1
  have hAeq : {v : V | D.totalDegree v = 2}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A]
  omega

/-- If every strong component of `H ∈ ℋ` is isomorphic to `H1` and `H` has at most `2` strong
components, then any two vertices of `H` are at undirected distance at most `3`. -/
theorem InClassH.dist_le_three_of_all_H1_of_card_scc_le_two {V : Type u} {D : Digraph V}
    (hD : InClassH D) (hH1 : ∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1))
    (hk : Nat.card D.SCC ≤ 2) (u v : V) : D.toSimpleGraphInclusive.dist u v ≤ 3 := by
  have hadjH1 : ∀ x y : Fin 3, x ≠ y → H1.Adj x y ∨ H1.Adj y x := fun x y _ ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [H1_adj]
  classical
  have hwithin : ∀ {a b : V}, D.toSCC a = D.toSCC b → D.toSimpleGraphInclusive.dist a b ≤ 1 := by
    intro a b hab
    by_cases hEq : a = b
    · subst hEq; simp
    · obtain ⟨φ⟩ := hH1 (D.toSCC a)
      have hne : φ ⟨a, rfl⟩ ≠ φ ⟨b, hab.symm⟩ :=
        fun h ↦ hEq (congrArg Subtype.val (φ.injective h))
      have hadj : D.toSimpleGraphInclusive.Adj a b := by
        refine ⟨hEq, ?_⟩
        rcases hadjH1 _ _ hne with h | h
        · exact .inl (Digraph.induce_adj.mp (φ.map_rel_iff.mp h))
        · exact .inr (Digraph.induce_adj.mp (φ.map_rel_iff.mp h))
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  by_cases huv : D.toSCC u = D.toSCC v
  · exact (hwithin huv).trans (by decide)
  · have : Finite V := hD.finite; have : Fintype D.SCC := Fintype.ofFinite D.SCC
    have hcov : ∀ C : D.SCC, C = D.toSCC u ∨ C = D.toSCC v := by
      intro C; by_contra h; push Not at h
      have h3 : 3 ≤ ({C, D.toSCC u, D.toSCC v} : Finset D.SCC).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [huv]
        · simp [h.1, h.2]
      have hle : ({C, D.toSCC u, D.toSCC v} : Finset D.SCC).card ≤ Nat.card D.SCC := by
        rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Digraph.exists_adj_mem_notMem_of_preconnected
      hD.connected.preconnected (S := (D.toSCC u).carrier) ⟨u, rfl⟩ fun huniv ↦ by
        have hvmem : v ∈ (D.toSCC u).carrier := huniv ▸ Set.mem_univ v
        exact huv hvmem.symm
    have h1 := hwithin ha.symm
    have hadj_ab : D.toSimpleGraphInclusive.Adj a b := ⟨fun h ↦ hb (h ▸ ha), hab⟩
    have h2 : D.toSimpleGraphInclusive.dist a b = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ab
    have h3 := hwithin ((hcov (D.toSCC b)).resolve_left hb)
    have := hD.connected.dist_triangle (u := u) (v := a) (w := v)
    have := hD.connected.dist_triangle (u := a) (v := b) (w := v)
    omega

end TreeCharacterization

end Papers.arxiv_2512_01676
