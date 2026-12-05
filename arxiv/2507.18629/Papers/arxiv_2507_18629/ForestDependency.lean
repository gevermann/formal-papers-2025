module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.TreeSpread
public import Papers.arxiv_2507_18629.LopsidedLocalLemma

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Forest Independence and Negative Dependency Graphs

This module formalizes the forest-disjointness independence and negative-dependency graph results
from Sections 5.1–5.2 of Pitchayut Saengrungkongka, *"On $t$-intersecting Families of Spanning
Trees"* (`arXiv:2507.18629v1`), under standard Lean axioms:

1. **Forest independence (`lem:forest_independent`)**: `FDisjoint` and
   `card_spanningTrees_sup_mul_eq` (with `ℝ` and `Measure.uniformOfFinset` forms).
2. **Forest negative dependency graph (`lem:dep_graph`)**: `forestDepGraph`,
   `card_spanningTrees_containing_sup_filter_mul_eq`,
   `card_spanningTrees_containing_sup_filter_mul_le`, and
   `isNegativeDependencyGraph_forestDepGraph`.
3. **Section 5.1 erratum witness for `\label{lem:dep_graph}`**:
   `exists_fDisjoint_depGraph_not_negativeDependency_fin_three` on `Fin 3`.

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`):

- `\label{lem:forest_independent}` (lines 710–757): `FDisjoint`,
  `card_spanningTrees_sup_mul_eq`, `card_spanningTrees_sup_mul_real_eq`,
  `prob_sup_eq_mul_of_fDisjoint`.
- `\label{lem:dep_graph}` (lines 758–801): `forestDepGraph`,
  `card_spanningTrees_containing_sup_filter_mul_le`, `isNegativeDependencyGraph_forestDepGraph`.

## Formalization Notes

- **`\label{lem:dep_graph}` (lines 764–766 of `arXiv:2507.18629v1`)**: defines
  $(i, j) \in E(G)$ iff $H_i$ and $H_j$ are $F$-disjoint, inverting the Erdős–Spencer condition
  (non-neighbors must be $F$-disjoint, so edges connect *non*-$F$-disjoint pairs). Witnessed on
  `Fin 3` by `exists_fDisjoint_depGraph_not_negativeDependency_fin_three`.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset MeasureTheory SimpleGraph

/-! ### 1. Forest Disjointness and Independence (`lem:forest_independent`) -/

section ForestIndependent

/-- Two graphs `H₁` and `H₂` are **`F`-disjoint** if no connected component of `F` contains
both a non-isolated vertex of `H₁` and a non-isolated vertex of `H₂`. -/
def FDisjoint {V : Type*} (F H₁ H₂ : SimpleGraph V) : Prop :=
  ∀ c : F.ConnectedComponent,
    ¬ ((∃ u ∈ c.supp, ∃ x, H₁.Adj u x) ∧ (∃ v ∈ c.supp, ∃ y, H₂.Adj v y))

/-- Definitional unfolding of `FDisjoint`. -/
theorem fDisjoint_def {V : Type*} (F H₁ H₂ : SimpleGraph V) :
    FDisjoint F H₁ H₂ =
      (∀ c : F.ConnectedComponent,
        ¬ ((∃ u ∈ c.supp, ∃ x, H₁.Adj u x) ∧ (∃ v ∈ c.supp, ∃ y, H₂.Adj v y))) := by
  rfl

/-- Simp characterization of `FDisjoint`. -/
@[simp, grind =]
theorem fDisjoint_iff {V : Type*} {F H₁ H₂ : SimpleGraph V} :
    FDisjoint F H₁ H₂ ↔
      ∀ c : F.ConnectedComponent,
        ¬ ((∃ u ∈ c.supp, ∃ x, H₁.Adj u x) ∧ (∃ v ∈ c.supp, ∃ y, H₂.Adj v y)) := by
  rfl

/-- Symmetry of `FDisjoint` in `H₁` and `H₂`. -/
theorem FDisjoint.symm {V : Type*} {F H₁ H₂ : SimpleGraph V} (h : FDisjoint F H₁ H₂) :
    FDisjoint F H₂ H₁ :=
  fun c ⟨h2, h1⟩ ↦ h c ⟨h1, h2⟩

/-- Every graph is `F`-disjoint from `⊥` on the right. -/
theorem fDisjoint_bot_right {V : Type*} (F H : SimpleGraph V) : FDisjoint F H ⊥ :=
  fun _ ⟨_, _, _, _, hadj⟩ ↦ hadj

/-- Every graph is `F`-disjoint from `⊥` on the left. -/
theorem fDisjoint_bot_left {V : Type*} (F H : SimpleGraph V) : FDisjoint F ⊥ H :=
  (fDisjoint_bot_right F H).symm

/-- `F`-disjointness distributes over finite joins `H₁ ⊔ H₂`. -/
theorem fDisjoint_sup_right {V : Type*} {F H H₁ H₂ : SimpleGraph V} :
    FDisjoint F H (H₁ ⊔ H₂) ↔ FDisjoint F H H₁ ∧ FDisjoint F H H₂ := by
  constructor
  · intro h
    refine ⟨fun c ⟨hH, v, hv, y, hadj⟩ ↦ h c ⟨hH, v, hv, y, Or.inl hadj⟩,
      fun c ⟨hH, v, hv, y, hadj⟩ ↦ h c ⟨hH, v, hv, y, Or.inr hadj⟩⟩
  · rintro ⟨h1, h2⟩ c ⟨hH, v, hv, y, hadj | hadj⟩
    · exact h1 c ⟨hH, v, hv, y, hadj⟩
    · exact h2 c ⟨hH, v, hv, y, hadj⟩

/-- `F`-disjointness distributes over `Finset.sup`. -/
theorem fDisjoint_finsetSup_right {V ι : Type*} {F H : SimpleGraph V} (J : Finset ι)
    (H' : ι → SimpleGraph V) :
    FDisjoint F H (J.sup H') ↔ ∀ j ∈ J, FDisjoint F H (H' j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih => rw [Finset.sup_insert, fDisjoint_sup_right, ih]; simp

/-- Downward monotonicity of `FDisjoint` in the right graph argument. -/
theorem FDisjoint.mono_right {V : Type*} {F H₁ H₂ H₂' : SimpleGraph V}
    (hle : H₂' ≤ H₂) (h : FDisjoint F H₁ H₂) : FDisjoint F H₁ H₂' :=
  fun c ⟨h1, v, hv, y, hadj⟩ ↦ h c ⟨h1, v, hv, y, hle hadj⟩

/-- Downward monotonicity of `FDisjoint` in the left graph argument. -/
theorem FDisjoint.mono_left {V : Type*} {F H₁ H₁' H₂ : SimpleGraph V}
    (hle : H₁' ≤ H₁) (h : FDisjoint F H₁ H₂) : FDisjoint F H₁' H₂ :=
  (h.symm.mono_right hle).symm

private lemma walk_support_mem_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) {x y : V} (p : G.Walk x y) (hx : x ∈ S) :
    ∀ z ∈ p.support, z ∈ S := by
  induction p with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | @cons a b c hab _ ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih ((hclosed a b hab).mp hx) z hz

private lemma isAcyclic_of_partition {V : Type*} {G G₁ G₂ : SimpleGraph V} {S : Set V}
    (hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S))
    (h1 : ∀ a b, a ∈ S → b ∈ S → G.Adj a b → G₁.Adj a b)
    (h2 : ∀ a b, a ∈ Sᶜ → b ∈ Sᶜ → G.Adj a b → G₂.Adj a b)
    (hG₁ : G₁.IsAcyclic) (hG₂ : G₂.IsAcyclic) : G.IsAcyclic := by
  intro v c hc
  by_cases hv : v ∈ S
  · have hz : ∀ z ∈ c.support, z ∈ S := walk_support_mem_of_closed hclosed c hv
    have hc_ind : (c.induce S hz).IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective
        (f := (Embedding.induce (G := G) S).toHom) (Embedding.induce (G := G) S).injective,
        Walk.map_induce]
      exact hc
    let hom : G.induce S →g G₁.induce S :=
      { toFun := id, map_rel' := fun {a b} hab ↦ h1 a.1 b.1 a.2 b.2 hab }
    exact (hG₁.induce S) _ ((Walk.isCycle_map_iff_of_injective (f := hom)
      Function.injective_id).mpr hc_ind)
  · have hc' : ∀ a b, G.Adj a b → (a ∈ Sᶜ ↔ b ∈ Sᶜ) :=
      fun a b hab ↦ not_congr (hclosed a b hab)
    have hz : ∀ z ∈ c.support, z ∈ Sᶜ := walk_support_mem_of_closed hc' c hv
    have hc_ind : (c.induce Sᶜ hz).IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective
        (f := (Embedding.induce (G := G) Sᶜ).toHom) (Embedding.induce (G := G) Sᶜ).injective,
        Walk.map_induce]
      exact hc
    let hom : G.induce Sᶜ →g G₂.induce Sᶜ :=
      { toFun := id, map_rel' := fun {a b} hab ↦ h2 a.1 b.1 a.2 b.2 hab }
    exact (hG₂.induce Sᶜ) _ ((Walk.isCycle_map_iff_of_injective (f := hom)
      Function.injective_id).mpr hc_ind)

private lemma reachable_iff_of_agreeOn {V : Type*} {K₁ K₂ : SimpleGraph V} {S : Set V}
    (h1 : ∀ a b, K₁.Adj a b → (a ∈ S ↔ b ∈ S))
    (h2 : ∀ a b, K₂.Adj a b → (a ∈ S ↔ b ∈ S))
    (hag : ∀ a b, a ∈ S → b ∈ S → (K₁.Adj a b ↔ K₂.Adj a b))
    {x : V} (hx : x ∈ S) (y : V) :
    K₁.Reachable x y ↔ K₂.Reachable x y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hb : b ∈ S := (h1 a b hab).mp hx
      exact ((hag a b hx hb).mp hab).reachable.trans (ih hb)
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hb : b ∈ S := (h2 a b hab).mp hx
      exact ((hag a b hx hb).mpr hab).reachable.trans (ih hb)

private lemma prod_and_sum_eq_of_agreeOn {V : Type*}
    {K₁ K₂ : SimpleGraph V} {S : Set V}
    (h1 : ∀ a b, K₁.Adj a b → (a ∈ S ↔ b ∈ S))
    (h2 : ∀ a b, K₂.Adj a b → (a ∈ S ↔ b ∈ S))
    (hag : ∀ a b, a ∈ S → b ∈ S → (K₁.Adj a b ↔ K₂.Adj a b))
    [Fintype K₁.ConnectedComponent] [Fintype K₂.ConnectedComponent] :
    (∏ c ∈ @Finset.filter K₁.ConnectedComponent (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
        (Classical.decPred _) Finset.univ, (c.supp.ncard : ℝ) =
      ∏ c ∈ @Finset.filter K₂.ConnectedComponent (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
        (Classical.decPred _) Finset.univ, (c.supp.ncard : ℝ)) ∧
    (∑ c ∈ @Finset.filter K₁.ConnectedComponent (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
        (Classical.decPred _) Finset.univ, ((c.supp.ncard : ℤ) - 1) =
      ∑ c ∈ @Finset.filter K₂.ConnectedComponent (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
        (Classical.decPred _) Finset.univ, ((c.supp.ncard : ℤ) - 1)) := by
  classical
  have hsupp_eq : ∀ (c : K₁.ConnectedComponent) (u : V), u ∈ c.supp → u ∈ S →
      (K₂.connectedComponentMk u).supp = c.supp := by
    intro c u huc huS
    obtain ⟨rfl⟩ : c = K₁.connectedComponentMk u :=
      ((ConnectedComponent.mem_supp_iff _ _).mp huc).symm
    ext y
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    simpa only [reachable_comm] using (reachable_iff_of_agreeOn h1 h2 hag huS y).symm
  let U₁ : Finset K₁.ConnectedComponent := Finset.univ.filter (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
  let U₂ : Finset K₂.ConnectedComponent := Finset.univ.filter (fun c ↦ ∃ u ∈ c.supp, u ∈ S)
  let pick : K₁.ConnectedComponent → V := fun c ↦
    if h : ∃ u ∈ c.supp, u ∈ S then h.choose else (c.nonempty_supp).some
  have hpick_spec : ∀ c ∈ U₁, pick c ∈ c.supp ∧ pick c ∈ S := fun c hc ↦ by
    have h : ∃ u ∈ c.supp, u ∈ S := (Finset.mem_filter.mp hc).2
    simpa only [pick, h, ↓reduceDIte] using h.choose_spec
  have hmap : ∀ c ∈ U₁, K₂.connectedComponentMk (pick c) ∈ U₂ := fun c hc ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, pick c, rfl, (hpick_spec c hc).2⟩
  have hinj : ∀ c₁ ∈ U₁, ∀ c₂ ∈ U₁,
      K₂.connectedComponentMk (pick c₁) = K₂.connectedComponentMk (pick c₂) → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have hs₁ := hpick_spec c₁ hc₁
    have hs₂ := hpick_spec c₂ hc₂
    have hreach₁ : K₁.Reachable (pick c₁) (pick c₂) :=
      (reachable_iff_of_agreeOn h1 h2 hag hs₁.2 _).mpr (ConnectedComponent.exact hEq)
    have hmk₁ : K₁.connectedComponentMk (pick c₁) = c₁ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hs₁.1
    have hmk₂ : K₁.connectedComponentMk (pick c₂) = c₂ :=
      (ConnectedComponent.mem_supp_iff _ _).mp hs₂.1
    exact hmk₁.symm.trans ((ConnectedComponent.sound hreach₁).trans hmk₂)
  have hsurj : ∀ d ∈ U₂, ∃ c, ∃ (_ : c ∈ U₁), K₂.connectedComponentMk (pick c) = d := by
    intro d hd
    obtain ⟨v, hvd, hvS⟩ := (Finset.mem_filter.mp hd).2
    have hmem : K₁.connectedComponentMk v ∈ U₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hvS⟩
    refine ⟨K₁.connectedComponentMk v, hmem, ?_⟩
    have hs := hpick_spec (K₁.connectedComponentMk v) hmem
    have hreach₂ : K₂.Reachable (pick (K₁.connectedComponentMk v)) v :=
      ((reachable_iff_of_agreeOn h1 h2 hag hvS _).mp
        ((ConnectedComponent.exact
          ((ConnectedComponent.mem_supp_iff (K₁.connectedComponentMk v) _).mp hs.1)).symm)).symm
    exact (ConnectedComponent.sound hreach₂).trans ((ConnectedComponent.mem_supp_iff _ _).mp hvd)
  have hval : ∀ c ∈ U₁, (K₂.connectedComponentMk (pick c)).supp = c.supp := fun c hc ↦
    let hs := hpick_spec c hc
    hsupp_eq c _ hs.1 hs.2
  refine ⟨Finset.prod_bij (fun c _ ↦ K₂.connectedComponentMk (pick c)) hmap hinj hsurj
      fun c hc ↦ by simp [hval c hc],
    Finset.sum_bij (fun c _ ↦ K₂.connectedComponentMk (pick c)) hmap hinj hsurj
      fun c hc ↦ by simp [hval c hc]⟩

/-- **`\label{lem:forest_independent}` (`ℝ` form)**: if `F` is acyclic and `H₁, H₂` are
`F`-disjoint, then `|𝒯ₙ[F ⊔ H₁ ⊔ H₂]| * |𝒯ₙ[F]| = |𝒯ₙ[F ⊔ H₁]| * |𝒯ₙ[F ⊔ H₂]|`. -/
theorem card_spanningTrees_sup_mul_real_eq {V : Type*} [Finite V] {F H₁ H₂ : SimpleGraph V}
    (hF : F.IsAcyclic) (hdisj : FDisjoint F H₁ H₂) :
    ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁ ⊔ H₂) ≤ T}.ncard : ℝ) *
        ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) =
      ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁) ≤ T}.ncard : ℝ) *
        ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₂) ≤ T}.ncard : ℝ) := by
  classical
  have _ := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | hV_ne
  · have h0 : ∀ G : SimpleGraph V, {T : SimpleGraph V | T.IsTree ∧ G ≤ T} = ∅ := fun G ↦ by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT _; exact isEmpty_iff.mp hV hT.connected.nonempty.some
    rw [h0 (F ⊔ H₁ ⊔ H₂), h0 F, h0 (F ⊔ H₁), h0 (F ⊔ H₂), Set.ncard_empty]
  have _ : Nonempty V := hV_ne
  by_cases h1 : (F ⊔ H₁).IsAcyclic
  · by_cases h2 : (F ⊔ H₂).IsAcyclic
    · let S : Set V := {u | ∃ w ∈ (F.connectedComponentMk u).supp, ∃ x, H₁.Adj w x}
      have hF_c : ∀ a b, F.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦ by
        simp only [S, Set.mem_ofPred_eq, ConnectedComponent.sound hab.reachable]
      have hH₁_in : ∀ a b, H₁.Adj a b → a ∈ S ∧ b ∈ S := fun a b hab ↦
        ⟨⟨a, rfl, b, hab⟩, ⟨b, rfl, a, hab.symm⟩⟩
      have hH₂_out : ∀ a b, H₂.Adj a b → a ∉ S ∧ b ∉ S := fun a b hab ↦
        ⟨fun ⟨w, hw, x, hwx⟩ ↦ hdisj (F.connectedComponentMk a) ⟨⟨w, hw, x, hwx⟩, a, rfl, b, hab⟩,
         fun ⟨w, hw, x, hwx⟩ ↦ hdisj (F.connectedComponentMk b)
          ⟨⟨w, hw, x, hwx⟩, b, rfl, a, hab.symm⟩⟩
      have hG₁_c : ∀ a b, (F ⊔ H₁).Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦ by
        rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with h | h
        · exact hF_c a b h
        · have := hH₁_in a b h; tauto
      have hG₂_c : ∀ a b, (F ⊔ H₂).Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦ by
        rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with h | h
        · exact hF_c a b h
        · have := hH₂_out a b h; tauto
      have hG₁₂_c : ∀ a b, (F ⊔ H₁ ⊔ H₂).Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦ by
        rcases (SimpleGraph.sup_adj _ _ _ _).mp hab with h | h
        · exact hG₁_c a b h
        · have := hH₂_out a b h; tauto
      have h12 : (F ⊔ H₁ ⊔ H₂).IsAcyclic := isAcyclic_of_partition hG₁₂_c
        (fun a b ha _ hab ↦ ((SimpleGraph.sup_adj _ _ _ _).mp hab).elim id
          fun h ↦ ((hH₂_out a b h).1 ha).elim)
        (fun a b ha _ hab ↦ ((SimpleGraph.sup_adj _ _ _ _).mp hab).elim
          (fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim Or.inl
            fun h' ↦ (ha (hH₁_in a b h').1).elim) Or.inr) h1 h2
      have hsplit : ∀ (K : SimpleGraph V) [Fintype K.ConnectedComponent],
          (∀ a b, K.Adj a b → (a ∈ S ↔ b ∈ S)) →
          (∏ c : K.ConnectedComponent, (c.supp.ncard : ℝ) =
            (∏ c ∈ Finset.univ.filter (fun c : K.ConnectedComponent ↦ ∃ u ∈ c.supp, u ∈ S),
              (c.supp.ncard : ℝ)) *
            (∏ c ∈ Finset.univ.filter (fun c : K.ConnectedComponent ↦ ∃ u ∈ c.supp, u ∈ Sᶜ),
              (c.supp.ncard : ℝ))) ∧
          (∑ c : K.ConnectedComponent, ((c.supp.ncard : ℤ) - 1) =
            (∑ c ∈ Finset.univ.filter (fun c : K.ConnectedComponent ↦ ∃ u ∈ c.supp, u ∈ S),
              ((c.supp.ncard : ℤ) - 1)) +
            (∑ c ∈ Finset.univ.filter (fun c : K.ConnectedComponent ↦ ∃ u ∈ c.supp, u ∈ Sᶜ),
              ((c.supp.ncard : ℤ) - 1))) := by
        intro K _ hK
        have hnot : ∀ c : K.ConnectedComponent,
            (¬ ∃ u ∈ c.supp, u ∈ S) ↔ ∃ u ∈ c.supp, u ∈ Sᶜ := fun c ↦ by
          refine ⟨fun hno ↦ let ⟨u, hu⟩ := c.nonempty_supp; ⟨u, hu, fun h ↦ hno ⟨u, hu, h⟩⟩,
            fun ⟨u, hu, huS⟩ ⟨v, hv, hvS⟩ ↦ ?_⟩
          obtain ⟨p⟩ := ConnectedComponent.reachable_of_mem_supp c hu hv
          exact huS (walk_support_mem_of_closed hK p.reverse hvS u (Walk.end_mem_support _))
        let U := (Finset.univ : Finset K.ConnectedComponent)
        have hp := (Finset.prod_filter_mul_prod_filter_not U
          (fun c ↦ ∃ u ∈ c.supp, u ∈ S) (fun c ↦ (c.supp.ncard : ℝ))).symm
        have hs := (Finset.sum_filter_add_sum_filter_not U
          (fun c ↦ ∃ u ∈ c.supp, u ∈ S) (fun c ↦ ((c.supp.ncard : ℤ) - 1))).symm
        simp only [hnot] at hp hs
        exact ⟨hp, hs⟩
      obtain ⟨hp_12_1, hs_12_1⟩ := prod_and_sum_eq_of_agreeOn hG₁₂_c hG₁_c fun a b ha _ ↦
        ⟨fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim id fun h' ↦ ((hH₂_out a b h').1 ha).elim,
         Or.inl⟩
      obtain ⟨hp_2_F, hs_2_F⟩ := prod_and_sum_eq_of_agreeOn hG₂_c hF_c fun a b ha _ ↦
        ⟨fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim id fun h' ↦ ((hH₂_out a b h').1 ha).elim,
         Or.inl⟩
      obtain ⟨hp_12_2, hs_12_2⟩ := prod_and_sum_eq_of_agreeOn (S := Sᶜ)
        (fun a b hab ↦ by simpa only [Set.mem_compl_iff] using not_congr (hG₁₂_c a b hab))
        (fun a b hab ↦ by simpa only [Set.mem_compl_iff] using not_congr (hG₂_c a b hab))
        fun a b ha _ ↦ ⟨fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim
          (fun h' ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h').elim Or.inl
            fun h'' ↦ (ha (hH₁_in a b h'').1).elim) Or.inr,
          fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim (fun h' ↦ Or.inl (Or.inl h')) Or.inr⟩
      obtain ⟨hp_1_F, hs_1_F⟩ := prod_and_sum_eq_of_agreeOn (S := Sᶜ)
        (fun a b hab ↦ by simpa only [Set.mem_compl_iff] using not_congr (hG₁_c a b hab))
        (fun a b hab ↦ by simpa only [Set.mem_compl_iff] using not_congr (hF_c a b hab))
        fun a b ha _ ↦ ⟨fun h ↦ ((SimpleGraph.sup_adj _ _ _ _).mp h).elim id
          fun h' ↦ (ha (hH₁_in a b h').1).elim, Or.inl⟩
      rw [card_spanningTrees_containing_real_eq h12, card_spanningTrees_containing_real_eq hF,
        card_spanningTrees_containing_real_eq h1, card_spanningTrees_containing_real_eq h2]
      rw [(hsplit (F ⊔ H₁ ⊔ H₂) hG₁₂_c).1, (hsplit (F ⊔ H₁ ⊔ H₂) hG₁₂_c).2,
        (hsplit F hF_c).1, (hsplit F hF_c).2,
        (hsplit (F ⊔ H₁) hG₁_c).1, (hsplit (F ⊔ H₁) hG₁_c).2,
        (hsplit (F ⊔ H₂) hG₂_c).1, (hsplit (F ⊔ H₂) hG₂_c).2]
      have halg : ∀ {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ x : ℝ} {e₁ f₁ e₂ f₂ g₁ h₁ g₂ h₂ : ℤ},
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ →
          e₁ = e₂ → f₁ = f₂ → g₁ = g₂ → h₁ = h₂ → x ≠ 0 → ∀ K : ℤ,
          (a₁ * c₁ * x ^ (K - (e₁ + g₁))) * (b₁ * d₁ * x ^ (K - (f₁ + h₁))) =
            (a₂ * d₂ * x ^ (K - (e₂ + h₂))) * (b₂ * c₂ * x ^ (K - (f₂ + g₂))) := by
        intro a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ x e₁ f₁ e₂ f₂ g₁ h₁ g₂ h₂ ha hb hc hd he hf hg hh hx K
        subst ha hb hc hd he hf hg hh
        calc (a₁ * c₁ * x ^ (K - (e₁ + g₁))) * (b₁ * d₁ * x ^ (K - (f₁ + h₁)))
            = (a₁ * b₁ * c₁ * d₁) * (x ^ (K - (e₁ + g₁)) * x ^ (K - (f₁ + h₁))) := by ring
          _ = (a₁ * b₁ * c₁ * d₁) * x ^ ((K - (e₁ + g₁)) + (K - (f₁ + h₁))) := by
              rw [← zpow_add₀ hx]
          _ = (a₁ * b₁ * c₁ * d₁) * x ^ ((K - (e₁ + h₁)) + (K - (f₁ + g₁))) := by
              congr 2; ring
          _ = (a₁ * d₁ * x ^ (K - (e₁ + h₁))) * (b₁ * c₁ * x ^ (K - (f₁ + g₁))) := by
              rw [zpow_add₀ hx]; ring
      refine halg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ((Fintype.card V : ℤ) - 2)
      · convert hp_12_1
      · convert hp_2_F.symm
      · convert hp_12_2
      · convert hp_1_F.symm
      · convert hs_12_1
      · convert hs_2_F.symm
      · convert hs_12_2
      · convert hs_1_F.symm
    · have hnot12 : ¬ (F ⊔ H₁ ⊔ H₂).IsAcyclic :=
        fun h ↦ h2 (h.anti (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
      have he1 : {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁ ⊔ H₂) ≤ T} = ∅ := by
        ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hT hle; exact hnot12 (hT.isAcyclic.anti hle)
      have he2 : {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₂) ≤ T} = ∅ := by
        ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hT hle; exact h2 (hT.isAcyclic.anti hle)
      rw [he1, he2, Set.ncard_empty, Nat.cast_zero, zero_mul, mul_zero]
  · have hnot12 : ¬ (F ⊔ H₁ ⊔ H₂).IsAcyclic := fun h ↦ h1 (h.anti le_sup_left)
    have he1 : {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁ ⊔ H₂) ≤ T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hle; exact hnot12 (hT.isAcyclic.anti hle)
    have he2 : {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁) ≤ T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hle; exact h1 (hT.isAcyclic.anti hle)
    rw [he1, he2, Set.ncard_empty, Nat.cast_zero, zero_mul, zero_mul]

/-- **`\label{lem:forest_independent}` (`ℕ` form)**: if `F` is acyclic and `H₁, H₂` are
`F`-disjoint, then `|𝒯ₙ[F ⊔ H₁ ⊔ H₂]| * |𝒯ₙ[F]| = |𝒯ₙ[F ⊔ H₁]| * |𝒯ₙ[F ⊔ H₂]|`. -/
theorem card_spanningTrees_sup_mul_eq {V : Type*} [Finite V] {F H₁ H₂ : SimpleGraph V}
    (hF : F.IsAcyclic) (hdisj : FDisjoint F H₁ H₂) :
    {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁ ⊔ H₂) ≤ T}.ncard *
        {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard =
      {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₁) ≤ T}.ncard *
        {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H₂) ≤ T}.ncard := by
  exact_mod_cast card_spanningTrees_sup_mul_real_eq hF hdisj

private lemma measurableSingletonClass_simpleGraph {V : Type*} [Finite V] :
    MeasurableSingletonClass (SimpleGraph V) := by
  refine ⟨fun G₀ ↦ ?_⟩
  have hpre : ({G₀} : Set (SimpleGraph V)) = SimpleGraph.Adj ⁻¹' {G₀.Adj} := by
    ext G; simp [SimpleGraph.adj_inj]
  rw [hpre]
  exact (measurableSet_singleton G₀.Adj).preimage SimpleGraph.measurable_adj

/-- **`\label{lem:forest_independent}` (probability form)**: under the uniform measure on
`𝒯ₙ[F]`, `F`-disjoint subgraphs `H₁, H₂` define independent events `{T | H₁ ≤ T}` and
`{T | H₂ ≤ T}`. -/
theorem prob_sup_eq_mul_of_fDisjoint {V : Type*} [Finite V]
    {F H₁ H₂ : SimpleGraph V} (hF : F.IsAcyclic) (hdisj : FDisjoint F H₁ H₂)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)] :
    (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
        {T : SimpleGraph V | (H₁ ⊔ H₂) ≤ T} =
      (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
          {T : SimpleGraph V | H₁ ≤ T} *
        (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
          {T : SimpleGraph V | H₂ ≤ T} := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph V) := measurableSingletonClass_simpleGraph
  let Ω₀ := (spanningTreeFinset V).filter (fun T ↦ F ≤ T)
  rcases Ω₀.eq_empty_or_nonempty with hemp | hne
  · simp [Ω₀, hemp, Measure.uniformOfFinset]
  · have hpos : (0 : ℝ) < Ω₀.card := Nat.cast_pos.mpr hne.card_pos
    rw [measureReal_def, Measure.uniformOfFinset_apply, measureReal_def,
      Measure.uniformOfFinset_apply, measureReal_def, Measure.uniformOfFinset_apply]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
    have hcard_eq : ∀ G : SimpleGraph V,
        (Ω₀.filter (fun T ↦ T ∈ {T : SimpleGraph V | G ≤ T})).card =
          {T : SimpleGraph V | T.IsTree ∧ (F ⊔ G) ≤ T}.ncard := fun G ↦ by
      rw [← card_filter_spanningTreeFinset_eq_ncard, Finset.filter_filter]
      congr 1; ext T; simp [sup_le_iff]
    rw [div_mul_div_comm, div_eq_div_iff hpos.ne' (mul_pos hpos hpos).ne', ← mul_assoc,
      hcard_eq (H₁ ⊔ H₂), hcard_eq H₁, hcard_eq H₂,
      show Ω₀.card = {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard from
        card_filter_spanningTreeFinset_eq_ncard _]
    have hmul := card_spanningTrees_sup_mul_real_eq hF hdisj
    rw [sup_assoc] at hmul
    nlinarith [hmul]

/-- Intersection phrasing of `prob_sup_eq_mul_of_fDisjoint`. -/
theorem prob_inter_eq_mul_of_fDisjoint {V : Type*} [Finite V]
    {F H₁ H₂ : SimpleGraph V} (hF : F.IsAcyclic) (hdisj : FDisjoint F H₁ H₂)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)] :
    (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
        ({T : SimpleGraph V | H₁ ≤ T} ∩ {T : SimpleGraph V | H₂ ≤ T}) =
      (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
          {T : SimpleGraph V | H₁ ≤ T} *
        (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))).real
          {T : SimpleGraph V | H₂ ≤ T} := by
  have hinter : ({T : SimpleGraph V | H₁ ≤ T} ∩ {T : SimpleGraph V | H₂ ≤ T}) =
      {T : SimpleGraph V | (H₁ ⊔ H₂) ≤ T} := by
    ext T; simp [sup_le_iff]
  rw [hinter]
  exact prob_sup_eq_mul_of_fDisjoint hF hdisj

end ForestIndependent

/-! ### 2. Forest Negative Dependency Graph (`lem:dep_graph`) and Erratum Witness -/

section ForestDepGraph

/-- The **`F`-dependency graph** on an indexed family `H : ι → SimpleGraph V`: indices `i ≠ j`
are adjacent iff `H i` and `H j` are **not** `F`-disjoint. -/
def forestDepGraph {V ι : Type*} (F : SimpleGraph V) (H : ι → SimpleGraph V) :
    SimpleGraph ι where
  Adj i j := i ≠ j ∧ ¬ FDisjoint F (H i) (H j)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun hd ↦ h hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `forestDepGraph`. -/
theorem forestDepGraph_def {V ι : Type*} (F : SimpleGraph V) (H : ι → SimpleGraph V) :
    forestDepGraph F H =
      { Adj := fun i j ↦ i ≠ j ∧ ¬ FDisjoint F (H i) (H j)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun hd ↦ h hd.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

/-- Adjacency characterization of `forestDepGraph`. -/
@[simp, grind =]
theorem forestDepGraph_adj {V ι : Type*} {F : SimpleGraph V} {H : ι → SimpleGraph V}
    {i j : ι} :
    (forestDepGraph F H).Adj i j ↔ i ≠ j ∧ ¬ FDisjoint F (H i) (H j) := by
  rw [forestDepGraph_def]

/-- **Inclusion-exclusion counting equality for `lem:dep_graph`**: when every `j ∈ I` is
distinct from `i` and `F`-disjoint from `H i`, the cross-multiplied filter count holds with
exact equality. -/
theorem card_spanningTrees_containing_sup_filter_mul_eq {V ι : Type*} [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) (H : ι → SimpleGraph V) (i : ι) (I : Finset ι)
    (hI : ∀ j ∈ I, j ≠ i ∧ FDisjoint F (H i) (H j))
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ H i ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ ∀ j ∈ I, ¬ H j ≤ T)] :
    (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)).card *
      ((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card =
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter (fun T ↦ H i ≤ T)).card *
        (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
          (fun T ↦ ∀ j ∈ I, ¬ H j ≤ T)).card := by
  classical
  have _ := Fintype.ofFinite V
  let Ω₀ := @Finset.filter (SimpleGraph V) (fun T ↦ F ≤ T) (Classical.decPred _)
    (spanningTreeFinset V)
  let S : ι → Finset (SimpleGraph V) := fun j ↦ Finset.univ.filter (fun T ↦ H j ≤ T)
  have hmem_inf : ∀ (J : Finset ι) (T : SimpleGraph V), T ∈ J.inf S ↔ J.sup H ≤ T := by
    intro J T; simp [Finset.mem_inf, Finset.sup_le_iff, S]
  have hmem_compl : ∀ (T : SimpleGraph V),
      T ∈ I.inf (fun j ↦ (S j)ᶜ) ↔ ∀ j ∈ I, ¬ H j ≤ T := by
    intro T; simp [Finset.mem_inf, S]
  let f₁ : SimpleGraph V → ℤ := fun T ↦ if T ∈ Ω₀ ∧ H i ≤ T then 1 else 0
  let f₂ : SimpleGraph V → ℤ := fun T ↦ if T ∈ Ω₀ then 1 else 0
  have hie₁ := Finset.inclusion_exclusion_sum_inf_compl I S f₁
  have hie₂ := Finset.inclusion_exclusion_sum_inf_compl I S f₂
  have hlhs₁ : ∑ T ∈ I.inf (fun j ↦ (S j)ᶜ), f₁ T =
      ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)).card : ℤ) := by
    simp only [f₁, Finset.sum_boole]
    congr 2; ext T; simp only [Ω₀, Finset.mem_filter, hmem_compl]; tauto
  have hlhs₂ : ∑ T ∈ I.inf (fun j ↦ (S j)ᶜ), f₂ T =
      ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ ∀ j ∈ I, ¬ H j ≤ T)).card : ℤ) := by
    simp only [f₂, Finset.sum_boole]
    congr 2; ext T; simp only [Ω₀, Finset.mem_filter, hmem_compl]; tauto
  have hrhs₁ : ∀ J ∈ I.powerset, ∑ T ∈ J.inf S, f₁ T =
      ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i ⊔ J.sup H) ≤ T}.ncard : ℤ) := fun J _ ↦ by
    simp only [f₁, Finset.sum_boole]
    have hcard : ((J.inf S).filter (fun T ↦ T ∈ Ω₀ ∧ H i ≤ T)).card =
        {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i ⊔ J.sup H) ≤ T}.ncard := by
      rw [← card_filter_spanningTreeFinset_eq_ncard]
      congr 1; ext T
      simp only [Ω₀, Finset.mem_filter, mem_spanningTreeFinset, hmem_inf, sup_le_iff]; tauto
    exact_mod_cast hcard
  have hrhs₂ : ∀ J ∈ I.powerset, ∑ T ∈ J.inf S, f₂ T =
      ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ J.sup H) ≤ T}.ncard : ℤ) := fun J _ ↦ by
    simp only [f₂, Finset.sum_boole]
    have hcard : ((J.inf S).filter (fun T ↦ T ∈ Ω₀)).card =
        {T : SimpleGraph V | T.IsTree ∧ (F ⊔ J.sup H) ≤ T}.ncard := by
      rw [← card_filter_spanningTreeFinset_eq_ncard]
      congr 1; ext T
      simp only [Ω₀, Finset.mem_filter, mem_spanningTreeFinset, hmem_inf, sup_le_iff]; tauto
    exact_mod_cast hcard
  have hF_ncard : (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℤ) =
      ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℤ) :=
    by exact_mod_cast card_filter_spanningTreeFinset_eq_ncard _
  have hHi_ncard :
      ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter (fun T ↦ H i ≤ T)).card : ℤ) =
        ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i) ≤ T}.ncard : ℤ) := by
    rw [Finset.filter_filter]
    have hcard : ((spanningTreeFinset V).filter (fun T ↦ F ≤ T ∧ H i ≤ T)).card =
        {T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i) ≤ T}.ncard := by
      rw [← card_filter_spanningTreeFinset_eq_ncard]
      congr 1; ext T; simp [sup_le_iff]
    exact_mod_cast hcard
  have hz : ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)).card : ℤ) *
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card : ℤ) =
      ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter (fun T ↦ H i ≤ T)).card : ℤ) *
        ((((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
          (fun T ↦ ∀ j ∈ I, ¬ H j ≤ T)).card : ℤ) := by
    rw [← hlhs₁, ← hlhs₂, hie₁, hie₂, hF_ncard, hHi_ncard, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    simp only [smul_eq_mul, hrhs₁ J hJ, hrhs₂ J hJ]
    have hJ_disj : FDisjoint F (H i) (J.sup H) :=
      (fDisjoint_finsetSup_right J H).mpr fun j hj ↦ (hI j (Finset.mem_powerset.mp hJ hj)).2
    have hsup : ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i ⊔ J.sup H) ≤ T}.ncard : ℤ) *
        ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℤ) =
        ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ H i) ≤ T}.ncard : ℤ) *
          ({T : SimpleGraph V | T.IsTree ∧ (F ⊔ J.sup H) ≤ T}.ncard : ℤ) :=
      by exact_mod_cast card_spanningTrees_sup_mul_eq hF hJ_disj
    rw [mul_assoc, hsup]; ring
  exact_mod_cast hz

/-- **Inclusion-exclusion cross-multiplied filter inequality for `lem:dep_graph`**. -/
theorem card_spanningTrees_containing_sup_filter_mul_le {V ι : Type*} [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) (H : ι → SimpleGraph V) (i : ι) (I : Finset ι)
    (hI : ∀ j ∈ I, j ≠ i ∧ FDisjoint F (H i) (H j))
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ H i ≤ T)]
    [DecidablePred (fun T : SimpleGraph V ↦ ∀ j ∈ I, ¬ H j ≤ T)] :
    (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
        (fun T ↦ H i ≤ T ∧ ∀ j ∈ I, ¬ H j ≤ T)).card *
      ((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).card ≤
      (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter (fun T ↦ H i ≤ T)).card *
        (((spanningTreeFinset V).filter (fun T ↦ F ≤ T)).filter
          (fun T ↦ ∀ j ∈ I, ¬ H j ≤ T)).card :=
  (card_spanningTrees_containing_sup_filter_mul_eq hF H i I hI).le

/-- **`\label{lem:dep_graph}`**: under the uniform measure on spanning trees containing an
acyclic graph `F`, `forestDepGraph F H` is a negative dependency graph for the containment events
`{T | H i ≤ T}`. -/
theorem isNegativeDependencyGraph_forestDepGraph {V ι : Type*} [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) (H : ι → SimpleGraph V)
    [DecidablePred (fun T : SimpleGraph V ↦ F ≤ T)] :
    IsNegativeDependencyGraph (forestDepGraph F H) (fun i ↦ {T : SimpleGraph V | H i ≤ T})
      (Measure.uniformOfFinset ((spanningTreeFinset V).filter (fun T ↦ F ≤ T))) := by
  classical
  have _ := Fintype.ofFinite V
  let _ : MeasurableSingletonClass (SimpleGraph V) := measurableSingletonClass_simpleGraph
  let _ : ∀ i : ι, DecidablePred (· ∈ {T : SimpleGraph V | H i ≤ T}) :=
    fun _ ↦ Classical.decPred _
  refine isNegativeDependencyGraph_uniformOfFinset ?_ ?_
  · intro i
    have hset : {T : SimpleGraph V | H i ≤ T} =
        ⋂ (u : V) (v : V), if (H i).Adj u v then {T : SimpleGraph V | T.Adj u v} else Set.univ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h u v ↦ by split_ifs with hadj <;> [exact h hadj; trivial],
        fun h u v hadj ↦ by simpa [hadj] using h u v⟩
    rw [hset]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    split_ifs
    · have hmeas : Measurable (fun T : SimpleGraph V ↦ T.Adj u v) :=
        (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
      have hpre : {T : SimpleGraph V | T.Adj u v} =
          (fun T : SimpleGraph V ↦ T.Adj u v) ⁻¹' {True} := by ext; simp
      rw [hpre]
      exact (measurableSet_singleton True).preimage hmeas
    · exact MeasurableSet.univ
  · intro i I hI
    have hI' : ∀ j ∈ I, j ≠ i ∧ FDisjoint F (H i) (H j) := fun j hj ↦ by
      obtain ⟨hne, hnot⟩ := hI j hj
      rw [forestDepGraph_adj] at hnot
      push Not at hnot
      exact ⟨hne, (hnot hne).symm⟩
    exact_mod_cast card_spanningTrees_containing_sup_filter_mul_le hF H i I hI'

private lemma isTree_edge_sup_edge_fin_three (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : (SimpleGraph.edge a b ⊔ SimpleGraph.edge b c).IsTree := by
  refine ⟨Connected.mk fun u v ↦ ?_, ?_⟩
  · have h_ab : (SimpleGraph.edge a b ⊔ SimpleGraph.edge b c).Reachable a b :=
      Adj.reachable (Or.inl (by simp [SimpleGraph.edge_adj, hab]))
    have h_bc : (SimpleGraph.edge a b ⊔ SimpleGraph.edge b c).Reachable b c :=
      Adj.reachable (Or.inr (by simp [SimpleGraph.edge_adj, hbc]))
    have hreach : ∀ x : Fin 3, (SimpleGraph.edge a b ⊔ SimpleGraph.edge b c).Reachable x a := by
      intro x
      fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp_all only [ne_eq, not_true_eq_false] <;>
        first | exact .refl _ | exact h_ab.symm | exact (h_ab.trans h_bc).symm
    exact (hreach u).trans (hreach v).symm
  · have h1 : (⊥ ⊔ SimpleGraph.edge a b).IsAcyclic :=
      (SimpleGraph.isAcyclic_bot (V := Fin 3)).sup_edge_of_not_reachable (by simpa using hab)
    rw [bot_sup_eq] at h1
    refine h1.sup_edge_of_not_reachable ?_
    rintro ⟨p⟩
    have hc : ∀ {x y : Fin 3} (q : (SimpleGraph.edge a b).Walk x y), x ≠ c → y = c → False := by
      intro x y q hx hy
      induction q with
      | nil => exact hx hy
      | @cons u v w huv _ ih =>
        rw [SimpleGraph.edge_adj] at huv
        rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact ih hbc hy
        · exact ih hac hy
    exact hc p hbc rfl

private lemma measureReal_uniformOfFinset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω₀ : Finset α) (t : Set α) [DecidablePred (· ∈ t)] :
    (Measure.uniformOfFinset Ω₀).real t = ((Ω₀.filter (· ∈ t)).card : ℝ) / (Ω₀.card : ℝ) := by
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  congr 3
  ext x
  simp

/-- **Erratum witness for `\label{lem:dep_graph}`**: defining edges of `G` by "$H_i$ and $H_j$
are $F$-disjoint" instead of "**not** $F$-disjoint" fails negative dependency. On `Fin 3` with
`F = ⊥` and `H = ![edge 0 1, edge 0 2, edge 1 2]`, `¬ G_lit.Adj 1 0` yet
`P(A₀ ∩ A₁ᶜ) = 1/3 > 2/9 = P(A₀) * P(A₁ᶜ)`. -/
theorem exists_fDisjoint_depGraph_not_negativeDependency_fin_three :
    ∃ (H : Fin 3 → SimpleGraph (Fin 3)) (G_lit : SimpleGraph (Fin 3)),
      (∀ i j, G_lit.Adj i j ↔ i ≠ j ∧ FDisjoint (⊥ : SimpleGraph (Fin 3)) (H i) (H j)) ∧
      ¬ G_lit.Adj 1 0 ∧
      (Measure.uniformOfFinset (spanningTreeFinset (Fin 3))).real
          ({T : SimpleGraph (Fin 3) | H 0 ≤ T} ∩ ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ) =
        1 / 3 ∧
      (Measure.uniformOfFinset (spanningTreeFinset (Fin 3))).real
          {T : SimpleGraph (Fin 3) | H 0 ≤ T} *
        (Measure.uniformOfFinset (spanningTreeFinset (Fin 3))).real
          ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ =
        2 / 9 ∧
      ¬ IsNegativeDependencyGraph G_lit (fun i ↦ {T : SimpleGraph (Fin 3) | H i ≤ T})
        (Measure.uniformOfFinset (spanningTreeFinset (Fin 3))) := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph (Fin 3)) := measurableSingletonClass_simpleGraph
  let H : Fin 3 → SimpleGraph (Fin 3) :=
    ![SimpleGraph.edge 0 1, SimpleGraph.edge 0 2, SimpleGraph.edge 1 2]
  let G_lit : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ i ≠ j ∧ FDisjoint (⊥ : SimpleGraph (Fin 3)) (H i) (H j)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hnot_adj : ¬ G_lit.Adj 1 0 := fun h ↦ h.2 ((⊥ : SimpleGraph (Fin 3)).connectedComponentMk 0)
    ⟨⟨0, rfl, 2, by simp [H, SimpleGraph.edge_adj]⟩, ⟨0, rfl, 1, by simp [H, SimpleGraph.edge_adj]⟩⟩
  let T₀ : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 0 2
  let T₁ : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2
  let T₂ : SimpleGraph (Fin 3) := SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 2
  have hT₀ : T₀.IsTree := by
    rw [show T₀ = SimpleGraph.edge 1 0 ⊔ SimpleGraph.edge 0 2 by simp [T₀, SimpleGraph.edge_comm]]
    exact isTree_edge_sup_edge_fin_three 1 0 2 (by decide) (by decide) (by decide)
  have hT₁ : T₁.IsTree := isTree_edge_sup_edge_fin_three 0 1 2 (by decide) (by decide) (by decide)
  have hT₂ : T₂.IsTree := by
    rw [show T₂ = SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 2 1 by simp [T₂, SimpleGraph.edge_comm]]
    exact isTree_edge_sup_edge_fin_three 0 2 1 (by decide) (by decide) (by decide)
  have hne01 : T₀ ≠ T₁ := fun h ↦ by
    have : T₀.Adj 0 2 := Or.inr (by simp [SimpleGraph.edge_adj])
    rw [h] at this; rcases this with h' | h' <;> simp [SimpleGraph.edge_adj] at h'
  have hne02 : T₀ ≠ T₂ := fun h ↦ by
    have : T₀.Adj 0 1 := Or.inl (by simp [SimpleGraph.edge_adj])
    rw [h] at this; rcases this with h' | h' <;> simp [SimpleGraph.edge_adj] at h'
  have hne12 : T₁ ≠ T₂ := fun h ↦ by
    have : T₁.Adj 0 1 := Or.inl (by simp [SimpleGraph.edge_adj])
    rw [h] at this; rcases this with h' | h' <;> simp [SimpleGraph.edge_adj] at h'
  have hcard_trees : (spanningTreeFinset (Fin 3)).card = 3 := by
    have h := card_filter_spanningTreeFinset_eq_ncard (V := Fin 3) (fun _ ↦ True)
    simp only [and_true, Finset.filter_true] at h
    rw [h]; exact SimpleGraph.ncard_setOf_isTree_fin_three
  have htrees_eq : spanningTreeFinset (Fin 3) = {T₀, T₁, T₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hT with rfl | hT
      · exact mem_spanningTreeFinset.mpr hT₀
      · rcases Finset.mem_insert.mp hT with rfl | hT
        · exact mem_spanningTreeFinset.mpr hT₁
        · rw [Finset.mem_singleton.mp hT]; exact mem_spanningTreeFinset.mpr hT₂
    · have hnot : T₀ ∉ ({T₁, T₂} : Finset (SimpleGraph (Fin 3))) := by
        simp [hne01, hne02]
      rw [hcard_trees, Finset.card_insert_of_notMem hnot, Finset.card_pair hne12]
  have hH0_not_T₂ : ¬ H 0 ≤ T₂ := fun h ↦ by
    have hadj : T₂.Adj 0 1 := h (by simp [H, SimpleGraph.edge_adj])
    rcases hadj with h' | h' <;> simp [SimpleGraph.edge_adj] at h'
  have hH1_not_T₁ : ¬ H 1 ≤ T₁ := fun h ↦ by
    have hadj : T₁.Adj 0 2 := h (by simp [H, SimpleGraph.edge_adj])
    rcases hadj with h' | h' <;> simp [SimpleGraph.edge_adj] at h'
  let P := Measure.uniformOfFinset (spanningTreeFinset (Fin 3))
  have hp1 : P.real ({T : SimpleGraph (Fin 3) | H 0 ≤ T} ∩
      ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ) = 1 / 3 := by
    let _ : DecidablePred (· ∈ ({T : SimpleGraph (Fin 3) | H 0 ≤ T} ∩
        ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ)) := Classical.decPred _
    rw [measureReal_uniformOfFinset_eq, hcard_trees]
    have hcard1 : (spanningTreeFinset (Fin 3)).filter
        (· ∈ ({T : SimpleGraph (Fin 3) | H 0 ≤ T} ∩
          ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ)) = {T₁} := by
      ext T; rw [htrees_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      refine ⟨fun ⟨hT, h0, h1⟩ ↦ ?_,
        by rintro rfl; exact ⟨Or.inr (Or.inl rfl), le_sup_left, hH1_not_T₁⟩⟩
      rcases hT with rfl | rfl | rfl
      · exact (h1 le_sup_right).elim
      · rfl
      · exact (hH0_not_T₂ h0).elim
    rw [hcard1, Finset.card_singleton]; norm_num
  have hp2 : P.real {T : SimpleGraph (Fin 3) | H 0 ≤ T} *
      P.real ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ = 2 / 9 := by
    let _ : DecidablePred
        (· ∈ ({T : SimpleGraph (Fin 3) | H 0 ≤ T} : Set (SimpleGraph (Fin 3)))) :=
      Classical.decPred _
    let _ : DecidablePred
        (· ∈ ({T : SimpleGraph (Fin 3) | H 1 ≤ T} : Set (SimpleGraph (Fin 3)))ᶜ) :=
      Classical.decPred _
    rw [measureReal_uniformOfFinset_eq, measureReal_uniformOfFinset_eq, hcard_trees]
    have hcard0 : (spanningTreeFinset (Fin 3)).filter
        (· ∈ ({T : SimpleGraph (Fin 3) | H 0 ≤ T} : Set (SimpleGraph (Fin 3)))) = {T₀, T₁} := by
      ext T; rw [htrees_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hT, h0⟩ ↦ ?_, ?_⟩
      · rcases hT with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hH0_not_T₂ h0).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, le_sup_left⟩
        · exact ⟨Or.inr (Or.inl rfl), le_sup_left⟩
    have hcard1 : (spanningTreeFinset (Fin 3)).filter
        (· ∈ ({T : SimpleGraph (Fin 3) | H 1 ≤ T} : Set (SimpleGraph (Fin 3)))ᶜ) = {T₁} := by
      ext T; rw [htrees_eq]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hT, h1⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inr (Or.inl rfl), hH1_not_T₁⟩⟩
      rcases hT with rfl | rfl | rfl
      · exact (h1 le_sup_right).elim
      · rfl
      · exact (h1 le_sup_left).elim
    rw [hcard0, hcard1, Finset.card_pair hne01, Finset.card_singleton]; norm_num
  refine ⟨H, G_lit, fun _ _ ↦ Iff.rfl, hnot_adj, hp1, hp2, fun hnd ↦ ?_⟩
  have hle := hnd.measureReal_inter_biInter_compl_le 0 {1} fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj]; exact ⟨by decide, hnot_adj⟩
  have hinter : (⋂ j ∈ ({1} : Finset (Fin 3)), ({T : SimpleGraph (Fin 3) | H j ≤ T})ᶜ) =
      ({T : SimpleGraph (Fin 3) | H 1 ≤ T})ᶜ := by ext T; simp
  rw [hinter] at hle
  linarith

end ForestDepGraph

end Papers.arxiv_2507_18629
