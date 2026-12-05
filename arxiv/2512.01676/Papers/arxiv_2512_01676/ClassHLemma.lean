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
public import Papers.arxiv_2512_01676.ClassH

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bridge Decomposition and Lemma `Hlemma` for $\mathcal{H}$

This module establishes the inter-SCC arc decomposition (`interSccArcCount`), bridge-split lemmas,
strong-component classification `InClassH.scc_iso`, vertex degree lower bounds, and Lemma `Hlemma`
(parts (a)–(d)) for digraphs in $\mathcal{H}$.

## Main declarations

- `interSccArcCount`, `interSccArcCount_def`, `interSccArcCount_eq_zero_of_isStronglyConnected`,
  `arcCount_eq_sum_scc_add_interSccArcCount`.
- `InClassH.scc_iso`, `InClassH.one_le_outDegree`, `InClassH.one_le_inDegree`,
  `InClassH.two_le_totalDegree`.
- `Hlemma_a`, `Hlemma_a_real`, `Hlemma_b`, `Hlemma_c`, `Hlemma_c_int`, `Hlemma_c_sum`,
  `Hlemma_d`, `Hlemma_d_int`, `Hlemma_d_sum`, `InClassH.two_mul_arcCount_add_four_le`,
  `InClassH.four_le_sum_four_sub_totalDegree`, `InClassH.exists_totalDegree_le_three`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Lemma `\label{Hlemma}` (parts (a)–(d)).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u v

/-! ### Private Helpers -/

section Helpers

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


private lemma iso_scc_of_isStronglyConnected {V : Type u} {D : Digraph V}
    (h : D.IsStronglyConnected) (C : D.SCC) : Nonempty ((D.induce C.carrier).Iso D) := by
  have huniv : C.carrier = Set.univ := by
    obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
    ext v; simp only [Digraph.SCC.mem_carrier, Set.mem_univ, iff_true]
    exact (Digraph.toSCC_eq_iff.mpr ⟨h v v₀, h v₀ v⟩).trans hv₀
  exact ⟨(isoInduceOfEq D huniv).trans (isoInduceUniv D)⟩

private lemma sum_four_sub_totalDegree_add {V : Type*} [Fintype V] (D : Digraph V)
    (hle : ∀ x : V, D.totalDegree x ≤ 4) :
    (∑ x : V, (4 - D.totalDegree x)) + 2 * D.arcCount = 4 * Fintype.card V := by
  rw [← D.sum_totalDegree_eq_two_mul_arcCount, ← Finset.sum_add_distrib]
  calc
    ∑ x : V, (4 - D.totalDegree x + D.totalDegree x) = ∑ _x : V, 4 :=
      Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hle x)
    _ = 4 * Fintype.card V := by simp [mul_comm]


end Helpers

/-! ### Section 2: Inter-SCC Arc Count and Single-Bridge Partition Lemmas -/

section BridgeSplit

/-- The number of directed arcs of `D` whose endpoints lie in distinct strong components. -/
noncomputable def interSccArcCount {V : Type*} (D : Digraph V) : ℕ :=
  {p : V × V | D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2}.ncard

/-- Definitional unfolding of `interSccArcCount`. -/
lemma interSccArcCount_def {V : Type*} (D : Digraph V) :
    interSccArcCount D = {p : V × V | D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2}.ncard := by rfl

/-- On a strongly connected digraph, there are no inter-SCC arcs. -/
theorem interSccArcCount_eq_zero_of_isStronglyConnected {V : Type*} {D : Digraph V}
    (h : D.IsStronglyConnected) : interSccArcCount D = 0 := by
  rw [interSccArcCount_def]
  have hempty : {p : V × V | D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2} = ∅ := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro _; exact Digraph.toSCC_eq_iff.mpr ⟨h a b, h b a⟩
  rw [hempty, Set.ncard_empty]

/-- Total arc count splits into intra-SCC arcs plus inter-SCC arcs. -/
theorem arcCount_eq_sum_scc_add_interSccArcCount {V : Type*} [Fintype V] (D : Digraph V)
    [Fintype D.SCC] :
    D.arcCount = (∑ C : D.SCC, (D.induce C.carrier).arcSet.ncard) + interSccArcCount D := by
  classical
  rw [Digraph.arcCount_eq_card_filter, interSccArcCount_def]
  let A : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  let A_intra := A.filter fun p ↦ D.toSCC p.1 = D.toSCC p.2
  let A_inter := A.filter fun p ↦ ¬ D.toSCC p.1 = D.toSCC p.2
  have hsplit : A.card = A_intra.card + A_inter.card :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun p ↦ D.toSCC p.1 = D.toSCC p.2)).symm
  have hinter : A_inter.card = {p : V × V | D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [A, A_inter]
  have hintra : A_intra.card = ∑ C : D.SCC, (D.induce C.carrier).arcSet.ncard := by
    have hfib : A_intra.card = ∑ C : D.SCC, (A_intra.filter fun p ↦ D.toSCC p.1 = C).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hp ↦ ⟨D.toSCC p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
      · intro C₁ _ C₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hfib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have : Fintype C.carrier := Fintype.ofFinite _
    rw [← Digraph.arcCount_def, Digraph.arcCount_eq_card_filter]
    refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩,
      ⟨p.2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.symm.trans
        (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg (fun q ↦ q.1.1) heq) (congrArg (fun q ↦ q.2.1) heq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj] at hq
      refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
      simp only [A_intra, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hq, q.1.2.trans q.2.2.symm⟩, q.1.2⟩
  rw [show #{p : V × V | D.Adj p.1 p.2} = A.card from rfl, hsplit, hintra, hinter]

variable {V : Type u} {D : Digraph V} {S₁ S₂ : Set V} {u v : V}

private lemma bridge_not_adj_rl (hdisj : Disjoint S₁ S₂) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₂) (hb : b ∈ S₁) : ¬ D.Adj a b := fun hab ↦
  Set.disjoint_left.mp hdisj hu ((hcross a b (.inr ⟨ha, hb⟩) hab).1 ▸ ha)

private lemma bridge_mem_right (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₂) (hab : ReflTransGen D.Adj a b) : b ∈ S₂ := by
  induction hab with
  | refl => exact ha
  | @tail x y _ hxy ih =>
    rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y) with hy₁ | hy₂
    · exact (bridge_not_adj_rl hdisj hu hcross ih hy₁ hxy).elim
    · exact hy₂

private lemma bridge_induce_left (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₁) (hb : b ∈ S₁) (hab : ReflTransGen D.Adj a b) :
    ReflTransGen (D.induce S₁).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have haux : ∀ {x y : V}, ReflTransGen D.Adj x y → (hx : x ∈ S₁) → (hy : y ∈ S₁) →
      ReflTransGen (D.induce S₁).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy; induction hxy with
    | refl => intro _ _; exact .refl
    | @tail w z _ hwz ih =>
      intro hx hz
      rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ w) with hw₁ | hw₂
      · exact (ih hx hw₁).tail (Digraph.induce_adj.mpr hwz)
      · exact (bridge_not_adj_rl hdisj hu hcross hw₂ hz hwz).elim
  exact haux hab ha hb

private lemma bridge_induce_right (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₂) (hb : b ∈ S₂) (hab : ReflTransGen D.Adj a b) :
    ReflTransGen (D.induce S₂).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have haux : ∀ {x y : V}, ReflTransGen D.Adj x y → (hx : x ∈ S₂) → (hy : y ∈ S₂) →
      ReflTransGen (D.induce S₂).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy; induction hxy with
    | refl => intro _ _; exact .refl
    | @tail w z hxw hwz ih =>
      intro hx _
      exact (ih hx (bridge_mem_right hdisj hcov hu hcross hx hxw)).tail
        (Digraph.induce_adj.mpr hwz)
  exact haux hab ha hb

private lemma lift_reflTransGen_induce {S : Set V} {a b : S}
    (h : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mp hxy)

private lemma bridge_toSCC_ne (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₁) (hb : b ∈ S₂) : D.toSCC a ≠ D.toSCC b := fun heq ↦
  Set.disjoint_left.mp hdisj ha
    (bridge_mem_right hdisj hcov hu hcross hb (Digraph.toSCC_eq_iff.mp heq).2)

private lemma bridge_toSCC_eq_iff_left (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₁) (hb : b ∈ S₁) :
    D.toSCC a = D.toSCC b ↔ (D.induce S₁).toSCC ⟨a, ha⟩ = (D.induce S₁).toSCC ⟨b, hb⟩ := by
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨bridge_induce_left hdisj hcov hu hcross ha hb h1,
      bridge_induce_left hdisj hcov hu hcross hb ha h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨lift_reflTransGen_induce h1, lift_reflTransGen_induce h2⟩⟩

private lemma bridge_toSCC_eq_iff_right (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₂) (hb : b ∈ S₂) :
    D.toSCC a = D.toSCC b ↔ (D.induce S₂).toSCC ⟨a, ha⟩ = (D.induce S₂).toSCC ⟨b, hb⟩ := by
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨bridge_induce_right hdisj hcov hu hcross ha hb h1,
      bridge_induce_right hdisj hcov hu hcross hb ha h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨lift_reflTransGen_induce h1, lift_reflTransGen_induce h2⟩⟩

/-- Equivalence between the strong components of the two sides of a single-bridge partition and
those of the ambient digraph. -/
noncomputable def bridgeSccEquiv (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v) :
    (D.induce S₁).SCC ⊕ (D.induce S₂).SCC ≃ D.SCC := by
  classical
  let f : (D.induce S₁).SCC ⊕ (D.induce S₂).SCC → D.SCC := Sum.elim
    (fun C₁ ↦ Quotient.liftOn C₁ (fun x : S₁ ↦ D.toSCC x.1) fun a b h ↦
      (bridge_toSCC_eq_iff_left hdisj hcov hu hcross a.2 b.2).mpr (Digraph.toSCC_eq_iff.mpr
        ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
         Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩))
    (fun C₂ ↦ Quotient.liftOn C₂ (fun x : S₂ ↦ D.toSCC x.1) fun a b h ↦
      (bridge_toSCC_eq_iff_right hdisj hcov hu hcross a.2 b.2).mpr (Digraph.toSCC_eq_iff.mpr
        ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
         Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (C₁ | C₂) (C₁' | C₂') hxy
    · obtain ⟨a, rfl⟩ := (D.induce S₁).toSCC_surjective C₁
      obtain ⟨b, rfl⟩ := (D.induce S₁).toSCC_surjective C₁'
      exact congrArg Sum.inl ((bridge_toSCC_eq_iff_left hdisj hcov hu hcross a.2 b.2).mp hxy)
    · obtain ⟨a, rfl⟩ := (D.induce S₁).toSCC_surjective C₁
      obtain ⟨b, rfl⟩ := (D.induce S₂).toSCC_surjective C₂'
      exact (bridge_toSCC_ne hdisj hcov hu hcross a.2 b.2 hxy).elim
    · obtain ⟨a, rfl⟩ := (D.induce S₂).toSCC_surjective C₂
      obtain ⟨b, rfl⟩ := (D.induce S₁).toSCC_surjective C₁'
      exact (bridge_toSCC_ne hdisj hcov hu hcross b.2 a.2 hxy.symm).elim
    · obtain ⟨a, rfl⟩ := (D.induce S₂).toSCC_surjective C₂
      obtain ⟨b, rfl⟩ := (D.induce S₂).toSCC_surjective C₂'
      exact congrArg Sum.inr ((bridge_toSCC_eq_iff_right hdisj hcov hu hcross a.2 b.2).mp hxy)
  · intro C; obtain ⟨x, rfl⟩ := D.toSCC_surjective C
    rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x) with hx₁ | hx₂
    · exact ⟨Sum.inl ((D.induce S₁).toSCC ⟨x, hx₁⟩), rfl⟩
    · exact ⟨Sum.inr ((D.induce S₂).toSCC ⟨x, hx₂⟩), rfl⟩

/-- Induced strong-component carriers across a single-bridge partition are isomorphic to the
corresponding strong-component carriers of the ambient digraph. -/
lemma bridge_scc_carrier_iso (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v) :
    (∀ C₁ : (D.induce S₁).SCC, Nonempty (((D.induce S₁).induce C₁.carrier).Iso
        (D.induce (bridgeSccEquiv hdisj hcov hu hcross (Sum.inl C₁)).carrier))) ∧
    (∀ C₂ : (D.induce S₂).SCC, Nonempty (((D.induce S₂).induce C₂.carrier).Iso
        (D.induce (bridgeSccEquiv hdisj hcov hu hcross (Sum.inr C₂)).carrier))) := by
  refine ⟨fun C₁ ↦ ?_, fun C₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (D.induce S₁).toSCC_surjective C₁
    refine ⟨(isoInduceSubtypeImage D S₁ _).trans (isoInduceOfEq D ?_)⟩
    ext y; simp only [Set.mem_image, Digraph.SCC.mem_carrier, Subtype.exists]
    refine ⟨fun ⟨_, ha, hax, hay⟩ ↦
        hay ▸ (bridge_toSCC_eq_iff_left hdisj hcov hu hcross ha x.2).mpr hax, fun hyx ↦ ?_⟩
    rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y) with hy₁ | hy₂
    · exact ⟨y, hy₁, (bridge_toSCC_eq_iff_left hdisj hcov hu hcross hy₁ x.2).mp hyx, rfl⟩
    · exact (bridge_toSCC_ne hdisj hcov hu hcross x.2 hy₂ hyx.symm).elim
  · obtain ⟨x, rfl⟩ := (D.induce S₂).toSCC_surjective C₂
    refine ⟨(isoInduceSubtypeImage D S₂ _).trans (isoInduceOfEq D ?_)⟩
    ext y; simp only [Set.mem_image, Digraph.SCC.mem_carrier, Subtype.exists]
    refine ⟨fun ⟨_, ha, hax, hay⟩ ↦
        hay ▸ (bridge_toSCC_eq_iff_right hdisj hcov hu hcross ha x.2).mpr hax, fun hyx ↦ ?_⟩
    rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y) with hy₁ | hy₂
    · exact (bridge_toSCC_ne hdisj hcov hu hcross hy₁ x.2 hyx).elim
    · exact ⟨y, hy₂, (bridge_toSCC_eq_iff_right hdisj hcov hu hcross hy₂ x.2).mp hyx, rfl⟩

private lemma bridge_nat_card_eq [Finite V]
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) :
    Nat.card V = Nat.card S₁ + Nat.card S₂ := by
  classical
  have hS₂ : S₂ = S₁ᶜ := Set.ext fun x ↦ ⟨fun hx2 hx1 ↦ Set.disjoint_left.mp hdisj hx1 hx2,
    fun hx1 ↦ ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x)).resolve_left hx1⟩
  simpa [Nat.card_sum] using (Nat.card_congr
    ((Equiv.sumCongr (Equiv.refl S₁) (Set.equivOfEq hS₂)).trans (Equiv.Set.sumCompl S₁))).symm

private lemma lift_pair_image_ncard {S : Set V} (Q : Set (S × S)) :
    ((fun p : S × S ↦ (p.1.1, p.2.1)) '' Q).ncard = Q.ncard :=
  Set.ncard_image_of_injective _ fun _ _ h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private lemma bridge_ncard_split [Finite V]
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
    (hu : u ∈ S₁) (hv : v ∈ S₂) (P : V × V → Prop)
    (hPuv : P (u, v))
    (hPcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → P (a, b) → a = u ∧ b = v)
    (Q₁ : Set (S₁ × S₁)) (Q₂ : Set (S₂ × S₂))
    (hQ₁ : ∀ a b : V, (∃ ha : a ∈ S₁, ∃ hb : b ∈ S₁, (⟨a, ha⟩, ⟨b, hb⟩) ∈ Q₁) ↔
      P (a, b) ∧ a ∈ S₁ ∧ b ∈ S₁)
    (hQ₂ : ∀ a b : V, (∃ ha : a ∈ S₂, ∃ hb : b ∈ S₂, (⟨a, ha⟩, ⟨b, hb⟩) ∈ Q₂) ↔
      P (a, b) ∧ a ∈ S₂ ∧ b ∈ S₂) :
    {p : V × V | P p}.ncard = Q₁.ncard + Q₂.ncard + 1 := by
  let A₁ : Set (V × V) := {p | P p ∧ p.1 ∈ S₁ ∧ p.2 ∈ S₁}
  let A₂ : Set (V × V) := {p | P p ∧ p.1 ∈ S₂ ∧ p.2 ∈ S₂}
  have hpart : {p : V × V | P p} = (A₁ ∪ A₂) ∪ {(u, v)} := by
    ext ⟨a, b⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
      A₁, A₂]
    constructor
    · intro hp
      rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ a) with ha₁ | ha₂ <;>
        rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ b) with hb₁ | hb₂
      · exact .inl (.inl ⟨hp, ha₁, hb₁⟩)
      · exact .inr (hPcross a b (.inl ⟨ha₁, hb₂⟩) hp)
      · exact .inr (hPcross a b (.inr ⟨ha₂, hb₁⟩) hp)
      · exact .inl (.inr ⟨hp, ha₂, hb₂⟩)
    · rintro ((⟨hp, _, _⟩ | ⟨hp, _, _⟩) | ⟨rfl, rfl⟩); exacts [hp, hp, hPuv]
  have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
    Set.disjoint_left.mp hdisj h1.2.1 h2.2.1
  have hd12uv : Disjoint (A₁ ∪ A₂) {(u, v)} := Set.disjoint_singleton_right.mpr fun h ↦
    h.elim (fun h1 ↦ Set.disjoint_left.mp hdisj h1.2.2 hv)
      (fun h2 ↦ Set.disjoint_left.mp hdisj hu h2.2.1)
  have h1 : A₁.ncard = Q₁.ncard := by
    have himg : (fun p : S₁ × S₁ ↦ (p.1.1, p.2.1)) '' Q₁ = A₁ := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Prod.exists, Subtype.exists, Prod.mk.injEq, A₁,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, y, hy, hq, hxa, hyb⟩ ↦ (hQ₁ a b).mp ⟨hxa ▸ hx, hyb ▸ hy,
          by subst hxa hyb; exact hq⟩,
        fun h ↦ let ⟨ha, hb, hq⟩ := (hQ₁ a b).mpr h; ⟨a, ha, b, hb, hq, rfl, rfl⟩⟩
    rw [← himg, lift_pair_image_ncard Q₁]
  have h2 : A₂.ncard = Q₂.ncard := by
    have himg : (fun p : S₂ × S₂ ↦ (p.1.1, p.2.1)) '' Q₂ = A₂ := by
      ext ⟨a, b⟩; simp only [Set.mem_image, Prod.exists, Subtype.exists, Prod.mk.injEq, A₂,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, y, hy, hq, hxa, hyb⟩ ↦ (hQ₂ a b).mp ⟨hxa ▸ hx, hyb ▸ hy,
          by subst hxa hyb; exact hq⟩,
        fun h ↦ let ⟨ha, hb, hq⟩ := (hQ₂ a b).mpr h; ⟨a, ha, b, hb, hq, rfl, rfl⟩⟩
    rw [← himg, lift_pair_image_ncard Q₂]
  rw [hpart, Set.ncard_union_eq hd12uv (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, h1, h2]

private lemma bridge_arcSet_ncard_eq [Finite V]
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁) (hv : v ∈ S₂)
    (huv : D.Adj u v)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v) :
    D.arcSet.ncard = (D.induce S₁).arcSet.ncard + (D.induce S₂).arcSet.ncard + 1 :=
  bridge_ncard_split hdisj hcov hu hv (fun p ↦ D.Adj p.1 p.2) huv hcross
    (D.induce S₁).arcSet (D.induce S₂).arcSet
    (fun _ _ ↦ ⟨fun ⟨ha, hb, h⟩ ↦ ⟨Digraph.induce_adj.mp h, ha, hb⟩,
      fun ⟨h, ha, hb⟩ ↦ ⟨ha, hb, Digraph.induce_adj.mpr h⟩⟩)
    (fun _ _ ↦ ⟨fun ⟨ha, hb, h⟩ ↦ ⟨Digraph.induce_adj.mp h, ha, hb⟩,
      fun ⟨h, ha, hb⟩ ↦ ⟨ha, hb, Digraph.induce_adj.mpr h⟩⟩)

/-- Across a single-bridge partition, the inter-SCC arc count equals the sum of the two sides plus
`1` for the bridge arc. -/
lemma bridge_interSccArcCount_eq [Finite V]
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁) (hv : v ∈ S₂)
    (huv : D.Adj u v)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v) :
    interSccArcCount D = interSccArcCount (D.induce S₁) + interSccArcCount (D.induce S₂) + 1 := by
  simp only [interSccArcCount_def]
  exact bridge_ncard_split hdisj hcov hu hv (fun p ↦ D.Adj p.1 p.2 ∧ D.toSCC p.1 ≠ D.toSCC p.2)
    ⟨huv, bridge_toSCC_ne hdisj hcov hu hcross hu hv⟩ (fun a b hs h ↦ hcross a b hs h.1) _ _
    (fun a b ↦ ⟨fun ⟨ha, hb, h⟩ ↦ ⟨⟨Digraph.induce_adj.mp h.1, fun heq ↦
        h.2 ((bridge_toSCC_eq_iff_left hdisj hcov hu hcross ha hb).mp heq)⟩, ha, hb⟩,
      fun ⟨h, ha, hb⟩ ↦ ⟨ha, hb, Digraph.induce_adj.mpr h.1, fun heq ↦
        h.2 ((bridge_toSCC_eq_iff_left hdisj hcov hu hcross ha hb).mpr heq)⟩⟩)
    (fun a b ↦ ⟨fun ⟨ha, hb, h⟩ ↦ ⟨⟨Digraph.induce_adj.mp h.1, fun heq ↦
        h.2 ((bridge_toSCC_eq_iff_right hdisj hcov hu hcross ha hb).mp heq)⟩, ha, hb⟩,
      fun ⟨h, ha, hb⟩ ↦ ⟨ha, hb, Digraph.induce_adj.mpr h.1, fun heq ↦
        h.2 ((bridge_toSCC_eq_iff_right hdisj hcov hu hcross ha hb).mpr heq)⟩⟩)

private lemma bridge_feedbackVertexNumber_eq [Finite V]
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v) :
    D.feedbackVertexNumber =
      (D.induce S₁).feedbackVertexNumber + (D.induce S₂).feedbackVertexNumber := by
  classical
  have : Fintype D.SCC := Fintype.ofFinite _
  have : Fintype (D.induce S₁).SCC := Fintype.ofFinite _
  have : Fintype (D.induce S₂).SCC := Fintype.ofFinite _
  rw [Digraph.feedbackVertexNumber_eq_sum_scc D,
    Digraph.feedbackVertexNumber_eq_sum_scc (D.induce S₁),
    Digraph.feedbackVertexNumber_eq_sum_scc (D.induce S₂),
    ← (bridgeSccEquiv hdisj hcov hu hcross).sum_comp, Fintype.sum_sum_type]
  have ⟨h1, h2⟩ := bridge_scc_carrier_iso hdisj hcov hu hcross
  congr 1
  · exact Finset.sum_congr rfl fun C₁ _ ↦ (h1 C₁).some.feedbackVertexNumber_eq
  · exact Finset.sum_congr rfl fun C₂ _ ↦ (h2 C₂).some.feedbackVertexNumber_eq

end BridgeSplit


section SccAndDegrees

/-- Every strongly connected component of a digraph in `InClassH` is isomorphic to `H1`, `H2`, or
`H3`. -/
theorem InClassH.scc_iso {V : Type u} {D : Digraph V} (hD : InClassH D) :
    ∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1) ∨
      Nonempty ((D.induce C.carrier).Iso H2) ∨
      Nonempty ((D.induce C.carrier).Iso H3) := by
  induction hD with
  | of_iso_H1 h =>
    intro C; obtain ⟨ψ⟩ := iso_scc_of_isStronglyConnected
      (isStronglyConnected_of_iso h.some H1_isStronglyConnected) C
    exact .inl ⟨ψ.trans h.some⟩
  | of_iso_H2 h =>
    intro C; obtain ⟨ψ⟩ := iso_scc_of_isStronglyConnected
      (isStronglyConnected_of_iso h.some H2_isStronglyConnected) C
    exact .inr (.inl ⟨ψ.trans h.some⟩)
  | of_iso_H3 h =>
    intro C; obtain ⟨ψ⟩ := iso_scc_of_isStronglyConnected
      (isStronglyConnected_of_iso h.some H3_isStronglyConnected) C
    exact .inr (.inr ⟨ψ.trans h.some⟩)
  | join S₁ S₂ hdisj hcov u v hu _ _ hcross _ _ ih₁ ih₂ =>
    intro C; have ⟨h1, h2⟩ := bridge_scc_carrier_iso hdisj hcov hu hcross
    obtain ⟨s, rfl⟩ := (bridgeSccEquiv hdisj hcov hu hcross).surjective C
    rcases s with C₁ | C₂
    · obtain ⟨ψ⟩ := h1 C₁
      rcases ih₁ C₁ with h | h | h
      · exact .inl ⟨ψ.symm.trans h.some⟩
      · exact .inr (.inl ⟨ψ.symm.trans h.some⟩)
      · exact .inr (.inr ⟨ψ.symm.trans h.some⟩)
    · obtain ⟨ψ⟩ := h2 C₂
      rcases ih₂ C₂ with h | h | h
      · exact .inl ⟨ψ.symm.trans h.some⟩
      · exact .inr (.inl ⟨ψ.symm.trans h.some⟩)
      · exact .inr (.inr ⟨ψ.symm.trans h.some⟩)

/-- Every vertex of a digraph in `InClassH` has out-degree at least `1`. -/
theorem InClassH.one_le_outDegree {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (v : V) : 1 ≤ D.outDegree v := by
  classical
  have : Fintype (D.toSCC v).carrier := Fintype.ofFinite _
  have hle : (D.induce (D.toSCC v).carrier).outDegree ⟨v, rfl⟩ ≤ D.outDegree v := by
    rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.induce_adj] using hw
  refine le_trans ?_ hle
  rcases hD.scc_iso (D.toSCC v) with h | h | h
  · rw [← h.some.outDegree_eq]; exact H1_outDegree_pos _
  · rw [← h.some.outDegree_eq]; exact H2_outDegree_pos _
  · rw [← h.some.outDegree_eq]; exact H3_outDegree_pos _

/-- Every vertex of a digraph in `InClassH` has in-degree at least `1`. -/
theorem InClassH.one_le_inDegree {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (v : V) : 1 ≤ D.inDegree v := by
  simpa using hD.reverse.one_le_outDegree v

/-- Every vertex of a digraph in `InClassH` has total degree at least `2`. -/
theorem InClassH.two_le_totalDegree {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (v : V) : 2 ≤ D.totalDegree v := by
  rw [Digraph.totalDegree_def]; have := hD.one_le_outDegree v; have := hD.one_le_inDegree v; omega


end SccAndDegrees

/-! ### Section 4: Lemma `Hlemma` (Parts (a)–(d)) -/

section HlemmaSection

private lemma Hlemma_a_aux {V : Type u} {D : Digraph V} (hD : InClassH D) :
    7 * D.feedbackVertexNumber = Nat.card V + D.arcSet.ncard + 1 := by
  induction hD with
  | of_iso_H1 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 3) φ.symm.toEquiv
    rw [← φ.feedbackVertexNumber_eq, H1_fvs, Nat.card_congr φ.toEquiv, Nat.card_fin,
      ← Digraph.arcCount_def, ← φ.arcCount_eq, H1_arcCount]
  | of_iso_H2 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 5) φ.symm.toEquiv
    rw [← φ.feedbackVertexNumber_eq, H2_fvs, Nat.card_congr φ.toEquiv, Nat.card_fin,
      ← Digraph.arcCount_def, ← φ.arcCount_eq, H2_arcCount]
  | of_iso_H3 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 5) φ.symm.toEquiv
    rw [← φ.feedbackVertexNumber_eq, H3_fvs, Nat.card_congr φ.toEquiv, Nat.card_fin,
      ← Digraph.arcCount_def, ← φ.arcCount_eq, H3_arcCount]
  | join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂ ih₁ ih₂ =>
    have : Finite _ := (InClassH.join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂).finite
    rw [bridge_feedbackVertexNumber_eq hdisj hcov hu hcross,
      bridge_nat_card_eq hdisj hcov, bridge_arcSet_ncard_eq hdisj hcov hu hv huv hcross]; omega

/-- **Lemma `Hlemma` (a) (integer form)**: every `H ∈ ℋ` satisfies
`7 * fvs(H) = |V(H)| + |A(H)| + 1`. -/
theorem Hlemma_a {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D) :
    7 * D.feedbackVertexNumber = Fintype.card V + D.arcCount + 1 := by
  rw [← Nat.card_eq_fintype_card, Digraph.arcCount_def]; exact Hlemma_a_aux hD

/-- **Lemma `Hlemma` (a) (real form)**: every `H ∈ ℋ` satisfies
`fvs(H) = (|V(H)| + |A(H)| + 1) / 7`. -/
theorem Hlemma_a_real {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D) :
    (D.feedbackVertexNumber : ℝ) = ((Fintype.card V : ℝ) + (D.arcCount : ℝ) + 1) / 7 := by
  have : (7 : ℝ) * D.feedbackVertexNumber = Fintype.card V + D.arcCount + 1 := by
    exact_mod_cast Hlemma_a hD
  linarith

private lemma exists_fvs_mem_of_iso {V : Type u} {W : Type*} {D : Digraph V} {E : Digraph W}
    [Finite V] [Finite W] (φ : D.Iso E)
    (hmem : ∀ w : W, ∃ F0 : Set W, E.IsFeedbackVertexSet F0 ∧ F0.ncard =
      E.feedbackVertexNumber ∧ w ∈ F0) (v : V) :
    ∃ F : Set V, D.IsFeedbackVertexSet F ∧ F.ncard = D.feedbackVertexNumber ∧ v ∈ F := by
  obtain ⟨F0, hF0, hc0, hv0⟩ := hmem (φ v)
  refine ⟨φ ⁻¹' F0, φ.isFeedbackVertexSet_preimage_iff.mpr hF0, ?_, hv0⟩
  rw [← Set.ncard_image_of_injective (φ ⁻¹' F0) φ.injective,
    Set.image_preimage_eq F0 φ.surjective, hc0, φ.feedbackVertexNumber_eq]

/-- **Lemma `Hlemma` (b)**: every strong component of `H ∈ ℋ` is isomorphic to `H1`, `H2`, or `H3`,
and any vertex subset `X` meeting each strong component in at most one vertex extends to a minimum
feedback vertex set of `H`. -/
theorem Hlemma_b {V : Type u} {D : Digraph V} (hD : InClassH D) :
    (∀ C : D.SCC, Nonempty ((D.induce C.carrier).Iso H1) ∨
      Nonempty ((D.induce C.carrier).Iso H2) ∨
      Nonempty ((D.induce C.carrier).Iso H3)) ∧
    ∀ X : Set V, (∀ C : D.SCC, (C.carrier ∩ X).ncard ≤ 1) →
      ∃ F : Set V, D.IsFeedbackVertexSet F ∧ F.ncard = D.feedbackVertexNumber ∧ X ⊆ F := by
  classical
  refine ⟨hD.scc_iso, fun X hX ↦ ?_⟩
  have : Finite V := hD.finite
  have : Fintype V := Fintype.ofFinite V
  have : Fintype D.SCC := Fintype.ofFinite D.SCC
  have hcomp : ∀ C : D.SCC, ∃ FC : Set C.carrier,
      (D.induce C.carrier).IsFeedbackVertexSet FC ∧
      FC.ncard = (D.induce C.carrier).feedbackVertexNumber ∧
      (Subtype.val ⁻¹' X : Set C.carrier) ⊆ FC := by
    intro C
    have hsub_le : (Subtype.val ⁻¹' X : Set C.carrier).ncard ≤ 1 := by
      have himg : Subtype.val '' (Subtype.val ⁻¹' X : Set C.carrier) = C.carrier ∩ X := by
        ext y; simp [and_comm]
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]; exact hX C
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hsub_le with hempty | ⟨x, hx⟩
    · obtain ⟨FC, hFC, hcard⟩ := (D.induce C.carrier).exists_isFeedbackVertexSet_ncard_eq
      exact ⟨FC, hFC, hcard, by rw [hempty]; exact Set.empty_subset _⟩
    · have hex_mem : ∀ v : C.carrier, ∃ FC : Set C.carrier,
          (D.induce C.carrier).IsFeedbackVertexSet FC ∧
          FC.ncard = (D.induce C.carrier).feedbackVertexNumber ∧ v ∈ FC := by
        rcases hD.scc_iso C with h | h | h
        · exact exists_fvs_mem_of_iso h.some fun w ↦ by
            simpa [H1_fvs] using H1_exists_fvs_mem w
        · exact exists_fvs_mem_of_iso h.some fun w ↦ by
            simpa [H2_fvs] using H2_exists_fvs_mem w
        · exact exists_fvs_mem_of_iso h.some fun w ↦ by
            simpa [H3_fvs] using H3_exists_fvs_mem w
      obtain ⟨FC, hFC, hcard, hxFC⟩ := hex_mem x
      exact ⟨FC, hFC, hcard, by rw [hx]; exact Set.singleton_subset_iff.mpr hxFC⟩
  choose FC hFC hcard hsub using hcomp
  let F : Set V := ⋃ C : D.SCC, Subtype.val '' FC C
  have hpre : ∀ C : D.SCC, (Subtype.val ⁻¹' F : Set C.carrier) = FC C := by
    intro C; ext ⟨y, hy⟩; simp only [F, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun ⟨C', ⟨a, ha⟩, haF, hay⟩ ↦ ?_, fun hyF ↦ ⟨C, ⟨y, hy⟩, hyF, rfl⟩⟩
    have hCC' : C' = C := by
      by_contra hne
      have hay' : a = y := hay
      exact Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) ha (hay' ▸ hy)
    subst hCC'; exact (Subtype.ext hay : (⟨a, ha⟩ : C'.carrier) = ⟨y, hy⟩) ▸ haF
  refine ⟨F, Digraph.isFeedbackVertexSet_iff_forall_scc.mpr fun C ↦ (hpre C) ▸ hFC C, ?_,
    fun x hx ↦ Set.mem_iUnion.mpr ⟨D.toSCC x, ⟨x, rfl⟩, hsub (D.toSCC x) hx, rfl⟩⟩
  rw [Digraph.feedbackVertexNumber_eq_sum_scc D]
  have hbiUnion : ∀ (s : Finset D.SCC),
      (⋃ C ∈ s, Subtype.val '' FC C).ncard = ∑ C ∈ s, (Subtype.val '' FC C).ncard := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hat,
        Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), ih]
      rw [Set.disjoint_iUnion_right]; intro b; rw [Set.disjoint_iUnion_right]; intro hb
      exact (Digraph.SCC.disjoint_carrier_of_ne (C₁ := a) (C₂ := b)
        (fun h ↦ hat (h ▸ hb))).mono
        (by rintro _ ⟨q, _, rfl⟩; exact q.2) (by rintro _ ⟨q, _, rfl⟩; exact q.2)
  have hEq : F = ⋃ C ∈ (Finset.univ : Finset D.SCC), Subtype.val '' FC C := by ext y; simp [F]
  rw [hEq, hbiUnion Finset.univ]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, hcard C]

private lemma two_mul_arcSet_add_four_le_aux {V : Type u} {D : Digraph V} (hD : InClassH D) :
    2 * D.arcSet.ncard + 4 ≤ 4 * Nat.card V := by
  induction hD with
  | of_iso_H1 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 3) φ.symm.toEquiv
    rw [Nat.card_congr φ.toEquiv, Nat.card_fin, ← Digraph.arcCount_def, ← φ.arcCount_eq,
      H1_arcCount]; decide
  | of_iso_H2 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 5) φ.symm.toEquiv
    rw [Nat.card_congr φ.toEquiv, Nat.card_fin, ← Digraph.arcCount_def, ← φ.arcCount_eq,
      H2_arcCount]
  | of_iso_H3 h =>
    have ⟨φ⟩ := h; have : Fintype _ := Fintype.ofEquiv (Fin 5) φ.symm.toEquiv
    rw [Nat.card_congr φ.toEquiv, Nat.card_fin, ← Digraph.arcCount_def, ← φ.arcCount_eq,
      H3_arcCount]
  | join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂ ih₁ ih₂ =>
    have : Finite _ := (InClassH.join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂).finite
    rw [bridge_nat_card_eq hdisj hcov, bridge_arcSet_ncard_eq hdisj hcov hu hv huv hcross]; omega

/-- Every `H ∈ ℋ` satisfies `2 * |A(H)| + 4 ≤ 4 * |V(H)|`. -/
theorem InClassH.two_mul_arcCount_add_four_le {V : Type u} [Fintype V] {D : Digraph V}
    (hD : InClassH D) : 2 * D.arcCount + 4 ≤ 4 * Fintype.card V := by
  rw [← Nat.card_eq_fintype_card, Digraph.arcCount_def]; exact two_mul_arcSet_add_four_le_aux hD

/-- **Lemma `Hlemma` (c)**: if `H ∈ ℋ` is isomorphic to neither `H2` nor `H3`, then
`2 * |A(H)| + 6 ≤ 4 * |V(H)|`. -/
theorem Hlemma_c {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (h2 : IsEmpty (D.Iso H2)) (h3 : IsEmpty (D.Iso H3)) :
    2 * D.arcCount + 6 ≤ 4 * Fintype.card V := by
  cases hD with
  | of_iso_H1 h =>
    have ⟨φ⟩ := h
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin, ← φ.arcCount_eq, H1_arcCount]
  | of_iso_H2 h => exact (h2.false h.some).elim
  | of_iso_H3 h => exact (h3.false h.some).elim
  | join S₁ S₂ hdisj hcov u v hu hv huv hcross h₁ h₂ =>
    rw [← Nat.card_eq_fintype_card, Digraph.arcCount_def,
      bridge_nat_card_eq hdisj hcov, bridge_arcSet_ncard_eq hdisj hcov hu hv huv hcross]
    have := two_mul_arcSet_add_four_le_aux h₁
    have := two_mul_arcSet_add_four_le_aux h₂; omega

/-- **Lemma `Hlemma` (c) (`ℤ` degree-sum form)**: if `H ∈ ℋ` is isomorphic to neither `H2` nor `H3`,
then `∑ x, (4 - d(x)) ≥ 6` in `ℤ` (without requiring `Δ(H) ≤ 4`). -/
theorem Hlemma_c_int {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (h2 : IsEmpty (D.Iso H2)) (h3 : IsEmpty (D.Iso H3)) :
    (6 : ℤ) ≤ ∑ x : V, ((4 : ℤ) - (D.totalDegree x : ℤ)) := by
  have hc := Hlemma_c hD h2 h3
  have hsum : ∑ x : V, (D.totalDegree x : ℤ) = (2 * D.arcCount : ℕ) := by
    exact_mod_cast D.sum_totalDegree_eq_two_mul_arcCount
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]; omega

/-- **Lemma `Hlemma` (c) (`ℕ` degree-sum form)**: if `H ∈ ℋ` satisfies `Δ(H) ≤ 4` and is isomorphic
to neither `H2` nor `H3`, then `∑ x, (4 - d(x)) ≥ 6`. -/
theorem Hlemma_c_sum {V : Type u} [Fintype V] {D : Digraph V} (hD : InClassH D)
    (hdeg : D.maxTotalDegree ≤ 4) (h2 : IsEmpty (D.Iso H2)) (h3 : IsEmpty (D.Iso H3)) :
    6 ≤ ∑ x : V, (4 - D.totalDegree x) := by
  have := Hlemma_c hD h2 h3
  have := sum_four_sub_totalDegree_add D (Digraph.maxTotalDegree_le_iff.mp hdeg); omega

/-- **Lemma `Hlemma` (d)**: if `H` is isomorphic to `H2` or `H3`, then
`2 * |A(H)| + 4 = 4 * |V(H)|`. -/
theorem Hlemma_d {V : Type u} [Fintype V] {D : Digraph V}
    (h : Nonempty (D.Iso H2) ∨ Nonempty (D.Iso H3)) :
    2 * D.arcCount + 4 = 4 * Fintype.card V := by
  rcases h with h2 | h3
  · obtain ⟨φ⟩ := h2
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin, ← φ.arcCount_eq, H2_arcCount]
  · obtain ⟨φ⟩ := h3
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin, ← φ.arcCount_eq, H3_arcCount]

/-- **Lemma `Hlemma` (d) (`ℤ` degree-sum form)**: if `H` is isomorphic to `H2` or `H3`, then
`∑ x, (4 - d(x)) = 4` in `ℤ`. -/
theorem Hlemma_d_int {V : Type u} [Fintype V] {D : Digraph V}
    (h : Nonempty (D.Iso H2) ∨ Nonempty (D.Iso H3)) :
    ∑ x : V, ((4 : ℤ) - (D.totalDegree x : ℤ)) = 4 := by
  have hd := Hlemma_d h
  have hsum : ∑ x : V, (D.totalDegree x : ℤ) = (2 * D.arcCount : ℕ) := by
    exact_mod_cast D.sum_totalDegree_eq_two_mul_arcCount
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]; omega

/-- **Lemma `Hlemma` (d) (`ℕ` degree-sum form)**: if `H` is isomorphic to `H2` or `H3`, then
`∑ x, (4 - d(x)) = 4`. -/
theorem Hlemma_d_sum {V : Type u} [Fintype V] {D : Digraph V}
    (h : Nonempty (D.Iso H2) ∨ Nonempty (D.Iso H3)) :
    ∑ x : V, (4 - D.totalDegree x) = 4 := by
  have hd := Hlemma_d h
  have hle : ∀ x : V, D.totalDegree x ≤ 4 := by
    rcases h with h2 | h3
    · obtain ⟨φ⟩ := h2; intro x; rw [← φ.totalDegree_eq]
      exact (H2.totalDegree_le_maxTotalDegree (φ x)).trans H2_maxTotalDegree.le
    · obtain ⟨φ⟩ := h3; intro x; rw [← φ.totalDegree_eq]
      exact (H3.totalDegree_le_maxTotalDegree (φ x)).trans H3_maxTotalDegree.le
  have := sum_four_sub_totalDegree_add D hle; omega

/-- Every `H ∈ ℋ` with `Δ(H) ≤ 4` satisfies `4 ≤ ∑ x, (4 - d(x))`. -/
theorem InClassH.four_le_sum_four_sub_totalDegree {V : Type u} [Fintype V] {D : Digraph V}
    (hD : InClassH D) (hdeg : D.maxTotalDegree ≤ 4) :
    4 ≤ ∑ x : V, (4 - D.totalDegree x) := by
  have := hD.two_mul_arcCount_add_four_le
  have := sum_four_sub_totalDegree_add D (Digraph.maxTotalDegree_le_iff.mp hdeg); omega

/-- Every digraph `H ∈ ℋ` possesses at least one vertex of total degree at most `3`. -/
theorem InClassH.exists_totalDegree_le_three {V : Type u} [Fintype V] {D : Digraph V}
    (hD : InClassH D) : ∃ v : V, D.totalDegree v ≤ 3 := by
  by_contra h; push Not at h
  have hsum : 4 * Fintype.card V ≤ ∑ v : V, D.totalDegree v := by
    calc 4 * Fintype.card V = ∑ _v : V, 4 := by simp [mul_comm]
      _ ≤ ∑ v : V, D.totalDegree v := Finset.sum_le_sum fun v _ ↦ h v
  rw [D.sum_totalDegree_eq_two_mul_arcCount] at hsum
  have := hD.two_mul_arcCount_add_four_le; omega

end HlemmaSection


end Papers.arxiv_2512_01676
