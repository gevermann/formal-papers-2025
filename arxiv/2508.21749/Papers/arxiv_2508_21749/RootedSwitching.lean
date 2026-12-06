module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.RootedDefs
import Papers.arxiv_2508_21749.RootedTreeEquiv
import Papers.arxiv_2508_21749.RootedNetworks

/-!
# Rooted Network Tree-Display Bound (`cor:num-net-tree-pairs`)

Formalizes the switching-based `2^r` bound on rooted binary trees displayed by a rooted
network (`card_trees_displayed_le_two_pow`) and pair counting Corollary 7
(`cor_num_net_tree_pairs`) from Section 3 (`main.tex:857-869`, `arXiv:2508.21749v3`).
-/

public section

open Finset Function Relation
open scoped Nat

namespace Papers.arxiv_2508_21749

private lemma dag_induction {V : Type*} [Fintype V] (D : Digraph V)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v)
    (P : V → Prop) (hstep : ∀ v, (∀ w, D.Adj v w → P w) → P v) (v : V) : P v :=
  (Nat.strong_induction_on
    (motive := fun k ↦ ∀ w, Fintype.card V - (σ w).1 = k → P w) _ fun _ ih w _ ↦
      hstep w fun u hwu ↦ ih _ (by have := hσ hwu; have := (σ u).isLt; omega) u rfl) v rfl

private lemma existsUnique_other_parent {n : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork n V) {v u₀ : V} (hv : R.adj.inDegree v = 2)
    (hu₀ : R.adj.Adj u₀ v) : ∃! u₁ : V, u₁ ≠ u₀ ∧ R.adj.Adj u₁ v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_two] at hv; obtain ⟨a, b, hab, hset⟩ := hv
  have hmem : ∀ x, R.adj.Adj x v ↔ x = a ∨ x = b := fun x ↦ by simpa using Finset.ext_iff.mp hset x
  rcases (hmem u₀).mp hu₀ with rfl | rfl
  · exact ⟨b, ⟨hab.symm, (hmem b).mpr (.inr rfl)⟩, fun u ⟨h, hu⟩ ↦ ((hmem u).mp hu).resolve_left h⟩
  · exact ⟨a, ⟨hab, (hmem a).mpr (.inl rfl)⟩, fun u ⟨h, hu⟩ ↦ ((hmem u).mp hu).resolve_right h⟩



section DisplayedTrees

private def adjInList {α : Type*} (a b : α) : List α → Prop
  | x :: y :: t => (x = a ∧ y = b) ∨ adjInList a b (y :: t)
  | _ => False

private lemma adjInList_adj {α : Type*} {r : α → α → Prop} {a b : α} :
    ∀ {l : List α}, l.IsChain r → adjInList a b l → r a b
  | _ :: _ :: _, hc, h =>
    let ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc; h.elim (fun ⟨rfl, rfl⟩ ↦ h1) (adjInList_adj h2)

private lemma adjInList_mem_left {α : Type*} {a b : α} : ∀ {l : List α}, adjInList a b l → a ∈ l
  | _ :: _ :: _, h => h.elim (fun ⟨rfl, _⟩ ↦ .head _) (.tail _ ∘ adjInList_mem_left)

private lemma adjInList_mem_tail {α : Type*} {a b : α} :
    ∀ {x : α} {t : List α}, adjInList a b (x :: t) → b ∈ t
  | _, _ :: _, h => h.elim (fun ⟨_, rfl⟩ ↦ .head _) (.tail _ ∘ adjInList_mem_tail)

private lemma adjInList_mem_init {α : Type*} {a b y : α} :
    ∀ {l : List α}, adjInList a b (l ++ [y]) → a ∈ l
  | [], h => False.elim h
  | [_], h => by rw [List.singleton_append] at h; exact h.elim (·.1 ▸ .head _) False.elim
  | x :: _ :: _, h => by
    rw [List.cons_append] at h
    exact h.elim (fun ⟨rfl, _⟩ ↦ .head _) fun h' ↦ .tail x (adjInList_mem_init h')

private lemma adjInList_prev {α : Type*} {x : α} :
    ∀ {a : α} {t : List α}, x ∈ t → ∃ p, adjInList p x (a :: t)
  | _, [], h => by cases h
  | a, _ :: _, h => (List.mem_cons.mp h).elim (fun e ↦ ⟨a, .inl ⟨rfl, e.symm⟩⟩)
    fun h' ↦ let ⟨p, ha⟩ := adjInList_prev h'; ⟨p, .inr ha⟩

private lemma transGen_of_isChain_mem {α : Type*} {r : α → α → Prop} {x y : α} :
    ∀ {t : List α}, (x :: t).IsChain r → y ∈ t → Relation.TransGen r x y
  | [], _, hy => by cases hy
  | _ :: _, hc, hy => let ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
    (List.mem_cons.mp hy).elim (· ▸ .single h1) (.head h1 ∘ transGen_of_isChain_mem h2)

private lemma reflTransGen_of_isChain_mem {α : Type*} {r : α → α → Prop} {x y : α}
    {t : List α} (hc : (x :: t).IsChain r) (hy : y ∈ x :: t) : ReflTransGen r x y :=
  (List.mem_cons.mp hy).elim (· ▸ .refl) fun hy' ↦
    (transGen_of_isChain_mem hc hy').to_reflTransGen

private lemma isChain_mono {α : Type*} {r s : α → α → Prop} (hrs : ∀ ⦃a b⦄, r a b → s a b) :
    ∀ {l : List α}, l.IsChain r → l.IsChain s
  | [], _ => .nil | [_], _ => .singleton _
  | _ :: _ :: _, hc => let ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
    List.isChain_cons_cons.mpr ⟨hrs h1, isChain_mono hrs h2⟩

private lemma isChain_adjInList {α : Type*} :
    ∀ {l : List α}, l.IsChain (fun a b ↦ adjInList a b l)
  | [] => .nil | [_] => .singleton _
  | _ :: _ :: _ =>
    List.isChain_cons_cons.mpr ⟨.inl ⟨rfl, rfl⟩, isChain_mono (fun _ _ ↦ .inr) isChain_adjInList⟩

private lemma adjInList_unique_prev {α : Type*} {D : Digraph α} (hacyc : D.IsAcyclic)
    {a₁ a₂ b : α} : ∀ {l : List α}, l.IsChain D.Adj → adjInList a₁ b l → adjInList a₂ b l → a₁ = a₂
  | _ :: y :: _, hc, h₁, h₂ => let ⟨_, hc2⟩ := List.isChain_cons_cons.mp hc
    match h₁, h₂ with
    | .inl ⟨rfl, rfl⟩, .inl ⟨rfl, _⟩ => rfl
    | .inl ⟨rfl, rfl⟩, .inr h₂ =>
      absurd (transGen_of_isChain_mem hc2 (adjInList_mem_tail h₂)) (hacyc y)
    | .inr h₁, .inl ⟨rfl, rfl⟩ =>
      absurd (transGen_of_isChain_mem hc2 (adjInList_mem_tail h₁)) (hacyc y)
    | .inr h₁, .inr h₂ => adjInList_unique_prev hacyc hc2 h₁ h₂

private lemma adjInList_unique_next {α : Type*} {D : Digraph α} (hacyc : D.IsAcyclic)
    {a b₁ b₂ : α} : ∀ {l : List α}, l.IsChain D.Adj → adjInList a b₁ l → adjInList a b₂ l → b₁ = b₂
  | x :: _ :: _, hc, h₁, h₂ => let ⟨hc1, hc2⟩ := List.isChain_cons_cons.mp hc
    match h₁, h₂ with
    | .inl ⟨rfl, rfl⟩, .inl ⟨_, rfl⟩ => rfl
    | .inl ⟨rfl, rfl⟩, .inr h₂ => absurd (TransGen.head' hc1
        (reflTransGen_of_isChain_mem hc2 (adjInList_mem_left h₂))) (hacyc x)
    | .inr h₁, .inl ⟨rfl, rfl⟩ => absurd (TransGen.head' hc1
        (reflTransGen_of_isChain_mem hc2 (adjInList_mem_left h₁))) (hacyc x)
    | .inr h₁, .inr h₂ => adjInList_unique_next hacyc hc2 h₁ h₂

private lemma eq_of_inDegree_le_one {α : Type*} [Fintype α] {D : Digraph α}
    (hle : ∀ z : α, D.inDegree z ≤ 1) {u₁ u₂ v : α} (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) :
    u₁ = u₂ := by_contra fun hne ↦ by
  have h2 : 2 ≤ (D.inNeighborSet v).ncard := (Set.ncard_pair hne).symm.trans_le <|
    Set.ncard_le_ncard (fun _ hy ↦ hy.elim (· ▸ h₁) (· ▸ h₂)) (Set.toFinite _)
  rw [← Digraph.inDegree_eq_ncard] at h2; have := hle v; omega

private lemma reflTransGen_comparable_deg {α : Type*} [Fintype α] (D : Digraph α)
    (hle : ∀ z : α, D.inDegree z ≤ 1) {a b w : α} (ha : ReflTransGen D.Adj a w)
    (hb : ReflTransGen D.Adj b w) : ReflTransGen D.Adj a b ∨ ReflTransGen D.Adj b a := by
  induction hb generalizing a with
  | refl => exact .inl ha
  | @tail u _ hb' huz ih => cases ha with
    | refl => exact .inr (hb'.tail huz)
    | @tail _ _ hax hxz => obtain rfl := eq_of_inDegree_le_one hle huz hxz; exact ih hax

private lemma not_reachable_both_children_deg {α : Type*} [Fintype α] (D : Digraph α)
    (hacyc : D.IsAcyclic) (hle : ∀ z : α, D.inDegree z ≤ 1) {v c₁ c₂ w : α} (hc₁ : D.Adj v c₁)
    (hc₂ : D.Adj v c₂) (hne : c₁ ≠ c₂) (hr₁ : ReflTransGen D.Adj c₁ w)
    (hr₂ : ReflTransGen D.Adj c₂ w) : False :=
  let go : ∀ {a b : α}, D.Adj v a → D.Adj v b → a ≠ b → ReflTransGen D.Adj a b → False :=
    fun ha hb hne' hab ↦ by
      obtain ⟨u, hau, hub⟩ :=
        TransGen.tail'_iff.mp ((reflTransGen_iff_eq_or_transGen.mp hab).resolve_left hne'.symm)
      obtain rfl := eq_of_inDegree_le_one hle hb hub; exact hacyc v (TransGen.head' ha hau)
  (reflTransGen_comparable_deg D hle hr₁ hr₂).elim (go hc₁ hc₂ hne) (go hc₂ hc₁ hne.symm)

private lemma card_filter_le_of_imp {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

private noncomputable def otherCut {n r : ℕ} (N : RootedNetwork n r)
    (v : Fin (2 * n + 2 * r - 1)) (hv : N.rep.1.adj.inDegree v = 2) : Fin (2 * n + 2 * r - 1) :=
  (existsUnique_other_parent N.rep.1 hv ((canonCut N).cut_adj v hv)).choose

private lemma otherCut_spec {n r : ℕ} (N : RootedNetwork n r)
    (v : Fin (2 * n + 2 * r - 1)) (hv : N.rep.1.adj.inDegree v = 2) :
    otherCut N v hv ≠ (canonCut N).cut v hv ∧ N.rep.1.adj.Adj (otherCut N v hv) v ∧
      ∀ u, N.rep.1.adj.Adj u v → u = (canonCut N).cut v hv ∨ u = otherCut N v hv :=
  have hs := (existsUnique_other_parent N.rep.1 hv ((canonCut N).cut_adj v hv)).choose_spec
  ⟨hs.1.1, hs.1.2, fun u hu ↦
    if hc : u = (canonCut N).cut v hv then .inl hc else .inr (hs.2 u ⟨hc, hu⟩)⟩

private noncomputable def rcAdj {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) : Digraph (Fin (2 * n + 2 * r - 1)) where
  Adj u v := N.rep.1.adj.Adj u v ∧ ∀ hv : N.rep.1.adj.inDegree v = 2,
    u = if c ⟨v, mem_reticFinset.mpr hv⟩ then (canonCut N).cut v hv else otherCut N v hv

private lemma rcAdj_isAcyclic {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) : (rcAdj N c).IsAcyclic := fun v hv ↦ by
  have lift : ∀ {x y}, TransGen (rcAdj N c).Adj x y → TransGen N.rep.1.adj.Adj x y := fun {x y} h ↦
    by induction h with | single h => exact .single h.1 | tail _ h ih => exact .tail ih h.1
  exact N.rep.1.acyclic v (lift hv)

private lemma rcAdj_inDegree_le_one {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) (v : Fin (2 * n + 2 * r - 1)) :
    (rcAdj N c).inDegree v ≤ 1 := by
  classical
  by_cases hv : N.rep.1.adj.inDegree v = 2
  · rw [Digraph.inDegree_eq_card_filter, Finset.card_le_one]; intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact (ha.2 hv).trans (hb.2 hv).symm
  · have hle : (rcAdj N c).inDegree v ≤ N.rep.1.adj.inDegree v := by
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      exact card_filter_le_of_imp _ _ fun _ hu ↦ hu.1
    have := N.rep.1.binary_in v; omega

private lemma rcAdj_outDegree_le_two {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) (v : Fin (2 * n + 2 * r - 1)) :
    (rcAdj N c).outDegree v ≤ 2 := by
  classical
  have h := N.rep.1.binary_out v; rw [Digraph.outDegree_eq_card_filter] at h ⊢
  exact (card_filter_le_of_imp _ _ fun _ hw ↦ hw.1).trans h

private def Survive {n r : ℕ} (N : RootedNetwork n r) (c : reticFinset N.rep.1 → Bool)
    (v : Fin (2 * n + 2 * r - 1)) : Prop :=
  ∃ ℓ, ReflTransGen (rcAdj N c).Adj v ℓ ∧ N.rep.1.leafLab ℓ ≠ 0

private noncomputable def survChildren {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) (v : Fin (2 * n + 2 * r - 1)) :
    Finset (Fin (2 * n + 2 * r - 1)) := by
  classical exact Finset.univ.filter fun w ↦ (rcAdj N c).Adj v w ∧ Survive N c w

private def IsBranch {n r : ℕ} (N : RootedNetwork n r) (c : reticFinset N.rep.1 → Bool)
    (v : Fin (2 * n + 2 * r - 1)) : Prop :=
  N.rep.1.leafLab v ≠ 0 ∨ (survChildren N c v).card = 2

private lemma card_survChildren_le_two {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) (v : Fin (2 * n + 2 * r - 1)) :
    (survChildren N c v).card ≤ 2 := by
  classical
  have h := rcAdj_outDegree_le_two N c v; rw [Digraph.outDegree_eq_card_filter] at h
  exact (card_filter_le_of_imp _ _ fun _ hw ↦ hw.1).trans h

private lemma card_survChildren_eq_one {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) {v : Fin (2 * n + 2 * r - 1)}
    (hs : Survive N c v) (hnb : ¬ IsBranch N c v) : (survChildren N c v).card = 1 := by
  classical
  have hlab : N.rep.1.leafLab v = 0 := by_contra fun h ↦ hnb (.inl h)
  have hne2 : (survChildren N c v).card ≠ 2 := fun h ↦ hnb (.inr h)
  rcases hs with ⟨ℓ, hvℓ, hℓ⟩; rcases ReflTransGen.cases_head hvℓ with rfl | ⟨w, hvw, hwℓ⟩
  · exact absurd hlab hℓ
  · have hpos : 0 < (survChildren N c v).card := Finset.card_pos.mpr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw, ℓ, hwℓ, hℓ⟩⟩
    have := card_survChildren_le_two N c v; omega

private def CollapsedAdj {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) (u v : Fin (2 * n + 2 * r - 1)) : Prop :=
  ∃ l : List (Fin (2 * n + 2 * r - 1)),
    (u :: (l ++ [v])).IsChain (rcAdj N c).Adj ∧ ∀ z ∈ l, ¬ IsBranch N c z

private def FollowsBranch {α : Type*} (D : Digraph α) (P : α → Prop) : α → α → List α → Prop
  | x, b, [] => x = b ∧ P b
  | x, b, y :: t => D.Adj x y ∧ ¬ P x ∧ FollowsBranch D P y b t

private lemma followsBranch_reach {α : Type*} {D : Digraph α} {P : α → Prop} {x b : α} :
    ∀ {l : List α}, FollowsBranch D P x b l → ReflTransGen D.Adj x b
  | [], h => h.1 ▸ .refl
  | _ :: _, ⟨hxy, _, h⟩ => (followsBranch_reach h).head hxy

private lemma followsBranch_of_isChain {α : Type*} {D : Digraph α} {P : α → Prop}
    {x b : α} (hb : P b) : ∀ {l : List α},
      (x :: (l ++ [b])).IsChain D.Adj → (∀ z ∈ l, ¬ P z) →
      ∃ rest : List α, D.Adj x ((l ++ [b]).head (by simp)) ∧
        FollowsBranch D P ((l ++ [b]).head (by simp)) b rest
  | [], hc, _ => by rw [List.nil_append, List.isChain_cons_cons] at hc; exact ⟨[], hc.1, rfl, hb⟩
  | y :: _, hc, hnp => by
    rw [List.cons_append, List.isChain_cons_cons] at hc
    obtain ⟨rest, hyw, hfb⟩ := followsBranch_of_isChain hb hc.2 fun z hz ↦ hnp z (.tail _ hz)
    exact ⟨_ :: rest, hc.1, hyw, hnp y (.head _), hfb⟩

private lemma followsBranch_unique {n r : ℕ} (N : RootedNetwork n r)
    (c : reticFinset N.rep.1 → Bool) {b₁ b₂ : Fin (2 * n + 2 * r - 1)}
    (hs₁ : Survive N c b₁) (hs₂ : Survive N c b₂) :
    ∀ {l₁ l₂ : List (Fin (2 * n + 2 * r - 1))} {x : Fin (2 * n + 2 * r - 1)},
      FollowsBranch (rcAdj N c) (IsBranch N c) x b₁ l₁ →
      FollowsBranch (rcAdj N c) (IsBranch N c) x b₂ l₂ → b₁ = b₂
  | [], [], _, h₁, h₂ => h₁.1.symm.trans h₂.1
  | [], _ :: _, _, ⟨h₁, hP⟩, ⟨_, hnP, _⟩ => absurd (h₁ ▸ hP) hnP
  | _ :: _, [], _, ⟨_, hnP, _⟩, ⟨h₂, hP⟩ => absurd (h₂ ▸ hP) hnP
  | y₁ :: _, y₂ :: _, x, ⟨hxy₁, hnP, h₁⟩, ⟨hxy₂, _, h₂⟩ => by
    classical
    obtain ⟨ℓ₁, hℓ₁, hl₁⟩ := hs₁; obtain ⟨ℓ₂, hℓ₂, hl₂⟩ := hs₂
    have hsx : Survive N c x := ⟨ℓ₁, ((followsBranch_reach h₁).trans hℓ₁).head hxy₁, hl₁⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (card_survChildren_eq_one N c hsx hnP)
    have hw₁ : y₁ ∈ survChildren N c x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₁, ℓ₁, (followsBranch_reach h₁).trans hℓ₁, hl₁⟩
    have hw₂ : y₂ ∈ survChildren N c x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₂, ℓ₂, (followsBranch_reach h₂).trans hℓ₂, hl₂⟩
    rw [hw, Finset.mem_singleton] at hw₁ hw₂; subst hw₁ hw₂
    exact followsBranch_unique N c ⟨ℓ₁, hℓ₁, hl₁⟩ ⟨ℓ₂, hℓ₂, hl₂⟩ h₁ h₂

private lemma reachable_leaf_of_reticCount_zero {n : ℕ} {W : Type*} [Fintype W]
    (T : RawRootedNetwork n W) (w : W) :
    ∃ ℓ : W, ReflTransGen T.adj.Adj w ℓ ∧ T.leafLab ℓ ≠ 0 := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp T.acyclic
  refine dag_induction T.adj σ hσ
    (fun u ↦ ∃ ℓ : W, ReflTransGen T.adj.Adj u ℓ ∧ T.leafLab ℓ ≠ 0) (fun u ih ↦ ?_) w
  by_cases ho : T.adj.outDegree u = 0
  · exact ⟨u, .refl, (T.leaf_iff_outDegree_zero u).mpr ho⟩
  · obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp (Nat.pos_of_ne_zero ho)
    obtain ⟨ℓ, hvℓ, hℓ⟩ := ih v huv; exact ⟨ℓ, hvℓ.head huv, hℓ⟩

private lemma displays_exists_switching {n r : ℕ} (N : RootedNetwork n r)
    (T : RootedTree n) (hdisp : N.Displays T) :
    ∃ (c : reticFinset N.rep.1 → Bool) (e : Fin (2 * n - 1) ≃ {x // IsBranch N c x}),
      (∀ u v, T.rep.1.adj.Adj u v ↔ CollapsedAdj N c (e u).1 (e v).1) ∧
      (∀ w, N.rep.1.leafLab (e w).1 = T.rep.1.leafLab w) := by
  classical
  let R := N.rep.1; let T₀ := T.rep.1; have hr₀ : T₀.reticCount = 0 := T.rep.2
  obtain ⟨ι, mid, hinj, hlab, hch, hmid, hdisj⟩ :=
    (RawRootedNetwork.displays_def R T₀).mp ((RootedNetwork.displays_rep_iff N T).mp hdisp)
  let usedArc : Fin (2 * n + 2 * r - 1) → Fin (2 * n + 2 * r - 1) → Prop := fun a b ↦
    ∃ u v : Fin (2 * n - 1), ∃ h : T₀.adj.Adj u v, adjInList a b (ι u :: mid h ++ [ι v])
  let c : reticFinset R → Bool := fun v ↦
    decide (usedArc ((canonCut N).cut v.1 (mem_reticFinset.mp v.2)) v.1)
  have hused_adj : ∀ {a b}, usedArc a b → R.adj.Adj a b :=
    fun ⟨_, _, h, hadj⟩ ↦ adjInList_adj (hch h) hadj
  have hused_uniq_prev : ∀ {a₁ a₂ b}, usedArc a₁ b → usedArc a₂ b → a₁ = a₂ := by
    rintro a₁ a₂ b ⟨u₁, v₁, h₁, ha₁⟩ ⟨u₂, v₂, h₂, ha₂⟩
    have hb : ∀ {u v} {h : T₀.adj.Adj u v} {a},
        adjInList a b (ι u :: mid h ++ [ι v]) → b ∈ mid h ∨ b = ι v :=
      fun ha ↦ by simpa [List.mem_append] using adjInList_mem_tail ha
    have heq : (u₁, v₁) = (u₂, v₂) := by
      by_cases hbr : b ∈ Set.range ι
      · obtain ⟨w₀, rfl⟩ := hbr
        have hv : ∀ {u v} {h : T₀.adj.Adj u v} {a},
            adjInList a (ι w₀) (ι u :: mid h ++ [ι v]) → v = w₀ := fun ha ↦
          hinj (((hb ha).resolve_left fun hm ↦ (hmid _ _ hm).2 ⟨w₀, rfl⟩).symm)
        obtain rfl := hv ha₁; obtain rfl := hv ha₂
        obtain ⟨_, _, hp⟩ :=
          T₀.existsUnique_parent_of_ne_root hr₀ (fun hr ↦ T₀.root_isSource u₁ (hr ▸ h₁))
        exact Prod.ext ((hp u₁ h₁).trans (hp u₂ h₂).symm) rfl
      · exact by_contra fun hne ↦ List.disjoint_left.mp (hdisj h₁ h₂ hne)
          ((hb ha₁).resolve_right fun h ↦ hbr ⟨v₁, h.symm⟩)
          ((hb ha₂).resolve_right fun h ↦ hbr ⟨v₂, h.symm⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact adjInList_unique_prev R.acyclic (hch h₁) ha₁ ha₂
  have hused_uniq_next : ∀ {u₀ v₀} {h₀ : T₀.adj.Adj u₀ v₀} {a b₁ b₂},
      a ∈ mid h₀ → usedArc a b₁ → usedArc a b₂ → b₁ = b₂ := by
    rintro u₀ v₀ h₀ a b₁ b₂ ha₀ ⟨u₁, v₁, h₁, ha₁⟩ ⟨u₂, v₂, h₂, ha₂⟩
    have ha_mem : ∀ {u v} {h : T₀.adj.Adj u v} {b},
        adjInList a b (ι u :: mid h ++ [ι v]) → a ∈ mid h := fun hab ↦
      (List.mem_cons.mp (adjInList_mem_init (by simpa [List.cons_append] using hab))).elim
        (fun hiu ↦ absurd ⟨_, hiu.symm⟩ (hmid h₀ _ ha₀).2) id
    obtain ⟨rfl, rfl⟩ : (u₀, v₀) = (u₁, v₁) :=
      by_contra fun hne ↦ List.disjoint_left.mp (hdisj h₀ h₁ hne) ha₀ (ha_mem ha₁)
    obtain ⟨rfl, rfl⟩ : (u₀, v₀) = (u₂, v₂) :=
      by_contra fun hne ↦ List.disjoint_left.mp (hdisj h₀ h₂ hne) ha₀ (ha_mem ha₂)
    exact adjInList_unique_next R.acyclic (hch h₀) ha₁ ha₂
  have hused_rc : ∀ {a b}, usedArc a b → (rcAdj N c).Adj a b := fun {a b} hab ↦ by
    refine ⟨hused_adj hab, fun hb2 ↦ ?_⟩
    rcases (otherCut_spec N b hb2).2.2 a (hused_adj hab) with ha_cut | ha_oth
    · rw [ite_eq_left (decide_eq_true (ha_cut ▸ hab)), ha_cut]
    · have hc_f : c ⟨b, mem_reticFinset.mpr hb2⟩ = false := decide_eq_false fun hcut ↦
        (otherCut_spec N b hb2).1 (ha_oth.symm.trans (hused_uniq_prev hab hcut))
      rw [ite_eq_right (by simp [hc_f]), ha_oth]
  have hchain_rc : ∀ {u v} (h : T₀.adj.Adj u v),
      (ι u :: mid h ++ [ι v]).IsChain (rcAdj N c).Adj := fun h ↦
    isChain_mono (fun _ _ hab ↦ hused_rc ⟨_, _, h, hab⟩) isChain_adjInList
  have hreach_T : ∀ {u v}, ReflTransGen T₀.adj.Adj u v →
      ReflTransGen (rcAdj N c).Adj (ι u) (ι v) := fun huv ↦ by
    induction huv with | refl => exact .refl | @tail _ _ _ hxy ih =>
      exact ih.trans (reflTransGen_of_isChain_mem (hchain_rc hxy) (by simp))
  have hsurv_range : ∀ w, Survive N c (ι w) := fun w ↦
    let ⟨ℓ, hwℓ, hℓ⟩ := reachable_leaf_of_reticCount_zero T₀ w
    ⟨ι ℓ, hreach_T hwℓ, (hlab ℓ).symm ▸ hℓ⟩
  let U : Fin (2 * n + 2 * r - 1) → Prop := fun x ↦
    x ∈ Set.range ι ∨ ∃ u v : Fin (2 * n - 1), ∃ h : T₀.adj.Adj u v, x ∈ mid h
  have hleaf_range : ∀ ℓ, R.leafLab ℓ ≠ 0 → ℓ ∈ Set.range ι := fun ℓ hℓ ↦ by
    obtain ⟨w, hw, -⟩ :=
      T₀.existsUnique_leafLab (R.leafLab ℓ) (Nat.pos_of_ne_zero hℓ) (R.leafLab_le ℓ)
    exact ⟨w, R.leaf_eq_of_leafLab_eq (by rw [hlab w, hw]; omega) ((hlab w).trans hw)⟩
  have hU_reach : ∀ x, U x → ReflTransGen (rcAdj N c).Adj (ι T₀.root) x := by
    rintro x (⟨w, rfl⟩ | ⟨u, v, h, hx⟩)
    · exact hreach_T (T₀.reachable_from_root_of_reticCount_zero hr₀ w)
    · exact (hreach_T (T₀.reachable_from_root_of_reticCount_zero hr₀ u)).trans
        (reflTransGen_of_isChain_mem (hchain_rc h) (by simp [hx]))
  have hU_parent : ∀ x, U x → x ≠ ι T₀.root → ∃ p, U p ∧ usedArc p x := fun x hx hne ↦ by
    have go : ∀ {u v} (h : T₀.adj.Adj u v), x ∈ mid h ++ [ι v] → ∃ q, U q ∧ usedArc q x := by
      intro u v h hmem; obtain ⟨p, ha⟩ := adjInList_prev hmem
      have hp := List.mem_cons.mp (adjInList_mem_init (by simpa only [List.cons_append] using ha))
      exact ⟨p, hp.elim (· ▸ .inl ⟨_, rfl⟩) (.inr ⟨_, _, h, ·⟩), _, _, h,
        by simpa only [List.cons_append] using ha⟩
    rcases hx with ⟨w, rfl⟩ | ⟨u, v, h, hx⟩
    · obtain ⟨u, huv, -⟩ := T₀.existsUnique_parent_of_ne_root hr₀ (fun hr ↦ hne (congrArg ι hr))
      exact go huv (by simp)
    · exact go h (List.mem_append_left _ hx)
  have hreach_U_cases : ∀ {v y ℓ}, (rcAdj N c).Adj v y → ReflTransGen (rcAdj N c).Adj y ℓ → U ℓ →
      usedArc v y ∨ ReflTransGen (rcAdj N c).Adj y (ι T₀.root) := by
    have hback : ∀ {z ℓ}, ReflTransGen (rcAdj N c).Adj z ℓ → U ℓ → ¬ U z →
        ReflTransGen (rcAdj N c).Adj z (ι T₀.root) := fun hzℓ hℓ hzU ↦ by
      induction hzℓ using ReflTransGen.head_induction_on with
      | refl => exact absurd hℓ hzU
      | @head _ b hab _ ih =>
        by_cases hbU : U b
        · by_cases hbr : b = ι T₀.root
          · exact hbr ▸ .single hab
          · obtain ⟨p, hpU, hpb⟩ := hU_parent b hbU hbr
            exact absurd ((eq_of_inDegree_le_one (rcAdj_inDegree_le_one N c) hab
              (hused_rc hpb)) ▸ hpU) hzU
        · exact (ih hbU).head hab
    intro v y ℓ hvy hyℓ hℓ
    by_cases hyU : U y
    · by_cases hyr : y = ι T₀.root
      · exact .inr (hyr ▸ .refl)
      · obtain ⟨_, -, hpy⟩ := hU_parent y hyU hyr
        exact .inl ((eq_of_inDegree_le_one (rcAdj_inDegree_le_one N c) hvy (hused_rc hpy)) ▸ hpy)
    · exact .inr (hback hyℓ hℓ hyU)
  have hchild_heads : ∀ u, T₀.adj.outDegree u ≠ 0 →
      ∃ (a₁ a₂ : Fin (2 * n - 1)) (h₁ : T₀.adj.Adj u a₁) (h₂ : T₀.adj.Adj u a₂),
        let x₁ := (mid h₁ ++ [ι a₁]).head (by simp)
        let x₂ := (mid h₂ ++ [ι a₂]).head (by simp)
        x₁ ≠ x₂ ∧ survChildren N c (ι u) = {x₁, x₂} := by
    intro u ho
    obtain ⟨a₁, a₂, ha_ne, ha_adj⟩ := T₀.exists_twoChildren_of_reticCount_zero hr₀ ho
    have h₁ : T₀.adj.Adj u a₁ := (ha_adj a₁).mpr (.inl rfl)
    have h₂ : T₀.adj.Adj u a₂ := (ha_adj a₂).mpr (.inr rfl)
    have hx_props : ∀ {a} (ha : T₀.adj.Adj u a),
        (mid ha ++ [ι a]).head (by simp) ∈ survChildren N c (ι u) ∧
          ((mid ha ++ [ι a]).head (by simp) ∈ mid ha ∨
            mid ha = [] ∧ (mid ha ++ [ι a]).head (by simp) = ι a) := fun {a} ha ↦ by
      obtain ⟨ℓ, hℓ, hlabℓ⟩ := hsurv_range a
      cases hm : mid ha with
      | nil =>
        have hmem : ι a ∈ survChildren N c (ι u) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hused_rc ⟨u, a, ha, by simp [hm, adjInList]⟩, ℓ, hℓ, hlabℓ⟩
        exact ⟨by simpa using hmem, .inr ⟨rfl, by simp⟩⟩
      | cons z t =>
        have hc' := hchain_rc ha
        rw [hm, List.cons_append, List.cons_append, List.isChain_cons_cons] at hc'
        have hmem : z ∈ survChildren N c (ι u) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hused_rc ⟨u, a, ha, by simp [hm, adjInList]⟩,
            ℓ, (reflTransGen_of_isChain_mem hc'.2 (by simp)).trans hℓ, hlabℓ⟩
        exact ⟨by simpa using hmem, .inl (by simp)⟩
    obtain ⟨hm₁, hp₁⟩ := hx_props h₁; obtain ⟨hm₂, hp₂⟩ := hx_props h₂
    have hne : (mid h₁ ++ [ι a₁]).head (by simp) ≠ (mid h₂ ++ [ι a₂]).head (by simp) :=
      fun heq ↦ by
        have hne_e : (u, a₁) ≠ (u, a₂) := fun h ↦ ha_ne (congrArg Prod.snd h)
        rcases hp₁ with hm | ⟨_, hx₁⟩ <;> rcases hp₂ with hm' | ⟨_, hx₂⟩
        · exact List.disjoint_left.mp (hdisj h₁ h₂ hne_e) hm (heq ▸ hm')
        · exact (hmid h₁ _ hm).2 ⟨a₂, (heq.trans hx₂).symm⟩
        · exact (hmid h₂ _ hm').2 ⟨a₁, (heq.symm.trans hx₁).symm⟩
        · exact ha_ne (hinj (hx₁.symm.trans (heq.trans hx₂)))
    exact ⟨a₁, a₂, h₁, h₂, hne, (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hm₁, Finset.singleton_subset_iff.mpr hm₂⟩)
      ((card_survChildren_le_two N c (ι u)).trans (by rw [Finset.card_pair hne]))).symm⟩
  have hbranch_iff : ∀ v, IsBranch N c v ↔ v ∈ Set.range ι := fun v ↦ by
    refine ⟨?_, ?_⟩
    · rintro (hleaf | hcard2)
      · exact hleaf_range v hleaf
      · by_contra hnr
        obtain ⟨y₁, y₂, hy_ne, hset⟩ := Finset.card_eq_two.mp hcard2
        have hy₁ : y₁ ∈ survChildren N c v := by rw [hset]; simp
        have hy₂ : y₂ ∈ survChildren N c v := by rw [hset]; simp
        simp only [survChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        obtain ⟨ℓ₁, h1ℓ, hl₁⟩ := hy₁.2; obtain ⟨ℓ₂, h2ℓ, hl₂⟩ := hy₂.2
        have hcyc : ∀ {y u₀ v₀} {h₀ : T₀.adj.Adj u₀ v₀} {y'},
            (rcAdj N c).Adj v y → ReflTransGen (rcAdj N c).Adj y (ι T₀.root) →
            adjInList v y' (ι u₀ :: mid h₀ ++ [ι v₀]) → False := fun hvy hr ha ↦
          rcAdj_isAcyclic N c v (.head' hvy (hr.trans (hU_reach v
            ((List.mem_cons.mp (adjInList_mem_init (by simpa [List.cons_append] using ha))).elim
              (fun h ↦ .inl ⟨_, h.symm⟩) (fun hm ↦ .inr ⟨_, _, _, hm⟩)))))
        rcases hreach_U_cases hy₁.1 h1ℓ (.inl (hleaf_range ℓ₁ hl₁)) with ⟨u₀, v₀, h₀, ha₁⟩ | hr₁ <;>
          rcases hreach_U_cases hy₂.1 h2ℓ (.inl (hleaf_range ℓ₂ hl₂)) with
            ⟨u₂, v₂, h₂, ha₂⟩ | hr₂
        · have hv_mid : v ∈ mid h₀ := (List.mem_cons.mp (adjInList_mem_init
            (by simpa [List.cons_append] using ha₁))).resolve_left fun h ↦ hnr ⟨u₀, h.symm⟩
          exact hy_ne (hused_uniq_next hv_mid ⟨u₀, v₀, h₀, ha₁⟩ ⟨u₂, v₂, h₂, ha₂⟩)
        · exact hcyc hy₂.1 hr₂ ha₁
        · exact hcyc hy₁.1 hr₁ ha₂
        · exact not_reachable_both_children_deg (rcAdj N c) (rcAdj_isAcyclic N c)
            (rcAdj_inDegree_le_one N c) hy₁.1 hy₂.1 hy_ne hr₁ hr₂
    · rintro ⟨w, rfl⟩
      by_cases ho : T₀.adj.outDegree w = 0
      · exact .inl ((hlab w).symm ▸ (T₀.leaf_iff_outDegree_zero w).mpr ho)
      · obtain ⟨_, _, _, _, hne, hset⟩ := hchild_heads w ho
        exact .inr (by rw [hset, Finset.card_pair hne])
  let e : Fin (2 * n - 1) ≃ {x // IsBranch N c x} :=
    Equiv.ofBijective (fun u ↦ ⟨ι u, (hbranch_iff _).mpr ⟨u, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ let ⟨u, hu⟩ := (hbranch_iff v).mp hv; ⟨u, Subtype.ext hu⟩⟩
  refine ⟨c, e, fun u v ↦ ⟨fun h ↦ ⟨mid h, by
      change (ι u :: (mid h ++ [ι v])).IsChain (rcAdj N c).Adj
      simpa only [List.cons_append] using hchain_rc h,
    fun z hz hb ↦ let ⟨w, hw⟩ := (hbranch_iff z).mp hb; (hmid h z hz).2 ⟨w, hw⟩⟩, ?_⟩, hlab⟩
  rintro ⟨l, hch_l, hnb_l⟩
  obtain ⟨_, huw, hfb⟩ := followsBranch_of_isChain ((hbranch_iff _).mpr ⟨v, rfl⟩) hch_l hnb_l
  let w := (l ++ [ι v]).head (by simp)
  have ho : T₀.adj.outDegree u ≠ 0 := fun ho0 ↦ by
    have hr0 : R.adj.outDegree (ι u) = 0 := (R.leaf_iff_outDegree_zero (ι u)).mp
      ((hlab u).symm ▸ (T₀.leaf_iff_outDegree_zero u).mpr ho0)
    change (rcAdj N c).Adj (ι u) w at huw
    have hpos : 0 < R.adj.outDegree (ι u) := Digraph.outDegree_pos_iff.mpr ⟨w, huw.1⟩; omega
  obtain ⟨a₁, a₂, h₁, h₂, _, hset⟩ := hchild_heads u ho
  have hw_mem : w ∈ survChildren N c (ι u) :=
    let ⟨ℓ, hℓ, hlabℓ⟩ := hsurv_range v
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, ℓ, (followsBranch_reach hfb).trans hℓ, hlabℓ⟩
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hw_mem
  have hmatch : ∀ {a} (ha : T₀.adj.Adj u a), w = (mid ha ++ [ι a]).head (by simp) →
      T₀.adj.Adj u v := fun {a} ha hw_eq ↦ by
    have hnb_mid : ∀ z ∈ mid ha, ¬ IsBranch N c z := fun z hz hb ↦
      let ⟨q, hq⟩ := (hbranch_iff z).mp hb; (hmid ha z hz).2 ⟨q, hq⟩
    obtain ⟨_, _, hfb_a⟩ := followsBranch_of_isChain ((hbranch_iff _).mpr ⟨a, rfl⟩)
      (by simpa only [List.cons_append] using hchain_rc ha) hnb_mid
    rw [← hw_eq] at hfb_a
    exact (hinj (followsBranch_unique N c (hsurv_range v) (hsurv_range a) hfb hfb_a)) ▸ ha
  exact hw_mem.elim (hmatch h₁) (hmatch h₂)

/-- Every rooted network with `r` reticulations displays at most `2 ^ r` rooted trees
(`main.tex:857-859`). -/
theorem card_trees_displayed_le_two_pow {n r : ℕ} (N : RootedNetwork n r) : by
    classical exact #{T : RootedTree n | N.Displays T} ≤ 2 ^ r := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    rw [show (Finset.univ.filter fun T : RootedTree 0 ↦ N.Displays T) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun T _ _ ↦ by have := T.rep.1.one_le_n_of_nonempty; omega,
      Finset.card_empty]; exact Nat.zero_le _
  · by_cases hn1 : n = 1
    · subst hn1; calc #{T : RootedTree 1 | N.Displays T} ≤ Fintype.card (RootedTree 1) :=
          Finset.card_filter_le _ _
        _ = (2 * 1 - 3)‼ := card_rootedTree (by omega)
        _ ≤ 2 ^ r := by simpa using Nat.one_le_pow r 2 (by omega)
    · let S : Finset (RootedTree n) := Finset.univ.filter fun T ↦ N.Displays T
      let sw : S → (reticFinset N.rep.1 → Bool) := fun T ↦
        (displays_exists_switching N T.1 (Finset.mem_filter.mp T.2).2).choose
      have cast_val : ∀ {P₁ P₂ : Fin (2 * n + 2 * r - 1) → Prop} (h : P₁ = P₂)
          (x : {x // P₁ x}), (Equiv.cast (congrArg (fun P ↦ {x // P x}) h) x).1 = x.1 :=
        fun h _ ↦ by subst h; rfl
      have hsw_inj : Function.Injective sw := fun T₁ T₂ heq ↦ by
        obtain ⟨e₁, hadj₁, hlab₁⟩ :=
          (displays_exists_switching N T₁.1 (Finset.mem_filter.mp T₁.2).2).choose_spec
        obtain ⟨e₂, hadj₂, hlab₂⟩ :=
          (displays_exists_switching N T₂.1 (Finset.mem_filter.mp T₂.2).2).choose_spec
        have hset : {x // IsBranch N (sw T₁) x} = {x // IsBranch N (sw T₂) x} := by rw [heq]
        let e := (e₁.trans (Equiv.cast hset)).trans e₂.symm
        have he_val : ∀ u, (e₂ (e u)).1 = (e₁ u).1 := fun u ↦ by
          change (e₂ (e₂.symm (Equiv.cast hset (e₁ u)))).1 = (e₁ u).1
          rw [Equiv.apply_symm_apply]; exact cast_val (congrArg (IsBranch N) heq) (e₁ u)
        apply Subtype.ext
        rw [← RootedNetwork.mk_rep T₁.1, ← RootedNetwork.mk_rep T₂.1, RootedNetwork.mk_eq_mk_iff]
        refine ⟨⟨⟨e, fun {u v} ↦ ?_⟩, fun w ↦ ?_⟩⟩
        · have hc : CollapsedAdj N (sw T₁) (e₁ u).1 (e₁ v).1 ↔
              CollapsedAdj N (sw T₂) (e₂ (e u)).1 (e₂ (e v)).1 := by rw [he_val u, he_val v, heq]
          exact (hadj₂ (e u) (e v)).trans (hc.symm.trans (hadj₁ u v).symm)
        · have h1 := hlab₁ w; rw [← he_val w] at h1; exact (hlab₂ (e w)).symm.trans h1
      calc S.card = Fintype.card S := (Fintype.card_coe S).symm
        _ ≤ Fintype.card (reticFinset N.rep.1 → Bool) := Fintype.card_le_of_injective sw hsw_inj
        _ = 2 ^ r := by
          rw [Fintype.card_fun, Fintype.card_coe, card_reticFinset, N.rep.2, Fintype.card_bool]

/-- Corollary 7 (`cor:num-net-tree-pairs`, `main.tex:862-869`): for `n, t, r ≥ 1`, the number of
pairs `(N, T)` with `N ∈ N_{n,r}` displaying all `t` trees in `T` is at most
`2^(r*t) * n! * (r - 1)! * 2^(2n + 6r - 3)`. -/
theorem cor_num_net_tree_pairs {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hr : 1 ≤ r) : by
    classical
    exact Fintype.card {p : RootedNetwork n r × Finset (RootedTree n) //
      p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T} ≤
      2 ^ (r * t) * n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3) := by
  classical
  let M := {p : RootedNetwork n r × Finset (RootedTree n) //
    p.2.card = t ∧ ∀ T ∈ p.2, p.1.Displays T}
  let Sig := (N : RootedNetwork n r) ×
    Finset.powersetCard t (Finset.univ.filter fun T : RootedTree n ↦ N.Displays T)
  let f : M → Sig := fun ⟨⟨N, S⟩, hc, hd⟩ ↦ ⟨N, ⟨S, Finset.mem_powersetCard.mpr
    ⟨fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ T, hd T hT⟩, hc⟩⟩⟩
  have hf_inj : Function.Injective f := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ heq ↦ by
    obtain rfl : _ = _ := congrArg Sigma.fst heq
    obtain rfl : _ = _ := congrArg (fun x : Sig ↦ x.2.1) heq; rfl
  have hterm : ∀ N : RootedNetwork n r,
      (Finset.powersetCard t (Finset.univ.filter fun T : RootedTree n ↦ N.Displays T)).card ≤
        2 ^ (r * t) := fun N ↦ by
    rw [Finset.card_powersetCard, ← Nat.sub_add_cancel ht, pow_mul, pow_succ]
    calc (Finset.univ.filter fun T : RootedTree n ↦ N.Displays T).card.choose (t - 1 + 1)
        ≤ (2 ^ r).choose (t - 1 + 1) :=
          Nat.choose_le_choose _ (card_trees_displayed_le_two_pow N)
      _ ≤ (2 ^ r).choose (t - 1 + 1) * (t - 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (2 ^ r).choose (t - 1) * (2 ^ r - (t - 1)) := Nat.choose_succ_right_eq _ _
      _ ≤ (2 ^ r) ^ (t - 1) * 2 ^ r := Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.sub_le _ _)
  calc Fintype.card M ≤ Fintype.card Sig := Fintype.card_le_of_injective f hf_inj
    _ = ∑ N : RootedNetwork n r,
        (Finset.powersetCard t (Finset.univ.filter fun T : RootedTree n ↦ N.Displays T)).card := by
      dsimp only [Sig]; rw [Fintype.card_sigma]; simp_rw [Fintype.card_coe]
    _ ≤ ∑ _N : RootedNetwork n r, 2 ^ (r * t) := Finset.sum_le_sum fun N _ ↦ hterm N
    _ = Fintype.card (RootedNetwork n r) * 2 ^ (r * t) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3)) * 2 ^ (r * t) := by
      gcongr; exact card_rootedNetwork_le hn hr
    _ = 2 ^ (r * t) * n ! * (r - 1)! * 2 ^ (2 * n + 6 * r - 3) := by ring

end DisplayedTrees


end Papers.arxiv_2508_21749
