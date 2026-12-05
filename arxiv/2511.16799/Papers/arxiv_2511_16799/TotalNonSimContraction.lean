module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16799.LabeledTopology

import Mathlib.Data.Fintype.Card

/-!
# Broomstick Grafting and Rank-Zero Contraction for Non-Simultaneous Labeled Histories

Develops the tree-contraction and broomstick-grafting machinery for the coalescence bijection of
Proposition 1 in Section 3.1.1 of Dickey and Rosenberg
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 118–131).

## Main declarations

- `internalNodeCongr`, `labeledHistoryCongr`: transport along equal `ReducedPlanarTree`s.
- `remainSet`, `embedRemain`, `projRemain`, `graftS`, `graftEquiv`, `graftHistEquiv`: reduced
  leaf-subset reindexing, broomstick grafting at `m₀`, and rank-zero history equivalence.
- `ContractionResult`, `contractMinimalNode`, `contractMinimalNode_eq_of_graft`: contraction of
  a rank-zero minimal internal node and uniqueness under broomstick grafting.

All results rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti PhylogeneticTree

/-! ### 1. Preliminary Tree, Internal-Node, and Congruence Helpers -/

/-- Relabeling a `LabeledTree α` by a function fixing all leaf labels returns the same tree. -/
theorem labeledTree_map_eq_self_of_forall {α : Type*} {f : α → α} :
    ∀ {t : LabeledTree α}, (∀ a ∈ t.leafLabels, f a = a) → t.map f = t
  | .leaf a, hf => by rw [LabeledTree.map_leaf, hf a (by simp)]
  | .node cs, hf => by
    have ih : ∀ c ∈ cs, c.map f = c := fun c _hc ↦ labeledTree_map_eq_self_of_forall fun a ha ↦
      hf a (by simpa [LabeledTree.leafLabels_node] using ⟨c, _hc, ha⟩)
    rw [LabeledTree.map_node]; exact congrArg _ ((List.map_congr_left ih).trans (List.map_id cs))
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

private lemma labeledTree_expandLeaves_eq_self_of_forall {α : Type*} {g : α → LabeledTree α} :
    ∀ {t : LabeledTree α}, (∀ a ∈ t.leafLabels, g a = .leaf a) → t.expandLeaves g = t
  | .leaf a, hg => by rw [LabeledTree.expandLeaves_leaf, hg a (by simp)]
  | .node cs, hg => by
    have ih : ∀ c ∈ cs, c.expandLeaves g = c := fun c _hc ↦
      labeledTree_expandLeaves_eq_self_of_forall fun a ha ↦
        hg a (by simpa [LabeledTree.leafLabels_node] using ⟨c, _hc, ha⟩)
    rw [LabeledTree.expandLeaves_node]
    exact congrArg _ ((List.map_congr_left ih).trans (List.map_id cs))
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

private lemma minLeafOpt_eq_some_of_isCanon {α : Type*} [LinearOrder α] {t : LabeledTree α}
    (ht : t.IsCanon) : ∃ a, t.minLeafOpt = some a := by
  cases h : t.minLeafOpt with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have := (LabeledTree.minLeafOpt_eq_none_iff t).mp h
    have := length_leafLabels_pos_of_isCanon ht; simp_all

private lemma isCanon_leaf_of_forgetLabels_eq_leaf {α : Type*} [LinearOrder α] {t : LabeledTree α}
    (ht : t.IsCanon) (hf : t.forgetLabels = .leaf) : ∃ a, t = .leaf a := by
  cases ht with
  | leaf a => exact ⟨a, rfl⟩
  | node _ hlen _ _ => rw [LabeledTree.forgetLabels_node_of_two_le hlen] at hf; cases hf

private lemma list_flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun a ↦ [a]).flatten = l := by induction l <;> simp [*]

/-- Equivalence between `InternalNode t₁` and `InternalNode t₂` induced by `t₁ = t₂`. -/
def internalNodeCongr {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) :
    InternalNode t₁ ≃ InternalNode t₂ := by subst h; exact Equiv.refl _

/-- Reflexive self-transport under `internalNodeCongr` is the identity. -/
theorem internalNodeCongr_self {t : ReducedPlanarTree} (h : t = t) (u : InternalNode t) :
    internalNodeCongr h u = u := by rfl

private lemma internalNodeCongr_isAncestor {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u v : InternalNode t₁) : IsAncestor (internalNodeCongr h u) (internalNodeCongr h v) ↔
      IsAncestor u v := by subst h; rfl

private lemma internalNodeCongr_apply_symm {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₂) : internalNodeCongr h (internalNodeCongr h.symm u) = u := by subst h; rfl

private lemma internalNodeCongr_symm_apply_self {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₁) : internalNodeCongr h.symm (internalNodeCongr h u) = u := by subst h; rfl

private lemma internalNodeCongr_symm_apply {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₂) : (internalNodeCongr h).symm u = internalNodeCongr h.symm u := by
  subst h; rfl

/-- Equivalence between `LabeledHistory t₁` and `LabeledHistory t₂` induced by `t₁ = t₂`. -/
def labeledHistoryCongr {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) :
    LabeledHistory t₁ ≃ LabeledHistory t₂ := by subst h; exact Equiv.refl _

/-- Reflexive self-transport under `labeledHistoryCongr` is the identity. -/
theorem labeledHistoryCongr_self {t : ReducedPlanarTree} (h : t = t) (f : LabeledHistory t) :
    labeledHistoryCongr h f = f := by rfl

/-- Composition law for `labeledHistoryCongr`. -/
theorem labeledHistoryCongr_trans {t₁ t₂ t₃ : ReducedPlanarTree} (h₁ : t₁ = t₂) (h₂ : t₂ = t₃)
    (f : LabeledHistory t₁) : labeledHistoryCongr h₂ (labeledHistoryCongr h₁ f) =
      labeledHistoryCongr (h₁.trans h₂) f := by subst h₁ h₂; rfl

/-- Rank values are preserved under `labeledHistoryCongr`. -/
theorem labeledHistoryCongr_toEquiv_val {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (f : LabeledHistory t₁) (u : InternalNode t₂) : ((labeledHistoryCongr h f).toEquiv u).1 =
      (f.toEquiv (internalNodeCongr h.symm u)).1 := by subst h; rfl

private def internalNodeCorollaEquiv (k : ℕ) : InternalNode (.corolla k) ≃ Unit :=
  (internalNodeCongr (ReducedPlanarTree.corolla_def k)).trans
    { toFun := fun | .inl () => () | .inr ⟨_, x⟩ => x.elim, invFun := fun _ ↦ .inl ()
      left_inv := fun | .inl () => rfl | .inr ⟨_, x⟩ => x.elim, right_inv := fun () ↦ rfl }

private lemma internalNode_corolla_subsingleton (k : ℕ) :
    Subsingleton (InternalNode (.corolla k)) := (internalNodeCorollaEquiv k).subsingleton

private def internalNodeLabeledNodeEquiv {α : Type*} {cs : List (LabeledTree α)}
    (hlen : 2 ≤ cs.length) : InternalNode (LabeledTree.node cs).forgetLabels ≃
      Unit ⊕ (Σ j : Fin cs.length, InternalNode cs[j.1].forgetLabels) :=
  (internalNodeCongr (LabeledTree.forgetLabels_node_of_two_le hlen)).trans
    { toFun := Sum.map id fun ⟨i, u⟩ ↦ ⟨⟨i.1, by omega⟩, u⟩
      invFun := Sum.map id fun ⟨j, u⟩ ↦ ⟨⟨j.1, by omega⟩, u⟩
      left_inv := fun | .inl () => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun | .inl () => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl }

private lemma internalNodeLabeledNodeEquiv_isAncestor_iff {α : Type*}
    {cs : List (LabeledTree α)} (hlen : 2 ≤ cs.length)
    (u v : InternalNode (LabeledTree.node cs).forgetLabels) : IsAncestor u v ↔
      match internalNodeLabeledNodeEquiv hlen u, internalNodeLabeledNodeEquiv hlen v with
      | _, .inl () => True | .inl (), .inr _ => False
      | .inr p, .inr q => ∃ h : p.1 = q.1, IsAncestor (h ▸ p.2) q.2 := by
  let hfg := LabeledTree.forgetLabels_node_of_two_le hlen
  rw [(internalNodeCongr_isAncestor hfg u v).symm]
  rcases hu : internalNodeCongr hfg u with ⟨⟩ | ⟨⟨i₁, hi₁⟩, w₁⟩ <;>
    rcases hv : internalNodeCongr hfg v with ⟨⟩ | ⟨⟨i₂, hi₂⟩, w₂⟩ <;>
    simp only [internalNodeLabeledNodeEquiv, Equiv.trans_apply, hu, hv]
  · exact isAncestor_root_right _
  · exact isAncestor_root_left_inr _
  · exact isAncestor_root_right _
  · rw [isAncestor_inr_inr]; simp only [Fin.mk.injEq]
    exact ⟨fun ⟨h, ha⟩ ↦ ⟨Fin.ext h, by subst h; exact ha⟩,
      fun ⟨h, ha⟩ ↦ ⟨congrArg Fin.val h, by cases h; exact ha⟩⟩

private def optionSumSigmaEquiv {m : ℕ} {A B : Fin m → Type*} (j₀ : Fin m)
    (e₀ : Option (A j₀) ≃ B j₀) (eRest : ∀ j : Fin m, j ≠ j₀ → A j ≃ B j) :
    Option (Unit ⊕ Σ j : Fin m, A j) ≃ Unit ⊕ Σ j : Fin m, B j where
  toFun
    | none => .inr ⟨j₀, e₀ none⟩ | some (.inl ()) => .inl ()
    | some (.inr ⟨j, a⟩) =>
      if h : j = j₀ then .inr ⟨j₀, e₀ (some (h ▸ a))⟩ else .inr ⟨j, eRest j h a⟩
  invFun
    | .inl () => some (.inl ())
    | .inr ⟨j, b⟩ => if h : j = j₀ then
        match e₀.symm (h ▸ b) with | none => none | some a => some (.inr ⟨j₀, a⟩)
      else some (.inr ⟨j, (eRest j h).symm b⟩)
  left_inv
    | none => by simp | some (.inl ()) => rfl
    | some (.inr ⟨j, a⟩) => by
      dsimp only; split_ifs with hj
      · subst hj; simp
      · simp [hj]
  right_inv
    | .inl () => rfl
    | .inr ⟨j, b⟩ => by
      dsimp only; split_ifs with hj
      · subst hj; cases hres : e₀.symm b <;> simp [e₀.symm_apply_eq.mp hres]
      · simp [hj]

private lemma optionSumSigmaEquiv_some_inr_eq {m : ℕ} {A B : Fin m → Type*} (j₀ : Fin m)
    (e₀ : Option (A j₀) ≃ B j₀) (eRest : ∀ j : Fin m, j ≠ j₀ → A j ≃ B j) (a : A j₀) :
    optionSumSigmaEquiv j₀ e₀ eRest (some (.inr ⟨j₀, a⟩)) = .inr ⟨j₀, e₀ (some a)⟩ := by
  simp [optionSumSigmaEquiv]

private lemma optionSumSigmaEquiv_some_inr_ne {m : ℕ} {A B : Fin m → Type*} (j₀ : Fin m)
    (e₀ : Option (A j₀) ≃ B j₀) (eRest : ∀ j : Fin m, j ≠ j₀ → A j ≃ B j)
    {j : Fin m} (hj : j ≠ j₀) (a : A j) : optionSumSigmaEquiv j₀ e₀ eRest
      (some (.inr ⟨j, a⟩)) = .inr ⟨j, eRest j hj a⟩ := by simp [optionSumSigmaEquiv, hj]


/-! ### 2. Reduced Subset Reindexing, Broomstick Grafting, and History Equivalence -/

/-- Remaining leaf-label set obtained by replacing `S` with its minimum element `S.min' hSne`. -/
def remainSet {n : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty) : Finset (Fin n) :=
  insert (S.min' hSne) (Finset.univ \ S)

/-- The minimum element of `S` belongs to `remainSet S hSne`. -/
theorem mem_remainSet_min' {n : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty) :
    S.min' hSne ∈ remainSet S hSne := Finset.mem_insert_self _ _

/-- Membership characterization for `remainSet S hSne`. -/
theorem mem_remainSet_iff {n : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty) (x : Fin n) :
    x ∈ remainSet S hSne ↔ x = S.min' hSne ∨ x ∉ S := by simp [remainSet]

private lemma card_remainSet {n i : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hSi : S.card = i) : (remainSet S hSne).card = n + 1 - i := by
  have hnot : S.min' hSne ∉ Finset.univ \ S := by simp [Finset.min'_mem S hSne]
  have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [remainSet, Finset.card_insert_of_notMem hnot, Finset.sdiff_eq_inter_compl,
    Finset.univ_inter, Finset.card_compl, Fintype.card_fin, hSi]; omega

/-- Order-preserving embedding from `Fin (n + 1 - i)` onto `remainSet S`. -/
def embedRemain {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i) :
    Fin (n + 1 - i) → Fin n := fun y ↦
  ((remainSet S (Finset.card_pos.mp (by omega))).orderIsoOfFin (card_remainSet S _ hSi) y).1

/-- `embedRemain` is strictly monotone. -/
theorem embedRemain_strictMono {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i) :
    StrictMono (embedRemain S hi hSi) :=
  fun _ _ hy ↦ ((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi)).strictMono hy

/-- Every value of `embedRemain` lies in `remainSet S`. -/
theorem embedRemain_mem {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i)
    (y : Fin (n + 1 - i)) : embedRemain S hi hSi y ∈ remainSet S (Finset.card_pos.mp (by omega)) :=
  ((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi) y).2

/-- Order-preserving inverse projection from `remainSet S` back to `Fin (n + 1 - i)`. -/
def projRemain {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i) :
    Fin n → Fin (n + 1 - i) :=
  let hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let e := (remainSet S hSne).orderIsoOfFin (card_remainSet S hSne hSi)
  have hle : i ≤ n := by simpa [Fintype.card_fin, hSi] using Finset.card_le_univ S
  fun x ↦ if hx : x ∈ remainSet S hSne then e.symm ⟨x, hx⟩ else ⟨0, by omega⟩

private lemma projRemain_apply_mem {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i)
    {x : Fin n} (hx : x ∈ remainSet S (Finset.card_pos.mp (by omega))) : projRemain S hi hSi x =
      ((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi)).symm ⟨x, hx⟩ := by
  dsimp only [projRemain]; exact dite_eq_left hx

/-- Left-inverse property `projRemain (embedRemain y) = y`. -/
theorem projRemain_embedRemain {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i)
    (y : Fin (n + 1 - i)) : projRemain S hi hSi (embedRemain S hi hSi y) = y := by
  rw [projRemain_apply_mem _ _ _ (embedRemain_mem _ _ _ y)]
  exact ((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi)).symm_apply_apply y

/-- Right-inverse property `embedRemain (projRemain x) = x` on `remainSet S`. -/
theorem embedRemain_projRemain {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i)
    {x : Fin n} (hx : x ∈ remainSet S (Finset.card_pos.mp (by omega))) :
    embedRemain S hi hSi (projRemain S hi hSi x) = x := by
  dsimp only [embedRemain]; rw [projRemain_apply_mem _ _ _ hx]
  exact congrArg Subtype.val
    (((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi)).apply_symm_apply ⟨x, hx⟩)

/-- `projRemain` is strictly monotone on `remainSet S`. -/
theorem projRemain_strictMonoOn {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i) (hSi : S.card = i)
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∈ remainSet S (Finset.card_pos.mp (by omega)))
    (hx₂ : x₂ ∈ remainSet S (Finset.card_pos.mp (by omega))) (hlt : x₁ < x₂) :
    projRemain S hi hSi x₁ < projRemain S hi hSi x₂ := by
  rw [projRemain_apply_mem _ _ _ hx₁, projRemain_apply_mem _ _ _ hx₂]
  exact ((remainSet S _).orderIsoOfFin (card_remainSet S _ hSi)).symm.strictMono hlt

/-- Image of `List.finRange (n + 1 - i)` under `embedRemain` is `remainSet S`. -/
theorem mem_list_finRange_map_embedRemain_iff {n i : ℕ} (S : Finset (Fin n)) (hi : 2 ≤ i)
    (hSi : S.card = i) (x : Fin n) : x ∈ (List.finRange (n + 1 - i)).map (embedRemain S hi hSi) ↔
      x ∈ remainSet S (Finset.card_pos.mp (by omega)) :=
  List.mem_map.trans ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ embedRemain_mem S hi hSi y,
    fun hx ↦ ⟨projRemain S hi hSi x, List.mem_finRange _, embedRemain_projRemain S hi hSi hx⟩⟩

private def broom {n : ℕ} (S : Finset (Fin n)) : LabeledTree (Fin n) :=
  .node ((S.sort (· ≤ ·)).map .leaf)

private lemma broom_leafLabels {n : ℕ} (S : Finset (Fin n)) :
    (broom S).leafLabels = S.sort (· ≤ ·) := by
  rw [broom, LabeledTree.leafLabels_node, List.map_map,
    show (LabeledTree.leafLabels ∘ LabeledTree.leaf) = fun a : Fin n ↦ [a] from
      funext fun _ ↦ by simp, list_flatten_map_singleton]

private lemma isCanon_broom {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) : (broom S).IsCanon := by
  refine .node _ (by simpa [Finset.length_sort] using hS) ?_ ?_
  · rw [List.pairwise_map]; exact S.sortedLT_sort.pairwise.imp fun {a b} hab ↦
      ⟨a, b, LabeledTree.minLeafOpt_leaf a, LabeledTree.minLeafOpt_leaf b, hab⟩
  · intro c hc; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact .leaf a

private lemma minLeafOpt_broom {n : ℕ} (S : Finset (Fin n)) (hSne : S.Nonempty) :
    (broom S).minLeafOpt = some (S.min' hSne) :=
  LabeledTree.minLeafOpt_eq_some_min' (by rw [broom_leafLabels, Finset.sort_toFinset]) hSne

private lemma forgetLabels_broom {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    (broom S).forgetLabels = .corolla (S.card - 2) := by
  have hlen : 2 ≤ ((S.sort (· ≤ ·)).map (LabeledTree.leaf (α := Fin n))).length := by
    simpa [Finset.length_sort] using hS
  rw [broom, LabeledTree.forgetLabels_node_of_two_le hlen, ReducedPlanarTree.corolla_def]
  exact planarNode_congr (by simp [Finset.length_sort]) fun j _ _ ↦ by rw [List.getElem_map]; simp

/-- Leaf substitution replacing the minimum coalescing leaf `m₀` by the `S`-broomstick. -/
def graftS {n : ℕ} (S : Finset (Fin n)) (m₀ x : Fin n) : LabeledTree (Fin n) :=
  if x = m₀ then broom S else .leaf x

private lemma graftS_min {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n) :
    graftS S m₀ m₀ = broom S := by simp [graftS]

private lemma graftS_ne {n : ℕ} (S : Finset (Fin n)) {m₀ x : Fin n} (hx : x ≠ m₀) :
    graftS S m₀ x = .leaf x := by simp [graftS, hx]

/-- Grafting `graftS S (S.min' _)` preserves canonicity when `2 ≤ S.card`. -/
theorem isCanon_expandLeaves_graftS {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    {t : LabeledTree (Fin n)} (ht : t.IsCanon) :
    (t.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).IsCanon := by
  set hSne : S.Nonempty := Finset.card_pos.mp (by omega); set m₀ := S.min' hSne
  refine LabeledTree.isCanon_expandLeaves ht fun x _ ↦ ?_; by_cases hx : x = m₀
  · subst hx; rw [graftS_min]; exact ⟨isCanon_broom S hS, minLeafOpt_broom S hSne⟩
  · rw [graftS_ne S hx]; exact ⟨.leaf x, by simp⟩

/-- Grafting `graftS S m₀` at leaf `m₀` is at-most-`r`-furcating iff `t` is and `S.card ≤ r`. -/
theorem isAtMostRFurcating_expandLeaves_graftS {n r : ℕ} (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (m₀ : Fin n) : ∀ {t : LabeledTree (Fin n)}, t.IsCanon → m₀ ∈ t.leafLabels →
      (IsAtMostRFurcating r (t.expandLeaves (graftS S m₀)).forgetLabels ↔
        IsAtMostRFurcating r t.forgetLabels ∧ S.card ≤ r)
  | .leaf a, _, hm => by
    simp only [LabeledTree.leafLabels_leaf, List.mem_singleton] at hm; subst hm
    rw [LabeledTree.expandLeaves_leaf, graftS_min, forgetLabels_broom S hS,
      ReducedPlanarTree.corolla_def, isAtMostRFurcating_node, LabeledTree.forgetLabels_leaf,
      isAtMostRFurcating_leaf]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨trivial, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, fun _ ↦ trivial⟩⟩
  | .node cs, .node _ hlen _ hc, hm => by
    have hcs_len : 2 ≤ (cs.map (·.expandLeaves (graftS S m₀))).length := by simpa using hlen
    rw [LabeledTree.expandLeaves_node, LabeledTree.forgetLabels_node_of_two_le hcs_len,
      LabeledTree.forgetLabels_node_of_two_le hlen, isAtMostRFurcating_node,
      isAtMostRFurcating_node]; simp only [List.length_map, Fin.forall_iff, List.getElem_map]
    rw [LabeledTree.leafLabels_node, List.mem_flatten] at hm
    obtain ⟨_, hl, hml⟩ := hm; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.mem_iff_getElem.mp hc₀
    have hsub : ∀ j (_ : j < cs.length), m₀ ∉ cs[j].leafLabels →
        cs[j].expandLeaves (graftS S m₀) = cs[j] := fun j _ hnot ↦
      labeledTree_expandLeaves_eq_self_of_forall fun a ha ↦ graftS_ne S fun h ↦ hnot (h ▸ ha)
    have hchild : ∀ j (hj : j < cs.length), m₀ ∈ cs[j].leafLabels →
        (IsAtMostRFurcating r (cs[j].expandLeaves (graftS S m₀)).forgetLabels ↔
          IsAtMostRFurcating r cs[j].forgetLabels ∧ S.card ≤ r) := fun j hj ↦
      isAtMostRFurcating_expandLeaves_graftS S hS m₀ (hc _ (List.getElem_mem hj))
    refine ⟨fun ⟨_, hall⟩ ↦ ⟨⟨by omega, fun j hj ↦ ?_⟩,
        ((hchild j₀ hj₀_lt (hj₀_eq.symm ▸ hml)).mp (hall j₀ (by omega))).2⟩,
      fun ⟨⟨_, hall⟩, hSr⟩ ↦ ⟨by omega, fun j hj ↦ ?_⟩⟩ <;> by_cases hmem : m₀ ∈ cs[j].leafLabels
    · exact ((hchild j (by omega) hmem).mp (hall j (by omega))).1
    · simpa [hsub j (by omega) hmem] using hall j (by omega)
    · exact (hchild j (by omega) hmem).mpr ⟨hall j (by omega), hSr⟩
    · simpa [hsub j (by omega) hmem] using hall j (by omega)
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem _)

/-- Grafting `graftS S m₀` onto a duplicate-free tree with label set `remainSet S` produces a
permutation of `List.finRange n`. -/
theorem leafLabels_expandLeaves_graftS_perm {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    {t' : LabeledTree (Fin n)} (ht'Nodup : t'.leafLabels.Nodup)
    (ht'Set : t'.leafLabels.toFinset = remainSet S (Finset.card_pos.mp (by omega))) :
    (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).leafLabels.Perm
      (List.finRange n) := by
  set hSne : S.Nonempty := Finset.card_pos.mp (by omega); set m₀ := S.min' hSne
  rw [LabeledTree.leafLabels_expandLeaves]
  have hnodup : ((t'.leafLabels.map fun a ↦ (graftS S m₀ a).leafLabels).flatten).Nodup := by
    rw [List.nodup_flatten]; refine ⟨fun l hl ↦ ?_, List.pairwise_map.mpr ?_⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl; by_cases ha : a = m₀
      · subst ha; rw [graftS_min, broom_leafLabels]; exact S.sort_nodup (· ≤ ·)
      · simp [graftS_ne S ha]
    · refine (List.nodup_iff_pairwise_ne.mp ht'Nodup).imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne ↦ ?_
      have h1' := ht'Set ▸ List.mem_toFinset.mpr ha₁; have h2' := ht'Set ▸ List.mem_toFinset.mpr ha₂
      intro x hx₁ hx₂; by_cases h1 : a₁ = m₀ <;> by_cases h2 : a₂ = m₀
      · exact hne (h1.trans h2.symm)
      · simp only [h1, graftS_min, graftS_ne S h2, broom_leafLabels, LabeledTree.leafLabels_leaf,
          List.mem_singleton, Finset.mem_sort] at hx₁ hx₂
        exact ((mem_remainSet_iff S hSne a₂).mp h2').resolve_left h2 (hx₂ ▸ hx₁)
      · simp only [graftS_ne S h1, h2, graftS_min, LabeledTree.leafLabels_leaf, broom_leafLabels,
          List.mem_singleton, Finset.mem_sort] at hx₁ hx₂
        exact ((mem_remainSet_iff S hSne a₁).mp h1').resolve_left h1 (hx₁ ▸ hx₂)
      · simp only [graftS_ne S h1, graftS_ne S h2, LabeledTree.leafLabels_leaf,
          List.mem_singleton] at hx₁ hx₂; exact hne (hx₁.symm.trans hx₂)
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr fun x ↦ ?_
  simp only [List.mem_finRange, iff_true, List.mem_flatten, List.mem_map]; by_cases hxS : x ∈ S
  · exact ⟨_, ⟨m₀, List.mem_toFinset.mp (ht'Set.symm ▸ mem_remainSet_min' S hSne), rfl⟩,
      by rw [graftS_min, broom_leafLabels, Finset.mem_sort]; exact hxS⟩
  · exact ⟨_, ⟨x, List.mem_toFinset.mp (ht'Set.symm ▸ (mem_remainSet_iff S hSne x).mpr (.inr hxS)),
      rfl⟩, by simp [graftS_ne S (fun h : x = m₀ ↦ hxS (h ▸ Finset.min'_mem S hSne))]⟩

private lemma existsUnique_child_mem_leafLabels {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    ∃! j : Fin cs.length, a ∈ cs[j.1].leafLabels := by
  classical
  have hpair := (LabeledTree.nodup_leafLabels_node.mp hnodup).2
  rw [LabeledTree.leafLabels_node, List.mem_flatten] at ha
  obtain ⟨_, hl, hal⟩ := ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨j₀, hj₀⟩, hal, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Finset.disjoint_left.mp ((List.pairwise_iff_getElem.mp hpair) j.1 j₀ j.2 hj₀ hlt)
      (List.mem_toFinset.mpr hj) (List.mem_toFinset.mpr hal)
  · exact Finset.disjoint_left.mp ((List.pairwise_iff_getElem.mp hpair) j₀ j.1 hj₀ j.2 hgt)
      (List.mem_toFinset.mpr hal) (List.mem_toFinset.mpr hj)

private noncomputable def childIdx {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    Fin cs.length := Classical.choose (existsUnique_child_mem_leafLabels ha hnodup).exists

private lemma mem_childIdx {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    a ∈ cs[(childIdx ha hnodup).1].leafLabels :=
  Classical.choose_spec (existsUnique_child_mem_leafLabels ha hnodup).exists

private lemma childIdx_unique {α : Type*} {cs : List (LabeledTree α)} {a : α}
    (ha : a ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup)
    {j : Fin cs.length} (hj : a ∈ cs[j.1].leafLabels) : j = childIdx ha hnodup :=
  (existsUnique_child_mem_leafLabels ha hnodup).unique hj (mem_childIdx ha hnodup)

private lemma isCanon_node_iff {α : Type*} [LinearOrder α] {cs : List (LabeledTree α)} :
    (LabeledTree.node cs).IsCanon ↔ 2 ≤ cs.length ∧ cs.Pairwise (fun t₁ t₂ ↦
      ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b) ∧ ∀ c ∈ cs, c.IsCanon :=
  ⟨fun ht ↦ by cases ht with | node _ hlen hpair hc => exact ⟨hlen, hpair, hc⟩,
   fun ⟨hlen, hpair, hc⟩ ↦ .node cs hlen hpair hc⟩

private def expandedSigmaCongr {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n)
    (cs : List (LabeledTree (Fin n))) :
    (Σ j' : Fin (cs.map fun c ↦ LabeledTree.expandLeaves (graftS S m₀) c).length,
        InternalNode ((cs.map fun c ↦
          LabeledTree.expandLeaves (graftS S m₀) c)[j'.1]).forgetLabels) ≃
      (Σ j : Fin cs.length, InternalNode (cs[j.1].expandLeaves (graftS S m₀)).forgetLabels) where
  toFun p := ⟨⟨p.1.1, by simpa using p.1.2⟩,
    internalNodeCongr (congrArg LabeledTree.forgetLabels (List.getElem_map _)) p.2⟩
  invFun q := ⟨⟨q.1.1, by simp⟩,
    internalNodeCongr (congrArg LabeledTree.forgetLabels (List.getElem_map _).symm) q.2⟩
  left_inv
    | ⟨⟨_, _⟩, u⟩ => Sigma.ext (Fin.ext rfl) (heq_of_eq (internalNodeCongr_apply_symm _ u))
  right_inv
    | ⟨⟨_, _⟩, u⟩ => Sigma.ext (Fin.ext rfl) (heq_of_eq (internalNodeCongr_symm_apply_self _ u))

private def internalNodeExpandedNodeEquiv {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n)
    {cs : List (LabeledTree (Fin n))} (hlen : 2 ≤ cs.length) :
    InternalNode ((LabeledTree.node cs).expandLeaves (graftS S m₀)).forgetLabels ≃
      Unit ⊕ (Σ j : Fin cs.length,
        InternalNode (cs[j.1].expandLeaves (graftS S m₀)).forgetLabels) :=
  let hfg := congrArg LabeledTree.forgetLabels (LabeledTree.expandLeaves_node (graftS S m₀) cs)
  ((internalNodeCongr hfg).trans (internalNodeLabeledNodeEquiv (by simpa using hlen))).trans
    (Equiv.sumCongr (Equiv.refl Unit) (expandedSigmaCongr S m₀ cs))

private lemma internalNodeExpandedNodeEquiv_isAncestor_iff {n : ℕ} (S : Finset (Fin n))
    (m₀ : Fin n) {cs : List (LabeledTree (Fin n))} (hlen : 2 ≤ cs.length)
    (u v : InternalNode ((LabeledTree.node cs).expandLeaves (graftS S m₀)).forgetLabels) :
    IsAncestor u v ↔ match internalNodeExpandedNodeEquiv S m₀ hlen u,
        internalNodeExpandedNodeEquiv S m₀ hlen v with
      | _, .inl () => True | .inl (), .inr _ => False
      | .inr p, .inr q => ∃ h : p.1 = q.1, IsAncestor (h ▸ p.2) q.2 := by
  let hlen' : 2 ≤ (cs.map (·.expandLeaves (graftS S m₀))).length := by simpa using hlen
  let hfg := congrArg LabeledTree.forgetLabels (LabeledTree.expandLeaves_node (graftS S m₀) cs)
  rw [(internalNodeCongr_isAncestor hfg u v).symm,
    internalNodeLabeledNodeEquiv_isAncestor_iff hlen']
  rcases h1 : internalNodeLabeledNodeEquiv hlen' (internalNodeCongr hfg u) with ⟨⟩ | ⟨j₁, w₁⟩ <;>
    rcases h2 : internalNodeLabeledNodeEquiv hlen' (internalNodeCongr hfg v) with ⟨⟩ | ⟨j₂, w₂⟩ <;>
    simp only [internalNodeExpandedNodeEquiv, Equiv.trans_apply, h1, h2, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.refl_apply, expandedSigmaCongr, Equiv.coe_fn_mk]
  refine ⟨fun ⟨hj', hw⟩ ↦ ?_, fun ⟨hj, hw⟩ ↦ ?_⟩
  · have hval := congrArg Fin.val hj'; subst hj'
    exact ⟨Fin.ext hval, (internalNodeCongr_isAncestor _ _ _).mpr hw⟩
  · have hj' : j₁ = j₂ := Fin.ext (congrArg Fin.val hj : (⟨j₁.1, _⟩ : Fin cs.length).1 = _)
    subst hj'; exact ⟨rfl, (internalNodeCongr_isAncestor _ _ _).mp hw⟩

private def leafOptionToUnit (α : Type) (h : α = Empty) : Option α ≃ Unit where
  toFun _ := (); invFun _ := none
  left_inv | none => rfl | some e => (h ▸ e).elim
  right_inv _ := rfl

/-- Canonical equivalence between `Option (InternalNode t'.forgetLabels)` and the internal nodes
of `t'.expandLeaves (graftS S m₀)`, sending `none` to the newly grafted broomstick node. -/
noncomputable def graftEquiv {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n) :
    ∀ {t' : LabeledTree (Fin n)}, t'.IsCanon → m₀ ∈ t'.leafLabels → t'.leafLabels.Nodup →
      Option (InternalNode t'.forgetLabels) ≃
        InternalNode (t'.expandLeaves (graftS S m₀)).forgetLabels
  | .leaf a, _, hm, _ =>
    have ha : m₀ = a := by simpa using hm
    have hfg' : ((LabeledTree.leaf a).expandLeaves (graftS S m₀)).forgetLabels =
        .corolla (S.card - 2) := by
      rw [← ha, LabeledTree.expandLeaves_leaf, graftS_min, forgetLabels_broom S hS]
    (Equiv.optionCongr (internalNodeCongr (LabeledTree.forgetLabels_leaf a))).trans
      ((leafOptionToUnit _ rfl).trans
        ((internalNodeCorollaEquiv (S.card - 2)).symm.trans (internalNodeCongr hfg'.symm)))
  | .node cs, ht', hm, hnodup =>
    have hlen : 2 ≤ cs.length := (isCanon_node_iff.mp ht').1
    have hc : ∀ c ∈ cs, c.IsCanon := (isCanon_node_iff.mp ht').2.2
    let j₀ := childIdx hm hnodup; have hj₀ := mem_childIdx hm hnodup
    have hc_nodup := (LabeledTree.nodup_leafLabels_node.mp hnodup).1
    let eSub := graftEquiv S hS m₀ (hc _ (List.getElem_mem j₀.2)) hj₀
      (hc_nodup _ (List.getElem_mem j₀.2))
    let eRest : ∀ j : Fin cs.length, j ≠ j₀ → InternalNode cs[j.1].forgetLabels ≃
        InternalNode (cs[j.1].expandLeaves (graftS S m₀)).forgetLabels := fun j hj ↦
      have hsame : cs[j.1].expandLeaves (graftS S m₀) = cs[j.1] :=
        labeledTree_expandLeaves_eq_self_of_forall fun _ ha ↦
          graftS_ne S fun heq ↦ hj (childIdx_unique hm hnodup (heq ▸ ha))
      internalNodeCongr (congrArg LabeledTree.forgetLabels hsame.symm)
    ((Equiv.optionCongr (internalNodeLabeledNodeEquiv hlen)).trans
      (optionSumSigmaEquiv j₀ eSub eRest)).trans (internalNodeExpandedNodeEquiv S m₀ hlen).symm
termination_by t' => labeledTreeDepth t'
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem j₀.2)

private lemma graftEquiv_node_none {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n)
    {cs : List (LabeledTree (Fin n))} (ht' : (LabeledTree.node cs).IsCanon)
    (hm : m₀ ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup) :
    internalNodeExpandedNodeEquiv S m₀ (isCanon_node_iff.mp ht').1
        (graftEquiv S hS m₀ ht' hm hnodup none) = .inr ⟨childIdx hm hnodup, graftEquiv S hS m₀
      ((isCanon_node_iff.mp ht').2.2 _ (List.getElem_mem (childIdx hm hnodup).2))
      (mem_childIdx hm hnodup) ((LabeledTree.nodup_leafLabels_node.mp hnodup).1 _
        (List.getElem_mem (childIdx hm hnodup).2)) none⟩ := by
  rw [graftEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private lemma child_expandLeaves_eq_self {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n)
    {cs : List (LabeledTree (Fin n))} (hm : m₀ ∈ (LabeledTree.node cs).leafLabels)
    (hnodup : (LabeledTree.node cs).leafLabels.Nodup) (j : Fin cs.length)
    (hj : j ≠ childIdx hm hnodup) : cs[j.1].expandLeaves (graftS S m₀) = cs[j.1] :=
  labeledTree_expandLeaves_eq_self_of_forall fun _ ha ↦
    graftS_ne S fun heq ↦ hj (childIdx_unique hm hnodup (heq ▸ ha))

private lemma graftEquiv_node_some {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n)
    {cs : List (LabeledTree (Fin n))} (ht' : (LabeledTree.node cs).IsCanon)
    (hm : m₀ ∈ (LabeledTree.node cs).leafLabels) (hnodup : (LabeledTree.node cs).leafLabels.Nodup)
    (w : InternalNode (LabeledTree.node cs).forgetLabels) :
    internalNodeExpandedNodeEquiv S m₀ (isCanon_node_iff.mp ht').1
        (graftEquiv S hS m₀ ht' hm hnodup (some w)) =
      match internalNodeLabeledNodeEquiv (isCanon_node_iff.mp ht').1 w with
      | .inl () => .inl () | .inr ⟨j, w'⟩ => if h : j = childIdx hm hnodup then
          .inr ⟨childIdx hm hnodup, graftEquiv S hS m₀
            ((isCanon_node_iff.mp ht').2.2 _ (List.getElem_mem (childIdx hm hnodup).2))
            (mem_childIdx hm hnodup) ((LabeledTree.nodup_leafLabels_node.mp hnodup).1 _
              (List.getElem_mem (childIdx hm hnodup).2)) (some (h ▸ w'))⟩
        else .inr ⟨j, internalNodeCongr (congrArg LabeledTree.forgetLabels
            (child_expandLeaves_eq_self S m₀ hm hnodup j h).symm) w'⟩ := by
  rw [graftEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.optionCongr_apply, Option.map_some]
  cases hw : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp ht').1 w with
  | inl x => rcases x with ⟨⟩; rfl
  | inr p =>
    rcases p with ⟨j, w'⟩; dsimp only; by_cases hj : j = childIdx hm hnodup
    · subst hj; rw [optionSumSigmaEquiv_some_inr_eq]; simp
    · rw [optionSumSigmaEquiv_some_inr_ne _ _ _ hj]; simp [hj]

/-- The newly grafted broomstick node `graftEquiv ... none` has no proper descendants. -/
theorem graftEquiv_no_proper_desc {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n) :
    ∀ {t' : LabeledTree (Fin n)} (ht' : t'.IsCanon) (hm : m₀ ∈ t'.leafLabels)
      (hnodup : t'.leafLabels.Nodup)
      (u : InternalNode (t'.expandLeaves (graftS S m₀)).forgetLabels),
      IsAncestor u (graftEquiv S hS m₀ ht' hm hnodup none) →
        u = graftEquiv S hS m₀ ht' hm hnodup none
  | .leaf a, _, hm, _, u, _ => by
    have ha : m₀ = a := by simpa using hm
    have hfg' : ((LabeledTree.leaf a).expandLeaves (graftS S m₀)).forgetLabels =
        .corolla (S.card - 2) := by
      rw [← ha, LabeledTree.expandLeaves_leaf, graftS_min, forgetLabels_broom S hS]
    exact @Subsingleton.elim _ (@Equiv.subsingleton _ _ (internalNodeCongr hfg')
      (internalNode_corolla_subsingleton (S.card - 2))) u _
  | .node cs, ht', hm, hnodup, u, hanc => by
    have hlen : 2 ≤ cs.length := (isCanon_node_iff.mp ht').1
    let j₀ := childIdx hm hnodup; let eR := internalNodeExpandedNodeEquiv S m₀ hlen
    have hnone_eq := graftEquiv_node_none S hS m₀ ht' hm hnodup
    rw [internalNodeExpandedNodeEquiv_isAncestor_iff S m₀ hlen, hnone_eq] at hanc
    rcases hu : eR u with ⟨⟩ | ⟨j, u'⟩
    · rw [hu] at hanc; exact False.elim hanc
    · rw [hu] at hanc; rcases hanc with ⟨hj, hsub⟩; have hj' : j = j₀ := hj; subst hj'
      have hrec := graftEquiv_no_proper_desc S hS m₀ _ (mem_childIdx hm hnodup)
        ((LabeledTree.nodup_leafLabels_node.mp hnodup).1 _ (List.getElem_mem j₀.2)) u' hsub
      apply eR.injective; rw [hu, hrec, hnone_eq]
termination_by t' => labeledTreeDepth t'
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx hm hnodup).2)

private lemma graftEquiv_isAncestor_iff {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (m₀ : Fin n) : ∀ {t' : LabeledTree (Fin n)} (ht' : t'.IsCanon) (hm : m₀ ∈ t'.leafLabels)
      (hnodup : t'.leafLabels.Nodup) (u v : InternalNode t'.forgetLabels),
      IsAncestor (graftEquiv S hS m₀ ht' hm hnodup (some u))
        (graftEquiv S hS m₀ ht' hm hnodup (some v)) ↔ IsAncestor u v
  | .leaf a, _, hm, _, u, _ => (internalNodeCongr (LabeledTree.forgetLabels_leaf a) u).elim
  | .node cs, ht', hm, hnodup, u, v => by
    have hlen : 2 ≤ cs.length := (isCanon_node_iff.mp ht').1
    let j₀ := childIdx hm hnodup; let eL := internalNodeLabeledNodeEquiv hlen
    rw [internalNodeExpandedNodeEquiv_isAncestor_iff S m₀ hlen,
      internalNodeLabeledNodeEquiv_isAncestor_iff hlen u v,
      graftEquiv_node_some S hS m₀ ht' hm hnodup u, graftEquiv_node_some S hS m₀ ht' hm hnodup v]
    rcases eL u with ⟨⟩ | ⟨j₁, u'⟩ <;> rcases eL v with ⟨⟩ | ⟨j₂, v'⟩ <;> dsimp only
    · rfl
    · split_ifs <;> rfl
    · rfl
    · split_ifs with h1 h2 h2
      · subst h1 h2; simp only [exists_true_left]
        exact graftEquiv_isAncestor_iff S hS m₀ _ (mem_childIdx hm hnodup)
          ((LabeledTree.nodup_leafLabels_node.mp hnodup).1 _ (List.getElem_mem j₀.2)) u' v'
      · subst h1; constructor <;> rintro ⟨he, _⟩ <;> exact absurd he (Ne.symm h2)
      · subst h2; constructor <;> rintro ⟨he, _⟩ <;> exact absurd he h1
      · constructor <;> (rintro ⟨hj, hanc⟩; have hj' : j₁ = j₂ := hj; subst hj')
        · exact ⟨rfl, (internalNodeCongr_isAncestor _ _ _).mp hanc⟩
        · exact ⟨rfl, (internalNodeCongr_isAncestor _ _ _).mpr hanc⟩
termination_by t' => labeledTreeDepth t'
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx hm hnodup).2)

private def optionFinEquivSucc (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun | none => ⟨0, Nat.succ_pos k⟩ | some x => ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩
  invFun y := if h : y.1 = 0 then none else some ⟨y.1 - 1, by omega⟩
  left_inv | none => rfl | some ⟨_, _⟩ => by simp
  right_inv y := by
    rcases y with ⟨y, hy⟩; dsimp only; split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by dsimp only; omega)

private noncomputable def labeledHistoryGraftEquiv {t₁ t₂ : ReducedPlanarTree}
    (e : Option (InternalNode t₁) ≃ InternalNode t₂)
    (hdesc : ∀ u, IsAncestor u (e none) → u = e none)
    (hanc : ∀ u v, IsAncestor (e (some u)) (e (some v)) ↔ IsAncestor u v) :
    LabeledHistory t₁ ≃ {f : LabeledHistory t₂ // (f.toEquiv (e none)).1 = 0} :=
  have hcard : t₂.numInternal = t₁.numInternal + 1 := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_option, card_internalNode, card_internalNode] at hc; exact hc.symm
  { toFun := fun f₁ ↦
      let eqv : InternalNode t₂ ≃ Fin t₂.numInternal := ((e.symm.trans
        (Equiv.optionCongr f₁.toEquiv)).trans (optionFinEquivSucc t₁.numInternal)).trans
        (finCongr hcard.symm)
      ⟨⟨eqv, fun u v huv hne ↦ by
          have hu_eq : u = e (e.symm u) := (e.apply_symm_apply u).symm
          have hv_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
          cases hsv : e.symm v with
          | none =>
            have hve : v = e none := by rw [hv_eq, hsv]
            exact False.elim (hne ((hdesc u (hve ▸ huv)).trans hve.symm))
          | some v' =>
            cases hsu : e.symm u with
            | none =>
              simp only [eqv, Equiv.trans_apply, hsu, hsv, Equiv.optionCongr_apply,
                Option.map_none, Option.map_some, optionFinEquivSucc, finCongr_apply,
                Fin.lt_def, Fin.val_cast, Equiv.coe_fn_mk]; omega
            | some u' =>
              have huv' : IsAncestor u' v' := (hanc u' v').mp (by
                rwa [show e (some u') = u by rw [← hsu, e.apply_symm_apply],
                  show e (some v') = v by rw [← hsv, e.apply_symm_apply]])
              have hlt := f₁.strictMono_ancestor u' v' huv'
                (fun heq ↦ hne (by rw [hu_eq, hv_eq, hsu, hsv, heq]))
              simp only [eqv, Equiv.trans_apply, hsu, hsv, Equiv.optionCongr_apply, Option.map_some,
                optionFinEquivSucc, finCongr_apply, Fin.lt_def, Fin.val_cast, Equiv.coe_fn_mk]
              omega⟩, by simp [eqv, optionFinEquivSucc]⟩
    invFun := fun ⟨f₂, hf₂⟩ ↦
      have hpos : ∀ u, 0 < (f₂.toEquiv (e (some u))).1 := fun u ↦ Nat.pos_of_ne_zero fun h0 ↦
        Option.some_ne_none u (e.injective (f₂.toEquiv.injective (Fin.ext (h0.trans hf₂.symm))))
      let g : InternalNode t₁ → Fin t₁.numInternal := fun u ↦
        have hlt : (f₂.toEquiv (e (some u))).1 < t₁.numInternal + 1 :=
          hcard ▸ (f₂.toEquiv (e (some u))).2
        have := hpos u; ⟨(f₂.toEquiv (e (some u))).1 - 1, by omega⟩
      have hinj : Function.Injective g := fun u₁ u₂ heq ↦ by
        have := hpos u₁; have := hpos u₂
        have hval : (g u₁).1 = (g u₂).1 := congrArg Fin.val heq; dsimp only [g] at hval
        exact Option.some.inj (e.injective (f₂.toEquiv.injective (Fin.ext (by omega))))
      ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hinj, by rw [card_internalNode, Fintype.card_fin]⟩),
        fun u v huv hne ↦ by
          have hlt := f₂.strictMono_ancestor (e (some u)) (e (some v)) ((hanc u v).mpr huv)
            (fun heq ↦ hne (Option.some.inj (e.injective heq)))
          have := hpos u; simp only [Equiv.ofBijective_apply, g, Fin.lt_def] at hlt ⊢; omega⟩
    left_inv f₁ := by ext u; simp [optionFinEquivSucc]
    right_inv := fun ⟨f₂, hf₂⟩ ↦ by
      refine Subtype.ext (LabeledHistory.ext (Equiv.ext fun w ↦ Fin.ext ?_))
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      cases hx : e.symm w with
      | none => simp [show w = e none by rw [hw, hx], hf₂, optionFinEquivSucc]
      | some u =>
        have hne : (f₂.toEquiv (e (some u))).1 ≠ 0 := fun h0 ↦ Option.some_ne_none u
          (e.injective (f₂.toEquiv.injective (Fin.ext (h0.trans hf₂.symm))))
        simp only [Equiv.trans_apply, hx, Equiv.optionCongr_apply, Option.map_some,
          Equiv.ofBijective_apply, optionFinEquivSucc, finCongr_apply, Fin.val_cast,
          Equiv.coe_fn_mk]; rw [show w = e (some u) by rw [hw, hx]]; omega }

/-- Equivalence between labeled histories on `t'` and labeled histories on `t'.expandLeaves
(graftS S m₀)` whose rank-zero node is the grafted broomstick node `graftEquiv ... none`. -/
noncomputable def graftHistEquiv {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n)
    {t' : LabeledTree (Fin n)} (hc : t'.IsCanon) (hm : m₀ ∈ t'.leafLabels)
    (hn : t'.leafLabels.Nodup) : LabeledHistory t'.forgetLabels ≃
      {f : LabeledHistory (t'.expandLeaves (graftS S m₀)).forgetLabels //
        (f.toEquiv (graftEquiv S hS m₀ hc hm hn none)).1 = 0} :=
  labeledHistoryGraftEquiv (graftEquiv S hS m₀ hc hm hn)
    (graftEquiv_no_proper_desc S hS m₀ hc hm hn) (graftEquiv_isAncestor_iff S hS m₀ hc hm hn)


/-! ### 3. Contraction of a Rank-Zero Minimal Internal Node -/

private lemma leafLabels_node_of_all_leaves {n : ℕ} :
    ∀ {cs : List (LabeledTree (Fin n))}, (∀ c ∈ cs, ∃ a, c = .leaf a) →
      cs = (LabeledTree.node cs).leafLabels.map .leaf
  | [], _ => by simp
  | c :: _, hc => by
    obtain ⟨a, rfl⟩ := hc c List.mem_cons_self
    simpa [LabeledTree.leafLabels_node] using
      leafLabels_node_of_all_leaves fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)

private lemma pairwise_lt_leafLabels_of_all_leaves {n : ℕ} :
    ∀ {cs : List (LabeledTree (Fin n))}, (∀ c ∈ cs, ∃ a, c = .leaf a) →
      cs.Pairwise (fun t₁ t₂ ↦ ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b) →
      (LabeledTree.node cs).leafLabels.Pairwise (· < ·)
  | [], _, _ => by simp
  | c :: _, hc, hpair => by
    obtain ⟨a, rfl⟩ := hc c List.mem_cons_self; obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have ih := pairwise_lt_leafLabels_of_all_leaves
      (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)) htail
    simp only [LabeledTree.leafLabels_node, List.map_cons, LabeledTree.leafLabels_leaf,
      List.flatten_cons, List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, by simpa [LabeledTree.leafLabels_node] using ih⟩
    obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨x, rfl⟩ := hc d (List.mem_cons_of_mem _ hd)
    rw [LabeledTree.leafLabels_leaf, List.mem_singleton] at hbl; subst hbl
    obtain ⟨a', b', ha', hb', hab⟩ := hhead _ hd
    rw [LabeledTree.minLeafOpt_leaf, Option.some.injEq] at ha' hb'; omega

private lemma sort_toFinset_eq_of_pairwise_lt {n : ℕ} {l : List (Fin n)}
    (hl : l.Pairwise (· < ·)) : l.toFinset.sort (· ≤ ·) = l :=
  ((List.perm_ext_iff_of_nodup (l.toFinset.sort_nodup (· ≤ ·))
    (List.nodup_iff_pairwise_ne.mpr (hl.imp ne_of_lt))).mpr fun _ ↦ by simp).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)) l.toFinset.sortedLT_sort.pairwise hl

private lemma minLeafOpt_expandLeaves_graftS {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    {t' : LabeledTree (Fin n)} (ht' : t'.IsCanon) :
    (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).minLeafOpt =
      t'.minLeafOpt := by
  set hSne : S.Nonempty := Finset.card_pos.mp (by omega); set m₀ := S.min' hSne
  obtain ⟨a, ha⟩ := minLeafOpt_eq_some_of_isCanon ht'
  rw [ha, LabeledTree.minLeafOpt_expandLeaves ha]; intro x _; by_cases hx : x = m₀
  · subst hx; rw [graftS_min, minLeafOpt_broom S hSne]
  · rw [graftS_ne S hx, LabeledTree.minLeafOpt_leaf]

private lemma pairwise_set_of_minLeafOpt {α : Type*} [LinearOrder α]
    {cs : List (LabeledTree α)} {j : ℕ} (_hj : j < cs.length) {u : LabeledTree α}
    (hu : u.minLeafOpt = cs[j].minLeafOpt) (hpair : cs.Pairwise (fun t₁ t₂ ↦
      ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b)) :
    (cs.set j u).Pairwise (fun t₁ t₂ ↦
      ∃ a b, t₁.minLeafOpt = some a ∧ t₂.minLeafOpt = some b ∧ a < b) := by
  rw [List.pairwise_iff_getElem] at hpair ⊢; intro i₁ i₂ hi₁ hi₂ hlt
  have hget : ∀ (k : ℕ) (hk : k < (cs.set j u).length),
      (cs.set j u)[k].minLeafOpt = (cs[k]'(by simpa using hk)).minLeafOpt := fun k hk ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [hu]
    · simp [List.getElem_set_ne (Ne.symm hkj)]
  rw [hget i₁ hi₁, hget i₂ hi₂]; exact hpair i₁ i₂ (by simpa using hi₁) (by simpa using hi₂) hlt

private lemma internalNodeExpandedNodeEquiv_congr {n : ℕ} (S : Finset (Fin n)) (m₀ : Fin n)
    {cs' cs : List (LabeledTree (Fin n))} (hlen' : 2 ≤ cs'.length) (hlen : 2 ≤ cs.length)
    (hcs : cs'.map (fun c ↦ c.expandLeaves (graftS S m₀)) = cs)
    (htEq : (LabeledTree.node cs').expandLeaves (graftS S m₀) = .node cs) (j : Fin cs'.length)
    (w : InternalNode (cs'[j.1].expandLeaves (graftS S m₀)).forgetLabels) :
    internalNodeCongr (congrArg LabeledTree.forgetLabels htEq)
        ((internalNodeExpandedNodeEquiv S m₀ hlen').symm (.inr ⟨j, w⟩)) =
      (internalNodeLabeledNodeEquiv hlen).symm
        (.inr ⟨⟨j.1, by rw [← hcs, List.length_map]; exact j.2⟩,
          internalNodeCongr (congrArg LabeledTree.forgetLabels
            (by cases hcs; exact (List.getElem_map _).symm)) w⟩) := by
  subst hcs; simp only [internalNodeExpandedNodeEquiv, Equiv.symm_trans_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, expandedSigmaCongr,
    Equiv.coe_fn_symm_mk]
  rw [internalNodeCongr_symm_apply, show congrArg LabeledTree.forgetLabels htEq =
    congrArg LabeledTree.forgetLabels (LabeledTree.expandLeaves_node (graftS S m₀) cs') from rfl,
    internalNodeCongr_apply_symm]

private lemma graftEquiv_none_congr {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) (m₀ : Fin n)
    {t₁ t₂ t : LabeledTree (Fin n)} (ht : t₁ = t₂) (hc₁ : t₁.IsCanon) (hm₁ : m₀ ∈ t₁.leafLabels)
    (hn₁ : t₁.leafLabels.Nodup) (hc₂ : t₂.IsCanon) (hm₂ : m₀ ∈ t₂.leafLabels)
    (hn₂ : t₂.leafLabels.Nodup)
    (heq₁ : (t₁.expandLeaves (graftS S m₀)).forgetLabels = t.forgetLabels)
    (heq₂ : (t₂.expandLeaves (graftS S m₀)).forgetLabels = t.forgetLabels) :
    internalNodeCongr heq₁ (graftEquiv S hS m₀ hc₁ hm₁ hn₁ none) =
      internalNodeCongr heq₂ (graftEquiv S hS m₀ hc₂ hm₂ hn₂ none) := by subst ht; rfl

private lemma mem_leafLabels_node_iff {α : Type*} {cs : List (LabeledTree α)} {x : α} :
    x ∈ (LabeledTree.node cs).leafLabels ↔ ∃ k : Fin cs.length, x ∈ cs[k.1].leafLabels := by
  rw [LabeledTree.leafLabels_node, List.mem_flatten]; constructor
  · rintro ⟨l, hl, hxl⟩; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc; exact ⟨⟨k, hk⟩, hxl⟩
  · rintro ⟨k, hxk⟩
    exact ⟨cs[k.1].leafLabels, List.mem_map.mpr ⟨cs[k.1], List.getElem_mem k.2, rfl⟩, hxk⟩

private lemma sum_inr_sigma_ext {α : Type*} {P : α → Type*} {a₁ a₂ : α} (h : a₁ = a₂)
    {b₁ : P a₁} {b₂ : P a₂} (hb : cast (congrArg P h) b₁ = b₂) :
    (Sum.inr ⟨a₁, b₁⟩ : Unit ⊕ Σ a, P a) = Sum.inr ⟨a₂, b₂⟩ := by
  subst h; exact congrArg (fun x ↦ (Sum.inr ⟨a₁, x⟩ : Unit ⊕ Σ a, P a)) hb

private lemma fin_cast_internalNodeCongr {α : Type*} {cs : List (LabeledTree α)}
    {k j : Fin cs.length} (hfin : k = j) {t₀ : ReducedPlanarTree}
    (h_elem : t₀ = cs[k.1].forgetLabels) (x : InternalNode t₀) :
    cast (congrArg (fun i : Fin cs.length ↦ InternalNode cs[i.1].forgetLabels) hfin)
        (internalNodeCongr h_elem x) = internalNodeCongr
        (h_elem.trans (congrArg (fun i : Fin cs.length ↦ cs[i.1].forgetLabels) hfin)) x := by
  subst hfin; rfl

/-- Data witnessing the contraction of a minimal internal node `v₀` of `t` into a single leaf
labeled by the minimum coalescing leaf of `S`. -/
structure ContractionResult (n r : ℕ) (t : LabeledTree (Fin n))
    (v₀ : InternalNode t.forgetLabels) where
  /-- The subset of leaves coalescing at `v₀`. -/
  S : Finset (Fin n)
  /-- At least two leaves coalesce at `v₀`. -/
  hS2 : 2 ≤ S.card
  /-- At most `r` leaves coalesce at `v₀`. -/
  hSr : S.card ≤ r
  /-- All coalescing leaves belong to `t`. -/
  hSsub : S ⊆ t.leafLabels.toFinset
  /-- Contracted canonical tree obtained by replacing `v₀` and its `S`-leaves with `S.min'`. -/
  t' : LabeledTree (Fin n)
  /-- The contracted tree `t'` is canonical. -/
  ht'Can : t'.IsCanon
  /-- The contracted tree `t'` has duplicate-free leaf labels. -/
  ht'Nodup : t'.leafLabels.Nodup
  /-- The contracted tree `t'` remains at-most-`r`-furcating. -/
  ht'R : IsAtMostRFurcating r t'.forgetLabels
  /-- Leaf-label set of `t'`. -/
  ht'Set : t'.leafLabels.toFinset =
    insert (S.min' (Finset.card_pos.mp (by omega))) (t.leafLabels.toFinset \ S)
  /-- Grafting the `S`-broomstick back at `S.min'` recovers `t`. -/
  htEq : t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega)))) = t
  /-- The newly grafted broomstick node corresponds to `v₀`. -/
  hvEq : internalNodeCongr (congrArg LabeledTree.forgetLabels htEq)
      (graftEquiv S hS2 (S.min' (Finset.card_pos.mp (by omega))) ht'Can
        (List.mem_toFinset.mp (ht'Set ▸ Finset.mem_insert_self _ _)) ht'Nodup none) = v₀

private noncomputable def contractAtRoot (n r : ℕ) (cs : List (LabeledTree (Fin n)))
    (htCan : (LabeledTree.node cs).IsCanon) (htNodup : (LabeledTree.node cs).leafLabels.Nodup)
    (htR : IsAtMostRFurcating r (LabeledTree.node cs).forgetLabels)
    (v₀ : InternalNode (LabeledTree.node cs).forgetLabels)
    (hv₀ : ∀ u, IsAncestor u v₀ → u = v₀)
    (hroot : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp htCan).1 v₀ = .inl ()) :
    ContractionResult n r (.node cs) v₀ := by
  obtain ⟨hlen, hpair, hc⟩ := isCanon_node_iff.mp htCan
  have hall_fg : ∀ j : Fin cs.length, cs[j.1].forgetLabels = .leaf := fun j ↦ by
    cases hfg : cs[j.1].forgetLabels with
    | leaf => rfl
    | node k ch =>
      let w : InternalNode cs[j.1].forgetLabels :=
        internalNodeCongr hfg.symm (.inl () : InternalNode (.node k ch))
      have hv := ((internalNodeLabeledNodeEquiv hlen).symm_apply_apply v₀).symm.trans
        (congrArg _ hroot)
      have hanc : IsAncestor ((internalNodeLabeledNodeEquiv hlen).symm (.inr ⟨j, w⟩)) v₀ :=
        (internalNodeLabeledNodeEquiv_isAncestor_iff hlen _ v₀).mpr (by simp [hroot])
      cases ((internalNodeLabeledNodeEquiv hlen).symm.injective ((hv₀ _ hanc).trans hv) :
        (Sum.inr (⟨j, w⟩ : Σ i : Fin cs.length, InternalNode cs[i.1].forgetLabels) :
          Unit ⊕ _) = .inl ())
  have hall_leaf : ∀ c ∈ cs, ∃ a, c = .leaf a := fun c hcm ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcm
    exact isCanon_leaf_of_forgetLabels_eq_leaf (hc _ (List.getElem_mem hj)) (hall_fg ⟨j, hj⟩)
  have hcs_eq := leafLabels_node_of_all_leaves hall_leaf
  let S := (LabeledTree.node cs).leafLabels.toFinset
  have hsort : S.sort (· ≤ ·) = (LabeledTree.node cs).leafLabels :=
    sort_toFinset_eq_of_pairwise_lt (pairwise_lt_leafLabels_of_all_leaves hall_leaf hpair)
  have hS_card : S.card = cs.length := (List.toFinset_card_of_nodup htNodup).trans
    ((List.length_map LabeledTree.leaf).symm.trans (congrArg List.length hcs_eq.symm))
  have hS2 : 2 ≤ S.card := hS_card ▸ hlen; have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSr : S.card ≤ r := by
    rw [LabeledTree.forgetLabels_node_of_two_le hlen, isAtMostRFurcating_node] at htR; omega
  have htEq :
      (LabeledTree.leaf (S.min' hSne)).expandLeaves (graftS S (S.min' hSne)) = .node cs := by
    rw [LabeledTree.expandLeaves_leaf, graftS_min, broom, hsort, ← hcs_eq]
  have hvEq : internalNodeCongr (congrArg LabeledTree.forgetLabels htEq)
      (graftEquiv S hS2 (S.min' hSne) (.leaf _) (by simp) (by simp) none) = v₀ := by
    have hfg_node : (LabeledTree.node cs).forgetLabels = .corolla (S.card - 2) := by
      rw [← htEq, LabeledTree.expandLeaves_leaf, graftS_min, forgetLabels_broom S hS2]
    exact @Subsingleton.elim _ (@Equiv.subsingleton _ _ (internalNodeCongr hfg_node)
      (internalNode_corolla_subsingleton (S.card - 2))) _ _
  exact
    { S := S, hS2 := hS2, hSr := hSr, hSsub := Finset.Subset.rfl, t' := .leaf (S.min' hSne),
      ht'Can := .leaf _, ht'Nodup := by simp, ht'R := by simp,
      ht'Set := by rw [LabeledTree.leafLabels_leaf]; simp [S], htEq := htEq, hvEq := hvEq }

private noncomputable def contractAtChild (n r : ℕ) (cs : List (LabeledTree (Fin n)))
    (htCan : (LabeledTree.node cs).IsCanon) (htNodup : (LabeledTree.node cs).leafLabels.Nodup)
    (htR : IsAtMostRFurcating r (LabeledTree.node cs).forgetLabels)
    (v₀ : InternalNode (LabeledTree.node cs).forgetLabels)
    (j : Fin cs.length) (v' : InternalNode cs[j.1].forgetLabels)
    (hchild : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp htCan).1 v₀ = .inr ⟨j, v'⟩)
    (res : ContractionResult n r cs[j.1] v') : ContractionResult n r (.node cs) v₀ := by
  obtain ⟨hlen, hpair, hc⟩ := isCanon_node_iff.mp htCan
  obtain ⟨hc_nodup, hc_disj⟩ := LabeledTree.nodup_leafLabels_node.mp htNodup
  have hSne : res.S.Nonempty := Finset.card_pos.mp (by have := res.hS2; omega)
  let m₀ := res.S.min' hSne; have hm₀_S : m₀ ∈ res.S := Finset.min'_mem res.S hSne
  have hm₀_j : m₀ ∈ cs[j.1].leafLabels := List.mem_toFinset.mp (res.hSsub hm₀_S)
  have hm₀_t' : m₀ ∈ res.t'.leafLabels :=
    List.mem_toFinset.mp (res.ht'Set ▸ Finset.mem_insert_self _ _)
  have hdisj_other : ∀ k : Fin cs.length, k ≠ j →
      Disjoint cs[k.1].leafLabels.toFinset cs[j.1].leafLabels.toFinset := fun k hk ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hc_disj) k.1 j.1 k.2 j.2 hlt
    · exact ((List.pairwise_iff_getElem.mp hc_disj) j.1 k.1 j.2 k.2 hgt).symm
  have hm₀_not_other : ∀ k : Fin cs.length, k ≠ j → m₀ ∉ cs[k.1].leafLabels := fun k hk hm ↦
    Finset.disjoint_left.mp (hdisj_other k hk)
      (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm₀_j)
  let cs' := cs.set j.1 res.t'; have hlen' : 2 ≤ cs'.length := by simpa [cs'] using hlen
  have ht'Sub_j : res.t'.leafLabels.toFinset ⊆ cs[j.1].leafLabels.toFinset := by
    rw [res.ht'Set]; exact Finset.insert_subset (res.hSsub hm₀_S) Finset.sdiff_subset
  have ht'Can : (LabeledTree.node cs').IsCanon := by
    refine .node cs' hlen' (pairwise_set_of_minLeafOpt j.2 ?_ hpair) fun c hcm ↦ ?_
    · rw [← congrArg LabeledTree.minLeafOpt res.htEq,
        minLeafOpt_expandLeaves_graftS res.S res.hS2 res.ht'Can]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcm; rcases eq_or_ne k j.1 with rfl | hkj
      · simpa [cs'] using res.ht'Can
      · simp only [cs', List.getElem_set_ne (Ne.symm hkj)]; exact hc _ (List.getElem_mem _)
  have ht'Nodup : (LabeledTree.node cs').leafLabels.Nodup := by
    rw [LabeledTree.nodup_leafLabels_node]
    refine ⟨fun c hcm ↦ ?_, List.pairwise_iff_getElem.mpr fun k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcm; rcases eq_or_ne k j.1 with rfl | hkj
      · simpa [cs'] using res.ht'Nodup
      · simp only [cs', List.getElem_set_ne (Ne.symm hkj)]; exact hc_nodup _ (List.getElem_mem _)
    · have hk₁' : k₁ < cs.length := by simpa [cs'] using hk₁
      have hk₂' : k₂ < cs.length := by simpa [cs'] using hk₂
      rcases eq_or_ne k₁ j.1 with rfl | h1 <;> rcases eq_or_ne k₂ j.1 with rfl | h2
      · omega
      · simpa [cs', h2.symm] using
          (hdisj_other ⟨k₂, hk₂'⟩ (mt (congrArg Fin.val) h2)).symm.mono_left ht'Sub_j
      · simpa [cs', h1.symm] using
          (hdisj_other ⟨k₁, hk₁'⟩ (mt (congrArg Fin.val) h1)).mono_right ht'Sub_j
      · simpa [cs', h1.symm, h2.symm] using
          (List.pairwise_iff_getElem.mp hc_disj) k₁ k₂ hk₁' hk₂' hlt
  have ht'R : IsAtMostRFurcating r (LabeledTree.node cs').forgetLabels := by
    rw [LabeledTree.forgetLabels_node_of_two_le hlen', isAtMostRFurcating_node]
    rw [LabeledTree.forgetLabels_node_of_two_le hlen, isAtMostRFurcating_node] at htR
    refine ⟨by simpa [cs'] using htR.1, fun k ↦ ?_⟩; by_cases hkj : k.1 = j.1
    · rw [show cs'[k.1] = res.t' by simp [cs', hkj]]; exact res.ht'R
    · have hk_cs : k.1 < cs.length := by
        have := k.2; simp only [cs', List.length_set] at this; omega
      rw [show cs'[k.1] = cs[k.1]'hk_cs by simp [cs', List.getElem_set_ne (Ne.symm hkj)]]
      exact htR.2 ⟨k.1, by omega⟩
  have ht'Set : (LabeledTree.node cs').leafLabels.toFinset =
      insert m₀ ((LabeledTree.node cs).leafLabels.toFinset \ res.S) := by
    ext x; simp only [List.mem_toFinset, mem_leafLabels_node_iff, Finset.mem_insert,
      Finset.mem_sdiff]; constructor
    · rintro ⟨⟨k, hk⟩, hxk⟩; have hk' : k < cs.length := by simpa [cs'] using hk
      rcases eq_or_ne k j.1 with rfl | hkj
      · simp only [cs', List.getElem_set_self] at hxk
        rcases Finset.mem_insert.mp (res.ht'Set ▸ List.mem_toFinset.mpr hxk) with rfl | hsd
        · exact .inl rfl
        · exact .inr ⟨⟨j, List.mem_toFinset.mp (Finset.mem_sdiff.mp hsd).1⟩,
            (Finset.mem_sdiff.mp hsd).2⟩
      · simp only [cs', List.getElem_set_ne (Ne.symm hkj)] at hxk
        exact .inr ⟨⟨⟨k, hk'⟩, hxk⟩, fun hxS ↦ Finset.disjoint_left.mp
          (hdisj_other ⟨k, hk'⟩ (mt (congrArg Fin.val) hkj))
          (List.mem_toFinset.mpr hxk) (res.hSsub hxS)⟩
    · rintro (rfl | ⟨⟨⟨k, hk⟩, hxk⟩, hxS⟩)
      · exact ⟨⟨j.1, by simp [cs']⟩, by simpa [cs'] using hm₀_t'⟩
      · rcases eq_or_ne k j.1 with rfl | hkj
        · refine ⟨⟨j.1, by simp [cs']⟩, List.mem_toFinset.mp ?_⟩
          rw [show cs'[j.1]'(by simp [cs']) = res.t' by simp [cs'], res.ht'Set]
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxk, hxS⟩)
        · exact ⟨⟨k, by simpa [cs'] using hk⟩, by
            simpa [cs', List.getElem_set_ne (Ne.symm hkj)] using hxk⟩
  have hcs_map : cs'.map (fun c ↦ c.expandLeaves (graftS res.S m₀)) = cs := by
    refine List.ext_getElem (by simp [cs']) fun k _ hk₂ ↦ ?_; rw [List.getElem_map]
    rcases eq_or_ne k j.1 with rfl | hkj
    · simp only [cs', List.getElem_set_self]; exact res.htEq
    · simp only [cs', List.getElem_set_ne (Ne.symm hkj)]
      exact labeledTree_expandLeaves_eq_self_of_forall fun a ha ↦ graftS_ne res.S fun heq ↦
        hm₀_not_other ⟨k, hk₂⟩ (mt (congrArg Fin.val) hkj) (heq ▸ ha)
  have htEq : (LabeledTree.node cs').expandLeaves (graftS res.S m₀) = .node cs := by
    rw [LabeledTree.expandLeaves_node, hcs_map]
  have hm₀_node : m₀ ∈ (LabeledTree.node cs').leafLabels :=
    List.mem_toFinset.mp (ht'Set ▸ Finset.mem_insert_self m₀ _)
  have hvEq : internalNodeCongr (congrArg LabeledTree.forgetLabels htEq)
      (graftEquiv res.S res.hS2 m₀ ht'Can hm₀_node ht'Nodup none) = v₀ := by
    let j₀ := childIdx hm₀_node ht'Nodup
    have hj_eq : j₀ = ⟨j.1, by simp [cs']⟩ :=
      (childIdx_unique hm₀_node ht'Nodup (by simpa [cs'] using hm₀_t')).symm
    have hnone := graftEquiv_node_none res.S res.hS2 m₀ ht'Can hm₀_node ht'Nodup
    have h1 : graftEquiv res.S res.hS2 m₀ ht'Can hm₀_node ht'Nodup none =
        (internalNodeExpandedNodeEquiv res.S m₀ hlen').symm (.inr ⟨j₀,
          graftEquiv res.S res.hS2 m₀ ((isCanon_node_iff.mp ht'Can).2.2 _ (List.getElem_mem j₀.2))
            (mem_childIdx hm₀_node ht'Nodup)
            ((LabeledTree.nodup_leafLabels_node.mp ht'Nodup).1 _ (List.getElem_mem j₀.2))
            none⟩) := by rw [← hnone, Equiv.symm_apply_apply]
    have hv₀_eq : v₀ = (internalNodeLabeledNodeEquiv hlen).symm (.inr ⟨j, v'⟩) :=
      ((internalNodeLabeledNodeEquiv hlen).symm_apply_apply v₀).symm.trans (congrArg _ hchild)
    rw [h1, internalNodeExpandedNodeEquiv_congr res.S m₀ hlen' hlen hcs_map htEq j₀ _, hv₀_eq]
    refine congrArg (internalNodeLabeledNodeEquiv hlen).symm ?_
    have hfin : (⟨j₀.1, by rw [← hcs_map, List.length_map]; exact j₀.2⟩ : Fin cs.length) = j :=
      Fin.ext (by simp [hj_eq])
    refine sum_inr_sigma_ext hfin ?_; have hc_eq : cs'[j₀.1] = res.t' := by simp [cs', hj_eq]
    exact (fin_cast_internalNodeCongr hfin _ _).trans
      ((graftEquiv_none_congr res.S res.hS2 m₀ hc_eq _ (mem_childIdx hm₀_node ht'Nodup) _
        res.ht'Can _ res.ht'Nodup _ _).trans res.hvEq)
  exact
    { S := res.S, hS2 := res.hS2, hSr := res.hSr,
      hSsub := fun _ hx ↦ List.mem_toFinset.mpr
        (mem_leafLabels_node_iff.mpr ⟨j, List.mem_toFinset.mp (res.hSsub hx)⟩),
      t' := .node cs', ht'Can := ht'Can, ht'Nodup := ht'Nodup, ht'R := ht'R, ht'Set := ht'Set,
      htEq := htEq, hvEq := hvEq }

/-- Contracts a minimal internal node `v₀` (having no proper descendants) of a canonical
duplicate-free at-most-`r`-furcating `LabeledTree (Fin n)`. -/
noncomputable def contractMinimalNode (n r : ℕ) :
    ∀ (t : LabeledTree (Fin n)), t.IsCanon → t.leafLabels.Nodup →
      IsAtMostRFurcating r t.forgetLabels →
      ∀ (v₀ : InternalNode t.forgetLabels), (∀ u, IsAncestor u v₀ → u = v₀) →
        ContractionResult n r t v₀
  | .leaf a, _, _, _, v₀, _ => (internalNodeCongr (LabeledTree.forgetLabels_leaf a) v₀).elim
  | .node cs, htCan, htNodup, htR, v₀, hv₀ =>
    let hlen := (isCanon_node_iff.mp htCan).1; let hc := (isCanon_node_iff.mp htCan).2.2
    have hc_nodup := (LabeledTree.nodup_leafLabels_node.mp htNodup).1
    match h_v : internalNodeLabeledNodeEquiv hlen v₀ with
    | .inl () => contractAtRoot n r cs htCan htNodup htR v₀ hv₀ h_v
    | .inr ⟨j, v'⟩ =>
      have hjR : IsAtMostRFurcating r cs[j.1].forgetLabels := by
        rw [LabeledTree.forgetLabels_node_of_two_le hlen, isAtMostRFurcating_node] at htR
        exact htR.2 ⟨j.1, by omega⟩
      have hv' : ∀ u', IsAncestor u' v' → u' = v' := fun u' hanc ↦ by
        have hv_eq : v₀ = (internalNodeLabeledNodeEquiv hlen).symm (.inr ⟨j, v'⟩) :=
          ((internalNodeLabeledNodeEquiv hlen).symm_apply_apply v₀).symm.trans (congrArg _ h_v)
        have hu_anc : IsAncestor ((internalNodeLabeledNodeEquiv hlen).symm (.inr ⟨j, u'⟩)) v₀ :=
          (internalNodeLabeledNodeEquiv_isAncestor_iff hlen _ v₀).mpr
            (by rw [Equiv.apply_symm_apply, h_v]; exact ⟨rfl, hanc⟩)
        have hinr : (Sum.inr (⟨j, u'⟩ : Σ i : Fin cs.length, InternalNode cs[i.1].forgetLabels) :
            Unit ⊕ _) = .inr ⟨j, v'⟩ :=
          (internalNodeLabeledNodeEquiv hlen).symm.injective ((hv₀ _ hu_anc).trans hv_eq)
        exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hinr)).2
      contractAtChild n r cs htCan htNodup htR v₀ j v' h_v
        (contractMinimalNode n r cs[j.1] (hc _ (List.getElem_mem j.2))
          (hc_nodup _ (List.getElem_mem j.2)) hjR v' hv')
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem j.2)

/-- Congruence of `contractMinimalNode` across equal trees and minimal internal nodes. -/
theorem contractMinimalNode_congr {n r : ℕ} {t₁ t₂ : LabeledTree (Fin n)} (ht : t₁ = t₂)
    (ht1Can : t₁.IsCanon) (ht1Nodup : t₁.leafLabels.Nodup)
    (ht1R : IsAtMostRFurcating r t₁.forgetLabels) (ht2Can : t₂.IsCanon)
    (ht2Nodup : t₂.leafLabels.Nodup) (ht2R : IsAtMostRFurcating r t₂.forgetLabels)
    (v₁ : InternalNode t₁.forgetLabels) (v₂ : InternalNode t₂.forgetLabels)
    (hv : internalNodeCongr (congrArg LabeledTree.forgetLabels ht) v₁ = v₂)
    (hv1 : ∀ u, IsAncestor u v₁ → u = v₁) (hv2 : ∀ u, IsAncestor u v₂ → u = v₂) :
    (contractMinimalNode n r t₁ ht1Can ht1Nodup ht1R v₁ hv1).S =
        (contractMinimalNode n r t₂ ht2Can ht2Nodup ht2R v₂ hv2).S ∧
      (contractMinimalNode n r t₁ ht1Can ht1Nodup ht1R v₁ hv1).t' =
        (contractMinimalNode n r t₂ ht2Can ht2Nodup ht2R v₂ hv2).t' := by
  subst ht; have : v₁ = v₂ := hv; subst this; exact ⟨rfl, rfl⟩

private lemma isAncestor_minimal_congr {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    {v₁ : InternalNode t₁} (hv₁ : ∀ u, IsAncestor u v₁ → u = v₁) :
    ∀ u, IsAncestor u (internalNodeCongr h v₁) → u = internalNodeCongr h v₁ := by subst h; exact hv₁

private lemma contractMinimalNode_node_inl {n r : ℕ} {cs : List (LabeledTree (Fin n))}
    {htCan : (LabeledTree.node cs).IsCanon} {htNodup : (LabeledTree.node cs).leafLabels.Nodup}
    {htR : IsAtMostRFurcating r (LabeledTree.node cs).forgetLabels}
    {v₀ : InternalNode (LabeledTree.node cs).forgetLabels} {hv₀ : ∀ u, IsAncestor u v₀ → u = v₀}
    (hroot : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp htCan).1 v₀ = .inl ()) :
    (contractMinimalNode n r (.node cs) htCan htNodup htR v₀ hv₀).S =
        (contractAtRoot n r cs htCan htNodup htR v₀ hv₀ hroot).S ∧
      (contractMinimalNode n r (.node cs) htCan htNodup htR v₀ hv₀).t' =
        (contractAtRoot n r cs htCan htNodup htR v₀ hv₀ hroot).t' := by
  rw [contractMinimalNode]; split
  · exact ⟨rfl, rfl⟩
  · rename_i h; rw [hroot] at h; cases h

private lemma contractMinimalNode_node_inr {n r : ℕ} {cs : List (LabeledTree (Fin n))}
    {htCan : (LabeledTree.node cs).IsCanon} {htNodup : (LabeledTree.node cs).leafLabels.Nodup}
    {htR : IsAtMostRFurcating r (LabeledTree.node cs).forgetLabels}
    {v₀ : InternalNode (LabeledTree.node cs).forgetLabels} {hv₀ : ∀ u, IsAncestor u v₀ → u = v₀}
    {j : Fin cs.length} {v' : InternalNode cs[j.1].forgetLabels}
    (hchild : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp htCan).1 v₀ = .inr ⟨j, v'⟩)
    (hcCan : cs[j.1].IsCanon) (hcNodup : cs[j.1].leafLabels.Nodup)
    (hcR : IsAtMostRFurcating r cs[j.1].forgetLabels) (hv' : ∀ u, IsAncestor u v' → u = v') :
    (contractMinimalNode n r (.node cs) htCan htNodup htR v₀ hv₀).S =
        (contractMinimalNode n r cs[j.1] hcCan hcNodup hcR v' hv').S ∧
      (contractMinimalNode n r (.node cs) htCan htNodup htR v₀ hv₀).t' =
        .node (cs.set j.1 (contractMinimalNode n r cs[j.1] hcCan hcNodup hcR v' hv').t') := by
  rw [contractMinimalNode]; split
  · rename_i heq; rw [hchild] at heq; cases heq
  · rename_i j' w' heq; rw [hchild] at heq
    have hj : j' = j := (Sigma.mk.inj (Sum.inr.inj heq)).1.symm; subst hj
    have hw : w' = v' := (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2).symm; subst hw
    refine ⟨(contractMinimalNode_congr (rfl : cs[j'.1] = cs[j'.1]) _ _ _ hcCan hcNodup hcR
      w' w' rfl _ hv').1, congrArg (fun u ↦ LabeledTree.node (cs.set j'.1 u))
      (contractMinimalNode_congr (rfl : cs[j'.1] = cs[j'.1]) _ _ _ hcCan hcNodup hcR
        w' w' rfl _ hv').2⟩

/-- Contracting the newly grafted broomstick node of `t'.expandLeaves (graftS S m₀)` recovers
both the coalescing subset `S` and the contracted tree `t'`. -/
theorem contractMinimalNode_eq_of_graft {n r : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (hSr : S.card ≤ r) :
    ∀ {t' : LabeledTree (Fin n)} (ht'Can : t'.IsCanon) (ht'Nodup : t'.leafLabels.Nodup)
      (hm₀ : S.min' (Finset.card_pos.mp (by omega)) ∈ t'.leafLabels)
      (htCan : (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).IsCanon)
      (htNodup :
        (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).leafLabels.Nodup)
      (htR : IsAtMostRFurcating r
        (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega))))).forgetLabels)
      (hv₀ : ∀ u, IsAncestor u (graftEquiv S hS (S.min' (Finset.card_pos.mp (by omega)))
        ht'Can hm₀ ht'Nodup none) →
        u = graftEquiv S hS (S.min' (Finset.card_pos.mp (by omega))) ht'Can hm₀ ht'Nodup none),
      (contractMinimalNode n r
        (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega)))))
        htCan htNodup htR (graftEquiv S hS _ ht'Can hm₀ ht'Nodup none) hv₀).S = S ∧
      (contractMinimalNode n r
        (t'.expandLeaves (graftS S (S.min' (Finset.card_pos.mp (by omega)))))
        htCan htNodup htR (graftEquiv S hS _ ht'Can hm₀ ht'Nodup none) hv₀).t' = t'
  | .leaf a, ht'Can, ht'Nodup, hm₀, htCan, htNodup, htR, hv₀ => by
    set hSne : S.Nonempty := Finset.card_pos.mp (by omega); set m₀ := S.min' hSne
    have ha : a = m₀ := (List.mem_singleton.mp (by simpa using hm₀)).symm; subst ha
    let cs_b : List (LabeledTree (Fin n)) := (S.sort (· ≤ ·)).map .leaf
    have htb : (LabeledTree.leaf m₀).expandLeaves (graftS S m₀) = .node cs_b := by
      rw [LabeledTree.expandLeaves_leaf, graftS_min, broom]
    let w := internalNodeCongr (congrArg LabeledTree.forgetLabels htb)
      (graftEquiv S hS m₀ ht'Can hm₀ ht'Nodup none)
    have hfg_b : (LabeledTree.node cs_b).forgetLabels = .corolla (S.card - 2) := by
      rw [← show broom S = .node cs_b from rfl, forgetLabels_broom S hS]
    have hw_sub : Subsingleton (InternalNode (LabeledTree.node cs_b).forgetLabels) :=
      @Equiv.subsingleton _ _ (internalNodeCongr hfg_b)
        (internalNode_corolla_subsingleton (S.card - 2))
    have hw_min : ∀ u, IsAncestor u w → u = w := fun u _ ↦ @Subsingleton.elim _ hw_sub u w
    have hcong := contractMinimalNode_congr htb htCan htNodup htR
      (htb ▸ htCan) (htb ▸ htNodup) (htb ▸ htR) _ w rfl hv₀ hw_min
    have hroot : internalNodeLabeledNodeEquiv (isCanon_node_iff.mp (htb ▸ htCan)).1 w = .inl () :=
      (internalNodeLabeledNodeEquiv _).symm.injective
        ((Equiv.symm_apply_apply _ w).trans (@Subsingleton.elim _ hw_sub _ _))
    have hrun := contractMinimalNode_node_inl (htCan := htb ▸ htCan)
      (htNodup := htb ▸ htNodup) (htR := htb ▸ htR) (hv₀ := hw_min) hroot
    have hSet : (LabeledTree.node cs_b).leafLabels.toFinset = S := by
      rw [show LabeledTree.node cs_b = broom S from rfl, broom_leafLabels, Finset.sort_toFinset]
    have hmin_eq : ∀ {A B : Finset (Fin n)} (h : A = B) (ha : A.Nonempty) (hb : B.Nonempty),
        A.min' ha = B.min' hb := fun h _ _ ↦ by subst h; rfl
    rw [hcong.1, hcong.2, hrun.1, hrun.2]; exact ⟨hSet, congrArg _ (hmin_eq hSet _ _)⟩
  | .node cs, ht'Can, ht'Nodup, hm₀, htCan, htNodup, htR, hv₀ => by
    set hSne : S.Nonempty := Finset.card_pos.mp (by omega); set m₀ := S.min' hSne
    have hlen' := (isCanon_node_iff.mp ht'Can).1
    let cs_big := cs.map (·.expandLeaves (graftS S m₀))
    have htb : (LabeledTree.node cs).expandLeaves (graftS S m₀) = .node cs_big :=
      LabeledTree.expandLeaves_node (graftS S m₀) cs
    have hlen_big : 2 ≤ cs_big.length := by simpa [cs_big] using hlen'
    let j₀ := childIdx hm₀ ht'Nodup; have hj₀ := mem_childIdx hm₀ ht'Nodup
    have hcj₀Can := (isCanon_node_iff.mp ht'Can).2.2 _ (List.getElem_mem j₀.2)
    have hcj₀Nodup := (LabeledTree.nodup_leafLabels_node.mp ht'Nodup).1 _ (List.getElem_mem j₀.2)
    let w := internalNodeCongr (congrArg LabeledTree.forgetLabels htb)
      (graftEquiv S hS m₀ ht'Can hm₀ ht'Nodup none)
    let wsub := graftEquiv S hS m₀ hcj₀Can hj₀ hcj₀Nodup none
    have hj₀_big : j₀.1 < cs_big.length := by simp [cs_big]
    let helem : cs_big[j₀.1]'hj₀_big = cs[j₀.1].expandLeaves (graftS S m₀) :=
      List.getElem_map (l := cs)
        (f := fun c : LabeledTree (Fin n) ↦ c.expandLeaves (graftS S m₀))
    let v' := internalNodeCongr (congrArg LabeledTree.forgetLabels helem.symm) wsub
    have hstep : internalNodeLabeledNodeEquiv hlen_big w = .inr ⟨⟨j₀.1, hj₀_big⟩, v'⟩ := by
      apply (internalNodeLabeledNodeEquiv hlen_big).symm.injective
      rw [Equiv.symm_apply_apply]; dsimp only [w]
      rw [((internalNodeExpandedNodeEquiv S m₀ hlen').symm_apply_apply
        (graftEquiv S hS m₀ ht'Can hm₀ ht'Nodup none)).symm,
        graftEquiv_node_none S hS m₀ ht'Can hm₀ ht'Nodup]
      exact internalNodeExpandedNodeEquiv_congr S m₀ hlen' hlen_big rfl htb j₀ _
    have hw_min : ∀ u, IsAncestor u w → u = w := isAncestor_minimal_congr _ hv₀
    have hcong := contractMinimalNode_congr htb htCan htNodup htR
      (htb ▸ htCan) (htb ▸ htNodup) (htb ▸ htR) _ w rfl hv₀ hw_min
    have hchild_can := (isCanon_node_iff.mp (htb ▸ htCan)).2.2 _ (List.getElem_mem hj₀_big)
    have hchild_nodup :=
      (LabeledTree.nodup_leafLabels_node.mp (htb ▸ htNodup)).1 _ (List.getElem_mem hj₀_big)
    have hchild_R : IsAtMostRFurcating r (cs_big[j₀.1]'hj₀_big).forgetLabels := by
      have hbigR := htb ▸ htR
      rw [LabeledTree.forgetLabels_node_of_two_le hlen_big, isAtMostRFurcating_node] at hbigR
      exact hbigR.2 ⟨j₀.1, by omega⟩
    have hsub_min := graftEquiv_no_proper_desc S hS m₀ hcj₀Can hj₀ hcj₀Nodup
    have ih := contractMinimalNode_eq_of_graft S hS hSr hcj₀Can hcj₀Nodup hj₀
      (by simpa [cs_big] using hchild_can) (by simpa [cs_big] using hchild_nodup)
      (by simpa [cs_big] using hchild_R) hsub_min
    have hrun := contractMinimalNode_node_inr (htCan := htb ▸ htCan)
      (htNodup := htb ▸ htNodup) (htR := htb ▸ htR) (hv₀ := hw_min) hstep
      hchild_can hchild_nodup hchild_R (isAncestor_minimal_congr _ hsub_min)
    have hchild_cong := contractMinimalNode_congr helem hchild_can hchild_nodup hchild_R
      (by simpa [cs_big] using hchild_can) (by simpa [cs_big] using hchild_nodup)
      (by simpa [cs_big] using hchild_R) v' wsub
      (internalNodeCongr_apply_symm (congrArg LabeledTree.forgetLabels helem) wsub)
      (isAncestor_minimal_congr _ hsub_min) hsub_min
    rw [hcong.1, hcong.2, hrun.1, hrun.2, hchild_cong.1, ih.1]
    refine ⟨rfl, congrArg LabeledTree.node ?_⟩; rw [hchild_cong.2, ih.2]
    refine List.ext_getElem (by simp [cs_big]) fun k _ hk₂ ↦ ?_; by_cases hkj : k = j₀.1
    · subst hkj; simp [cs_big]
    · simp only [cs_big, List.getElem_set_ne (Ne.symm hkj), List.getElem_map]
      exact child_expandLeaves_eq_self S m₀ hm₀ ht'Nodup ⟨k, hk₂⟩ (mt (congrArg Fin.val) hkj)
termination_by t' => labeledTreeDepth t'
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (childIdx hm₀ ht'Nodup).2)

end Papers.arxiv_2511_16799
