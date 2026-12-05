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

public import Papers.arxiv_2511_16799.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# Pendant-Pruning Transformation (Definition 3) and Lemma 4

This module formalizes the pendant-pruning transformation $\mathcal{P}_v(T)$ of Definition 3 and
Lemma 4 of Dickey and Rosenberg
(`arXiv:2511.16799v1`), proving that pendant-pruning preserves the internal-node ancestor poset
up to order isomorphism and therefore preserves `numInternal`, `numLabeledHistories` ($N(T') =
N(T)$), `eventHistoriesCount` ($E(T', z) = E(T, z)$), and `numTiePermittingHistories`
($N_{\mathrm{sim}}(T') = N_{\mathrm{sim}}(T)$), and transforms every bifurcatable tree into a
strictly bifurcating tree (with strictly fewer leaves whenever the tree is not already strictly
bifurcating).

## Main declarations

- `IsPendantPrunedAtRoot`, `IsPendantPrunedAt`, `IsPendantPrunedAll`: relational specifications of
  Definition 3 (i)–(iii) at the root, at an internal node `v`, and across all internal nodes.
- `internalChildIndices`, `pendantPruneRoot`, `pendantPruneAll`: computable canonical
  pendant-pruning operators.
- `internalNodeOrderIsoOfPendantPrunedAt`, `internalNodeOrderIsoOfPendantPrunedAll`,
  `histories_eq_of_isPendantPrunedAt`, `histories_eq_of_isPendantPrunedAll`: ancestor-poset
  invariance and labeled-history preservation.
- `isStrictlyBifurcating_pendantPruneAll`, `numLeaves_pendantPruneAll_lt`,
  `exists_pendantPruned_bifurcating_of_isBifurcatable`: Lemma 4.

## Source correspondence

Corresponds to Definition 3 and Lemma 4 of Emily H. Dickey and Noah A. Rosenberg,
*Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 192–211, 321, 439). All results rely solely on
standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-- Any internal-node ancestor-poset isomorphism preserves `numInternal`, `numLabeledHistories`,
`eventHistoriesCount · z`, and `numTiePermittingHistories`. -/
theorem orderIso_histories_eq {t₁ t₂ : ReducedPlanarTree}
    (e : InternalNode t₁ ≃ InternalNode t₂)
    (he : ∀ u v : InternalNode t₁, IsAncestor (e u) (e v) ↔ IsAncestor u v) :
    t₁.numInternal = t₂.numInternal ∧
      numLabeledHistories t₁ = numLabeledHistories t₂ ∧
      (∀ z, eventHistoriesCount t₁ z = eventHistoriesCount t₂ z) ∧
      numTiePermittingHistories t₁ = numTiePermittingHistories t₂ := by
  have hw : t₁.numInternal = t₂.numInternal := by
    rw [← card_internalNode t₁, ← card_internalNode t₂]
    exact Fintype.card_congr e
  have he_symm : ∀ u v : InternalNode t₂, IsAncestor (e.symm u) (e.symm v) ↔ IsAncestor u v := by
    intro u v
    rw [← he (e.symm u) (e.symm v), e.apply_symm_apply, e.apply_symm_apply]
  have hLH : numLabeledHistories t₁ = numLabeledHistories t₂ := by
    rw [numLabeledHistories_def, numLabeledHistories_def]
    refine Fintype.card_congr
      { toFun := fun f ↦
          { toEquiv := e.symm.trans (f.toEquiv.trans (finCongr hw))
            strictMono_ancestor := fun u v huv hne ↦ by
              simpa [finCongr] using f.strictMono_ancestor (e.symm u) (e.symm v)
                ((he_symm u v).mpr huv) (fun h ↦ hne (e.symm.injective h)) }
        invFun := fun g ↦
          { toEquiv := e.trans (g.toEquiv.trans (finCongr hw.symm))
            strictMono_ancestor := fun u v huv hne ↦ by
              simpa [finCongr] using g.strictMono_ancestor (e u) (e v)
                ((he u v).mpr huv) (fun h ↦ hne (e.injective h)) }
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun g ↦ by ext x; simp }
  have hE : ∀ z, eventHistoriesCount t₁ z = eventHistoriesCount t₂ z := fun z ↦ by
    rw [eventHistoriesCount_def, eventHistoriesCount_def]
    refine Fintype.card_congr
      { toFun := fun f ↦
          { toFun := f.toFun ∘ e.symm
            surjective := f.surjective.comp e.symm.surjective
            strictMono_ancestor := fun u v huv hne ↦
              f.strictMono_ancestor (e.symm u) (e.symm v)
                ((he_symm u v).mpr huv) (fun h ↦ hne (e.symm.injective h)) }
        invFun := fun g ↦
          { toFun := g.toFun ∘ e
            surjective := g.surjective.comp e.surjective
            strictMono_ancestor := fun u v huv hne ↦
              g.strictMono_ancestor (e u) (e v)
                ((he u v).mpr huv) (fun h ↦ hne (e.injective h)) }
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun g ↦ by ext x; simp }
  have hSim : numTiePermittingHistories t₁ = numTiePermittingHistories t₂ := by
    rw [numTiePermittingHistories_eq_sum_range, numTiePermittingHistories_eq_sum_range, hw]
    exact Finset.sum_congr rfl fun z _ ↦ hE z
  exact ⟨hw, hLH, hE, hSim⟩

/-- Definition 3 applied at the root of `t`:
- (i) if the root has `2` children (`k = 0`), `t' = t`;
- (ii) if the root has `≥ 3` children (`1 ≤ k`) and `2 ≤ nonLeafChildCount children`, all pendant
  leaf children of the root are pruned;
- (iii) if the root has `≥ 3` children (`1 ≤ k`) and `nonLeafChildCount children ≤ 1`, pendant
  leaf children are pruned until `2` children remain (preserving any internal child). -/
def IsPendantPrunedAtRoot : ReducedPlanarTree → ReducedPlanarTree → Prop
  | .leaf, t' => t' = .leaf
  | .node k children, t' =>
    (k = 0 ∧ t' = .node k children) ∨
    (1 ≤ k ∧ 2 ≤ nonLeafChildCount children ∧
      ∃ (m : ℕ) (e : Fin (m + 2) ↪ Fin (k + 2)),
        (∀ j, children (e j) ≠ .leaf) ∧
        (∀ i, children i ≠ .leaf → i ∈ Set.range e) ∧
        t' = .node m (children ∘ e)) ∨
    (1 ≤ k ∧ nonLeafChildCount children ≤ 1 ∧
      ∃ e : Fin 2 ↪ Fin (k + 2),
        (∀ i, children i ≠ .leaf → i ∈ Set.range e) ∧
        t' = .node 0 (children ∘ e))

/-- Definition 3: pendant-pruning $\mathcal{P}_v(T)$ applied to `t`
at internal node `v : InternalNode t`. -/
def IsPendantPrunedAt : (t : ReducedPlanarTree) → InternalNode t → ReducedPlanarTree → Prop
  | .leaf, v, _ => v.elim
  | t@(.node _ _), .inl (), t' => IsPendantPrunedAtRoot t t'
  | .node k children, .inr ⟨i, v⟩, t' =>
    ∃ c' : ReducedPlanarTree, IsPendantPrunedAt (children i) v c' ∧
      t' = .node k (fun j ↦ if j = i then c' else children j)

/-- Bottom-up pendant-pruning applied at every internal node of `t` (Lemma 4). -/
inductive IsPendantPrunedAll : ReducedPlanarTree → ReducedPlanarTree → Prop
  | leaf : IsPendantPrunedAll .leaf .leaf
  | node {k : ℕ} {children c' : Fin (k + 2) → ReducedPlanarTree} {t' : ReducedPlanarTree} :
      (∀ i, IsPendantPrunedAll (children i) (c' i)) →
      IsPendantPrunedAtRoot (.node k c') t' →
      IsPendantPrunedAll (.node k children) t'

/-- List of child indices of `children` that are internal (non-leaf) nodes. -/
def internalChildIndices {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) :
    List (Fin (k + 2)) :=
  (List.finRange (k + 2)).filter (fun i ↦ isInternalNodeBool (children i))

theorem length_internalChildIndices {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) :
    (internalChildIndices children).length = nonLeafChildCount children := by
  rw [internalChildIndices, nonLeafChildCount_def, List.ofFn_eq_map, List.countP_map,
    List.countP_eq_length_filter]
  rfl

theorem nodup_internalChildIndices {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) :
    (internalChildIndices children).Nodup :=
  (List.nodup_finRange (k + 2)).filter _

theorem mem_internalChildIndices_iff {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {i : Fin (k + 2)} :
    i ∈ internalChildIndices children ↔ children i ≠ .leaf := by
  simp [internalChildIndices]

private def pruneFewChildren {k : ℕ} (children : Fin (k + 3) → ReducedPlanarTree) :
    List (Fin (k + 3)) → ReducedPlanarTree
  | [] => .node 0 (children ∘ ![0, 1])
  | i₀ :: _ =>
    if i₀ = 0 then .node 0 (children ∘ ![0, 1])
    else .node 0 (children ∘ ![0, i₀])

/-- Canonical root pendant-pruning on `ReducedPlanarTree`. -/
def pendantPruneRoot : ReducedPlanarTree → ReducedPlanarTree
  | .leaf => .leaf
  | .node 0 children => .node 0 children
  | .node (k + 1) children =>
    let idx := internalChildIndices children
    if h2 : 2 ≤ idx.length then
      .node (idx.length - 2) (fun j ↦ children (idx[j.1]'(by omega)))
    else
      pruneFewChildren children idx

/-- Canonical pendant-pruning applied at every internal node of `t` (Lemma 4). -/
def pendantPruneAll : ReducedPlanarTree → ReducedPlanarTree
  | .leaf => .leaf
  | .node k children => pendantPruneRoot (.node k (fun i ↦ pendantPruneAll (children i)))

@[simp, grind =]
theorem pendantPruneAll_leaf : pendantPruneAll .leaf = .leaf := by rfl

private lemma pruneFewChildren_ne_leaf {k : ℕ} (children : Fin (k + 3) → ReducedPlanarTree)
    (l : List (Fin (k + 3))) : pruneFewChildren children l ≠ .leaf := by
  cases l with
  | nil => simp [pruneFewChildren]
  | cons i₀ _ =>
    dsimp only [pruneFewChildren]
    split_ifs <;> simp

theorem pendantPruneRoot_ne_leaf_of_node (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    pendantPruneRoot (.node k children) ≠ .leaf := by
  cases k with
  | zero => simp [pendantPruneRoot]
  | succ k =>
    unfold pendantPruneRoot
    by_cases h2 : 2 ≤ (internalChildIndices children).length
    · simp [h2]
    · simp only [h2, ↓reduceDIte]
      exact pruneFewChildren_ne_leaf children _

theorem pendantPruneAll_eq_leaf_iff : ∀ t : ReducedPlanarTree, pendantPruneAll t = .leaf ↔ t = .leaf
  | .leaf => Iff.rfl
  | .node k children =>
    ⟨fun h ↦ False.elim (pendantPruneRoot_ne_leaf_of_node k _ h), fun h ↦ by nomatch h⟩

/-- `pendantPruneRoot` satisfies the relational specification `IsPendantPrunedAtRoot`. -/
theorem isPendantPrunedAtRoot_pendantPruneRoot :
    ∀ t : ReducedPlanarTree, IsPendantPrunedAtRoot t (pendantPruneRoot t)
  | .leaf => rfl
  | .node 0 children => Or.inl ⟨rfl, rfl⟩
  | .node (k + 1) children => by
    have hlen := length_internalChildIndices children
    unfold pendantPruneRoot
    by_cases h2 : 2 ≤ (internalChildIndices children).length
    · simp only [h2, ↓reduceDIte]
      right; left
      refine ⟨Nat.succ_pos k, by omega, (internalChildIndices children).length - 2,
        ⟨fun j ↦ (internalChildIndices children)[j.1]'(by omega), fun j₁ j₂ hj ↦ ?_⟩,
        fun j ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · ext
        exact (nodup_internalChildIndices children).getElem_inj_iff.mp hj
      · exact mem_internalChildIndices_iff.mp (List.getElem_mem _)
      · obtain ⟨idx_pos, hpos, rfl⟩ :=
          List.getElem_of_mem (mem_internalChildIndices_iff.mpr hi)
        exact ⟨⟨idx_pos, by omega⟩, rfl⟩
      · rfl
    · simp only [h2, ↓reduceDIte]
      right; right
      refine ⟨Nat.succ_pos k, by omega, ?_⟩
      rcases hidx : internalChildIndices children with _ | ⟨i₀, rest⟩
      · refine ⟨⟨![0, 1], fun a b hab ↦ ?_⟩, fun i hi ↦ ?_, rfl⟩
        · fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · have hmem := mem_internalChildIndices_iff.mpr hi
          rw [hidx] at hmem; nomatch hmem
      · have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => rw [hidx] at h2; simp at h2
        subst hrest
        dsimp only [pruneFewChildren]
        by_cases hi₀ : i₀ = 0
        · simp only [hi₀, ↓reduceIte]
          refine ⟨⟨![0, 1], fun a b hab ↦ ?_⟩, fun i hi ↦ ?_, rfl⟩
          · fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · have hmem := mem_internalChildIndices_iff.mpr hi
            rw [hidx, hi₀, List.mem_singleton] at hmem
            exact ⟨0, by subst hmem; rfl⟩
        · simp only [hi₀, ↓reduceIte]
          refine ⟨⟨![0, i₀], fun a b hab ↦ ?_⟩, fun i hi ↦ ?_, rfl⟩
          · fin_cases a <;> fin_cases b <;> simp [hi₀, Ne.symm hi₀] at hab ⊢
          · have hmem := mem_internalChildIndices_iff.mpr hi
            rw [hidx, List.mem_singleton] at hmem
            exact ⟨1, by subst hmem; rfl⟩

/-- `pendantPruneAll` satisfies `IsPendantPrunedAll`. -/
theorem isPendantPrunedAll_pendantPruneAll :
    ∀ t : ReducedPlanarTree, IsPendantPrunedAll t (pendantPruneAll t)
  | .leaf => .leaf
  | .node _ children =>
    .node (fun i ↦ isPendantPrunedAll_pendantPruneAll (children i))
      (isPendantPrunedAtRoot_pendantPruneRoot _)

private noncomputable def rootPruneChildEmbed {k m : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {c_out : Fin (m + 2) → ReducedPlanarTree}
    (h : IsPendantPrunedAtRoot (.node k children) (.node m c_out)) :
    {e : Fin (m + 2) ↪ Fin (k + 2) //
      (∀ j, c_out j = children (e j)) ∧ ∀ i, children i ≠ .leaf → i ∈ Set.range e} := by
  have hex : ∃ e : Fin (m + 2) ↪ Fin (k + 2),
      (∀ j, c_out j = children (e j)) ∧ ∀ i, children i ≠ .leaf → i ∈ Set.range e := by
    rcases h with ⟨hk, heq⟩ | ⟨_, _, m', e, _, hsurj, heq⟩ | ⟨_, _, e, hsurj, heq⟩
    · injection heq with hm hc
      subst hk hm
      cases hc
      exact ⟨Function.Embedding.refl _, fun _ ↦ rfl, fun i _ ↦ ⟨i, rfl⟩⟩
    · injection heq with hm hc
      subst hm
      cases hc
      exact ⟨e, fun _ ↦ rfl, hsurj⟩
    · injection heq with hm hc
      subst hm
      cases hc
      exact ⟨e, fun _ ↦ rfl, hsurj⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def castInternalNode {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) :
    {e : InternalNode t₁ ≃ InternalNode t₂ //
      ∀ u v : InternalNode t₁, IsAncestor (e u) (e v) ↔ IsAncestor u v} := by
  subst h
  exact ⟨Equiv.refl _, fun _ _ ↦ Iff.rfl⟩

private lemma castInternalNode_apply_heq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₁) : (castInternalNode h).1 u ≍ u := by
  subst h; rfl

private lemma castInternalNode_symm_heq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₂) : (castInternalNode h).1.symm u ≍ u := by
  subst h; rfl

private def internalNodeCongr {k m : ℕ} {c₁ : Fin (k + 2) → ReducedPlanarTree}
    {c₂ : Fin (m + 2) → ReducedPlanarTree}
    (e : (Σ i : Fin (k + 2), InternalNode (c₁ i)) ≃ (Σ j : Fin (m + 2), InternalNode (c₂ j))) :
    InternalNode (.node k c₁) ≃ InternalNode (.node m c₂) where
  toFun
    | .inl () => .inl ()
    | .inr a => .inr (e a)
  invFun
    | .inl () => .inl ()
    | .inr b => .inr (e.symm b)
  left_inv
    | .inl () => rfl
    | .inr a => congrArg Sum.inr (e.left_inv a)
  right_inv
    | .inl () => rfl
    | .inr b => congrArg Sum.inr (e.right_inv b)

private lemma internalNode_eq_inl_or_inr {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    (u : InternalNode (.node k children)) :
    u = .inl () ∨ ∃ p : Σ i : Fin (k + 2), InternalNode (children i), u = .inr p := by
  cases u with
  | inl u₀ => cases u₀; exact Or.inl rfl
  | inr p => exact Or.inr ⟨p, rfl⟩

private lemma isAncestor_internalNodeCongr_iff {k m : ℕ} {c₁ : Fin (k + 2) → ReducedPlanarTree}
    {c₂ : Fin (m + 2) → ReducedPlanarTree}
    (e : (Σ i : Fin (k + 2), InternalNode (c₁ i)) ≃ (Σ j : Fin (m + 2), InternalNode (c₂ j)))
    (he : ∀ p q : Σ i : Fin (k + 2), InternalNode (c₁ i),
      (∃ h : (e p).1 = (e q).1, IsAncestor (h ▸ (e p).2) (e q).2) ↔
        (∃ h : p.1 = q.1, IsAncestor (h ▸ p.2) q.2))
    (u v : InternalNode (.node k c₁)) :
    IsAncestor (internalNodeCongr e u) (internalNodeCongr e v) ↔ IsAncestor u v := by
  rcases internalNode_eq_inl_or_inr u with rfl | ⟨p, rfl⟩ <;>
    rcases internalNode_eq_inl_or_inr v with rfl | ⟨q, rfl⟩
  · exact (isAncestor_root_right (.inl () : InternalNode (.node m c₂))).trans
      (isAncestor_root_right (.inl () : InternalNode (.node k c₁))).symm
  · exact (isAncestor_root_left_inr (e q)).trans (isAncestor_root_left_inr q).symm
  · exact (isAncestor_root_right (.inr (e p) : InternalNode (.node m c₂))).trans
      (isAncestor_root_right (.inr p : InternalNode (.node k c₁))).symm
  · exact (isAncestor_inr_inr (e p) (e q)).trans
      ((he p q).trans (isAncestor_inr_inr p q).symm)

private noncomputable def rootPruneInv {k m : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {c_out : Fin (m + 2) → ReducedPlanarTree} (emb : Fin (m + 2) ↪ Fin (k + 2))
    (hc_eq : ∀ j, c_out j = children (emb j))
    (hsurj : ∀ i, children i ≠ .leaf → i ∈ Set.range emb)
    (p : Σ i : Fin (k + 2), InternalNode (children i)) :
    Σ j : Fin (m + 2), InternalNode (c_out j) :=
  have hne : children p.1 ≠ .leaf := by
    intro hleaf; have u := p.2; rw [hleaf] at u; exact u.elim
  let j := Classical.choose (hsurj p.1 hne)
  have hj : emb j = p.1 := Classical.choose_spec (hsurj p.1 hne)
  ⟨j, (castInternalNode (hc_eq j)).1.symm ((castInternalNode (congrArg children hj.symm)).1 p.2)⟩

private noncomputable def internalNodeOrderIsoOfRootPrune {t t' : ReducedPlanarTree}
    (h : IsPendantPrunedAtRoot t t') :
    {e : InternalNode t' ≃ InternalNode t //
      ∀ u v : InternalNode t', IsAncestor (e u) (e v) ↔ IsAncestor u v} := by
  cases t with
  | leaf =>
    have ht' : t' = .leaf := h
    subst ht'
    exact ⟨Equiv.refl Empty, fun u _ ↦ u.elim⟩
  | node k children =>
    cases t' with
    | leaf =>
      exfalso
      rcases h with ⟨_, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ <;> nomatch heq
    | node m c_out =>
      let emb := rootPruneChildEmbed h
      have hc_eq := emb.2.1
      have hsurj := emb.2.2
      let ceq := fun j ↦ castInternalNode (hc_eq j)
      let sigmaEquiv : (Σ j : Fin (m + 2), InternalNode (c_out j)) ≃
          (Σ i : Fin (k + 2), InternalNode (children i)) :=
        { toFun := fun ⟨j, u⟩ ↦ ⟨emb.1 j, (ceq j).1 u⟩
          invFun := rootPruneInv emb.1 hc_eq hsurj
          left_inv := fun ⟨j, u⟩ ↦ by
            dsimp only [rootPruneInv]
            have hne : children (emb.1 j) ≠ .leaf := fun hleaf ↦ by
              have u' := (ceq j).1 u
              rw [hleaf] at u'
              exact u'.elim
            have hjeq : Classical.choose (hsurj (emb.1 j) hne) = j :=
              emb.1.injective (Classical.choose_spec (hsurj (emb.1 j) hne))
            refine Sigma.ext hjeq ?_
            exact (castInternalNode_symm_heq _ _).trans
              ((castInternalNode_apply_heq _ _).trans (castInternalNode_apply_heq _ _))
          right_inv := fun ⟨i, u⟩ ↦ by
            dsimp only [rootPruneInv]
            have hne : children i ≠ .leaf := fun hleaf ↦ by
              have u' := u
              rw [hleaf] at u'
              exact u'.elim
            have hj : emb.1 (Classical.choose (hsurj i hne)) = i :=
              Classical.choose_spec (hsurj i hne)
            refine Sigma.ext hj ?_
            exact (castInternalNode_apply_heq _ _).trans
              ((castInternalNode_symm_heq _ _).trans (castInternalNode_apply_heq _ _)) }
      refine ⟨internalNodeCongr sigmaEquiv, isAncestor_internalNodeCongr_iff sigmaEquiv ?_⟩
      rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩
      dsimp only [sigmaEquiv]
      constructor
      · rintro ⟨he, ha⟩
        have hj : j₁ = j₂ := emb.1.injective he
        subst hj
        have herfl : he = rfl := Subsingleton.elim _ _
        subst herfl
        exact ⟨rfl, ((ceq j₁).2 u₁ u₂).mp ha⟩
      · rintro ⟨hj, ha⟩
        subst hj
        exact ⟨rfl, ((ceq j₁).2 u₁ u₂).mpr ha⟩

/-- Pendant-pruning at any single internal node `v` induces an ancestor-poset isomorphism
`(InternalNode t', IsAncestor) ≃o (InternalNode t, IsAncestor)`. -/
noncomputable def internalNodeOrderIsoOfPendantPrunedAt :
    ∀ {t : ReducedPlanarTree} (v : InternalNode t) {t' : ReducedPlanarTree},
      IsPendantPrunedAt t v t' →
      {e : InternalNode t' ≃ InternalNode t //
        ∀ u w : InternalNode t', IsAncestor (e u) (e w) ↔ IsAncestor u w}
  | .leaf, v, _, _ => v.elim
  | .node _ _, .inl (), _, h => internalNodeOrderIsoOfRootPrune h
  | .node k children, .inr ⟨i, v⟩, t', h => by
    let c' := Classical.choose h
    have hc' : IsPendantPrunedAt (children i) v c' := (Classical.choose_spec h).1
    have ht' : t' = .node k (fun j ↦ if j = i then c' else children j) :=
      (Classical.choose_spec h).2
    let ih := internalNodeOrderIsoOfPendantPrunedAt v hc'
    let childIso : ∀ j : Fin (k + 2),
        {e : InternalNode (if j = i then c' else children j) ≃ InternalNode (children j) //
          ∀ u w, IsAncestor (e u) (e w) ↔ IsAncestor u w} := fun j ↦
      if hj : j = i then
        let cj := castInternalNode (by simp [hj] : (if j = i then c' else children j) = c')
        let ci := castInternalNode (by rw [hj] : children i = children j)
        ⟨cj.1.trans (ih.1.trans ci.1), fun u w ↦ by
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
            ci.2, ih.2, cj.2]⟩
      else
        castInternalNode (by simp [hj])
    let enode : InternalNode (.node k (fun j ↦ if j = i then c' else children j)) ≃
        InternalNode (.node k children) :=
      internalNodeCongr (Equiv.sigmaCongrRight fun j ↦ (childIso j).1)
    have henode : ∀ u w : InternalNode (.node k (fun j ↦ if j = i then c' else children j)),
        IsAncestor (enode u) (enode w) ↔ IsAncestor u w :=
      isAncestor_internalNodeCongr_iff _ fun ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ ↦ by
        simp only [Equiv.sigmaCongrRight_apply]
        exact ⟨fun ⟨hj, ha⟩ ↦ by subst hj; exact ⟨rfl, ((childIso j₁).2 u₁ u₂).mp ha⟩,
          fun ⟨hj, ha⟩ ↦ by subst hj; exact ⟨rfl, ((childIso j₁).2 u₁ u₂).mpr ha⟩⟩
    let ct := castInternalNode ht'
    exact ⟨ct.1.trans enode, fun u w ↦ by
      rw [Equiv.trans_apply, Equiv.trans_apply, henode, ct.2]⟩

/-- Pendant-pruning at any internal node `v` preserves internal-node count, non-simultaneous
labeled histories, $z$-event histories, and total tie-permitting histories. -/
theorem histories_eq_of_isPendantPrunedAt {t : ReducedPlanarTree} {v : InternalNode t}
    {t' : ReducedPlanarTree} (h : IsPendantPrunedAt t v t') :
    t'.numInternal = t.numInternal ∧
      numLabeledHistories t' = numLabeledHistories t ∧
      (∀ z, eventHistoriesCount t' z = eventHistoriesCount t z) ∧
      numTiePermittingHistories t' = numTiePermittingHistories t := by
  obtain ⟨e, he⟩ := internalNodeOrderIsoOfPendantPrunedAt v h
  exact orderIso_histories_eq e he

/-- Simultaneous pendant-pruning `IsPendantPrunedAll` induces an ancestor-poset isomorphism
`(InternalNode t', IsAncestor) ≃o (InternalNode t, IsAncestor)`. -/
noncomputable def internalNodeOrderIsoOfPendantPrunedAll :
    ∀ {t t' : ReducedPlanarTree}, IsPendantPrunedAll t t' →
      {e : InternalNode t' ≃ InternalNode t //
        ∀ u w : InternalNode t', IsAncestor (e u) (e w) ↔ IsAncestor u w}
  | .leaf, t', h => by
    have ht' : t' = .leaf := by cases h; rfl
    subst ht'
    exact ⟨Equiv.refl Empty, fun u _ ↦ u.elim⟩
  | .node k children, t', h => by
    have hex : ∃ c' : Fin (k + 2) → ReducedPlanarTree,
        (∀ i, IsPendantPrunedAll (children i) (c' i)) ∧
        IsPendantPrunedAtRoot (.node k c') t' := by
      cases h with
      | node hall hroot => exact ⟨_, hall, hroot⟩
    let c' := Classical.choose hex
    have hall := (Classical.choose_spec hex).1
    have hroot := (Classical.choose_spec hex).2
    have ih : ∀ i, {e : InternalNode (c' i) ≃ InternalNode (children i) //
        ∀ u w, IsAncestor (e u) (e w) ↔ IsAncestor u w} :=
      fun i ↦ internalNodeOrderIsoOfPendantPrunedAll (hall i)
    let eroot := internalNodeOrderIsoOfRootPrune hroot
    let emid : InternalNode (.node k c') ≃ InternalNode (.node k children) :=
      internalNodeCongr (Equiv.sigmaCongrRight fun i ↦ (ih i).1)
    have hemid : ∀ u w : InternalNode (.node k c'),
        IsAncestor (emid u) (emid w) ↔ IsAncestor u w :=
      isAncestor_internalNodeCongr_iff _ fun ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ ↦ by
        simp only [Equiv.sigmaCongrRight_apply]
        exact ⟨fun ⟨hi, ha⟩ ↦ by subst hi; exact ⟨rfl, ((ih i₁).2 u₁ u₂).mp ha⟩,
          fun ⟨hi, ha⟩ ↦ by subst hi; exact ⟨rfl, ((ih i₁).2 u₁ u₂).mpr ha⟩⟩
    exact ⟨eroot.1.trans emid, fun u w ↦ by
      rw [Equiv.trans_apply, Equiv.trans_apply, hemid, eroot.2]⟩
termination_by t => t.numLeaves
decreasing_by exact ReducedPlanarTree.numLeaves_child_lt _ _ i

/-- Any tree `t'` satisfying `IsPendantPrunedAll t t'` has the same `numInternal`,
`numLabeledHistories`, `eventHistoriesCount · z`, and `numTiePermittingHistories` as `t`. -/
theorem histories_eq_of_isPendantPrunedAll {t t' : ReducedPlanarTree}
    (h : IsPendantPrunedAll t t') :
    t'.numInternal = t.numInternal ∧
      numLabeledHistories t' = numLabeledHistories t ∧
      (∀ z, eventHistoriesCount t' z = eventHistoriesCount t z) ∧
      numTiePermittingHistories t' = numTiePermittingHistories t := by
  obtain ⟨e, he⟩ := internalNodeOrderIsoOfPendantPrunedAll h
  exact orderIso_histories_eq e he

private lemma eq_leaf_of_isPendantPrunedAll_leaf {x y : ReducedPlanarTree}
    (h : IsPendantPrunedAll x y) (hx : x = .leaf) : y = .leaf := by
  cases h with
  | leaf => rfl
  | node _ _ => nomatch hx

/-- Any tree `t'` satisfying `IsPendantPrunedAll t t'` on a bifurcatable tree `t` is strictly
bifurcating, has `t'.numLeaves ≤ t.numLeaves`, and has strictly fewer leaves whenever `t` is not
already strictly bifurcating. -/
theorem isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll :
    ∀ {t t' : ReducedPlanarTree}, IsPendantPrunedAll t t' → IsBifurcatable t →
      IsStrictlyBifurcating t' ∧ t'.numLeaves ≤ t.numLeaves ∧
        (¬ IsStrictlyBifurcating t → t'.numLeaves < t.numLeaves)
  | _, _, .leaf, _ => ⟨by simp, le_rfl, fun h ↦ False.elim (h (by simp))⟩
  | .node k children, t', @IsPendantPrunedAll.node _ _ c' _ hall hroot, hbif => by
    rw [isBifurcatable_node] at hbif
    obtain ⟨hnl, hc_bif⟩ := hbif
    have ih := fun i ↦ isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll (hall i) (hc_bif i)
    have hc'_eq_leaf : ∀ i, c' i = .leaf ↔ children i = .leaf := by
      intro i
      constructor
      · intro hleaf
        have h := (histories_eq_of_isPendantPrunedAll (hall i)).1
        rw [hleaf, ReducedPlanarTree.numInternal_leaf] at h
        cases hci : children i with
        | leaf => rfl
        | node m cs => rw [hci, ReducedPlanarTree.numInternal_node] at h; omega
      · exact eq_leaf_of_isPendantPrunedAll_leaf (hall i)
    have hnl_c' : nonLeafChildCount c' = nonLeafChildCount children := by
      simp only [nonLeafChildCount_def, List.ofFn_eq_map, List.countP_map]
      congr 1
      funext i
      simp only [Function.comp_apply]
      by_cases hci : children i = .leaf
      · rw [(hc'_eq_leaf i).mpr hci, hci]
      · have hci' : c' i ≠ .leaf := (hc'_eq_leaf i).not.mpr hci
        rw [(isInternalNodeBool_eq_true_iff _).mpr hci',
          (isInternalNodeBool_eq_true_iff _).mpr hci]
    have hsum_emb : ∀ (m : ℕ) (e : Fin (m + 2) ↪ Fin (k + 2)),
        (∑ j : Fin (m + 2), (c' (e j)).numLeaves) ≤
          ∑ i : Fin (k + 2), (children i).numLeaves := fun m e ↦ by
      calc ∑ j : Fin (m + 2), (c' (e j)).numLeaves
          ≤ ∑ j : Fin (m + 2), (children (e j)).numLeaves :=
            Finset.sum_le_sum fun j _ ↦ (ih (e j)).2.1
        _ = ∑ i ∈ Finset.univ.map e, (children i).numLeaves :=
            (Finset.sum_map Finset.univ e (fun i ↦ (children i).numLeaves)).symm
        _ ≤ ∑ i : Fin (k + 2), (children i).numLeaves :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hlt_emb : ∀ (m : ℕ), m < k → ∀ (e : Fin (m + 2) ↪ Fin (k + 2)),
        (∑ j : Fin (m + 2), (c' (e j)).numLeaves) <
          ∑ i : Fin (k + 2), (children i).numLeaves := fun m hm e ↦ by
      have hcard : (Finset.univ.map e).card < (Finset.univ : Finset (Fin (k + 2))).card := by
        simp; omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hpos : 0 < (children i₀).numLeaves := (children i₀).numLeaves_pos
      have hsub : insert i₀ (Finset.univ.map e) ⊆ Finset.univ := Finset.subset_univ _
      have hle_ins := Finset.sum_le_sum_of_subset (f := fun i ↦ (children i).numLeaves) hsub
      rw [Finset.sum_insert hi₀, Finset.sum_map] at hle_ins
      have h1 : ∑ j : Fin (m + 2), (c' (e j)).numLeaves ≤
          ∑ j : Fin (m + 2), (children (e j)).numLeaves :=
        Finset.sum_le_sum fun j _ ↦ (ih (e j)).2.1
      omega
    rcases hroot with ⟨hk, rfl⟩ | ⟨hk, hge2, m, e, hne, _, rfl⟩ | ⟨hk, _, e, _, rfl⟩
    · subst hk
      refine ⟨(isStrictlyRFurcating_node 2 0 c').mpr ⟨rfl, fun i ↦ (ih i).1⟩,
        by
          simp only [ReducedPlanarTree.numLeaves_node]
          exact Finset.sum_le_sum fun i _ ↦ (ih i).2.1,
        fun hnot ↦ ?_⟩
      have hex : ∃ i, ¬ IsStrictlyBifurcating (children i) := by
        by_contra hall_bi
        exact hnot ((isStrictlyRFurcating_node 2 0 children).mpr
          ⟨rfl, fun i ↦ by by_contra hi; exact hall_bi ⟨i, hi⟩⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [ReducedPlanarTree.numLeaves_node]
      exact Finset.sum_lt_sum (fun i _ ↦ (ih i).2.1) ⟨i₀, Finset.mem_univ i₀, (ih i₀).2.2 hi₀⟩
    · have hcard_le : m + 2 ≤ nonLeafChildCount c' := by
        classical
        rw [nonLeafChildCount_eq_card_filter]
        have hsub : Finset.univ.map e ⊆ Finset.univ.filter (fun i ↦ c' i ≠ .leaf) := by
          intro i hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne j⟩
        simpa using Finset.card_le_card hsub
      have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨(isStrictlyRFurcating_node 2 0 (c' ∘ e)).mpr ⟨rfl, fun j ↦ (ih (e j)).1⟩,
        by
          simp only [ReducedPlanarTree.numLeaves_node, Function.comp_apply]
          exact hsum_emb 0 e,
        fun _ ↦ by
          simp only [ReducedPlanarTree.numLeaves_node, Function.comp_apply]
          exact hlt_emb 0 (by omega) e⟩
    · refine ⟨(isStrictlyRFurcating_node 2 0 (c' ∘ e)).mpr ⟨rfl, fun j ↦ (ih (e j)).1⟩,
        by
          simp only [ReducedPlanarTree.numLeaves_node, Function.comp_apply]
          exact hsum_emb 0 e,
        fun _ ↦ by
          simp only [ReducedPlanarTree.numLeaves_node, Function.comp_apply]
          exact hlt_emb 0 (by omega) e⟩

/-- `pendantPruneAll t` is strictly bifurcating whenever `t` is bifurcatable. -/
theorem isStrictlyBifurcating_pendantPruneAll {t : ReducedPlanarTree} (hb : IsBifurcatable t) :
    IsStrictlyBifurcating (pendantPruneAll t) :=
  (isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll
    (isPendantPrunedAll_pendantPruneAll t) hb).1

/-- `pendantPruneAll t` has strictly fewer leaves than `t` when `t` is bifurcatable and not
strictly bifurcating. -/
theorem numLeaves_pendantPruneAll_lt {t : ReducedPlanarTree} (hb : IsBifurcatable t)
    (hnot : ¬ IsStrictlyBifurcating t) :
    (pendantPruneAll t).numLeaves < t.numLeaves :=
  (isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll
    (isPendantPrunedAll_pendantPruneAll t) hb).2.2 hnot

/-- If `2 ≤ t.numLeaves`, then `2 ≤ (pendantPruneAll t).numLeaves`. -/
theorem two_le_numLeaves_pendantPruneAll {t : ReducedPlanarTree} (hn : 2 ≤ t.numLeaves) :
    2 ≤ (pendantPruneAll t).numLeaves := by
  have hne : t ≠ .leaf := by
    intro h; rw [h, ReducedPlanarTree.numLeaves_leaf] at hn; omega
  have hpne : pendantPruneAll t ≠ .leaf := (pendantPruneAll_eq_leaf_iff t).not.mpr hne
  cases hp : pendantPruneAll t with
  | leaf => exact False.elim (hpne hp)
  | node m cs =>
    have := ReducedPlanarTree.arity_le_numLeaves_node m cs
    omega

/-- `pendantPruneAll` preserves non-simultaneous labeled-history counts $N(T') = N(T)$. -/
theorem numLabeledHistories_pendantPruneAll (t : ReducedPlanarTree) :
    numLabeledHistories (pendantPruneAll t) = numLabeledHistories t :=
  (histories_eq_of_isPendantPrunedAll (isPendantPrunedAll_pendantPruneAll t)).2.1

/-- `pendantPruneAll` preserves $z$-event tie-permitting labeled-history counts
$E(T', z) = E(T, z)$. -/
theorem eventHistoriesCount_pendantPruneAll (t : ReducedPlanarTree) (z : ℕ) :
    eventHistoriesCount (pendantPruneAll t) z = eventHistoriesCount t z :=
  (histories_eq_of_isPendantPrunedAll (isPendantPrunedAll_pendantPruneAll t)).2.2.1 z

/-- `pendantPruneAll` preserves total tie-permitting labeled-history counts
$N_{\mathrm{sim}}(T') = N_{\mathrm{sim}}(T)$. -/
theorem numTiePermittingHistories_pendantPruneAll (t : ReducedPlanarTree) :
    numTiePermittingHistories (pendantPruneAll t) = numTiePermittingHistories t :=
  (histories_eq_of_isPendantPrunedAll (isPendantPrunedAll_pendantPruneAll t)).2.2.2

/-- **Lemma 4**: for every bifurcatable tree `t`, there exists a
strictly bifurcating tree `t'` obtained by pendant-pruning at every internal node of `t` such that
`numLabeledHistories t' = numLabeledHistories t` (and simultaneously
`numTiePermittingHistories t' = numTiePermittingHistories t`). -/
theorem exists_pendantPruned_bifurcating_of_isBifurcatable {t : ReducedPlanarTree}
    (hb : IsBifurcatable t) :
    ∃ t' : ReducedPlanarTree,
      IsPendantPrunedAll t t' ∧
      IsStrictlyBifurcating t' ∧
      t'.numLeaves ≤ t.numLeaves ∧
      (¬ IsStrictlyBifurcating t → t'.numLeaves < t.numLeaves) ∧
      numLabeledHistories t' = numLabeledHistories t ∧
      numTiePermittingHistories t' = numTiePermittingHistories t :=
  ⟨pendantPruneAll t, isPendantPrunedAll_pendantPruneAll t,
    isStrictlyBifurcating_pendantPruneAll hb,
    (isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll
      (isPendantPrunedAll_pendantPruneAll t) hb).2.1,
    (isStrictlyBifurcating_and_numLeaves_of_isPendantPrunedAll
      (isPendantPrunedAll_pendantPruneAll t) hb).2.2,
    numLabeledHistories_pendantPruneAll t,
    numTiePermittingHistories_pendantPruneAll t⟩

end Papers.arxiv_2511_16799
