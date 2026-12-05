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
public import Papers.arxiv_2511_16799.TotalSimBlocks
public import Papers.arxiv_2511_16799.TotalSimContraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Total Tie-Permitting Labeled Histories (`Section 3.2.1`)

This module formalizes Section 3.2.1 of Emily H. Dickey and Noah A. Rosenberg
(`arXiv:2511.16799v1`), establishing:
- Equivalence between `TiePermittingHistoryTotal t.forgetLabels` and native `LHistoryTotal t`
  (`tiePermittingHistoryTotalEquivLHistoryTotal`, `HistoryPair`).
- The simultaneous first-event peeling bijection (`totalSimBijection`) and Proposition 10
  (`\label{eq:arb_at_most_r_sim}`, `totalSimHistories_recurrence_of_ge_two`,
  `totalSimHistories_rec_explicit`) together with diagonal stabilization
  `totalSimHistories_eq_of_ge`.
- The $r = 2$ specialization (`totalSimHistories_two_rec`, Proposition 5 of Dickey & Rosenberg
  2025) and a certified bounded-partition DP verifying all 50 entries of Table 2
  (`\label{tab:r_sim}`, $1 \le n \le 10$, $2 \le r \le 6$).

All results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Poset Isomorphism `InternalNode t.forgetLabels ≃ LNode t` and `HistoryPair` -/

private def internalNodeCongr {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂) :
    InternalNode t₁ ≃ InternalNode t₂ := by subst h; exact Equiv.refl _

private lemma internalNodeCongr_isAncestor {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u v : InternalNode t₁) :
    IsAncestor (internalNodeCongr h u) (internalNodeCongr h v) ↔ IsAncestor u v := by
  subst h; rfl

private def internalNodeLabeledNodeEquiv {α : Type*} {cs : List (LabeledTree α)}
    (hlen : 2 ≤ cs.length) :
    InternalNode (LabeledTree.node cs).forgetLabels ≃
      Unit ⊕ (Σ j : Fin cs.length, InternalNode cs[j.1].forgetLabels) :=
  (internalNodeCongr (LabeledTree.forgetLabels_node_of_two_le hlen)).trans
    { toFun := Sum.map id fun ⟨i, u⟩ ↦ ⟨⟨i.1, by omega⟩, u⟩
      invFun := Sum.map id fun ⟨j, u⟩ ↦ ⟨⟨j.1, by omega⟩, u⟩
      left_inv := fun | .inl () => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun | .inl () => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl }

private lemma internalNodeLabeledNodeEquiv_isAncestor_iff {α : Type*}
    {cs : List (LabeledTree α)} (hlen : 2 ≤ cs.length)
    (u v : InternalNode (LabeledTree.node cs).forgetLabels) :
    IsAncestor u v ↔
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

/-- Order isomorphism between `InternalNode t.forgetLabels` and native internal nodes `LNode t`
for any canonical tree `t`. -/
noncomputable def lNodeOrderIso {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α}, t.IsCanon →
      {e : InternalNode t.forgetLabels ≃ LNode t //
        ∀ u v : InternalNode t.forgetLabels, IsAncestor u v ↔ LAncestor (e u) (e v)}
  | .leaf a, _ =>
    let e₀ := internalNodeCongr (LabeledTree.forgetLabels_leaf a)
    ⟨{ toFun := fun u ↦ (e₀ u).elim
       invFun := fun v ↦ False.elim (nomatch v)
       left_inv := fun u ↦ (e₀ u).elim
       right_inv := fun v ↦ False.elim (nomatch v) },
      fun u _ ↦ (e₀ u).elim⟩
  | .node cs, ht => by
    have ⟨hlen, _, hc⟩ := isCanon_node_iff.mp ht
    have ih : ∀ j : Fin cs.length,
        {e : InternalNode cs[j.1].forgetLabels ≃ LNode cs[j.1] //
          ∀ u v, IsAncestor u v ↔ LAncestor (e u) (e v)} :=
      fun j ↦ lNodeOrderIso (hc _ (List.getElem_mem j.2))
    let e : InternalNode (LabeledTree.node cs).forgetLabels ≃ LNode (.node cs) :=
      (internalNodeLabeledNodeEquiv hlen).trans
        ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.sigmaCongrRight fun j ↦ (ih j).1)).trans
          (lNodeNodeEquiv cs).symm)
    refine ⟨e, fun u v ↦ ?_⟩
    rw [internalNodeLabeledNodeEquiv_isAncestor_iff hlen u v]
    cases hu : internalNodeLabeledNodeEquiv hlen u with
    | inl a => cases a; cases hv : internalNodeLabeledNodeEquiv hlen v with
      | inl b =>
        cases b
        simp only [e, Equiv.trans_apply, hu, hv, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, lNodeNodeEquiv_symm_inl, lAncestor_refl]
      | inr q =>
        simp only [e, Equiv.trans_apply, hu, hv, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, Equiv.sigmaCongrRight_apply, lNodeNodeEquiv_symm_inl,
          lNodeNodeEquiv_symm_inr]
        exact ⟨False.elim, fun h ↦ (by cases h)⟩
    | inr p => cases hv : internalNodeLabeledNodeEquiv hlen v with
      | inl b =>
        cases b
        simp only [e, Equiv.trans_apply, hu, hv, Equiv.sumCongr_apply, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, Equiv.sigmaCongrRight_apply, lNodeNodeEquiv_symm_inl,
          lNodeNodeEquiv_symm_inr, true_iff]
        exact .toRoot _ _
      | inr q =>
        rcases p with ⟨i, pu⟩; rcases q with ⟨j, qv⟩
        simp only [e, Equiv.trans_apply, hu, hv, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.sigmaCongrRight_apply, lNodeNodeEquiv_symm_inr, lAncestor_child_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, hanc⟩
          exact ⟨rfl, by rw [lNodeCongr_rfl]; exact ((ih i).2 pu qv).mp hanc⟩
        · rintro ⟨rfl, hanc⟩
          rw [lNodeCongr_rfl] at hanc
          exact ⟨rfl, ((ih i).2 pu qv).mpr hanc⟩
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem j.2)

/-- Equivalence between `TiePermittingHistoryTotal t.forgetLabels` and native `LHistoryTotal t` for
any canonical tree `t`. -/
noncomputable def tiePermittingHistoryTotalEquivLHistoryTotal {α : Type*} [LinearOrder α]
    {t : LabeledTree α} (ht : t.IsCanon) :
    TiePermittingHistoryTotal t.forgetLabels ≃ LHistoryTotal t :=
  let ⟨e, he⟩ := lNodeOrderIso ht
  have hcard : t.forgetLabels.numInternal = Fintype.card (LNode t) := by
    rw [← card_internalNode, Fintype.card_congr e]
  { toFun := fun ⟨z, f⟩ ↦
      ⟨finCongr (congrArg (· + 1) hcard) z,
        ⟨fun u ↦ ⟨(f.toFun (e.symm u)).1, by have := (f.toFun (e.symm u)).2; simp⟩,
          fun k ↦ by
            obtain ⟨u₀, hu₀⟩ := f.surjective ⟨k.1, by simpa using k.2⟩
            exact ⟨e u₀, Fin.ext (by simp [hu₀])⟩,
          fun u v huv hne ↦
            f.strictMono_ancestor (e.symm u) (e.symm v)
              ((he _ _).mpr (by simpa using huv)) fun hq ↦ hne (e.symm.injective hq)⟩⟩
    invFun := fun ⟨z, f⟩ ↦
      ⟨finCongr (congrArg (· + 1) hcard.symm) z,
        ⟨fun u ↦ ⟨(f.toFun (e u)).1, by have := (f.toFun (e u)).2; simp⟩,
          fun k ↦ by
            obtain ⟨v₀, hv₀⟩ := f.surjective ⟨k.1, by simpa using k.2⟩
            exact ⟨e.symm v₀, Fin.ext (by simp [hv₀])⟩,
          fun u v huv hne ↦
            f.strictMono_ancestor (e u) (e v) ((he u v).mp huv) fun hq ↦ hne (e.injective hq)⟩⟩
    left_inv := fun ⟨⟨z, hz⟩, f⟩ ↦ Sigma.ext (Fin.ext rfl) <| heq_of_eq <|
      TiePermittingHistory.ext <| funext fun u ↦ Fin.ext (by simp)
    right_inv := fun ⟨⟨z, hz⟩, f⟩ ↦ Sigma.ext (Fin.ext rfl) <|
      lHistory_heq_of_eq rfl fun u ↦ by simp }

/-- Pairs `(T, h)` consisting of an at-most-`r`-furcating topology `T` on `Fin n` and a native
tie-permitting labeled history `h : LHistoryTotal T.1.1`. -/
abbrev HistoryPair (r n : ℕ) : Type :=
  (T : AtMostRFurcatingTopology r n) × LHistoryTotal T.1.1

/-- `Fintype.card (HistoryPair r n)` equals `totalSimHistories r n`. -/
theorem card_historyPair (r n : ℕ) :
    Fintype.card (HistoryPair r n) = totalSimHistories r n := by
  rw [totalSimHistories_def, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [numTiePermittingHistories_def]
  exact Fintype.card_congr (tiePermittingHistoryTotalEquivLHistoryTotal T.1.2.1).symm

/-- Base boundary value $S_r(0) = 0$ for all `r : ℕ`. -/
@[simp, grind =]
theorem totalSimHistories_zero (r : ℕ) : totalSimHistories r 0 = 0 := by
  rw [← card_historyPair, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨T, _⟩ ↦ IsEmpty.false T.1⟩

/-- For `r < 2 ≤ n`, there are no at-most-`r`-furcating topologies on `n` leaves, so
$S_r(n) = 0$. -/
theorem totalSimHistories_of_lt_two {r n : ℕ} (hr : r < 2) (hn : 2 ≤ n) :
    totalSimHistories r n = 0 := by
  rw [← card_historyPair, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨T, _⟩ ↦ ?_⟩
  have hbb := (isBoundedBranching_iff_isAtMostRFurcating r T.1.2.1).mpr T.2
  cases ht : T.1.1 with
  | leaf a =>
    have hlen : T.1.1.leafLabels.length = n := by simpa using T.1.2.2.length_eq
    rw [ht, LabeledTree.leafLabels_leaf] at hlen; simp at hlen; omega
  | node cs =>
    have hcan := T.1.2.1; rw [ht, isCanon_node_iff] at hcan
    rw [ht, isBoundedBranching_node] at hbb
    omega

/-! ### 2. Leaf-Relabeling Transport and Simultaneous First-Event Bijection -/

private lemma labeledTree_map_eq_self_of_forall {α : Type*} {f : α → α} :
    ∀ {t : LabeledTree α}, (∀ a ∈ t.leafLabels, f a = a) → t.map f = t
  | .leaf a, hf => by rw [LabeledTree.map_leaf, hf a (by simp)]
  | .node cs, hf => by
    have ih : ∀ c ∈ cs, c.map f = c := fun c _hc ↦ labeledTree_map_eq_self_of_forall fun a ha ↦
      hf a (by
        rw [LabeledTree.leafLabels_node]
        exact List.mem_flatten.mpr ⟨c.leafLabels, List.mem_map.mpr ⟨c, _hc, rfl⟩, ha⟩)
    rw [LabeledTree.map_node]; congr 1; exact (List.map_congr_left ih).trans (List.map_id cs)
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

private def lNodeMap {α β : Type*} (f : α → β) :
    ∀ {t : LabeledTree α}, LNode t → LNode (t.map f)
  | .leaf _, u => nomatch u
  | .node cs, .root _ => lNodeCongr (LabeledTree.map_node f cs).symm (.root _)
  | .node cs, .child _ j w =>
    lNodeCongr (LabeledTree.map_node f cs).symm
      (.child _ ⟨j.1, by simp⟩ (lNodeCongr (List.getElem_map _).symm (lNodeMap f w)))

private def lNodeUnmap {α β : Type*} (f : α → β) :
    ∀ {t : LabeledTree α}, LNode (t.map f) → LNode t
  | .leaf _, u => False.elim (nomatch lNodeCongr (LabeledTree.map_leaf f _) u)
  | .node cs, u =>
    match lNodeNodeEquiv _ (lNodeCongr (LabeledTree.map_node f cs) u) with
    | .inl () => .root cs
    | .inr ⟨j', w'⟩ =>
      .child cs ⟨j'.1, by simpa using j'.2⟩ (lNodeUnmap f (lNodeCongr (List.getElem_map _) w'))
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (by simpa using j'.2))

private lemma lNodeUnmap_lNodeMap {α β : Type*} (f : α → β) :
    ∀ {t : LabeledTree α} (u : LNode t), lNodeUnmap f (lNodeMap f u) = u
  | .leaf _, u => nomatch u
  | .node cs, .root _ => by
    rw [lNodeMap, lNodeUnmap, lNodeCongr_trans, lNodeCongr_rfl]; simp
  | .node cs, .child _ j w => by
    rw [lNodeMap, lNodeUnmap, lNodeCongr_trans, lNodeCongr_rfl]
    simp only [lNodeNodeEquiv_child, lNodeCongr_trans, lNodeCongr_rfl]
    exact congrArg (LNode.child cs j) (lNodeUnmap_lNodeMap f w)

private lemma lNodeMap_lNodeUnmap {α β : Type*} (f : α → β) :
    ∀ {t : LabeledTree α} (u : LNode (t.map f)), lNodeMap f (lNodeUnmap f u) = u
  | .leaf a, u => False.elim (nomatch lNodeCongr (LabeledTree.map_leaf f a) u)
  | .node cs, u => by
    have hmn := LabeledTree.map_node f cs
    rw [lNodeUnmap]
    cases hu : lNodeCongr hmn u with
    | root =>
      simp only [lNodeNodeEquiv_root, lNodeMap]
      symm; rw [← hu, lNodeCongr_trans, lNodeCongr_rfl]
    | child _ j' w' =>
      simp only [lNodeNodeEquiv_child, lNodeMap]
      have hu_eq : u = lNodeCongr hmn.symm (.child _ j' w') := by
        rw [← hu, lNodeCongr_trans, lNodeCongr_rfl]
      rw [lNodeMap_lNodeUnmap f, lNodeCongr_trans, lNodeCongr_rfl, ← hu_eq]
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem (by simpa using j'.2))

private lemma lAncestor_lNodeMap {α β : Type*} (f : α → β) :
    ∀ {t : LabeledTree α} (u v : LNode t),
      LAncestor (lNodeMap f u) (lNodeMap f v) ↔ LAncestor u v
  | .leaf _, u, _ => nomatch u
  | .node cs, .root _, .root _ => by simp only [lNodeMap, lAncestor_refl]
  | .node cs, .child _ _ _, .root _ => by
    simp only [lNodeMap, lAncestor_lNodeCongr]; exact ⟨fun _ ↦ .toRoot _ _, fun _ ↦ .toRoot _ _⟩
  | .node cs, .root _, .child _ _ _ => by
    simp only [lNodeMap, lAncestor_lNodeCongr]
    exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  | .node cs, .child _ j₁ w₁, .child _ j₂ w₂ => by
    have ih : ∀ x y : LNode cs[j₁.1],
        LAncestor (lNodeMap f x) (lNodeMap f y) ↔ LAncestor x y :=
      fun x y ↦ lAncestor_lNodeMap f x y
    simp only [lNodeMap, lAncestor_lNodeCongr, lAncestor_child_iff]
    by_cases hj : j₁ = j₂
    · subst hj; refine ⟨fun ⟨_, h⟩ ↦ ⟨rfl, ?_⟩, fun ⟨_, h⟩ ↦ ⟨rfl, ?_⟩⟩
      · rw [lNodeCongr_rfl] at h; rw [lNodeCongr_rfl]
        exact (ih w₁ w₂).mp (by rwa [← lAncestor_lNodeCongr])
      · rw [lNodeCongr_rfl] at h; rw [lNodeCongr_rfl]
        exact (lAncestor_lNodeCongr _ _ _).mpr ((ih w₁ w₂).mpr h)
    · exact ⟨fun ⟨h, _⟩ ↦ False.elim (hj (Fin.ext (Fin.mk.inj h))),
        fun ⟨h, _⟩ ↦ False.elim (hj h)⟩
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem j₁.2)

private def lNodeMapEquiv {α β : Type*} (f : α → β) (t : LabeledTree α) :
    LNode t ≃ LNode (t.map f) where
  toFun := lNodeMap f
  invFun := lNodeUnmap f
  left_inv := lNodeUnmap_lNodeMap f
  right_inv := lNodeMap_lNodeUnmap f

private noncomputable def lHistoryTotalMapEquiv {α β : Type*} (f : α → β) (t : LabeledTree α) :
    LHistoryTotal t ≃ LHistoryTotal (t.map f) :=
  let e := lNodeMapEquiv f t
  have hcard : Fintype.card (LNode t) = Fintype.card (LNode (t.map f)) := Fintype.card_congr e
  { toFun := fun ⟨z, h⟩ ↦
      ⟨finCongr (congrArg (· + 1) hcard) z,
        ⟨fun u ↦ ⟨(h.toFun (e.symm u)).1, by have := (h.toFun (e.symm u)).2; simp⟩,
          fun k ↦ by
            obtain ⟨u₀, hu₀⟩ := h.surjective ⟨k.1, by simpa using k.2⟩
            exact ⟨e u₀, Fin.ext (by simp [hu₀])⟩,
          fun u v huv hne ↦ by
            have huv' : LAncestor (e.symm u) (e.symm v) :=
              (lAncestor_lNodeMap f (e.symm u) (e.symm v)).mp (by
                change LAncestor (lNodeMap f (lNodeUnmap f u)) (lNodeMap f (lNodeUnmap f v))
                rwa [lNodeMap_lNodeUnmap, lNodeMap_lNodeUnmap])
            exact h.strictMono_ancestor _ _ huv' fun hq ↦ hne (e.symm.injective hq)⟩⟩
    invFun := fun ⟨z, h⟩ ↦
      ⟨finCongr (congrArg (· + 1) hcard.symm) z,
        ⟨fun u ↦ ⟨(h.toFun (e u)).1, by have := (h.toFun (e u)).2; simp⟩,
          fun k ↦ by
            obtain ⟨v₀, hv₀⟩ := h.surjective ⟨k.1, by simpa using k.2⟩
            exact ⟨e.symm v₀, Fin.ext (by simp [hv₀])⟩,
          fun u v huv hne ↦ by
            have huv' : LAncestor (e u) (e v) := (lAncestor_lNodeMap f u v).mpr huv
            exact h.strictMono_ancestor _ _ huv' fun hq ↦ hne (e.injective hq)⟩⟩
    left_inv := fun ⟨⟨z, hz⟩, h⟩ ↦ Sigma.ext (Fin.ext rfl) <|
      lHistory_heq_of_eq rfl fun u ↦ by simp
    right_inv := fun ⟨⟨z, hz⟩, h⟩ ↦ Sigma.ext (Fin.ext rfl) <|
      lHistory_heq_of_eq rfl fun u ↦ by simp }

private lemma lNodeMap_lNodeCongr {α β : Type*} (f : α → β) {t₁ t₂ : LabeledTree α}
    (h : t₁ = t₂) (u : LNode t₁) :
    lNodeMap f (lNodeCongr h u) = lNodeCongr (congrArg (LabeledTree.map f) h) (lNodeMap f u) := by
  subst h; simp [lNodeCongr_rfl]

private lemma lNodeCongr_node_root {α : Type*} {cs₁ cs₂ : List (LabeledTree α)}
    (h : LabeledTree.node cs₁ = LabeledTree.node cs₂) :
    lNodeCongr h (.root cs₁) = .root cs₂ := by
  obtain rfl : cs₁ = cs₂ := LabeledTree.node.inj h; simp [lNodeCongr_rfl]

private lemma lNodeCongr_node_child {α : Type*} {cs₁ cs₂ : List (LabeledTree α)}
    (hc : cs₁ = cs₂) (j : Fin cs₁.length) (w : LNode cs₁[j.1]) :
    lNodeCongr (congrArg LabeledTree.node hc) (.child cs₁ j w) =
      .child cs₂ ⟨j.1, hc ▸ j.2⟩ (lNodeCongr (by subst hc; rfl) w) := by
  subst hc; simp [lNodeCongr_rfl]

private lemma lNodeMap_comp_self_of_forall {α β : Type*} {f : α → β} {g : β → α} :
    ∀ {t : LabeledTree α} (hf : ∀ a ∈ t.leafLabels, g (f a) = a) (u : LNode t),
      lNodeCongr ((LabeledTree.map_map f g t).trans (labeledTree_map_eq_self_of_forall hf))
        (lNodeMap g (lNodeMap f u)) = u
  | .leaf _, _, u => nomatch u
  | .node cs, hf, .root _ => by
    rw [lNodeMap, lNodeMap_lNodeCongr, lNodeMap, lNodeCongr_trans, lNodeCongr_trans]
    exact lNodeCongr_node_root _
  | .node cs, hf, .child _ j w => by
    have ih : ∀ a ∈ cs[j.1].leafLabels, g (f a) = a := fun a ha ↦ hf a (by
      rw [LabeledTree.leafLabels_node]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩, ha⟩)
    have hcs : (cs.map (fun c ↦ c.map f)).map (fun c ↦ c.map g) = cs := by
      rw [List.map_map]
      refine (List.map_congr_left fun c hc ↦ ?_).trans (List.map_id cs)
      dsimp only [Function.comp_apply]; rw [LabeledTree.map_map]
      exact labeledTree_map_eq_self_of_forall fun a ha ↦ hf a (by
        rw [LabeledTree.leafLabels_node]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, ha⟩)
    rw [lNodeMap, lNodeMap_lNodeCongr, lNodeMap, lNodeCongr_trans, lNodeCongr_trans]
    rw [lNodeCongr_node_child hcs ⟨j.1, by simp⟩ _]
    refine congrArg (LNode.child cs j) ?_
    rw [lNodeCongr_trans, lNodeMap_lNodeCongr, lNodeCongr_trans]
    exact lNodeMap_comp_self_of_forall ih w

private lemma lHistoryTotalMapEquiv_comp_self {α β : Type*} {f : α → β} {g : β → α}
    {t : LabeledTree α} (hf : ∀ a ∈ t.leafLabels, g (f a) = a)
    (ht : (t.map f).map g = t) (h : LHistoryTotal t) :
    lHistoryTotalCongr ht (lHistoryTotalMapEquiv g (t.map f) (lHistoryTotalMapEquiv f t h)) =
      h := by
  have h1 : (lHistoryTotalCongr ht (lHistoryTotalMapEquiv g (t.map f)
      (lHistoryTotalMapEquiv f t h))).1.1 = h.1.1 := by
    rw [lHistoryTotalCongr_fst]; rfl
  refine Sigma.ext (Fin.ext h1) (lHistory_heq_of_eq h1 fun u ↦ ?_)
  rw [lHistoryTotalCongr_toFun_val]
  change (h.2.toFun ((lNodeMapEquiv f t).symm ((lNodeMapEquiv g (t.map f)).symm
    (lNodeCongr ht.symm u)))).1 = (h.2.toFun u).1
  have heq1 : (lNodeMapEquiv g (t.map f)).symm (lNodeCongr ht.symm u) = lNodeMapEquiv f t u :=
    (lNodeMapEquiv g (t.map f)).symm_apply_eq.mpr
      (by change lNodeCongr ht.symm u = lNodeMap g (lNodeMap f u)
          conv_lhs => rw [← lNodeMap_comp_self_of_forall hf u]
          rw [lNodeCongr_trans, lNodeCongr_rfl])
  rw [heq1, (lNodeMapEquiv f t).symm_apply_apply]

/-- Target type of the simultaneous first-event peeling bijection for Proposition 10. -/
abbrev SimRHS (r n : ℕ) : Type :=
  Σ (x : validSimEventTuples r n) (_P : ValidBlockCollection r n x.1),
    HistoryPair r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x.1 j)

private lemma lnode_nonempty_of_two_le {r n : ℕ} (hn : 2 ≤ n)
    (T : AtMostRFurcatingTopology r n) : Nonempty (LNode T.1.1) := by
  cases ht : T.1.1 with
  | leaf a =>
    have hlen : T.1.1.leafLabels.length = n := by simpa using T.1.2.2.length_eq
    rw [ht, LabeledTree.leafLabels_leaf] at hlen; simp at hlen; omega
  | node cs => exact ⟨.root cs⟩

private lemma firstEventBlocks_spec {r n : ℕ} (hn : 2 ≤ n)
    (T : AtMostRFurcatingTopology r n) (h : LHistoryTotal T.1.1) :
    (firstEventBlocks h).Nonempty ∧
      (∀ B ∈ firstEventBlocks h, 2 ≤ B.card ∧ B.card ≤ r) ∧
      (∀ B₁ ∈ firstEventBlocks h, ∀ B₂ ∈ firstEventBlocks h, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      BlocksDecomp (firstEventBlocks h) T.1.1 := by
  have ht_can : T.1.1.IsCanon := T.1.2.1
  have ht_nd : T.1.1.leafLabels.Nodup := T.1.2.2.symm.nodup (List.nodup_finRange n)
  have ht_bb : IsBoundedBranching r T.1.1 :=
    (isBoundedBranching_iff_isAtMostRFurcating r ht_can).mpr T.2
  obtain ⟨u_any⟩ := lnode_nonempty_of_two_le hn T
  have hz_pos : 0 < h.1.1 := lt_of_le_of_lt (Nat.zero_le _) (h.2.toFun u_any).2
  have hmin_of_zero : ∀ u : LNode T.1.1, (h.2.toFun u).1 = 0 →
      ∀ v : LNode T.1.1, LAncestor v u → v = u := fun u hu0 v hvu ↦ by
    by_contra hne
    have hlt := h.2.strictMono_ancestor v u hvu hne
    change (h.2.toFun v).1 < (h.2.toFun u).1 at hlt; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := h.2.surjective ⟨0, hz_pos⟩
    exact ⟨_, mem_firstEventBlocks_iff.mpr ⟨u₀, congrArg Fin.val hu₀, rfl⟩⟩
  · intro B hB
    obtain ⟨u, hu0, rfl⟩ := mem_firstEventBlocks_iff.mp hB
    obtain ⟨cs_u, hcs_u⟩ := lSubtreeAt_isNode u
    have hleaf := minimal_lSubtreeAt_children_leaf (hmin_of_zero u hu0) hcs_u
    have hcan_u : (LabeledTree.node cs_u).IsCanon := hcs_u ▸ lSubtreeAt_isCanon u ht_can
    have hbb_u : IsBoundedBranching r (LabeledTree.node cs_u) :=
      hcs_u ▸ lSubtreeAt_isBoundedBranching r u ht_bb
    obtain ⟨_, h2, hsort⟩ := eq_node_sort_leaf_of_children_leaf hcan_u hleaf
    have hlen_eq : cs_u.length = (LabeledTree.node cs_u).leafLabels.toFinset.card := by
      have hc := congrArg (fun t : LabeledTree (Fin n) ↦ match t with
        | .leaf _ => 0 | .node l => l.length) hsort
      simpa [Finset.length_sort] using hc
    rw [isBoundedBranching_node] at hbb_u
    rw [hcs_u]; exact ⟨h2, hlen_eq ▸ hbb_u.1⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := mem_firstEventBlocks_iff.mp hB₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_firstEventBlocks_iff.mp hB₂
    refine lSubtreeAt_incomparable_disjoint ht_nd (fun h12 ↦ ?_) (fun h21 ↦ ?_)
    · by_cases hueq : u₁ = u₂
      · subst hueq; exact hne rfl
      · have hlt := h.2.strictMono_ancestor u₁ u₂ h12 hueq
        change (h.2.toFun u₁).1 < (h.2.toFun u₂).1 at hlt; omega
    · by_cases hueq : u₂ = u₁
      · subst hueq; exact hne rfl
      · have hlt := h.2.strictMono_ancestor u₂ u₁ h21 hueq
        change (h.2.toFun u₂).1 < (h.2.toFun u₁).1 at hlt; omega
  · rw [blocksDecomp_iff]; intro B hB
    obtain ⟨u, hu0, huB⟩ := mem_firstEventBlocks_iff.mp hB
    exact Or.inl ⟨u, hmin_of_zero u hu0, huB⟩

private noncomputable def firstEventTuple {r n : ℕ} (P₀ : Finset (Finset (Fin n))) : ℕ → ℕ :=
  fun j ↦ if j ∈ Finset.Icc 2 r then (P₀.filter fun B ↦ B.card = j).card else 0

private lemma firstEventTuple_mem {r n : ℕ} (hn : 2 ≤ n)
    (T : AtMostRFurcatingTopology r n) (h : LHistoryTotal T.1.1) :
    firstEventTuple (r := r) (firstEventBlocks h) ∈ validSimEventTuples r n ∧
      IsValidBlockCollection r n (firstEventTuple (r := r) (firstEventBlocks h))
        (firstEventBlocks h) := by
  classical
  have ⟨hP_ne, hP_card, hP_disj, _⟩ := firstEventBlocks_spec hn T h
  have hvalid : IsValidBlockCollection r n (firstEventTuple (r := r) (firstEventBlocks h))
      (firstEventBlocks h) :=
    isValidBlockCollection_iff.mpr ⟨hP_card, hP_disj, fun j hj ↦ by simp [firstEventTuple, hj]⟩
  refine ⟨mem_validSimEventTuples_iff.mpr ⟨fun j hj ↦ by simp [firstEventTuple, hj], ?_, ?_⟩,
    hvalid⟩
  · rw [← card_biUnion_of_validBlockCollection hvalid]
    obtain ⟨B, hB⟩ := hP_ne
    exact (hP_card B hB).1.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem id hB))
  · rw [← card_biUnion_of_validBlockCollection hvalid]
    simpa [Fintype.card_fin] using Finset.card_le_univ ((firstEventBlocks h).biUnion id)

private noncomputable def simToFun {r n : ℕ} (hn : 2 ≤ n)
    (p : HistoryPair r n) : SimRHS r n :=
  let T := p.1; let h := p.2
  have ⟨hP_ne, hP_card, hP_disj, hP_dec⟩ := firstEventBlocks_spec hn T h
  have ⟨hx_mem, hP_valid⟩ := firstEventTuple_mem hn T h
  let P₀ := firstEventBlocks h
  let x₀ := firstEventTuple (r := r) P₀
  let P : ValidBlockCollection r n x₀ := ⟨P₀, hP_valid⟩
  have hspec := contractBlocks_spec hP_card hP_disj T.1.2.1
    (T.1.2.2.symm.nodup (List.nodup_finRange n))
    ((isBoundedBranching_iff_isAtMostRFurcating r T.1.2.1).mpr T.2) hP_dec
  let s_emb := contractBlocks P₀ T.1.1
  have hs_set : s_emb.leafLabels.toFinset = survivors P₀ := by
    rw [hspec.2.2.2.2.1]
    have hT_univ : T.1.1.leafLabels.toFinset = Finset.univ := by
      ext a; simp [T.1.2.2.mem_iff]
    rw [hT_univ, Finset.univ_inter]
  let m := n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x₀ j
  let s := s_emb.map (invSurv hx_mem P)
  have hs_can : s.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn hspec.2.1
    fun a ha b hb hab ↦ invSurv_lt_invSurv hx_mem P
      (hs_set ▸ List.mem_toFinset.mpr ha) (hs_set ▸ List.mem_toFinset.mpr hb) hab
  have hs_nd : s.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    refine hspec.2.2.2.1.map_on fun a ha b hb heq ↦ ?_
    have ha' := hs_set ▸ List.mem_toFinset.mpr ha
    have hb' := hs_set ▸ List.mem_toFinset.mpr hb
    have h1 := survEmb_invSurv hx_mem P ha'
    have h2 := survEmb_invSurv hx_mem P hb'
    rw [← h1, ← h2, heq]
  have hs_perm : s.leafLabels.Perm (List.finRange m) := by
    refine (List.perm_ext_iff_of_nodup hs_nd (List.nodup_finRange m)).mpr fun i ↦ ?_
    simp only [List.mem_finRange, iff_true, s, LabeledTree.leafLabels_map, List.mem_map]
    refine ⟨survEmb P i, ?_, invSurv_survEmb hx_mem P i⟩
    exact List.mem_toFinset.mp (hs_set.symm ▸ survEmb_mem P i)
  have hs_bb : IsAtMostRFurcating r s.forgetLabels := by
    rw [LabeledTree.forgetLabels_map, ← isBoundedBranching_iff_isAtMostRFurcating r hspec.2.1]
    exact hspec.2.2.1
  let h_exp : {h' : LHistoryTotal (s_emb.expandLeaves (graftBlocks P₀)) //
      firstEventBlocks h' = P₀} :=
    ⟨lHistoryTotalCongr hspec.2.2.2.2.2.symm h, by
      rw [firstEventBlocks_lHistoryTotalCongr]⟩
  let h' : LHistoryTotal s :=
    lHistoryTotalMapEquiv (invSurv hx_mem P) s_emb
      (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hspec.2.1 hspec.2.2.2.1 hspec.2.2.1
        hs_set h_exp)
  ⟨⟨x₀, hx_mem⟩, P, ⟨⟨s, hs_can, hs_perm⟩, hs_bb⟩, h'⟩

private noncomputable def simInvFun {r n : ℕ} (q : SimRHS r n) : HistoryPair r n :=
  let x := q.1; let P := q.2.1; let T' := q.2.2.1; let h' := q.2.2.2
  have hP_valid := isValidBlockCollection_iff.mp P.2
  have hP_ne : P.1.Nonempty := by
    have hsum := (sub_sum_pred_mul_bounds x.2).1
    have hcard : P.1.card = ∑ j ∈ Finset.Icc 2 r, x.1 j := card_of_validBlockCollection P.2
    exact Finset.card_pos.mp (by omega)
  let s_emb := T'.1.1.map (survEmb P)
  have hs_can : s_emb.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn T'.1.2.1
    fun _ _ _ _ h ↦ survEmb_strictMono P h
  have hs_nd : s_emb.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    exact (T'.1.2.2.symm.nodup (List.nodup_finRange _)).map (survEmb_strictMono P).injective
  have hs_bb : IsBoundedBranching r s_emb :=
    (isBoundedBranching_map r _).mp
      ((isBoundedBranching_iff_isAtMostRFurcating r T'.1.2.1).mpr T'.2)
  have hs_set : s_emb.leafLabels.toFinset = survivors P.1 := by
    ext a
    simp only [s_emb, LabeledTree.leafLabels_map, List.mem_toFinset, List.mem_map]
    refine ⟨?_, fun ha ↦ ⟨invSurv x.2 P a, ?_, survEmb_invSurv x.2 P ha⟩⟩
    · rintro ⟨i, _, rfl⟩; exact survEmb_mem P i
    · exact T'.1.2.2.mem_iff.mpr (List.mem_finRange _)
  have hspec := expandLeaves_graftBlocks_spec hP_valid.1 hP_valid.2.1 hs_can hs_nd hs_bb hs_set
  have ht_bb : IsAtMostRFurcating r (s_emb.expandLeaves (graftBlocks P.1)).forgetLabels :=
    (isBoundedBranching_iff_isAtMostRFurcating r hspec.1).mp hspec.2.1
  let h_exp := (lHistoryTotalExpandEquiv hP_ne hP_valid.1 hP_valid.2.1 hs_can hs_nd hs_bb
    hs_set).symm (lHistoryTotalMapEquiv (survEmb P) T'.1.1 h')
  ⟨⟨⟨s_emb.expandLeaves (graftBlocks P.1), hspec.1, hspec.2.2⟩, ht_bb⟩, h_exp.1⟩

private lemma atMostR_ext {r n : ℕ} {T₁ T₂ : AtMostRFurcatingTopology r n}
    (h : T₁.1.1 = T₂.1.1) : T₁ = T₂ := Subtype.ext (Subtype.ext h)

private lemma historyPair_ext {r n : ℕ} {T₁ T₂ : AtMostRFurcatingTopology r n}
    (hT : T₁ = T₂) {h₁ : LHistoryTotal T₁.1.1} {h₂ : LHistoryTotal T₂.1.1}
    (hh : lHistoryTotalCongr (congrArg (fun X : AtMostRFurcatingTopology r n ↦ X.1.1) hT) h₁ =
      h₂) :
    (⟨T₁, h₁⟩ : HistoryPair r n) = ⟨T₂, h₂⟩ := by
  subst hT; rw [lHistoryTotalCongr_rfl] at hh; subst hh; rfl

private lemma sim_right_inv_aux {r n : ℕ} (x₁ x₂ : validSimEventTuples r n) (hx : x₁ = x₂)
    (P₁ : ValidBlockCollection r n x₁.1) (P₂ : ValidBlockCollection r n x₂.1) (hP : P₁.1 = P₂.1)
    (hP_ne₁ : P₁.1.Nonempty) (hP_card₁ : ∀ B ∈ P₁.1, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj₁ : ∀ B₁ ∈ P₁.1, ∀ B₂ ∈ P₁.1, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hP_ne₂ : P₂.1.Nonempty) (hP_card₂ : ∀ B ∈ P₂.1, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj₂ : ∀ B₁ ∈ P₂.1, ∀ B₂ ∈ P₂.1, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (T'₂ : AtMostRFurcatingTopology r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x₂.1 j))
    (h'₂ : LHistoryTotal T'₂.1.1)
    (hs₂_can : (T'₂.1.1.map (survEmb P₂)).IsCanon)
    (hs₂_nd : (T'₂.1.1.map (survEmb P₂)).leafLabels.Nodup)
    (hs₂_bb : IsBoundedBranching r (T'₂.1.1.map (survEmb P₂)))
    (hs₂_set : (T'₂.1.1.map (survEmb P₂)).leafLabels.toFinset = survivors P₂.1)
    (s₁ : LabeledTree (Fin n)) (hs₁_eq : s₁ = T'₂.1.1.map (survEmb P₂))
    (hs₁_can : s₁.IsCanon) (hs₁_nd : s₁.leafLabels.Nodup) (hs₁_bb : IsBoundedBranching r s₁)
    (hs₁_set : s₁.leafLabels.toFinset = survivors P₁.1)
    (t : LabeledTree (Fin n)) (ht_eq : s₁.expandLeaves (graftBlocks P₁.1) = t)
    (ht_eq₂ : t = (T'₂.1.1.map (survEmb P₂)).expandLeaves (graftBlocks P₂.1))
    (h_t : LHistoryTotal t)
    (hh_t : h_t = lHistoryTotalCongr ht_eq₂.symm
      ((lHistoryTotalExpandEquiv hP_ne₂ hP_card₂ hP_disj₂ hs₂_can hs₂_nd hs₂_bb hs₂_set).symm
        (lHistoryTotalMapEquiv (survEmb P₂) T'₂.1.1 h'₂)).1)
    (hfirst : firstEventBlocks (lHistoryTotalCongr ht_eq.symm h_t) = P₁.1)
    (T'₁ : AtMostRFurcatingTopology r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x₁.1 j))
    (hT'₁ : T'₁.1.1 = s₁.map (invSurv x₁.2 P₁))
    (h'₁ : LHistoryTotal T'₁.1.1)
    (hh'₁ : lHistoryTotalCongr hT'₁ h'₁ =
      lHistoryTotalMapEquiv (invSurv x₁.2 P₁) s₁
        (lHistoryTotalExpandEquiv hP_ne₁ hP_card₁ hP_disj₁ hs₁_can hs₁_nd hs₁_bb hs₁_set
          ⟨lHistoryTotalCongr ht_eq.symm h_t, hfirst⟩)) :
    (⟨x₁, P₁, T'₁, h'₁⟩ : SimRHS r n) = ⟨x₂, P₂, T'₂, h'₂⟩ := by
  subst hx
  obtain rfl : P₁ = P₂ := Subtype.ext hP
  subst hs₁_eq
  have hT'_eq : T'₁ = T'₂ := atMostR_ext <| by
    rw [hT'₁, LabeledTree.map_map]
    exact labeledTree_map_eq_self_of_forall fun i _ ↦ invSurv_survEmb x₁.2 P₁ i
  refine congrArg (fun p : HistoryPair r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x₁.1 j) ↦
      (⟨x₁, P₁, p⟩ : SimRHS r n)) (historyPair_ext hT'_eq ?_)
  subst ht_eq
  have hsub : (⟨lHistoryTotalCongr rfl h_t, hfirst⟩ :
      {h : LHistoryTotal ((T'₂.1.1.map (survEmb P₁)).expandLeaves (graftBlocks P₁.1)) //
        firstEventBlocks h = P₁.1}) =
      (lHistoryTotalExpandEquiv hP_ne₂ hP_card₂ hP_disj₂ hs₂_can hs₂_nd hs₂_bb hs₂_set).symm
        (lHistoryTotalMapEquiv (survEmb P₁) T'₂.1.1 h'₂) := by
    apply Subtype.ext; dsimp only
    rw [lHistoryTotalCongr_rfl, hh_t]
    exact lHistoryTotalCongr_rfl _ _
  have h1' : h'₁ = lHistoryTotalCongr hT'₁.symm
      (lHistoryTotalMapEquiv (invSurv x₁.2 P₁) (T'₂.1.1.map (survEmb P₁))
        (lHistoryTotalExpandEquiv hP_ne₁ hP_card₁ hP_disj₁ hs₁_can hs₁_nd hs₁_bb hs₁_set
          ⟨lHistoryTotalCongr rfl h_t, hfirst⟩)) := by
    rw [← hh'₁, lHistoryTotalCongr_trans, lHistoryTotalCongr_rfl]
  rw [h1', hsub]
  obtain rfl : hP_ne₁ = hP_ne₂ := rfl
  obtain rfl : hP_card₁ = hP_card₂ := rfl
  obtain rfl : hP_disj₁ = hP_disj₂ := rfl
  obtain rfl : hs₁_can = hs₂_can := rfl
  obtain rfl : hs₁_nd = hs₂_nd := rfl
  obtain rfl : hs₁_bb = hs₂_bb := rfl
  obtain rfl : hs₁_set = hs₂_set := rfl
  rw [(lHistoryTotalExpandEquiv hP_ne₁ hP_card₁ hP_disj₁ hs₁_can hs₁_nd hs₁_bb
    hs₁_set).apply_symm_apply, lHistoryTotalCongr_trans]
  exact lHistoryTotalMapEquiv_comp_self (fun i _ ↦ invSurv_survEmb x₁.2 P₁ i) _ h'₂

private lemma sim_right_inv {r n : ℕ} (hn : 2 ≤ n) (q : SimRHS r n) :
    simToFun hn (simInvFun q) = q := by
  rcases q with ⟨x, P, T', h'⟩
  have hP_valid := isValidBlockCollection_iff.mp P.2
  have hP_ne : P.1.Nonempty := by
    have hsum := (sub_sum_pred_mul_bounds x.2).1
    have hcard : P.1.card = ∑ j ∈ Finset.Icc 2 r, x.1 j := card_of_validBlockCollection P.2
    exact Finset.card_pos.mp (by omega)
  let s₂ := T'.1.1.map (survEmb P)
  have hs₂_can : s₂.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn T'.1.2.1
    fun _ _ _ _ h ↦ survEmb_strictMono P h
  have hs₂_nd : s₂.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    exact (T'.1.2.2.symm.nodup (List.nodup_finRange _)).map (survEmb_strictMono P).injective
  have hs₂_bb : IsBoundedBranching r s₂ :=
    (isBoundedBranching_map r _).mp
      ((isBoundedBranching_iff_isAtMostRFurcating r T'.1.2.1).mpr T'.2)
  have hs₂_set : s₂.leafLabels.toFinset = survivors P.1 := by
    ext a
    simp only [s₂, LabeledTree.leafLabels_map, List.mem_toFinset, List.mem_map]
    refine ⟨?_, fun ha ↦ ⟨invSurv x.2 P a, ?_, survEmb_invSurv x.2 P ha⟩⟩
    · rintro ⟨i, _, rfl⟩; exact survEmb_mem P i
    · exact T'.1.2.2.mem_iff.mpr (List.mem_finRange _)
  have hspec_u := expandLeaves_graftBlocks_spec hP_valid.1 hP_valid.2.1
    hs₂_can hs₂_nd hs₂_bb hs₂_set
  have ht_bb : IsAtMostRFurcating r (s₂.expandLeaves (graftBlocks P.1)).forgetLabels :=
    (isBoundedBranching_iff_isAtMostRFurcating r hspec_u.1).mp hspec_u.2.1
  let h_exp_u := (lHistoryTotalExpandEquiv hP_ne hP_valid.1 hP_valid.2.1 hs₂_can hs₂_nd hs₂_bb
    hs₂_set).symm (lHistoryTotalMapEquiv (survEmb P) T'.1.1 h')
  let T_u : AtMostRFurcatingTopology r n :=
    ⟨⟨s₂.expandLeaves (graftBlocks P.1), hspec_u.1, hspec_u.2.2⟩, ht_bb⟩
  have hinv_eq : simInvFun ⟨x, P, T', h'⟩ = ⟨T_u, h_exp_u.1⟩ := rfl
  rw [hinv_eq]
  have ⟨hP_ne₁, hP_card₁, hP_disj₁, hP_dec₁⟩ := firstEventBlocks_spec hn T_u h_exp_u.1
  have ⟨hx_mem₁, hP_valid₁⟩ := firstEventTuple_mem hn T_u h_exp_u.1
  let P₀ := firstEventBlocks h_exp_u.1
  let x₀ := firstEventTuple (r := r) P₀
  let P₁ : ValidBlockCollection r n x₀ := ⟨P₀, hP_valid₁⟩
  have hspec_p := contractBlocks_spec hP_card₁ hP_disj₁ T_u.1.2.1
    (T_u.1.2.2.symm.nodup (List.nodup_finRange n))
    ((isBoundedBranching_iff_isAtMostRFurcating r T_u.1.2.1).mpr T_u.2) hP_dec₁
  let s₁ := contractBlocks P₀ T_u.1.1
  have hs₁_set : s₁.leafLabels.toFinset = survivors P₀ := by
    rw [hspec_p.2.2.2.2.1]
    have hT_univ : T_u.1.1.leafLabels.toFinset = Finset.univ := by
      ext a; simp [T_u.1.2.2.mem_iff]
    rw [hT_univ, Finset.univ_inter]
  have hfirst_eq : P₀ = P.1 := h_exp_u.2
  have hx_eq : (⟨x₀, hx_mem₁⟩ : validSimEventTuples r n) = x := by
    apply Subtype.ext; funext j; dsimp only [x₀, firstEventTuple]; split_ifs with hj
    · rw [hfirst_eq]; exact hP_valid.2.2 j hj
    · exact ((mem_validSimEventTuples_iff.mp x.2).1 j hj).symm
  have hs_contract : s₁ = s₂ := by
    change contractBlocks P₀ (s₂.expandLeaves (graftBlocks P.1)) = s₂
    rw [hfirst_eq]
    exact contractBlocks_expandLeaves_graftBlocks hP_valid.1 hP_valid.2.1 hs₂_can hs₂_nd
      fun a ha ↦ hs₂_set ▸ List.mem_toFinset.mpr ha
  let s_out := s₁.map (invSurv hx_mem₁ P₁)
  have hs_out_can : s_out.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn hspec_p.2.1
    fun a ha b hb hab ↦ invSurv_lt_invSurv hx_mem₁ P₁
      (hs₁_set ▸ List.mem_toFinset.mpr ha) (hs₁_set ▸ List.mem_toFinset.mpr hb) hab
  have hs_out_nd : s_out.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    refine hspec_p.2.2.2.1.map_on fun a ha b hb heq ↦ ?_
    have ha' := hs₁_set ▸ List.mem_toFinset.mpr ha
    have hb' := hs₁_set ▸ List.mem_toFinset.mpr hb
    rw [← survEmb_invSurv hx_mem₁ P₁ ha', ← survEmb_invSurv hx_mem₁ P₁ hb', heq]
  have hs_out_perm : s_out.leafLabels.Perm (List.finRange _) := by
    refine (List.perm_ext_iff_of_nodup hs_out_nd (List.nodup_finRange _)).mpr fun i ↦ ?_
    simp only [List.mem_finRange, iff_true, s_out, LabeledTree.leafLabels_map, List.mem_map]
    exact ⟨survEmb P₁ i, List.mem_toFinset.mp (hs₁_set.symm ▸ survEmb_mem P₁ i),
      invSurv_survEmb hx_mem₁ P₁ i⟩
  have hs_out_bb : IsAtMostRFurcating r s_out.forgetLabels := by
    rw [LabeledTree.forgetLabels_map, ← isBoundedBranching_iff_isAtMostRFurcating r hspec_p.2.1]
    exact hspec_p.2.2.1
  let T'₁ : AtMostRFurcatingTopology r _ := ⟨⟨s_out, hs_out_can, hs_out_perm⟩, hs_out_bb⟩
  let h_exp_p : {h' : LHistoryTotal (s₁.expandLeaves (graftBlocks P₀)) //
      firstEventBlocks h' = P₀} :=
    ⟨lHistoryTotalCongr hspec_p.2.2.2.2.2.symm h_exp_u.1,
      by rw [firstEventBlocks_lHistoryTotalCongr]⟩
  let h'₁ : LHistoryTotal T'₁.1.1 :=
    lHistoryTotalMapEquiv (invSurv hx_mem₁ P₁) s₁
      (lHistoryTotalExpandEquiv hP_ne₁ hP_card₁ hP_disj₁ hspec_p.2.1 hspec_p.2.2.2.1 hspec_p.2.2.1
        hs₁_set h_exp_p)
  have hto_eq : simToFun hn ⟨T_u, h_exp_u.1⟩ = ⟨⟨x₀, hx_mem₁⟩, P₁, T'₁, h'₁⟩ := rfl
  rw [hto_eq]
  exact sim_right_inv_aux ⟨x₀, hx_mem₁⟩ x hx_eq P₁ P hfirst_eq hP_ne₁ hP_card₁ hP_disj₁
    hP_ne hP_valid.1 hP_valid.2.1 T' h' hs₂_can hs₂_nd hs₂_bb hs₂_set s₁ hs_contract
    hspec_p.2.1 hspec_p.2.2.2.1 hspec_p.2.2.1 hs₁_set T_u.1.1 hspec_p.2.2.2.2.2 rfl
    h_exp_u.1 (lHistoryTotalCongr_rfl _ _).symm (by rw [firstEventBlocks_lHistoryTotalCongr])
    T'₁ rfl h'₁ (lHistoryTotalCongr_rfl _ _)

private lemma sim_left_inv_aux {r n : ℕ} (P₀ : Finset (Finset (Fin n)))
    (hP_ne : P₀.Nonempty) (hP_card : ∀ B ∈ P₀, 2 ≤ B.card ∧ B.card ≤ r)
    (hP_disj : ∀ B₁ ∈ P₀, ∀ B₂ ∈ P₀, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (s₂ : LabeledTree (Fin n)) (hs₂_can : s₂.IsCanon) (hs₂_nd : s₂.leafLabels.Nodup)
    (hs₂_bb : IsBoundedBranching r s₂) (hs₂_set : s₂.leafLabels.toFinset = survivors P₀)
    (s₁ : LabeledTree (Fin n)) (hs₁ : s₁ = s₂)
    (hs₁_can : s₁.IsCanon) (hs₁_nd : s₁.leafLabels.Nodup)
    (hs₁_bb : IsBoundedBranching r s₁) (hs₁_set : s₁.leafLabels.toFinset = survivors P₀)
    (T₁ T₂ : AtMostRFurcatingTopology r n)
    (hT₁ : T₁.1.1 = s₁.expandLeaves (graftBlocks P₀))
    (hT₂ : s₂.expandLeaves (graftBlocks P₀) = T₂.1.1)
    (h : LHistoryTotal T₂.1.1)
    (hfirst : firstEventBlocks (lHistoryTotalCongr hT₂.symm h) = P₀)
    (h_mid : LHistoryTotal s₁)
    (hh_mid : lHistoryTotalCongr hs₁ h_mid =
      lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₂_can hs₂_nd hs₂_bb hs₂_set
        ⟨lHistoryTotalCongr hT₂.symm h, hfirst⟩)
    (h_out : LHistoryTotal T₁.1.1)
    (hh_out : lHistoryTotalCongr hT₁ h_out =
      ((lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₁_can hs₁_nd hs₁_bb hs₁_set).symm
        h_mid).1) :
    (⟨T₁, h_out⟩ : HistoryPair r n) = ⟨T₂, h⟩ := by
  subst hs₁
  rw [lHistoryTotalCongr_rfl] at hh_mid
  subst hh_mid
  have hTeq : T₁ = T₂ := atMostR_ext (hT₁.trans hT₂)
  refine historyPair_ext hTeq ?_
  have hh_out_symm : h_out = lHistoryTotalCongr hT₁.symm
      ((lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₁_can hs₁_nd hs₁_bb hs₁_set).symm
        (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₂_can hs₂_nd hs₂_bb hs₂_set
          ⟨lHistoryTotalCongr hT₂.symm h, hfirst⟩)).1 := by
    rw [← hh_out, lHistoryTotalCongr_trans, lHistoryTotalCongr_rfl]
  rw [hh_out_symm]
  obtain rfl : hs₁_can = hs₂_can := rfl
  obtain rfl : hs₁_nd = hs₂_nd := rfl
  obtain rfl : hs₁_bb = hs₂_bb := rfl
  obtain rfl : hs₁_set = hs₂_set := rfl
  have hsymm : ((lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₁_can hs₁_nd hs₁_bb hs₁_set).symm
      (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₁_can hs₁_nd hs₁_bb hs₁_set
        ⟨lHistoryTotalCongr hT₂.symm h, hfirst⟩)).1 = lHistoryTotalCongr hT₂.symm h :=
    congrArg Subtype.val ((lHistoryTotalExpandEquiv hP_ne hP_card hP_disj
      hs₁_can hs₁_nd hs₁_bb hs₁_set).left_inv _)
  rw [hsymm, lHistoryTotalCongr_trans, lHistoryTotalCongr_trans]
  exact lHistoryTotalCongr_rfl _ _

private lemma sim_left_inv {r n : ℕ} (hn : 2 ≤ n) (p : HistoryPair r n) :
    simInvFun (simToFun hn p) = p := by
  rcases p with ⟨T, h⟩
  have ⟨hP_ne, hP_card, hP_disj, hP_dec⟩ := firstEventBlocks_spec hn T h
  have ⟨hx_mem, hP_valid⟩ := firstEventTuple_mem hn T h
  let P₀ := firstEventBlocks h
  let x₀ := firstEventTuple (r := r) P₀
  let P : ValidBlockCollection r n x₀ := ⟨P₀, hP_valid⟩
  have hspec := contractBlocks_spec hP_card hP_disj T.1.2.1
    (T.1.2.2.symm.nodup (List.nodup_finRange n))
    ((isBoundedBranching_iff_isAtMostRFurcating r T.1.2.1).mpr T.2) hP_dec
  let s_emb := contractBlocks P₀ T.1.1
  have hs_set : s_emb.leafLabels.toFinset = survivors P₀ := by
    rw [hspec.2.2.2.2.1]
    have hT_univ : T.1.1.leafLabels.toFinset = Finset.univ := by
      ext a; simp [T.1.2.2.mem_iff]
    rw [hT_univ, Finset.univ_inter]
  let m := n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x₀ j
  let s := s_emb.map (invSurv hx_mem P)
  have hs_can : s.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn hspec.2.1
    fun a ha b hb hab ↦ invSurv_lt_invSurv hx_mem P
      (hs_set ▸ List.mem_toFinset.mpr ha) (hs_set ▸ List.mem_toFinset.mpr hb) hab
  have hs_nd : s.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    refine hspec.2.2.2.1.map_on fun a ha b hb heq ↦ ?_
    have ha' := hs_set ▸ List.mem_toFinset.mpr ha
    have hb' := hs_set ▸ List.mem_toFinset.mpr hb
    have h1 := survEmb_invSurv hx_mem P ha'
    have h2 := survEmb_invSurv hx_mem P hb'
    rw [← h1, ← h2, heq]
  have hs_perm : s.leafLabels.Perm (List.finRange m) := by
    refine (List.perm_ext_iff_of_nodup hs_nd (List.nodup_finRange m)).mpr fun i ↦ ?_
    simp only [List.mem_finRange, iff_true, s, LabeledTree.leafLabels_map, List.mem_map]
    refine ⟨survEmb P i, ?_, invSurv_survEmb hx_mem P i⟩
    exact List.mem_toFinset.mp (hs_set.symm ▸ survEmb_mem P i)
  have hs_bb : IsAtMostRFurcating r s.forgetLabels := by
    rw [LabeledTree.forgetLabels_map, ← isBoundedBranching_iff_isAtMostRFurcating r hspec.2.1]
    exact hspec.2.2.1
  let h_exp : {h' : LHistoryTotal (s_emb.expandLeaves (graftBlocks P₀)) //
      firstEventBlocks h' = P₀} :=
    ⟨lHistoryTotalCongr hspec.2.2.2.2.2.symm h, by rw [firstEventBlocks_lHistoryTotalCongr]⟩
  let h' : LHistoryTotal s :=
    lHistoryTotalMapEquiv (invSurv hx_mem P) s_emb
      (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hspec.2.1 hspec.2.2.2.1 hspec.2.2.1
        hs_set h_exp)
  let T' : AtMostRFurcatingTopology r m := ⟨⟨s, hs_can, hs_perm⟩, hs_bb⟩
  have hto_eq : simToFun hn ⟨T, h⟩ = ⟨⟨x₀, hx_mem⟩, P, T', h'⟩ := rfl
  rw [hto_eq]
  let s₁ := T'.1.1.map (survEmb P)
  have hs₁_can : s₁.IsCanon := LabeledTree.isCanon_map_of_strictMonoOn T'.1.2.1
    fun _ _ _ _ hlt ↦ survEmb_strictMono P hlt
  have hs₁_nd : s₁.leafLabels.Nodup := by
    rw [LabeledTree.leafLabels_map]
    exact (T'.1.2.2.symm.nodup (List.nodup_finRange _)).map (survEmb_strictMono P).injective
  have hs₁_bb : IsBoundedBranching r s₁ :=
    (isBoundedBranching_map r _).mp
      ((isBoundedBranching_iff_isAtMostRFurcating r T'.1.2.1).mpr T'.2)
  have hs₁_set : s₁.leafLabels.toFinset = survivors P₀ := by
    ext a
    simp only [s₁, LabeledTree.leafLabels_map, List.mem_toFinset, List.mem_map]
    refine ⟨?_, fun ha ↦ ⟨invSurv hx_mem P a, ?_, survEmb_invSurv hx_mem P ha⟩⟩
    · rintro ⟨i, _, rfl⟩; exact survEmb_mem P i
    · exact T'.1.2.2.mem_iff.mpr (List.mem_finRange _)
  have hs_map : s₁ = s_emb := by
    change (s_emb.map (invSurv hx_mem P)).map (survEmb P) = s_emb
    rw [LabeledTree.map_map]
    exact labeledTree_map_eq_self_of_forall fun a ha ↦
      survEmb_invSurv hx_mem P (hs_set ▸ List.mem_toFinset.mpr ha)
  have hh_mid := lHistoryTotalMapEquiv_comp_self
    (fun a ha ↦ survEmb_invSurv hx_mem P (hs_set ▸ List.mem_toFinset.mpr ha)) hs_map
    (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hspec.2.1 hspec.2.2.2.1 hspec.2.2.1
      hs_set h_exp)
  have hspec_out := expandLeaves_graftBlocks_spec hP_card hP_disj hs₁_can hs₁_nd hs₁_bb hs₁_set
  have ht_bb_out : IsAtMostRFurcating r (s₁.expandLeaves (graftBlocks P₀)).forgetLabels :=
    (isBoundedBranching_iff_isAtMostRFurcating r hspec_out.1).mp hspec_out.2.1
  let T_out : AtMostRFurcatingTopology r n :=
    ⟨⟨s₁.expandLeaves (graftBlocks P₀), hspec_out.1, hspec_out.2.2⟩, ht_bb_out⟩
  let h_exp_out := (lHistoryTotalExpandEquiv hP_ne hP_card hP_disj hs₁_can hs₁_nd hs₁_bb
    hs₁_set).symm (lHistoryTotalMapEquiv (survEmb P) T'.1.1 h')
  have hinv_eq : simInvFun ⟨⟨x₀, hx_mem⟩, P, T', h'⟩ = ⟨T_out, h_exp_out.1⟩ := rfl
  rw [hinv_eq]
  exact sim_left_inv_aux P₀ hP_ne hP_card hP_disj s_emb hspec.2.1 hspec.2.2.2.1 hspec.2.2.1
    hs_set s₁ hs_map hs₁_can hs₁_nd hs₁_bb hs₁_set T_out T rfl hspec.2.2.2.2.2 h
    (by rw [firstEventBlocks_lHistoryTotalCongr]) _ hh_mid h_exp_out.1
    (lHistoryTotalCongr_rfl _ _)

/-- Simultaneous first-event peeling bijection for tie-permitting labeled histories on
at-most-`r`-furcating trees (`2 ≤ r`, `2 ≤ n`). -/
noncomputable def totalSimBijection {r n : ℕ} (_hr : 2 ≤ r) (hn : 2 ≤ n) :
    HistoryPair r n ≃ SimRHS r n where
  toFun := simToFun hn
  invFun := simInvFun
  left_inv := sim_left_inv hn
  right_inv := sim_right_inv hn

/-! ### 3. Proposition 10, Stabilization, and $r = 2$ Case -/

private lemma card_simRHS_fiber (r n : ℕ) (x : validSimEventTuples r n) :
    Fintype.card (Σ (_P : ValidBlockCollection r n x.1),
        HistoryPair r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x.1 j)) =
      simMultinomialWeight r n x.1 *
        totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x.1 j) := by
  rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    card_validBlockCollection_eq_simMultinomialWeight x.2, card_historyPair, smul_eq_mul]

/-- Proposition 10 for `2 ≤ r` and `2 ≤ n`:
$S_r(n) = \sum_{x} \mathrm{simMultinomialWeight}(r, n, x) S_r(n - \sum_{j=2}^r (j - 1) x_j)$. -/
theorem totalSimHistories_recurrence_of_ge_two {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    totalSimHistories r n =
      ∑ x ∈ validSimEventTuples r n,
        simMultinomialWeight r n x *
          totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) := by
  rw [← card_historyPair, Fintype.card_congr (totalSimBijection hr hn), Fintype.card_sigma]
  simp_rw [card_simRHS_fiber]
  exact Finset.sum_coe_sort (validSimEventTuples r n) fun x ↦
    simMultinomialWeight r n x * totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j)

/-- Proposition 10 for all `r : ℕ` and `2 ≤ n`. -/
theorem totalSimHistories_rec {r n : ℕ} (hn : 2 ≤ n) :
    totalSimHistories r n =
      ∑ x ∈ validSimEventTuples r n,
        simMultinomialWeight r n x *
          totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) := by
  by_cases hr : 2 ≤ r
  · exact totalSimHistories_recurrence_of_ge_two hr hn
  · rw [totalSimHistories_of_lt_two (by omega) hn,
      validSimEventTuples_eq_empty_of_lt_two (by omega), Finset.sum_empty]

/-- Full statement of Proposition 10: $S_r(1) = 1$ and the
simultaneous coalescence recurrence for `2 ≤ n`. -/
theorem totalSimHistories_prop_ten (r : ℕ) :
    totalSimHistories r 1 = 1 ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        totalSimHistories r n =
          ∑ x ∈ validSimEventTuples r n,
            simMultinomialWeight r n x *
              totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) :=
  ⟨totalSimHistories_one r, fun _ hn ↦ totalSimHistories_rec hn⟩

/-- Verbatim explicit-fraction form of Proposition 10:
$S_r(n) = \sum_{x} \frac{n!}{\left[\prod_{j=2}^r (j!)^{x_j} x_j!\right]
(n - \sum_{j=2}^r j x_j)!} S_r(n - \sum_{j=2}^r (j - 1) x_j)$. -/
theorem totalSimHistories_rec_explicit {r n : ℕ} (hn : 2 ≤ n) :
    totalSimHistories r n =
      ∑ x ∈ validSimEventTuples r n,
        (n.factorial /
          ((∏ j ∈ Finset.Icc 2 r, j.factorial ^ x j * (x j).factorial) *
            (n - ∑ j ∈ Finset.Icc 2 r, j * x j).factorial)) *
          totalSimHistories r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) := by
  rw [totalSimHistories_rec hn]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [simMultinomialWeight_def]

/-- Diagonal stabilization (Table 2 caption, line 374): for `1 ≤ n` and `n ≤ r`,
$S_r(n) = S_n(n)$. -/
theorem totalSimHistories_eq_of_ge {r n : ℕ} (_hn : 1 ≤ n) (hnr : n ≤ r) :
    totalSimHistories r n = totalSimHistories n n :=
  totalSimHistories_eq_diag hnr

/-- Strict bifurcation ($r = 2$) specialization (line 380; Proposition 5 of Dickey & Rosenberg
2025): for `2 ≤ n`,
$S_2(n) = \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{n!}{2^k k! (n - 2k)!} S_2(n - k)$. -/
theorem totalSimHistories_two_rec {n : ℕ} (hn : 2 ≤ n) :
    totalSimHistories 2 n =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        (n.factorial / (2 ^ k * k.factorial * (n - 2 * k).factorial)) *
          totalSimHistories 2 (n - k) := by
  rw [totalSimHistories_rec_explicit hn]
  refine Finset.sum_bij (fun x _ ↦ x 2) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    (fun k hk ↦ ?_) (fun x _ ↦ ?_)
  · obtain ⟨_, h2, hle⟩ := mem_validSimEventTuples_iff.mp hx
    rw [Finset.Icc_self, Finset.sum_singleton] at h2 hle
    exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩
  · have hx0 := (mem_validSimEventTuples_iff.mp hx).1
    have hy0 := (mem_validSimEventTuples_iff.mp hy).1
    funext j; by_cases hj : j = 2
    · exact hj ▸ hxy
    · rw [hx0 j (by simp [hj]), hy0 j (by simp [hj])]
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hmul : 2 * k ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hk2; omega
    refine ⟨fun j ↦ if j = 2 then k else 0, ?_, by simp⟩
    exact mem_validSimEventTuples_iff.mpr
      ⟨fun j hj ↦ by simp only [Finset.mem_Icc] at hj; split_ifs with h2 <;> omega,
       by simp [Finset.Icc_self]; omega, by simp [Finset.Icc_self]; omega⟩
  · simp [Finset.Icc_self, Nat.factorial_two]

/-! ### 4. Computable Bounded-Partition DP and Verification of Table 2 -/

private def fallingChooseAux : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | rem, m + 1, j => rem.choose j * fallingChooseAux (rem - j) m j

private lemma fallingChooseAux_eq_prod (rem m j : ℕ) :
    fallingChooseAux rem m j = ∏ i ∈ Finset.range m, (rem - i * j).choose j := by
  induction m generalizing rem with
  | zero => simp [fallingChooseAux]
  | succ m ih =>
    rw [fallingChooseAux, Finset.prod_range_succ', ih (rem - j), mul_comm]
    simp only [Nat.zero_mul, Nat.sub_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.sub_sub, add_one_mul, add_comm j (i * j)]

private def singleGroupWeight (rem m j : ℕ) : ℕ :=
  fallingChooseAux rem m j / m.factorial

private lemma singleGroupWeight_eq (rem m j : ℕ) :
    singleGroupWeight rem m j =
      (∏ i ∈ Finset.range m, (rem - i * j).choose j) / m.factorial := by
  rw [singleGroupWeight, fallingChooseAux_eq_prod]

private def simSumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => simSumRange k f + f k

private lemma simSumRange_eq (k : ℕ) (f : ℕ → ℕ) :
    simSumRange k f = ∑ m ∈ Finset.range k, f m := by
  induction k with
  | zero => simp [simSumRange]
  | succ k ih => rw [simSumRange, ih, Finset.sum_range_succ]

private def simSumLoop (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, red => if 0 < red then g red else 0
  | d + 1, j, rem, red =>
    simSumRange (rem / j + 1) fun m ↦
      singleGroupWeight rem m j *
        simSumLoop g d (j + 1) (rem - m * j) (red + (j - 1) * m)

private def simSumLoopRec (n : ℕ) (f : (k : ℕ) → k < n → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, red =>
    if _ : 0 < red then if _ : 0 < n then f (n - red) (by omega) else 0 else 0
  | d + 1, j, rem, red =>
    simSumRange (rem / j + 1) fun m ↦
      singleGroupWeight rem m j *
        simSumLoopRec n f d (j + 1) (rem - m * j) (red + (j - 1) * m)

private lemma simSumLoopRec_eq_simSumLoop (n : ℕ) (f : (k : ℕ) → k < n → ℕ) :
    ∀ d j rem red,
      simSumLoopRec n f d j rem red =
        simSumLoop (fun red ↦ if _ : 0 < red then if _ : 0 < n then f (n - red) (by omega)
          else 0 else 0) d j rem red
  | 0, j, rem, red => by
    simp only [simSumLoopRec, simSumLoop]; split_ifs <;> rfl
  | d + 1, j, rem, red => by
    simp only [simSumLoopRec, simSumLoop, simSumRange_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [simSumLoopRec_eq_simSumLoop n f d]

private noncomputable def tailTuples : ℕ → ℕ → ℕ → Finset (ℕ → ℕ)
  | _, 0, _ => {fun _ ↦ 0}
  | j, d + 1, rem => by
    classical
    exact (Finset.range (rem / j + 1)).biUnion fun m ↦
      (tailTuples (j + 1) d (rem - m * j)).image fun y k ↦ if k = j then m else y k

private lemma mem_tailTuples_iff :
    ∀ {d j rem : ℕ} (_hj : 1 ≤ j) {x : ℕ → ℕ},
      x ∈ tailTuples j d rem ↔
        (∀ k, k ∉ Finset.Ico j (j + d) → x k = 0) ∧
          ∑ k ∈ Finset.Ico j (j + d), k * x k ≤ rem
  | 0, j, rem, _hj, x => by
    simp only [tailTuples, Finset.mem_singleton, Nat.add_zero, Finset.Ico_self,
      Finset.notMem_empty, not_false_eq_true, Finset.sum_empty, Nat.zero_le, and_true]
    exact ⟨fun h k _ ↦ by subst h; rfl, fun h ↦ funext fun k ↦ h k trivial⟩
  | d + 1, j, rem, hj, x => by
    classical
    simp only [tailTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    have hIco : Finset.Ico j (j + (d + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + d)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) (j + 1 + d) := by simp
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, y, hy, rfl⟩
      obtain ⟨hysupp, hysum⟩ := (mem_tailTuples_iff (by omega : 1 ≤ j + 1)).mp hy
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [hIco, Finset.mem_insert, not_or] at hk
        simp only [hk.1, ↓reduceIte]
        exact hysupp k (by simpa [add_assoc] using hk.2)
      · rw [hIco, Finset.sum_insert hnot]
        dsimp only
        simp only [↓reduceIte]
        have hcongr : ∑ k ∈ Finset.Ico (j + 1) (j + 1 + d),
            k * (if k = j then m else y k) =
            ∑ k ∈ Finset.Ico (j + 1) (j + 1 + d), k * y k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_ne : k ≠ j := by simp only [Finset.mem_Ico] at hk; omega
            simp [hk_ne]
        rw [hcongr]
        have hm_le : m * j ≤ rem :=
          (Nat.le_div_iff_mul_le (by omega : 0 < j)).mp (Nat.lt_succ_iff.mp hm)
        rw [show j + 1 + d = (j + 1) + d by omega] at hysum
        rw [mul_comm j m]; omega
    · rintro ⟨hxsupp, hxsum⟩
      rw [hIco, Finset.sum_insert hnot] at hxsum
      have hx_j : x j * j ≤ rem := by rw [mul_comm]; omega
      refine ⟨x j, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr hx_j),
        fun k ↦ if k = j then 0 else x k, ?_, ?_⟩
      · refine (mem_tailTuples_iff (by omega : 1 ≤ j + 1)).mpr ⟨fun k hk ↦ ?_, ?_⟩
        · by_cases hkj : k = j
          · simp [hkj]
          · simp only [hkj, ↓reduceIte]
            exact hxsupp k (by simp only [Finset.mem_Ico] at hk ⊢; omega)
        · have hcongr : ∑ k ∈ Finset.Ico (j + 1) ((j + 1) + d),
              k * (if k = j then 0 else x k) =
              ∑ k ∈ Finset.Ico (j + 1) (j + 1 + d), k * x k :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk_ne : k ≠ j := by simp only [Finset.mem_Ico] at hk; omega
              simp [hk_ne]
          rw [hcongr, show (j + 1) + d = j + 1 + d by omega] at *
          rw [mul_comm j (x j)] at hxsum; omega
      · funext k; by_cases hkj : k = j
        · simp [hkj]
        · simp [hkj]

private lemma simSumLoop_eq_sum_tailTuples (g : ℕ → ℕ) :
    ∀ (d j rem red : ℕ), 1 ≤ j →
      simSumLoop g d j rem red =
        ∑ y ∈ tailTuples j d rem,
          (∏ k ∈ Finset.Ico j (j + d),
            singleGroupWeight (rem - ∑ l ∈ Finset.Ico j k, l * y l) (y k) k) *
          (if 0 < red + ∑ k ∈ Finset.Ico j (j + d), (k - 1) * y k then
            g (red + ∑ k ∈ Finset.Ico j (j + d), (k - 1) * y k)
          else 0)
  | 0, j, rem, red, _hj => by
    simp [simSumLoop, tailTuples]
  | d + 1, j, rem, red, hj => by
    classical
    have ih : ∀ m : ℕ, simSumLoop g d (j + 1) (rem - m * j) (red + (j - 1) * m) = _ :=
      fun m ↦ simSumLoop_eq_sum_tailTuples g d (j + 1) (rem - m * j) (red + (j - 1) * m) (by omega)
    rw [simSumLoop, simSumRange_eq]
    simp_rw [ih, Finset.mul_sum]
    have hdisj : (Finset.range (rem / j + 1) : Set ℕ).PairwiseDisjoint fun m ↦
        (tailTuples (j + 1) d (rem - m * j)).image fun y k ↦ if k = j then m else y k := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      obtain ⟨y₁, _, rfl⟩ := hx₁
      obtain ⟨y₂, _, h2⟩ := hx₂
      have hjv := congrFun h2 j
      simp only [↓reduceIte] at hjv
      exact hne hjv.symm
    have hIco : Finset.Ico j (j + (d + 1)) = insert j (Finset.Ico (j + 1) ((j + 1) + d)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) ((j + 1) + d) := by simp
    symm
    rw [tailTuples, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h ↦ by
      have hy₁0 := (mem_tailTuples_iff (by omega : 1 ≤ j + 1)).mp hy₁ |>.1 j (by simp)
      have hy₂0 := (mem_tailTuples_iff (by omega : 1 ≤ j + 1)).mp hy₂ |>.1 j (by simp)
      funext k; by_cases hkj : k = j
      · exact hkj ▸ hy₁0.trans hy₂0.symm
      · simpa [hkj] using congrFun h k)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hIco, Finset.prod_insert hnot, Finset.sum_insert hnot]
    simp only [↓reduceIte, Finset.Ico_self, Finset.sum_empty, Nat.sub_zero]
    have hprod :
        ∏ k ∈ Finset.Ico (j + 1) ((j + 1) + d),
          singleGroupWeight
            (rem - ∑ l ∈ Finset.Ico j k, l * (if l = j then m else y l))
            (if k = j then m else y k) k =
        ∏ k ∈ Finset.Ico (j + 1) ((j + 1) + d),
          singleGroupWeight
            ((rem - m * j) - ∑ l ∈ Finset.Ico (j + 1) k, l * y l) (y k) k := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hjk : j < k := (Finset.mem_Ico.mp hk).1
      have hIk : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotk : j ∉ Finset.Ico (j + 1) k := by simp
      have hsuml : ∑ l ∈ Finset.Ico j k, l * (if l = j then m else y l) =
          j * m + ∑ l ∈ Finset.Ico (j + 1) k, l * y l := by
        rw [hIk, Finset.sum_insert hnotk]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := by simp only [Finset.mem_Ico] at hl; omega
        simp [hlj]
      simp only [show k ≠ j by omega, ↓reduceIte]
      rw [hsuml, Nat.sub_add_eq, mul_comm j m]
    have hred :
        ∑ k ∈ Finset.Ico (j + 1) ((j + 1) + d),
          (k - 1) * (if k = j then m else y k) =
        ∑ k ∈ Finset.Ico (j + 1) ((j + 1) + d), (k - 1) * y k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j := by simp only [Finset.mem_Ico] at hk; omega
        simp [hkj]
    rw [hprod, hred, ← add_assoc, mul_assoc]

private lemma simSumLoop_eq_sum_valid (r n : ℕ) (g : ℕ → ℕ) :
    simSumLoop g (r - 1) 2 n 0 =
      ∑ x ∈ validSimEventTuples r n,
        simMultinomialWeight r n x * g (∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) := by
  by_cases hr : 2 ≤ r
  · have hIco : Finset.Ico 2 (2 + (r - 1)) = Finset.Icc 2 r := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [simSumLoop_eq_sum_tailTuples _ (r - 1) 2 n 0 (by omega)]
    simp_rw [zero_add, hIco]
    have hfilt : (tailTuples 2 (r - 1) n).filter
        (fun y ↦ 0 < ∑ k ∈ Finset.Icc 2 r, (k - 1) * y k) = validSimEventTuples r n := by
      ext y
      simp only [Finset.mem_filter, mem_tailTuples_iff (by omega : 1 ≤ 2), hIco,
        mem_validSimEventTuples_iff]
      refine ⟨fun ⟨⟨hsupp, hle⟩, hpos⟩ ↦ ⟨hsupp, ?_, hle⟩,
        fun ⟨hsupp, h2, hle⟩ ↦ ⟨⟨hsupp, hle⟩, ?_⟩⟩
      · by_contra hlt
        have hzero : ∑ k ∈ Finset.Icc 2 r, (k - 1) * y k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hk2 := (Finset.mem_Icc.mp hk).1
          have hk_le := Finset.single_le_sum (f := fun j ↦ j * y j) (fun _ _ ↦ Nat.zero_le _) hk
          have hy_le : 2 * y k ≤ k * y k := Nat.mul_le_mul_right (y k) hk2
          have hy0 : y k = 0 := by omega
          simp [hy0]
        omega
      · exact (sub_sum_pred_mul_bounds (mem_validSimEventTuples_iff.mpr ⟨hsupp, h2, hle⟩)).2.1
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    split_ifs with hpos
    · have hmem : x ∈ validSimEventTuples r n := hfilt ▸ Finset.mem_filter.mpr ⟨hx, hpos⟩
      rw [simMultinomialWeight_eq_fallingChoose hmem, simFallingChoose_def]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [singleGroupWeight_eq]
    · simp
  · rw [show r - 1 = 0 by omega, validSimEventTuples_eq_empty_of_lt_two (by omega),
      Finset.sum_empty]
    simp [simSumLoop]

/-- Computable recursive evaluator for $S_r(n)$ using Proposition 10. -/
def totalSimRec (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => simSumLoopRec (n + 2) (fun k _ ↦ totalSimRec r k) (r - 1) 2 (n + 2) 0
termination_by n => n

/-- Base value of `totalSimRec` at `0`. -/
@[simp] theorem totalSimRec_zero (r : ℕ) : totalSimRec r 0 = 0 := by rw [totalSimRec]

/-- Base value of `totalSimRec` at `1`. -/
@[simp] theorem totalSimRec_one (r : ℕ) : totalSimRec r 1 = 1 := by rw [totalSimRec]

/-- Recurrence equation for `totalSimRec` when `2 ≤ n`. -/
theorem totalSimRec_of_ge_two {r n : ℕ} (hn : 2 ≤ n) :
    totalSimRec r n =
      ∑ x ∈ validSimEventTuples r n,
        simMultinomialWeight r n x *
          totalSimRec r (n - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [totalSimRec, simSumLoopRec_eq_simSumLoop]
  have heq : simSumLoop (fun red ↦ if _ : 0 < red then if _ : 0 < m + 2 then
      totalSimRec r (m + 2 - red) else 0 else 0) (r - 1) 2 (m + 2) 0 =
      simSumLoop (fun red ↦ totalSimRec r (m + 2 - red)) (r - 1) 2 (m + 2) 0 := by
    clear hn
    suffices ∀ d j rem red,
        simSumLoop (fun red ↦ if _ : 0 < red then if _ : 0 < m + 2 then
          totalSimRec r (m + 2 - red) else 0 else 0) d j rem red =
          simSumLoop (fun red ↦ totalSimRec r (m + 2 - red)) d j rem red from
      this (r - 1) 2 (m + 2) 0
    intro d
    induction d with
    | zero =>
      intro j rem red
      simp only [simSumLoop]
      split_ifs <;> first | rfl | omega
    | succ d ih =>
      intro j rem red
      simp only [simSumLoop, simSumRange_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ih]
  rw [heq, simSumLoop_eq_sum_valid]

/-- Equivalence between `totalSimHistories r n` and `totalSimRec r n`. -/
theorem totalSimHistories_eq_totalSimRec (r n : ℕ) :
    totalSimHistories r n = totalSimRec r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [totalSimHistories_rec (by omega), totalSimRec_of_ge_two (by omega)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ih _ (sub_sum_pred_mul_bounds hx).2.2.2]

private def checkSimCol (r : ℕ) : ℕ → List ℕ → Bool
  | 1, [v] => v == 1
  | n + 2, v :: prev =>
    (v == simSumLoop (fun red ↦ prev.getD (red - 1) 0) (r - 1) 2 (n + 2) 0) &&
      checkSimCol r (n + 1) prev
  | _, _ => false

private lemma checkSimCol_spec (r : ℕ) :
    ∀ (n : ℕ) (l : List ℕ), checkSimCol r n l = true →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → l.getD (n - k) 0 = totalSimHistories r k
  | 0, l, h => by cases l <;> simp [checkSimCol] at h
  | 1, l, h => by
    rcases l with _ | ⟨v, _ | _⟩
    · simp [checkSimCol] at h
    · simp only [checkSimCol, beq_iff_eq] at h; intro k hk1 hk2
      obtain rfl : k = 1 := (by omega); simp [h]
    · simp [checkSimCol] at h
  | m + 2, l, h => by
    rcases l with _ | ⟨v, prev⟩
    · simp [checkSimCol] at h
    · simp only [checkSimCol, Bool.and_eq_true, beq_iff_eq] at h
      have hprev := checkSimCol_spec r (m + 1) prev h.2
      intro k hk1 hk2; rcases Nat.eq_or_lt_of_le hk2 with rfl | hlt
      · simp only [Nat.sub_self, List.getD_cons_zero, h.1]
        rw [simSumLoop_eq_sum_valid, totalSimHistories_rec (by omega)]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbd := sub_sum_pred_mul_bounds hx
        have heq : (m + 1) - (m + 2 - ∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) =
            (∑ j ∈ Finset.Icc 2 r, (j - 1) * x j) - 1 := by omega
        rw [← heq, hprev _ hbd.2.2.1 (by omega)]
      · rw [show m + 2 - k = (m + 1 - k) + 1 by omega, List.getD_cons_succ]
        exact hprev k hk1 (by omega)

private lemma table2_of_check {r v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ}
    (h : checkSimCol r 10 [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1] = true) :
    totalSimHistories r 1 = v1 ∧ totalSimHistories r 2 = v2 ∧
      totalSimHistories r 3 = v3 ∧ totalSimHistories r 4 = v4 ∧
      totalSimHistories r 5 = v5 ∧ totalSimHistories r 6 = v6 ∧
      totalSimHistories r 7 = v7 ∧ totalSimHistories r 8 = v8 ∧
      totalSimHistories r 9 = v9 ∧ totalSimHistories r 10 = v10 :=
  have hs := checkSimCol_spec r 10 _ h
  ⟨(hs 1 (by omega) (by omega)).symm, (hs 2 (by omega) (by omega)).symm,
    (hs 3 (by omega) (by omega)).symm, (hs 4 (by omega) (by omega)).symm,
    (hs 5 (by omega) (by omega)).symm, (hs 6 (by omega) (by omega)).symm,
    (hs 7 (by omega) (by omega)).symm, (hs 8 (by omega) (by omega)).symm,
    (hs 9 (by omega) (by omega)).symm, (hs 10 (by omega) (by omega)).symm⟩

/-- Table 2, column $r = 2$ (OEIS A317059) for $1 \le n \le 10$. -/
theorem totalSimHistories_table2_r2 :
    totalSimHistories 2 1 = 1 ∧ totalSimHistories 2 2 = 1 ∧
      totalSimHistories 2 3 = 3 ∧ totalSimHistories 2 4 = 21 ∧
      totalSimHistories 2 5 = 255 ∧ totalSimHistories 2 6 = 4815 ∧
      totalSimHistories 2 7 = 130095 ∧ totalSimHistories 2 8 = 4763115 ∧
      totalSimHistories 2 9 = 226955925 ∧ totalSimHistories 2 10 = 13646570175 :=
  table2_of_check (by decide)

/-- Table 2, column $r = 3$ for $1 \le n \le 10$. -/
theorem totalSimHistories_table2_r3 :
    totalSimHistories 3 1 = 1 ∧ totalSimHistories 3 2 = 1 ∧
      totalSimHistories 3 3 = 4 ∧ totalSimHistories 3 4 = 31 ∧
      totalSimHistories 3 5 = 420 ∧ totalSimHistories 3 6 = 8625 ∧
      totalSimHistories 3 7 = 250390 ∧ totalSimHistories 3 8 = 9755865 ∧
      totalSimHistories 3 9 = 491081920 ∧ totalSimHistories 3 10 = 31014100075 :=
  table2_of_check (by decide)

/-- Table 2, column $r = 4$ for $1 \le n \le 10$. -/
theorem totalSimHistories_table2_r4 :
    totalSimHistories 4 1 = 1 ∧ totalSimHistories 4 2 = 1 ∧
      totalSimHistories 4 3 = 4 ∧ totalSimHistories 4 4 = 32 ∧
      totalSimHistories 4 5 = 435 ∧ totalSimHistories 4 6 = 8990 ∧
      totalSimHistories 4 7 = 262045 ∧ totalSimHistories 4 8 = 10241105 ∧
      totalSimHistories 4 9 = 516730165 ∧ totalSimHistories 4 10 = 32695631150 :=
  table2_of_check (by decide)

/-- Table 2, column $r = 5$ for $1 \le n \le 10$. -/
theorem totalSimHistories_table2_r5 :
    totalSimHistories 5 1 = 1 ∧ totalSimHistories 5 2 = 1 ∧
      totalSimHistories 5 3 = 4 ∧ totalSimHistories 5 4 = 32 ∧
      totalSimHistories 5 5 = 436 ∧ totalSimHistories 5 6 = 9011 ∧
      totalSimHistories 5 7 = 262731 ∧ totalSimHistories 5 8 = 10269469 ∧
      totalSimHistories 5 9 = 518213374 ∧ totalSimHistories 5 10 = 32791782443 :=
  table2_of_check (by decide)

/-- Table 2, column $r = 6$ for $1 \le n \le 10$. -/
theorem totalSimHistories_table2_r6 :
    totalSimHistories 6 1 = 1 ∧ totalSimHistories 6 2 = 1 ∧
      totalSimHistories 6 3 = 4 ∧ totalSimHistories 6 4 = 32 ∧
      totalSimHistories 6 5 = 436 ∧ totalSimHistories 6 6 = 9012 ∧
      totalSimHistories 6 7 = 262759 ∧ totalSimHistories 6 8 = 10270659 ∧
      totalSimHistories 6 9 = 518275576 ∧ totalSimHistories 6 10 = 32795799470 :=
  table2_of_check (by decide)

end Papers.arxiv_2511_16799
