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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2511_16799.TotalNonSimContraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-!
# Total Number of Non-Simultaneous Labeled Histories ($A_r(n)$)

This module formalizes Section 3.1.1 of Dickey and Rosenberg (`arXiv:2511.16799v1`), establishing
Proposition 1 for the total number $A_r(n)$ of non-simultaneous
labeled histories across all at-most-$r$-furcating leaf-labeled topologies on $n$ leaves, its
bifurcating specialization ($r = 2$) with product and factorial closed forms, a computable
recursive implementation `totalNonSimRec`, and verification of every entry of Table 1
(`\label{tab:r_nonsim}`, $1 \le n \le 10$, $2 \le r \le 6$).

## Main declarations

- `totalNonSimHistories_zero`, `totalNonSimHistories_of_lt_two`, `totalNonSimHistories_eq_of_ge`:
  boundary cases $A_r(0) = 0$, $A_r(n) = 0$ for $r < 2 \le n$, and diagonal stabilization
  $A_r(n) = A_n(n)$ for $n \le r$.
- `PropOneRHS`, `totalNonSimBijection`, `totalNonSimHistories_recurrence_of_ge_two`,
  `totalNonSimHistories_eq_sum_Icc`, `totalNonSimHistories_prop_one`: Proposition 1 coalescence
  bijection and recurrence $A_r(n) = \sum_{i=2}^{\min(n,r)} \binom{n}{i} A_r(n + 1 - i)$ for
  $2 \le n$.
- `totalNonSimHistories_two_recurrence`, `totalNonSimHistories_two_eq_prod`,
  `two_pow_mul_totalNonSimHistories_two`: strict bifurcation ($r = 2$) recurrence, product
  $\prod_{k=2}^n \binom{k}{2}$, and closed form $2^{n-1} A_2(n) = n!(n-1)!$.
- `totalNonSimRec`, `totalNonSimHistories_eq_totalNonSimRec`, `totalNonSimHistories_table1_*`:
  computable recursion matching `totalNonSimHistories` and all 50 entries of Table 1.

## Source correspondence

Corresponds to Section 3.1.1 of Emily H. Dickey and Noah A. Rosenberg, *Labeled histories and
maximally probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`,
`mainForArxiv.tex`, lines 118–156), including Proposition 1, the
$r = 2$ specialization (line 132), and Table 1 (`\label{tab:r_nonsim}`, lines 135–155). All
results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti PhylogeneticTree

/-! ### 1. Boundary Cases and Stabilization -/

/-- On `0` leaves there are no labeled topologies, so $A_r(0) = 0$. -/
@[simp, grind =]
theorem totalNonSimHistories_zero (r : ℕ) : totalNonSimHistories r 0 = 0 := by
  rw [totalNonSimHistories_def]
  have : IsEmpty (AtMostRFurcatingTopology r 0) := ⟨fun T ↦ IsEmpty.false T.1⟩; simp

/-- When $r < 2$ and $n \ge 2$, no tree on $n$ leaves is at-most-$r$-furcating, so
$A_r(n) = 0$. -/
theorem totalNonSimHistories_of_lt_two {r n : ℕ} (hr : r < 2) (hn : 2 ≤ n) :
    totalNonSimHistories r n = 0 := by
  rw [totalNonSimHistories_def]
  have : IsEmpty (AtMostRFurcatingTopology r n) := ⟨fun T ↦ by
    have hnum := numLeaves_forgetLabels_leafLabeledTopology T.1
    cases hfg : T.1.1.forgetLabels with
    | leaf => rw [hfg, ReducedPlanarTree.numLeaves_leaf] at hnum; omega
    | node _ _ => have := T.2; rw [hfg, isAtMostRFurcating_node] at this; omega⟩
  simp

/-- Stabilization above the leaf count: for $r \ge n$, $A_r(n) = A_n(n)$. -/
theorem totalNonSimHistories_eq_of_ge {r n : ℕ} (hrn : n ≤ r) :
    totalNonSimHistories r n = totalNonSimHistories n n :=
  totalNonSimHistories_eq_diag hrn


/-! ### 2. Coalescence Bijection and Proposition 1 -/

private abbrev topoTree {r n : ℕ} (T : AtMostRFurcatingTopology r n) : LabeledTree (Fin n) := T.1.1

private abbrev topoForget {r n : ℕ} (T : AtMostRFurcatingTopology r n) : ReducedPlanarTree :=
  (topoTree T).forgetLabels

private lemma topoExt {r n : ℕ} {T₁ T₂ : AtMostRFurcatingTopology r n}
    (h : topoTree T₁ = topoTree T₂) : T₁ = T₂ :=
  Subtype.ext (Subtype.ext h)

private lemma labeledHistoryCongr_eq_of_defeq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (f : LabeledHistory t₁) (g : LabeledHistory t₂) (heq : HEq f g) :
    labeledHistoryCongr h f = g := by subst h; cases heq; rw [labeledHistoryCongr_self]

private lemma internalNodeCongr_eq_of_defeq {t₁ t₂ : ReducedPlanarTree} (h : t₁ = t₂)
    (u : InternalNode t₁) (v : InternalNode t₂) (huv : HEq u v) :
    internalNodeCongr h u = v := by subst h; cases huv; rw [internalNodeCongr_self]

private lemma list_nodup_map_on {α β : Type*} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => .nil
  | a :: _, h, hinj => by
    rw [List.nodup_cons] at h; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, list_nodup_map_on h.2 fun x hx y hy ↦
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact h.1 (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba ▸ hb)

private lemma numInternal_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (T : LeafLabeledTopology n) :
    0 < T.1.forgetLabels.numInternal := by
  have hnum := numLeaves_forgetLabels_leafLabeledTopology T
  cases hfg : T.1.forgetLabels with
  | leaf => rw [hfg, ReducedPlanarTree.numLeaves_leaf] at hnum; omega
  | node _ _ => rw [ReducedPlanarTree.numInternal_node]; omega

private lemma isAncestor_minimal_of_eq_zero {t : ReducedPlanarTree} (f : LabeledHistory t)
    {v₀ : InternalNode t} (hv₀ : (f.toEquiv v₀).1 = 0) : ∀ u, IsAncestor u v₀ → u = v₀ :=
  fun u huv ↦ by_contra fun hne ↦ by
    have hlt := f.strictMono_ancestor u v₀ huv hne; rw [Fin.lt_def, hv₀] at hlt; omega

private lemma sigma_topology_ext {r m : ℕ} {T₁ T₂ : AtMostRFurcatingTopology r m}
    (hT : T₁ = T₂) {f₁ : LabeledHistory (topoForget T₁)} {f₂ : LabeledHistory (topoForget T₂)}
    (hf : labeledHistoryCongr (congrArg topoForget hT) f₁ = f₂) :
    (⟨T₁, f₁⟩ : Σ T : AtMostRFurcatingTopology r m, LabeledHistory (topoForget T)) =
      ⟨T₂, f₂⟩ := by
  subst hT; rw [labeledHistoryCongr_self] at hf; subst hf; rfl

/-- Fiber target type in the Proposition 1 bijection for $A_r(n)$: coalescence sizes
`i ∈ Finset.Icc 2 (min n r)`, `i`-subsets `S : Finset (Fin n)`, contracted topologies `T'` on
`n + 1 - i` leaves, and labeled histories on `T'`. -/
abbrev PropOneRHS (r n : ℕ) : Type :=
  Σ (i : Finset.Icc 2 (min n r)) (_S : {S : Finset (Fin n) // S.card = i.1})
    (T' : AtMostRFurcatingTopology r (n + 1 - i.1)), LabeledHistory T'.1.1.forgetLabels

private lemma graftEmbed_isCanon {r n i : ℕ} {S : Finset (Fin n)} (hi : 2 ≤ i) (hSi : S.card = i)
    (T' : AtMostRFurcatingTopology r (n + 1 - i)) :
    ((topoTree T').map (embedRemain S hi hSi)).IsCanon :=
  LabeledTree.isCanon_map_of_strictMonoOn T'.1.2.1
    fun _ _ _ _ h ↦ embedRemain_strictMono S hi hSi h

private lemma graftEmbed_nodup {r n i : ℕ} {S : Finset (Fin n)} (hi : 2 ≤ i) (hSi : S.card = i)
    (T' : AtMostRFurcatingTopology r (n + 1 - i)) :
    ((topoTree T').map (embedRemain S hi hSi)).leafLabels.Nodup := by
  rw [LabeledTree.leafLabels_map]
  exact (T'.1.2.2.symm.nodup (List.nodup_finRange _)).map
    (embedRemain_strictMono S hi hSi).injective

private lemma graftEmbed_set {r n i : ℕ} {S : Finset (Fin n)} (hi : 2 ≤ i) (hSi : S.card = i)
    (T' : AtMostRFurcatingTopology r (n + 1 - i)) :
    ((topoTree T').map (embedRemain S hi hSi)).leafLabels.toFinset =
      remainSet S (Finset.card_pos.mp (by omega)) := by
  ext x; rw [List.mem_toFinset, LabeledTree.leafLabels_map,
    (T'.1.2.2.map (embedRemain S hi hSi)).mem_iff, mem_list_finRange_map_embedRemain_iff]

private def contractProjTopology {r n : ℕ} (T : AtMostRFurcatingTopology r n)
    {v₀ : InternalNode (topoForget T)} (res : ContractionResult n r (topoTree T) v₀) :
    AtMostRFurcatingTopology r (n + 1 - res.S.card) :=
  have hSne : res.S.Nonempty := Finset.card_pos.mp (by have := res.hS2; omega)
  have hTset : (topoTree T).leafLabels.toFinset = Finset.univ := by
    ext x; simp [T.1.2.2.mem_iff, topoTree]
  have hresSet : res.t'.leafLabels.toFinset = remainSet res.S hSne := by
    ext x; simp [res.ht'Set, hTset, mem_remainSet_iff]
  ⟨⟨res.t'.map (projRemain res.S res.hS2 rfl),
    LabeledTree.isCanon_map_of_strictMonoOn res.ht'Can fun _ hx _ hy hxy ↦
      projRemain_strictMonoOn res.S res.hS2 rfl (hresSet ▸ List.mem_toFinset.mpr hx)
        (hresSet ▸ List.mem_toFinset.mpr hy) hxy, by
      have hnodup : (res.t'.map (projRemain res.S res.hS2 rfl)).leafLabels.Nodup := by
        rw [LabeledTree.leafLabels_map]
        refine list_nodup_map_on res.ht'Nodup fun x hx y hy heq ↦ ?_
        have hx' : x ∈ remainSet res.S hSne := hresSet ▸ List.mem_toFinset.mpr hx
        have hy' : y ∈ remainSet res.S hSne := hresSet ▸ List.mem_toFinset.mpr hy
        have h := congrArg (embedRemain res.S res.hS2 rfl) heq
        rwa [embedRemain_projRemain res.S res.hS2 rfl hx',
          embedRemain_projRemain res.S res.hS2 rfl hy'] at h
      refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange _)).mpr fun y ↦ ?_
      rw [LabeledTree.leafLabels_map, List.mem_map]
      simp only [List.mem_finRange, iff_true]
      exact ⟨embedRemain res.S res.hS2 rfl y,
        List.mem_toFinset.mp (hresSet.symm ▸ embedRemain_mem res.S res.hS2 rfl y),
        projRemain_embedRemain _ _ _ y⟩⟩,
    by rw [LabeledTree.forgetLabels_map]; exact res.ht'R⟩

private lemma contractProjTopology_tree {r n : ℕ} (T : AtMostRFurcatingTopology r n)
    {v₀ : InternalNode (topoForget T)} (res : ContractionResult n r (topoTree T) v₀) :
    topoTree (contractProjTopology T res) = res.t'.map (projRemain res.S res.hS2 rfl) := rfl

private lemma contractProjTopology_forget {r n : ℕ} (T : AtMostRFurcatingTopology r n)
    {v₀ : InternalNode (topoForget T)} (res : ContractionResult n r (topoTree T) v₀) :
    res.t'.forgetLabels = topoForget (contractProjTopology T res) := by
  rw [topoForget, contractProjTopology_tree, LabeledTree.forgetLabels_map]

private def graftTopology {r n i : ℕ} (hi : 2 ≤ i) (hir : i ≤ r)
    (S : {S : Finset (Fin n) // S.card = i}) (T' : AtMostRFurcatingTopology r (n + 1 - i)) :
    AtMostRFurcatingTopology r n :=
  let hSne : S.1.Nonempty := Finset.card_pos.mp (by omega); let m₀ := S.1.min' hSne
  have hm₀ : m₀ ∈ ((topoTree T').map (embedRemain S.1 hi S.2)).leafLabels :=
    List.mem_toFinset.mp ((graftEmbed_set hi S.2 T').symm ▸ mem_remainSet_min' S.1 hSne)
  ⟨⟨((topoTree T').map (embedRemain S.1 hi S.2)).expandLeaves (graftS S.1 m₀),
    isCanon_expandLeaves_graftS S.1 (by omega) (graftEmbed_isCanon hi S.2 T'),
    leafLabels_expandLeaves_graftS_perm S.1 (by omega)
      (graftEmbed_nodup hi S.2 T') (graftEmbed_set hi S.2 T')⟩,
    (isAtMostRFurcating_expandLeaves_graftS S.1 (by omega) m₀
      (graftEmbed_isCanon hi S.2 T') hm₀).mpr
      ⟨by rw [LabeledTree.forgetLabels_map]; exact T'.2, by omega⟩⟩

private lemma graftTopology_tree {r n i : ℕ} (hi : 2 ≤ i) (hir : i ≤ r)
    (S : {S : Finset (Fin n) // S.card = i}) (T' : AtMostRFurcatingTopology r (n + 1 - i)) :
    topoTree (graftTopology hi hir S T') =
      ((topoTree T').map (embedRemain S.1 hi S.2)).expandLeaves
        (graftS S.1 (S.1.min' (Finset.card_pos.mp (by omega)))) := rfl

private noncomputable def minimalRes {r n : ℕ} (hn : 2 ≤ n)
    (T : AtMostRFurcatingTopology r n) (f : LabeledHistory (topoForget T)) :=
  contractMinimalNode n r (topoTree T) T.1.2.1 (T.1.2.2.symm.nodup (List.nodup_finRange n)) T.2
    (f.toEquiv.symm ⟨0, numInternal_pos_of_two_le hn T.1⟩)
    (isAncestor_minimal_of_eq_zero f (congrArg Fin.val (f.toEquiv.apply_symm_apply _)))

private noncomputable def totalNonSimToFunOfRes {r n : ℕ} (T : AtMostRFurcatingTopology r n)
    (f : LabeledHistory (topoForget T)) {v₀ : InternalNode (topoForget T)}
    (hv₀ : (f.toEquiv v₀).1 = 0) (res : ContractionResult n r (topoTree T) v₀) : PropOneRHS r n :=
  let hSne : res.S.Nonempty := Finset.card_pos.mp (by have := res.hS2; omega)
  let hSn : res.S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ res.S
  let m₀ := res.S.min' hSne
  let hm₀ : m₀ ∈ res.t'.leafLabels :=
    List.mem_toFinset.mp (res.ht'Set ▸ Finset.mem_insert_self _ _)
  let hf0 : ((labeledHistoryCongr (congrArg LabeledTree.forgetLabels res.htEq).symm f).toEquiv
      (graftEquiv res.S res.hS2 m₀ res.ht'Can hm₀ res.ht'Nodup none)).1 = 0 := by
    rw [labeledHistoryCongr_toEquiv_val, res.hvEq]; exact hv₀
  ⟨⟨res.S.card, Finset.mem_Icc.mpr ⟨res.hS2, le_min hSn res.hSr⟩⟩, ⟨res.S, rfl⟩,
    contractProjTopology T res, labeledHistoryCongr (contractProjTopology_forget T res)
      ((graftHistEquiv res.S res.hS2 m₀ res.ht'Can hm₀ res.ht'Nodup).symm
        ⟨labeledHistoryCongr _ f, hf0⟩)⟩

private noncomputable def totalNonSimToFun {r n : ℕ} (hn : 2 ≤ n)
    (p : (T : AtMostRFurcatingTopology r n) × LabeledHistory (topoForget T)) : PropOneRHS r n :=
  totalNonSimToFunOfRes p.1 p.2 (congrArg Fin.val (p.2.toEquiv.apply_symm_apply _))
    (minimalRes hn p.1 p.2)

private noncomputable def totalNonSimInvFun {r n : ℕ} (q : PropOneRHS r n) :
    (T : AtMostRFurcatingTopology r n) × LabeledHistory (topoForget T) :=
  let ⟨i, S, T', f'⟩ := q
  have hi : 2 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  have hi_le : i.1 ≤ min n r := (Finset.mem_Icc.mp i.2).2
  have hSne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  have hm₀ : S.1.min' hSne ∈ ((topoTree T').map (embedRemain S.1 hi S.2)).leafLabels :=
    List.mem_toFinset.mp ((graftEmbed_set hi S.2 T').symm ▸ mem_remainSet_min' S.1 hSne)
  ⟨graftTopology hi (hi_le.trans (min_le_right n r)) S T',
    (graftHistEquiv S.1 (by omega) (S.1.min' hSne) (graftEmbed_isCanon hi S.2 T') hm₀
      (graftEmbed_nodup hi S.2 T')
      (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')).1⟩

private lemma roundtrip_left_aux {n : ℕ} (S : Finset (Fin n)) (hS₁ hS₂ : 2 ≤ S.card)
    (m₀ : Fin n) {t' t'_emb t : LabeledTree (Fin n)} (ht' : t'_emb = t')
    (ht : t'_emb.expandLeaves (graftS S m₀) = t) {hc₁ : t'.IsCanon} {hm₁ : m₀ ∈ t'.leafLabels}
    {hn₁ : t'.leafLabels.Nodup} {hc₂ : t'_emb.IsCanon} {hm₂ : m₀ ∈ t'_emb.leafLabels}
    {hn₂ : t'_emb.leafLabels.Nodup} {hfg₁ : t'.forgetLabels = t'_emb.forgetLabels}
    {hfg₂ : (t'.expandLeaves (graftS S m₀)).forgetLabels = t.forgetLabels}
    {hfg₃ : (t'_emb.expandLeaves (graftS S m₀)).forgetLabels = t.forgetLabels}
    (f : LabeledHistory t.forgetLabels) {hf0 : ((labeledHistoryCongr hfg₂.symm f).toEquiv
      (graftEquiv S hS₁ m₀ hc₁ hm₁ hn₁ none)).1 = 0} :
    labeledHistoryCongr hfg₃ (graftHistEquiv S hS₂ m₀ hc₂ hm₂ hn₂
      (labeledHistoryCongr hfg₁ ((graftHistEquiv S hS₁ m₀ hc₁ hm₁ hn₁).symm
        ⟨labeledHistoryCongr hfg₂.symm f, hf0⟩))).1 = f := by
  subst ht' ht; simp only [labeledHistoryCongr_self, Equiv.apply_symm_apply]

private lemma totalNonSim_left_inv_of_res {r n : ℕ} (T : AtMostRFurcatingTopology r n)
    (f : LabeledHistory (topoForget T)) {v₀ : InternalNode (topoForget T)}
    (hv₀ : (f.toEquiv v₀).1 = 0) (res : ContractionResult n r (topoTree T) v₀) :
    totalNonSimInvFun (totalNonSimToFunOfRes T f hv₀ res) = ⟨T, f⟩ := by
  dsimp only [totalNonSimToFunOfRes, totalNonSimInvFun]
  have hSne : res.S.Nonempty := Finset.card_pos.mp (by have := res.hS2; omega)
  have hTset : (topoTree T).leafLabels.toFinset = Finset.univ := by
    ext x; simp [T.1.2.2.mem_iff, topoTree]
  have hresSet : res.t'.leafLabels.toFinset = remainSet res.S hSne := by
    ext x; simp [res.ht'Set, hTset, mem_remainSet_iff]
  have ht'_eq :
      (topoTree (contractProjTopology T res)).map (embedRemain res.S res.hS2 rfl) = res.t' := by
    rw [contractProjTopology_tree, LabeledTree.map_map]
    exact labeledTree_map_eq_self_of_forall fun x hx ↦
      embedRemain_projRemain res.S res.hS2 rfl (hresSet ▸ List.mem_toFinset.mpr hx)
  have ht_eq : topoTree (graftTopology res.hS2
      ((Finset.mem_Icc.mp (Finset.mem_Icc.mpr ⟨res.hS2, le_min
        (by simpa [Fintype.card_fin] using Finset.card_le_univ res.S) res.hSr⟩)).2.trans
        (min_le_right n r)) ⟨res.S, rfl⟩ (contractProjTopology T res)) = topoTree T := by
    rw [graftTopology_tree, ht'_eq, res.htEq]
  refine sigma_topology_ext (topoExt ht_eq) ?_
  dsimp only [graftTopology]; rw [labeledHistoryCongr_trans]
  exact roundtrip_left_aux res.S res.hS2 _ (res.S.min' hSne) ht'_eq
    (by rw [ht'_eq, res.htEq]) (hfg₂ := congrArg LabeledTree.forgetLabels res.htEq) f

private lemma totalNonSim_left_inv {r n : ℕ} (hn : 2 ≤ n)
    (p : (T : AtMostRFurcatingTopology r n) × LabeledHistory (topoForget T)) :
    totalNonSimInvFun (totalNonSimToFun hn p) = p :=
  totalNonSim_left_inv_of_res p.1 p.2 _ (minimalRes hn p.1 p.2)

private lemma totalNonSim_right_inv_aux {r n : ℕ} {i₁ i : Finset.Icc 2 (min n r)} (hi_eq : i₁ = i)
    {S₁ : {S : Finset (Fin n) // S.card = i₁.1}} {S : {S : Finset (Fin n) // S.card = i.1}}
    (hS_eq : S₁.1 = S.1) {T' : AtMostRFurcatingTopology r (n + 1 - i.1)}
    (f' : LabeledHistory (topoForget T')) (hi₁ : 2 ≤ i₁.1) (hi : 2 ≤ i.1) (hir : i.1 ≤ r)
    {t'_res : LabeledTree (Fin n)} (ht'_eq : t'_res = (topoTree T').map (embedRemain S.1 hi S.2))
    {hc₁ : t'_res.IsCanon} {hm₁ : S₁.1.min' (Finset.card_pos.mp (by omega)) ∈ t'_res.leafLabels}
    {hn₁ : t'_res.leafLabels.Nodup} {hc₂ : ((topoTree T').map (embedRemain S.1 hi S.2)).IsCanon}
    {hm₂ : S.1.min' (Finset.card_pos.mp (by omega)) ∈
      ((topoTree T').map (embedRemain S.1 hi S.2)).leafLabels}
    {hn₂ : ((topoTree T').map (embedRemain S.1 hi S.2)).leafLabels.Nodup}
    {ht_eq : (t'_res.expandLeaves
        (graftS S₁.1 (S₁.1.min' (Finset.card_pos.mp (by omega))))).forgetLabels =
      topoForget (graftTopology hi hir S T')}
    {T'₁ : AtMostRFurcatingTopology r (n + 1 - i₁.1)}
    (hT'₁ : topoTree T'₁ = t'_res.map (projRemain S₁.1 (S₁.2.symm ▸ hi₁) S₁.2))
    {hfg_out : t'_res.forgetLabels = topoForget T'₁}
    {hf0 : ((labeledHistoryCongr ht_eq.symm
      (graftHistEquiv S.1 (S.2.symm ▸ hi) _ hc₂ hm₂ hn₂
        (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')).1).toEquiv
      (graftEquiv S₁.1 (S₁.2.symm ▸ hi₁) _ hc₁ hm₁ hn₁ none)).1 = 0} :
    (⟨i₁, S₁, T'₁, labeledHistoryCongr hfg_out
      ((graftHistEquiv S₁.1 (S₁.2.symm ▸ hi₁) _ hc₁ hm₁ hn₁).symm
        ⟨labeledHistoryCongr ht_eq.symm
          (graftHistEquiv S.1 (S.2.symm ▸ hi) _ hc₂ hm₂ hn₂
            (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')).1,
          hf0⟩)⟩ : PropOneRHS r n) = ⟨i, S, T', f'⟩ := by
  rcases hi_eq with rfl; rcases Subtype.ext hS_eq with rfl; rcases ht'_eq with rfl
  have htree : topoTree T'₁ = topoTree T' := by
    rw [hT'₁, LabeledTree.map_map]
    exact labeledTree_map_eq_self_of_forall fun y _ ↦
      projRemain_embedRemain S₁.1 (S₁.2.symm ▸ hi₁) S₁.2 y
  refine congrArg (fun p : Σ X : AtMostRFurcatingTopology r (n + 1 - i₁.1),
      LabeledHistory (topoForget X) ↦ (⟨i₁, S₁, p⟩ : PropOneRHS r n))
    (sigma_topology_ext (topoExt htree) ?_)
  rw [labeledHistoryCongr_trans]
  have hf_eq : (⟨labeledHistoryCongr ht_eq.symm
      (graftHistEquiv S₁.1 (S₁.2.symm ▸ hi) _ hc₂ hm₂ hn₂
        (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')).1, hf0⟩ :
      {f : LabeledHistory _ //
        (f.toEquiv (graftEquiv S₁.1 (S₁.2.symm ▸ hi₁) _ hc₁ hm₁ hn₁ none)).1 = 0}) =
      (graftHistEquiv S₁.1 (S₁.2.symm ▸ hi₁) _ hc₁ hm₁ hn₁
        (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')) :=
    Subtype.ext (labeledHistoryCongr_eq_of_defeq ht_eq.symm _ _ HEq.rfl)
  rw [hf_eq, Equiv.symm_apply_apply, labeledHistoryCongr_trans, labeledHistoryCongr_self]

private lemma totalNonSim_right_inv_of_res {r n : ℕ} (i : Finset.Icc 2 (min n r))
    (S : {S : Finset (Fin n) // S.card = i.1}) (T' : AtMostRFurcatingTopology r (n + 1 - i.1))
    (f' : LabeledHistory (topoForget T'))
    {v₀ : InternalNode (topoForget (graftTopology (Finset.mem_Icc.mp i.2).1
      ((Finset.mem_Icc.mp i.2).2.trans (min_le_right n r)) S T'))}
    (hv₀ : ((totalNonSimInvFun ⟨i, S, T', f'⟩).2.toEquiv v₀).1 = 0)
    (res : ContractionResult n r (topoTree (graftTopology (Finset.mem_Icc.mp i.2).1
      ((Finset.mem_Icc.mp i.2).2.trans (min_le_right n r)) S T')) v₀)
    (hS_eq : res.S = S.1)
    (ht'_eq : res.t' = (topoTree T').map (embedRemain S.1 (Finset.mem_Icc.mp i.2).1 S.2)) :
    totalNonSimToFunOfRes _ (totalNonSimInvFun ⟨i, S, T', f'⟩).2 hv₀ res = ⟨i, S, T', f'⟩ := by
  dsimp only [totalNonSimToFunOfRes, totalNonSimInvFun]
  have hi_eq : (⟨res.S.card, Finset.mem_Icc.mpr ⟨res.hS2,
      le_min (by simpa [Fintype.card_fin] using Finset.card_le_univ res.S) res.hSr⟩⟩ :
      Finset.Icc 2 (min n r)) = i := Subtype.ext (by dsimp only; rw [hS_eq, S.2])
  exact totalNonSim_right_inv_aux (S₁ := ⟨res.S, rfl⟩) (T'₁ := contractProjTopology _ res)
    (ht_eq := congrArg LabeledTree.forgetLabels res.htEq)
    hi_eq hS_eq f' res.hS2
    (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (min_le_right n r)) ht'_eq
    (contractProjTopology_tree _ res) (hfg_out := contractProjTopology_forget _ res)

private lemma totalNonSim_right_inv {r n : ℕ} (hn : 2 ≤ n) (q : PropOneRHS r n) :
    totalNonSimToFun hn (totalNonSimInvFun q) = q := by
  rcases q with ⟨i, S, T', f'⟩
  have hi := (Finset.mem_Icc.mp i.2).1; have hi_le := (Finset.mem_Icc.mp i.2).2
  have hSne : S.1.Nonempty := Finset.card_pos.mp (by omega); let m₀ := S.1.min' hSne
  let t'_emb := (topoTree T').map (embedRemain S.1 hi S.2)
  have hm₀ : m₀ ∈ t'_emb.leafLabels :=
    List.mem_toFinset.mp ((graftEmbed_set hi S.2 T').symm ▸ mem_remainSet_min' S.1 hSne)
  let e := graftEquiv S.1 (by omega) m₀ (graftEmbed_isCanon hi S.2 T') hm₀
    (graftEmbed_nodup hi S.2 T')
  let g := graftHistEquiv S.1 (by omega) m₀ (graftEmbed_isCanon hi S.2 T') hm₀
    (graftEmbed_nodup hi S.2 T')
    (labeledHistoryCongr (LabeledTree.forgetLabels_map _ (topoTree T')).symm f')
  let T := graftTopology hi (hi_le.trans (min_le_right n r)) S T'
  let v₀ := g.1.toEquiv.symm ⟨0, numInternal_pos_of_two_le hn T.1⟩
  have hv₀ := isAncestor_minimal_of_eq_zero g.1
    (congrArg Fin.val (g.1.toEquiv.apply_symm_apply ⟨0, numInternal_pos_of_two_le hn T.1⟩))
  have hv_eq : v₀ = e none := g.1.toEquiv.injective (Fin.ext (by
    dsimp only [v₀]; rw [Equiv.apply_symm_apply]; exact g.2.symm))
  have hcongr := contractMinimalNode_congr (rfl : topoTree T = t'_emb.expandLeaves (graftS S.1 m₀))
    T.1.2.1 (T.1.2.2.symm.nodup (List.nodup_finRange n)) T.2 T.1.2.1
    (T.1.2.2.symm.nodup (List.nodup_finRange n)) T.2 v₀ (e none)
    (internalNodeCongr_eq_of_defeq _ _ _ (heq_of_eq hv_eq)) hv₀
    (graftEquiv_no_proper_desc S.1 (by omega) m₀ _ hm₀ _)
  have hgraft := contractMinimalNode_eq_of_graft S.1 (by omega)
    (S.2.symm ▸ hi_le.trans (min_le_right n r))
    (graftEmbed_isCanon hi S.2 T') (graftEmbed_nodup hi S.2 T') hm₀ T.1.2.1
    (T.1.2.2.symm.nodup (List.nodup_finRange n)) T.2
    (graftEquiv_no_proper_desc S.1 (by omega) m₀ _ hm₀ _)
  exact totalNonSim_right_inv_of_res i S T' f' _ (minimalRes hn T g.1)
    (hcongr.1.trans hgraft.1) (hcongr.2.trans hgraft.2)

/-- Proposition 1 coalescence bijection establishing
$A_r(n) = \sum_{i=2}^{\min(n, r)} \binom{n}{i} A_r(n + 1 - i)$ for `2 ≤ r` and `2 ≤ n`. -/
noncomputable def totalNonSimBijection {r n : ℕ} (_hr : 2 ≤ r) (hn : 2 ≤ n) :
    ((T : AtMostRFurcatingTopology r n) × LabeledHistory T.1.1.forgetLabels) ≃
      PropOneRHS r n where
  toFun := totalNonSimToFun hn
  invFun := totalNonSimInvFun
  left_inv := totalNonSim_left_inv hn
  right_inv := totalNonSim_right_inv hn

private lemma card_propOneRHS_fiber (r n i : ℕ) :
    Fintype.card (Σ (_S : {S : Finset (Fin n) // S.card = i})
        (T' : AtMostRFurcatingTopology r (n + 1 - i)), LabeledHistory T'.1.1.forgetLabels) =
      Nat.choose n i * totalNonSimHistories r (n + 1 - i) := by
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = i} = Nat.choose n i := by
    have e : {S : Finset (Fin n) // S.card = i} ≃ Finset.univ.powersetCard i :=
      Equiv.subtypeEquivRight fun S ↦ by simp
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  simp_rw [Fintype.card_sigma, ← numLabeledHistories_def, ← totalNonSimHistories_def,
    Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]

/-- Proposition 1 for `2 ≤ r` and `2 ≤ n`:
$A_r(n) = \sum_{i=2}^{\min(n,r)} \binom{n}{i} A_r(n+1-i)$. -/
theorem totalNonSimHistories_recurrence_of_ge_two {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    totalNonSimHistories r n =
      ∑ i ∈ Finset.Icc 2 (min n r), Nat.choose n i * totalNonSimHistories r (n + 1 - i) := by
  rw [totalNonSimHistories_def]; simp_rw [numLabeledHistories_def]
  rw [← Fintype.card_sigma, Fintype.card_congr (totalNonSimBijection hr hn), Fintype.card_sigma]
  simp_rw [card_propOneRHS_fiber]
  exact Finset.sum_coe_sort (Finset.Icc 2 (min n r))
    fun i ↦ Nat.choose n i * totalNonSimHistories r (n + 1 - i)

/-- Proposition 1: for all $r \in \mathbb{N}$ and $n \ge 2$,
$A_r(n) = \sum_{i=2}^{\min(n, r)} \binom{n}{i} A_r(n + 1 - i)$. -/
theorem totalNonSimHistories_eq_sum_Icc {r n : ℕ} (hn : 2 ≤ n) :
    totalNonSimHistories r n =
      ∑ i ∈ Finset.Icc 2 (min n r), Nat.choose n i * totalNonSimHistories r (n + 1 - i) := by
  by_cases hr : 2 ≤ r
  · exact totalNonSimHistories_recurrence_of_ge_two hr hn
  · rw [totalNonSimHistories_of_lt_two (by omega) hn, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]

/-- Full statement of Proposition 1: $A_r(1) = 1$ and the
coalescence recurrence for $n \ge 2$. -/
theorem totalNonSimHistories_prop_one (r : ℕ) :
    totalNonSimHistories r 1 = 1 ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → totalNonSimHistories r n =
        ∑ i ∈ Finset.Icc 2 (min n r), Nat.choose n i * totalNonSimHistories r (n + 1 - i) :=
  ⟨totalNonSimHistories_one r, fun _ hn ↦ totalNonSimHistories_eq_sum_Icc hn⟩


/-! ### 3. Strict Bifurcation ($r = 2$) Closed Forms -/

/-- Strict bifurcation ($r = 2$) specialization:
$A_2(n) = \binom{n}{2} A_2(n - 1)$ for $n \ge 2$. -/
theorem totalNonSimHistories_two_recurrence {n : ℕ} (hn : 2 ≤ n) :
    totalNonSimHistories 2 n = Nat.choose n 2 * totalNonSimHistories 2 (n - 1) := by
  rw [totalNonSimHistories_eq_sum_Icc hn, show min n 2 = 2 by omega, Finset.Icc_self,
    Finset.sum_singleton, show n + 1 - 2 = n - 1 by omega]

/-- Product closed form for $r = 2$: $A_2(n) = \prod_{k=2}^n \binom{k}{2}$ for $n \ge 1$. -/
theorem totalNonSimHistories_two_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    totalNonSimHistories 2 n = ∏ k ∈ Finset.Ico 2 (n + 1), Nat.choose k 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp
    · rw [totalNonSimHistories_two_recurrence (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
        ih (by omega), show k + 1 + 1 + 1 = (k + 2) + 1 by omega,
        Finset.prod_Ico_succ_top (by omega : 2 ≤ k + 2), mul_comm]

/-- Classical bifurcating labeled-history identity:
$2^{n - 1} A_2(n) = n!(n - 1)!$ for $n \ge 1$. -/
theorem two_pow_mul_totalNonSimHistories_two {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) * totalNonSimHistories 2 n = n.factorial * (n - 1).factorial := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp
    · have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k + 2)
      rw [show k + 2 - 2 = k by omega, Nat.factorial_two, Nat.factorial_succ (k + 1),
        Nat.factorial_succ k] at hmul
      have hchoose : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
        refine Nat.mul_right_cancel (Nat.factorial_pos k) ?_
        calc (2 * Nat.choose (k + 2) 2) * k.factorial
            = Nat.choose (k + 2) 2 * (2 * k.factorial) := by
              rw [Nat.mul_comm 2 _, Nat.mul_assoc]
          _ = (k + 2) * (k + 1) * k.factorial := by
              rw [← Nat.mul_assoc, hmul, ← Nat.mul_assoc]
      have ih' := ih (by omega)
      rw [show k + 1 - 1 = k by omega] at ih'
      rw [show k + 1 + 1 - 1 = k + 1 by omega,
        totalNonSimHistories_two_recurrence (by omega : 2 ≤ k + 2),
        show k + 1 + 1 - 1 = k + 1 by omega, pow_succ']
      calc 2 * 2 ^ k * (Nat.choose (k + 2) 2 * totalNonSimHistories 2 (k + 1))
          = (2 * Nat.choose (k + 2) 2) * (2 ^ k * totalNonSimHistories 2 (k + 1)) := by ac_rfl
        _ = (k + 2) * (k + 1) * ((k + 1).factorial * k.factorial) := by rw [hchoose, ih']
        _ = (k + 2).factorial * (k + 1).factorial := by
          rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ac_rfl


/-! ### 4. Computable Recursion and Verification of Table 1 -/

/-- Computable recursive evaluator for $A_r(n)$ using Proposition 1. -/
def totalNonSimRec (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ i ∈ Finset.Icc 2 (min (n + 2) r),
      if _ : 2 ≤ i then Nat.choose (n + 2) i * totalNonSimRec r (n + 2 + 1 - i) else 0
termination_by n => n
decreasing_by omega

/-- Base value of `totalNonSimRec` at `0`. -/
@[simp] theorem totalNonSimRec_zero (r : ℕ) : totalNonSimRec r 0 = 0 := by rw [totalNonSimRec]

/-- Base value of `totalNonSimRec` at `1`. -/
@[simp] theorem totalNonSimRec_one (r : ℕ) : totalNonSimRec r 1 = 1 := by rw [totalNonSimRec]

/-- Recurrence equation for `totalNonSimRec` when `2 ≤ n`. -/
theorem totalNonSimRec_of_ge_two {r n : ℕ} (hn : 2 ≤ n) :
    totalNonSimRec r n =
      ∑ i ∈ Finset.Icc 2 (min n r), Nat.choose n i * totalNonSimRec r (n + 1 - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [totalNonSimRec]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).1]

/-- Equivalence between `totalNonSimHistories r n` and `totalNonSimRec r n`. -/
theorem totalNonSimHistories_eq_totalNonSimRec (r n : ℕ) :
    totalNonSimHistories r n = totalNonSimRec r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [totalNonSimHistories_eq_sum_Icc (by omega), totalNonSimRec_of_ge_two (by omega)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).1; rw [ih _ (by omega)]

private lemma list_sum_range'_eq_sum_Icc :
    ∀ (m : ℕ) (f : ℕ → ℕ), ((List.range' 2 (m - 1)).map f).sum = ∑ i ∈ Finset.Icc 2 m, f i
  | 0, _ => by simp | 1, _ => by simp
  | k + 2, f => by
    have ih := list_sum_range'_eq_sum_Icc (k + 1) f
    rw [show k + 1 - 1 = k by omega] at ih
    rw [show k + 2 - 1 = k + 1 by omega, List.range'_concat, one_mul, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ih, show 2 + k = k + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2)]

private def checkCol (r : ℕ) : ℕ → List ℕ → Bool
  | 1, [v] => v == 1
  | n + 2, v :: prev =>
    (v == ((List.range' 2 (min (n + 2) r - 1)).map fun i ↦
      Nat.choose (n + 2) i * prev.getD (i - 2) 0).sum) && checkCol r (n + 1) prev
  | _, _ => false

private lemma checkCol_spec (r : ℕ) :
    ∀ (n : ℕ) (l : List ℕ), checkCol r n l = true →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → l.getD (n - k) 0 = totalNonSimHistories r k
  | 0, l, h => by cases l <;> simp [checkCol] at h
  | 1, l, h => by
    rcases l with _ | ⟨v, _ | _⟩
    · simp [checkCol] at h
    · simp only [checkCol, beq_iff_eq] at h; intro k hk1 hk2
      obtain rfl : k = 1 := (by omega); simp [h]
    · simp [checkCol] at h
  | m + 2, l, h => by
    rcases l with _ | ⟨v, prev⟩
    · simp [checkCol] at h
    · simp only [checkCol, Bool.and_eq_true, beq_iff_eq] at h
      have hprev := checkCol_spec r (m + 1) prev h.2
      intro k hk1 hk2; rcases Nat.eq_or_lt_of_le hk2 with rfl | hlt
      · simp only [Nat.sub_self, List.getD_cons_zero, h.1]
        rw [totalNonSimHistories_eq_sum_Icc (by omega), ← list_sum_range'_eq_sum_Icc]
        congr 1; refine List.map_congr_left fun i hi ↦ ?_; rw [List.mem_range'] at hi
        rw [← show m + 1 - (m + 2 + 1 - i) = i - 2 by omega, hprev _ (by omega) (by omega)]
      · rw [show m + 2 - k = (m + 1 - k) + 1 by omega, List.getD_cons_succ]
        exact hprev k hk1 (by omega)

private lemma table1_of_check {r v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : ℕ}
    (h : checkCol r 10 [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1] = true) :
    totalNonSimHistories r 1 = v1 ∧ totalNonSimHistories r 2 = v2 ∧
      totalNonSimHistories r 3 = v3 ∧ totalNonSimHistories r 4 = v4 ∧
      totalNonSimHistories r 5 = v5 ∧ totalNonSimHistories r 6 = v6 ∧
      totalNonSimHistories r 7 = v7 ∧ totalNonSimHistories r 8 = v8 ∧
      totalNonSimHistories r 9 = v9 ∧ totalNonSimHistories r 10 = v10 :=
  have hs := checkCol_spec r 10 _ h
  ⟨(hs 1 (by omega) (by omega)).symm, (hs 2 (by omega) (by omega)).symm,
    (hs 3 (by omega) (by omega)).symm, (hs 4 (by omega) (by omega)).symm,
    (hs 5 (by omega) (by omega)).symm, (hs 6 (by omega) (by omega)).symm,
    (hs 7 (by omega) (by omega)).symm, (hs 8 (by omega) (by omega)).symm,
    (hs 9 (by omega) (by omega)).symm, (hs 10 (by omega) (by omega)).symm⟩

/-- Table 1, column $r = 2$ (OEIS A006472) for $1 \le n \le 10$. -/
theorem totalNonSimHistories_table1_r2 :
    totalNonSimHistories 2 1 = 1 ∧ totalNonSimHistories 2 2 = 1 ∧
      totalNonSimHistories 2 3 = 3 ∧ totalNonSimHistories 2 4 = 18 ∧
      totalNonSimHistories 2 5 = 180 ∧ totalNonSimHistories 2 6 = 2700 ∧
      totalNonSimHistories 2 7 = 56700 ∧ totalNonSimHistories 2 8 = 1587600 ∧
      totalNonSimHistories 2 9 = 57153600 ∧ totalNonSimHistories 2 10 = 2571912000 :=
  table1_of_check (by decide)

/-- Table 1, column $r = 3$ (OEIS A358072) for $1 \le n \le 10$. -/
theorem totalNonSimHistories_table1_r3 :
    totalNonSimHistories 3 1 = 1 ∧ totalNonSimHistories 3 2 = 1 ∧
      totalNonSimHistories 3 3 = 4 ∧ totalNonSimHistories 3 4 = 28 ∧
      totalNonSimHistories 3 5 = 320 ∧ totalNonSimHistories 3 6 = 5360 ∧
      totalNonSimHistories 3 7 = 123760 ∧ totalNonSimHistories 3 8 = 3765440 ∧
      totalNonSimHistories 3 9 = 145951680 ∧ totalNonSimHistories 3 10 = 7019678400 :=
  table1_of_check (by decide)

/-- Table 1, column $r = 4$ for $1 \le n \le 10$. -/
theorem totalNonSimHistories_table1_r4 :
    totalNonSimHistories 4 1 = 1 ∧ totalNonSimHistories 4 2 = 1 ∧
      totalNonSimHistories 4 3 = 4 ∧ totalNonSimHistories 4 4 = 29 ∧
      totalNonSimHistories 4 5 = 335 ∧ totalNonSimHistories 4 6 = 5665 ∧
      totalNonSimHistories 4 7 = 131705 ∧ totalNonSimHistories 4 8 = 4028430 ∧
      totalNonSimHistories 4 9 = 156800490 ∧ totalNonSimHistories 4 10 = 7567091700 :=
  table1_of_check (by decide)

/-- Table 1, column $r = 5$ for $1 \le n \le 10$. -/
theorem totalNonSimHistories_table1_r5 :
    totalNonSimHistories 5 1 = 1 ∧ totalNonSimHistories 5 2 = 1 ∧
      totalNonSimHistories 5 3 = 4 ∧ totalNonSimHistories 5 4 = 29 ∧
      totalNonSimHistories 5 5 = 336 ∧ totalNonSimHistories 5 6 = 5686 ∧
      totalNonSimHistories 5 7 = 132265 ∧ totalNonSimHistories 5 8 = 4046980 ∧
      totalNonSimHistories 5 9 = 157560312 ∧ totalNonSimHistories 5 10 = 7605060162 :=
  table1_of_check (by decide)

/-- Table 1, column $r = 6$ for $1 \le n \le 10$. -/
theorem totalNonSimHistories_table1_r6 :
    totalNonSimHistories 6 1 = 1 ∧ totalNonSimHistories 6 2 = 1 ∧
      totalNonSimHistories 6 3 = 4 ∧ totalNonSimHistories 6 4 = 29 ∧
      totalNonSimHistories 6 5 = 336 ∧ totalNonSimHistories 6 6 = 5687 ∧
      totalNonSimHistories 6 7 = 132293 ∧ totalNonSimHistories 6 8 = 4047932 ∧
      totalNonSimHistories 6 9 = 157599498 ∧ totalNonSimHistories 6 10 = 7607014464 :=
  table1_of_check (by decide)

end Papers.arxiv_2511_16799
