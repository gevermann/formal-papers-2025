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

public import Papers.arxiv_2511_16799.LabeledTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# At-Most-$r$-Furcating Labeled Topologies and Total History Counts

This module defines the left-to-right canonical leaf-labeling section `canonicalLabelingOfPlanar`
from `TauCeti.ReducedPlanarTree` to `LeafLabeledTopology n`, the finite type
`AtMostRFurcatingTopology r n` of canonical at-most-$r$-furcating leaf-labeled topologies on
`Fin n`, and the total non-simultaneous and tie-permitting labeled-history counts $A_r(n)$
(`totalNonSimHistories`) and $S_r(n)$ (`totalSimHistories`).

## Main declarations

- `labelPlanarNat`, `canonicalLabelingOfPlanar`, `canonicalAtMostRTopology`: canonical
  leaf-labeling sections satisfying `forgetLabels = id` on `ReducedPlanarTree`.
- `AtMostRFurcatingTopology`, `atMostRTopologyEquivDiag`: finite type of at-most-$r$-furcating
  labeled topologies on `Fin n` and its diagonal equivalence for $n \le r$.
- `totalNonSimHistories`, `totalSimHistories`: total labeled-history counts $A_r(n)$ and $S_r(n)$,
  with base values $A_r(1) = S_r(1) = 1$ and diagonal stabilization $A_r(n) = A_n(n)$,
  $S_r(n) = S_n(n)$ for $r \ge n$.

## Source correspondence

Corresponds to Section 2 and Sections 3.1.1 & 3.2.1 of Emily H. Dickey and Noah A. Rosenberg,
*Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 70–97, 123–155, 335–380). All results rely solely
on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Canonical Leaf-Labeling Section `canonicalLabelingOfPlanar` -/

/-- Left-to-right natural-number leaf labeling of a `ReducedPlanarTree` starting at `s`. -/
def labelPlanarNat (s : ℕ) : ReducedPlanarTree → LabeledTree ℕ
  | .leaf => .leaf s
  | .node k children =>
    .node (List.ofFn fun i : Fin (k + 2) ↦
      labelPlanarNat (s + ∑ j ∈ Finset.univ.filter (· < i), (children j).numLeaves) (children i))

private lemma ofFn_range'_flatten :
    ∀ (m : ℕ) (s : ℕ) (f : Fin m → ℕ),
      (List.ofFn fun i : Fin m ↦
        List.range' (s + ∑ j ∈ Finset.univ.filter (· < i), f j) (f i)).flatten =
        List.range' s (∑ j : Fin m, f j)
  | 0, s, f => by simp
  | m + 1, s, f => by
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ]
    have h0 : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < 0) = ∅ := by ext; simp
    rw [h0, Finset.sum_empty, add_zero]
    have htail : (List.ofFn fun i : Fin m ↦
        List.range' (s + ∑ j ∈ Finset.univ.filter (· < i.succ), f j) (f i.succ)) =
        (List.ofFn fun i : Fin m ↦
          List.range' ((s + f 0) + ∑ j ∈ Finset.univ.filter (· < i), f j.succ) (f i.succ)) := by
      congr 1
      funext i
      congr 1
      have h1 : (∑ j ∈ Finset.univ.filter (· < i.succ), f j) =
          ∑ j : Fin (m + 1), if j < i.succ then f j else 0 := Finset.sum_filter _ _
      have h2 : (∑ j ∈ Finset.univ.filter (· < i), f j.succ) =
          ∑ j : Fin m, if j < i then f j.succ else 0 := Finset.sum_filter _ _
      rw [h1, h2, Fin.sum_univ_succ]
      simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
      omega
    rw [htail, ofFn_range'_flatten m (s + f 0) (fun j ↦ f j.succ), ← List.range'_append_1]

private lemma leafLabels_labelPlanarNat :
    ∀ (t : ReducedPlanarTree) (s : ℕ),
      (labelPlanarNat s t).leafLabels = List.range' s t.numLeaves
  | .leaf, s => by simp [labelPlanarNat]
  | .node k children, s => by
    have ih : ∀ i : Fin (k + 2),
        (labelPlanarNat (s + ∑ j ∈ Finset.univ.filter (· < i), (children j).numLeaves)
          (children i)).leafLabels =
        List.range' (s + ∑ j ∈ Finset.univ.filter (· < i), (children j).numLeaves)
          (children i).numLeaves :=
      fun i ↦ leafLabels_labelPlanarNat (children i) _
    simp only [labelPlanarNat, LabeledTree.leafLabels_node, List.map_ofFn, Function.comp_def, ih,
      ReducedPlanarTree.numLeaves_node]
    exact ofFn_range'_flatten (k + 2) s (fun i ↦ (children i).numLeaves)

private lemma minLeafOpt_labelPlanarNat (t : ReducedPlanarTree) (s : ℕ) :
    (labelPlanarNat s t).minLeafOpt = some s := by
  rw [LabeledTree.minLeafOpt_eq_some_iff, leafLabels_labelPlanarNat]
  refine ⟨List.mem_range'.mpr ⟨0, t.numLeaves_pos, add_zero s⟩, fun b hb ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hb
  omega

private lemma isCanon_labelPlanarNat :
    ∀ (t : ReducedPlanarTree) (s : ℕ), (labelPlanarNat s t).IsCanon
  | .leaf, s => .leaf s
  | .node k children, s => by
    have ih : ∀ i : Fin (k + 2),
        (labelPlanarNat (s + ∑ j ∈ Finset.univ.filter (· < i), (children j).numLeaves)
          (children i)).IsCanon :=
      fun i ↦ isCanon_labelPlanarNat (children i) _
    refine .node _ (by simp) ?_ ?_
    · rw [List.pairwise_ofFn]
      intro i₁ i₂ hi
      refine ⟨_, _, minLeafOpt_labelPlanarNat _ _, minLeafOpt_labelPlanarNat _ _, ?_⟩
      have hsub : Finset.univ.filter (· < i₁) ⊆ Finset.univ.filter (· < i₂) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans hi
      have hmem₂ : i₁ ∈ Finset.univ.filter (· < i₂) := by simp [hi]
      have hnot₁ : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
      have hpos : 0 < (children i₁).numLeaves := (children i₁).numLeaves_pos
      have hle_sum :
          (∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), (children j).numLeaves) ≤
            ∑ j ∈ Finset.univ.filter (· < i₂), (children j).numLeaves :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset hmem₂ hsub)
      rw [Finset.sum_insert hnot₁] at hle_sum
      omega
    · intro c hc
      rw [List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ih i

private lemma forgetLabels_labelPlanarNat :
    ∀ (t : ReducedPlanarTree) (s : ℕ), (labelPlanarNat s t).forgetLabels = t
  | .leaf, s => by simp [labelPlanarNat]
  | .node k children, s => by
    have ih : ∀ i : Fin (k + 2),
        (labelPlanarNat (s + ∑ j ∈ Finset.univ.filter (· < i), (children j).numLeaves)
          (children i)).forgetLabels = children i :=
      fun i ↦ forgetLabels_labelPlanarNat (children i) _
    rw [labelPlanarNat, LabeledTree.forgetLabels_node_of_two_le (by simp)]
    refine planarNode_congr (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_ofFn]
    exact ih ⟨j, hj₂⟩

/-- Canonical section assigning to every `t : ReducedPlanarTree` with `t.numLeaves = n` its
left-to-right `Fin n`-labeled `LeafLabeledTopology n` whose `forgetLabels` equals `t`. -/
def canonicalLabelingOfPlanar {n : ℕ} (t : ReducedPlanarTree) (hn : t.numLeaves = n) :
    LeafLabeledTopology n :=
  have hpos : 0 < n := hn ▸ t.numLeaves_pos
  let clamp : ℕ → Fin n := fun x ↦ ⟨min x (n - 1), by omega⟩
  ⟨(labelPlanarNat 0 t).map clamp,
    by
      refine ⟨LabeledTree.isCanon_map_of_strictMonoOn (isCanon_labelPlanarNat t 0) ?_, ?_⟩
      · intro x hx y hy hxy
        rw [leafLabels_labelPlanarNat, hn] at hx hy
        obtain ⟨ix, hix, rfl⟩ := List.mem_range'.mp hx
        obtain ⟨iy, hiy, rfl⟩ := List.mem_range'.mp hy
        simp only [clamp, Fin.lt_def]
        omega
      · rw [LabeledTree.leafLabels_map, leafLabels_labelPlanarNat, hn]
        have heq : (List.range' 0 n).map clamp = List.finRange n := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
          ext
          simp only [List.getElem_map, List.getElem_range', zero_add, List.getElem_finRange,
            Fin.val_cast, clamp]
          have hi_lt : i < n := by simpa using hi₁
          omega
        rw [heq]⟩

@[simp, grind =]
theorem forgetLabels_canonicalLabelingOfPlanar {n : ℕ} (t : ReducedPlanarTree)
    (hn : t.numLeaves = n) :
    (canonicalLabelingOfPlanar t hn).1.forgetLabels = t := by
  simp [canonicalLabelingOfPlanar, forgetLabels_labelPlanarNat]

/-! ### 2. Total History Counts $A_r(n)$ and $S_r(n)$ -/

/-- The finite type of canonical at-most-$r$-furcating leaf-labeled topologies on `Fin n`. -/
@[expose]
def AtMostRFurcatingTopology (r n : ℕ) : Type :=
  {t : LeafLabeledTopology n // IsAtMostRFurcating r t.1.forgetLabels}

/-- `Fintype` instance on `AtMostRFurcatingTopology r n`. -/
noncomputable instance instFintypeAtMostRFurcatingTopology (r n : ℕ) :
    Fintype (AtMostRFurcatingTopology r n) :=
  Subtype.fintype _

/-- `DecidableEq` instance on `AtMostRFurcatingTopology r n`. -/
instance instDecidableEqAtMostRFurcatingTopology (r n : ℕ) :
    DecidableEq (AtMostRFurcatingTopology r n) :=
  Subtype.instDecidableEq

/-- Canonical lift of any `t : ReducedPlanarTree` with `t.numLeaves = n` and
`IsAtMostRFurcating r t` to `AtMostRFurcatingTopology r n`. -/
def canonicalAtMostRTopology {r n : ℕ} (t : ReducedPlanarTree) (hn : t.numLeaves = n)
    (hr : IsAtMostRFurcating r t) : AtMostRFurcatingTopology r n :=
  ⟨canonicalLabelingOfPlanar t hn, by
    rw [forgetLabels_canonicalLabelingOfPlanar]
    exact hr⟩

@[simp, grind =]
theorem forgetLabels_canonicalAtMostRTopology {r n : ℕ} (t : ReducedPlanarTree)
    (hn : t.numLeaves = n) (hr : IsAtMostRFurcating r t) :
    (canonicalAtMostRTopology t hn hr).1.1.forgetLabels = t :=
  forgetLabels_canonicalLabelingOfPlanar t hn

/-- The total number $A_r(n)$ of non-simultaneous labeled histories across all at-most-$r$-furcating
leaf-labeled topologies with `n` leaves. -/
noncomputable def totalNonSimHistories (r n : ℕ) : ℕ :=
  ∑ t : AtMostRFurcatingTopology r n, numLabeledHistories t.1.1.forgetLabels

theorem totalNonSimHistories_def (r n : ℕ) :
    totalNonSimHistories r n =
      ∑ t : AtMostRFurcatingTopology r n, numLabeledHistories t.1.1.forgetLabels := by rfl

/-- The total number $S_r(n)$ of tie-permitting (simultaneous) labeled histories across all
at-most-$r$-furcating leaf-labeled topologies with `n` leaves. -/
noncomputable def totalSimHistories (r n : ℕ) : ℕ :=
  ∑ t : AtMostRFurcatingTopology r n, numTiePermittingHistories t.1.1.forgetLabels

theorem totalSimHistories_def (r n : ℕ) :
    totalSimHistories r n =
      ∑ t : AtMostRFurcatingTopology r n, numTiePermittingHistories t.1.1.forgetLabels := by rfl

/-- Base value $A_r(1) = 1$ for all $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem totalNonSimHistories_one (r : ℕ) : totalNonSimHistories r 1 = 1 := by
  have heq : Fintype.card (AtMostRFurcatingTopology r 1) = 1 := by
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨.leaf 0, .leaf 0, by simp [List.finRange]⟩, by simp⟩, fun ⟨T, _⟩ ↦ ?_⟩
    exact Subtype.ext (Fintype.card_le_one_iff.mp card_leafLabeledTopology_one.le T _)
  obtain ⟨T₀, hT₀⟩ := Fintype.card_eq_one_iff.mp heq
  have huniv : (Finset.univ : Finset (AtMostRFurcatingTopology r 1)) = {T₀} := by
    ext T; simp [hT₀ T]
  have hleaf : T₀.1.1.forgetLabels = .leaf :=
    (ReducedPlanarTree.numLeaves_eq_one_iff _).mp (numLeaves_forgetLabels_leafLabeledTopology T₀.1)
  rw [totalNonSimHistories_def, huniv, Finset.sum_singleton, hleaf, numLabeledHistories_leaf]

/-- Base value $S_r(1) = 1$ for all $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem totalSimHistories_one (r : ℕ) : totalSimHistories r 1 = 1 := by
  have heq : Fintype.card (AtMostRFurcatingTopology r 1) = 1 := by
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨.leaf 0, .leaf 0, by simp [List.finRange]⟩, by simp⟩, fun ⟨T, _⟩ ↦ ?_⟩
    exact Subtype.ext (Fintype.card_le_one_iff.mp card_leafLabeledTopology_one.le T _)
  obtain ⟨T₀, hT₀⟩ := Fintype.card_eq_one_iff.mp heq
  have huniv : (Finset.univ : Finset (AtMostRFurcatingTopology r 1)) = {T₀} := by
    ext T; simp [hT₀ T]
  have hleaf : T₀.1.1.forgetLabels = .leaf :=
    (ReducedPlanarTree.numLeaves_eq_one_iff _).mp (numLeaves_forgetLabels_leafLabeledTopology T₀.1)
  rw [totalSimHistories_def, huniv, Finset.sum_singleton, hleaf, numTiePermittingHistories_leaf]

/-- Equivalence `AtMostRFurcatingTopology r n ≃ AtMostRFurcatingTopology n n` for $n \le r$,
since every $n$-leaf tree has internal arities at most $n$. -/
def atMostRTopologyEquivDiag {r n : ℕ} (hnr : n ≤ r) :
    AtMostRFurcatingTopology r n ≃ AtMostRFurcatingTopology n n where
  toFun T := ⟨T.1, by
    have h := isAtMostRFurcating_numLeaves T.1.1.forgetLabels
    rwa [numLeaves_forgetLabels_leafLabeledTopology T.1] at h⟩
  invFun T := ⟨T.1, T.2.mono hnr⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Diagonal stabilization $A_r(n) = A_n(n)$ for all $r \ge n$. -/
theorem totalNonSimHistories_eq_diag {r n : ℕ} (hnr : n ≤ r) :
    totalNonSimHistories r n = totalNonSimHistories n n := by
  rw [totalNonSimHistories_def, totalNonSimHistories_def]
  exact Fintype.sum_equiv (atMostRTopologyEquivDiag hnr) _ _ fun _ ↦ rfl

/-- Diagonal stabilization $S_r(n) = S_n(n)$ for all $r \ge n$. -/
theorem totalSimHistories_eq_diag {r n : ℕ} (hnr : n ≤ r) :
    totalSimHistories r n = totalSimHistories n n := by
  rw [totalSimHistories_def, totalSimHistories_def]
  exact Fintype.sum_equiv (atMostRTopologyEquivDiag hnr) _ _ fun _ ↦ rfl

end Papers.arxiv_2511_16799
