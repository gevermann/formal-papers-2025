module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2508_08658.Problem

import Mathlib.Tactic.FinCases

/-!
# Robust Aggregation Rules, ARC Preprocessing, and Property 2 (`arXiv:2508.08658`)

Formalizes `ARC`, `TM`, `CTM`, `IOS`, `IOS(ARC)`, `SCC`, and `SCC(ARC)` of Section 4, Appendix A-B,
and Appendix A-D of Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian, *Byzantine-Resilient
Decentralized Online Resource Allocation* (`arXiv:2508.08658`), under standard Lean axioms.

## Main declarations

- `clipVec`, `benignAdjMatrix`: Euclidean norm-clipping operator and benign weight matrix `E`.
- `arcThreshold`, `arcClip`: adaptive robust clipping (`ARC`) threshold and clipped messages.
- `tmAggregate`, `ctmAggregate`: 1D trimmed mean (`TM`) and coordinate-wise `CTM`.
- `iosRetainedSet`, `iosAggregate`, `iosArcAggregate`: `IOS` and `IOS(ARC)` aggregation.
- `sccIdealThreshold`, `sccAggregate`, `sccArcAggregate`: `SCC` and `SCC(ARC)` aggregation.
- `ctm_not_propertyTwo`, `ios_not_propertyTwo`, `scc_not_propertyTwo`: Appendix A-B examples.
- `lemma_eleven`, `lemma_twelve`, `lemma_thirteen`: Appendix A-D `PropertyTwo` theorems.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Euclidean Vector Clipping Operator -/

section Clipping
variable {d : ℕ}

/-- Norm clipping operator `clip_τ(v) = min 1 (τ / ‖v‖) • v`. -/
noncomputable def clipVec (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  min 1 (τ / ‖v‖) • v
theorem clipVec_def (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    clipVec τ v = min 1 (τ / ‖v‖) • v := rfl
@[simp] theorem clipVec_zero (τ : ℝ) :
    clipVec τ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [clipVec]
@[simp] theorem clipVec_zero_radius (v : EuclideanSpace ℝ (Fin d)) :
    clipVec 0 v = 0 := by simp [clipVec]

theorem norm_clipVec_le {τ : ℝ} (hτ : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clipVec τ v‖ ≤ τ := by
  by_cases hv : v = 0
  · simp [hv, hτ]
  · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [clipVec_def, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hτ hv0.le))]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0.le).trans_eq
      (div_mul_cancel₀ τ hv0.ne')

theorem norm_clipVec_le_norm {τ : ℝ} (hτ : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clipVec τ v‖ ≤ ‖v‖ := by
  rw [clipVec_def, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hτ (norm_nonneg v)))]
  exact mul_le_of_le_one_left (norm_nonneg v) (min_le_left _ _)

theorem clipVec_eq_self {τ : ℝ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ τ) :
    clipVec τ v = v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · rw [clipVec_def, min_eq_left ((one_le_div (norm_pos_iff.mpr hv0)).mpr hv), one_smul]

theorem clipVec_eq_smul {τ : ℝ} {v : EuclideanSpace ℝ (Fin d)} (hτ : 0 ≤ τ) (hv : τ < ‖v‖) :
    clipVec τ v = (τ / ‖v‖) • v := by
  rw [clipVec_def, min_eq_right ((div_le_one (lt_of_le_of_lt hτ hv)).mpr hv.le)]

theorem norm_sub_clipVec {τ : ℝ} {v : EuclideanSpace ℝ (Fin d)} (hτ : 0 ≤ τ) (hv : τ ≤ ‖v‖) :
    ‖v - clipVec τ v‖ = ‖v‖ - τ := by
  by_cases h0 : ‖v‖ = 0
  · simp [norm_eq_zero.mp h0, le_antisymm (hv.trans h0.le) hτ]
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm h0)
    have hle : τ / ‖v‖ ≤ 1 := (div_le_one hpos).mpr hv
    rw [show v - clipVec τ v = (1 - τ / ‖v‖) • v by
      rw [clipVec_def, min_eq_right hle, sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hle), sub_mul, one_mul, div_mul_cancel₀ τ hpos.ne']

theorem norm_add_clipVec_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x + clipVec τ (y - x)‖ ≤ max ‖x‖ ‖y‖ := by
  let c : ℝ := min 1 (τ / ‖y - x‖)
  have hc0 : 0 ≤ c := le_min zero_le_one (div_nonneg hτ (norm_nonneg _))
  have hc1 : c ≤ 1 := min_le_left _ _
  rw [show x + clipVec τ (y - x) = (1 - c) • x + c • y by
    rw [clipVec_def]; change x + c • (y - x) = _; rw [smul_sub, sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc1), Real.norm_of_nonneg hc0]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hc1))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hc0)).trans_eq (by ring)

end Clipping

/-! ### 2. Benign Weight Matrix `E` -/

section BenignMatrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (H : Finset V)

/-- Effective benign weight matrix `E : Matrix ↥H ↥H ℝ` concentrating Byzantine neighbor
weights onto the diagonal entry `E i i`. -/
noncomputable def benignAdjMatrix (Etilde : Matrix V V ℝ) : Matrix ↥H ↥H ℝ :=
  Matrix.of fun i j ↦
    if i = j then Etilde i.1 i.1 + ∑ j' ∈ G.neighborFinset i.1 with j' ∉ H, Etilde i.1 j'
    else if G.Adj i.1 j.1 then Etilde i.1 j.1 else 0
theorem benignAdjMatrix_def (Etilde : Matrix V V ℝ) :
    benignAdjMatrix G H Etilde = Matrix.of fun i j ↦
      if i = j then Etilde i.1 i.1 + ∑ j' ∈ G.neighborFinset i.1 with j' ∉ H, Etilde i.1 j'
      else if G.Adj i.1 j.1 then Etilde i.1 j.1 else 0 := rfl
@[simp] theorem benignAdjMatrix_diag (Etilde : Matrix V V ℝ) (i : ↥H) :
    benignAdjMatrix G H Etilde i i =
      Etilde i.1 i.1 + ∑ j' ∈ G.neighborFinset i.1 with j' ∉ H, Etilde i.1 j' := by
  simp [benignAdjMatrix]
theorem benignAdjMatrix_offDiag (Etilde : Matrix V V ℝ) {i j : ↥H} (hij : i ≠ j) :
    benignAdjMatrix G H Etilde i j = if G.Adj i.1 j.1 then Etilde i.1 j.1 else 0 := by
  simp [benignAdjMatrix, hij]
theorem benignAdjMatrix_zero_of_notMem (Etilde : Matrix V V ℝ) {i j : ↥H}
    (hj : j ∉ benignClosedNbrs G H i) : benignAdjMatrix G H Etilde i j = 0 := by
  rw [mem_benignClosedNbrs, not_or] at hj
  rw [benignAdjMatrix_offDiag G H Etilde (Ne.symm hj.2), ite_eq_right_iff.mpr fun h ↦ absurd h hj.1]

theorem benignAdjMatrix_row_sum {Etilde : Matrix V V ℝ} (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) (i : ↥H) :
    ∑ j : ↥H, benignAdjMatrix G H Etilde i j = 1 := by
  have hnn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), benignAdjMatrix_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, benignAdjMatrix G H Etilde i j =
      ∑ j' ∈ G.neighborFinset i.1 with j' ∈ H, Etilde i.1 j' := by
    rw [show ∑ j ∈ Finset.univ.erase i, benignAdjMatrix G H Etilde i j =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : ↥H ↦ G.Adj i.1 j.1), Etilde i.1 j.1 by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j hj ↦
        benignAdjMatrix_offDiag G H Etilde (Finset.mem_erase.mp hj).1.symm]
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hj ⊢; exact ⟨hj.2, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j' hj' ↦ by
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj'
        exact ⟨⟨j', hj'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hj'.1).symm, Finset.mem_univ _⟩, hj'.1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hoff, add_assoc, add_comm (∑ j' ∈ G.neighborFinset i.1 with j' ∉ H, Etilde i.1 j'),
    Finset.sum_filter_add_sum_filter_not (G.neighborFinset i.1) (· ∈ H),
    ← Finset.sum_insert (G.notMem_neighborFinset_self i.1),
    ← (Matrix.mem_rowStochastic_iff_sum.mp hE).2 i.1]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hv
  apply le_antisymm _ (hnn i.1 v); by_contra! hlt
  rcases (hpos i.1 v).mp hlt with h | rfl <;> [exact hv.2 h; exact hv.1 rfl]

theorem benignAdjMatrix_pos_of_mem {Etilde : Matrix V V ℝ} (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) {i j : ↥H}
    (hj : j ∈ benignClosedNbrs G H i) :
    0 < benignAdjMatrix G H Etilde i j ∧ benignAdjMatrix G H Etilde i j ≤ 1 := by
  have hnn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  refine ⟨?_, ?_⟩
  · rcases (mem_benignClosedNbrs G H i j).mp hj with hadj | rfl
    · rw [benignAdjMatrix_offDiag G H Etilde (Subtype.coe_ne_coe.mp (G.ne_of_adj hadj)),
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h]; exact (hpos i.1 j.1).mpr (.inl hadj)
    · rw [benignAdjMatrix_diag]; exact add_pos_of_pos_of_nonneg ((hpos _ _).mpr (.inr rfl))
        (Finset.sum_nonneg fun _ _ ↦ hnn _ _)
  · rw [← benignAdjMatrix_row_sum G H hE hpos i]
    refine Finset.single_le_sum (fun k _ ↦ ?_) (Finset.mem_univ j)
    by_cases hk : i = k
    · subst hk; rw [benignAdjMatrix_diag]
      exact add_nonneg (hnn _ _) (Finset.sum_nonneg fun _ _ ↦ hnn _ _)
    · rw [benignAdjMatrix_offDiag G H Etilde hk]; split_ifs <;> [exact hnn _ _; exact le_rfl]

theorem benignAdjMatrix_rowStochastic {Etilde : Matrix V V ℝ}
    (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) :
    benignAdjMatrix G H Etilde ∈ Matrix.rowStochastic ℝ ↥H := by
  classical
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, benignAdjMatrix_row_sum G H hE hpos⟩
  by_cases hj : j ∈ benignClosedNbrs G H i
  · exact (benignAdjMatrix_pos_of_mem G H hE hpos hj).1.le
  · rw [benignAdjMatrix_zero_of_notMem G H Etilde hj]

end BenignMatrix

/-! ### 3. Adaptive Robust Clipping (`ARC`) -/

section ARC
variable {V : Type*} {d : ℕ}

private theorem pairwise_rel_getElem_of_le {α : Type*} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) (hR : ∀ x, R x x) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≤ j) : R l[i] l[j] :=
  (eq_or_lt_of_le hij).elim (fun heq ↦ heq ▸ hR _) (hpw.rel_getElem_of_lt hi hj)

private theorem mergeSort_rel_pairwise {α : Type*} (l : List α) (r : α → α → Prop)
    (htr : ∀ a b c, r a b → r b c → r a c) (htot : ∀ a b, r a b ∨ r b a) :
    (l.mergeSort (fun a b ↦ @decide (r a b) (Classical.propDecidable _))).Pairwise r :=
  (List.pairwise_mergeSort (le := fun a b ↦ @decide (r a b) (Classical.propDecidable _))
    (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact htr _ _ _ h1 h2)
    (fun a b ↦ by rcases htot a b with h | h <;> simp [h]) _).imp
    (@decide_eq_true_eq _ (Classical.propDecidable _)).mp

private theorem exists_mem_H_of_sublist [DecidableEq V] {N H : Finset V} {b : ℕ}
    {l t : List V} (hperm : List.Perm l N.toList) (hnd : l.Nodup) (ht : List.Sublist t l)
    (hlen : b + 1 ≤ t.length) (hbyz : (N.filter (· ∉ H)).card ≤ b) : ∃ j ∈ t, j ∈ H := by
  by_contra! hnot
  have hcard := (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_toList.mp
    (hperm.subset (ht.subset (List.mem_toFinset.mp hx))), hnot x (List.mem_toFinset.mp hx)⟩).trans
    hbyz
  rw [List.toFinset_card_of_nodup (hnd.sublist ht)] at hcard; omega

/-- Neighbor list sorted in descending order of message norm `‖msg ·‖`. -/
noncomputable def arcSortedList (N : Finset V) (msg : V → EuclideanSpace ℝ (Fin d)) : List V :=
  N.toList.mergeSort (fun a b ↦ @decide (‖msg b‖ ≤ ‖msg a‖) (Classical.propDecidable _))
private theorem arcSortedList_perm (N : Finset V) (msg : V → EuclideanSpace ℝ (Fin d)) :
    List.Perm (arcSortedList N msg) N.toList := List.mergeSort_perm _ _
private theorem arcSortedList_pairwise (N : Finset V) (msg : V → EuclideanSpace ℝ (Fin d)) :
    (arcSortedList N msg).Pairwise (fun a b ↦ ‖msg b‖ ≤ ‖msg a‖) :=
  mergeSort_rel_pairwise _ _ (fun _ _ _ h1 h2 ↦ h2.trans h1) (fun _ _ ↦ le_total _ _)

/-- Adaptive robust clipping (`ARC`) threshold: `(b + 1)`-th largest norm among `N`
(0-based index `b`). -/
noncomputable def arcThreshold (N : Finset V) (b : ℕ) (msg : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((arcSortedList N msg)[b]?.map (fun j ↦ ‖msg j‖)).getD 0
theorem arcThreshold_def (N : Finset V) (b : ℕ) (msg : V → EuclideanSpace ℝ (Fin d)) :
    arcThreshold N b msg = ((arcSortedList N msg)[b]?.map (fun j ↦ ‖msg j‖)).getD 0 := rfl

/-- `ARC` clipped message `clip_{C_i}(msg j)`. -/
noncomputable def arcClip (N : Finset V) (b : ℕ) (msg : V → EuclideanSpace ℝ (Fin d)) (j : V) :
    EuclideanSpace ℝ (Fin d) := clipVec (arcThreshold N b msg) (msg j)
@[simp] theorem arcClip_apply (N : Finset V) (b : ℕ) (msg : V → EuclideanSpace ℝ (Fin d))
    (j : V) : arcClip N b msg j = clipVec (arcThreshold N b msg) (msg j) := rfl

theorem arcThreshold_nonneg (N : Finset V) (b : ℕ) (msg : V → EuclideanSpace ℝ (Fin d)) :
    0 ≤ arcThreshold N b msg := by
  rw [arcThreshold_def]; cases (arcSortedList N msg)[b]? <;> simp [norm_nonneg]

theorem exists_benign_ge_arcThreshold [DecidableEq V] {N H : Finset V} {b : ℕ}
    {msg lam : V → EuclideanSpace ℝ (Fin d)} (hb_lt : b < N.card)
    (hbyz : (N.filter (· ∉ H)).card ≤ b) (hmsg : ∀ j ∈ H, msg j = lam j) :
    ∃ j ∈ N ∩ H, arcThreshold N b msg ≤ ‖lam j‖ := by
  let l := arcSortedList N msg; have hperm := arcSortedList_perm N msg
  have hb_len : b < l.length := by rw [hperm.length_eq, Finset.length_toList]; exact hb_lt
  obtain ⟨j, hj_pref, hjH⟩ := exists_mem_H_of_sublist hperm ((N.nodup_toList).perm hperm.symm)
    (List.take_sublist (b + 1) l) (by simp [List.length_take_of_le hb_len]) hbyz
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hj_pref
  have hk_le : k ≤ b := by have := lt_of_lt_of_le hk_lt (List.length_take_le _ _); omega
  have hge : ‖msg l[b]‖ ≤ ‖msg j‖ := (by simpa [List.getElem_take] using hk_eq : l[k] = j) ▸
    pairwise_rel_getElem_of_le (arcSortedList_pairwise N msg) (fun _ ↦ le_rfl)
      (lt_of_le_of_lt hk_le hb_len) hb_len hk_le
  exact ⟨j, Finset.mem_inter.mpr
    ⟨Finset.mem_toList.mp (hperm.subset (List.mem_of_mem_take hj_pref)), hjH⟩,
    (by simp [arcThreshold_def, l, List.getElem?_eq_getElem hb_len] :
      arcThreshold N b msg = ‖msg l[b]‖) ▸ hmsg j hjH ▸ hge⟩

theorem card_filter_gt_arcThreshold_le (N : Finset V) (b : ℕ)
    (msg : V → EuclideanSpace ℝ (Fin d)) :
    (@Finset.filter V (fun j ↦ arcThreshold N b msg < ‖msg j‖)
      (Classical.decPred _) N).card ≤ b := by
  classical
  by_cases hb : N.card ≤ b
  · exact (Finset.card_filter_le _ _).trans hb
  · have hperm := arcSortedList_perm N msg
    have hb_len : b < (arcSortedList N msg).length := by
      rw [hperm.length_eq, Finset.length_toList]; exact lt_of_not_ge hb
    have hsub : @Finset.filter V (fun j ↦ arcThreshold N b msg < ‖msg j‖)
        (Classical.decPred _) N ⊆ ((arcSortedList N msg).take b).toFinset := by
      intro j hj; rw [Finset.mem_filter] at hj
      obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp
        (hperm.symm.subset (Finset.mem_toList.mpr hj.1))
      have hkb : k < b := by
        by_contra! hbk; have h1 := hj.2
        rw [show arcThreshold N b msg = ‖msg (arcSortedList N msg)[b]‖ by
          simp [arcThreshold_def, List.getElem?_eq_getElem hb_len], ← hk_eq] at h1
        exact h1.not_ge (pairwise_rel_getElem_of_le (arcSortedList_pairwise N msg)
          (fun _ ↦ le_rfl) hb_len hk_len hbk)
      rw [List.mem_toFinset]; exact List.mem_iff_getElem.mpr ⟨k,
        by simp only [List.length_take, lt_min_iff]; exact ⟨hkb, hk_len⟩,
        by simp only [List.getElem_take]; exact hk_eq⟩
    exact (Finset.card_le_card hsub).trans
      ((List.toFinset_card_le _).trans (List.length_take_le _ _))

theorem arcClip_norm_le_arcThreshold (N : Finset V) (b : ℕ)
    (msg : V → EuclideanSpace ℝ (Fin d)) (j : V) :
    ‖arcClip N b msg j‖ ≤ arcThreshold N b msg :=
  norm_clipVec_le (arcThreshold_nonneg N b msg) (msg j)

theorem arcClip_norm_le_max_benign [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : Finset V} {b : ℕ} {i : ↥H} {lam : ↥H → EuclideanSpace ℝ (Fin d)}
    {msg : V → EuclideanSpace ℝ (Fin d)} (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b)
    (hmsg : ∀ j : ↥H, msg j.1 = lam j) (j : V) :
    ‖arcClip (G.neighborFinset i.1) b msg j‖ ≤
      (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun k ↦ ‖lam k‖ := by
  by_cases hb : b < (G.neighborFinset i.1).card
  · obtain ⟨k, hk_int, hk_le⟩ := exists_benign_ge_arcThreshold (msg := msg)
      (lam := fun v ↦ if hv : v ∈ H then lam ⟨v, hv⟩ else 0) hb hbyz
      (fun v hv ↦ by simp only [hv, ↓reduceDIte, hmsg ⟨v, hv⟩])
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hk_int
    simp only [hk_int.2, ↓reduceDIte] at hk_le
    exact (arcClip_norm_le_arcThreshold _ _ _ _).trans (hk_le.trans (Finset.le_sup'
      (fun k ↦ ‖lam k‖) ((mem_benignClosedNbrs G H i ⟨k, hk_int.2⟩).mpr (.inl hk_int.1))))
  · have hlen_le : (arcSortedList (G.neighborFinset i.1) msg).length ≤ b := by
      rw [(arcSortedList_perm _ _).length_eq, Finset.length_toList]; exact le_of_not_gt hb
    rw [arcClip_apply, show arcThreshold (G.neighborFinset i.1) b msg = 0 by
      rw [arcThreshold_def, List.getElem?_eq_none hlen_le]; rfl, clipVec_zero_radius, norm_zero]
    exact (norm_nonneg (lam i)).trans
      (Finset.le_sup' (fun k ↦ ‖lam k‖) (self_mem_benignClosedNbrs G H i))

end ARC

/-! ### 4. Robust Aggregation Rules: `TM`, `CTM`, `IOS`, `IOS(ARC)`, `SCC`, `SCC(ARC)` -/

section AggregationRules

/-- Neighbor list sorted ascending by a scalar message value. -/
noncomputable def tmSortedList {V : Type*} (N : Finset V) (msg : V → ℝ) : List V :=
  N.toList.mergeSort (fun a b ↦ @decide (msg a ≤ msg b) (Classical.propDecidable _))
/-- Retained neighbor list after dropping the `b` smallest and `b` largest scalar messages. -/
noncomputable def tmRetainedList {V : Type*} (N : Finset V) (b : ℕ) (msg : V → ℝ) : List V :=
  ((tmSortedList N msg).drop b).take (N.card - 2 * b)
private theorem tmSortedList_perm {V : Type*} (N : Finset V) (msg : V → ℝ) :
    List.Perm (tmSortedList N msg) N.toList := List.mergeSort_perm _ _
private theorem tmSortedList_pairwise {V : Type*} (N : Finset V) (msg : V → ℝ) :
    (tmSortedList N msg).Pairwise (fun a b ↦ msg a ≤ msg b) :=
  mergeSort_rel_pairwise _ _ (fun _ _ _ h1 h2 ↦ h1.trans h2) (fun _ _ ↦ le_total _ _)

section TM
variable {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (H : Finset V) (b : ↥H → ℕ)

/-- Scalar trimmed mean (`TM`) aggregation rule dropping `b i` smallest and `b i` largest
neighbor values and averaging the remaining neighbor values with `selfVal`. -/
noncomputable def tmAggregate (i : ↥H) (selfVal : ℝ) (msg : V → ℝ) : ℝ :=
  let U := tmRetainedList (G.neighborFinset i.1) (b i) msg
  (selfVal + (U.map msg).sum) / (1 + (U.length : ℝ))
theorem tmAggregate_def (i : ↥H) (selfVal : ℝ) (msg : V → ℝ) :
    tmAggregate G H b i selfVal msg =
      (selfVal + ((tmRetainedList (G.neighborFinset i.1) (b i) msg).map msg).sum) /
        (1 + ((tmRetainedList (G.neighborFinset i.1) (b i) msg).length : ℝ)) := rfl

/-- Coordinate-wise trimmed mean (`CTM`) aggregation rule applying `tmAggregate` per coordinate. -/
noncomputable def ctmAggregate (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ tmAggregate G H b i (selfVal.ofLp k) (fun j ↦ (msg j).ofLp k)
theorem ctmAggregate_def (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : ctmAggregate G H b i selfVal msg =
      WithLp.toLp 2 fun k ↦ tmAggregate G H b i (selfVal.ofLp k) (fun j ↦ (msg j).ofLp k) := rfl
@[simp] theorem ctmAggregate_apply (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) (k : Fin d) : (ctmAggregate G H b i selfVal msg).ofLp k =
      tmAggregate G H b i (selfVal.ofLp k) (fun j ↦ (msg j).ofLp k) := rfl
end TM

/-- Weighted average over candidate set `S` using row `i` of `Etilde` and `selfVal` at `i`. -/
noncomputable def iosWeightedAvg {V : Type*} [DecidableEq V] {d : ℕ} (Etilde : Matrix V V ℝ)
    (i : V) (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (S : Finset V) : EuclideanSpace ℝ (Fin d) :=
  (∑ j ∈ S, Etilde i j)⁻¹ • ∑ j ∈ S, Etilde i j • (if j = i then selfVal else msg j)
theorem iosWeightedAvg_def {V : Type*} [DecidableEq V] {d : ℕ} (Etilde : Matrix V V ℝ)
    (i : V) (selfVal : EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (S : Finset V) : iosWeightedAvg Etilde i selfVal msg S = (∑ j ∈ S, Etilde i j)⁻¹ •
      ∑ j ∈ S, Etilde i j • (if j = i then selfVal else msg j) := rfl

section IOS
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (H : Finset V) (Etilde : Matrix V V ℝ)

/-- Iterative outlier scissor (`IOS`) retained set after `k` outlier-removal steps starting from
`insert i.1 (G.neighborFinset i.1)`. -/
noncomputable def iosRetainedSet (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : ℕ → Finset V
  | 0 => insert i.1 (G.neighborFinset i.1)
  | k + 1 =>
      let S := iosRetainedSet i selfVal msg k
      if hne : (S.erase i.1).Nonempty then
        let μ := iosWeightedAvg Etilde i.1 selfVal msg S
        S.erase (Classical.choose (Finset.exists_max_image (S.erase i.1) (fun j ↦ ‖msg j - μ‖) hne))
      else S
@[simp] theorem iosRetainedSet_zero (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) :
    iosRetainedSet G H Etilde i selfVal msg 0 = insert i.1 (G.neighborFinset i.1) := rfl
theorem iosRetainedSet_succ (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    iosRetainedSet G H Etilde i selfVal msg (k + 1) =
      let S := iosRetainedSet G H Etilde i selfVal msg k
      if hne : (S.erase i.1).Nonempty then let μ := iosWeightedAvg Etilde i.1 selfVal msg S
        S.erase (Classical.choose (Finset.exists_max_image (S.erase i.1) (fun j ↦ ‖msg j - μ‖) hne))
      else S := rfl

theorem self_mem_iosRetainedSet (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    i.1 ∈ iosRetainedSet G H Etilde i selfVal msg k := by
  induction k with
  | zero => simp [iosRetainedSet]
  | succ k ih =>
      rw [iosRetainedSet_succ]; dsimp only; split_ifs with hne
      exacts [Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase
        (Classical.choose_spec (Finset.exists_max_image _ _ hne)).1).symm, ih⟩, ih]

theorem iosRetainedSet_subset (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    iosRetainedSet G H Etilde i selfVal msg k ⊆ insert i.1 (G.neighborFinset i.1) := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      rw [iosRetainedSet_succ]; dsimp only; split_ifs
      exacts [(Finset.erase_subset _ _).trans ih, ih]

/-- Iterative outlier scissor (`IOS`) aggregation rule. -/
noncomputable def iosAggregate (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  iosWeightedAvg Etilde i.1 selfVal msg (iosRetainedSet G H Etilde i selfVal msg (b i))
theorem iosAggregate_def (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : iosAggregate G H Etilde b i selfVal msg =
      iosWeightedAvg Etilde i.1 selfVal msg (iosRetainedSet G H Etilde i selfVal msg (b i)) := rfl

/-- `IOS(ARC(·))`: `IOS` applied to `ARC`-clipped neighbor messages. -/
noncomputable def iosArcAggregate (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  iosAggregate G H Etilde b i selfVal (arcClip (G.neighborFinset i.1) (b i) msg)
theorem iosArcAggregate_def (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : iosArcAggregate G H Etilde b i selfVal msg =
      iosAggregate G H Etilde b i selfVal (arcClip (G.neighborFinset i.1) (b i) msg) := rfl

/-- Ideal `SCC` threshold `\tau_i` (`\label{Definition1-SCC}`). -/
noncomputable def sccIdealThreshold (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j)⁻¹ *
    ∑ j ∈ benignClosedNbrs G H i, Etilde i.1 j.1 * ‖lam i - lam j‖ ^ 2)
theorem sccIdealThreshold_def (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    sccIdealThreshold G H Etilde i lam = Real.sqrt
      ((∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j)⁻¹ *
        ∑ j ∈ benignClosedNbrs G H i, Etilde i.1 j.1 * ‖lam i - lam j‖ ^ 2) := rfl
theorem sccIdealThreshold_nonneg (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    0 ≤ sccIdealThreshold G H Etilde i lam := Real.sqrt_nonneg _
end IOS

section SCC
variable {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (H : Finset V) (Etilde : Matrix V V ℝ) (τ : ↥H → ℝ)

/-- Self-centered clipping (`SCC`) aggregation rule with threshold `τ i`. -/
noncomputable def sccAggregate (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Etilde i.1 i.1 • selfVal +
    ∑ j ∈ G.neighborFinset i.1, Etilde i.1 j • (selfVal + clipVec (τ i) (msg j - selfVal))
theorem sccAggregate_def (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : sccAggregate G H Etilde τ i selfVal msg =
      Etilde i.1 i.1 • selfVal + ∑ j ∈ G.neighborFinset i.1,
        Etilde i.1 j • (selfVal + clipVec (τ i) (msg j - selfVal)) := rfl

/-- `SCC(ARC(·))`: `SCC` applied to `ARC`-clipped neighbor messages. -/
noncomputable def sccArcAggregate (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sccAggregate G H Etilde τ i selfVal (arcClip (G.neighborFinset i.1) (b i) msg)
theorem sccArcAggregate_def (b : ↥H → ℕ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : sccArcAggregate G H Etilde τ b i selfVal msg =
      sccAggregate G H Etilde τ i selfVal (arcClip (G.neighborFinset i.1) (b i) msg) := rfl
end SCC

end AggregationRules

/-! ### 5. Appendix A-B Counterexamples: `CTM`, `IOS`, and `SCC` Violate `PropertyTwo` -/

section Counterexamples

private theorem norm_finOne {x : EuclideanSpace ℝ (Fin 1)} : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0)]

private theorem top_fin4_connected : (⊤ : SimpleGraph (Fin 4)).Connected :=
  ⟨fun u v ↦ (eq_or_ne u v).elim (· ▸ .refl _) fun h ↦ SimpleGraph.Adj.reachable h⟩

private theorem top_fin4_induce_connected :
    ((⊤ : SimpleGraph (Fin 4)).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Connected :=
  @SimpleGraph.Connected.mk _ _ (fun u v ↦ (eq_or_ne u v).elim (· ▸ .refl _) fun h ↦
    SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr h)) ⟨⟨0, by simp⟩⟩

private theorem top_fin4_nbr_zero : (⊤ : SimpleGraph (Fin 4)).neighborFinset 0 = {1, 2, 3} := by
  decide

private theorem tm_fin4_eval {f : Fin 4 → ℝ} (x : ℝ)
    (hperm : List.Perm [0, 1, 100] [f 1, f 2, f 3]) :
    tmAggregate (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} (fun _ ↦ 1) ⟨0, by simp⟩ x f = (x + 1) / 2 := by
  have htoList : List.Perm ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList [1, 2, 3] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun y ↦ by
      rw [top_fin4_nbr_zero]; simp [Finset.mem_toList]
  have hmap : (tmSortedList ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0) f).map f = [0, 1, 100] :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
      (List.pairwise_map.mpr (tmSortedList_pairwise _ f)) (by simp)
      ((((tmSortedList_perm _ f).trans htoList).map f).trans hperm.symm)
  have hU : (tmRetainedList ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0) 1 f).map f = [1] := by
    rw [tmRetainedList, show ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).card = 3 by decide,
      List.map_take, List.map_drop, hmap]; simp
  rw [tmAggregate_def, hU, show (tmRetainedList _ 1 f).length = 1 by
    simpa using congrArg List.length hU]; norm_num

private theorem fin4_benign_card_cond (i : ↥({0, 1, 2} : Finset (Fin 4))) :
    (((⊤ : SimpleGraph (Fin 4)).neighborFinset i.1).filter
      (· ∉ ({0, 1, 2} : Finset (Fin 4)))).card ≤ 1 ∧
      2 * 1 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborFinset i.1).card := by
  have hclosed : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      (((⊤ : SimpleGraph (Fin 4)).neighborFinset j).filter
        (· ∉ ({0, 1, 2} : Finset (Fin 4)))).card ≤ 1 ∧
        2 * 1 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborFinset j).card := by decide
  exact hclosed i.1 i.2

private noncomputable def sccCounterEtilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1/20, 17/40, 17/40, 1/10], ![17/40, 3/20, 1/8, 3/10],
    ![17/40, 1/8, 3/20, 3/10], ![1/10, 3/10, 3/10, 3/10]]

/-- Appendix A-B (`\label{aa2}`): `CTM` violates `PropertyTwo` in dimension `d = 2`. -/
theorem ctm_not_propertyTwo :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4)) (b : ↥H → ℕ),
      G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
      (∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i ∧
        2 * b i ≤ (G.neighborFinset i.1).card) ∧
      ¬ PropertyTwo (d := 2) G H (ctmAggregate G H b) := by
  refine ⟨⊤, inferInstance, {0, 1, 2}, fun _ ↦ 1, top_fin4_connected, top_fin4_induce_connected,
    fin4_benign_card_cond, fun hP2 ↦ ?_⟩
  let i0 : ↥({0, 1, 2} : Finset (Fin 4)) := ⟨0, by simp⟩
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let lam : ↥({0, 1, 2} : Finset (Fin 4)) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ if j.1 = 2 then v2 else v0
  let msg : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ if j = 2 then v2 else if j = 3 then WithLp.toLp 2 ![100, 100] else v0
  have hbound := hP2 i0 lam msg fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj <;> simp [msg, lam]
  have hsup : ((benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0).sup'
      ⟨i0, self_mem_benignClosedNbrs ⊤ {0, 1, 2} i0⟩ fun j ↦ ‖lam j‖) ≤ 1 :=
    Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ (sq_le_one_iff₀ (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases j <;> simp at hj <;> simp [lam, v0, v2])
  have hc0 : (ctmAggregate ⊤ {0, 1, 2} (fun _ ↦ 1) i0 (lam i0) msg).ofLp 0 = 1 := by
    rw [ctmAggregate_apply, tm_fin4_eval (hperm := by
      rw [show [(msg 1).ofLp 0, (msg 2).ofLp 0, (msg 3).ofLp 0] = [1, 0, 100] by
        simp [msg, v0, v2]]; exact .swap 1 0 _)]; simp [lam, i0, v0]
  have hc1 : (ctmAggregate ⊤ {0, 1, 2} (fun _ ↦ 1) i0 (lam i0) msg).ofLp 1 = 1 / 2 := by
    rw [ctmAggregate_apply, tm_fin4_eval (hperm := by simp [msg, v0, v2])]; simp [lam, i0, v0]
  have hnorm_sq : ‖ctmAggregate ⊤ {0, 1, 2} (fun _ ↦ 1) i0 (lam i0) msg‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, hc1]; norm_num
  nlinarith [hbound.trans hsup, norm_nonneg (ctmAggregate ⊤ {0, 1, 2} (fun _ ↦ 1) i0 (lam i0) msg)]

/-- Appendix A-B (`\label{aa2}`): `IOS` violates `PropertyTwo` even when `d = 1`. -/
theorem ios_not_propertyTwo :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
      (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (b : ↥H → ℕ),
      G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
      Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
      (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
      (∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i ∧
        2 * b i ≤ (G.neighborFinset i.1).card) ∧
      ¬ PropertyTwo (d := 1) G H (iosAggregate G H Etilde b) := by
  have hE_ds : avgMat (Fin 4) ∈ doublyStochastic ℝ (Fin 4) := by
    simp [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
      Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  refine ⟨⊤, inferInstance, {0, 1, 2}, avgMat (Fin 4), fun _ ↦ 1, top_fin4_connected,
    top_fin4_induce_connected, hE_ds, fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
      fun _ ↦ by simp⟩, fin4_benign_card_cond, fun hP2 ↦ ?_⟩
  let i0 : ↥({0, 1, 2} : Finset (Fin 4)) := ⟨0, by simp⟩
  let lam : ↥({0, 1, 2} : Finset (Fin 4)) → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 ![if j.1 = 0 then -9 else if j.1 = 1 then -5 else 10]
  let msg : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 ![if j = 0 then -9 else if j = 1 then -5 else if j = 2 then 10 else -20]
  have hbound := hP2 i0 lam msg fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp at hj <;> simp [msg, lam]
  have hsup : ((benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0).sup'
      ⟨i0, self_mem_benignClosedNbrs ⊤ {0, 1, 2} i0⟩ fun j ↦ ‖lam j‖) ≤ 10 :=
    Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ by
      fin_cases j <;> simp at hj <;> rw [norm_finOne] <;> simp [lam] <;> norm_num
  have hS0 : iosRetainedSet (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} (avgMat (Fin 4)) i0
      (lam i0) msg 0 = Finset.univ := by rw [iosRetainedSet_zero]; ext j; fin_cases j <;> simp
  have hμ0 : iosWeightedAvg (avgMat (Fin 4)) i0.1 (lam i0) msg Finset.univ = WithLp.toLp 2 ![-6] :=
    by ext k; fin_cases k; simp [iosWeightedAvg_def, Fin.sum_univ_four, lam, msg, i0]; norm_num
  have hS1 : iosRetainedSet (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} (avgMat (Fin 4)) i0
      (lam i0) msg 1 = {0, 1, 3} := by
    have hne : ((Finset.univ : Finset (Fin 4)).erase i0.1).Nonempty := ⟨1, by simp [i0]⟩
    rw [iosRetainedSet_succ, hS0]; simp only [hne, ↓reduceDIte, hμ0]
    set hex := Finset.exists_max_image ((Finset.univ : Finset (Fin 4)).erase i0.1)
      (fun j ↦ ‖msg j - WithLp.toLp 2 ![-6]‖) hne
    have hspec := Classical.choose_spec hex; generalize Classical.choose hex = jstar at hspec
    have hj_eq : jstar = 2 := by
      have h2 : 16 ≤ ‖msg jstar - WithLp.toLp 2 ![-6]‖ :=
        (by simp [norm_finOne, msg]; norm_num : ‖msg 2 - WithLp.toLp 2 ![-6]‖ = 16) ▸
          hspec.2 2 (by simp [i0])
      fin_cases jstar <;> dsimp only at hspec h2 ⊢
      · exact absurd hspec.1 (by simp [i0])
      · simp [norm_finOne, msg] at h2; norm_num at h2
      · rfl
      · simp [norm_finOne, msg] at h2; norm_num at h2
    rw [hj_eq]; ext x; fin_cases x <;> simp
  have hout : (iosAggregate ⊤ {0, 1, 2} (avgMat (Fin 4)) (fun _ ↦ 1) i0 (lam i0) msg).ofLp 0 =
      -(34 / 3) := by rw [iosAggregate_def, hS1, iosWeightedAvg_def]; simp [i0, lam, msg]; norm_num
  rw [norm_finOne, hout] at hbound; norm_num at hbound; linarith [hbound.trans hsup]

/-- Appendix A-B (`\label{aa2}`): `SCC` violates `PropertyTwo` even when `d = 1` and `τ` matches
`sccIdealThreshold`. -/
theorem scc_not_propertyTwo :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
      (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (τ : ↥H → ℝ),
      G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
      Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
      (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
      (∀ i : ↥H, 0 ≤ τ i) ∧
      (∃ lam : ↥H → EuclideanSpace ℝ (Fin 1),
        (∀ i : ↥H, τ i = sccIdealThreshold G H Etilde i lam) ∧
        ∃ (i : ↥H) (msg : Fin 4 → EuclideanSpace ℝ (Fin 1)),
          (∀ j : ↥H, msg j.1 = lam j) ∧
          ((benignClosedNbrs G H i).sup'
              ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j‖) <
            ‖sccAggregate G H Etilde τ i (lam i) msg‖) ∧
      ¬ PropertyTwo (d := 1) G H (sccAggregate G H Etilde τ) := by
  have hE_ds : sccCounterEtilde ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
      Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro u <;>
      first | (intro v; fin_cases u <;> fin_cases v <;> simp [sccCounterEtilde] <;> norm_num)
            | (fin_cases u <;> simp [sccCounterEtilde, Fin.sum_univ_four] <;> norm_num)
  have hE_pos : ∀ u v : Fin 4,
      0 < sccCounterEtilde u v ↔ (⊤ : SimpleGraph (Fin 4)).Adj u v ∨ u = v := fun u v ↦
    ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
      fun _ ↦ by fin_cases u <;> fin_cases v <;> simp [sccCounterEtilde]⟩
  let lam : ↥({0, 1, 2} : Finset (Fin 4)) → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 ![if j.1 = 0 then -1 else 1]
  let τ : ↥({0, 1, 2} : Finset (Fin 4)) → ℝ :=
    fun i ↦ sccIdealThreshold ⊤ {0, 1, 2} sccCounterEtilde i lam
  let i0 : ↥({0, 1, 2} : Finset (Fin 4)) := ⟨0, by simp⟩
  let msg : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ WithLp.toLp 2 ![if j = 0 then -1 else if j = 3 then 100 else 1]
  have hagree : ∀ j : ↥({0, 1, 2} : Finset (Fin 4)), msg j.1 = lam j := fun ⟨j, hj⟩ ↦ by
    fin_cases j <;> simp at hj <;> simp [msg, lam]
  have hsup : ((benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0).sup'
      ⟨i0, self_mem_benignClosedNbrs ⊤ {0, 1, 2} i0⟩ fun j ↦ ‖lam j‖) ≤ 1 :=
    Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ by fin_cases j <;> simp at hj <;> rw [norm_finOne] <;>
      simp [lam]
  have hτ0 : τ i0 = Real.sqrt 34 := by
    have hnum : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0,
        sccCounterEtilde i0.1 j.1 * ‖lam i0 - lam j‖ ^ 2 = 17 / 5 := by
      rw [show benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0 =
          {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} from by
        ext ⟨x, hx⟩; fin_cases x <;> simp at hx <;> simp [i0]]
      simp [norm_finOne, lam, i0, sccCounterEtilde]; norm_num
    have hden : (∑ j ∈ (⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1 with
        j ∉ ({0, 1, 2} : Finset (Fin 4)), sccCounterEtilde i0.1 j) = 1 / 10 := by
      rw [show ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1).filter
        (· ∉ ({0, 1, 2} : Finset (Fin 4))) = {3} from by decide]; simp [sccCounterEtilde, i0]
    simp only [τ, sccIdealThreshold_def, hnum, hden]; norm_num
  have hsq34 : 5 < Real.sqrt 34 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hc1 : clipVec (τ i0) (msg 1 - lam i0) = msg 1 - lam i0 :=
    clipVec_eq_self (by rw [hτ0, norm_finOne]; simp [msg, lam, i0]; norm_num; linarith)
  have hc3 : (clipVec (τ i0) (msg 3 - lam i0)).ofLp 0 = Real.sqrt 34 := by
    have hn3 : ‖msg 3 - lam i0‖ = 101 := by rw [norm_finOne]; simp [msg, lam, i0]; norm_num
    rw [clipVec_eq_smul (hτ0 ▸ Real.sqrt_nonneg _)
      (by rw [hτ0, hn3, Real.sqrt_lt' (by norm_num)]; norm_num), hτ0, hn3]
    simp [lam, msg, i0]; ring
  have hout : (sccAggregate ⊤ {0, 1, 2} sccCounterEtilde τ i0 (lam i0) msg).ofLp 0 =
      7 / 10 + (1 / 10) * Real.sqrt 34 := by
    rw [sccAggregate_def, top_fin4_nbr_zero,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton]
    have h21 : msg 2 - lam i0 = msg 1 - lam i0 := by simp [msg]
    rw [h21, hc1]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc3]
    simp [sccCounterEtilde, i0, lam, msg]; ring
  have hwit : ((benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) {0, 1, 2} i0).sup'
      ⟨i0, self_mem_benignClosedNbrs ⊤ {0, 1, 2} i0⟩ fun j ↦ ‖lam j‖) <
      ‖sccAggregate ⊤ {0, 1, 2} sccCounterEtilde τ i0 (lam i0) msg‖ :=
    hsup.trans_lt (by rw [norm_finOne, hout, abs_of_nonneg (by positivity)]; linarith)
  exact ⟨⊤, inferInstance, {0, 1, 2}, sccCounterEtilde, τ, top_fin4_connected,
    top_fin4_induce_connected, hE_ds, hE_pos, fun i ↦ sccIdealThreshold_nonneg _ _ _ i lam,
    ⟨lam, fun _ ↦ rfl, i0, msg, hagree, hwit⟩, fun hP2 ↦ hwit.not_ge (hP2 i0 lam msg hagree)⟩

end Counterexamples

/-! ### 6. Appendix A-D: `PropertyTwo` for Scalar `TM`/`CTM`, `SCC(ARC)`, and `IOS(ARC)` -/

section PropertyTwoTheorems

private theorem abs_list_sum_le {B : ℝ} :
    ∀ L : List ℝ, (∀ x ∈ L, |x| ≤ B) → |L.sum| ≤ (L.length : ℝ) * B
  | [], _ => by simp
  | a :: t, hL => by
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans ((add_le_add (hL a (by simp))
        (abs_list_sum_le t fun x hx ↦ hL x (by simp [hx]))).trans_eq (by ring))

/-- Appendix A-D (`\label{Definition2-CTM-scalar}`): in dimension `d = 1`, `CTM` (scalar `TM`)
satisfies `PropertyTwo` whenever `(N_i \ H).card ≤ b i` and `2 * b i ≤ N_i.card`. -/
theorem lemma_eleven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (b : ↥H → ℕ)
    (hb_byz : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_half : ∀ i : ↥H, 2 * b i ≤ (G.neighborFinset i.1).card) :
    PropertyTwo (d := 1) G H (ctmAggregate G H b) := by
  intro i lam msg hmsg
  let N := G.neighborFinset i.1; let f : V → ℝ := fun j ↦ (msg j).ofLp 0
  let B := (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun k ↦ ‖lam k‖
  have hf_benign : ∀ j ∈ N ∩ H, |f j| ≤ B := fun j hj ↦ by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hj
    rw [show f j = (lam ⟨j, hj.2⟩).ofLp 0 by simp [f, hmsg ⟨j, hj.2⟩], ← norm_finOne]
    exact Finset.le_sup' (fun k ↦ ‖lam k‖) ((mem_benignClosedNbrs G H i ⟨j, hj.2⟩).mpr (.inl hj.1))
  let L := tmSortedList N f; let U := tmRetainedList N (b i) f
  have hperm := tmSortedList_perm N f; have hnd : L.Nodup := (N.nodup_toList).perm hperm.symm
  have hlen : L.length = N.card := by rw [hperm.length_eq, Finset.length_toList]
  have hmem {t : List V} (ht : t.Sublist L) {x} (hx : x ∈ t) (hxH : x ∈ H) : x ∈ N ∩ H :=
    Finset.mem_inter.mpr ⟨Finset.mem_toList.mp (hperm.subset (ht.subset hx)), hxH⟩
  have hU_bound : ∀ j ∈ U, |f j| ≤ B := fun j hj ↦ by
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hj
    dsimp only [U, tmRetainedList] at hm_lt
    simp only [List.length_take, List.length_drop] at hm_lt
    let k := b i + m
    have hk_lt : k < L.length := by
      have hm1 : m < N.card - 2 * b i := lt_of_lt_of_le hm_lt (min_le_left _ _)
      rw [hlen]; have := hb_half i; omega
    have hk_eq : L[k] = j := by simpa [U, tmRetainedList, k] using hm_eq
    obtain ⟨j₂, hj₂_suf, hj₂H⟩ := exists_mem_H_of_sublist hperm hnd (List.drop_sublist k L)
      (by simp only [List.length_drop, hlen]; have := hb_half i; omega) (hb_byz i)
    obtain ⟨r₂, hr₂_lt, hr₂_eq⟩ := List.mem_iff_getElem.mp hj₂_suf
    obtain ⟨j₁, hj₁_pref, hj₁H⟩ := exists_mem_H_of_sublist hperm hnd
      (List.take_sublist (k + 1) L) (by simp only [List.length_take]; omega) (hb_byz i)
    obtain ⟨r₁, hr₁_lt, hr₁_eq⟩ := List.mem_iff_getElem.mp hj₁_pref
    have hr₂_bd : k + r₂ < L.length := by rw [List.length_drop] at hr₂_lt; omega
    have hr₁_bd : r₁ < k + 1 := by rw [List.length_take] at hr₁_lt; omega
    have hj₂_eq : L[k + r₂]'hr₂_bd = j₂ := by simpa [List.getElem_drop] using hr₂_eq
    have hj₁_eq : L[r₁]'(by omega) = j₁ := by simpa [List.getElem_take] using hr₁_eq
    have hj₂_le : f j ≤ f j₂ := by
      rw [← hk_eq, ← hj₂_eq]
      exact pairwise_rel_getElem_of_le (tmSortedList_pairwise N f) (fun _ ↦ le_rfl)
        hk_lt hr₂_bd (Nat.le_add_right k r₂)
    have hj₁_le : f j₁ ≤ f j := by
      rw [← hk_eq, ← hj₁_eq]
      exact pairwise_rel_getElem_of_le (tmSortedList_pairwise N f) (fun _ ↦ le_rfl)
        (by omega) hk_lt (by omega)
    exact abs_le.mpr
      ⟨(abs_le.mp (hf_benign j₁ (hmem (List.take_sublist _ _) hj₁_pref hj₁H))).1.trans hj₁_le,
        hj₂_le.trans (abs_le.mp (hf_benign j₂ (hmem (List.drop_sublist _ _) hj₂_suf hj₂H))).2⟩
  have hsum_abs : |(U.map f).sum| ≤ (U.length : ℝ) * B := by
    simpa [List.length_map] using abs_list_sum_le (U.map f) fun x hx ↦ by
      obtain ⟨j, hjU, rfl⟩ := List.mem_map.mp hx; exact hU_bound j hjU
  have hx0 : |(lam i).ofLp 0| ≤ B := by
    rw [← norm_finOne]; exact Finset.le_sup' (fun k ↦ ‖lam k‖) (self_mem_benignClosedNbrs G H i)
  have hden : (0 : ℝ) < 1 + (U.length : ℝ) := by positivity
  rw [norm_finOne, ctmAggregate_apply, tmAggregate_def, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  exact (abs_add_le _ _).trans ((add_le_add hx0 hsum_abs).trans_eq (by ring))

/-- Appendix A-D (`\label{Definition2-SCC}`): `SCC(ARC(·))` satisfies `PropertyTwo` in arbitrary
dimensions `d` when `Etilde ∈ Matrix.rowStochastic ℝ V`, `0 ≤ τ i`, and `(N_i \ H).card ≤ b i`. -/
theorem lemma_twelve {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (τ : ↥H → ℝ) (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hτ : ∀ i : ↥H, 0 ≤ τ i) (hb : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i) :
    PropertyTwo (d := d) G H (sccArcAggregate G H Etilde τ b) := by
  intro i lam msg hmsg
  let B := (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun k ↦ ‖lam k‖
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hself : ‖lam i‖ ≤ B := Finset.le_sup' (fun k ↦ ‖lam k‖) (self_mem_benignClosedNbrs G H i)
  have hweight_sum : Etilde i.1 i.1 + ∑ j ∈ G.neighborFinset i.1, Etilde i.1 j ≤ 1 := by
    rw [← Finset.sum_insert (G.notMem_neighborFinset_self i.1),
      ← (Matrix.mem_rowStochastic_iff_sum.mp hE).2 i.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hE_nn i.1 v
  rw [sccArcAggregate_def, sccAggregate_def]
  calc ‖Etilde i.1 i.1 • lam i + ∑ j ∈ G.neighborFinset i.1, Etilde i.1 j •
        (lam i + clipVec (τ i) (arcClip (G.neighborFinset i.1) (b i) msg j - lam i))‖
      ≤ Etilde i.1 i.1 * B + ∑ j ∈ G.neighborFinset i.1, Etilde i.1 j * B := (norm_add_le _ _).trans
        (add_le_add (by rw [norm_smul, Real.norm_of_nonneg (hE_nn _ _)]; exact
          mul_le_mul_of_nonneg_left hself (hE_nn _ _)) ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hE_nn _ _)]
            exact mul_le_mul_of_nonneg_left ((norm_add_clipVec_sub_le (hτ i) _ _).trans
              (max_le hself (arcClip_norm_le_max_benign (hb i) hmsg j))) (hE_nn _ _))))
    _ ≤ B := by
        rw [← Finset.sum_mul, ← add_mul]
        exact (mul_le_mul_of_nonneg_right hweight_sum ((norm_nonneg (lam i)).trans hself)).trans_eq
          (one_mul B)

/-- Appendix A-D (`\label{Definition2-IOS}`): `IOS(ARC(·))` satisfies `PropertyTwo` in arbitrary
dimensions `d` when `Etilde` has nonnegative entries and `(N_i \ H).card ≤ b i`. -/
theorem lemma_thirteen {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) (hE : ∀ u v : V, 0 ≤ Etilde u v)
    (hb : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i) :
    PropertyTwo (d := d) G H (iosArcAggregate G H Etilde b) := by
  intro i lam msg hmsg
  let B := (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun k ↦ ‖lam k‖
  have hself : ‖lam i‖ ≤ B := Finset.le_sup' (fun k ↦ ‖lam k‖) (self_mem_benignClosedNbrs G H i)
  let U := iosRetainedSet G H Etilde i (lam i) (arcClip (G.neighborFinset i.1) (b i) msg) (b i)
  let Sw := ∑ j ∈ U, Etilde i.1 j
  have hSw_nn : 0 ≤ Sw := Finset.sum_nonneg fun j _ ↦ hE i.1 j
  rw [iosArcAggregate_def, iosAggregate_def, iosWeightedAvg_def]
  change ‖Sw⁻¹ • ∑ j ∈ U, Etilde i.1 j •
    (if j = i.1 then lam i else arcClip (G.neighborFinset i.1) (b i) msg j)‖ ≤ B
  rcases eq_or_lt_of_le hSw_nn with hSw0 | hSw_pos
  · rw [← hSw0, _root_.inv_zero, zero_smul, norm_zero]; exact (norm_nonneg (lam i)).trans hself
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hSw_pos).le]
    calc Sw⁻¹ * ‖∑ j ∈ U, Etilde i.1 j •
          (if j = i.1 then lam i else arcClip (G.neighborFinset i.1) (b i) msg j)‖
        ≤ Sw⁻¹ * ∑ j ∈ U, Etilde i.1 j * B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hE i.1 j)]; refine mul_le_mul_of_nonneg_left ?_
              (hE i.1 j); split_ifs; exacts [hself, arcClip_norm_le_max_benign (hb i) hmsg j]))
            (inv_pos.mpr hSw_pos).le
      _ = B := by rw [← Finset.sum_mul]; exact inv_mul_cancel_left₀ hSw_pos.ne' B

end PropertyTwoTheorems

end Papers.arxiv_2508_08658
