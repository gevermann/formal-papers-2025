module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02415.N3BLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 2.3: Claim II and Lemma 7 (`lem:dt3`)

This module proves Claim II (`|N_pos| = |M ∪ S₀| + 1 → (R_nodes \ (b(N_p) ∪ M ∪ S₀)).Nonempty`)
and combines it with `N3BSetup` and `N3BLemmas` to establish Lemma 7 (`lem:dt3`) of Fujimaru and
Inenaga (*On the sensitivity of CDAWG-grammars*, arXiv:2503.02415).

## Main results

* `SingleEdit.card_N3B_le_card_rightNodes`: `e.IsCanonical → e.N3B.card ≤ e.rightNodes.card`.
* `SingleEdit.card_N3B_le_card_maximalRepeat`:
  `e.IsCanonical → e.N3B.card ≤ (maximalRepeatSet e.orig).card`.
* `SingleEdit.lem_dt3`:
  `e.IsCanonical → ∑ x ∈ e.N3B, outDeg e.edited x ≤ 2 * (maximalRepeatSet e.orig).card`.
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

namespace SingleEdit

/-! ## Shared Helpers for Claim II -/

private theorem not_mem_bNp_of_lt_kR [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    {r : ℕ} {u : List α} (hu : u ∈ e.Npos) (hlt : e.qp + r < e.kR u) :
    r ∉ e.Np.image e.bVal := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨z, hz, rfl⟩
  have hdom := Np_dominates_Npos hcan hz hu
  have hge := bVal_ge_sub_qp hz
  omega

private theorem no_s0_eq_Ashort_of_kR_le [DecidableEq α] {e : SingleEdit α} {x xt w : List α}
    (hx : x ∈ e.Ashort.erase xt) (hxt : xt ∈ e.Ashort) (hj : e.j0 x < e.j0 xt)
    (hw : w ∈ e.Npos) (hkRw : e.kR w ≤ e.kR xt) (hs0 : e.s0Val w = e.s0Val x) : False := by
  have hxA := (Finset.mem_erase.mp hx).2
  have hxN := (Finset.mem_sdiff.mp hxA).1
  have hk0 : e.k0 w = e.k0 x := by have := k0_sub_p_eq hw; have := k0_sub_p_eq hxN; omega
  rcases lt_or_eq_of_le hkRw with hlt | heq
  · exact lem3_no_k0_eq_Ashort_of_kR_lt hxA hxt hj hw hk0 hlt
  · exact lem4_no_k0_eq_Ashort_of_kR_eq hxA hxt hj hw hk0 heq

/-! ## Claim II — Case 2 (`0 ∈ M`) -/

private theorem rem_rightNode_case2 [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    (hqp : e.qp = e.p + 1) (h0M : 0 ∈ e.Mset) {xt : List α} (hxt : xt ∈ e.Ashort) :
    (e.rightNodes \ (e.Np.image e.bVal ∪ (e.Mset ∪ e.S0set))).Nonempty := by
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  obtain ⟨u₀, hu₀A, ha0⟩ := exists_Along_of_mem_Mset h0M
  have hu₀ := (Finset.mem_filter.mp hu₀A).1
  have hsu0 : e.shift u₀ = 1 := by have := shift_eq_aVal_add hu₀; omega
  have hku0 := k0_add_shift (mem_Npos_props hu₀).1
  have hkRu0_lt := kR_lt_edited_len (mem_Npos_props hu₀).1
  have hqp_lt_kRu0 : e.qp < e.kR u₀ := by have := (mem_Npos_props hu₀).2.1; omega
  set r := e.kR u₀ - e.qp
  have hr_pos : 0 < r := by omega
  have hr_lt : r < e.right.length := by have := e.qp_add_right_eq_edited; omega
  have hp_lt_k0u0 : e.p < e.k0 u₀ := (Finset.mem_filter.mp hu₀).2
  set c := e.edited[e.p]'(by omega)
  have hper1 : HasPeriod ((e.edited.drop (e.j0 u₀)).take (e.kR u₀ - e.j0 u₀)) 1 :=
    hsu0 ▸ hasPeriod_slice_of_mem_N3B (mem_Npos_props hu₀).1 le_rfl le_rfl
  have hp_ge_j0u0 : e.j0 u₀ ≤ e.p := by
    have := (crossing_jR (mem_Npos_props hu₀).1).1; have := j0_lt_jR (mem_Npos_props hu₀).1
    have := shift_eq e u₀; omega
  have hall_c : ∀ i, e.j0 u₀ ≤ i → (hi2 : i < e.kR u₀) → e.edited[i]'(by omega) = c := by
    have h0 : ∀ t (ht : t < e.kR u₀ - e.j0 u₀),
        e.edited[e.j0 u₀ + t]'(by omega) = e.edited[e.j0 u₀]'(by omega) := by
      intro t ht
      have hm := hasPeriod_mul hper1 t 0 (by rw [List.length_take, List.length_drop]; omega)
      simp only [List.getElem_take, List.getElem_drop, zero_add, mul_one, add_zero] at hm
      exact hm.symm
    have hcp : e.edited[e.j0 u₀]'(by omega) = c := by
      have := h0 (e.p - e.j0 u₀) (by omega)
      have hA : e.edited[e.j0 u₀ + (e.p - e.j0 u₀)]'(by omega) = c := by congr 1; omega
      exact this.symm.trans hA
    intro i hi1 hi2
    have := h0 (i - e.j0 u₀) (by omega)
    have hA : e.edited[e.j0 u₀ + (i - e.j0 u₀)]'(by omega) = e.edited[i]'(by omega) := by
      congr 1; omega
    exact hA.symm.trans (this.trans hcp)
  have hu0_rep : u₀ = List.replicate u₀.length c := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    rw [List.getElem_replicate, ← occursAt_getElem (occursAt_j0 (mem_Npos_props hu₀).1) i hi1]
    exact hall_c (e.j0 u₀ + i) (Nat.le_add_right _ _) (by have := k0_eq e u₀; omega)
  have hc_ne_cR : c ≠ e.edited[e.kR u₀]'hkRu0_lt := by
    have h1 : e.edited[e.k0 u₀]'(k0_lt_edited_len (mem_Npos_props hu₀).1) = c :=
      hall_c (e.k0 u₀) (by have := k0_eq e u₀; omega) (by omega)
    rw [← h1]; exact c0_ne_cR (mem_Npos_props hu₀).1
  have hR_rep : e.right.take r = List.replicate r c := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    have hi_lt : i < r := by simpa [List.length_take_of_le (le_of_lt hr_lt)] using hi1
    rw [List.getElem_take, List.getElem_replicate, ← edited_getElem_eq_right (by omega)]
    exact hall_c (e.qp + i) (by have := (crossing_j0 (mem_Npos_props hu₀).1).1; omega) (by omega)
  have hprev_u0 : ∀ hpos : 0 < e.j0 u₀, e.edited[e.j0 u₀ - 1]'(by omega) ≠ c := by
    intro hpos heq
    have hocc_prev : OccursAt e.edited u₀ (e.j0 u₀ - 1) := by
      refine ⟨by have := (occursAt_j0 (mem_Npos_props hu₀).1).1; omega, ?_⟩
      apply List.ext_getElem (by simp; have := (occursAt_j0 (mem_Npos_props hu₀).1).1; omega)
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_drop,
        ← occursAt_getElem (occursAt_j0 (mem_Npos_props hu₀).1) i hi2]
      have hR' := hall_c (e.j0 u₀ + i) (Nat.le_add_right _ _) (by have := k0_eq e u₀; omega)
      rw [hR']
      by_cases hi0 : i = 0
      · subst hi0; simpa using heq
      · exact hall_c (e.j0 u₀ - 1 + i) (by omega) (by have := k0_eq e u₀; omega)
    have hmem : e.j0 u₀ - 1 ∈ e.crossingBegPos u₀ :=
      Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_prev,
        by have := (crossing_j0 (mem_Npos_props hu₀).1).1; omega,
        by have := (mem_Npos_props hu₀).2.1; have := k0_eq e u₀; omega⟩
    have := j0_le_of_mem_crossing hmem; omega
  have hkill_xt_gt_j0u0 : e.kR xt ≤ e.kR u₀ → e.j0 u₀ < e.j0 xt → False := by
    intro hkR_le hj_lt
    have hocc_prev : OccursAt e.edited xt (e.j0 xt - 1) := by
      refine ⟨by have := (occursAt_j0 (mem_Npos_props hxtN).1).1; omega, ?_⟩
      apply List.ext_getElem (by simp; have := (occursAt_j0 (mem_Npos_props hxtN).1).1; omega)
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_drop,
        ← occursAt_getElem (occursAt_j0 (mem_Npos_props hxtN).1) i hi2]
      have hkt := k0_add_shift (mem_Npos_props hxtN).1
      have hst := shift_pos (mem_Npos_props hxtN).1
      have hA := hall_c (e.j0 xt - 1 + i) (by omega) (by have := k0_eq e xt; omega)
      have hB := hall_c (e.j0 xt + i) (by omega) (by have := k0_eq e xt; omega)
      exact hA.trans hB.symm
    have hmem : e.j0 xt - 1 ∈ e.crossingBegPos xt :=
      Finset.mem_filter.mpr ⟨mem_begPos.mpr hocc_prev,
        by have := (crossing_j0 (mem_Npos_props hxtN).1).1; omega,
        by have := (mem_Npos_props hxtN).2.1; have := k0_eq e xt; omega⟩
    have := j0_le_of_mem_crossing hmem; omega
  obtain ⟨yt, hyt, hat, hlt_t⟩ := Ashort_partner hxt
  have hytN := (Finset.mem_filter.mp hyt).1
  have hPt := shiftClass_pair_props hxtN hytN hat hlt_t
  have hkRu0_lt_kRxt : e.kR u₀ < e.kR xt := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have h3 := (j0_gt_sub_shift_of_kR_lt hxtN hu₀ hlt).2.2
      have := (mem_Npos_props hxtN).2.1
      have := k0_add_shift (mem_Npos_props hxtN).1
      have := shift_pos (mem_Npos_props hxtN).1; omega
    · have hst_ge2 : 2 ≤ e.shift xt := by
        by_contra hlt2
        have hs1 : e.shift xt = 1 := by have := shift_pos (mem_Npos_props hxtN).1; omega
        have ha_xt0 : e.aVal xt = 0 := by rw [aVal_eq, hs1, hqp]; omega
        have hy_eq : yt = u₀ := Along_aVal_injOn e hyt hu₀A (hat.symm.trans (ha_xt0.trans ha0.symm))
        exact hkill_xt_gt_j0u0 (le_of_eq heq) (hy_eq ▸ hPt.1)
      by_cases hj : e.j0 u₀ < e.j0 xt
      · exact hkill_xt_gt_j0u0 (le_of_eq heq) hj
      · have hs_yt : e.shift yt = e.shift xt := by
          have := shift_eq_aVal_add hxtN; have := shift_eq_aVal_add hytN; omega
        have hkyt := k0_add_shift (mem_Npos_props hytN).1
        have hk0yt_ge := (mem_Npos_props hytN).2.1
        have hsh := edited_getElem_add_shift (mem_Npos_props hytN).1 (i := e.j0 u₀ - 1)
          (by omega) (by omega) (by omega) (by omega)
        exact hprev_u0 (by omega) (hsh.trans (hall_c _ (by omega) (by omega)))
  have hL := j0_gt_sub_shift_of_kR_lt hu₀ hxtN hkRu0_lt_kRxt
  -- Show `c^{r + 1} <:+: e.orig`, hence `r ∈ e.rightNodes`.
  have hcr1_orig : List.replicate (r + 1) c <:+: e.orig := by
    have hcr1_at_p : OccursAt e.edited (List.replicate (r + 1) c) e.p := by
      refine ⟨by simp; omega, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      exact hall_c (e.p + i) (by omega) (by simp at hi2; omega)
    by_cases h1 : e.kR u₀ ≤ e.k0 xt
    · exact (infix_of_occursAt_sub hcr1_at_p (occursAt_j0 (mem_Npos_props hxtN).1)
        (by omega) (by have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
    · by_cases h2 : e.jR xt ≤ e.p
      · have hsh := occursAt_sub_shift_of_mem_N3B (mem_Npos_props hxtN).1 hcr1_at_p h2
          (by simp; omega)
        have hkt := k0_add_shift (mem_Npos_props hxtN).1
        have hjxt := j0_lt_jR (mem_Npos_props hxtN).1
        have hshxt := shift_eq e xt
        exact (infix_of_occursAt_sub hsh (occursAt_j0 (mem_Npos_props hxtN).1)
          (by omega) (by have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
      · have hjRxt_eq : e.jR xt = e.qp := by
          have := (crossing_jR (mem_Npos_props hxtN).1).1; omega
        have hj0xt_pos : 0 < e.j0 xt := by omega
        have hsh_eq : e.shift xt = e.shift yt := by
          have := shift_eq_aVal_add hxtN; have := shift_eq_aVal_add hytN; omega
        have hprev_xt_c : e.edited[e.j0 xt - 1]'(by omega) = c := by
          have hjxt := j0_lt_jR (mem_Npos_props hxtN).1
          have hshxt := shift_eq e xt
          have hk0yt_ge := (mem_Npos_props hytN).2.1
          have hA := edited_getElem_add_shift (mem_Npos_props hytN).1 (i := e.j0 xt - 1)
            (by omega) (by have := k0_eq e xt; omega) (by omega) (by omega)
          have heq : e.j0 xt - 1 + e.shift yt = e.p := by omega
          simpa [heq] using hA
        have hst_ge : e.kR u₀ ≤ e.j0 u₀ - 1 + e.shift xt := by
          by_contra hlt_s
          have hsh := edited_getElem_add_shift (mem_Npos_props hxtN).1 (i := e.j0 u₀ - 1)
            (by omega) (by have := (mem_Npos_props hxtN).2.1; omega) (by omega) (by omega)
          have hst_ge2 : 2 ≤ e.shift xt := by
            by_contra hlt2
            have hs1 : e.shift xt = 1 := by have := shift_pos (mem_Npos_props hxtN).1; omega
            have ha0' : e.aVal xt = 0 := by rw [aVal_eq, hs1, hqp]; omega
            have := (k0_eq_of_aVal_eq hxtN hu₀ (ha0'.trans ha0.symm)).2; omega
          exact hprev_u0 (by omega) (hsh.trans (hall_c _ (by omega) (by omega)))
        have hend_le_p : e.j0 xt + r ≤ e.p := by
          have := j0_lt_jR (mem_Npos_props hxtN).1; have := shift_eq e xt; omega
        have hRr_at_j0 : OccursAt e.edited (List.replicate r c) (e.j0 xt) := by
          have h1' : OccursAt e.edited (List.replicate r c) e.qp := by
            rw [← hR_rep]
            refine ⟨by simp [List.length_take_of_le (le_of_lt hr_lt)]
                       have := e.qp_add_right_eq_edited; omega,
              by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hr_lt)]⟩
          have h2' := occursAt_sub_shift_of_mem_N3B (mem_Npos_props hxtN).1 h1'
            (le_of_eq hjRxt_eq) (by simp; omega)
          have heq : e.qp - e.shift xt = e.j0 xt := by
            have := j0_lt_jR (mem_Npos_props hxtN).1; have := shift_eq e xt; omega
          rwa [heq] at h2'
        have hcr1_ed : OccursAt e.edited (List.replicate (r + 1) c) (e.j0 xt - 1) := by
          rw [List.replicate_succ]
          have ho : OccursAt e.edited (List.replicate r c) (e.j0 xt - 1 + 1) := by
            simpa [Nat.sub_add_cancel hj0xt_pos] using hRr_at_j0
          exact occursAt_cons_iff.mpr ⟨ho, by omega, hprev_xt_c⟩
        exact infix_iff_exists_occursAt.mpr
          ⟨e.j0 xt - 1, occursAt_orig_of_left hcr1_ed (by simp; omega)⟩
  have hr_mem_R : r ∈ e.rightNodes := by
    rw [mem_rightNodes]
    refine ⟨hr_lt, (List.take_prefix r e.right).isInfix.trans e.right_infix_orig,
      Or.inl (two_le_card_rightExts_iff.mpr ⟨c, e.edited[e.kR u₀]'hkRu0_lt, hc_ne_cR, ?_, ?_⟩)⟩
    · rw [hR_rep, ← List.replicate_succ']; exact hcr1_orig
    · have hRm_qp : OccursAt e.edited (e.right.take r) e.qp :=
        ⟨by simp [List.length_take_of_le (le_of_lt hr_lt)]; have := e.qp_add_right_eq_edited; omega,
         by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hr_lt)]⟩
      have hocc_ed : OccursAt e.edited (e.right.take r ++ [e.edited[e.kR u₀]'hkRu0_lt]) e.qp :=
        occursAt_append_singleton_iff.mpr ⟨hRm_qp, (by
          rw [List.length_take_of_le (le_of_lt hr_lt)]
          exact ⟨by omega, by congr 1; omega⟩)⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc_ed le_rfl⟩
  refine ⟨r, Finset.mem_sdiff.mpr ⟨hr_mem_R, ?_⟩⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with hbp | hms
  · exact not_mem_bNp_of_lt_kR hcan hxtN (by omega) hbp
  · rcases Finset.mem_union.mp hms with hM | hS0
    · rcases Finset.mem_image.mp hM with ⟨w, hw, har⟩
      have hsw : e.shift w = r + 1 := by have := shift_eq_aVal_add hw; omega
      have hp_lt := (Finset.mem_filter.mp hw).2
      have hj0w : e.j0 w ≤ e.p := by
        have := (crossing_jR (mem_Npos_props hw).1).1; have := j0_lt_jR (mem_Npos_props hw).1
        have := shift_eq e w; omega
      have hsh := edited_getElem_add_shift (mem_Npos_props hw).1 (i := e.p) hj0w hp_lt
        (by omega) (by omega)
      have heq : e.p + e.shift w = e.kR u₀ := by omega
      exact hc_ne_cR (by simpa [c, heq] using hsh)
    · rcases Finset.mem_image.mp hS0 with ⟨w, hw, hs0w⟩
      have hk0w : e.k0 w = e.kR u₀ := by have := k0_sub_p_eq hw; omega
      have hkw := k0_add_shift (mem_Npos_props hw).1
      have hsw := shift_pos (mem_Npos_props hw).1
      have hLw := j0_gt_sub_shift_of_kR_lt hu₀ hw (by omega)
      have hrep_u0 : OccursAt e.edited (List.replicate (u₀.length + 1) c) (e.j0 u₀) := by
        refine ⟨by have := k0_eq e u₀; simp; omega, ?_⟩
        apply List.ext_getElem (by simp; have := k0_eq e u₀; omega)
        intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
        exact hall_c (e.j0 u₀ + i) (Nat.le_add_right _ _)
          (by have := k0_eq e u₀; simp at hi2; omega)
      have hrep_sh : OccursAt e.edited (List.replicate (u₀.length + 1) c) (e.j0 u₀ + e.shift w) :=
        occursAt_shift_of_mem_N3B (mem_Npos_props hw).1 hrep_u0 (le_of_lt hLw.2.1)
          (by have := k0_eq e u₀; simp; omega)
      by_cases hle : e.j0 u₀ + e.shift w ≤ e.kR u₀
      · have hch := occursAt_getElem hrep_sh (e.kR u₀ - (e.j0 u₀ + e.shift w))
          (by have := k0_eq e u₀; simp; omega)
        rw [List.getElem_replicate] at hch
        have hget : e.edited[e.j0 u₀ + e.shift w + (e.kR u₀ - (e.j0 u₀ + e.shift w))]'(by omega) =
            e.edited[e.kR u₀]'hkRu0_lt := by congr 1; omega
        exact hc_ne_cR (hch.symm.trans hget)
      · exact replicate_succ_not_infix_orig_of_not_rightMax
          (length_pos_of_mem_N3B (mem_Npos_props hu₀).1)
          (mem_N3B_props (mem_Npos_props hu₀).1).2.2.1
          hu0_rep (infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hrep_sh (by omega)⟩)

/-! ## Claim II — Case 3α (`0 ∉ M`, `s₀(x_t) ∈ M`) -/

private theorem rem_rightNode_case3a [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    (hqp : e.qp = e.p + 1) (h0M : 0 ∉ e.Mset) {xt x₂ : List α}
    (hxt : xt ∈ e.Ashort) (hx₂ : x₂ ∈ e.Ashort.erase xt) (hs0_x2 : e.s0Val x₂ = 0)
    (hj_lt : ∀ x ∈ e.Ashort.erase xt, e.j0 x < e.j0 xt)
    (hphi_surj : ∀ y ∈ e.S0set \ e.Mset, ∃ x ∈ e.Ashort.erase xt, e.phi x = y)
    (htm : e.s0Val xt ∈ e.Mset) :
    (e.rightNodes \ (e.Np.image e.bVal ∪ (e.Mset ∪ e.S0set))).Nonempty := by
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  have hx₂A := (Finset.mem_erase.mp hx₂).2
  have hx₂N := (Finset.mem_sdiff.mp hx₂A).1
  have hk0_x2 : e.k0 x₂ = e.qp := by have := k0_sub_p_eq hx₂N; omega
  have hmono_x2 := Ashort_mono hx₂A hxt (hj_lt x₂ hx₂)
  rcases longRep_spec htm with ⟨hwtA, hawt⟩
  set wt := e.longRep (e.s0Val xt)
  have hwt := (Finset.mem_filter.mp hwtA).1
  set m := e.s0Val xt
  have hm_pos : 0 < m := by omega
  have hswt : e.shift wt = m + 1 := by have := shift_eq_aVal_add hwt; omega
  have hk0t : e.k0 xt = e.qp + m := k0_sub_p_eq hxtN
  have hkwt := k0_add_shift (mem_Npos_props hwt).1
  have hkt := k0_add_shift (mem_Npos_props hxtN).1
  have hst_ge2 : 2 ≤ e.shift xt := by
    by_contra hlt
    have hs1 : e.shift xt = 1 := by have := shift_pos (mem_Npos_props hxtN).1; omega
    have ha0 : e.aVal xt = 0 := by rw [aVal_eq, hs1, hqp]; omega
    exact h0M (ha0 ▸ Finset.mem_image_of_mem e.aVal hxtN)
  have hkRwt_le : e.kR wt ≤ e.kR xt := kR_le_of_aVal_eq_s0Val hxtN hwt hawt
  have hk0wt_gt : e.qp < e.k0 wt := by
    by_contra hle
    have hk0wt_eq : e.k0 wt = e.qp := by have := (mem_Npos_props hwt).2.1; omega
    have hkRwt_lt : e.kR wt < e.kR xt := by omega
    have hL1 := j0_gt_sub_shift_of_kR_lt hwt hxtN hkRwt_lt
    have hL2 := j0_gt_sub_shift_of_kR_lt hwt hx₂N (hkRwt_lt.trans hmono_x2.2.1)
    obtain ⟨yt, hyt, hat, hlt_t⟩ := Ashort_partner hxt
    have hPt := shiftClass_pair_props hxtN (Finset.mem_filter.mp hyt).1 hat hlt_t
    have hocc1 : OccursAt e.edited
        (wt ++ [e.edited[e.k0 wt]'(k0_lt_edited_len (mem_Npos_props hwt).1)]) (e.j0 wt) :=
      occursAt_append_singleton_iff.mpr
        ⟨occursAt_j0 (mem_Npos_props hwt).1, k0_lt_edited_len (mem_Npos_props hwt).1, rfl⟩
    have he1 : (wt ++ [e.edited[e.k0 wt]'(k0_lt_edited_len (mem_Npos_props hwt).1)]) <:+: e.orig :=
      (infix_of_occursAt_sub hocc1 (occursAt_j0 (mem_Npos_props hxtN).1) (le_of_lt hL1.2.1)
        (by have := k0_eq e wt; have := k0_eq e xt; simp; omega)).trans hPt.2.2.2.1
    have hwt_sh : OccursAt e.edited wt (e.j0 wt + e.shift x₂) :=
      occursAt_shift_of_mem_N3B (mem_Npos_props hx₂N).1 (occursAt_j0 (mem_Npos_props hwt).1)
        (le_of_lt hL2.2.1) (by have := k0_eq e wt; omega)
    have he2 : (wt ++
        [e.edited[e.kR x₂]'(kR_lt_edited_len (mem_Npos_props hx₂N).1)]) <:+: e.orig := by
      have hkx2 := k0_add_shift (mem_Npos_props hx₂N).1
      have hocc : OccursAt e.edited
          (wt ++ [e.edited[e.kR x₂]'(kR_lt_edited_len (mem_Npos_props hx₂N).1)])
          (e.j0 wt + e.shift x₂) :=
        occursAt_append_singleton_iff.mpr ⟨hwt_sh, (by
          have heq : e.j0 wt + e.shift x₂ + wt.length = e.kR x₂ := by have := k0_eq e wt; omega
          exact ⟨by have := kR_lt_edited_len (mem_Npos_props hx₂N).1; omega, by congr 1⟩)⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc (by have := hL2.1; omega)⟩
    have hne : e.edited[e.k0 wt]'(k0_lt_edited_len (mem_Npos_props hwt).1) ≠
        e.edited[e.kR x₂]'(kR_lt_edited_len (mem_Npos_props hx₂N).1) := by
      have h1 : e.edited[e.k0 wt]'(k0_lt_edited_len (mem_Npos_props hwt).1) =
          e.edited[e.k0 x₂]'(k0_lt_edited_len (mem_Npos_props hx₂N).1) := by congr 1; omega
      rw [h1]; exact c0_ne_cR (mem_Npos_props hx₂N).1
    exact (mem_N3B_props (mem_Npos_props hwt).1).2.2.1
      ⟨(List.prefix_append wt _).isInfix.trans he1,
        Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, hne, he1, he2⟩)⟩
  have hm1_lt_R : m + 1 < e.right.length := by
    have := kR_lt_edited_len (mem_Npos_props hwt).1; have := e.qp_add_right_eq_edited; omega
  have hm1_mem_R : m + 1 ∈ e.rightNodes := by
    have hRm1_qp : OccursAt e.edited (e.right.take (m + 1)) e.qp :=
      ⟨by simp [List.length_take_of_le (le_of_lt hm1_lt_R)]
          have := e.qp_add_right_eq_edited; omega,
       by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hm1_lt_R)]⟩
    have hRm1_pm : OccursAt e.edited (e.right.take (m + 1)) (e.p - m) := by
      have h := occursAt_sub_shift_of_mem_N3B (mem_Npos_props hwt).1 hRm1_qp
        (crossing_jR (mem_Npos_props hwt).1).1
        (by rw [List.length_take_of_le (le_of_lt hm1_lt_R)]; omega)
      have heq : e.qp - e.shift wt = e.p - m := by omega
      rwa [heq] at h
    have hLx2 := j0_gt_sub_shift_of_kR_lt hxtN hx₂N hmono_x2.2.1
    have hsx2_gt : m + 2 < e.shift x₂ := by
      have := (crossing_jR (mem_Npos_props hxtN).1).1; have := j0_lt_jR (mem_Npos_props hxtN).1
      have := shift_eq e xt; omega
    have hj0x2_le : e.j0 x₂ ≤ e.p - m := by
      have := (crossing_jR (mem_Npos_props hx₂N).1).1; have := j0_lt_jR (mem_Npos_props hx₂N).1
      have := shift_eq e x₂; omega
    have hm_le_p : m ≤ e.p := by
      have := (crossing_jR (mem_Npos_props hwt).1).1; have := j0_lt_jR (mem_Npos_props hwt).1
      have := shift_eq e wt; omega
    have hRm1_sh : OccursAt e.edited (e.right.take (m + 1)) (e.p - m + e.shift x₂) :=
      occursAt_shift_of_mem_N3B (mem_Npos_props hx₂N).1 hRm1_pm hj0x2_le
        (by rw [List.length_take_of_le (le_of_lt hm1_lt_R)]; omega)
    have h1 : (e.right.take (m + 1) ++
        [e.edited[e.k0 x₂]'(k0_lt_edited_len (mem_Npos_props hx₂N).1)]) <:+: e.orig := by
      have hch : e.edited[e.qp + (m + 1)]'(by have := e.qp_add_right_eq_edited; omega) =
          e.edited[e.k0 x₂]'(k0_lt_edited_len (mem_Npos_props hx₂N).1) := by
        have h := edited_getElem_add_shift (mem_Npos_props hwt).1 (i := e.qp)
          (crossing_j0 (mem_Npos_props hwt).1).1 hk0wt_gt
          (by have := e.qp_add_right_eq_edited; omega) (by have := e.qp_add_right_eq_edited; omega)
        have hA : e.edited[e.qp + (m + 1)]'(by have := e.qp_add_right_eq_edited; omega) =
            e.edited[e.qp + e.shift wt]'(by have := e.qp_add_right_eq_edited; omega) := by
          congr 1; omega
        have hB : e.edited[e.qp]'(by have := e.qp_add_right_eq_edited; omega) =
            e.edited[e.k0 x₂]'(k0_lt_edited_len (mem_Npos_props hx₂N).1) := by congr 1; omega
        exact hA.trans (h.symm.trans hB)
      have hocc := occursAt_append_singleton_iff.mpr ⟨hRm1_qp, (by
        rw [List.length_take_of_le (le_of_lt hm1_lt_R)]
        exact ⟨by have := e.qp_add_right_eq_edited; omega, hch⟩)⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc le_rfl⟩
    have h2 : (e.right.take (m + 1) ++
        [e.edited[e.kR x₂]'(kR_lt_edited_len (mem_Npos_props hx₂N).1)]) <:+: e.orig := by
      have hkx2 := k0_add_shift (mem_Npos_props hx₂N).1
      have hocc : OccursAt e.edited (e.right.take (m + 1) ++
          [e.edited[e.kR x₂]'(kR_lt_edited_len (mem_Npos_props hx₂N).1)])
          (e.p - m + e.shift x₂) := by
        rw [occursAt_append_singleton_iff, List.length_take_of_le (le_of_lt hm1_lt_R)]
        have heq : e.p - m + e.shift x₂ + (m + 1) = e.kR x₂ := by omega
        exact ⟨hRm1_sh, by have := kR_lt_edited_len (mem_Npos_props hx₂N).1; omega, by congr 1⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc (by omega)⟩
    rw [mem_rightNodes]
    exact ⟨hm1_lt_R, (List.take_prefix (m + 1) e.right).isInfix.trans e.right_infix_orig,
      Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, c0_ne_cR (mem_Npos_props hx₂N).1, h1, h2⟩)⟩
  refine ⟨m + 1, Finset.mem_sdiff.mpr ⟨hm1_mem_R, ?_⟩⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with hbp | hms
  · exact not_mem_bNp_of_lt_kR hcan hxtN (by omega) hbp
  · rcases Finset.mem_union.mp hms with hM | hS0
    · exact cor5a_no_consec_M hqp h0M htm hM
    · have hm1_nM : m + 1 ∉ e.Mset := cor5a_no_consec_M hqp h0M htm
      obtain ⟨x', hx', hphi'⟩ := hphi_surj (m + 1) (Finset.mem_sdiff.mpr ⟨hS0, hm1_nM⟩)
      have hm' : e.s0Val x' ∈ e.Mset := by
        by_contra hnm'; rw [phi_eq_of_not_mem_Mset hnm'] at hphi'
        have := (Ashort_mono (Finset.mem_erase.mp hx').2 hxt (hj_lt x' hx')).2.2.2; omega
      rw [phi_eq_of_mem_Mset hm'] at hphi'
      rcases longRep_spec hm' with ⟨hw'A, haw'⟩
      set w' := e.longRep (e.s0Val x')
      have hw' := (Finset.mem_filter.mp hw'A).1
      have hk0w' : e.k0 w' = e.qp + m + 1 := by have := k0_sub_p_eq hw'; omega
      have hsw' : e.shift w' = e.s0Val x' + 1 := by have := shift_eq_aVal_add hw'; omega
      have hkw' := k0_add_shift (mem_Npos_props hw').1
      have hmono' := Ashort_mono (Finset.mem_erase.mp hx').2 hxt (hj_lt x' hx')
      have hkR_eq : e.kR wt = e.kR w' := by
        have h1 : e.kR w' ≤ e.kR wt := by
          by_contra hgt; push Not at hgt
          have h3 := (j0_gt_sub_shift_of_kR_lt hwt hw' hgt).2.2
          have := (mem_Npos_props hwt).2.1; omega
        have h2 : e.kR wt ≤ e.kR w' := by
          by_contra hgt; push Not at hgt
          have h3 := (j0_gt_sub_shift_of_kR_lt hw' hwt hgt).2.2
          have := shift_pos (mem_Npos_props hw').1; omega
        omega
      have hs0wt_eq : e.s0Val wt = e.s0Val x' + 1 := by have := k0_sub_p_eq hwt; omega
      have hs0wt_nM : e.s0Val wt ∉ e.Mset := hs0wt_eq ▸ cor5a_no_consec_M hqp h0M hm'
      obtain ⟨x'', hx'', hphi''⟩ := hphi_surj (e.s0Val wt)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem e.s0Val hwt, hs0wt_nM⟩)
      by_cases hm'' : e.s0Val x'' ∈ e.Mset
      · rw [phi_eq_of_mem_Mset hm''] at hphi''
        rcases longRep_spec hm'' with ⟨hw''A, haw''⟩
        set w'' := e.longRep (e.s0Val x'')
        have hw'' := (Finset.mem_filter.mp hw''A).1
        have hk0w'' : e.k0 w'' = e.k0 wt := by
          have := k0_sub_p_eq hw''; have := k0_sub_p_eq hwt; omega
        have hsw'' : e.shift w'' = e.s0Val x'' + 1 := by have := shift_eq_aVal_add hw''; omega
        have hkw'' := k0_add_shift (mem_Npos_props hw'').1
        have hmono'' := Ashort_mono (Finset.mem_erase.mp hx'').2 hxt (hj_lt x'' hx'')
        have hkRw''_le : e.kR w'' ≤ e.k0 xt := by
          have h3 := (j0_gt_sub_shift_of_kR_lt hw'' hwt (by omega)).2.2; omega
        have hkRw''_eq : e.kR w'' = e.k0 xt := by
          by_contra hne; exact kill_of_kR_lt_k0_Ashort hw'' hxt (by omega)
        have h3 := (j0_gt_sub_shift_of_kR_lt hw'' hw' (by omega)).2.2
        have := k0_sub_p_eq hw''; omega
      · rw [phi_eq_of_not_mem_Mset hm''] at hphi''
        exact no_s0_eq_Ashort_of_kR_le hx'' hxt (hj_lt x'' hx'') hwt hkRwt_le hphi''.symm

/-! ## Claim II — Case 3β (`0 ∉ M`, `s₀(x_t) ∈ S₀ \ M`) -/

private theorem rem_rightNode_case3b [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical)
    (hqp : e.qp = e.p + 1) (h0M : 0 ∉ e.Mset) {xt x₂ : List α}
    (hxt : xt ∈ e.Ashort) (hx₂ : x₂ ∈ e.Ashort.erase xt) (hs0_x2 : e.s0Val x₂ = 0)
    (hj_lt : ∀ x ∈ e.Ashort.erase xt, e.j0 x < e.j0 xt)
    (hphi_surj : ∀ y ∈ e.S0set \ e.Mset, ∃ x ∈ e.Ashort.erase xt, e.phi x = y)
    (htm : e.s0Val xt ∉ e.Mset) :
    (e.rightNodes \ (e.Np.image e.bVal ∪ (e.Mset ∪ e.S0set))).Nonempty := by
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  have hx₂A := (Finset.mem_erase.mp hx₂).2
  have hmono_x2 := Ashort_mono hx₂A hxt (hj_lt x₂ hx₂)
  set S := e.s0Val xt
  obtain ⟨x₁, hx₁, hphi1⟩ := hphi_surj S
    (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem e.s0Val hxtN, htm⟩)
  have hm1 : e.s0Val x₁ ∈ e.Mset := by
    by_contra hnm1; rw [phi_eq_of_not_mem_Mset hnm1] at hphi1
    have := (Ashort_mono (Finset.mem_erase.mp hx₁).2 hxt (hj_lt x₁ hx₁)).2.2.2; omega
  rw [phi_eq_of_mem_Mset hm1] at hphi1
  rcases longRep_spec hm1 with ⟨hw₁A, haw₁⟩
  set w₁ := e.longRep (e.s0Val x₁)
  have hw₁ := (Finset.mem_filter.mp hw₁A).1
  set d := e.shift w₁
  have hd_eq : d = e.s0Val x₁ + 1 := by have := shift_eq_aVal_add hw₁; omega
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hs1 : d = 1 := by have := shift_pos (mem_Npos_props hw₁).1; omega
    have ha0 : e.aVal w₁ = 0 := by rw [aVal_eq, show e.shift w₁ = 1 from hs1, hqp]; omega
    exact h0M (ha0 ▸ Finset.mem_image_of_mem e.aVal hw₁)
  have hk0w1 : e.k0 w₁ = e.k0 xt := by have := k0_sub_p_eq hw₁; have := k0_sub_p_eq hxtN; omega
  have hkw1 := k0_add_shift (mem_Npos_props hw₁).1
  have hkRw1_le_xt : e.kR w₁ ≤ e.kR xt :=
    kR_le_kR_xt_of_aVal_eq_s0Val (Finset.mem_erase.mp hx₁).2 hxt (hj_lt x₁ hx₁) hw₁ haw₁
  have hk0t : e.k0 xt = e.qp + S := k0_sub_p_eq hxtN
  -- Universal `r(x) = s₀(x) + d ∈ R_nodes \ b(N_p)`.
  have hr_good : ∀ x ∈ e.Ashort.erase xt,
      e.s0Val x + d ∈ e.rightNodes ∧ e.s0Val x + d ∉ e.Np.image e.bVal := by
    intro x hx
    have hxA := (Finset.mem_erase.mp hx).2
    have hxN := (Finset.mem_sdiff.mp hxA).1
    have hmono := Ashort_mono hxA hxt (hj_lt x hx)
    have hk0x := k0_sub_p_eq hxN
    set rx := e.s0Val x + d
    have hrx_lt : rx < e.right.length := by
      have := kR_lt_edited_len (mem_Npos_props hw₁).1; have := e.qp_add_right_eq_edited; omega
    have hnot_b := not_mem_bNp_of_lt_kR hcan (r := rx) hw₁ (by omega)
    have hd_le_qp : d ≤ e.qp := by
      have := (crossing_jR (mem_Npos_props hw₁).1).1; have := j0_lt_jR (mem_Npos_props hw₁).1
      have := shift_eq e w₁; omega
    have hRrx_qp : OccursAt e.edited (e.right.take rx) e.qp :=
      ⟨by simp [List.length_take_of_le (le_of_lt hrx_lt)]; have := e.qp_add_right_eq_edited; omega,
       by rw [e.edited_drop_qp, List.length_take_of_le (le_of_lt hrx_lt)]⟩
    have hRrx_lo : OccursAt e.edited (e.right.take rx) (e.qp - d) :=
      occursAt_sub_shift_of_mem_N3B (mem_Npos_props hw₁).1 hRrx_qp
        (crossing_jR (mem_Npos_props hw₁).1).1
        (by rw [List.length_take_of_le (le_of_lt hrx_lt)]; omega)
    have hch_rx : e.edited[e.qp + rx]'(by have := e.qp_add_right_eq_edited; omega) =
        e.edited[e.k0 x]'(k0_lt_edited_len (mem_Npos_props hxN).1) := by
      have h := edited_getElem_add_shift (mem_Npos_props hw₁).1 (i := e.k0 x)
        (by have := (mem_Npos_props hxN).2.1; have := (crossing_j0 (mem_Npos_props hw₁).1).1; omega)
        (by omega) (k0_lt_edited_len (mem_Npos_props hxN).1)
        (by have := e.qp_add_right_eq_edited; omega)
      have hA : e.edited[e.qp + rx]'(by have := e.qp_add_right_eq_edited; omega) =
          e.edited[e.k0 x + d]'(by have := e.qp_add_right_eq_edited; omega) := by congr 1; omega
      exact hA.trans h.symm
    have hLw1x := j0_gt_sub_shift_of_kR_lt hw₁ hxN (lt_of_le_of_lt hkRw1_le_xt hmono.2.1)
    have hsx_gt_d : d < e.shift x := by have := k0_add_shift (mem_Npos_props hxN).1; omega
    have hj0x_le : e.j0 x ≤ e.qp - d := by
      have := (crossing_jR (mem_Npos_props hw₁).1).1; have := j0_lt_jR (mem_Npos_props hw₁).1
      have := shift_eq e w₁; omega
    have hRrx_sh : OccursAt e.edited (e.right.take rx) (e.qp - d + e.shift x) :=
      occursAt_shift_of_mem_N3B (mem_Npos_props hxN).1 hRrx_lo hj0x_le
        (by rw [List.length_take_of_le (le_of_lt hrx_lt)]; omega)
    have h1 : (e.right.take rx ++ [e.edited[e.k0 x]'(k0_lt_edited_len (mem_Npos_props hxN).1)])
        <:+: e.orig := by
      have hocc := occursAt_append_singleton_iff.mpr ⟨hRrx_qp, (by
        rw [List.length_take_of_le (le_of_lt hrx_lt)]
        exact ⟨by have := e.qp_add_right_eq_edited; omega, hch_rx⟩)⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc le_rfl⟩
    have h2 : (e.right.take rx ++
        [e.edited[e.kR x]'(kR_lt_edited_len (mem_Npos_props hxN).1)]) <:+: e.orig := by
      have hkx := k0_add_shift (mem_Npos_props hxN).1
      have hocc : OccursAt e.edited (e.right.take rx ++
          [e.edited[e.kR x]'(kR_lt_edited_len (mem_Npos_props hxN).1)]) (e.qp - d + e.shift x) := by
        rw [occursAt_append_singleton_iff, List.length_take_of_le (le_of_lt hrx_lt)]
        have heq : e.qp - d + e.shift x + rx = e.kR x := by omega
        exact ⟨hRrx_sh, by have := kR_lt_edited_len (mem_Npos_props hxN).1; omega, by congr 1⟩
      exact infix_iff_exists_occursAt.mpr ⟨_, occursAt_orig_of_right hocc (by omega)⟩
    exact ⟨mem_rightNodes.mpr ⟨hrx_lt,
      (List.take_prefix rx e.right).isInfix.trans e.right_infix_orig,
      Or.inl (two_le_card_rightExts_iff.mpr ⟨_, _, c0_ne_cR (mem_Npos_props hxN).1, h1, h2⟩)⟩,
      hnot_b⟩
  have hFactB : ∀ {w : List α}, w ∈ e.Npos → e.aVal w < S → e.kR w ≤ e.kR w₁ := by
    intro w hw haw
    by_contra hgt; push Not at hgt
    have h3 := (j0_gt_sub_shift_of_kR_lt hw₁ hw hgt).2.2
    have := shift_eq_aVal_add hw; omega
  have hFactC : ∀ {y : ℕ}, y ∈ e.S0set \ e.Mset → d ≤ y →
      (∀ x ∈ e.Ashort.erase xt, e.s0Val x ≠ y) →
      ∃ xm ∈ e.Ashort.erase xt, e.s0Val xm ∈ e.Mset ∧ S + d = y + e.s0Val xm + 1 := by
    intro y hy hdy hnotX
    obtain ⟨xm, hxm, hphim⟩ := hphi_surj y hy
    have hmm : e.s0Val xm ∈ e.Mset := by
      by_contra hnm; rw [phi_eq_of_not_mem_Mset hnm] at hphim; exact hnotX xm hxm hphim
    rw [phi_eq_of_mem_Mset hmm] at hphim
    rcases longRep_spec hmm with ⟨hwmA, hawm⟩
    set wm := e.longRep (e.s0Val xm)
    have hwm := (Finset.mem_filter.mp hwmA).1
    have hmono_m := Ashort_mono (Finset.mem_erase.mp hxm).2 hxt (hj_lt xm hxm)
    have hkR_le : e.kR wm ≤ e.kR w₁ := hFactB hwm (by omega)
    have hswm : e.shift wm = e.s0Val xm + 1 := by have := shift_eq_aVal_add hwm; omega
    have hkwm := k0_add_shift (mem_Npos_props hwm).1
    have hk0wm := k0_sub_p_eq hwm
    have hkR_eq : e.kR wm = e.kR w₁ := by
      by_contra hne
      have h3 := (j0_gt_sub_shift_of_kR_lt hwm hw₁ (by omega)).2.2; omega
    exact ⟨xm, hxm, hmm, by omega⟩
  by_cases hA : ∃ x ∈ e.Ashort.erase xt, e.s0Val x = S - 1
  · -- **Subcase 3β-A**: `rA := (S - 1) + d ∈ S_rem2`.
    obtain ⟨xA, hxA, hs0_xA⟩ := hA
    have hgood := hr_good xA hxA
    set rA := e.s0Val xA + d
    have hkill_rA_M : rA ∉ e.Mset := by
      intro hM
      obtain ⟨w, hwA, haw⟩ := exists_Along_of_mem_Mset hM
      have hw := (Finset.mem_filter.mp hwA).1
      have hsw : e.shift w = S + d := by have := shift_eq_aVal_add hw; omega
      have hkw := k0_add_shift (mem_Npos_props hw).1
      have hk0w_ge := (mem_Npos_props hw).2.1
      have hkRw_eq : e.kR w = e.kR w₁ := by
        by_contra hne
        have h3 := (j0_gt_sub_shift_of_kR_lt hw₁ hw (by omega)).2.2; omega
      exact no_s0_eq_Ashort_of_kR_le hx₂ hxt (hj_lt x₂ hx₂) hw
        (hkRw_eq.trans_le hkRw1_le_xt) (by have := k0_sub_p_eq hw; omega)
    refine ⟨rA, Finset.mem_sdiff.mpr ⟨hgood.1, ?_⟩⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with hbp | hms
    · exact hgood.2 hbp
    · rcases Finset.mem_union.mp hms with hM | hS0
      · exact hkill_rA_M hM
      · have hnotX : ∀ x ∈ e.Ashort.erase xt, e.s0Val x ≠ rA := by
          intro x hx
          have := (Ashort_mono (Finset.mem_erase.mp hx).2 hxt (hj_lt x hx)).2.2.2; omega
        obtain ⟨xm, _, hmm, heq⟩ := hFactC (Finset.mem_sdiff.mpr ⟨hS0, hkill_rA_M⟩) (by omega) hnotX
        have h0 : e.s0Val xm = 0 := by omega
        exact h0M (h0 ▸ hmm)
  · -- **Subcase 3β-B (`∀ x ∈ A_short \ {x_t}, s₀(x) ≤ S - 2`)**: 5-step ping-pong contradiction!
    have hB : ∀ x ∈ e.Ashort.erase xt, e.s0Val x + 2 ≤ S := by
      intro x hx
      have hlt := (Ashort_mono (Finset.mem_erase.mp hx).2 hxt (hj_lt x hx)).2.2.2
      have hne : e.s0Val x ≠ S - 1 := fun h => hA ⟨x, hx, h⟩
      omega
    by_contra hrem_empty
    have hall_blocked : ∀ x ∈ e.Ashort.erase xt, e.s0Val x + d ∈ e.Mset ∪ e.S0set := by
      intro x hx
      have hgood := hr_good x hx
      by_contra hnot
      exact hrem_empty ⟨e.s0Val x + d, Finset.mem_sdiff.mpr ⟨hgood.1, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hgood.2 h1
        · exact hnot h2⟩⟩
    have hFactD : ∀ {x w : List α}, x ∈ e.Ashort.erase xt → w ∈ e.Npos →
        e.aVal w = e.s0Val x + d → e.kR w = e.kR w₁ ∧ e.s0Val w + e.s0Val x + 1 = S := by
      intro x w hx hw haw
      have hsw : e.shift w = e.s0Val x + d + 1 := by have := shift_eq_aVal_add hw; omega
      have hkw := k0_add_shift (mem_Npos_props hw).1
      have hk0w := k0_sub_p_eq hw
      have hxb := hB x hx
      have hle : e.kR w ≤ e.kR w₁ := by
        by_contra hgt; push Not at hgt
        have h3 := (j0_gt_sub_shift_of_kR_lt hw₁ hw hgt).2.2; omega
      have hge : e.kR w₁ ≤ e.kR w := by
        by_contra hlt; push Not at hlt
        have h3 := (j0_gt_sub_shift_of_kR_lt hw hw₁ hlt).2.2; omega
      exact ⟨by omega, by omega⟩
    set K0 := (Finset.range (S + 1)).filter fun k => ∃ x ∈ e.Ashort.erase xt, e.s0Val x = k * d
    have hK0_ne : K0.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), x₂, hx₂, by simpa using hs0_x2⟩⟩
    set k0_max := K0.max' hK0_ne
    have hk0_mem : k0_max ∈ K0 := Finset.max'_mem K0 hK0_ne
    rcases (Finset.mem_filter.mp hk0_mem).2 with ⟨x₀, hx₀, hs0_x0⟩
    have hr0_notX : ∀ x ∈ e.Ashort.erase xt, e.s0Val x ≠ e.s0Val x₀ + d := by
      intro x hx heq
      have hlt_S := hB x hx
      have hmul : e.s0Val x = (k0_max + 1) * d := by rw [Nat.succ_mul]; omega
      have hmem : k0_max + 1 ∈ K0 := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by
          have : (k0_max + 1) * 1 ≤ (k0_max + 1) * d := Nat.mul_le_mul_left _ (by omega)
          omega), x, hx, hmul⟩
      have := Finset.le_max' K0 (k0_max + 1) hmem; omega
    have hr0_notM : e.s0Val x₀ + d ∉ e.Mset := by
      have hmul : e.s0Val x₀ + d = (k0_max + 1) * d := by rw [Nat.succ_mul]; omega
      rw [hmul]
      exact cor5b_no_mul_M hqp h0M hw₁ (by omega) (by have := hB x₀ hx₀; rw [← hmul]; omega)
    have hr0_S0 : e.s0Val x₀ + d ∈ e.S0set \ e.Mset :=
      Finset.mem_sdiff.mpr ⟨by
        rcases Finset.mem_union.mp (hall_blocked x₀ hx₀) with hM | hS0
        · exact (hr0_notM hM).elim
        · exact hS0, hr0_notM⟩
    obtain ⟨xm₀, hxm₀, _, hsum0⟩ := hFactC hr0_S0 (by omega) hr0_notX
    have hk0_pos : 1 ≤ k0_max := by
      by_contra h0
      have hk0z : k0_max = 0 := by omega
      rw [hk0z, Nat.zero_mul] at hs0_x0
      have := hB xm₀ hxm₀; omega
    set Kstar := (Finset.range (S + 1)).filter fun k =>
      1 ≤ k ∧ k * d < S ∧ ∃ x ∈ e.Ashort.erase xt, e.s0Val x + k * d + 1 = S
    have hKstar_ne : Kstar.Nonempty := ⟨k0_max, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hk0_mem).1, hk0_pos, by have := hB x₀ hx₀; omega,
       xm₀, hxm₀, by omega⟩⟩
    set kstar := Kstar.min' hKstar_ne
    have hkstar_in : kstar ∈ Kstar := Finset.min'_mem Kstar hKstar_ne
    have hkstar_mem := Finset.mem_filter.mp hkstar_in
    rcases hkstar_mem.2 with ⟨hkstar_ge1, hkstar_lt, xstar, hxstar, hs0_xstar⟩
    have hrstar_notX : ∀ x ∈ e.Ashort.erase xt, e.s0Val x ≠ e.s0Val xstar + d := by
      intro x hx heq
      by_cases hk1 : kstar = 1
      · rw [hk1, Nat.one_mul] at hs0_xstar
        have := hB x hx; omega
      · have hprev_mem : kstar - 1 ∈ Kstar := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hkstar_mem.1; omega), by omega, ?_, x, hx, ?_⟩
          · have : (kstar - 1) * d ≤ kstar * d := Nat.mul_le_mul_right d (by omega); omega
          · have hmul : (kstar - 1) * d + d = kstar * d := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hkstar_ge1]
            omega
        have := Finset.min'_le Kstar (kstar - 1) hprev_mem; omega
    have hkstar_d_notM : kstar * d ∉ e.Mset :=
      cor5b_no_mul_M hqp h0M hw₁ hkstar_ge1 (by change kstar * d ≤ e.s0Val w₁ + d - 1; omega)
    have hrstar_in_M : e.s0Val xstar + d ∈ e.Mset := by
      by_contra hnotM
      have hrstar_S0 : e.s0Val xstar + d ∈ e.S0set \ e.Mset :=
        Finset.mem_sdiff.mpr ⟨by
          rcases Finset.mem_union.mp (hall_blocked xstar hxstar) with hM | hS0
          · exact (hnotM hM).elim
          · exact hS0, hnotM⟩
      obtain ⟨xm', _, hmm', hsum'⟩ := hFactC hrstar_S0 (by omega) hrstar_notX
      have heq_kd : e.s0Val xm' = kstar * d := by omega
      exact hkstar_d_notM (heq_kd ▸ hmm')
    obtain ⟨wstar, hwstarA, hawstar⟩ := exists_Along_of_mem_Mset hrstar_in_M
    have hwstar := (Finset.mem_filter.mp hwstarA).1
    rcases hFactD hxstar hwstar hawstar with ⟨hkRwstar, hs0_wstar⟩
    have hs0_wstar_eq : e.s0Val wstar = kstar * d := by omega
    have hkd_S0 : kstar * d ∈ e.S0set \ e.Mset :=
      Finset.mem_sdiff.mpr ⟨hs0_wstar_eq ▸ Finset.mem_image_of_mem e.s0Val hwstar, hkstar_d_notM⟩
    have hkd_notX : ∀ x ∈ e.Ashort.erase xt, e.s0Val x ≠ kstar * d := fun x hx heq =>
      no_s0_eq_Ashort_of_kR_le hx hxt (hj_lt x hx) hwstar (hkRwstar.trans_le hkRw1_le_xt)
        (hs0_wstar_eq.trans heq.symm)
    have hkd_ge_d : d ≤ kstar * d := Nat.le_mul_of_pos_left d (by omega)
    obtain ⟨xm'', hxm'', _, hsum''⟩ := hFactC hkd_S0 hkd_ge_d hkd_notX
    exact hrstar_notX xm'' hxm'' (by omega)

/-! ## Claim II Assembly & Main Results (`lem:dt3`) -/

private theorem exists_rem_rightNode_of_tight [DecidableEq α] {e : SingleEdit α}
    (hcan : e.IsCanonical) (htight : e.Npos.card = (e.Mset ∪ e.S0set).card + 1) :
    (e.rightNodes \ (e.Np.image e.bVal ∪ (e.Mset ∪ e.S0set))).Nonempty := by
  have hpart : e.Npos.card = e.Along.card + e.Ashort.card := by
    have hsub : e.Along ⊆ e.Npos := Finset.filter_subset _ e.Npos
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Ashort_eq_sdiff]; omega
  have hunion : (e.Mset ∪ e.S0set).card = e.Mset.card + (e.S0set \ e.Mset).card := by
    rw [← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hAshort_ne : e.Ashort.Nonempty := by
    by_contra h0
    have he := Finset.not_nonempty_iff_eq_empty.mp h0
    rw [hpart, card_Along_eq_card_Mset, he, Finset.card_empty, hunion] at htight; omega
  obtain ⟨xt, hxt, hmax⟩ := Finset.exists_max_image e.Ashort e.j0 hAshort_ne
  have hxtN := (Finset.mem_sdiff.mp hxt).1
  rcases phi_maps_and_injOn hxt hmax with ⟨hmaps, hinj⟩
  have hcard_eq : (e.Ashort.erase xt).card = (e.S0set \ e.Mset).card := by
    have h1 := Finset.card_erase_of_mem hxt
    have h2 : 1 ≤ e.Ashort.card := Finset.card_pos.mpr hAshort_ne
    rw [hpart, card_Along_eq_card_Mset, hunion] at htight; omega
  have hphi_surj : ∀ y ∈ e.S0set \ e.Mset, ∃ x ∈ e.Ashort.erase xt, e.phi x = y := by
    have himg : (e.Ashort.erase xt).image e.phi = e.S0set \ e.Mset := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) ?_
      rw [Finset.card_image_of_injOn hinj, hcard_eq]
    intro y hy; rw [← himg, Finset.mem_image] at hy; exact hy
  have hj_lt : ∀ x ∈ e.Ashort.erase xt, e.j0 x < e.j0 xt := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
    have hle := hmax x hxA
    have hne_j : e.j0 x ≠ e.j0 xt := fun heq => hne (j0_injOn_Ashort e hxA hxt heq)
    omega
  -- Case 0 (`qp = p`, deletion):
  by_cases hdel : e.qp = e.p
  · refine ⟨0, Finset.mem_sdiff.mpr ⟨zero_mem_rightNodes e, ?_⟩⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with hbp | hms
    · exact not_mem_bNp_of_lt_kR hcan hxtN (by
        have := (Finset.mem_filter.mp hxtN).2; have := k0_add_shift (mem_Npos_props hxtN).1
        have := shift_pos (mem_Npos_props hxtN).1; omega) hbp
    · rcases Finset.mem_union.mp hms with hM | hS0
      · rcases Finset.mem_image.mp hM with ⟨u, hu, ha0⟩
        have := shift_eq_aVal_add hu; have := shift_pos (mem_Npos_props hu).1; omega
      · rcases Finset.mem_image.mp hS0 with ⟨u, hu, hs0⟩
        have := k0_sub_p_eq hu; have := (Finset.mem_filter.mp hu).2; omega
  have hqp : e.qp = e.p + 1 := by have := e.p_le_qp; have := e.qp_le_p_add_one; omega
  -- Case 1 (`0 ∉ M ∪ S₀`):
  by_cases h0MS : 0 ∉ e.Mset ∪ e.S0set
  · refine ⟨0, Finset.mem_sdiff.mpr ⟨zero_mem_rightNodes e, ?_⟩⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with hbp | hms
    · exact not_mem_bNp_of_lt_kR hcan hxtN (by
        have := (mem_Npos_props hxtN).2.1; have := k0_add_shift (mem_Npos_props hxtN).1
        have := shift_pos (mem_Npos_props hxtN).1; omega) hbp
    · exact h0MS hms
  push Not at h0MS
  -- Case 2 (`0 ∈ M`):
  by_cases h0M : 0 ∈ e.Mset
  · exact rem_rightNode_case2 hcan hqp h0M hxt
  -- Case 3 (`0 ∉ M`, `0 ∈ S₀ \ M`): first locate `x₂ ∈ A_short \ {x_t}` with `s₀(x₂) = 0`.
  have h0S0 : 0 ∈ e.S0set \ e.Mset := Finset.mem_sdiff.mpr ⟨by
    rcases Finset.mem_union.mp h0MS with h | h
    · exact (h0M h).elim
    · exact h, h0M⟩
  have hex_x2 : ∃ x₂ ∈ e.Ashort.erase xt, e.s0Val x₂ = 0 := by
    obtain ⟨x₀, hx₀, hphi0⟩ := hphi_surj 0 h0S0
    by_cases hm : e.s0Val x₀ ∈ e.Mset
    · exfalso
      rw [phi_eq_of_mem_Mset hm] at hphi0
      rcases longRep_spec hm with ⟨hw₀A, haw₀⟩
      have hw₀ := (Finset.mem_filter.mp hw₀A).1
      have hk0w0 : e.k0 (e.longRep (e.s0Val x₀)) = e.qp := by have := k0_sub_p_eq hw₀; omega
      have hsh0 := shift_eq_aVal_add hw₀
      have hkw0 := k0_add_shift (mem_Npos_props hw₀).1
      have hmono0 := Ashort_mono (Finset.mem_erase.mp hx₀).2 hxt (hj_lt x₀ hx₀)
      have hk0t := k0_sub_p_eq hxtN
      have hkRw0_eq : e.kR (e.longRep (e.s0Val x₀)) = e.k0 xt := by
        by_contra hne; exact kill_of_kR_lt_k0_Ashort hw₀ hxt (by omega)
      have hs0x0_eq : e.s0Val x₀ + 1 = e.s0Val xt := by omega
      by_cases htm : e.s0Val xt ∈ e.Mset
      · exact cor5a_no_consec_M hqp h0M hm (hs0x0_eq ▸ htm)
      · obtain ⟨x₁, hx₁, hphi1⟩ := hphi_surj (e.s0Val xt)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem e.s0Val hxtN, htm⟩)
        have hm1 : e.s0Val x₁ ∈ e.Mset := by
          by_contra hnm1; rw [phi_eq_of_not_mem_Mset hnm1] at hphi1
          have := (Ashort_mono (Finset.mem_erase.mp hx₁).2 hxt (hj_lt x₁ hx₁)).2.2.2; omega
        rw [phi_eq_of_mem_Mset hm1] at hphi1
        rcases longRep_spec hm1 with ⟨hw₁A, haw₁⟩
        have hw₁ := (Finset.mem_filter.mp hw₁A).1
        have hk0w1 : e.k0 (e.longRep (e.s0Val x₁)) = e.k0 xt := by have := k0_sub_p_eq hw₁; omega
        have hkw1 := k0_add_shift (mem_Npos_props hw₁).1
        have hsw1 := shift_eq_aVal_add hw₁
        have hsw1_pos := shift_pos (mem_Npos_props hw₁).1
        have hL := (j0_gt_sub_shift_of_kR_lt hw₀ hw₁ (by omega)).2.2
        have hmono1 := Ashort_mono (Finset.mem_erase.mp hx₁).2 hxt (hj_lt x₁ hx₁)
        omega
    · rw [phi_eq_of_not_mem_Mset hm] at hphi0; exact ⟨x₀, hx₀, hphi0⟩
  obtain ⟨x₂, hx₂, hs0_x2⟩ := hex_x2
  by_cases htm : e.s0Val xt ∈ e.Mset
  · exact rem_rightNode_case3a hcan hqp h0M hxt hx₂ hs0_x2 hj_lt hphi_surj htm
  · exact rem_rightNode_case3b hcan hqp h0M hxt hx₂ hs0_x2 hj_lt hphi_surj htm

/-- Core combinatorial bound of Section 2.3: for any canonical single edit `e`,
`|N₃B| ≤ |R_nodes|`. -/
theorem card_N3B_le_card_rightNodes [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    e.N3B.card ≤ e.rightNodes.card := by
  rcases N3B_eq_Np_union_Npos e with ⟨hpart, hdisj_N⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj_N]
  have hb_sub : e.Np.image e.bVal ⊆ e.rightNodes := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩; exact bVal_mem_rightNodes hz
  have hMS_sub : e.Mset ∪ e.S0set ⊆ e.rightNodes := by
    intro m hm
    rcases Finset.mem_union.mp hm with hM | hS0
    · rcases Finset.mem_image.mp hM with ⟨u, hu, rfl⟩; exact aVal_mem_rightNodes hcan hu
    · rcases Finset.mem_image.mp hS0 with ⟨u, hu, rfl⟩; exact s0Val_mem_rightNodes hu
  have hdisj_U : Disjoint (e.Np.image e.bVal) (e.Mset ∪ e.S0set) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨z, hz, rfl⟩
    have hge := bVal_ge_sub_qp hz
    rcases Finset.mem_union.mp hm2 with hM | hS0
    · rcases Finset.mem_image.mp hM with ⟨u, hu, haeq⟩
      have hdom := Np_dominates_Npos hcan hz hu
      have hsh_u := shift_eq_aVal_add hu
      have hkz := k0_add_shift (Finset.mem_filter.mp hz).1
      have hk0z := (Finset.mem_filter.mp hz).2
      have := e.p_le_qp; omega
    · rcases Finset.mem_image.mp hS0 with ⟨u, hu, hs0eq⟩
      have hdom := Np_dominates_Npos hcan hz hu
      have hk0u := k0_sub_p_eq hu; omega
  set U := e.Np.image e.bVal ∪ (e.Mset ∪ e.S0set)
  have hU_sub : U ⊆ e.rightNodes := Finset.union_subset hb_sub hMS_sub
  have hU_card : U.card = e.Np.card + (e.Mset ∪ e.S0set).card := by
    rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_image_of_injOn (bVal_injOn_Np e)]
  have hclaim1 := card_Npos_le_card_M_union_S0_add_one e
  rcases lt_or_eq_of_le hclaim1 with hlt | heq
  · have := Finset.card_le_card hU_sub; omega
  · have hrem : (e.rightNodes \ U).Nonempty := exists_rem_rightNode_of_tight hcan heq
    have := Finset.card_sdiff_add_card_eq_card hU_sub
    have := Finset.card_pos.mpr hrem; omega

/-- Corollary: `|N₃B| ≤ |MR(T)|` for any canonical single edit `e`. -/
theorem card_N3B_le_card_maximalRepeat [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    e.N3B.card ≤ (maximalRepeatSet e.orig).card :=
  (card_N3B_le_card_rightNodes hcan).trans e.card_rightNodes_le_card_maximalRepeat

/-- **Lemma 7 (`lem:dt3`)**: for any canonical single edit `e`,
`∑_{x ∈ N₃B} outDeg T' x ≤ 2 |MR(T)|`. -/
theorem lem_dt3 [DecidableEq α] {e : SingleEdit α} (hcan : e.IsCanonical) :
    ∑ x ∈ e.N3B, outDeg e.edited x ≤ 2 * (maximalRepeatSet e.orig).card := by
  have hsum : ∑ x ∈ e.N3B, outDeg e.edited x = ∑ _x ∈ e.N3B, 2 :=
    Finset.sum_congr rfl fun x hx => e.outDeg_eq_two_of_mem_N3B hx
  rw [hsum, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
  exact Nat.mul_le_mul_left 2 (card_N3B_le_card_maximalRepeat hcan)

end SingleEdit

end

end Papers.arxiv_2503_02415
