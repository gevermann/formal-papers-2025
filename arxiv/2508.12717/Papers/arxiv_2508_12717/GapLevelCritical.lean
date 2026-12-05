module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12717.GapLevelUpdate

/-!
# Critical Non-$g$-Gap Excedance-Letter Characterization in Cases 2 and 3

This module characterizes the rightmost critical non-$g$-gap excedance-letter
`maxCriticalNonGGapVal` on images `w = phiGapLevelDen g h m σ c` in Case 2
(`max {z + g, h} ≤ a = e_d`) and Case 3 (`a < max {z + g, h} ≤ n`) of Theorem 4.1 in
`arXiv:2508.12717` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.maxCriticalNonGGapVal_phiGapLevelDen_case2`:
  Case 2 characterization `w⁻¹(last m) + g ≤ e_d`, `h ≤ e_d + 1`, and
  `maxCriticalNonGGapVal = e_d.castSucc`.
* `Papers.arxiv_2508_12717.phiGapLevelDen_case3_not_case2Cond`:
  Case 3 characterization `w⁻¹(last m) + g ≤ m + 1` and strict upper bound
  `maxCriticalNonGGapVal < max(w⁻¹(last m) + g, h)`.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`: Section 4, Case 2 and
  Case 3 critical non-$g$-gap excedance-letter proofs (lines 1182--1280) in Theorem 4.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Critical non-$g$-gap excedance-letter characterization in Cases 2 and 3 -/

section CriticalAnalysis

private lemma case2_symm_last_add_le {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc1 : g ≤ (c : ℕ))
    (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let w := phiGapLevelDen g h m σ c
    (w.symm (Fin.last m) : ℕ) + g ≤ (case2Ed σ hc1 hc2 : ℕ) ∧
      (w.symm (Fin.last m) : ℕ) + g < m + 1 := by
  intro w
  let Blist := sortedByValPosList σ (case2B σ hc1 hc2)
  have hBne := case2Blist_ne hg σ hc1 hc2
  obtain ⟨_, _, _, hB_last, _, _, _⟩ := case2_apply_eval hg σ hc1 hc2
  have hz : w.symm (Fin.last m) = (Blist.getLast hBne).castSucc :=
    w.injective (by rw [w.apply_symm_apply, hB_last hBne])
  have hmemB : Blist.getLast hBne ∈ case2B σ hc1 hc2 :=
    (mem_sortedByValPosList_iff σ (case2B σ hc1 hc2) _).mp (List.getLast_mem hBne)
  have hlt_p : (Blist.getLast hBne : ℕ) < case2Pos σ hc1 hc2 :=
    ((mem_case2B_iff σ hc1 hc2 _).mp hmemB).2.1
  have hpos := case2Ed_pos_le hg σ hc1 hc2
  have hzval : (w.symm (Fin.last m) : ℕ) = (Blist.getLast hBne : ℕ) := by
    rw [hz, Fin.val_castSucc]
  have hed : (case2Ed σ hc1 hc2 : ℕ) < m := (case2Ed σ hc1 hc2).isLt
  omega

private lemma case2_ky_not_rExc_and_gt {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc1 : g ≤ (c : ℕ))
    (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let w := phiGapLevelDen g h m σ c
    let Qlist := sortedPosList (case2Qright σ hc1 hc2)
    let ky := Qlist.head (case2Qlist_ne hg σ hc1 hc2)
    ¬ w.IsRExcedanceAt g ky.castSucc ∧
      IsCriticalNonGGapExcedanceAt g w ky.castSucc ∧
      ∀ q : Fin (m + 1), ky.castSucc < q → ¬ w.IsRExcedanceAt g q →
        ¬ IsCriticalNonGGapExcedanceAt g w q := by
  intro w Qlist ky
  let P := σ.gGapLevelExcedanceLetterPos g h
  let ed := case2Ed σ hc1 hc2
  let p := case2Pos σ hc1 hc2
  have hQne := case2Qlist_ne hg σ hc1 hc2
  obtain ⟨_, _, _, _, hQ_head, hQ_succ, hQ_last⟩ := case2_apply_eval hg σ hc1 hc2
  have hed_pos := case2Ed_pos_le hg σ hc1 hc2
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    gGapLevelExcedanceLetterPos_phiGapLevelDen_lt hg hhm σ hc2
  have hky_Q : ky ∈ case2Qright σ hc1 hc2 :=
    (mem_sortedPosList_iff _ _).mp (List.head_mem hQne)
  have hky_p : p ≤ (ky : ℕ) := ((mem_case2Qright_iff σ hc1 hc2 ky).mp hky_Q).2
  have hw_ky : w ky.castSucc = ed.castSucc := hQ_head hQne
  have hnot_ky : ¬ w.IsRExcedanceAt g ky.castSucc := by
    rw [isRExcedanceAt_iff, hw_ky, Fin.val_castSucc, Fin.val_castSucc]
    omega
  have hcrit_ky : IsCriticalNonGGapExcedanceAt g w ky.castSucc := by
    rw [isCriticalNonGGapExcedanceAt_iff]
    refine ⟨hnot_ky, fun j hj1 hj2 ↦ ?_⟩
    rw [hw_ky, Fin.val_castSucc] at hj1
    have hj_last : j < Fin.last m := hj2.trans (Fin.castSucc_lt_last ky)
    obtain ⟨j0, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_last.ne
    have hj0_p : p ≤ (j0 : ℕ) := by
      have : (ed : ℕ) + 1 - g = p := (case2Pos_def σ hc1 hc2).symm
      rw [Fin.val_castSucc] at hj1; omega
    have hj0_ky : j0 < ky := Fin.castSucc_lt_castSucc_iff.mp hj2
    have hj0_P : j0 ∈ P := by
      by_contra hj0_notP
      have hj0_Q : j0 ∈ Qlist :=
        (mem_sortedPosList_iff _ _).mpr ((mem_case2Qright_iff σ hc1 hc2 j0).mpr ⟨hj0_notP, hj0_p⟩)
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hj0_Q
      rcases idx with _ | idx'
      · have : j0 = ky := hidx_eq.symm.trans (List.head_eq_getElem hQne).symm
        exact hj0_ky.ne this
      · have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList (case2Qright σ hc1 hc2))
          0 (idx' + 1) (List.length_pos_of_ne_nil hQne) hidx (Nat.zero_lt_succ idx')
        rw [← List.head_eq_getElem hQne, hidx_eq] at hpw
        exact hj0_ky.asymm hpw
    have hj_mem : j0.castSucc ∈ w.gGapLevelExcedanceLetterPos g h := by
      rw [hPw]; exact Finset.mem_map.mpr ⟨j0, hj0_P, rfl⟩
    exact ((mem_gGapLevelExcedanceLetterPos_iff w g h j0.castSucc).mp hj_mem).1
  have hq_not_crit : ∀ q : Fin (m + 1), ky.castSucc < q → ¬ w.IsRExcedanceAt g q →
      ¬ IsCriticalNonGGapExcedanceAt g w q := by
    intro q hky_q _ hcrit_q
    have hq_notPw : q ∉ w.gGapLevelExcedanceLetterPos g h := fun hm ↦
      hcrit_q.1 ((mem_gGapLevelExcedanceLetterPos_iff w g h q).mp hm).1
    have h_not_rExc_of_Qlist : ∀ idx (hidx : idx < Qlist.length),
        ¬ w.IsRExcedanceAt g (Qlist[idx]'hidx).castSucc := by
      intro idx hidx
      rcases idx with _ | idx'
      · have heq : Qlist[0]'hidx = ky := (List.head_eq_getElem hQne).symm
        rw [heq]; exact hnot_ky
      · have hw_idx : w (Qlist[idx' + 1]'hidx).castSucc = (σ Qlist[idx']).castSucc :=
          hQ_succ idx' hidx
        have hmem_idx' : Qlist[idx'] ∈ case2Qright σ hc1 hc2 :=
          (mem_sortedPosList_iff _ _).mp (List.getElem_mem _)
        have hlt_q : Qlist[idx'] < Qlist[idx' + 1]'hidx :=
          List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList (case2Qright σ hc1 hc2))
            idx' (idx' + 1) (Nat.lt_of_succ_lt hidx) hidx (Nat.lt_succ_self idx')
        obtain ⟨hnotP, hp_le⟩ := (mem_case2Qright_iff σ hc1 hc2 _).mp hmem_idx'
        rw [mem_gGapLevelExcedanceLetterPos_iff] at hnotP
        have hσ_lt : (σ Qlist[idx'] : ℕ) < (Qlist[idx'] : ℕ) + g := by
          by_contra hge
          have hge' : (Qlist[idx'] : ℕ) + g ≤ (σ Qlist[idx'] : ℕ) := not_lt.mp hge
          have hh_le : h ≤ (σ Qlist[idx'] : ℕ) + 1 := by
            calc
              h ≤ (case2Ed σ hc1 hc2 : ℕ) + 1 := hed_pos.2.1
              _ = case2Pos σ hc1 hc2 + g := hed_pos.2.2.1.symm
              _ ≤ (Qlist[idx'] : ℕ) + g := Nat.add_le_add_right hp_le g
              _ ≤ (σ Qlist[idx'] : ℕ) := hge'
              _ ≤ (σ Qlist[idx'] : ℕ) + 1 := Nat.le_succ _
          exact hnotP ⟨hge', hh_le⟩
        rw [isRExcedanceAt_iff, hw_idx, Fin.val_castSucc, Fin.val_castSucc]
        have := Fin.lt_def.mp hlt_q
        omega
    have hstep_contradiction : ∀ q_prev ∈ Qlist, q_prev.castSucc < q →
        w q = (σ q_prev).castSucc → ¬ w.IsRExcedanceAt g q_prev.castSucc → False := by
      intro q_prev hq_mem hlt_q hw_q hnot_prev
      have hq_Q : q_prev ∈ case2Qright σ hc1 hc2 := (mem_sortedPosList_iff _ q_prev).mp hq_mem
      obtain ⟨hq_notP, hqp⟩ := (mem_case2Qright_iff σ hc1 hc2 q_prev).mp hq_Q
      rw [mem_gGapLevelExcedanceLetterPos_iff] at hq_notP
      have hσ_lt : (σ q_prev : ℕ) < (q_prev : ℕ) + g := by
        by_contra hge
        have hge' : (q_prev : ℕ) + g ≤ (σ q_prev : ℕ) := not_lt.mp hge
        exact hq_notP ⟨hge', by omega⟩
      have hbound : (w q : ℕ) + 1 - g ≤ (q_prev.castSucc : ℕ) := by
        rw [hw_q, Fin.val_castSucc, Fin.val_castSucc]; omega
      exact hnot_prev (hcrit_q.2 q_prev.castSucc hbound hlt_q)
    by_cases hq_last : q = Fin.last m
    · subst hq_last
      have hmem_last : Qlist.getLast hQne ∈ Qlist := List.getLast_mem hQne
      have hlen_pos : 0 < Qlist.length := List.length_pos_of_ne_nil hQne
      have hlast_eq : Qlist.getLast hQne = Qlist[Qlist.length - 1]'(Nat.sub_lt hlen_pos one_pos) :=
        List.getLast_eq_getElem hQne
      have hnot_last : ¬ w.IsRExcedanceAt g (Qlist.getLast hQne).castSucc := by
        rw [hlast_eq]; exact h_not_rExc_of_Qlist (Qlist.length - 1) _
      exact hstep_contradiction (Qlist.getLast hQne) hmem_last (Fin.castSucc_lt_last _)
        (hQ_last hQne) hnot_last
    · obtain ⟨q0, rfl⟩ := Fin.exists_castSucc_eq.mpr hq_last
      have hq0_notP : q0 ∉ P := fun hqP ↦
        hq_notPw (by rw [hPw]; exact Finset.mem_map.mpr ⟨q0, hqP, rfl⟩)
      have hky_q0 : ky < q0 := Fin.castSucc_lt_castSucc_iff.mp hky_q
      have hq0_p : p ≤ (q0 : ℕ) := hky_p.trans (Fin.lt_def.mp hky_q0).le
      have hq0_Q : q0 ∈ Qlist :=
        (mem_sortedPosList_iff _ _).mpr ((mem_case2Qright_iff σ hc1 hc2 q0).mpr ⟨hq0_notP, hq0_p⟩)
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hq0_Q
      rcases idx with _ | idx'
      · have : q0 = ky := hidx_eq.symm.trans (List.head_eq_getElem hQne).symm
        exact hky_q0.ne' this
      · have hlt_prev : Qlist[idx'] < q0 := by
          rw [← hidx_eq]
          exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList (case2Qright σ hc1 hc2))
            idx' (idx' + 1) (Nat.lt_of_succ_lt hidx) hidx (Nat.lt_succ_self idx')
        have hw_q0 : w q0.castSucc = (σ Qlist[idx']).castSucc := by
          have := hQ_succ idx' hidx; rwa [hidx_eq] at this
        exact hstep_contradiction Qlist[idx'] (List.getElem_mem _)
          (Fin.castSucc_lt_castSucc_iff.mpr hlt_prev) hw_q0
          (h_not_rExc_of_Qlist idx' (Nat.lt_of_succ_lt hidx))
  exact ⟨hnot_ky, hcrit_ky, hq_not_crit⟩

/-- In Case 2 of `phiGapLevelDen`, the rightmost critical non-$g$-gap excedance position is
`ky.castSucc` (where `ky` is the head of `sortedPosList (case2Qright σ hc1 hc2)`), and its
value is `(case2Ed σ hc1 hc2).castSucc`. -/
theorem maxCriticalNonGGapVal_phiGapLevelDen_case2 {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc1 : g ≤ (c : ℕ))
    (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let w := phiGapLevelDen g h m σ c
    let ky := (sortedPosList (case2Qright σ hc1 hc2)).head (case2Qlist_ne hg σ hc1 hc2)
    maxCriticalNonGGapPos hg (Nat.succ_pos m) w = ky.castSucc ∧
      maxCriticalNonGGapVal hg (Nat.succ_pos m) w = (case2Ed σ hc1 hc2).castSucc ∧
      (w.symm (Fin.last m) : ℕ) + g < m + 1 ∧
      (w.symm (Fin.last m) : ℕ) + g ≤ (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) ∧
      h ≤ (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) + 1 := by
  intro w ky
  obtain ⟨_, hcrit, hgt⟩ := case2_ky_not_rExc_and_gt hg hhm σ hc1 hc2
  obtain ⟨_, _, _, _, hQ_head, _, _⟩ := case2_apply_eval hg σ hc1 hc2
  have hpos_eq : maxCriticalNonGGapPos hg (Nat.succ_pos m) w = ky.castSucc :=
    eq_maxCriticalNonGGapPos_of_forall_gt_not_critical hg (Nat.succ_pos m) w hcrit hgt
  have hval_eq : maxCriticalNonGGapVal hg (Nat.succ_pos m) w = (case2Ed σ hc1 hc2).castSucc := by
    rw [maxCriticalNonGGapVal_def, hpos_eq]
    exact hQ_head (case2Qlist_ne hg σ hc1 hc2)
  obtain ⟨hz_le_ed, hz_lt_m⟩ := case2_symm_last_add_le hg σ hc1 hc2
  have hed_pos := case2Ed_pos_le hg σ hc1 hc2
  refine ⟨hpos_eq, hval_eq, hz_lt_m, ?_, ?_⟩
  · rw [hval_eq, Fin.val_castSucc]; exact hz_le_ed
  · rw [hval_eq, Fin.val_castSucc]; exact hed_pos.2.1

/-- In Case 3 of `phiGapLevelDen`, the image permutation satisfies `(z : ℕ) + g < m + 1` and fails
the Case 2 condition `(z : ℕ) + g ≤ a ∧ h ≤ a + 1`. -/
theorem phiGapLevelDen_case3_not_case2Cond {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    let w := phiGapLevelDen g h m σ c
    let z := w.symm (Fin.last m)
    let a := maxCriticalNonGGapVal hg (Nat.succ_pos m) w
    (z : ℕ) + g < m + 1 ∧ ¬ ((z : ℕ) + g ≤ (a : ℕ) ∧ h ≤ (a : ℕ) + 1) := by
  intro w z a
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Q := sortedPosList Pᶜ
  let d0 := case3D0 σ c (g := g) (h := h)
  let z0 := case3Z0 hg σ hc
  obtain ⟨_, hw_z0, _, _, hw_gt, hw_last⟩ := case3_apply_eval hg σ hc
  have hz_eq : z = z0.castSucc := w.injective (by rw [w.apply_symm_apply, hw_z0])
  have hz_arith := case3Z0_val_add_ge hg σ hc
  have hcm : (c : ℕ) ≤ m := Nat.le_of_lt_succ c.isLt
  have hz_lt : (z : ℕ) + g < m + 1 := by
    have : (z : ℕ) = (z0 : ℕ) := by rw [hz_eq, Fin.val_castSucc]
    omega
  refine ⟨hz_lt, fun hcond ↦ ?_⟩
  have hcrit_max : IsCriticalNonGGapExcedanceAt g w (maxCriticalNonGGapPos hg (Nat.succ_pos m) w) :=
    isCritical_maxCriticalNonGGapPos hg (Nat.succ_pos m) w
  have ha_val_def : a = w (maxCriticalNonGGapPos hg (Nat.succ_pos m) w) := rfl
  generalize hq_def : maxCriticalNonGGapPos hg (Nat.succ_pos m) w = q at hcrit_max ha_val_def
  have hPw : w.gGapLevelExcedanceLetterPos g h = insert z0.castSucc (P.map Fin.castSuccEmb) :=
    gGapLevelExcedanceLetterPos_phiGapLevelDen_ge hg hhm σ hc
  have hq_notPw : q ∉ w.gGapLevelExcedanceLetterPos g h := fun hm ↦
    hcrit_max.1 ((mem_gGapLevelExcedanceLetterPos_iff w g h q).mp hm).1
  have hd0 : d0 < Q.length := case3D0_lt_length hg σ hc
  have hz0_notP : z0 ∈ Pᶜ := case3Z0_mem_compl hg σ hc
  have hcheck_pred : ∀ (idx : ℕ) (hidx : d0 + 1 ≤ idx) (hlt : idx < Q.length)
      (hprev_lt : (Q[idx]'hlt).castSucc < q) (hw_q : w q = (σ (Q[idx]'hlt)).castSucc), False := by
    intro idx hidx hlt hprev_lt hw_q
    have hq_prev_Pc : Q[idx]'hlt ∈ Pᶜ := (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem hlt)
    rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hq_prev_Pc
    have ha_val : (a : ℕ) = (σ (Q[idx]'hlt) : ℕ) := by rw [ha_val_def, hw_q, Fin.val_castSucc]
    have hh_le_σ : h ≤ (σ (Q[idx]'hlt) : ℕ) + 1 := by rw [← ha_val]; exact hcond.2
    have hσ_lt : (σ (Q[idx]'hlt) : ℕ) < (Q[idx]'hlt : ℕ) + g := by
      by_contra hge
      exact hq_prev_Pc ⟨not_lt.mp hge, hh_le_σ⟩
    have hbound : (w q : ℕ) + 1 - g ≤ ((Q[idx]'hlt).castSucc : ℕ) := by
      rw [← ha_val_def, Fin.val_castSucc]; omega
    have hprev_rExc : w.IsRExcedanceAt g (Q[idx]'hlt).castSucc :=
      hcrit_max.2 (Q[idx]'hlt).castSucc hbound hprev_lt
    obtain ⟨j', hj'⟩ : ∃ j', idx = d0 + 1 + j' := ⟨idx - (d0 + 1), by omega⟩
    have hj'_len : d0 + 1 + j' < Q.length := hj' ▸ hlt
    have hprev_len : d0 + j' < Q.length := by omega
    have hw_prev : w (Q[idx]'hlt).castSucc = (σ (Q[d0 + j']'hprev_len)).castSucc := by
      have h1 := hw_gt j' hj'_len
      have hidx_eq : (sortedPosList Pᶜ)[d0 + 1 + j']'hj'_len = Q[idx]'hlt := by
        simp_rw [Q, hj']
      rwa [hidx_eq] at h1
    have hprev2_Pc : Q[d0 + j']'hprev_len ∈ Pᶜ :=
      (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem hprev_len)
    rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hprev2_Pc
    have hlt2 : Q[d0 + j']'hprev_len < Q[idx]'hlt :=
      List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) (d0 + j') idx hprev_len hlt
        (by omega)
    have hlt2_nat : (Q[d0 + j']'hprev_len : ℕ) < (Q[idx]'hlt : ℕ) := Fin.lt_def.mp hlt2
    have hσ2_lt : (σ (Q[d0 + j']'hprev_len) : ℕ) < (Q[idx]'hlt : ℕ) + g := by
      by_cases h1 : (σ (Q[d0 + j']'hprev_len) : ℕ) < (Q[d0 + j']'hprev_len : ℕ) + g
      · omega
      · have h2 : (σ (Q[d0 + j']'hprev_len) : ℕ) + 1 < h := by
          by_contra hge; exact hprev2_Pc ⟨not_lt.mp h1, not_lt.mp hge⟩
        omega
    rw [isRExcedanceAt_iff, hw_prev, Fin.val_castSucc, Fin.val_castSucc] at hprev_rExc
    omega
  by_cases hq_last : q = Fin.last m
  · subst hq_last
    have hlen_pos : 0 < Q.length := Nat.zero_lt_of_lt hd0
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hd0) with hd0_lt | hd0_eq
    · exact hcheck_pred (Q.length - 1) (by omega) (Nat.sub_lt hlen_pos one_pos)
        (Fin.castSucc_lt_last _) hw_last
    · have hlast_eq : Q[Q.length - 1]'(Nat.sub_lt hlen_pos one_pos) = z0 := by
        simp only [z0, case3Z0_def, Q, P, d0, hd0_eq]
      have hw_q : w (Fin.last m) = (σ z0).castSucc := by rw [hw_last, hlast_eq]
      rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hz0_notP
      have ha_val : (a : ℕ) = (σ z0 : ℕ) := by rw [ha_val_def, hw_q, Fin.val_castSucc]
      have hz_val : (z : ℕ) = (z0 : ℕ) := by rw [hz_eq, Fin.val_castSucc]
      apply hz0_notP
      omega
  · obtain ⟨q0, hq0⟩ := Fin.exists_castSucc_eq.mpr hq_last
    subst hq0
    have hq0_ne : q0 ≠ z0 := fun heq ↦
      hq_notPw (by rw [hPw, heq]; exact Finset.mem_insert_self _ _)
    have hq0_notP : q0 ∉ P := fun hmem ↦
      hq_notPw (by rw [hPw]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q0, hmem, rfl⟩))
    have hq0_Q : q0 ∈ Q := (mem_sortedPosList_iff Pᶜ q0).mpr (Finset.mem_compl.mpr hq0_notP)
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hq0_Q
    rcases lt_trichotomy j d0 with hjd | rfl | hjd
    · have hlt_z0 : q0 < z0 := by
        rw [← hj_eq]
        exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) j d0 hj hd0 hjd
      have hnot_q : ¬ w.IsRExcedanceAt g q0.castSucc := hcrit_max.1
      rw [isRExcedanceAt_iff, Fin.val_castSucc] at hnot_q
      have hlt_nat : (q0 : ℕ) < (z0 : ℕ) := Fin.lt_def.mp hlt_z0
      have hz_val : (z : ℕ) = (z0 : ℕ) := by rw [hz_eq, Fin.val_castSucc]
      have ha_val : (a : ℕ) = (w q0.castSucc : ℕ) := by rw [ha_val_def]
      omega
    · exact absurd hj_eq.symm hq0_ne
    · obtain ⟨j', rfl⟩ : ∃ j', j = d0 + 1 + j' := ⟨j - (d0 + 1), by omega⟩
      have getElem_eq : ∀ {a b : ℕ} (ha : a < Q.length) (hb : b < Q.length),
          a = b → Q[a]'ha = Q[b]'hb := fun _ _ e ↦ by subst e; rfl
      rcases j' with _ | k
      · have hw_q : w q0.castSucc = (σ z0).castSucc := by
          have h1 := hw_gt 0 hj
          have hd0_len : d0 + 0 < Q.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj
          change w (Q[d0 + 1 + 0]'hj).castSucc = (σ (Q[d0 + 0]'hd0_len)).castSucc at h1
          have hz_eq' : Q[d0 + 0]'hd0_len = z0 := by
            simp only [z0, case3Z0_def, add_zero, Q, P, d0]
          rw [hj_eq, hz_eq'] at h1
          exact h1
        rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hz0_notP
        have ha_val : (a : ℕ) = (σ z0 : ℕ) := by rw [ha_val_def, hw_q, Fin.val_castSucc]
        have hz_val : (z : ℕ) = (z0 : ℕ) := by rw [hz_eq, Fin.val_castSucc]
        apply hz0_notP
        omega
      · have hlt_idx : d0 + 1 + k < Q.length := by dsimp only [Q, P, d0] at hj ⊢; omega
        have hlt_k : d0 + (k + 1) < Q.length := by dsimp only [Q, P, d0] at hj ⊢; omega
        have hprev_lt : (Q[d0 + 1 + k]'hlt_idx).castSucc < q0.castSucc := by
          rw [Fin.castSucc_lt_castSucc_iff, ← hj_eq]
          exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) (d0 + 1 + k)
            (d0 + 1 + (k + 1)) hlt_idx hj (by omega)
        have hw_q : w q0.castSucc = (σ (Q[d0 + 1 + k]'hlt_idx)).castSucc := by
          have h1 := hw_gt (k + 1) hj
          change w (Q[d0 + 1 + (k + 1)]'hj).castSucc = (σ (Q[d0 + (k + 1)]'hlt_k)).castSucc at h1
          have hprev_eq : Q[d0 + (k + 1)]'hlt_k = Q[d0 + 1 + k]'hlt_idx :=
            getElem_eq hlt_k hlt_idx (by omega)
          rw [hj_eq, hprev_eq] at h1
          exact h1
        exact hcheck_pred (d0 + 1 + k) (by dsimp only [Q, P, d0] at *; omega) hlt_idx hprev_lt hw_q

end CriticalAnalysis

end Papers.arxiv_2508_12717
