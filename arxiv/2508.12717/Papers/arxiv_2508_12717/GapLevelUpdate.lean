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

public import Papers.arxiv_2508_12717.GapLevelBijection

/-!
# $g$-Gap $h$-Level Excedance-Letter Position and Denert Update Equations

This module establishes the Case 2 and Case 3 $g$-gap $h$-level excedance-letter position and
Denert update proofs for `phiGapLevelDen`, assembling equation
of Theorem 4.1 in `arXiv:2508.12717` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.gGapLevelExcedanceLetterPos_phiGapLevelDen_lt`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceLetterPos_phiGapLevelDen_ge`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceLetterPos_phiGapLevelDen`: exact update of
  `gGapLevelExcedanceLetterPos g h` under `phiGapLevelDen`.
* `Papers.arxiv_2508_12717.gGapLevelDenert_phiGapLevelDen`: exact shift
  `(phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + c`.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`: Section 4, Case 2 and
  Case 3 proofs (lines 1082--1177) of equation in Theorem 4.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Case 2 excedance-letter position and Denert updates -/

section Case2Updates

private lemma case2_excedanceLetterPos {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      (σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let B := case2B σ hc1 hc2
  let Qright := case2Qright σ hc1 hc2
  let Blist := sortedByValPosList σ B
  let Qlist := sortedPosList Qright
  let Bcast := Blist.map Fin.castSucc
  let Qcast := Qlist.map Fin.castSucc
  let w := phiGapLevelDen g h m σ c
  have hBne := case2Blist_ne hg σ hc1 hc2
  have hQne := case2Qlist_ne hg σ hc1 hc2
  obtain ⟨_, hnot, hB_lt, hB_last, hQ_head, hQ_succ, hQ_last⟩ := case2_apply_eval hg σ hc1 hc2
  have hed_pos := case2Ed_pos_le hg σ hc1 hc2
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [mem_gGapLevelExcedanceLetterPos_iff, Fin.val_last, Finset.mem_map,
      Fin.coe_castSuccEmb]
    refine ⟨fun ⟨hle, _⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ absurd hi (Fin.castSucc_lt_last i).ne⟩
    have hlast_eq := hQ_last hQne; rw [hlast_eq, Fin.val_castSucc] at hle
    have := (σ (Qlist.getLast hQne)).isLt; omega
  · simp only [mem_gGapLevelExcedanceLetterPos_iff, Fin.val_castSucc, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    by_cases hiP : i ∈ P
    · refine ⟨fun _ ↦ (mem_gGapLevelExcedanceLetterPos_iff σ g h i).mp hiP, fun _ ↦ ?_⟩
      have hi_notQ := not_mem_map_castSucc_append_last (mem_sortedPosList_iff Qright)
        (fun hiQ ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp hiQ).1) hiP)
      by_cases hiB : i ∈ B
      · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((mem_sortedByValPosList_iff σ B i).mpr hiB)
        have hj_lt_B : j < Blist.length := hj
        by_cases hj1 : j + 1 < Blist.length
        · have hw_i : w i.castSucc = (σ Blist[j + 1]).castSucc := by
            have h := hB_lt j hj1; rwa [hj_eq] at h
          have hlt_σ : σ Blist[j] < σ Blist[j + 1] := by
            have hj_m : j < (Blist.map σ).length := by simp only [List.length_map]; exact hj_lt_B
            have hj1_m : j + 1 < (Blist.map σ).length := by simp only [List.length_map]; exact hj1
            simpa only [List.getElem_map] using List.pairwise_iff_getElem.mp
              (pairwise_lt_map_sortedByValPosList σ B) j (j + 1) hj_m hj1_m (Nat.lt_succ_self j)
          rw [hj_eq] at hlt_σ; rw [mem_gGapLevelExcedanceLetterPos_iff] at hiP
          change (i : ℕ) + g ≤ (w i.castSucc : ℕ) ∧ h ≤ (w i.castSucc : ℕ) + 1
          rw [hw_i, Fin.val_castSucc]; have := Fin.lt_def.mp hlt_σ; omega
        · have hj_last : j = Blist.length - 1 := by omega
          have hi_last : i = Blist.getLast hBne := by
            rw [List.getLast_eq_getElem hBne]; subst hj_last; exact hj_eq.symm
          have hw_i : w i.castSucc = Fin.last m := by have h := hB_last hBne; rwa [← hi_last] at h
          rw [mem_gGapLevelExcedanceLetterPos_iff] at hiP; have := (σ i).isLt
          change (i : ℕ) + g ≤ (w i.castSucc : ℕ) ∧ h ≤ (w i.castSucc : ℕ) + 1
          rw [hw_i, Fin.val_last]; omega
      · have hi_notB := not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ B) hiB
        have hw_i : w i.castSucc = (σ i).castSucc := by
          dsimp only [w]
          rw [hnot i.castSucc hi_notB hi_notQ, insertLast_last_apply_castSucc]
        rw [mem_gGapLevelExcedanceLetterPos_iff] at hiP
        change (i : ℕ) + g ≤ (w i.castSucc : ℕ) ∧ h ≤ (w i.castSucc : ℕ) + 1
        rw [hw_i, Fin.val_castSucc]; exact hiP
    · refine ⟨fun hwi ↦ False.elim ?_, fun hiP' ↦
        absurd ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr hiP') hiP⟩
      have hi_notB := not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ B)
        (fun hiB ↦ hiP (Finset.mem_filter.mp hiB).1)
      by_cases hip : (i : ℕ) < case2Pos σ hc1 hc2
      · have hi_notQ : i.castSucc ∉ Qcast ++ [Fin.last m] :=
          not_mem_map_castSucc_append_last (mem_sortedPosList_iff Qright)
            (fun hiQ ↦ by have := (Finset.mem_filter.mp hiQ).2; omega)
        have hw_i : w i.castSucc = (σ i).castSucc := by
          dsimp only [w]
          rw [hnot i.castSucc hi_notB hi_notQ, insertLast_last_apply_castSucc]
        change (i : ℕ) + g ≤ (w i.castSucc : ℕ) ∧ h ≤ (w i.castSucc : ℕ) + 1 at hwi
        rw [hw_i, Fin.val_castSucc] at hwi
        exact hiP ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr hwi)
      · have hiQ : i ∈ Qright := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hiP, not_lt.mp hip⟩
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((mem_sortedPosList_iff Qright i).mpr hiQ)
        rcases j with _ | j'
        · have hi_head : i = Qlist.head hQne := by rw [List.head_eq_getElem, hj_eq]
          have hw_i : w i.castSucc = (case2Ed σ hc1 hc2).castSucc := by
            have h := hQ_head hQne; rwa [← hi_head] at h
          change (i : ℕ) + g ≤ (w i.castSucc : ℕ) ∧ h ≤ (w i.castSucc : ℕ) + 1 at hwi
          rw [hw_i, Fin.val_castSucc] at hwi; omega
        · have hj'_lt : j' < Qlist.length := Nat.lt_of_succ_lt hj
          have hw_i : w i.castSucc = (σ Qlist[j']).castSucc := by
            have h := hQ_succ j' hj; rwa [hj_eq] at h
          have hlt_q : Qlist[j'] < i := by
            rw [← hj_eq]
            exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Qright) j' (j' + 1)
              hj'_lt hj (Nat.lt_succ_self j')
          have hq'_Pc := (Finset.mem_filter.mp ((mem_sortedPosList_iff Qright Qlist[j']).mp
            (List.getElem_mem hj'_lt))).1
          rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hq'_Pc
          dsimp only [w] at hw_i; rw [hw_i, Fin.val_castSucc] at hwi
          have := Fin.lt_def.mp hlt_q; exact hq'_Pc ⟨by omega, hwi.2⟩

private lemma case2_gGapLevelDenert_excl {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    ((phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h |>.inversions
        (phiGapLevelDen g h m σ c)).card + (case2B σ hc1 hc2).card =
      ((σ.gGapLevelExcedanceLetterPos g h).inversions σ).card + ((c : ℕ) + 1 - g) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let ed := case2Ed σ hc1 hc2
  let p := case2Pos σ hc1 hc2
  let Aset : Finset (Fin m) := P.filter fun i : Fin m ↦ σ i < ed
  let B := case2B σ hc1 hc2
  let Cset : Finset (Fin m) := P.filter fun i : Fin m ↦ p ≤ (i : ℕ)
  let Blist := sortedByValPosList σ B
  let Bcast := Blist.map Fin.castSucc
  let Qcast := (sortedPosList (case2Qright σ hc1 hc2)).map Fin.castSucc
  let τ := insertMaxPerm (Fin.last m) σ
  let σ' := τ * (Bcast ++ [Fin.last m]).formPerm
  let w := phiGapLevelDen g h m σ c
  have hw_eq : w = σ' * (Qcast ++ [Fin.last m]).reverse.formPerm :=
    phiGapLevelDen_case2 hg σ hc1 hc2
  have hed_pos := case2Ed_pos_le hg σ hc1 hc2
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    case2_excedanceLetterPos hg hhm σ hc1 hc2
  have hBne := case2Blist_ne hg σ hc1 hc2
  have hB_nd := case2Bcast_nodup σ hc1 hc2
  have hC_gt_ed : ∀ i ∈ Cset, ed < σ i := fun i hi ↦ by
    rw [Finset.mem_filter, mem_gGapLevelExcedanceLetterPos_iff] at hi
    exact Fin.lt_def.mpr (by omega)
  have hP_eq : P = Aset ∪ B ∪ Cset := by
    ext i; simp only [Finset.mem_union, Aset, B, case2B_def, Cset, Finset.mem_filter]
    refine ⟨fun hiP ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    by_cases hip : (i : ℕ) < p
    · exact (lt_or_ge (σ i) ed).elim (fun h ↦ Or.inl (Or.inl ⟨hiP, h⟩))
        (fun h ↦ Or.inl (Or.inr ⟨hiP, hip, h⟩))
    · exact Or.inr ⟨hiP, not_lt.mp hip⟩
  have hAB_disj : Disjoint Aset B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    (Finset.mem_filter.mp hiA).2.not_ge (Finset.mem_filter.mp hiB).2.2
  have hAC_disj : Disjoint Aset Cset := Finset.disjoint_left.mpr fun i hiA hiC ↦
    (Finset.mem_filter.mp hiA).2.asymm (hC_gt_ed i hiC)
  have hBC_disj : Disjoint B Cset := Finset.disjoint_left.mpr fun i hiB hiC ↦ by
    have := (Finset.mem_filter.mp hiB).2.1; have := (Finset.mem_filter.mp hiC).2; omega
  have hA_card : Aset.card = P.card + g - 1 - (c : ℕ) := by
    rw [show Aset.card = ((P.image σ).filter fun v ↦ v < ed).card from by
      rw [← Finset.card_image_of_injective Aset σ.injective]; congr 1; ext v
      simp only [Finset.mem_image, Finset.mem_filter, Aset]
      exact ⟨fun ⟨a, ⟨ha, h⟩, e⟩ ↦ ⟨⟨a, ha, e⟩, e ▸ h⟩,
        fun ⟨⟨a, ha, e⟩, h⟩ ↦ ⟨a, ⟨ha, e ▸ h⟩, e⟩⟩]
    exact card_filter_lt_sort_getElem (P.image σ) (by
      rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; dsimp only [P]; omega)
  have hBC_card : B.card + Cset.card = (c : ℕ) + 1 - g := by
    have hP_card : P.card = Aset.card + B.card + Cset.card := by
      rw [hP_eq, Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨hAC_disj, hBC_disj⟩),
        Finset.card_union_of_disjoint hAB_disj]
    dsimp only [P] at hA_card hP_card; omega
  let Acast := Aset.map Fin.castSuccEmb
  let Ccast := Cset.map Fin.castSuccEmb
  have hnotB : ∀ S : Finset (Fin m), Disjoint S B →
      Disjoint (S.map Fin.castSuccEmb) (Bcast ++ [Fin.last m]).toFinset := fun S hdisj ↦
    Finset.disjoint_left.mpr fun k hkS hkB ↦ by
      rcases Finset.mem_map.mp hkS with ⟨a, ha, rfl⟩
      exact not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ B)
        (Finset.disjoint_left.mp hdisj ha) (List.mem_toFinset.mp hkB)
  have hA_disj_Blist := hnotB Aset hAB_disj
  have hC_disj_Blist := hnotB Cset hBC_disj.symm
  have hσ'_eq_τ : ∀ S : Finset (Fin (m + 1)), Disjoint S (Bcast ++ [Fin.last m]).toFinset →
      ∀ k ∈ S, σ' k = τ k := fun S hdisj k hk ↦ forwardCycle_apply_of_notMem τ Bcast _
    (fun hm ↦ Finset.disjoint_left.mp hdisj hk (List.mem_toFinset.mpr hm))
  have hτ_lt_last : ∀ i : Fin m, τ i.castSucc < τ (Fin.last m) := fun i ↦ by
    dsimp only [τ]; rw [insertLast_last_apply_castSucc, insertLast_last_apply_last]
    exact Fin.castSucc_lt_last _
  have hPw_eq : P.map Fin.castSuccEmb = Acast ∪ Bcast.toFinset ∪ Ccast := by
    rw [hP_eq, Finset.map_union, Finset.map_union,
      map_castSucc_toFinset_eq (mem_sortedByValPosList_iff σ B)]
  have hPw_congr : (P.map Fin.castSuccEmb).inversions w = (P.map Fin.castSuccEmb).inversions σ' :=
    Finset.inversions_congr fun k hk ↦ by
      rcases Finset.mem_map.mp hk with ⟨i, hiP, rfl⟩
      simpa only [Fin.coe_castSuccEmb] using hw_eq ▸ rightShiftCycle_apply_of_notMem σ' Qcast _
        (not_mem_map_castSucc_append_last (mem_sortedPosList_iff _)
          fun hiQ ↦ (Finset.mem_compl.mp (Finset.mem_filter.mp hiQ).1) hiP)
  have hB_ord : (Bcast.map τ).Pairwise (· < ·) := by
    have hmap : Bcast.map τ = (Blist.map σ).map Fin.castSucc := by
      simp [Bcast, τ, Function.comp_def]
    rw [hmap]; exact pairwise_lt_map_castSucc (pairwise_lt_map_sortedByValPosList σ B)
  have hB_inv : (Bcast.toFinset.inversions σ').card = (Bcast.toFinset.inversions τ).card := by
    refine card_inversions_forwardCycle τ Bcast (Fin.last m) hB_nd hB_ord fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact hτ_lt_last b
  have hAB_inv : (Acast.crossInversions σ' Bcast.toFinset).card =
      (Acast.crossInversions τ Bcast.toFinset).card := by
    refine card_crossInversions_left_forwardCycle τ Bcast (Fin.last m) hB_nd hA_disj_Blist
      (fun a ha x hx ↦ ?_) (fun a ha ↦ ?_)
    · rcases Finset.mem_map.mp ha with ⟨i, hiA, rfl⟩; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      rw [mem_sortedByValPosList_iff] at hb
      simpa [τ, insertLast_last_apply_castSucc] using
        lt_of_lt_of_le (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hb).2.2
    · rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact hτ_lt_last i
  have hBC_inv : (Bcast.toFinset.crossInversions σ' Ccast).card =
      (Bcast.toFinset.crossInversions τ Ccast).card + Ccast.card := by
    refine card_crossInversions_right_forwardCycle τ Bcast (Fin.last m)
      (mt List.map_eq_nil_iff.mp hBne) hB_nd hC_disj_Blist (fun x hx c' hc' ↦ ?_)
      (fun c' hc' ↦ ?_) (fun c' hc' ↦ ?_)
    · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; rcases Finset.mem_map.mp hc' with ⟨k, hkC, rfl⟩
      have := (Finset.mem_filter.mp ((mem_sortedByValPosList_iff σ B b).mp hb)).2.1
      have := (Finset.mem_filter.mp hkC).2
      exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (by omega))
    · rcases Finset.mem_map.mp hc' with ⟨k, hkC, rfl⟩
      rw [show Bcast.head _ = (Blist.head hBne).castSucc by simp [Bcast]]
      simpa only [τ, Blist, B, Fin.coe_castSuccEmb, insertLast_last_apply_castSucc,
        case2B_head_val hg σ hc1 hc2 hBne, Fin.castSucc_lt_castSucc_iff] using hC_gt_ed k hkC
    · rcases Finset.mem_map.mp hc' with ⟨k, _, rfl⟩; exact hτ_lt_last k
  have hAC_cd := (Finset.disjoint_map Fin.castSuccEmb).mpr hAC_disj
  have hBcd := map_castSucc_toFinset_eq (mem_sortedByValPosList_iff σ B)
  have hBcd1 : Disjoint Acast Bcast.toFinset :=
    hBcd.symm ▸ (Finset.disjoint_map Fin.castSuccEmb).mpr hAB_disj
  have hBcd2 : Disjoint Bcast.toFinset Ccast :=
    hBcd.symm ▸ (Finset.disjoint_map Fin.castSuccEmb).mpr hBC_disj
  have hsplit_τ := Finset.card_inversions_union_union_of_pairwiseDisjoint τ hBcd1 hAC_cd hBcd2
  rw [← hPw_eq, card_inversions_map_of_lt Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)
    P σ τ (fun i _ ↦ insertLast_last_apply_castSucc σ i)] at hsplit_τ
  change ((w.gGapLevelExcedanceLetterPos g h).inversions w).card + B.card =
    (P.inversions σ).card + ((c : ℕ) + 1 - g)
  rw [hPw, hPw_congr, hPw_eq,
    Finset.card_inversions_union_union_of_pairwiseDisjoint σ' hBcd1 hAC_cd hBcd2,
    Finset.inversions_congr (hσ'_eq_τ Acast hA_disj_Blist), hB_inv,
    Finset.inversions_congr (hσ'_eq_τ Ccast hC_disj_Blist), hAB_inv,
    Finset.crossInversions_congr (hσ'_eq_τ Acast hA_disj_Blist) (hσ'_eq_τ Ccast hC_disj_Blist),
    hBC_inv, Finset.card_map]
  dsimp only [Acast, Ccast, P, B] at *; omega

private lemma case2_gGapLevelDenert_nexcl {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (((phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h)ᶜ.inversions
        (phiGapLevelDen g h m σ c)).card =
      ((σ.gGapLevelExcedanceLetterPos g h)ᶜ.inversions σ).card + (case2B σ hc1 hc2).card +
        (g - 1) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let ed := case2Ed σ hc1 hc2
  let p := case2Pos σ hc1 hc2
  let B := case2B σ hc1 hc2
  let Qleft : Finset (Fin m) := Pᶜ.filter fun i : Fin m ↦ (i : ℕ) < p
  let Qright := case2Qright σ hc1 hc2
  let Blist := sortedByValPosList σ B
  let Qlist := sortedPosList Qright
  let Bcast := Blist.map Fin.castSucc
  let Qcast := Qlist.map Fin.castSucc
  let τ := insertMaxPerm (Fin.last m) σ
  let σ' := τ * (Bcast ++ [Fin.last m]).formPerm
  let w := phiGapLevelDen g h m σ c
  let QleftCast := Qleft.map Fin.castSuccEmb
  let QcastFin := Qright.map Fin.castSuccEmb
  let QrightExt := (Qcast ++ [Fin.last m]).toFinset
  have hw_eq : w = σ' * (Qcast ++ [Fin.last m]).reverse.formPerm :=
    phiGapLevelDen_case2 hg σ hc1 hc2
  have hed_pos := case2Ed_pos_le hg σ hc1 hc2
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    case2_excedanceLetterPos hg hhm σ hc1 hc2
  have hBne := case2Blist_ne hg σ hc1 hc2
  have hσ'_eq_Pc : ∀ S : Finset (Fin m), S ⊆ Pᶜ →
      ∀ k ∈ S.map Fin.castSuccEmb, σ' k = τ k := fun S hS k hk ↦ by
    rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
    exact forwardCycle_apply_of_notMem τ Bcast (Fin.last m) <|
      not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ B)
        fun hiB ↦ Finset.mem_compl.mp (hS hi) (Finset.mem_filter.mp hiB).1
  have hσ'_Qleft := hσ'_eq_Pc Qleft (Finset.filter_subset _ _)
  have hσ'_Qcast := hσ'_eq_Pc Qright (Finset.filter_subset _ _)
  have hPwc_eq : (w.gGapLevelExcedanceLetterPos g h)ᶜ = QleftCast ∪ QrightExt := by
    rw [hPw]; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [QleftCast, QrightExt, Finset.mem_map, (Fin.castSucc_lt_last _).ne]
    · simp only [Finset.mem_compl, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj,
        exists_eq_right, Finset.mem_union, QleftCast, QrightExt, Qleft, Qcast, List.mem_toFinset,
        List.mem_append, List.mem_map, List.mem_singleton, Fin.castSucc_ne_last, or_false,
        mem_sortedPosList_iff, Qlist, Qright, case2Qright_def, Finset.mem_filter]
      exact ⟨fun hiP ↦ (lt_or_ge (i : ℕ) p).imp (⟨hiP, ·⟩) (⟨hiP, ·⟩),
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
  have hdisj_Q : Disjoint QleftCast QrightExt := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rcases Finset.mem_map.mp hk1 with ⟨i, hi, rfl⟩
    exact not_mem_map_castSucc_append_last (mem_sortedPosList_iff Qright) (fun hiQ ↦ by
      have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hiQ).2; omega)
      (List.mem_toFinset.mp hk2)
  have hdisj_Q_cast : Disjoint QleftCast QcastFin := by
    refine (Finset.disjoint_map Fin.castSuccEmb).mpr (Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_)
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hQleft_w_τ : QleftCast.inversions w = QleftCast.inversions τ :=
    Finset.inversions_congr fun k hk ↦ by
      rw [hw_eq, rightShiftCycle_apply_of_notMem σ' Qcast (Fin.last m)
        (fun hm ↦ Finset.disjoint_left.mp hdisj_Q hk (List.mem_toFinset.mpr hm)),
        hσ'_Qleft k hk]
  have hBcast_ne : Bcast ≠ [] := mt List.map_eq_nil_iff.mp hBne
  have hσ'_last : σ' (Fin.last m) = ed.castSucc := by
    dsimp only [σ']
    rw [forwardCycle_apply_right τ Bcast (Fin.last m) hBcast_ne,
      show Bcast.head hBcast_ne = (Blist.head hBne).castSucc by simp [Bcast]]
    dsimp only [τ]; rw [insertLast_last_apply_castSucc, case2B_head_val hg σ hc1 hc2 hBne]
  have hQright_card : (QcastFin.filter fun x ↦ σ' x < σ' (Fin.last m)).card =
      B.card + (g - 1) := by
    have hfilt_eq : (QcastFin.filter fun x ↦ σ' x < σ' (Fin.last m)).card =
        (Finset.univ.filter fun i : Fin m ↦ p ≤ (i : ℕ) ∧ (σ i : ℕ) < (ed : ℕ)).card := by
      refine (Finset.card_bij (s := Finset.univ.filter fun i : Fin m ↦ p ≤ (i : ℕ) ∧
          (σ i : ℕ) < (ed : ℕ)) (t := QcastFin.filter fun x ↦ σ' x < σ' (Fin.last m))
        (fun i _ ↦ i.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_).symm
      · intro i hi; rw [Finset.mem_filter] at hi ⊢
        have hiPc : i ∈ Pᶜ := Finset.mem_compl.mpr fun h ↦ by
          rw [mem_gGapLevelExcedanceLetterPos_iff] at h; omega
        have hi_mem : i.castSucc ∈ QcastFin :=
          Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hiPc, hi.2.1⟩, rfl⟩
        rw [hσ'_Qcast _ hi_mem]; dsimp only [τ]
        rw [insertLast_last_apply_castSucc, hσ'_last, Fin.castSucc_lt_castSucc_iff]
        exact ⟨hi_mem, Fin.lt_def.mpr hi.2.2⟩
      · intro x hx; rw [Finset.mem_filter] at hx
        rcases Finset.mem_map.mp hx.1 with ⟨i, hiQ, rfl⟩
        have hlt := hx.2
        rw [hσ'_Qcast _ hx.1] at hlt; dsimp only [τ] at hlt; simp only [Fin.coe_castSuccEmb] at hlt
        rw [insertLast_last_apply_castSucc, hσ'_last, Fin.castSucc_lt_castSucc_iff] at hlt
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiQ).2,
          Fin.lt_def.mp hlt⟩, rfl⟩
    have hB_eq : B = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < p ∧ (ed : ℕ) ≤ (σ i : ℕ) := by
      ext i; simp only [B, case2B_def, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_gGapLevelExcedanceLetterPos_iff, ed, p]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, Fin.le_def.mp h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨by omega, by omega⟩, h1, Fin.le_def.mpr h2⟩⟩
    rw [hfilt_eq, hB_eq]; exact card_filter_gGap_dumont σ hg hed_pos.2.2.1 (Nat.le_of_lt ed.isLt)
  have hpw_Q : (Qcast ++ [Fin.last m]).Pairwise (· < ·) :=
    pairwise_lt_append_last (pairwise_lt_sortedPosList Qright)
  have hQright_inv : (QrightExt.inversions w).card =
      (QcastFin.inversions τ).card + B.card + (g - 1) := by
    have h_rs := card_inversions_rightShiftCycle σ' Qcast (Fin.last m) hpw_Q
    rw [← hw_eq, map_castSucc_toFinset_eq (mem_sortedPosList_iff Qright)] at h_rs
    rw [h_rs, Finset.inversions_congr hσ'_Qcast, hQright_card]; dsimp only [QcastFin] at *; omega
  have hcross_w_τ : (QleftCast.crossInversions w QrightExt).card =
      (QleftCast.crossInversions τ QcastFin).card := by
    have h_lt_Q : ∀ a ∈ QleftCast, ∀ q ∈ Qcast ++ [Fin.last m], a < q := fun a ha q hq ↦ by
      rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hq
      rcases hq with ⟨q', hq', rfl⟩ | rfl
      · rw [mem_sortedPosList_iff] at hq'
        have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hq').2
        exact Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (by omega))
      · exact Fin.castSucc_lt_last i
    have h_lt_last : ∀ a ∈ QleftCast, σ' a < σ' (Fin.last m) := fun a ha ↦ by
      rw [hσ'_Qleft a ha, hσ'_last]
      rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
      have hiPc := (Finset.mem_filter.mp hi).1; have hip := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hiPc
      have hσ_lt_ed : (σ i : ℕ) < (ed : ℕ) := by by_contra hge; exact hiPc ⟨by omega, by omega⟩
      simpa only [τ, Fin.coe_castSuccEmb, insertLast_last_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff] using Fin.lt_def.mpr hσ_lt_ed
    have h_crs :=
      card_crossInversions_rightShiftCycle σ' Qcast (Fin.last m) hpw_Q h_lt_Q h_lt_last
    rw [← hw_eq, map_castSucc_toFinset_eq (mem_sortedPosList_iff Qright)] at h_crs
    rw [h_crs, Finset.crossInversions_congr hσ'_Qleft hσ'_Qcast]
  have hPc_eq : Pᶜ.map Fin.castSuccEmb = QleftCast ∪ QcastFin := by
    rw [← Finset.map_union]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Qleft, Qright, case2Qright_def]
    exact ⟨fun hi ↦ (lt_or_ge (i : ℕ) p).imp (⟨hi, ·⟩) (⟨hi, ·⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
  have hPc_card : ((QleftCast ∪ QcastFin).inversions τ).card = (Pᶜ.inversions σ).card := by
    rw [← hPc_eq]
    exact card_inversions_map_of_lt Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)
      Pᶜ σ τ (fun i _ ↦ insertLast_last_apply_castSucc σ i)
  change ((w.gGapLevelExcedanceLetterPos g h)ᶜ.inversions w).card =
    (Pᶜ.inversions σ).card + B.card + (g - 1)
  rw [hPwc_eq, Finset.card_inversions_union_of_disjoint w hdisj_Q, hQleft_w_τ, hQright_inv,
    hcross_w_τ]
  have hτ_union := Finset.card_inversions_union_of_disjoint τ hdisj_Q_cast
  rw [hPc_card] at hτ_union; dsimp only [QcastFin] at *; omega

private lemma case2_gGapLevelDenert {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let w := phiGapLevelDen g h m σ c
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    case2_excedanceLetterPos hg hhm σ hc1 hc2
  have hEXCL := case2_gGapLevelDenert_excl hg hhm σ hc1 hc2
  have hNEXCL := case2_gGapLevelDenert_nexcl hg hhm σ hc1 hc2
  have hsum : (∑ k ∈ w.gGapLevelExcedanceLetterPos g h, ((k : ℕ) + g)) =
      ∑ i ∈ P, ((i : ℕ) + g) := by rw [hPw, Finset.sum_map]; simp
  rw [gGapLevelDenert_def, gGapLevelDenert_def]
  change (∑ k ∈ w.gGapLevelExcedanceLetterPos g h, ((k : ℕ) + g)) +
      (w.gGapLevelExcedanceLetterPos g h |>.inversions w).card +
      ((w.gGapLevelExcedanceLetterPos g h)ᶜ.inversions w).card =
    (∑ i ∈ P, ((i : ℕ) + g)) + (P.inversions σ).card + (Pᶜ.inversions σ).card + (c : ℕ)
  dsimp only [P, w] at hsum hEXCL hNEXCL ⊢; omega

end Case2Updates

/-! ### Case 3 excedance-letter position and Denert updates -/

section Case3Updates

private lemma case3_excedanceLetterPos {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      insert (case3Z0 hg σ hc).castSucc
        ((σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Q := sortedPosList Pᶜ
  let d0 := case3D0 σ c (g := g) (h := h)
  let z0 := case3Z0 hg σ hc
  obtain ⟨_, hw_z, hw_P, hw_lt, hw_gt, hw_last⟩ := case3_apply_eval hg σ hc
  have hz_arith := case3Z0_val_add_ge hg σ hc
  have hcm : (c : ℕ) ≤ m := Nat.le_of_lt_succ c.isLt
  have hz_le_m : (z0 : ℕ) + g ≤ m := by omega
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [mem_gGapLevelExcedanceLetterPos_iff, Fin.val_last, Finset.mem_insert,
      Finset.mem_map, Fin.coe_castSuccEmb]
    refine ⟨fun ⟨hle, _⟩ ↦ ?_, fun hm ↦ hm.elim (fun h1 ↦ absurd h1 (Fin.castSucc_lt_last z0).ne')
      (fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne)⟩
    rw [hw_last, Fin.val_castSucc] at hle
    have := (σ (Q[Q.length - 1]'(Nat.sub_lt
      (Nat.zero_lt_of_lt (case3D0_lt_length hg σ hc)) one_pos))).isLt; omega
  · simp only [mem_gGapLevelExcedanceLetterPos_iff, Finset.mem_insert, Fin.castSucc_inj,
      Finset.mem_map, Fin.coe_castSuccEmb, exists_eq_right]
    by_cases hiz : i = z0
    · subst hiz; rw [hw_z, Fin.val_last]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hz_le_m, hhm⟩⟩
    · by_cases hiP : i ∈ P
      · have hwi_eq := hw_P i hiP; rw [hwi_eq, Fin.val_castSucc]
        exact ⟨fun _ ↦ Or.inr ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mp hiP),
          fun _ ↦ (mem_gGapLevelExcedanceLetterPos_iff σ g h i).mp hiP⟩
      · have hiQ : i ∈ Q := (mem_sortedPosList_iff Pᶜ i).mpr (Finset.mem_compl.mpr hiP)
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hiQ
        rcases lt_trichotomy j d0 with hjd | rfl | hjd
        · have hwi_eq := hw_lt j hjd; rw [hj_eq] at hwi_eq; rw [hwi_eq, Fin.val_castSucc]
          refine ⟨fun hwi ↦ False.elim
              (hiP ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr hwi)),
            fun hm ↦ hm.elim (fun h1 ↦ absurd h1 hiz)
              (fun h2 ↦ absurd ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr h2) hiP)⟩
        · exact False.elim (hiz hj_eq.symm)
        · obtain ⟨j', rfl⟩ : ∃ j', j = d0 + 1 + j' := ⟨j - (d0 + 1), by omega⟩
          have hj_len : d0 + 1 + j' < (sortedPosList Pᶜ).length := hj
          have hwi_eq := hw_gt j' hj_len; rw [hj_eq] at hwi_eq
          have hq_lt : d0 + j' < Q.length := by dsimp only [Q, d0] at hj_len ⊢; omega
          have hlt_q : Q[d0 + j']'hq_lt < i := by
            rw [← hj_eq]
            exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) (d0 + j')
              (d0 + 1 + j') hq_lt hj (by omega)
          have hq_Pc := (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem hq_lt)
          rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff] at hq_Pc
          refine ⟨fun hwi ↦ False.elim ?_, fun hm ↦ hm.elim (fun h1 ↦ absurd h1 hiz)
            (fun h2 ↦ absurd ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr h2) hiP)⟩
          have hq_val : ((Q[d0 + j']'hq_lt : Fin m) : ℕ) + g ≤ (σ (Q[d0 + j']'hq_lt) : ℕ) ∧
              h ≤ (σ (Q[d0 + j']'hq_lt) : ℕ) + 1 → False := by
            intro hmem; exact hq_Pc hmem
          have hwi_val : (i : ℕ) + g ≤ (σ (Q[d0 + j']'hq_lt) : ℕ) ∧
              h ≤ (σ (Q[d0 + j']'hq_lt) : ℕ) + 1 := by
            have hq_proof : Q[d0 + j']'hq_lt =
                (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[
                  case3D0 σ c (g := g) (h := h) + j']'hq_lt := rfl
            rw [hwi_eq, ← hq_proof] at hwi
            simpa only [Fin.val_castSucc] using hwi
          have hlt_nat : ((Q[d0 + j']'hq_lt : Fin m) : ℕ) < (i : ℕ) := Fin.lt_def.mp hlt_q
          exact hq_val ⟨by omega, hwi_val.2⟩

private lemma case3_gGapLevelDenert_nexcl {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    (((phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h)ᶜ.inversions
        (phiGapLevelDen g h m σ c)).card =
      ((σ.gGapLevelExcedanceLetterPos g h)ᶜ.inversions σ).card := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Q := sortedPosList Pᶜ
  let d0 := case3D0 σ c (g := g) (h := h)
  let Qhead := Q.take d0
  let Qtail := Q.drop d0
  let QtailCast := Qtail.map Fin.castSucc
  let τ := insertMaxPerm (Fin.last m) σ
  let w := phiGapLevelDen g h m σ c
  let z0 := case3Z0 hg σ hc
  have hw_eq := (case3_apply_eval hg σ hc).1
  have hd0 := case3D0_lt_length hg σ hc
  have hPw := case3_excedanceLetterPos hg hhm σ hc
  have hQtail_cons : Qtail = z0 :: Q.drop (d0 + 1) := List.drop_eq_getElem_cons hd0
  have hQtailCast_cons : QtailCast = z0.castSucc :: (Q.drop (d0 + 1)).map Fin.castSucc := by
    simp [QtailCast, hQtail_cons]
  have hpw_Q : (QtailCast ++ [Fin.last m]).Pairwise (· < ·) :=
    pairwise_lt_append_last ((pairwise_lt_sortedPosList Pᶜ).sublist (List.drop_sublist d0 Q))
  let QleftCast := (Qhead.map Fin.castSucc).toFinset
  let QtailExt := (QtailCast ++ [Fin.last m]).tail.toFinset
  have hPwc_eq : (w.gGapLevelExcedanceLetterPos g h)ᶜ = QleftCast ∪ QtailExt := by
    dsimp only [w]; rw [hPw]; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [QtailExt, List.mem_toFinset, hQtailCast_cons, List.cons_append, List.tail_cons,
        List.mem_append, List.mem_singleton, or_true, Finset.mem_compl, Finset.mem_union,
        Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_ne_last,
        and_false, exists_false, or_false, (Fin.castSucc_lt_last _).ne', not_false_eq_true]
    · rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, Finset.mem_union]
      dsimp only [QleftCast, QtailExt]
      rw [List.mem_toFinset, List.mem_toFinset, hQtailCast_cons, List.cons_append, List.tail_cons,
        List.mem_append, List.mem_map, List.mem_map, List.mem_singleton]
      simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
      have hQ_split : Qhead ++ z0 :: Q.drop (d0 + 1) = Q := by
        rw [← hQtail_cons]; exact List.take_append_drop d0 Q
      have hnd_split : (Qhead ++ z0 :: Q.drop (d0 + 1)).Nodup :=
        hQ_split.symm ▸ nodup_sortedPosList Pᶜ
      have hz_not_head : z0 ∉ Qhead := fun hm ↦
        (List.nodup_append.mp hnd_split).2.2 z0 hm z0 List.mem_cons_self rfl
      have hz_not_drop : z0 ∉ Q.drop (d0 + 1) :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1
      constructor
      · intro hi_not; rw [not_or] at hi_not
        have hiQ : i ∈ Q := (mem_sortedPosList_iff Pᶜ i).mpr (Finset.mem_compl.mpr hi_not.2)
        rw [← hQ_split, List.mem_append, List.mem_cons] at hiQ
        exact hiQ.elim Or.inl (fun h ↦ h.elim (fun h' ↦ False.elim (hi_not.1 h'))
          (fun h' ↦ Or.inr (Or.inl h')))
      · rintro (hi_head | (hi_drop | hlast))
        · have hqPc := (mem_sortedPosList_iff Pᶜ i).mp (List.mem_of_mem_take hi_head)
          rintro (rfl | hqP)
          · exact hz_not_head hi_head
          · exact (Finset.mem_compl.mp hqPc) hqP
        · have hqPc := (mem_sortedPosList_iff Pᶜ i).mp (List.mem_of_mem_drop hi_drop)
          rintro (rfl | hqP)
          · exact hz_not_drop hi_drop
          · exact (Finset.mem_compl.mp hqPc) hqP
        · exact False.elim ((Fin.castSucc_lt_last i).ne hlast)
  have hAL : ∀ a ∈ QleftCast, ∀ x ∈ QtailCast ++ [Fin.last m], a < x := fun a ha x hx ↦ by
    dsimp only [QleftCast] at ha; rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨q₁, hq₁, rfl⟩
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.getElem_of_mem hq₁
    have hk₁_lt : k₁ < d0 := by simp only [Qhead, List.length_take] at hk₁; omega
    have hq₁_eq : q₁ = Q[k₁]'(hk₁_lt.trans hd0) := by rw [← hk₁_eq, List.getElem_take]
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨q₂, hq₂, rfl⟩ | rfl
    · obtain ⟨k₂, hk₂, hk₂_eq⟩ := List.getElem_of_mem hq₂
      have hk₂_lt : d0 + k₂ < Q.length := by simp only [Qtail, List.length_drop] at hk₂; omega
      rw [Fin.castSucc_lt_castSucc_iff, hq₁_eq, show q₂ = Q[d0 + k₂]'hk₂_lt by
        rw [← hk₂_eq, List.getElem_drop]]
      exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) k₁ (d0 + k₂)
        (hk₁_lt.trans hd0) hk₂_lt (by omega)
    · exact Fin.castSucc_lt_last q₁
  have hdisj_w : Disjoint QleftCast QtailExt := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
    dsimp only [QtailExt] at h2; rw [List.mem_toFinset] at h2
    exact lt_irrefl a (hAL a h1 a (List.mem_of_mem_tail h2))
  have hdisj_τ : Disjoint QleftCast QtailCast.toFinset := Finset.disjoint_left.mpr fun a h1 h2 ↦
    lt_irrefl a (hAL a h1 a (List.mem_append_left [Fin.last m] (List.mem_toFinset.mp h2)))
  have hleft_congr : QleftCast.inversions w = QleftCast.inversions τ :=
    Finset.inversions_congr fun a ha ↦ by
      dsimp only [w]; rw [hw_eq, rightShiftCycle_apply_of_notMem τ QtailCast (Fin.last m)
        (fun hm ↦ lt_irrefl a (hAL a ha a hm))]
  have htail_inv : (QtailExt.inversions w).card = (QtailCast.toFinset.inversions τ).card := by
    dsimp only [w]; rw [hw_eq]
    exact card_inversions_tail_rightShiftCycle τ QtailCast (Fin.last m) hpw_Q
  have hcross_inv : (QleftCast.crossInversions w QtailExt).card =
      (QleftCast.crossInversions τ QtailCast.toFinset).card := by
    dsimp only [w]; rw [hw_eq]
    exact card_crossInversions_tail_rightShiftCycle τ QtailCast (Fin.last m) hpw_Q hAL
  have hPc_eq : Pᶜ.map Fin.castSuccEmb = QleftCast ∪ QtailCast.toFinset := by
    ext k; rw [Finset.mem_union]; dsimp only [QleftCast, QtailCast]
    rw [Finset.mem_map, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
    refine ⟨fun ⟨q, hqPc, heq⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨q, hq, heq⟩ ↦ ⟨q, (mem_sortedPosList_iff Pᶜ q).mp (List.mem_of_mem_take hq), heq⟩)
      (fun ⟨q, hq, heq⟩ ↦ ⟨q, (mem_sortedPosList_iff Pᶜ q).mp (List.mem_of_mem_drop hq), heq⟩)⟩
    have hqQ : q ∈ Q := (mem_sortedPosList_iff Pᶜ q).mpr hqPc
    rw [← List.take_append_drop d0 Q, List.mem_append] at hqQ
    exact hqQ.elim (fun h1 ↦ Or.inl ⟨q, h1, heq⟩) (fun h2 ↦ Or.inr ⟨q, h2, heq⟩)
  have hPc_card :
      ((QleftCast ∪ QtailCast.toFinset).inversions τ).card = (Pᶜ.inversions σ).card := by
    rw [← hPc_eq]
    exact card_inversions_map_of_lt Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)
      Pᶜ σ τ (fun i _ ↦ insertLast_last_apply_castSucc σ i)
  change ((w.gGapLevelExcedanceLetterPos g h)ᶜ.inversions w).card = (Pᶜ.inversions σ).card
  rw [hPwc_eq, Finset.card_inversions_union_of_disjoint w hdisj_w, hleft_congr, htail_inv,
    hcross_inv, ← Finset.card_inversions_union_of_disjoint τ hdisj_τ, hPc_card]

private lemma case3_gGapLevelDenert {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    (phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let w := phiGapLevelDen g h m σ c
  let z0 := case3Z0 hg σ hc
  obtain ⟨_, hw_z0, hw_P, _, _, _⟩ := case3_apply_eval hg σ hc
  have hz_notP : z0 ∉ P := Finset.mem_compl.mp (case3Z0_mem_compl hg σ hc)
  have hPw := case3_excedanceLetterPos hg hhm σ hc
  have hsum : (∑ k ∈ w.gGapLevelExcedanceLetterPos g h, ((k : ℕ) + g)) =
      (∑ i ∈ P, ((i : ℕ) + g)) + (z0 : ℕ) + g := by
    have hz_not_map : z0.castSucc ∉ P.map Fin.castSuccEmb := by
      simpa only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    dsimp only [w]; rw [hPw, Finset.sum_insert hz_not_map, Finset.sum_map]
    simp only [Fin.coe_castSuccEmb, Fin.val_castSucc]; omega
  have hEXCL : (w.gGapLevelExcedanceLetterPos g h |>.inversions w).card =
      (P.inversions σ).card + (P.filter fun i : Fin m ↦ z0 < i).card := by
    let Pcast := P.map Fin.castSuccEmb
    have hz_not_Pcast : z0.castSucc ∉ Pcast := by
      simpa only [Pcast, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
    have hPcast_inv : (Pcast.inversions w).card = (P.inversions σ).card :=
      card_inversions_map_of_lt Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff) P σ w
        (fun i hi ↦ hw_P i hi)
    have hleft_zero : (Pcast.filter fun b ↦ b < z0.castSucc ∧ w z0.castSucc < w b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨_, hlt⟩; rw [hw_z0] at hlt; exact (Fin.le_last _).not_gt hlt
    have hright_v : (Pcast.filter fun b ↦ z0.castSucc < b ∧ w b < w z0.castSucc).card =
        (P.filter fun i : Fin m ↦ z0 < i).card := by
      refine (Finset.card_bij (s := P.filter fun i : Fin m ↦ z0 < i)
        (t := Pcast.filter fun b ↦ z0.castSucc < b ∧ w b < w z0.castSucc)
        (fun i _ ↦ i.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_).symm
      · intro i hi; rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_map.mpr ⟨i, hi.1, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hi.2, ?_⟩
        rw [hw_P i hi.1, hw_z0]; exact Fin.castSucc_lt_last _
      · intro b hb; rw [Finset.mem_filter] at hb
        rcases Finset.mem_map.mp hb.1 with ⟨i, hiP, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiP, Fin.castSucc_lt_castSucc_iff.mp hb.2.1⟩, rfl⟩
    dsimp only [w]; rw [hPw, Finset.card_inversions_insert w hz_not_Pcast, hPcast_inv, hleft_zero,
      add_zero, hright_v]
  have hNEXCL := case3_gGapLevelDenert_nexcl hg hhm σ hc
  rw [gGapLevelDenert_def, gGapLevelDenert_def]
  change (∑ k ∈ w.gGapLevelExcedanceLetterPos g h, ((k : ℕ) + g)) +
      (w.gGapLevelExcedanceLetterPos g h |>.inversions w).card +
      ((w.gGapLevelExcedanceLetterPos g h)ᶜ.inversions w).card =
    (∑ i ∈ P, ((i : ℕ) + g)) + (P.inversions σ).card + (Pᶜ.inversions σ).card + (c : ℕ)
  rw [hsum, hEXCL, hNEXCL]
  have hz_sum := (case3Z0_val_add_ge hg σ hc).2
  change (z0 : ℕ) + g + (P.filter fun i : Fin m ↦ z0 < i).card = (c : ℕ) at hz_sum
  dsimp only [P, w] at *; omega

end Case3Updates

/-! ### Excedance-letter position and Denert update equations -/

section UpdateEquations

/-- In Cases 1 and 2 (`(c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g`),
`phiGapLevelDen g h m σ c` preserves the $g$-gap $h$-level excedance-letter positions under
`Fin.castSuccEmb` (holds for `1 ≤ g` and all `h ≤ m + 1`). -/
theorem gGapLevelExcedanceLetterPos_phiGapLevelDen_lt {g h m : ℕ} (hg : 1 ≤ g)
    (hhm : h ≤ m + 1) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      (σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb :=
  (lt_or_ge (c : ℕ) g).elim (case1_excedanceLetterPos σ)
    (fun hge ↦ case2_excedanceLetterPos hg hhm σ hge hc)

/-- In Case 3 (`(σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)`),
`phiGapLevelDen g h m σ c` inserts the single new $g$-gap $h$-level excedance-letter position
`z0.castSucc` into `(σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb`, where `z0` is the
`(c - s - g)`-th entry of `sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ` (holds for
`1 ≤ g` and all `h ≤ m + 1`). -/
theorem gGapLevelExcedanceLetterPos_phiGapLevelDen_ge {g h m : ℕ} (hg : 1 ≤ g)
    (hhm : h ≤ m + 1) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      insert ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
        (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
          have := Nat.le_of_lt_succ c.isLt; omega)).castSucc
        ((σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb) :=
  case3_excedanceLetterPos hg hhm σ hc

/-- Unified update equation for the $g$-gap $h$-level excedance-letter position finset under
`phiGapLevelDen` (for `1 ≤ g` and `h ≤ m + 1`). -/
theorem gGapLevelExcedanceLetterPos_phiGapLevelDen {g h m : ℕ} (hg : 1 ≤ g)
    (hhm : h ≤ m + 1) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      if hc : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g then
        (σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb
      else
        insert ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
          (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
            rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
            have := Nat.le_of_lt_succ c.isLt; omega)).castSucc
          ((σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb) := by
  by_cases hc : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g
  · rw [dite_eq_left hc]; exact gGapLevelExcedanceLetterPos_phiGapLevelDen_lt hg hhm σ hc
  · rw [dite_eq_right hc]
    exact gGapLevelExcedanceLetterPos_phiGapLevelDen_ge hg hhm σ (not_lt.mp hc)

/-- Exact Denert update identity: for `1 ≤ g` and `h ≤ m + 1`,
`(phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + c`. -/
theorem gGapLevelDenert_phiGapLevelDen {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) := by
  by_cases hc1 : (c : ℕ) < g
  · exact case1_gGapLevelDenert σ hc1
  · by_cases hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g
    · exact case2_gGapLevelDenert hg hhm σ (not_lt.mp hc1) hc2
    · exact case3_gGapLevelDenert hg hhm σ (not_lt.mp hc2)

end UpdateEquations

end Papers.arxiv_2508_12717
