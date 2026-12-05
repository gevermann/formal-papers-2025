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

public import Papers.arxiv_2508_12717.GapLevelCritical

/-!
# Inverse Bijection $\psi_{g,h,n}^{\mathrm{den}}$, Theorem 4.1, and Mahonianity of $g\mathrm{den}_h$

This module constructs the explicit inverse map
$\psi_{g,h,n}^{\mathrm{den}} : \mathfrak{S}_n \to \mathfrak{S}_{n-1} \times \{0, 1, \dots, n-1\}$
(with $n = m + 1$ in $0$-indexed `Fin` coordinates) to `phiGapLevelDen`, proves
`psiGapLevelDen_phiGapLevelDen`, `phiGapLevelDen_bijective`, `phiGapLevelDenEquiv`, and
`newBijection_gGapLevelDenert` completing Theorem 4.1, and
deduces `gGapLevelDenert_isMahonian` and `rDenert_isMahonian` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.maxCriticalNonGGapVal_ne_last_of_le`: proof that
  `maxCriticalNonGGapVal` avoids `Fin.last m` whenever `w⁻¹(last m) + g ≤ m + 1`.
* `Papers.arxiv_2508_12717.psiGapLevelDen`, `Papers.arxiv_2508_12717.psiGapLevelDen_def`,
  `Papers.arxiv_2508_12717.psiGapLevelDen_phiGapLevelDen`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_injective`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_bijective`,
  `Papers.arxiv_2508_12717.phiGapLevelDenEquiv`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_psiGapLevelDen`,
  `Papers.arxiv_2508_12717.newBijection_gGapLevelDenert`: explicit inverse, bijectivity,
  equivalence, and Theorem 4.1.
* `Papers.arxiv_2508_12717.gGapLevelDenert_isMahonian`,
  `Papers.arxiv_2508_12717.rDenert_isMahonian`: Mahonianity of $g\mathrm{den}_h$ and
  $r\mathrm{den}$.
* `Papers.arxiv_2508_12717.gapLevelInverse_witness`: computational witness on `Fin 3` / `Fin 4`.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`: Section 4, inverse
  recovery (lines 1281--1313) and statement of Theorem 4.1 (`\label{Thm-bijection-denl}`,
  lines 995--1014), plus Mahonianity of $g\mathrm{den}_h$ (`\cite{Liu-2024}`, line 1342).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Explicit inverse map $\psi_{g,h,m+1}^{\mathrm{den}}$ and Theorem 4.1 -/

section InverseAndBijection

/-- Under the Case 2 inequality `(w.symm (Fin.last m) : ℕ) + g ≤ a` (with `1 ≤ g`), the
rightmost critical non-$g$-gap excedance-letter `a` is strictly smaller than `Fin.last m`. -/
theorem maxCriticalNonGGapVal_ne_last_of_le {g h m : ℕ} (hg : 1 ≤ g) (w : Perm (Fin (m + 1)))
    (hcond : (w.symm (Fin.last m) : ℕ) + g ≤
        (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) ∧
      h ≤ (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) + 1) :
    maxCriticalNonGGapVal hg (Nat.succ_pos m) w ≠ Fin.last m := fun heq ↦ by
  let q := maxCriticalNonGGapPos hg (Nat.succ_pos m) w
  have hcrit := isCritical_maxCriticalNonGGapPos hg (Nat.succ_pos m) w
  have hq_eq : q = w.symm (Fin.last m) := w.injective (by
    change w q = Fin.last m at heq
    rw [heq, w.apply_symm_apply])
  apply hcrit.1
  rw [isRExcedanceAt_iff]
  change (q : ℕ) + g ≤ (w q : ℕ)
  rw [hq_eq, w.apply_symm_apply, Fin.val_last]
  have h1 := hcond.1
  rw [heq, Fin.val_last] at h1
  exact h1

/-- The explicit inverse map
$\psi_{g,h,m+1}^{\mathrm{den}} : \mathfrak{S}_{m+1} \to \mathfrak{S}_m \times \mathrm{Fin}\ (m + 1)$
to `phiGapLevelDen g h m`. -/
def psiGapLevelDen (g h m : ℕ) (w : Perm (Fin (m + 1))) : Perm (Fin m) × Fin (m + 1) :=
  if hg : 1 ≤ g then
    let z := w.symm (Fin.last m)
    let a := maxCriticalNonGGapVal hg (Nat.succ_pos m) w
    let σ : Perm (Fin m) :=
      if (z : ℕ) + g ≥ m + 1 then
        removeLastPerm w
      else if hcond : (z : ℕ) + g ≤ (a : ℕ) ∧ h ≤ (a : ℕ) + 1 then
        let ed : Fin m := a.castPred (maxCriticalNonGGapVal_ne_last_of_le hg w hcond)
        let p := (ed : ℕ) + 1 - g
        let Pw := w.gGapLevelExcedanceLetterPos g h
        let Bw := Pw.filter fun k : Fin (m + 1) ↦ (k : ℕ) < p ∧ a < w k
        let Qw := (Pwᶜ.erase (Fin.last m)).filter fun k : Fin (m + 1) ↦ p ≤ (k : ℕ)
        let Bcast := sortedByValPosList w Bw
        let Qcast := sortedPosList Qw
        let τ := (w * (Qcast ++ [Fin.last m]).formPerm) * (Bcast ++ [Fin.last m]).reverse.formPerm
        removeLastPerm τ
      else
        let Pw := w.gGapLevelExcedanceLetterPos g h
        let Qtail := insert z ((Pwᶜ.erase (Fin.last m)).filter fun k : Fin (m + 1) ↦ z < k)
        let QtailCast := sortedPosList Qtail
        let τ := w * (QtailCast ++ [Fin.last m]).formPerm
        removeLastPerm τ
    let cNat := w.gGapLevelDenert g h - σ.gGapLevelDenert g h
    let c : Fin (m + 1) := if hc : cNat < m + 1 then ⟨cNat, hc⟩ else 0
    (σ, c)
  else
    (removeLastPerm w, (w.symm (Fin.last m)).rev)

/-- Definitional expansion of `psiGapLevelDen`. -/
lemma psiGapLevelDen_def (g h m : ℕ) (w : Perm (Fin (m + 1))) :
    psiGapLevelDen g h m w =
      if hg : 1 ≤ g then
        let z := w.symm (Fin.last m)
        let a := maxCriticalNonGGapVal hg (Nat.succ_pos m) w
        let σ : Perm (Fin m) :=
          if (z : ℕ) + g ≥ m + 1 then
            removeLastPerm w
          else if hcond : (z : ℕ) + g ≤ (a : ℕ) ∧ h ≤ (a : ℕ) + 1 then
            let ed : Fin m := a.castPred (maxCriticalNonGGapVal_ne_last_of_le hg w hcond)
            let p := (ed : ℕ) + 1 - g
            let Pw := w.gGapLevelExcedanceLetterPos g h
            let Bw := Pw.filter fun k : Fin (m + 1) ↦ (k : ℕ) < p ∧ a < w k
            let Qw := (Pwᶜ.erase (Fin.last m)).filter fun k : Fin (m + 1) ↦ p ≤ (k : ℕ)
            let Bcast := sortedByValPosList w Bw
            let Qcast := sortedPosList Qw
            let τ :=
              (w * (Qcast ++ [Fin.last m]).formPerm) * (Bcast ++ [Fin.last m]).reverse.formPerm
            removeLastPerm τ
          else
            let Pw := w.gGapLevelExcedanceLetterPos g h
            let Qtail := insert z ((Pwᶜ.erase (Fin.last m)).filter fun k : Fin (m + 1) ↦ z < k)
            let QtailCast := sortedPosList Qtail
            let τ := w * (QtailCast ++ [Fin.last m]).formPerm
            removeLastPerm τ
        let cNat := w.gGapLevelDenert g h - σ.gGapLevelDenert g h
        let c : Fin (m + 1) := if hc : cNat < m + 1 then ⟨cNat, hc⟩ else 0
        (σ, c)
      else
        (removeLastPerm w, (w.symm (Fin.last m)).rev) := rfl

private lemma sortedByValPosList_case2_eq {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc1 : g ≤ (c : ℕ))
    (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let w := phiGapLevelDen g h m σ c
    let ed := case2Ed σ hc1 hc2
    let p := (ed : ℕ) + 1 - g
    let Bw := (w.gGapLevelExcedanceLetterPos g h).filter fun k : Fin (m + 1) ↦
      (k : ℕ) < p ∧ ed.castSucc < w k
    sortedByValPosList w Bw = (sortedByValPosList σ (case2B σ hc1 hc2)).map Fin.castSucc := by
  intro w ed p Bw
  let P := σ.gGapLevelExcedanceLetterPos g h
  let B := case2B σ hc1 hc2
  let Blist := sortedByValPosList σ B
  let Bcast := Blist.map Fin.castSucc
  have hBne := case2Blist_ne hg σ hc1 hc2
  obtain ⟨_, hnot, hB_lt, hB_last, _, _, _⟩ := case2_apply_eval hg σ hc1 hc2
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    gGapLevelExcedanceLetterPos_phiGapLevelDen_lt hg hhm σ hc2
  have hp_eq : p = case2Pos σ hc1 hc2 := (case2Pos_def σ hc1 hc2).symm
  have hmem_Bw : ∀ x : Fin (m + 1), x ∈ Bcast ↔ x ∈ Bw := by
    intro x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [Bcast, List.mem_map, Bw, Finset.mem_filter, hPw]
      constructor
      · rintro ⟨a, _, ha⟩; exact absurd ha (Fin.castSucc_lt_last a).ne
      · rintro ⟨hmem, _, _⟩
        rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
        exact absurd ha (Fin.castSucc_lt_last a).ne
    · simp only [Bcast, List.mem_map, Fin.castSucc_inj, exists_eq_right, Bw, Finset.mem_filter,
        hPw, Fin.val_castSucc, hp_eq]
      rw [mem_sortedByValPosList_iff]
      simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
      constructor
      · intro hiB
        obtain ⟨hiP, hip, hied⟩ := (mem_case2B_iff σ hc1 hc2 i).mp hiB
        refine ⟨hiP, hip, ?_⟩
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((mem_sortedByValPosList_iff σ B i).mpr hiB)
        by_cases hj1 : j + 1 < Blist.length
        · have hw_i : w i.castSucc = (σ Blist[j + 1]).castSucc := by
            have := hB_lt j hj1; rwa [hj_eq] at this
          have hj_m : j < (Blist.map σ).length := by rw [List.length_map]; exact hj
          have hj1_m : j + 1 < (Blist.map σ).length := by rw [List.length_map]; exact hj1
          have hlt_σ : σ Blist[j] < σ Blist[j + 1] := by
            simpa only [List.getElem_map] using List.pairwise_iff_getElem.mp
              (pairwise_lt_map_sortedByValPosList σ B) j (j + 1) hj_m hj1_m (Nat.lt_succ_self j)
          rw [hj_eq] at hlt_σ
          rw [hw_i, Fin.castSucc_lt_castSucc_iff]
          exact lt_of_le_of_lt hied hlt_σ
        · have hj_last : j = Blist.length - 1 := by dsimp only [Blist] at *; omega
          have hi_last : i = Blist.getLast hBne := by
            rw [List.getLast_eq_getElem hBne]; subst hj_last; exact hj_eq.symm
          have hw_i : w i.castSucc = Fin.last m := by
            have := hB_last hBne; rwa [← hi_last] at this
          rw [hw_i]; exact Fin.castSucc_lt_last ed
      · rintro ⟨hiP, hip, hwi⟩
        have hiP' : i ∈ P := hiP
        by_contra hi_notB
        have hi_lt_ed : σ i < ed := by
          by_contra hle; exact hi_notB ((mem_case2B_iff σ hc1 hc2 i).mpr ⟨hiP', hip, not_lt.mp hle⟩)
        have hi_not_Bcast : i.castSucc ∉ Bcast ++ [Fin.last m] :=
          not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ B) hi_notB
        have hi_not_Qcast :
            i.castSucc ∉ (sortedPosList (case2Qright σ hc1 hc2)).map Fin.castSucc ++ [Fin.last m] :=
          not_mem_map_castSucc_append_last (mem_sortedPosList_iff _) fun hiQ ↦
            ((mem_case2Qright_iff σ hc1 hc2 i).mp hiQ).1 hiP'
        have hw_i : w i.castSucc = (σ i).castSucc := by
          dsimp only [w]
          rw [hnot i.castSucc hi_not_Bcast hi_not_Qcast, insertLast_last_apply_castSucc]
        rw [hw_i, Fin.castSucc_lt_castSucc_iff] at hwi
        exact hwi.asymm hi_lt_ed
  have hpair_Bcast : (Bcast.map w).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, Bcast] at hi hj
    simp only [List.getElem_map, Bcast]
    have hgj : w Blist[j].castSucc =
        if hj1 : j + 1 < Blist.length then (σ Blist[j + 1]).castSucc else Fin.last m := by
      split_ifs with hj1
      · exact hB_lt j hj1
      · have hj_last : Blist[j] = Blist.getLast hBne := by
          rw [List.getLast_eq_getElem hBne]; congr 1; dsimp only [Blist, B] at *; omega
        rw [hj_last]; exact hB_last hBne
    have hi1 : i + 1 < Blist.length := Nat.lt_of_le_of_lt hij hj
    rw [hB_lt i hi1, hgj]
    split_ifs with hj1
    · rw [Fin.castSucc_lt_castSucc_iff]
      have hi1_m : i + 1 < (Blist.map σ).length := by rw [List.length_map]; exact hi1
      have hj1_m : j + 1 < (Blist.map σ).length := by rw [List.length_map]; exact hj1
      have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_map_sortedByValPosList σ B)
      simpa only [List.getElem_map] using
        hpw (i + 1) (j + 1) hi1_m hj1_m (Nat.succ_lt_succ hij)
    · exact Fin.castSucc_lt_last _
  exact sortedByValPosList_eq_of_mem_iff w hpair_Bcast hmem_Bw

private lemma sortedPosList_case2_Qw_eq {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc1 : g ≤ (c : ℕ))
    (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let w := phiGapLevelDen g h m σ c
    let p := case2Pos σ hc1 hc2
    let Qw := ((w.gGapLevelExcedanceLetterPos g h)ᶜ.erase (Fin.last m)).filter
      fun k : Fin (m + 1) ↦ p ≤ (k : ℕ)
    sortedPosList Qw = (sortedPosList (case2Qright σ hc1 hc2)).map Fin.castSucc := by
  intro w p Qw
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Qlist := sortedPosList (case2Qright σ hc1 hc2)
  have hPw : w.gGapLevelExcedanceLetterPos g h = P.map Fin.castSuccEmb :=
    gGapLevelExcedanceLetterPos_phiGapLevelDen_lt hg hhm σ hc2
  have hmem : ∀ x : Fin (m + 1), x ∈ Qlist.map Fin.castSucc ↔ x ∈ Qw := by
    intro x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [Qlist, List.mem_map, Qw, Finset.mem_filter, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, iff_false]
      rintro ⟨a, _, ha⟩; exact (Fin.castSucc_lt_last a).ne ha
    · simp only [Qlist, List.mem_map, Fin.castSucc_inj, exists_eq_right, mem_sortedPosList_iff,
        mem_case2Qright_iff, Qw, Finset.mem_filter, Finset.mem_erase, Finset.mem_compl, hPw,
        Fin.val_castSucc]
      simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right,
        Fin.castSucc_ne_last, ne_eq, not_false_eq_true, true_and]
      rfl
  exact sortedPosList_eq_of_mem_iff (pairwise_lt_map_castSucc (pairwise_lt_sortedPosList _)) hmem

private lemma sortedPosList_case3_Qtail_eq {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    let w := phiGapLevelDen g h m σ c
    let z := w.symm (Fin.last m)
    let Qtail := insert z (((w.gGapLevelExcedanceLetterPos g h)ᶜ.erase (Fin.last m)).filter
      fun k : Fin (m + 1) ↦ z < k)
    sortedPosList Qtail =
      ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ).drop (case3D0 σ c (g := g) (h := h))
        ).map Fin.castSucc := by
  intro w z Qtail
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Q := sortedPosList Pᶜ
  let d0 := case3D0 σ c (g := g) (h := h)
  let z0 := case3Z0 hg σ hc
  obtain ⟨_, hw_z0, _, _, _, _⟩ := case3_apply_eval hg σ hc
  have hz_eq : z = z0.castSucc := w.injective (by rw [w.apply_symm_apply, hw_z0])
  have hPw : w.gGapLevelExcedanceLetterPos g h = insert z0.castSucc (P.map Fin.castSuccEmb) :=
    gGapLevelExcedanceLetterPos_phiGapLevelDen_ge hg hhm σ hc
  have hd0 := case3D0_lt_length hg σ hc
  have hmem : ∀ x : Fin (m + 1), x ∈ (Q.drop d0).map Fin.castSucc ↔ x ∈ Qtail := by
    intro x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [List.mem_map, Qtail, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨a, _, ha⟩; exact False.elim ((Fin.castSucc_lt_last a).ne ha)
      · intro h; exact absurd (h.trans hz_eq) (Fin.castSucc_lt_last z0).ne'
    · simp only [List.mem_map, Fin.castSucc_inj, exists_eq_right, Qtail, hz_eq, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_erase, Finset.mem_compl, hPw, not_or,
        Fin.castSucc_lt_castSucc_iff]
      constructor
      · intro hi_drop
        by_cases hiz : i = z0
        · exact Or.inl hiz
        · refine Or.inr ⟨⟨Fin.castSucc_ne_last i, ?_⟩, ?_⟩
          · have hi_notP : i ∉ P := Finset.mem_compl.mp
              ((mem_sortedPosList_iff Pᶜ i).mp (List.mem_of_mem_drop hi_drop))
            exact ⟨hiz, by simpa⟩
          · obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hi_drop
            have hk_lt : d0 + k < Q.length := by rw [List.length_drop] at hk; omega
            have hi_eq : Q[d0 + k]'hk_lt = i := by rw [← hk_eq, List.getElem_drop]
            have hk_pos : 0 < k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              subst hk0
              exact hiz (hi_eq.symm.trans (by simp [z0, case3Z0_def, Q, P, d0]))
            rw [← hi_eq]
            exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) d0 (d0 + k)
              hd0 hk_lt (by omega)
      · rintro (rfl | ⟨⟨_, hne, hi_notP⟩, hz_i⟩)
        · rw [List.drop_eq_getElem_cons hd0]; exact List.mem_cons_self
        · have hi_notP' : i ∉ P := fun hm ↦ hi_notP (Finset.mem_map.mpr ⟨i, hm, rfl⟩)
          have hi_Q : i ∈ Q := (mem_sortedPosList_iff Pᶜ i).mpr (Finset.mem_compl.mpr hi_notP')
          obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hi_Q
          have hd0_lt_k : d0 < k := by
            by_contra hle
            rcases lt_or_eq_of_le (not_lt.mp hle) with hkd | rfl
            · have hlt : i < z0 := by
                rw [← hk_eq]
                exact List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ) k d0 hk hd0 hkd
              exact hz_i.asymm hlt
            · exact hz_i.ne' hk_eq.symm
          rw [List.mem_iff_getElem]
          refine ⟨k - d0, by rw [List.length_drop]; omega, ?_⟩
          simp only [List.getElem_drop, Nat.add_sub_cancel' hd0_lt_k.le, hk_eq]
  exact sortedPosList_eq_of_mem_iff
    (pairwise_lt_map_castSucc
      ((pairwise_lt_sortedPosList Pᶜ).sublist (List.drop_sublist d0 Q))) hmem

/-- Left-inverse property of `psiGapLevelDen` with respect to `phiGapLevelDen` for `1 ≤ g` and
`h ≤ m + 1`. -/
theorem psiGapLevelDen_phiGapLevelDen {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    psiGapLevelDen g h m (phiGapLevelDen g h m σ c) = (σ, c) := by
  let w := phiGapLevelDen g h m σ c
  have hden : w.gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) :=
    gGapLevelDenert_phiGapLevelDen hg hhm σ c
  have hσ_eq : (psiGapLevelDen g h m w).1 = σ := by
    rw [psiGapLevelDen_def, dite_eq_left hg]
    dsimp only
    by_cases hc1 : (c : ℕ) < g
    · have hw_eq : w = insertMaxPerm c.rev σ := phiGapLevelDen_case1 σ hc1
      have hz_eq : w.symm (Fin.last m) = c.rev := by
        rw [hw_eq, insertMaxPerm_symm_last]
      have hz_ge : (w.symm (Fin.last m) : ℕ) + g ≥ m + 1 := by
        rw [hz_eq, Fin.val_rev]; omega
      rw [ite_eq_left hz_ge, hw_eq, removeLastPerm_insertMaxPerm]
    · have hc1' : g ≤ (c : ℕ) := not_lt.mp hc1
      by_cases hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g
      · obtain ⟨_, ha_eq, hz_lt, hz_le_a, hh_le_a⟩ :=
          maxCriticalNonGGapVal_phiGapLevelDen_case2 hg hhm σ hc1' hc2
        have hnot_ge : ¬ (w.symm (Fin.last m) : ℕ) + g ≥ m + 1 := not_le.mpr hz_lt
        have hcond : (w.symm (Fin.last m) : ℕ) + g ≤
            (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) ∧
            h ≤ (maxCriticalNonGGapVal hg (Nat.succ_pos m) w : ℕ) + 1 :=
          ⟨hz_le_a, hh_le_a⟩
        rw [ite_eq_right hnot_ge, dite_eq_left hcond]
        have hed_eq : (maxCriticalNonGGapVal hg (Nat.succ_pos m) w).castPred
            (maxCriticalNonGGapVal_ne_last_of_le hg w hcond) = case2Ed σ hc1' hc2 :=
          Fin.castSucc_inj.mp (by rw [Fin.castSucc_castPred]; exact ha_eq)
        have ha_eq' : maxCriticalNonGGapVal hg (Nat.succ_pos m) w = (case2Ed σ hc1' hc2).castSucc :=
          ha_eq
        have hBcast :
            sortedByValPosList w ((w.gGapLevelExcedanceLetterPos g h).filter fun k : Fin (m + 1) ↦
              (k : ℕ) < ((maxCriticalNonGGapVal hg (Nat.succ_pos m) w).castPred
                  (maxCriticalNonGGapVal_ne_last_of_le hg w hcond) : ℕ) + 1 - g ∧
                maxCriticalNonGGapVal hg (Nat.succ_pos m) w < w k) =
              (sortedByValPosList σ (case2B σ hc1' hc2)).map Fin.castSucc := by
          simp_rw [hed_eq, ha_eq']
          exact sortedByValPosList_case2_eq hg hhm σ hc1' hc2
        have hQcast :
            sortedPosList (((w.gGapLevelExcedanceLetterPos g h)ᶜ.erase (Fin.last m)).filter
              fun k : Fin (m + 1) ↦
                ((maxCriticalNonGGapVal hg (Nat.succ_pos m) w).castPred
                  (maxCriticalNonGGapVal_ne_last_of_le hg w hcond) : ℕ) + 1 - g ≤ (k : ℕ)) =
              (sortedPosList (case2Qright σ hc1' hc2)).map Fin.castSucc := by
          simp_rw [hed_eq, ← case2Pos_def σ hc1' hc2]
          exact sortedPosList_case2_Qw_eq hg hhm σ hc1' hc2
        have hw_form : w =
            (insertMaxPerm (Fin.last m) σ *
              ((sortedByValPosList σ (case2B σ hc1' hc2)).map Fin.castSucc ++
                [Fin.last m]).formPerm) *
            ((sortedPosList (case2Qright σ hc1' hc2)).map Fin.castSucc ++
              [Fin.last m]).reverse.formPerm :=
          (case2_apply_eval hg σ hc1' hc2).1
        rw [hBcast, hQcast]
        have hτ :
            (w * ((sortedPosList (case2Qright σ hc1' hc2)).map Fin.castSucc ++
                [Fin.last m]).formPerm) *
              ((sortedByValPosList σ (case2B σ hc1' hc2)).map Fin.castSucc ++
                [Fin.last m]).reverse.formPerm = insertMaxPerm (Fin.last m) σ := by
          rw [hw_form]
          simp only [List.formPerm_reverse, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel]
        rw [hτ, removeLastPerm_insertMaxPerm]
      · have hc3 : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ) := not_lt.mp hc2
        obtain ⟨hz_lt, hnot_cond⟩ := phiGapLevelDen_case3_not_case2Cond hg hhm σ hc3
        have hnot_ge : ¬ (w.symm (Fin.last m) : ℕ) + g ≥ m + 1 := not_le.mpr hz_lt
        rw [ite_eq_right hnot_ge, dite_eq_right hnot_cond]
        have hQtail := sortedPosList_case3_Qtail_eq hg hhm σ hc3
        have hw_form : w = insertMaxPerm (Fin.last m) σ *
            (((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ).drop
              (case3D0 σ c (g := g) (h := h))).map Fin.castSucc ++
              [Fin.last m]).reverse.formPerm :=
          (case3_apply_eval hg σ hc3).1
        rw [hQtail]
        have hτ : w * (((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ).drop
              (case3D0 σ c (g := g) (h := h))).map Fin.castSucc ++ [Fin.last m]).formPerm =
            insertMaxPerm (Fin.last m) σ := by
          rw [hw_form, List.formPerm_reverse, mul_assoc, inv_mul_cancel, mul_one]
        rw [hτ, removeLastPerm_insertMaxPerm]
  refine Prod.ext hσ_eq ?_
  have hcNat : (psiGapLevelDen g h m w).2 = c := by
    have h2 : (psiGapLevelDen g h m w).2 =
        if hc : w.gGapLevelDenert g h - (psiGapLevelDen g h m w).1.gGapLevelDenert g h < m + 1 then
          ⟨w.gGapLevelDenert g h - (psiGapLevelDen g h m w).1.gGapLevelDenert g h, hc⟩
        else 0 := by
      rw [psiGapLevelDen_def, dite_eq_left hg]
    rw [h2, hσ_eq, hden, Nat.add_sub_cancel_left]
    simp only [Fin.isLt, ↓reduceDIte, Fin.eta]
  exact hcNat

/-- Injectivity of `Function.uncurry (phiGapLevelDen g h m)` for `1 ≤ g` and `h ≤ m + 1`. -/
theorem phiGapLevelDen_injective {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1) :
    Function.Injective (Function.uncurry (phiGapLevelDen g h m)) := by
  intro ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ heq
  have h1 := congrArg (psiGapLevelDen g h m) heq
  simpa only [Function.uncurry_apply_pair, psiGapLevelDen_phiGapLevelDen hg hhm] using h1

/-- Bijectivity of `Function.uncurry (phiGapLevelDen g h m)` for `1 ≤ g` and `h ≤ m + 1`. -/
theorem phiGapLevelDen_bijective {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1) :
    Function.Bijective (Function.uncurry (phiGapLevelDen g h m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨phiGapLevelDen_injective hg hhm, ?_⟩
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    mul_comm, Nat.factorial_succ]

/-- Bundled equivalence `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` realizing
$\phi_{g,h,m+1}^{\mathrm{den}}$ and its inverse $\psi_{g,h,m+1}^{\mathrm{den}}$ for `1 ≤ g` and
`h ≤ m + 1`. -/
noncomputable def phiGapLevelDenEquiv {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1) :
    Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) where
  toFun := Function.uncurry (phiGapLevelDen g h m)
  invFun := psiGapLevelDen g h m
  left_inv x := psiGapLevelDen_phiGapLevelDen hg hhm x.1 x.2
  right_inv w := by
    obtain ⟨x, rfl⟩ := (phiGapLevelDen_bijective hg hhm).surjective w
    exact congrArg (Function.uncurry (phiGapLevelDen g h m))
      (psiGapLevelDen_phiGapLevelDen hg hhm x.1 x.2)

/-- Forward evaluation of `phiGapLevelDenEquiv`. -/
@[simp, grind =]
theorem phiGapLevelDenEquiv_apply {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (x : Perm (Fin m) × Fin (m + 1)) :
    phiGapLevelDenEquiv hg hhm x = phiGapLevelDen g h m x.1 x.2 := rfl

/-- Inverse evaluation of `phiGapLevelDenEquiv`. -/
@[simp, grind =]
theorem phiGapLevelDenEquiv_symm_apply {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (w : Perm (Fin (m + 1))) :
    (phiGapLevelDenEquiv hg hhm).symm w = psiGapLevelDen g h m w := rfl

/-- Right-inverse property of `phiGapLevelDen` and `psiGapLevelDen` for `1 ≤ g` and
`h ≤ m + 1`. -/
theorem phiGapLevelDen_psiGapLevelDen {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1)
    (w : Perm (Fin (m + 1))) :
    phiGapLevelDen g h m (psiGapLevelDen g h m w).1 (psiGapLevelDen g h m w).2 = w :=
  (phiGapLevelDenEquiv hg hhm).apply_symm_apply w


/-- **Theorem 4.1** (`\label{Thm-bijection-denl}`, $0$-indexed): for `1 ≤ g` and `h ≤ m + 1`
(including all `1 ≤ h ≤ m + 1`), there exists a bijection
`φ : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` satisfying both equation for
`gGapLevelExcedanceLetterPos g h` and the exact Denert shift
`(φ (σ, c)).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ)` (witnessed by
`phiGapLevelDenEquiv hg hhm`). -/
theorem newBijection_gGapLevelDenert {g h m : ℕ} (hg : 1 ≤ g) (hhm : h ≤ m + 1) :
    ∃ φ : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)),
      ∀ (σ : Perm (Fin m)) (c : Fin (m + 1)),
        (φ (σ, c)).gGapLevelExcedanceLetterPos g h =
          (if hc : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g then
            (σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb
          else
            insert ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
              (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
                rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
                have := Nat.le_of_lt_succ c.isLt; omega)).castSucc
              ((σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb)) ∧
        (φ (σ, c)).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) :=
  ⟨phiGapLevelDenEquiv hg hhm, fun σ c ↦
    ⟨gGapLevelExcedanceLetterPos_phiGapLevelDen hg hhm σ c,
      gGapLevelDenert_phiGapLevelDen hg hhm σ c⟩⟩

end InverseAndBijection

/-! ### Mahonianity of $g\mathrm{den}_h$ -/

section Mahonian

/-- For all `1 ≤ g` and `1 ≤ h`, the generalized $(g, h)$-gap level Denert statistic
`gGapLevelDenert g h` is Mahonian over `Perm (Fin n)` for every `n : ℕ`. -/
theorem gGapLevelDenert_isMahonian {g h : ℕ} (hg : 1 ≤ g) (hh : 1 ≤ h) :
    IsMahonian (fun _ σ ↦ σ.gGapLevelDenert g h) := by
  refine isMahonian_of_step_bijection h hh (fun _ σ ↦ σ.gGapLevelDenert g h)
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have heq : (fun σ : Perm (Fin n) ↦ σ.gGapLevelDenert g h) = fun σ ↦ σ.inversionsSet.card := by
      ext σ; exact gGapLevelDenert_eq_card_inversionsSet_of_lt σ g hn
    rw [heq]
  · exact ⟨phiGapLevelDenEquiv hg hn, fun σ c ↦ by
      simpa using gGapLevelDenert_phiGapLevelDen hg hn σ c⟩


/-- Han's $r$-Denert statistic `rDenert r` is Mahonian over `Perm (Fin n)` for every `1 ≤ r`
(`h = 1` specialization of `gGapLevelDenert_isMahonian`). -/
theorem rDenert_isMahonian {r : ℕ} (hr : 1 ≤ r) :
    IsMahonian (fun _ σ ↦ σ.rDenert r) := by
  have heq : (fun (n : ℕ) (σ : Perm (Fin n)) ↦ σ.rDenert r) =
      fun _ σ ↦ σ.gGapLevelDenert r 1 := by
    ext n σ
    exact (gGapLevelDenert_one_right σ r).symm
  rw [heq]
  exact gGapLevelDenert_isMahonian hr le_rfl

end Mahonian

/-! ### Non-vacuity computational witness on `Fin 3` / `Fin 4` -/

section Witnesses

/-- Concrete computational witness at `g = 2`, `h = 2` on `Perm (Fin 3) × Fin 4 → Perm (Fin 4)`
exercising Case 1 (`c = 1`), Case 2 (`c = 2`), and Case 3 (`c = 3`), verifying `psiGapLevelDen`,
the `gGapLevelExcedanceLetterPos` update, and `gGapLevelDenert`. -/
theorem gapLevelInverse_witness :
    let σ : Perm (Fin 3) := ofWord [2, 0, 1] (by decide)
    let w1 := phiGapLevelDen 2 2 3 σ 1
    let w2 := phiGapLevelDen 2 2 3 σ 2
    let w3 := phiGapLevelDen 2 2 3 σ 3
    σ.gGapLevelExcedanceLetterPos 2 2 = {0} ∧
      σ.gGapLevelDenert 2 2 = 2 ∧
      psiGapLevelDen 2 2 3 w1 = (σ, 1) ∧
      psiGapLevelDen 2 2 3 w2 = (σ, 2) ∧
      psiGapLevelDen 2 2 3 w3 = (σ, 3) ∧
      w1.gGapLevelDenert 2 2 = 3 ∧
      w2.gGapLevelDenert 2 2 = 4 ∧
      w3.gGapLevelDenert 2 2 = 5 ∧
      w2.gGapLevelExcedanceLetterPos 2 2 = {0} ∧
      w3.gGapLevelExcedanceLetterPos 2 2 = {0, 1} := by
  intro σ w1 w2 w3
  have hP : σ.gGapLevelExcedanceLetterPos 2 2 = {0} := by decide
  have hden : σ.gGapLevelDenert 2 2 = 2 := by
    simp only [gGapLevelDenert_def, Finset.inversions_eq_filter]
    decide
  have hw2_pos : w2.gGapLevelExcedanceLetterPos 2 2 = {0} := by
    dsimp only [w2]
    rw [gGapLevelExcedanceLetterPos_phiGapLevelDen_lt (by omega) (by omega) σ (by
      rw [hP]; decide), hP]
    decide
  have hw3_pos : w3.gGapLevelExcedanceLetterPos 2 2 = {0, 1} := by
    have hge : (σ.gGapLevelExcedanceLetterPos 2 2).card + 2 ≤ (3 : Fin 4).val := by decide
    have hw3_eq := gGapLevelExcedanceLetterPos_phiGapLevelDen_ge (g := 2) (h := 2) (m := 3)
      (by omega) (by omega) σ hge
    have hidx : (sortedPosList (σ.gGapLevelExcedanceLetterPos 2 2)ᶜ)[
        (3 : Fin 4).val - (σ.gGapLevelExcedanceLetterPos 2 2).card - 2]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
          omega) = 1 := by
      have hPc : (σ.gGapLevelExcedanceLetterPos 2 2)ᶜ = ([1, 2] : List (Fin 3)).toFinset := by
        rw [hP]; decide
      have hsort : sortedPosList (σ.gGapLevelExcedanceLetterPos 2 2)ᶜ = [1, 2] := by
        rw [sortedPosList_def, hPc]
        exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
      have hc : (3 : Fin 4).val - (σ.gGapLevelExcedanceLetterPos 2 2).card - 2 = 0 := by
        rw [hP]; decide
      simp_rw [hsort, hc]
      rfl
    change w3.gGapLevelExcedanceLetterPos 2 2 = {0, 1}
    dsimp only [w3]
    rw [hw3_eq, hidx, hP]
    decide
  refine ⟨hP, hden,
    psiGapLevelDen_phiGapLevelDen (g := 2) (h := 2) (m := 3) (by omega) (by omega) _ 1,
    psiGapLevelDen_phiGapLevelDen (g := 2) (h := 2) (m := 3) (by omega) (by omega) _ 2,
    psiGapLevelDen_phiGapLevelDen (g := 2) (h := 2) (m := 3) (by omega) (by omega) _ 3,
    ?_, ?_, ?_, hw2_pos, hw3_pos⟩
  · dsimp only [w1]; rw [gGapLevelDenert_phiGapLevelDen (by omega) (by omega), hden]; decide
  · dsimp only [w2]; rw [gGapLevelDenert_phiGapLevelDen (by omega) (by omega), hden]; decide
  · dsimp only [w3]; rw [gGapLevelDenert_phiGapLevelDen (by omega) (by omega), hden]; decide

end Witnesses

end Papers.arxiv_2508_12717
