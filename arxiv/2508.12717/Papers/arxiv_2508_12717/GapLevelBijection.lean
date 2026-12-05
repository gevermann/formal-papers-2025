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

public import Papers.arxiv_2508_12717.CycleInversions

/-!
# Forward Bijection $\phi_{g,h,n}^{\mathrm{den}}$ and Pointwise Case Evaluations

This module constructs the forward map
$\phi_{g,h,n}^{\mathrm{den}} : \mathfrak{S}_{n-1} \times \{0, 1, \dots, n-1\} \to \mathfrak{S}_n$
(with $n = m + 1$ in $0$-indexed `Fin` coordinates) from Section 4 of `arXiv:2508.12717`
(`New_r_Euler_Mahonian_statistics.tex`), proves the Case 1
statistics updates, and establishes complete pointwise evaluation formulas (`case2_apply_eval`,
`case3_apply_eval`) for Cases 2 and 3 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.phiGapLevelDen`, `Papers.arxiv_2508_12717.phiGapLevelDen_def`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_case1`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_case2`,
  `Papers.arxiv_2508_12717.phiGapLevelDen_case3`: forward map $\phi_{g,h,m+1}^{\mathrm{den}}$.
* `Papers.arxiv_2508_12717.case1_excedanceLetterPos`,
  `Papers.arxiv_2508_12717.case1_gGapLevelDenert`: Case 1 statistic updates.
* `Papers.arxiv_2508_12717.case2Ed`, `Papers.arxiv_2508_12717.case2Pos`,
  `Papers.arxiv_2508_12717.case2B`, `Papers.arxiv_2508_12717.case2Qright`,
  `Papers.arxiv_2508_12717.case2_apply_eval`: Case 2 threshold and pointwise evaluation.
* `Papers.arxiv_2508_12717.case3D0`, `Papers.arxiv_2508_12717.case3Z0`,
  `Papers.arxiv_2508_12717.case3_apply_eval`: Case 3 promotion index and pointwise evaluation.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`: Section 4, framed
  construction of $\phi_{g,h,n}^{\mathrm{den}}$ (lines 1017--1059) and Case 1 proof (lines
  1065--1080) of Theorem 4.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Forward bijection $\phi_{g,h,m+1}^{\mathrm{den}}$ and pointwise evaluation -/

section ForwardMap

/-- The forward map
$\phi_{g,h,m+1}^{\mathrm{den}} : \mathfrak{S}_m \times \mathrm{Fin}\ (m + 1) \to
\mathfrak{S}_{m+1}$ in $0$-indexed coordinates.
For `g = 0` it falls back to `insertMaxPerm c.rev σ`. -/
def phiGapLevelDen (g h m : ℕ) (σ : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  if 1 ≤ g then
    if hc1 : (c : ℕ) < g then
      insertMaxPerm c.rev σ
    else
      let P := σ.gGapLevelExcedanceLetterPos g h
      let s := P.card
      if hc2 : (c : ℕ) < s + g then
        let idx := s + g - 1 - (c : ℕ)
        let hidx : idx < ((P.image σ).sort (· ≤ ·)).length := by
          rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]
          dsimp only [idx, s]
          omega
        let ed := ((P.image σ).sort (· ≤ ·))[idx]'hidx
        let p := (ed : ℕ) + 1 - g
        let B := P.filter fun i : Fin m ↦ (i : ℕ) < p ∧ ed ≤ σ i
        let Qright := Pᶜ.filter fun i : Fin m ↦ p ≤ (i : ℕ)
        let Bcast := (sortedByValPosList σ B).map Fin.castSucc
        let Qcast := (sortedPosList Qright).map Fin.castSucc
        (insertMaxPerm (Fin.last m) σ * (Bcast ++ [Fin.last m]).formPerm) *
          (Qcast ++ [Fin.last m]).reverse.formPerm
      else
        let d0 := (c : ℕ) - s - g
        let Qtail := (sortedPosList Pᶜ).drop d0
        insertMaxPerm (Fin.last m) σ * (Qtail.map Fin.castSucc ++ [Fin.last m]).reverse.formPerm
  else
    insertMaxPerm c.rev σ

/-- Definitional expansion of `phiGapLevelDen`. -/
lemma phiGapLevelDen_def (g h m : ℕ) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    phiGapLevelDen g h m σ c =
      if 1 ≤ g then
        if hc1 : (c : ℕ) < g then insertMaxPerm c.rev σ
        else
          let P := σ.gGapLevelExcedanceLetterPos g h
          let s := P.card
          if hc2 : (c : ℕ) < s + g then
            let idx := s + g - 1 - (c : ℕ)
            let hidx : idx < ((P.image σ).sort (· ≤ ·)).length := by
              rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]
              dsimp only [idx, s]; omega
            let ed := ((P.image σ).sort (· ≤ ·))[idx]'hidx
            let p := (ed : ℕ) + 1 - g
            let B := P.filter fun i : Fin m ↦ (i : ℕ) < p ∧ ed ≤ σ i
            let Qright := Pᶜ.filter fun i : Fin m ↦ p ≤ (i : ℕ)
            let Bcast := (sortedByValPosList σ B).map Fin.castSucc
            let Qcast := (sortedPosList Qright).map Fin.castSucc
            (insertMaxPerm (Fin.last m) σ * (Bcast ++ [Fin.last m]).formPerm) *
              (Qcast ++ [Fin.last m]).reverse.formPerm
          else
            let Qtail := (sortedPosList Pᶜ).drop ((c : ℕ) - s - g)
            insertMaxPerm (Fin.last m) σ *
              (Qtail.map Fin.castSucc ++ [Fin.last m]).reverse.formPerm
      else insertMaxPerm c.rev σ := rfl

/-- Case 1 specialization of `phiGapLevelDen` when `(c : ℕ) < g`. -/
theorem phiGapLevelDen_case1 {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (c : ℕ) < g) :
    phiGapLevelDen g h m σ c = insertMaxPerm c.rev σ := by
  have hg : 1 ≤ g := by omega
  rw [phiGapLevelDen_def, ite_eq_left hg, dite_eq_left hc]

/-- Case 2 specialization of `phiGapLevelDen` when `1 ≤ g`, `g ≤ (c : ℕ)`, and
`(c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g`. -/
theorem phiGapLevelDen_case2 {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    phiGapLevelDen g h m σ c =
      let P := σ.gGapLevelExcedanceLetterPos g h
      let s := P.card
      let ed := ((P.image σ).sort (· ≤ ·))[s + g - 1 - (c : ℕ)]'(by
        rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]
        dsimp only [s, P]
        omega)
      let p := (ed : ℕ) + 1 - g
      let B := P.filter fun i : Fin m ↦ (i : ℕ) < p ∧ ed ≤ σ i
      let Qright := Pᶜ.filter fun i : Fin m ↦ p ≤ (i : ℕ)
      let Bcast := (sortedByValPosList σ B).map Fin.castSucc
      let Qcast := (sortedPosList Qright).map Fin.castSucc
      (insertMaxPerm (Fin.last m) σ * (Bcast ++ [Fin.last m]).formPerm) *
        (Qcast ++ [Fin.last m]).reverse.formPerm := by
  rw [phiGapLevelDen_def, ite_eq_left hg, dite_eq_right (not_lt.mpr hc1), dite_eq_left hc2]

/-- Case 3 specialization of `phiGapLevelDen` when `1 ≤ g` and
`(σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)`. -/
theorem phiGapLevelDen_case3 {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    phiGapLevelDen g h m σ c =
      let P := σ.gGapLevelExcedanceLetterPos g h
      let s := P.card
      let d0 := (c : ℕ) - s - g
      let Qtail := (sortedPosList Pᶜ).drop d0
      insertMaxPerm (Fin.last m) σ *
        (Qtail.map Fin.castSucc ++ [Fin.last m]).reverse.formPerm := by
  have hc1 : ¬ (c : ℕ) < g := by omega
  have hc2 : ¬ (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g := not_lt.mpr hc
  rw [phiGapLevelDen_def, ite_eq_left hg, dite_eq_right hc1, dite_eq_right hc2]

end ForwardMap

/-! ### Case 1 and Case 2 analysis -/

section Case1And2

/-- Number of elements of `S` strictly below the `idx`-th sorted element equals `idx`. -/
theorem card_filter_lt_sort_getElem {α : Type*} [LinearOrder α] (S : Finset α)
    {idx : ℕ} (hidx : idx < (S.sort (· ≤ ·)).length) :
    (S.filter fun x ↦ x < (S.sort (· ≤ ·))[idx]'hidx).card = idx := by
  let L := S.sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  have hpw_idx : ∀ k (hk : k < L.length), k < idx ↔ L[k]'hk < L[idx]'hidx := fun k hk ↦ by
    have hget := List.pairwise_iff_getElem.mp hpw
    refine ⟨fun hki ↦ hget k idx hk hidx hki, fun hlt ↦ ?_⟩
    rcases lt_trichotomy k idx with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hget idx k hidx hk h) (lt_asymm hlt)
  refine ((Finset.card_bij (s := Finset.univ) (t := S.filter fun x ↦ x < L[idx]'hidx)
    (fun (k : Fin idx) _ ↦ L[k.val]'(k.isLt.trans hidx))
    (fun k _ ↦ by
      have hk := k.isLt.trans hidx
      exact Finset.mem_filter.mpr
        ⟨(S.mem_sort (· ≤ ·)).mp (List.getElem_mem hk), (hpw_idx k.val hk).mp k.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext ((hnd.getElem_inj_iff).mp heq))
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((S.mem_sort (· ≤ ·)).mpr hx.1)
      exact ⟨⟨k, (hpw_idx k hk).mpr hx.2⟩, Finset.mem_univ _, rfl⟩)).symm).trans
    (Finset.card_fin idx)

/-- Case 1 (`c < g`) preservation of `gGapLevelExcedanceLetterPos` under `phiGapLevelDen`. -/
theorem case1_excedanceLetterPos {g h m : ℕ} (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : (c : ℕ) < g) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceLetterPos g h =
      (σ.gGapLevelExcedanceLetterPos g h).map Fin.castSuccEmb := by
  rw [phiGapLevelDen_case1 σ hc]
  have hlt_rev : ∀ i ∈ σ.gGapLevelExcedanceLetterPos g h, (i : ℕ) < (c.rev : ℕ) := fun i hi ↦ by
    rw [mem_gGapLevelExcedanceLetterPos_iff] at hi
    have := (σ i).isLt; have := Fin.val_rev c; omega
  ext k
  by_cases hkc : k = c.rev
  · subst hkc
    simp only [mem_gGapLevelExcedanceLetterPos_iff, insertMaxPerm_apply_self, Fin.val_last,
      Finset.mem_map, Fin.coe_castSuccEmb]
    refine ⟨fun ⟨_, _⟩ ↦ by have := Fin.val_rev c; omega, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    have := hlt_rev i ((mem_gGapLevelExcedanceLetterPos_iff σ g h i).mpr hi)
    have hval := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hval; omega
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkc
    simp only [mem_gGapLevelExcedanceLetterPos_iff, insertMaxPerm_apply_succAbove,
      Fin.val_castSucc, Finset.mem_map, Fin.coe_castSuccEmb]
    rcases lt_or_ge i.castSucc c.rev with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt c.rev i hlt, Fin.val_castSucc]
      exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, heq⟩ ↦ (Fin.castSucc_inj.mp heq) ▸ hj⟩
    · rw [Fin.succAbove_of_le_castSucc c.rev i hge, Fin.val_succ]
      have := Fin.val_rev c
      have hle_i : (c.rev : ℕ) ≤ (i : ℕ) := by simpa only [Fin.le_def, Fin.val_castSucc] using hge
      refine ⟨fun ⟨_, _⟩ ↦ by have := (σ i).isLt; omega, fun ⟨j, hj, heq⟩ ↦ ?_⟩
      have := hlt_rev j ((mem_gGapLevelExcedanceLetterPos_iff σ g h j).mpr hj)
      have hval := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega

/-- Case 1 (`c < g`) `gGapLevelDenert` shift `+ c` under `phiGapLevelDen`. -/
theorem case1_gGapLevelDenert {g h m : ℕ} (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : (c : ℕ) < g) :
    (phiGapLevelDen g h m σ c).gGapLevelDenert g h = σ.gGapLevelDenert g h + (c : ℕ) := by
  let w := phiGapLevelDen g h m σ c
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Pw := w.gGapLevelExcedanceLetterPos g h
  have hPw : Pw = P.map Fin.castSuccEmb := case1_excedanceLetterPos σ hc
  have hw_eq : w = insertMaxPerm c.rev σ := phiGapLevelDen_case1 σ hc
  have hlt_rev : ∀ i ∈ P, (i : ℕ) < (c.rev : ℕ) := fun i hi ↦ by
    rw [mem_gGapLevelExcedanceLetterPos_iff] at hi
    have := (σ i).isLt; have := Fin.val_rev c; omega
  have hsum : (∑ k ∈ Pw, ((k : ℕ) + g)) = ∑ i ∈ P, ((i : ℕ) + g) := by
    rw [hPw, Finset.sum_map]; simp
  have hEXCL : (Pw.inversions w).card = (P.inversions σ).card := by
    rw [hPw]
    refine card_inversions_map_of_lt Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)
      P σ w fun i hi ↦ ?_
    rw [Fin.coe_castSuccEmb, ← Fin.succAbove_of_castSucc_lt c.rev i (hlt_rev i hi), hw_eq,
      insertMaxPerm_apply_succAbove]
  have hNEXCL : (Pwᶜ.inversions w).card = (Pᶜ.inversions σ).card + (c : ℕ) := by
    let S : Finset (Fin (m + 1)) := Pᶜ.map c.rev.succAboveEmb
    have hc_not_S : c.rev ∉ S := by simp [S, Finset.mem_map, Fin.succAbove_ne]
    have hPwc : Pwᶜ = insert c.rev S := by
      ext k; by_cases hkc : k = c.rev
      · subst hkc; have hnotPw : c.rev ∉ Pw := by
          rw [hPw, Finset.mem_map]; rintro ⟨i, hi, h⟩
          have := hlt_rev i hi; have hval := congrArg Fin.val h
          simp only [Fin.coe_castSuccEmb, Fin.val_castSucc] at hval; omega
        simp [hnotPw, hc_not_S]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkc
        simp only [Finset.mem_compl, hPw, Finset.mem_map, Finset.mem_insert, S,
          Fin.coe_castSuccEmb, Fin.coe_succAboveEmb, hkc, false_or]
        refine ⟨fun hnot ↦ ⟨i, fun hiP ↦
            hnot ⟨i, hiP, (Fin.succAbove_of_castSucc_lt c.rev i (hlt_rev i hiP)).symm⟩, rfl⟩,
          fun ⟨j, hj, heq⟩ ⟨k', hk', hk'eq⟩ ↦ ?_⟩
        obtain rfl := Fin.succAbove_right_injective heq
        rw [← Fin.succAbove_of_castSucc_lt c.rev k' (hlt_rev k' hk')] at hk'eq
        exact hj (Fin.succAbove_right_injective hk'eq ▸ hk')
    have hS_inv : (S.inversions w).card = (Pᶜ.inversions σ).card :=
      card_inversions_map_of_lt c.rev.succAboveEmb (fun _ _ ↦ Fin.succAbove_lt_succAbove_iff)
        Pᶜ σ w fun i _ ↦ by rw [Fin.coe_succAboveEmb, hw_eq, insertMaxPerm_apply_succAbove]
    have hleft_zero : (S.filter fun b ↦ b < c.rev ∧ w c.rev < w b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ ⟨_, hlt⟩; rw [hw_eq, insertMaxPerm_apply_self] at hlt
      exact (Fin.le_last _).not_gt hlt
    have hright_c : (S.filter fun b ↦ c.rev < b ∧ w b < w c.rev).card = (c : ℕ) := by
      have hbij : (S.filter fun b ↦ c.rev < b ∧ w b < w c.rev).card =
          (Finset.univ.filter fun i : Fin m ↦ (c.rev : ℕ) ≤ (i : ℕ)).card := by
        refine (Finset.card_bij (s := Finset.univ.filter fun i : Fin m ↦ (c.rev : ℕ) ≤ (i : ℕ))
          (t := S.filter fun b ↦ c.rev < b ∧ w b < w c.rev) (fun i _ ↦ c.rev.succAbove i)
          ?_ (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_).symm
        · intro i hi; rw [Finset.mem_filter] at hi ⊢
          have hiPc : i ∈ Pᶜ := Finset.mem_compl.mpr fun hiP ↦ by have := hlt_rev i hiP; omega
          have hge_cs : c.rev ≤ i.castSucc := by
            simpa only [Fin.le_def, Fin.val_castSucc] using hi.2
          refine ⟨Finset.mem_map.mpr ⟨i, hiPc, rfl⟩, ?_, ?_⟩
          · rw [Fin.succAbove_of_le_castSucc c.rev i hge_cs]
            exact Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)
          · rw [hw_eq, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_self]
            exact Fin.castSucc_lt_last _
        · intro b hb; rw [Finset.mem_filter] at hb
          rcases Finset.mem_map.mp hb.1 with ⟨i, _, rfl⟩
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hlt ↦ ?_⟩, rfl⟩
          have hlt_cs : i.castSucc < c.rev := Fin.lt_def.mpr (not_le.mp hlt)
          have hltb := hb.2.1
          rw [Fin.coe_succAboveEmb, Fin.succAbove_of_castSucc_lt c.rev i hlt_cs] at hltb
          exact lt_asymm hlt_cs hltb
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ (i : ℕ) < (c.rev : ℕ))
      have hlt_card : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (c.rev : ℕ)).card =
          (c.rev : ℕ) := by
        rw [Fin.card_filter_val_lt, Nat.min_eq_right]; have := Fin.val_rev c; omega
      have hge_eq : (Finset.univ.filter fun i : Fin m ↦ ¬ (i : ℕ) < (c.rev : ℕ)) =
          Finset.univ.filter fun i : Fin m ↦ (c.rev : ℕ) ≤ (i : ℕ) :=
        Finset.filter_congr fun _ _ ↦ not_lt
      rw [hge_eq, hlt_card, Finset.card_univ, Fintype.card_fin] at hsplit
      have := Fin.val_rev c; have := Nat.le_of_lt_succ c.isLt; rw [hbij]; omega
    rw [hPwc, Finset.card_inversions_insert w hc_not_S, hS_inv, hleft_zero, add_zero, hright_c]
  rw [gGapLevelDenert_def, gGapLevelDenert_def]
  change (∑ k ∈ Pw, ((k : ℕ) + g)) + (Pw.inversions w).card + (Pwᶜ.inversions w).card =
    (∑ i ∈ P, ((i : ℕ) + g)) + (P.inversions σ).card + (Pᶜ.inversions σ).card + (c : ℕ)
  rw [hsum, hEXCL, hNEXCL]; omega

/-- The Case 2 threshold excedance-letter `ed` for `phiGapLevelDen g h m σ c`. -/
def case2Ed {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) : Fin m :=
  let P := σ.gGapLevelExcedanceLetterPos g h
  ((P.image σ).sort (· ≤ ·))[P.card + g - 1 - (c : ℕ)]'(by
    rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; dsimp only [P]; omega)

/-- Definitional expansion of `case2Ed`. -/
lemma case2Ed_def {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    case2Ed σ hc1 hc2 =
      ((σ.gGapLevelExcedanceLetterPos g h |>.image σ).sort (· ≤ ·))[
        (σ.gGapLevelExcedanceLetterPos g h).card + g - 1 - (c : ℕ)]'(by
          rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; omega) := rfl

/-- The Case 2 split position `p = ed + 1 - g` (0-indexed) for `phiGapLevelDen g h m σ c`. -/
def case2Pos {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) : ℕ :=
  (case2Ed σ hc1 hc2 : ℕ) + 1 - g

/-- Definitional expansion of `case2Pos`. -/
lemma case2Pos_def {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    case2Pos σ hc1 hc2 = (case2Ed σ hc1 hc2 : ℕ) + 1 - g := rfl

/-- The Case 2 forward-cycle position set `B` in `Fin m` for `phiGapLevelDen g h m σ c`. -/
def case2B {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    Finset (Fin m) :=
  (σ.gGapLevelExcedanceLetterPos g h).filter fun i : Fin m ↦
    (i : ℕ) < case2Pos σ hc1 hc2 ∧ case2Ed σ hc1 hc2 ≤ σ i

/-- Definitional expansion of `case2B`. -/
lemma case2B_def {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    case2B σ hc1 hc2 =
      (σ.gGapLevelExcedanceLetterPos g h).filter fun i : Fin m ↦
        (i : ℕ) < case2Pos σ hc1 hc2 ∧ case2Ed σ hc1 hc2 ≤ σ i := rfl

/-- Membership characterization of `case2B`. -/
@[simp, grind =]
theorem mem_case2B_iff {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g)
    (i : Fin m) :
    i ∈ case2B σ hc1 hc2 ↔
      i ∈ σ.gGapLevelExcedanceLetterPos g h ∧
        (i : ℕ) < case2Pos σ hc1 hc2 ∧ case2Ed σ hc1 hc2 ≤ σ i := by
  simp [case2B_def]

/-- The Case 2 right-shift non-excedance position set `Qright` in `Fin m` for
`phiGapLevelDen g h m σ c`. -/
def case2Qright {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    Finset (Fin m) :=
  (σ.gGapLevelExcedanceLetterPos g h)ᶜ.filter fun i : Fin m ↦ case2Pos σ hc1 hc2 ≤ (i : ℕ)

/-- Definitional expansion of `case2Qright`. -/
lemma case2Qright_def {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    case2Qright σ hc1 hc2 =
      (σ.gGapLevelExcedanceLetterPos g h)ᶜ.filter fun i : Fin m ↦
        case2Pos σ hc1 hc2 ≤ (i : ℕ) := rfl

/-- Membership characterization of `case2Qright`. -/
@[simp, grind =]
theorem mem_case2Qright_iff {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g)
    (i : Fin m) :
    i ∈ case2Qright σ hc1 hc2 ↔
      i ∉ σ.gGapLevelExcedanceLetterPos g h ∧ case2Pos σ hc1 hc2 ≤ (i : ℕ) := by
  simp [case2Qright_def]

/-- `case2Ed` is an element of `(σ.gGapLevelExcedanceLetterPos g h).image σ`. -/
theorem case2Ed_mem_image {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    case2Ed σ hc1 hc2 ∈ (σ.gGapLevelExcedanceLetterPos g h).image σ := by
  rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _

/-- Basic inequalities relating `g`, `h`, `case2Ed`, `case2Pos`, and `m`. -/
theorem case2Ed_pos_le {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    g ≤ (case2Ed σ hc1 hc2 : ℕ) ∧ h ≤ (case2Ed σ hc1 hc2 : ℕ) + 1 ∧
      case2Pos σ hc1 hc2 + g = (case2Ed σ hc1 hc2 : ℕ) + 1 ∧ case2Pos σ hc1 hc2 < m := by
  obtain ⟨i0, hi0, hi0_eq⟩ := Finset.mem_image.mp (case2Ed_mem_image σ hc1 hc2)
  rw [mem_gGapLevelExcedanceLetterPos_iff, hi0_eq] at hi0
  have := (case2Ed σ hc1 hc2).isLt; dsimp only [case2Pos]; omega

/-- In Case 2, `case2B` is nonempty. -/
theorem case2B_nonempty {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (case2B σ hc1 hc2).Nonempty := by
  obtain ⟨i0, hi0, hi0_eq⟩ := Finset.mem_image.mp (case2Ed_mem_image σ hc1 hc2)
  refine ⟨i0, Finset.mem_filter.mpr ⟨hi0, ?_, le_of_eq hi0_eq.symm⟩⟩
  rw [mem_gGapLevelExcedanceLetterPos_iff, hi0_eq] at hi0
  have := (case2Ed_pos_le hg σ hc1 hc2).2.2.1; omega

/-- In Case 2, `case2Qright` is nonempty. -/
theorem case2Qright_nonempty {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    (case2Qright σ hc1 hc2).Nonempty := by
  have hm_pos : 0 < m := by have := (case2Ed_pos_le hg σ hc1 hc2).2.2.2; omega
  let kLast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩
  have hk_compl : kLast ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ := by
    rw [Finset.mem_compl, mem_gGapLevelExcedanceLetterPos_iff]
    intro ⟨hle, _⟩; have := (σ kLast).isLt; change m - 1 + g ≤ (σ kLast : ℕ) at hle; omega
  have := (case2Ed_pos_le hg σ hc1 hc2).2.2.2
  exact ⟨kLast, Finset.mem_filter.mpr ⟨hk_compl, by change case2Pos σ hc1 hc2 ≤ m - 1; omega⟩⟩

/-- The head position of `sortedByValPosList σ (case2B σ hc1 hc2)` carries value `case2Ed`. -/
theorem case2B_head_val {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g)
    (hne : sortedByValPosList σ (case2B σ hc1 hc2) ≠ []) :
    σ ((sortedByValPosList σ (case2B σ hc1 hc2)).head hne) = case2Ed σ hc1 hc2 := by
  let B := case2B σ hc1 hc2
  have hlen : 0 < ((B.image σ).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact Finset.card_pos.mpr ((case2B_nonempty hg σ hc1 hc2).image σ)
  have hhead :
      σ ((sortedByValPosList σ B).head hne) = ((B.image σ).sort (· ≤ ·))[0]'hlen := by
    simp only [sortedByValPosList_def, List.head_eq_getElem, List.getElem_map, σ.apply_symm_apply]
  rw [hhead, Finset.sorted_zero_eq_min']
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
  · obtain ⟨i0, hi0, hi0_eq⟩ := Finset.mem_image.mp (case2Ed_mem_image σ hc1 hc2)
    refine Finset.mem_image.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0, ?_, le_of_eq hi0_eq.symm⟩, hi0_eq⟩
    rw [mem_gGapLevelExcedanceLetterPos_iff, hi0_eq] at hi0
    have := (case2Ed_pos_le hg σ hc1 hc2).2.2.1; omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hi).2.2

/-- In Case 2, `sortedByValPosList σ (case2B σ hc1 hc2)` is nonempty. -/
theorem case2Blist_ne {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    sortedByValPosList σ (case2B σ hc1 hc2) ≠ [] := fun he ↦ by
  have hcard := length_sortedByValPosList σ (case2B σ hc1 hc2); rw [he, List.length_nil] at hcard
  exact (Finset.card_pos.mpr (case2B_nonempty hg σ hc1 hc2)).ne hcard

/-- In Case 2, `sortedPosList (case2Qright σ hc1 hc2)` is nonempty. -/
theorem case2Qlist_ne {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    sortedPosList (case2Qright σ hc1 hc2) ≠ [] := fun he ↦ by
  have hcard := length_sortedPosList (case2Qright σ hc1 hc2); rw [he, List.length_nil] at hcard
  exact (Finset.card_pos.mpr (case2Qright_nonempty hg σ hc1 hc2)).ne hcard

/-- In Case 2, the forward cycle list `(Bcast ++ [Fin.last m])` has no duplicates. -/
theorem case2Bcast_nodup {g h m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    ((sortedByValPosList σ (case2B σ hc1 hc2)).map Fin.castSucc ++ [Fin.last m]).Nodup :=
  List.nodup_append.mpr ⟨(nodup_sortedByValPosList σ _).map (@Fin.castSucc_injective m),
    List.nodup_singleton _, fun a ha b hb heq ↦ by
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      rw [List.mem_singleton] at hb; exact (Fin.castSucc_lt_last x).ne (heq.trans hb)⟩

/-- Complete pointwise evaluation characterization of `phiGapLevelDen` in Case 2. -/
theorem case2_apply_eval {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : g ≤ (c : ℕ)) (hc2 : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos g h).card + g) :
    let Blist := sortedByValPosList σ (case2B σ hc1 hc2)
    let Qlist := sortedPosList (case2Qright σ hc1 hc2)
    let Bcast := Blist.map Fin.castSucc
    let Qcast := Qlist.map Fin.castSucc
    let τ := insertMaxPerm (Fin.last m) σ
    let σ' := τ * (Bcast ++ [Fin.last m]).formPerm
    let w := phiGapLevelDen g h m σ c
    w = σ' * (Qcast ++ [Fin.last m]).reverse.formPerm ∧
      (∀ k : Fin (m + 1), k ∉ Bcast ++ [Fin.last m] → k ∉ Qcast ++ [Fin.last m] → w k = τ k) ∧
      (∀ j : ℕ, (hj : j + 1 < Blist.length) →
        w Blist[j].castSucc = (σ Blist[j + 1]).castSucc) ∧
      (∀ hB : Blist ≠ [], w (Blist.getLast hB).castSucc = Fin.last m) ∧
      (∀ hQ : Qlist ≠ [], w (Qlist.head hQ).castSucc = (case2Ed σ hc1 hc2).castSucc) ∧
      (∀ j : ℕ, (hj : j + 1 < Qlist.length) →
        w Qlist[j + 1].castSucc = (σ Qlist[j]).castSucc) ∧
      (∀ hQ : Qlist ≠ [], w (Fin.last m) = (σ (Qlist.getLast hQ)).castSucc) := by
  intro Blist Qlist Bcast Qcast τ σ' w
  have hw_eq : w = σ' * (Qcast ++ [Fin.last m]).reverse.formPerm :=
    phiGapLevelDen_case2 hg σ hc1 hc2
  have hBne := case2Blist_ne hg σ hc1 hc2
  have hB_nd := case2Bcast_nodup σ hc1 hc2
  have hQ_nd : (Qcast ++ [Fin.last m]).Nodup :=
    (pairwise_lt_append_last (pairwise_lt_sortedPosList _)).imp ne_of_lt
  have hB_not_Q : ∀ x ∈ Blist, x.castSucc ∉ Qcast ++ [Fin.last m] := fun x hx ↦
    not_mem_map_castSucc_append_last (mem_sortedPosList_iff _) fun hxQ ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp hxQ).1)
        (Finset.mem_filter.mp ((mem_sortedByValPosList_iff σ _ x).mp hx)).1
  have hQ_not_B : ∀ y ∈ Qlist, y.castSucc ∉ Bcast ++ [Fin.last m] := fun y hy ↦
    not_mem_map_castSucc_append_last (mem_sortedByValPosList_iff σ _) fun hyB ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp ((mem_sortedPosList_iff _ y).mp hy)).1)
        (Finset.mem_filter.mp hyB).1
  refine ⟨hw_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hkB hkQ
    rw [hw_eq, rightShiftCycle_apply_of_notMem σ' Qcast (Fin.last m) hkQ,
      forwardCycle_apply_of_notMem τ Bcast (Fin.last m) hkB]
  · intro j hj
    have hj_cast : j + 1 < Bcast.length := by simpa [Bcast] using hj
    have hget : Blist[j].castSucc =
        Bcast[j]'(by simpa only [Bcast, List.length_map] using (by omega : j < Blist.length)) := by
      simp [Bcast]
    rw [hw_eq, rightShiftCycle_apply_of_notMem σ' Qcast (Fin.last m)
        (hB_not_Q _ (List.getElem_mem (by omega : j < Blist.length))),
      hget, forwardCycle_apply_getElem_lt τ Bcast (Fin.last m) hB_nd hj_cast]
    simp [Bcast, τ]
  · intro hB
    have hBcast_ne : Bcast ≠ [] := mt List.map_eq_nil_iff.mp hB
    rw [hw_eq, rightShiftCycle_apply_of_notMem σ' Qcast (Fin.last m)
        (hB_not_Q _ (List.getLast_mem hB)),
      (List.getLast_map (f := Fin.castSucc) hBcast_ne).symm,
      forwardCycle_apply_getLast τ Bcast (Fin.last m) hB_nd hBcast_ne]
    exact insertLast_last_apply_last σ
  · intro hQ
    have hQcast_ne : Qcast ≠ [] := mt List.map_eq_nil_iff.mp hQ
    have hL_ne : Qcast ++ [Fin.last m] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil Qcast (List.cons_ne_nil _ _)
    have hBcast_ne : Bcast ≠ [] := mt List.map_eq_nil_iff.mp hBne
    rw [hw_eq, show (Qlist.head hQ).castSucc = (Qcast ++ [Fin.last m]).head hL_ne by
        rw [List.head_append_of_ne_nil hQcast_ne, List.head_map],
      rightShiftCycle_apply_head σ' Qcast (Fin.last m) hL_ne,
      forwardCycle_apply_right τ Bcast (Fin.last m) hBcast_ne, List.head_map]
    dsimp only [τ]; rw [insertLast_last_apply_castSucc, case2B_head_val hg σ hc1 hc2 hBne]
  · intro j hj
    have hj_len : j + 1 < (Qcast ++ [Fin.last m]).length := by simp [Qcast]; omega
    have hget1 : Qlist[j + 1].castSucc = (Qcast ++ [Fin.last m])[j + 1]'hj_len := by
      rw [List.getElem_append_left (by simp only [Qcast, List.length_map]; exact hj)]; simp [Qcast]
    have hget0 : (Qcast ++ [Fin.last m])[j]'(by omega) = Qlist[j].castSucc := by
      rw [List.getElem_append_left (by simp [Qcast]; omega)]; simp [Qcast]
    rw [hw_eq, hget1, rightShiftCycle_apply_getElem_succ σ' Qcast (Fin.last m) hQ_nd hj_len,
      hget0, forwardCycle_apply_of_notMem τ Bcast (Fin.last m) (hQ_not_B _ (List.getElem_mem _))]
    exact insertLast_last_apply_castSucc σ Qlist[j]
  · intro hQ
    have hpos : 0 < Qlist.length := List.length_pos_of_ne_nil hQ
    have hj_len : Qlist.length - 1 + 1 < (Qcast ++ [Fin.last m]).length := by simp [Qcast]; omega
    have hlast_idx : Fin.last m = (Qcast ++ [Fin.last m])[Qlist.length - 1 + 1]'hj_len := by
      rw [List.getElem_append_right (by simp [Qcast]; omega)]; simp [Qcast, Nat.sub_add_cancel hpos]
    have hprev_idx :
        (Qcast ++ [Fin.last m])[Qlist.length - 1]'(by omega) = (Qlist.getLast hQ).castSucc := by
      rw [List.getElem_append_left (by simp [Qcast]; omega), List.getLast_eq_getElem hQ]
      simp [Qcast]
    rw [hw_eq]; conv_lhs => arg 2; rw [hlast_idx]
    rw [rightShiftCycle_apply_getElem_succ σ' Qcast (Fin.last m) hQ_nd hj_len, hprev_idx,
      forwardCycle_apply_of_notMem τ Bcast (Fin.last m) (hQ_not_B _ (List.getLast_mem hQ))]
    exact insertLast_last_apply_castSucc σ (Qlist.getLast hQ)

end Case1And2

/-! ### Case 3 pointwise evaluation -/

section Case3

/-- The Case 3 0-indexed index `(c : ℕ) - s - g` into `sortedPosList Pᶜ`. -/
def case3D0 {g h m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) : ℕ :=
  (c : ℕ) - (σ.gGapLevelExcedanceLetterPos g h).card - g

/-- Definitional expansion of `case3D0`. -/
lemma case3D0_def {g h m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    case3D0 σ c (g := g) (h := h) =
      (c : ℕ) - (σ.gGapLevelExcedanceLetterPos g h).card - g := rfl

/-- Bound ensuring `case3D0` is a valid index into `sortedPosList Pᶜ`. -/
theorem case3D0_lt_length {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    case3D0 σ c (g := g) (h := h) <
      (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ).length := by
  rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
  have := Nat.le_of_lt_succ c.isLt; dsimp only [case3D0]; omega

/-- The Case 3 newly promoted excedance-letter position `z0 = k_d` in `Fin m`. -/
def case3Z0 {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) : Fin m :=
  (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[case3D0 σ c (g := g) (h := h)]'(
    case3D0_lt_length hg σ hc)

/-- Definitional expansion of `case3Z0`. -/
lemma case3Z0_def {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    case3Z0 hg σ hc =
      (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[case3D0 σ c (g := g) (h := h)]'(
        case3D0_lt_length hg σ hc) := rfl

/-- In Case 3, `case3Z0` belongs to `(σ.gGapLevelExcedanceLetterPos g h)ᶜ`. -/
theorem case3Z0_mem_compl {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    case3Z0 hg σ hc ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ := by
  rw [← mem_sortedPosList_iff]; exact List.getElem_mem _

/-- Position decomposition and Denert-shift identity `(z0 : ℕ) + g + v = (c : ℕ)` in Case 3. -/
theorem case3Z0_val_add_ge {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    let P := σ.gGapLevelExcedanceLetterPos g h
    let z0 := case3Z0 hg σ hc
    (z0 : ℕ) = (P.filter fun i : Fin m ↦ i < z0).card + case3D0 σ c (g := g) (h := h) ∧
      (z0 : ℕ) + g + (P.filter fun i : Fin m ↦ z0 < i).card = (c : ℕ) := by
  intro P z0
  let u := (P.filter fun i : Fin m ↦ i < z0).card
  let v := (P.filter fun i : Fin m ↦ z0 < i).card
  have hz_notP : z0 ∉ P := Finset.mem_compl.mp (case3Z0_mem_compl hg σ hc)
  have hP_split : u + v = P.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun i : Fin m ↦ i < z0)
    have hge_eq : (P.filter fun i : Fin m ↦ ¬ i < z0) = P.filter fun i : Fin m ↦ z0 < i :=
      Finset.filter_congr fun i hi ↦
        ⟨fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot)
            (Ne.symm fun (heq : i = z0) ↦ hz_notP (heq ▸ hi)),
          fun hgt ↦ not_lt.mpr hgt.le⟩
    rwa [hge_eq] at hsplit
  have hlt_univ : (Finset.univ.filter fun i : Fin m ↦ i < z0).card = (z0 : ℕ) := by
    have hval : (Finset.univ.filter fun i : Fin m ↦ i < z0) =
        Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (z0 : ℕ) :=
      Finset.filter_congr fun _ _ ↦ Fin.lt_def
    rw [hval, Fin.card_filter_val_lt, Nat.min_eq_right z0.isLt.le]
  have hsplit_univ : (Finset.univ.filter fun i : Fin m ↦ i < z0).card =
      u + (Pᶜ.filter fun i : Fin m ↦ i < z0).card := by
    have hdisj : Disjoint (P.filter fun i : Fin m ↦ i < z0) (Pᶜ.filter fun i : Fin m ↦ i < z0) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
    have hunion : (Finset.univ.filter fun i : Fin m ↦ i < z0) =
        (P.filter fun i : Fin m ↦ i < z0) ∪ (Pᶜ.filter fun i : Fin m ↦ i < z0) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl]; tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hPc_lt : (Pᶜ.filter fun i : Fin m ↦ i < z0).card = case3D0 σ c (g := g) (h := h) := by
    have hd0_sort : case3D0 σ c (g := g) (h := h) < (Pᶜ.sort (· ≤ ·)).length := by
      simpa only [sortedPosList_def] using case3D0_lt_length hg σ hc
    exact card_filter_lt_sort_getElem Pᶜ hd0_sort
  have hz_eq : (z0 : ℕ) = u + case3D0 σ c (g := g) (h := h) := by
    rw [← hlt_univ, hsplit_univ, hPc_lt]
  refine ⟨hz_eq, ?_⟩
  dsimp only [case3D0, u, v, P] at hz_eq hP_split ⊢; omega

/-- Complete pointwise evaluation characterization of `phiGapLevelDen` in Case 3. -/
theorem case3_apply_eval {g h m : ℕ} (hg : 1 ≤ g) (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (σ.gGapLevelExcedanceLetterPos g h).card + g ≤ (c : ℕ)) :
    let P := σ.gGapLevelExcedanceLetterPos g h
    let Q := sortedPosList Pᶜ
    let d0 := case3D0 σ c (g := g) (h := h)
    let QtailCast := (Q.drop d0).map Fin.castSucc
    let τ := insertMaxPerm (Fin.last m) σ
    let w := phiGapLevelDen g h m σ c
    let z0 := case3Z0 hg σ hc
    w = τ * (QtailCast ++ [Fin.last m]).reverse.formPerm ∧
      w z0.castSucc = Fin.last m ∧
      (∀ i ∈ P, w i.castSucc = (σ i).castSucc) ∧
      (∀ (j : ℕ) (hj : j < d0),
        w (Q[j]'(hj.trans (case3D0_lt_length hg σ hc))).castSucc =
          (σ (Q[j]'(hj.trans (case3D0_lt_length hg σ hc)))).castSucc) ∧
      (∀ (j' : ℕ) (hj : d0 + 1 + j' < Q.length),
        w (Q[d0 + 1 + j']'hj).castSucc = (σ (Q[d0 + j']'(by omega))).castSucc) ∧
      w (Fin.last m) =
        (σ (Q[Q.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt (case3D0_lt_length hg σ hc))
          one_pos))).castSucc := by
  intro P Q d0 QtailCast τ w z0
  have hw_eq : w = τ * (QtailCast ++ [Fin.last m]).reverse.formPerm :=
    phiGapLevelDen_case3 hg σ hc
  have hd0 := case3D0_lt_length hg σ hc
  have hnd_Q : (QtailCast ++ [Fin.last m]).Nodup :=
    (pairwise_lt_append_last ((pairwise_lt_sortedPosList Pᶜ).sublist
      (List.drop_sublist d0 Q))).imp ne_of_lt
  have hQne : QtailCast ++ [Fin.last m] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil QtailCast (List.cons_ne_nil _ _)
  have hlen : 0 < QtailCast.length := by simp [QtailCast]; omega
  refine ⟨hw_eq, ?_, ?_, ?_, ?_, ?_⟩
  · have hhead : (QtailCast ++ [Fin.last m]).head hQne = z0.castSucc := by
      simp only [List.head_eq_getElem, List.getElem_append_left hlen, QtailCast, List.getElem_map,
        List.getElem_drop, add_zero]; rfl
    rw [hw_eq, ← hhead, rightShiftCycle_apply_head τ QtailCast (Fin.last m) hQne]
    exact insertLast_last_apply_last σ
  · intro i hiP
    have hi_not : i.castSucc ∉ QtailCast ++ [Fin.last m] := fun hm ↦ by
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hm
      rcases hm with ⟨q, hq, heq⟩ | hl
      · exact (Finset.mem_compl.mp ((mem_sortedPosList_iff Pᶜ q).mp (List.mem_of_mem_drop hq)))
          ((Fin.castSucc_inj.mp heq) ▸ hiP)
      · exact (Fin.castSucc_lt_last i).ne hl
    rw [hw_eq, rightShiftCycle_apply_of_notMem τ QtailCast (Fin.last m) hi_not]
    exact insertLast_last_apply_castSucc σ i
  · intro j hj
    have hj_not : (Q[j]'(hj.trans hd0)).castSucc ∉ QtailCast ++ [Fin.last m] := fun hm ↦ by
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hm
      rcases hm with ⟨q, hq, heq⟩ | hl
      · obtain ⟨k', hk', hk'_eq⟩ := List.getElem_of_mem hq
        have hk'_lt : d0 + k' < Q.length := by rw [List.length_drop] at hk'; omega
        have hidx_eq := ((nodup_sortedPosList Pᶜ).getElem_inj_iff).mp
          ((Fin.castSucc_inj.mp heq).symm.trans (by rw [← hk'_eq, List.getElem_drop]))
        omega
      · exact (Fin.castSucc_lt_last _).ne hl
    rw [hw_eq, rightShiftCycle_apply_of_notMem τ QtailCast (Fin.last m) hj_not]
    exact insertLast_last_apply_castSucc σ _
  · intro j' hj
    have hj'_len : j' + 1 < (QtailCast ++ [Fin.last m]).length := by
      simp only [List.length_append, QtailCast, List.length_map, List.length_drop,
        List.length_singleton]; omega
    have hget1 : (Q[d0 + 1 + j']'hj).castSucc = (QtailCast ++ [Fin.last m])[j' + 1]'hj'_len := by
      rw [List.getElem_append_left (by
        simp only [QtailCast, List.length_map, List.length_drop]; omega)]
      simp only [QtailCast, List.getElem_map, List.getElem_drop]
      simp_rw [show d0 + (j' + 1) = d0 + 1 + j' by omega]
    have hget0 : (QtailCast ++ [Fin.last m])[j']'(by omega) = (Q[d0 + j']'(by omega)).castSucc := by
      rw [List.getElem_append_left (by
        simp only [QtailCast, List.length_map, List.length_drop]; omega)]
      simp only [QtailCast, List.getElem_map, List.getElem_drop]
    rw [hw_eq, hget1, rightShiftCycle_apply_getElem_succ τ QtailCast (Fin.last m) hnd_Q hj'_len,
      hget0]
    exact insertLast_last_apply_castSucc σ _
  · have hQlen_eq : QtailCast.length = Q.length - d0 := by
      simp only [QtailCast, List.length_map, List.length_drop]
    have hlast_Q : Q.length - 1 < Q.length := Nat.sub_lt (Nat.zero_lt_of_lt hd0) one_pos
    have hlast_idx :
        Fin.last m = (QtailCast ++ [Fin.last m])[QtailCast.length - 1 + 1]'(by simp; omega) := by
      rw [List.getElem_append_right (by omega)]; simp [Nat.sub_add_cancel hlen]
    have hprev_eq : (QtailCast ++ [Fin.last m])[QtailCast.length - 1]'(by simp) =
        (Q[Q.length - 1]'hlast_Q).castSucc := by
      rw [List.getElem_append_left (by omega)]
      simp only [QtailCast, List.getElem_map, List.length_map, List.length_drop, List.getElem_drop]
      have hidx : d0 + (Q.length - d0 - 1) = Q.length - 1 := by omega
      simp_rw [hidx]
    rw [hw_eq]; conv_lhs => arg 2; rw [hlast_idx]
    rw [rightShiftCycle_apply_getElem_succ τ QtailCast (Fin.last m) hnd_Q
      (i := QtailCast.length - 1) (by simp [hlen]), hprev_eq]
    exact insertLast_last_apply_castSucc σ _

end Case3

end Papers.arxiv_2508_12717
