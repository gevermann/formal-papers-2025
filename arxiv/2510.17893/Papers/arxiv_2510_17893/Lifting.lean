module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Liu, Vadim Ponomarenko, "A Closed Form
   for the Pulsar Sequence", arXiv:2510.17893 (v1), https://arxiv.org/abs/2510.17893. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17893.Puzzle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Inductive Restriction, Lifting, and Uniqueness of Pulsar Puzzles

Formalization of the inductive restriction and lifting operations relating Pulsar puzzles of size
`m + 1` and `m + 2`, the tiering property `HasTieredEntries`, and the existence and uniqueness of a
Pulsar puzzle of every positive size `N` from Liu and Ponomarenko (`arXiv:2510.17893v1`, Sections
"Introduction" and "New Main Results").

## Main declarations

- `Papers.arxiv_2510_17893.restrictPuzzle` / `liftPuzzle`: inductive restriction and lifting
  maps between Pulsar puzzles of size `m + 1` and `m + 2`.
- `Papers.arxiv_2510_17893.IsPulsarPuzzle.hasTieredEntries`: every Pulsar puzzle satisfies the
  row/column uncircled-vs-circled entry tiering property.
- `Papers.arxiv_2510_17893.existsUnique_pulsarPuzzle`: existence and uniqueness of a Pulsar
  puzzle of size `N` for every `N ≥ 1`.
- `Papers.arxiv_2510_17893.pulsarPuzzle`: the canonical Pulsar puzzle of size `N ≥ 1`.

## Source correspondence

Sections "Introduction" and "New Main Results" (`main.tex`,
lines 245, 596, 668):
- Inductive restriction and lifting (lines 596, 668): `restrictGrid`, `restrictPuzzle`,
  `IsPulsarPuzzle.isPulsarPuzzle_restrict`, `liftGrid`, `liftPuzzle`,
  `liftPuzzle_isPulsarPuzzle`, `IsPulsarPuzzle.eq_liftPuzzle`.
- Existence and uniqueness of Pulsar puzzles (line 596): `existsUnique_pulsarPuzzle`,
  `pulsarPuzzle`, `liftPuzzle_pulsarPuzzle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_17893

/-! ### Row and Column Tiering of Pulsar Puzzles -/

private lemma row_tiered_of_isPulsarPuzzle {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) :
    ∀ r c : Fin (m + 2),
      (isCircled (m + 2) r c = false → (L r c).val < rowUncircledCount (m + 2) r) ∧
      (isCircled (m + 2) r c = true → rowUncircledCount (m + 2) r ≤ (L r c).val) := by
  have hstep : ∀ d : ℕ, ∀ k < d, ∀ r c : Fin (m + 2),
      (L r c).val = k → k < rowUncircledCount (m + 2) r →
        isCircled (m + 2) r c = false := by
    intro d
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      by_cases hkd : k < d
      · exact ih k hkd
      · have hkeq : k = d := by omega
        subst k
        intro r₀ c₀ hval₀ hlt₀
        have hd_lt : d < m + 2 := lt_trans hlt₀ (rowUncircledCount_lt (m + 2) (by omega) r₀)
        let v : Fin (m + 2) := ⟨d, hd_lt⟩
        let f_row : Fin (m + 2) → Fin (m + 2) :=
          fun r ↦ ⟨rowUncircledCount (m + 2) r, rowUncircledCount_lt (m + 2) (by omega) r⟩
        have hf_bij : Function.Bijective f_row := (uncircledCount_bijective (m + 2) (by omega)).1
        let R_le := Finset.univ.filter (fun r : Fin (m + 2) ↦ rowUncircledCount (m + 2) r ≤ d)
        have hR_card : R_le.card = d + 1 := by
          have himg : R_le.image f_row =
              Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val ≤ d) := by
            ext x
            simp only [R_le, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, hr, rfl⟩; exact hr
            · intro hx
              obtain ⟨r, rfl⟩ := hf_bij.2 x
              exact ⟨r, hx, rfl⟩
          rw [← Finset.card_image_of_injective R_le hf_bij.1, himg]
          have hfin : (Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val ≤ d)) =
              (Finset.range (d + 1)).attach.image
                (fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_range, Subtype.exists]
            constructor
            · intro hx; exact ⟨x.val, by omega, Fin.ext rfl⟩
            · rintro ⟨i, hi, rfl⟩; dsimp only; omega
          rw [hfin, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
        let g_cell : Fin (m + 2) → Fin (m + 2) × Fin (m + 2) :=
          fun r ↦ (r, Classical.choose (L.row_surjective r v))
        have hg_spec : ∀ r, L r (g_cell r).2 = v :=
          fun r ↦ Classical.choose_spec (L.row_surjective r v)
        have h_circ_le : ∀ r ∈ R_le, isCircled (m + 2) r (g_cell r).2 = true := by
          intro r hr
          simp only [R_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          by_contra hnc
          have hnc' : isCircled (m + 2) r (g_cell r).2 = false := Bool.eq_false_iff.mpr hnc
          let U_r := Finset.univ.filter (fun c : Fin (m + 2) ↦ isCircled (m + 2) r c = false)
          let U_lt := Finset.univ.filter (fun c : Fin (m + 2) ↦
            (L r c).val < rowUncircledCount (m + 2) r)
          have hsub : insert (g_cell r).2 U_lt ⊆ U_r := by
            intro c hc
            simp only [Finset.mem_insert, U_lt, U_r, Finset.mem_filter, Finset.mem_univ,
              true_and] at hc ⊢
            rcases hc with rfl | hlt_c
            · exact hnc'
            · exact ih (L r c).val (lt_of_lt_of_le hlt_c hr) r c rfl hlt_c
          have hnot_mem : (g_cell r).2 ∉ U_lt := by
            simp only [U_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            have hv_eq : (L r (g_cell r).2).val = d := congrArg Fin.val (hg_spec r)
            omega
          have hUlt_card : U_lt.card = rowUncircledCount (m + 2) r := by
            have himg_u : U_lt.image (L r) =
                Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val < rowUncircledCount (m + 2) r) := by
              ext x
              simp only [U_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨c, hc, rfl⟩; exact hc
              · intro hx
                obtain ⟨c, rfl⟩ := L.row_surjective r x
                exact ⟨c, hx, rfl⟩
            rw [← Finset.card_image_of_injective U_lt (L.row_injective r), himg_u]
            have hfin2 : (Finset.univ.filter (fun x : Fin (m + 2) ↦
                x.val < rowUncircledCount (m + 2) r)) =
                (Finset.range (rowUncircledCount (m + 2) r)).attach.image
                  (fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2)
                    (rowUncircledCount_lt (m + 2) (by omega) r)⟩) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Finset.mem_range, Subtype.exists]
              constructor
              · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
              · rintro ⟨i, hi, rfl⟩; exact hi
            rw [hfin2, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have hle_card := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_mem, hUlt_card] at hle_card
          change rowUncircledCount (m + 2) r + 1 ≤ rowUncircledCount (m + 2) r at hle_card
          omega
        let S_v := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
          isCircled (m + 2) p.1 p.2 = true ∧ L p.1 p.2 = v)
        have himg_sub : R_le.image g_cell ⊆ S_v := by
          intro p hp
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h_circ_le r hr, hg_spec r⟩
        have hSv_card : S_v.card = d + 1 := hL.circledCount_eq v
        have himg_card : (R_le.image g_cell).card = d + 1 := by
          rw [Finset.card_image_of_injective R_le (fun a b h ↦ congrArg Prod.fst h), hR_card]
        have hSv_eq : R_le.image g_cell = S_v :=
          Finset.eq_of_subset_of_card_le himg_sub (by omega)
        by_contra hcirc₀
        have hcirc₀' : isCircled (m + 2) r₀ c₀ = true := by
          cases h : isCircled (m + 2) r₀ c₀ <;> simp_all
        have hmem_Sv : (r₀, c₀) ∈ S_v := by
          simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hcirc₀', Fin.ext hval₀⟩
        rw [← hSv_eq, Finset.mem_image] at hmem_Sv
        obtain ⟨r', hr', hp_eq⟩ := hmem_Sv
        have hr_eq : r' = r₀ := congrArg Prod.fst hp_eq
        subst hr_eq
        simp only [R_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
        omega
  intro r c
  refine ⟨fun huncirc ↦ ?_, fun hcirc ↦ ?_⟩
  · let U_r := Finset.univ.filter (fun c' : Fin (m + 2) ↦ isCircled (m + 2) r c' = false)
    let U_lt := Finset.univ.filter (fun c' : Fin (m + 2) ↦
      (L r c').val < rowUncircledCount (m + 2) r)
    have hsub : U_lt ⊆ U_r := by
      intro c' hc'
      simp only [U_lt, U_r, Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      exact hstep ((L r c').val + 1) (L r c').val (by omega) r c' rfl hc'
    have hUlt_card : U_lt.card = rowUncircledCount (m + 2) r := by
      have himg_u : U_lt.image (L r) =
          Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val < rowUncircledCount (m + 2) r) := by
        ext x
        simp only [U_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c', hc', rfl⟩; exact hc'
        · intro hx
          obtain ⟨c', rfl⟩ := L.row_surjective r x
          exact ⟨c', hx, rfl⟩
      rw [← Finset.card_image_of_injective U_lt (L.row_injective r), himg_u]
      have hfin2 : (Finset.univ.filter (fun x : Fin (m + 2) ↦
          x.val < rowUncircledCount (m + 2) r)) =
          (Finset.range (rowUncircledCount (m + 2) r)).attach.image
            (fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2)
              (rowUncircledCount_lt (m + 2) (by omega) r)⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        constructor
        · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [hfin2, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
    have hUr_card : U_r.card = rowUncircledCount (m + 2) r := rfl
    have heq_set : U_lt = U_r := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : c ∈ U_lt := by
      rw [heq_set]
      simp only [U_r, Finset.mem_filter, Finset.mem_univ, true_and]
      exact huncirc
    simp only [U_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · by_contra hlt
    have hlt' : (L r c).val < rowUncircledCount (m + 2) r := Nat.not_le.mp hlt
    have hnc := hstep ((L r c).val + 1) (L r c).val (by omega) r c rfl hlt'
    rw [hcirc] at hnc
    simp at hnc

private lemma col_tiered_of_isPulsarPuzzle {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) :
    ∀ r c : Fin (m + 2),
      (isCircled (m + 2) r c = false → (L r c).val < colUncircledCount (m + 2) c) ∧
      (isCircled (m + 2) r c = true → colUncircledCount (m + 2) c ≤ (L r c).val) := by
  have hstep : ∀ d : ℕ, ∀ k < d, ∀ r c : Fin (m + 2),
      (L r c).val = k → k < colUncircledCount (m + 2) c →
        isCircled (m + 2) r c = false := by
    intro d
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      by_cases hkd : k < d
      · exact ih k hkd
      · have hkeq : k = d := by omega
        subst k
        intro r₀ c₀ hval₀ hlt₀
        have hd_lt : d < m + 2 := lt_trans hlt₀ (colUncircledCount_lt (m + 2) (by omega) c₀)
        let v : Fin (m + 2) := ⟨d, hd_lt⟩
        let f_col : Fin (m + 2) → Fin (m + 2) :=
          fun c ↦ ⟨colUncircledCount (m + 2) c, colUncircledCount_lt (m + 2) (by omega) c⟩
        have hf_bij : Function.Bijective f_col := (uncircledCount_bijective (m + 2) (by omega)).2
        let C_le := Finset.univ.filter (fun c : Fin (m + 2) ↦ colUncircledCount (m + 2) c ≤ d)
        have hC_card : C_le.card = d + 1 := by
          have himg : C_le.image f_col =
              Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val ≤ d) := by
            ext x
            simp only [C_le, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨c, hc, rfl⟩; exact hc
            · intro hx
              obtain ⟨c, rfl⟩ := hf_bij.2 x
              exact ⟨c, hx, rfl⟩
          rw [← Finset.card_image_of_injective C_le hf_bij.1, himg]
          have hfin : (Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val ≤ d)) =
              (Finset.range (d + 1)).attach.image
                (fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Finset.mem_range, Subtype.exists]
            constructor
            · intro hx; exact ⟨x.val, by omega, Fin.ext rfl⟩
            · rintro ⟨i, hi, rfl⟩; dsimp only; omega
          rw [hfin, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
        let g_cell : Fin (m + 2) → Fin (m + 2) × Fin (m + 2) :=
          fun c ↦ (Classical.choose (L.col_surjective c v), c)
        have hg_spec : ∀ c, L (g_cell c).1 c = v :=
          fun c ↦ Classical.choose_spec (L.col_surjective c v)
        have h_circ_le : ∀ c ∈ C_le, isCircled (m + 2) (g_cell c).1 c = true := by
          intro c hc
          simp only [C_le, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          by_contra hnc
          have hnc' : isCircled (m + 2) (g_cell c).1 c = false := Bool.eq_false_iff.mpr hnc
          let U_c := Finset.univ.filter (fun r : Fin (m + 2) ↦ isCircled (m + 2) r c = false)
          let U_lt := Finset.univ.filter (fun r : Fin (m + 2) ↦
            (L r c).val < colUncircledCount (m + 2) c)
          have hsub : insert (g_cell c).1 U_lt ⊆ U_c := by
            intro r hr'
            simp only [Finset.mem_insert, U_lt, U_c, Finset.mem_filter, Finset.mem_univ,
              true_and] at hr' ⊢
            rcases hr' with rfl | hlt_r
            · exact hnc'
            · exact ih (L r c).val (lt_of_lt_of_le hlt_r hc) r c rfl hlt_r
          have hnot_mem : (g_cell c).1 ∉ U_lt := by
            simp only [U_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            have hv_eq : (L (g_cell c).1 c).val = d := congrArg Fin.val (hg_spec c)
            omega
          have hUlt_card : U_lt.card = colUncircledCount (m + 2) c := by
            have himg_u : U_lt.image (fun r ↦ L r c) =
                Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val < colUncircledCount (m + 2) c) := by
              ext x
              simp only [U_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, hr', rfl⟩; exact hr'
              · intro hx
                obtain ⟨r, rfl⟩ := L.col_surjective c x
                exact ⟨r, hx, rfl⟩
            rw [← Finset.card_image_of_injective U_lt (L.col_injective c), himg_u]
            have hfin2 : (Finset.univ.filter (fun x : Fin (m + 2) ↦
                x.val < colUncircledCount (m + 2) c)) =
                (Finset.range (colUncircledCount (m + 2) c)).attach.image
                  (fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2)
                    (colUncircledCount_lt (m + 2) (by omega) c)⟩) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Finset.mem_range, Subtype.exists]
              constructor
              · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
              · rintro ⟨i, hi, rfl⟩; exact hi
            rw [hfin2, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
          have hle_card := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot_mem, hUlt_card] at hle_card
          change colUncircledCount (m + 2) c + 1 ≤ colUncircledCount (m + 2) c at hle_card
          omega
        let S_v := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
          isCircled (m + 2) p.1 p.2 = true ∧ L p.1 p.2 = v)
        have himg_sub : C_le.image g_cell ⊆ S_v := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
          simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h_circ_le c hc, hg_spec c⟩
        have hSv_card : S_v.card = d + 1 := hL.circledCount_eq v
        have himg_card : (C_le.image g_cell).card = d + 1 := by
          rw [Finset.card_image_of_injective C_le (fun a b h ↦ congrArg Prod.snd h), hC_card]
        have hSv_eq : C_le.image g_cell = S_v :=
          Finset.eq_of_subset_of_card_le himg_sub (by omega)
        by_contra hcirc₀
        have hcirc₀' : isCircled (m + 2) r₀ c₀ = true := by
          cases h : isCircled (m + 2) r₀ c₀ <;> simp_all
        have hmem_Sv : (r₀, c₀) ∈ S_v := by
          simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hcirc₀', Fin.ext hval₀⟩
        rw [← hSv_eq, Finset.mem_image] at hmem_Sv
        obtain ⟨c', hc', hp_eq⟩ := hmem_Sv
        have hc_eq : c' = c₀ := congrArg Prod.snd hp_eq
        subst hc_eq
        simp only [C_le, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        omega
  intro r c
  refine ⟨fun huncirc ↦ ?_, fun hcirc ↦ ?_⟩
  · let U_c := Finset.univ.filter (fun r' : Fin (m + 2) ↦ isCircled (m + 2) r' c = false)
    let U_lt := Finset.univ.filter (fun r' : Fin (m + 2) ↦
      (L r' c).val < colUncircledCount (m + 2) c)
    have hsub : U_lt ⊆ U_c := by
      intro r' hr'
      simp only [U_lt, U_c, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact hstep ((L r' c).val + 1) (L r' c).val (by omega) r' c rfl hr'
    have hUlt_card : U_lt.card = colUncircledCount (m + 2) c := by
      have himg_u : U_lt.image (fun r' ↦ L r' c) =
          Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val < colUncircledCount (m + 2) c) := by
        ext x
        simp only [U_lt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r', hr', rfl⟩; exact hr'
        · intro hx
          obtain ⟨r', rfl⟩ := L.col_surjective c x
          exact ⟨r', hx, rfl⟩
      rw [← Finset.card_image_of_injective U_lt (L.col_injective c), himg_u]
      have hfin2 : (Finset.univ.filter (fun x : Fin (m + 2) ↦
          x.val < colUncircledCount (m + 2) c)) =
          (Finset.range (colUncircledCount (m + 2) c)).attach.image
            (fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2)
              (colUncircledCount_lt (m + 2) (by omega) c)⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        constructor
        · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [hfin2, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
    have hUc_card : U_c.card = colUncircledCount (m + 2) c := rfl
    have heq_set : U_lt = U_c := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : r ∈ U_lt := by
      rw [heq_set]
      simp only [U_c, Finset.mem_filter, Finset.mem_univ, true_and]
      exact huncirc
    simp only [U_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · by_contra hlt
    have hlt' : (L r c).val < colUncircledCount (m + 2) c := Nat.not_le.mp hlt
    have hnc := hstep ((L r c).val + 1) (L r c).val (by omega) r c rfl hlt'
    rw [hcirc] at hnc
    simp at hnc

theorem IsPulsarPuzzle.hasTieredEntries {N : ℕ} {L : LatinSquare (Fin N)} (hL : IsPulsarPuzzle L) :
    HasTieredEntries L := by
  cases N with
  | zero => intro r; exact Fin.elim0 r
  | succ n =>
    cases n with
    | zero =>
      intro r c
      refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ m =>
      intro r c
      have hr := row_tiered_of_isPulsarPuzzle hL r c
      have hc := col_tiered_of_isPulsarPuzzle hL r c
      exact ⟨fun h ↦ ⟨hr.1 h, hc.1 h⟩, fun h ↦ ⟨hr.2 h, hc.2 h⟩⟩

private lemma inner_strict_bounds_of_isPulsarPuzzle {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) (p : Fin (m + 1) × Fin (m + 1)) :
    (isCircled (m + 1) p.1 p.2 = true →
      colUncircledCount (m + 2) (rotCW m p).2 + 1 ≤
        (L (rotCW m p).1 (rotCW m p).2).val) ∧
    (isCircled (m + 1) p.1 p.2 = false →
      (L (rotCW m p).1 (rotCW m p).2).val + 1 <
        rowUncircledCount (m + 2) (rotCW m p).1) := by
  have ht := hL.hasTieredEntries
  obtain ⟨_, _, htl⟩ := hL.corner_values
  constructor
  · intro hcirc
    have hle : ∀ c' ∈ (Finset.univ : Finset (Fin (m + 1))),
        colUncircledCount (m + 2) ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ ≤
          (L ⟨0, Nat.zero_lt_succ _⟩ ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩).val :=
      fun c' _ ↦ ((ht ⟨0, Nat.zero_lt_succ _⟩
        ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩).2 (isCircled_zero_row m _)).2
    have hsum_L : ∑ c' : Fin (m + 1),
        (L ⟨0, Nat.zero_lt_succ _⟩ ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩).val =
          ∑ x : Fin (m + 1), x.val := by
      have htot : ∑ c : Fin (m + 2), (L ⟨0, Nat.zero_lt_succ _⟩ c).val =
          ∑ x : Fin (m + 2), x.val :=
        Equiv.sum_comp (Equiv.ofBijective (L ⟨0, Nat.zero_lt_succ _⟩)
          (L.row_bijective ⟨0, Nat.zero_lt_succ _⟩)) Fin.val
      conv_lhs at htot => rw [Fin.sum_univ_succ]
      conv_rhs at htot => rw [Fin.sum_univ_castSucc]
      have h00 : (L ⟨0, Nat.zero_lt_succ _⟩ (0 : Fin (m + 2))).val = m + 1 := congrArg Fin.val htl
      have hsucc : (∑ c' : Fin (m + 1), (L ⟨0, Nat.zero_lt_succ _⟩ c'.succ).val) =
          ∑ c' : Fin (m + 1),
            (L ⟨0, Nat.zero_lt_succ _⟩ ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩).val := rfl
      rw [h00, hsucc] at htot
      simp only [Fin.val_castSucc, Fin.val_last] at htot
      omega
    have hsum_cnt : ∑ c' : Fin (m + 1),
        colUncircledCount (m + 2) ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ =
          ∑ x : Fin (m + 1), x.val := by
      let f_row : Fin (m + 1) → Fin (m + 1) := fun c' ↦
        ⟨rowUncircledCount (m + 1) ⟨m - c'.val, by omega⟩,
          rowUncircledCount_lt (m + 1) (by omega) _⟩
      have hf_bij : Function.Bijective f_row := by
        have hrev : Function.Bijective
            (fun c' : Fin (m + 1) ↦ (⟨m - c'.val, by omega⟩ : Fin (m + 1))) := by
          refine ⟨fun a b h ↦ ?_, fun y ↦ ⟨⟨m - y.val, by omega⟩, ?_⟩⟩
          · have : m - a.val = m - b.val := congrArg Fin.val h
            have ha := a.isLt; have hb := b.isLt
            exact Fin.ext (by omega)
          · have hy := y.isLt
            exact Fin.ext (by dsimp only; omega)
        exact ((uncircledCount_bijective (m + 1) (by omega)).1).comp hrev
      have heq_f : ∀ c' : Fin (m + 1),
          colUncircledCount (m + 2) ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ = (f_row c').val :=
        fun c' ↦ colUncircledCount_succ m c'
      simp_rw [heq_f]
      exact Equiv.sum_comp (Equiv.ofBijective f_row hf_bij) Fin.val
    have hrow0_eq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum_cnt.trans hsum_L.symm)
    let c' : Fin (m + 1) := ⟨m - p.1.val, by omega⟩
    have hc_eq : (rotCW m p).2 = ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ := by
      have hp1 := p.1.isLt
      ext; simp [c']; omega
    have htop := hrow0_eq c' (Finset.mem_univ c')
    rw [← hc_eq] at htop
    have hne_row : (rotCW m p).1 ≠ ⟨0, Nat.zero_lt_succ _⟩ := by
      intro h
      have : (rotCW m p).1.val = 0 := congrArg Fin.val h
      simp at this
    have hne_val : (L (rotCW m p).1 (rotCW m p).2).val ≠
        (L ⟨0, Nat.zero_lt_succ _⟩ (rotCW m p).2).val := by
      intro h
      exact hne_row (L.col_injective (rotCW m p).2 (Fin.ext h))
    have hcirc2 : isCircled (m + 2) (rotCW m p).1 (rotCW m p).2 = true := by
      rw [isCircled_rotCW]; exact hcirc
    have hbound := ((ht (rotCW m p).1 (rotCW m p).2).2 hcirc2).2
    omega
  · intro huncirc
    have hle : ∀ r' ∈ (Finset.univ : Finset (Fin (m + 1))),
        (L ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩).val ≤
          colUncircledCount (m + 1) r' := by
      intro r' _
      have hlt := ((ht ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩
        ⟨0, Nat.zero_lt_succ _⟩).1 (isCircled_zero_col m _ (by simp))).1
      rw [rowUncircledCount_succ] at hlt
      omega
    have hsum_L : ∑ r' : Fin (m + 1),
        (L ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩).val =
          ∑ x : Fin (m + 1), x.val := by
      have htot : ∑ r : Fin (m + 2), (L r ⟨0, Nat.zero_lt_succ _⟩).val =
          ∑ x : Fin (m + 2), x.val :=
        Equiv.sum_comp (Equiv.ofBijective (fun r ↦ L r ⟨0, Nat.zero_lt_succ _⟩)
          (L.col_bijective ⟨0, Nat.zero_lt_succ _⟩)) Fin.val
      conv_lhs at htot => rw [Fin.sum_univ_succ]
      conv_rhs at htot => rw [Fin.sum_univ_castSucc]
      have h00 : (L (0 : Fin (m + 2)) ⟨0, Nat.zero_lt_succ _⟩).val = m + 1 := congrArg Fin.val htl
      have hsucc : (∑ r' : Fin (m + 1), (L r'.succ ⟨0, Nat.zero_lt_succ _⟩).val) =
          ∑ r' : Fin (m + 1),
            (L ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩).val := rfl
      rw [h00, hsucc] at htot
      simp only [Fin.val_castSucc, Fin.val_last] at htot
      omega
    have hsum_cnt : ∑ r' : Fin (m + 1), colUncircledCount (m + 1) r' =
        ∑ x : Fin (m + 1), x.val := by
      let f_col : Fin (m + 1) → Fin (m + 1) :=
        fun r' ↦ ⟨colUncircledCount (m + 1) r', colUncircledCount_lt (m + 1) (by omega) r'⟩
      have hf_bij : Function.Bijective f_col := (uncircledCount_bijective (m + 1) (by omega)).2
      exact Equiv.sum_comp (Equiv.ofBijective f_col hf_bij) Fin.val
    have hcol0_eq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum_L.trans hsum_cnt.symm)
    have hr_eq : (rotCW m p).1 = ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩ := rfl
    have hleft := hcol0_eq p.2 (Finset.mem_univ p.2)
    rw [← hr_eq] at hleft
    have hne_col : (rotCW m p).2 ≠ ⟨0, Nat.zero_lt_succ _⟩ := by
      intro h
      have : (rotCW m p).2.val = 0 := congrArg Fin.val h
      have hp1 := p.1.isLt
      simp at this
      omega
    have hne_val : (L (rotCW m p).1 (rotCW m p).2).val ≠
        (L (rotCW m p).1 ⟨0, Nat.zero_lt_succ _⟩).val := by
      intro h
      exact hne_col (L.row_injective (rotCW m p).1 (Fin.ext h))
    have hcirc2 : isCircled (m + 2) (rotCW m p).1 (rotCW m p).2 = false := by
      rw [isCircled_rotCW]; exact huncirc
    have hbound := ((ht (rotCW m p).1 (rotCW m p).2).1 hcirc2).1
    have hrow_cnt : rowUncircledCount (m + 2) (rotCW m p).1 =
        1 + colUncircledCount (m + 1) p.2 := rowUncircledCount_succ m p.2
    omega

/-! ### Restriction from Size `m + 2` to Size `m + 1` -/

/-- Restricts and unrotates a Pulsar puzzle `L` of size `m + 2` to an `(m + 1) × (m + 1)` table by
rotating `90°` counterclockwise, decrementing circled entries by `1`, and keeping uncircled entries
unchanged. -/
@[expose] def restrictGrid {m : ℕ} {L : LatinSquare (Fin (m + 2))} (hL : IsPulsarPuzzle L)
    (r' c' : Fin (m + 1)) : Fin (m + 1) :=
  let v := (L (rotCW m (r', c')).1 (rotCW m (r', c')).2).val
  if hc : isCircled (m + 1) r' c' = true then
    ⟨v - 1, by
      have hlt := (L (rotCW m (r', c')).1 (rotCW m (r', c')).2).isLt
      omega⟩
  else
    ⟨v, (hL.inner_bounds (r', c')).2 (Bool.eq_false_iff.mpr hc)⟩

@[simp]
lemma restrictGrid_val {m : ℕ} {L : LatinSquare (Fin (m + 2))} (hL : IsPulsarPuzzle L)
    (r' c' : Fin (m + 1)) :
    (restrictGrid hL r' c').val =
      if isCircled (m + 1) r' c' = true then
        (L (rotCW m (r', c')).1 (rotCW m (r', c')).2).val - 1
      else (L (rotCW m (r', c')).1 (rotCW m (r', c')).2).val := by
  by_cases hc : isCircled (m + 1) r' c' = true <;> simp [restrictGrid, hc]

theorem IsPulsarPuzzle.isLatinSquare_restrictGrid {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) : IsLatinSquare (restrictGrid hL) := by
  have ht := hL.hasTieredEntries
  rw [LatinSquare.isLatinSquare_iff_isLatinRectangle]
  refine ⟨fun r' c₁ c₂ heq ↦ ?_, fun c' r₁ r₂ heq ↦ ?_⟩
  · have hbounds₁ := hL.inner_bounds (r', c₁)
    have hbounds₂ := hL.inner_bounds (r', c₂)
    have hval := congrArg Fin.val heq
    have hcol_eq : (rotCW m (r', c₂)).2 = (rotCW m (r', c₁)).2 := rfl
    by_cases h1 : isCircled (m + 1) r' c₁ = true <;> by_cases h2 : isCircled (m + 1) r' c₂ = true
    · rw [restrictGrid_val hL r' c₁, restrictGrid_val hL r' c₂] at hval
      simp only [h1, h2, ↓reduceIte] at hval
      have hv1 := hbounds₁.1 h1
      have hv2 := hbounds₂.1 h2
      have hL_eq₀ : L (rotCW m (r', c₁)).1 (rotCW m (r', c₁)).2 =
          L (rotCW m (r', c₂)).1 (rotCW m (r', c₂)).2 := Fin.ext (by omega)
      have hL_eq : L (rotCW m (r', c₁)).1 (rotCW m (r', c₁)).2 =
          L (rotCW m (r', c₂)).1 (rotCW m (r', c₁)).2 := by
        rw [← hcol_eq]; exact hL_eq₀
      have hr_eq := L.col_injective (rotCW m (r', c₁)).2 hL_eq
      have : c₁.val + 1 = c₂.val + 1 := congrArg Fin.val hr_eq
      exact Fin.ext (by omega)
    · rw [restrictGrid_val hL r' c₁, restrictGrid_val hL r' c₂] at hval
      simp only [h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hval
      have h2' : isCircled (m + 2) (rotCW m (r', c₂)).1 (rotCW m (r', c₂)).2 = false := by
        rw [isCircled_rotCW]; exact Bool.eq_false_iff.mpr h2
      have ht1 := (inner_strict_bounds_of_isPulsarPuzzle hL (r', c₁)).1 h1
      have ht2 := ((ht (rotCW m (r', c₂)).1 (rotCW m (r', c₂)).2).1 h2').2
      have hcnt_eq : colUncircledCount (m + 2) (rotCW m (r', c₂)).2 =
          colUncircledCount (m + 2) (rotCW m (r', c₁)).2 := rfl
      omega
    · rw [restrictGrid_val hL r' c₁, restrictGrid_val hL r' c₂] at hval
      simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
      have h1' : isCircled (m + 2) (rotCW m (r', c₁)).1 (rotCW m (r', c₁)).2 = false := by
        rw [isCircled_rotCW]; exact Bool.eq_false_iff.mpr h1
      have ht1 := ((ht (rotCW m (r', c₁)).1 (rotCW m (r', c₁)).2).1 h1').2
      have ht2 := (inner_strict_bounds_of_isPulsarPuzzle hL (r', c₂)).1 h2
      have hcnt_eq : colUncircledCount (m + 2) (rotCW m (r', c₂)).2 =
          colUncircledCount (m + 2) (rotCW m (r', c₁)).2 := rfl
      omega
    · rw [restrictGrid_val hL r' c₁, restrictGrid_val hL r' c₂] at hval
      simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true,
        ↓reduceIte] at hval
      have hL_eq : L (rotCW m (r', c₁)).1 (rotCW m (r', c₁)).2 =
          L (rotCW m (r', c₂)).1 (rotCW m (r', c₁)).2 := by
        rw [← hcol_eq]; exact Fin.ext hval
      have hr_eq := L.col_injective (rotCW m (r', c₁)).2 hL_eq
      have : c₁.val + 1 = c₂.val + 1 := congrArg Fin.val hr_eq
      exact Fin.ext (by omega)
  · dsimp only at heq
    have hbounds₁ := hL.inner_bounds (r₁, c')
    have hbounds₂ := hL.inner_bounds (r₂, c')
    have hval := congrArg Fin.val heq
    have hrow_eq : (rotCW m (r₂, c')).1 = (rotCW m (r₁, c')).1 := rfl
    have hr₁Lt := r₁.isLt
    have hr₂Lt := r₂.isLt
    by_cases h1 : isCircled (m + 1) r₁ c' = true <;> by_cases h2 : isCircled (m + 1) r₂ c' = true
    · rw [restrictGrid_val hL r₁ c', restrictGrid_val hL r₂ c'] at hval
      simp only [h1, h2, ↓reduceIte] at hval
      have hv1 := hbounds₁.1 h1
      have hv2 := hbounds₂.1 h2
      have hL_eq₀ : L (rotCW m (r₁, c')).1 (rotCW m (r₁, c')).2 =
          L (rotCW m (r₂, c')).1 (rotCW m (r₂, c')).2 := Fin.ext (by omega)
      have hL_eq : L (rotCW m (r₁, c')).1 (rotCW m (r₁, c')).2 =
          L (rotCW m (r₁, c')).1 (rotCW m (r₂, c')).2 := by
        rw [← hrow_eq]; exact hL_eq₀
      have hc_eq := L.row_injective (rotCW m (r₁, c')).1 hL_eq
      have : m + 1 - r₁.val = m + 1 - r₂.val := congrArg Fin.val hc_eq
      exact Fin.ext (by omega)
    · rw [restrictGrid_val hL r₁ c', restrictGrid_val hL r₂ c'] at hval
      simp only [h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at hval
      have h1' : isCircled (m + 2) (rotCW m (r₁, c')).1 (rotCW m (r₁, c')).2 = true := by
        rw [isCircled_rotCW]; exact h1
      have ht1 := ((ht (rotCW m (r₁, c')).1 (rotCW m (r₁, c')).2).2 h1').1
      have ht2 := (inner_strict_bounds_of_isPulsarPuzzle hL (r₂, c')).2 (Bool.eq_false_iff.mpr h2)
      have hrcnt_eq : rowUncircledCount (m + 2) (rotCW m (r₂, c')).1 =
          rowUncircledCount (m + 2) (rotCW m (r₁, c')).1 := rfl
      omega
    · rw [restrictGrid_val hL r₁ c', restrictGrid_val hL r₂ c'] at hval
      simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
      have h2' : isCircled (m + 2) (rotCW m (r₂, c')).1 (rotCW m (r₂, c')).2 = true := by
        rw [isCircled_rotCW]; exact h2
      have ht1 := (inner_strict_bounds_of_isPulsarPuzzle hL (r₁, c')).2 (Bool.eq_false_iff.mpr h1)
      have ht2 := ((ht (rotCW m (r₂, c')).1 (rotCW m (r₂, c')).2).2 h2').1
      have hrcnt_eq : rowUncircledCount (m + 2) (rotCW m (r₂, c')).1 =
          rowUncircledCount (m + 2) (rotCW m (r₁, c')).1 := rfl
      omega
    · rw [restrictGrid_val hL r₁ c', restrictGrid_val hL r₂ c'] at hval
      simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_eq_true,
        ↓reduceIte] at hval
      have hL_eq : L (rotCW m (r₁, c')).1 (rotCW m (r₁, c')).2 =
          L (rotCW m (r₁, c')).1 (rotCW m (r₂, c')).2 := by
        rw [← hrow_eq]; exact Fin.ext hval
      have hc_eq := L.row_injective (rotCW m (r₁, c')).1 hL_eq
      have : m + 1 - r₁.val = m + 1 - r₂.val := congrArg Fin.val hc_eq
      exact Fin.ext (by omega)

/-- Bundled restricted Pulsar puzzle of size `m + 1` extracted from `L` of size `m + 2`. -/
@[expose] def restrictPuzzle {m : ℕ} {L : LatinSquare (Fin (m + 2))} (hL : IsPulsarPuzzle L) :
    LatinSquare (Fin (m + 1)) :=
  ⟨restrictGrid hL, hL.isLatinSquare_restrictGrid.1, hL.isLatinSquare_restrictGrid.2⟩

theorem IsPulsarPuzzle.isPulsarPuzzle_restrict {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) : IsPulsarPuzzle (restrictPuzzle hL) := by
  intro r₀' c₀' hcirc₀
  let w := restrictPuzzle hL r₀' c₀'
  have hw_val : (L (rotCW m (r₀', c₀')).1 (rotCW m (r₀', c₀')).2).val = w.val + 1 := by
    have hb := (hL.inner_bounds (r₀', c₀')).1 hcirc₀
    simp only [w, restrictPuzzle, restrictGrid, hcirc₀, ↓reduceDIte]
    omega
  let v : Fin (m + 2) := ⟨w.val + 1, by omega⟩
  have hLv : L (rotCW m (r₀', c₀')).1 (rotCW m (r₀', c₀')).2 = v := Fin.ext hw_val
  have hcirc2 : isCircled (m + 2) (rotCW m (r₀', c₀')).1 (rotCW m (r₀', c₀')).2 = true := by
    rw [isCircled_rotCW]; exact hcirc₀
  have hcnt_big : circledCount L v = w.val + 2 := by
    have hcnt0 := hL (rotCW m (r₀', c₀')).1 (rotCW m (r₀', c₀')).2 hcirc2
    rw [hLv] at hcnt0
    exact hcnt0
  obtain ⟨c_top, hc_top⟩ := L.row_surjective ⟨0, Nat.zero_lt_succ _⟩ v
  let S_small := Finset.univ.filter (fun q : Fin (m + 1) × Fin (m + 1) ↦
    isCircled (m + 1) q.1 q.2 = true ∧ restrictPuzzle hL q.1 q.2 = w)
  let S_big := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
    isCircled (m + 2) p.1 p.2 = true ∧ L p.1 p.2 = v)
  have hS_big_eq : S_big =
      insert ((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), c_top) (S_small.image (rotCW m)) := by
    ext ⟨r, c⟩
    simp only [S_big, S_small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Prod.mk.injEq, Finset.mem_image]
    constructor
    · rintro ⟨hcirc, hval⟩
      by_cases hr0 : r.val = 0
      · left
        have hr_eq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
        rw [hr_eq] at hval
        exact ⟨hr_eq, L.row_injective ⟨0, Nat.zero_lt_succ _⟩ (hval.trans hc_top.symm)⟩
      · right
        have hc0 : c.val ≠ 0 := by
          intro hc0
          have hc_eq : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
          subst hc_eq
          rw [isCircled_zero_col m r (by omega)] at hcirc
          exact Bool.false_ne_true hcirc
        let q := rotCCW m r c (by omega) (by omega)
        have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
        have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
        have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
        have hcirc_q : isCircled (m + 1) q.1 q.2 = true := by
          rw [← isCircled_rotCW m q, h1, h2]
          exact hcirc
        refine ⟨q, ⟨hcirc_q, ?_⟩, hrot⟩
        simp only [restrictPuzzle, restrictGrid, hcirc_q, ↓reduceDIte]
        have hL_q : L (rotCW m q).1 (rotCW m q).2 = v := by rw [h1, h2]; exact hval
        ext
        simp [v, hL_q]
    · rintro (⟨rfl, rfl⟩ | ⟨q, ⟨hcirc_q, hval_q⟩, hrot⟩)
      · exact ⟨rfl, hc_top⟩
      · have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
        have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
        rw [← h1, ← h2, isCircled_rotCW]
        refine ⟨hcirc_q, ?_⟩
        simp only [restrictPuzzle, restrictGrid, hcirc_q, ↓reduceDIte] at hval_q
        have hb := (hL.inner_bounds q).1 hcirc_q
        have hq_val := congrArg Fin.val hval_q
        rcases q with ⟨qr, qc⟩
        dsimp only at hb hq_val
        ext
        simp only [v]
        omega
  have hnot_mem : ((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), c_top) ∉ S_small.image (rotCW m) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro q _ hrot
    have : (rotCW m q).1.val = 0 := congrArg (fun p ↦ p.1.val) hrot
    simp at this
  have hcard : S_big.card = S_small.card + 1 := by
    rw [hS_big_eq, Finset.card_insert_of_notMem hnot_mem,
      Finset.card_image_of_injective _ (rotCW_injective m)]
  change S_small.card = w.val + 1
  change S_big.card = w.val + 2 at hcnt_big
  omega

/-! ### Lifting from Size `m + 1` to Size `m + 2` -/

/-- Lifts an `(m + 1) × (m + 1)` Latin square `L'` to an `(m + 2) × (m + 2)` table by placing
`L' q.1 q.2 + 1` on circled cells of `m + 1` and `L' q.1 q.2` on uncircled cells under `rotCW m`,
and filling row `0` and column `0` with the row/column uncircled counts. -/
@[expose] def liftGrid {m : ℕ} (L' : LatinSquare (Fin (m + 1))) (r c : Fin (m + 2)) : Fin (m + 2) :=
  if hr : r.val = 0 then
    if hc : c.val = 0 then ⟨m + 1, by omega⟩
    else ⟨rowUncircledCount (m + 1) ⟨m - (c.val - 1), by omega⟩, by
      have := rowUncircledCount_lt (m + 1) (by omega) ⟨m - (c.val - 1), by omega⟩
      omega⟩
  else if hc : c.val = 0 then
    ⟨colUncircledCount (m + 1) ⟨r.val - 1, by omega⟩, by
      have := colUncircledCount_lt (m + 1) (by omega) ⟨r.val - 1, by omega⟩
      omega⟩
  else
    let q := rotCCW m r c (by omega) (by omega)
    let v := (L' q.1 q.2).val
    if isCircled (m + 1) q.1 q.2 then ⟨v + 1, by omega⟩ else ⟨v, by omega⟩

lemma liftGrid_zero_zero {m : ℕ} (L' : LatinSquare (Fin (m + 1))) :
    liftGrid L' ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = ⟨m + 1, by omega⟩ := rfl

lemma liftGrid_zero_succ {m : ℕ} (L' : LatinSquare (Fin (m + 1))) (c' : Fin (m + 1)) :
    liftGrid L' ⟨0, Nat.zero_lt_succ _⟩ ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ =
      ⟨rowUncircledCount (m + 1) ⟨m - c'.val, by omega⟩, by
        have := rowUncircledCount_lt (m + 1) (by omega) ⟨m - c'.val, by omega⟩
        omega⟩ := by
  simp [liftGrid]

lemma liftGrid_succ_zero {m : ℕ} (L' : LatinSquare (Fin (m + 1))) (r' : Fin (m + 1)) :
    liftGrid L' ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ =
      ⟨colUncircledCount (m + 1) r', by
        have := colUncircledCount_lt (m + 1) (by omega) r'
        omega⟩ := by
  simp [liftGrid]

@[simp]
lemma liftGrid_rotCW {m : ℕ} (L' : LatinSquare (Fin (m + 1))) (q : Fin (m + 1) × Fin (m + 1)) :
    liftGrid L' (rotCW m q).1 (rotCW m q).2 =
      if isCircled (m + 1) q.1 q.2 then ⟨(L' q.1 q.2).val + 1, by omega⟩
      else ⟨(L' q.1 q.2).val, by omega⟩ := by
  have hr0 : (rotCW m q).1.val ≠ 0 := by simp
  have hc0 : (rotCW m q).2.val ≠ 0 := by simp; omega
  simp only [liftGrid, hr0, hc0, ↓reduceDIte, rotCCW_rotCW]

lemma liftGrid_isLatinSquare {m : ℕ} {L' : LatinSquare (Fin (m + 1))} (ht' : HasTieredEntries L') :
    IsLatinSquare (liftGrid L') := by
  rw [LatinSquare.isLatinSquare_iff_isLatinRectangle]
  refine ⟨fun r c₁ c₂ heq ↦ ?_, fun c r₁ r₂ heq ↦ ?_⟩
  · by_cases hr : r.val = 0
    · have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
      subst hr'
      by_cases hc1 : c₁.val = 0 <;> by_cases hc2 : c₂.val = 0
      · exact Fin.ext (by omega)
      · let i₂ : Fin (m + 1) := ⟨c₂.val - 1, by omega⟩
        have hc₁' : c₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc1
        have hc₂' : c₂ = ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ :=
          Fin.ext (by dsimp only [i₂]; omega)
        rw [hc₁', hc₂', liftGrid_zero_zero, liftGrid_zero_succ] at heq
        have hlt := rowUncircledCount_lt (m + 1) (by omega) ⟨m - i₂.val, by omega⟩
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · let i₁ : Fin (m + 1) := ⟨c₁.val - 1, by omega⟩
        have hc₁' : c₁ = ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩ :=
          Fin.ext (by dsimp only [i₁]; omega)
        have hc₂' : c₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc2
        rw [hc₁', hc₂', liftGrid_zero_succ, liftGrid_zero_zero] at heq
        have hlt := rowUncircledCount_lt (m + 1) (by omega) ⟨m - i₁.val, by omega⟩
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · let k₁ : Fin (m + 1) := ⟨c₁.val - 1, by omega⟩
        let k₂ : Fin (m + 1) := ⟨c₂.val - 1, by omega⟩
        let i₁ : Fin (m + 1) := ⟨m - k₁.val, by omega⟩
        let i₂ : Fin (m + 1) := ⟨m - k₂.val, by omega⟩
        have hc₁' : c₁ = ⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩ :=
          Fin.ext (by dsimp only [k₁]; omega)
        have hc₂' : c₂ = ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩ :=
          Fin.ext (by dsimp only [k₂]; omega)
        rw [hc₁', hc₂', liftGrid_zero_succ, liftGrid_zero_succ] at heq
        have hval : rowUncircledCount (m + 1) i₁ = rowUncircledCount (m + 1) i₂ :=
          congrArg Fin.val heq
        have hi_eq := (uncircledCount_bijective (m + 1) (by omega)).1.1 (Fin.ext hval)
        have hi_val := congrArg Fin.val hi_eq
        dsimp only [i₁, i₂, k₁, k₂] at hi_val
        have hc₁Lt := c₁.isLt
        have hc₂Lt := c₂.isLt
        exact Fin.ext (by omega)
    · let r' : Fin (m + 1) := ⟨r.val - 1, by omega⟩
      have hr' : r = ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ :=
        Fin.ext (by dsimp only [r']; omega)
      rw [hr'] at heq
      by_cases hc1 : c₁.val = 0 <;> by_cases hc2 : c₂.val = 0
      · exact Fin.ext (by omega)
      · have hc₁' : c₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc1
        let q₂ : Fin (m + 1) × Fin (m + 1) := ⟨⟨m - (c₂.val - 1), by omega⟩, r'⟩
        have hrot₂ : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)), c₂) =
            rotCW m q₂ := by
          ext
          · simp [q₂]
          · simp [q₂]; omega
        have h2_fst : (⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)) =
            (rotCW m q₂).1 := congrArg Prod.fst hrot₂
        have h2_snd : c₂ = (rotCW m q₂).2 := congrArg Prod.snd hrot₂
        rw [hc₁', liftGrid_succ_zero, h2_fst, h2_snd, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        split_ifs at hval with hcirc
        · have hb := (ht' q₂.1 q₂.2).2 hcirc
          dsimp only [q₂, r'] at hb hval
          omega
        · have hb := (ht' q₂.1 q₂.2).1 (Bool.eq_false_iff.mpr hcirc)
          dsimp only [q₂, r'] at hb hval
          omega
      · have hc₂' : c₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc2
        let q₁ : Fin (m + 1) × Fin (m + 1) := ⟨⟨m - (c₁.val - 1), by omega⟩, r'⟩
        have hrot₁ : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)), c₁) =
            rotCW m q₁ := by
          ext
          · simp [q₁]
          · simp [q₁]; omega
        have h1_fst : (⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)) =
            (rotCW m q₁).1 := congrArg Prod.fst hrot₁
        have h1_snd : c₁ = (rotCW m q₁).2 := congrArg Prod.snd hrot₁
        rw [hc₂', liftGrid_succ_zero, h1_fst, h1_snd, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        split_ifs at hval with hcirc
        · have hb := (ht' q₁.1 q₁.2).2 hcirc
          dsimp only [q₁, r'] at hb hval
          omega
        · have hb := (ht' q₁.1 q₁.2).1 (Bool.eq_false_iff.mpr hcirc)
          dsimp only [q₁, r'] at hb hval
          omega
      · let r₁' : Fin (m + 1) := ⟨m - (c₁.val - 1), by omega⟩
        let r₂' : Fin (m + 1) := ⟨m - (c₂.val - 1), by omega⟩
        have hrot₁ : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)), c₁) =
            rotCW m (r₁', r') := by
          ext
          · simp
          · simp [r₁']; omega
        have hrot₂ : ((⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ : Fin (m + 2)), c₂) =
            rotCW m (r₂', r') := by
          ext
          · simp
          · simp [r₂']; omega
        have h1_snd : c₁ = (rotCW m (r₁', r')).2 := congrArg Prod.snd hrot₁
        have h2_snd : c₂ = (rotCW m (r₂', r')).2 := congrArg Prod.snd hrot₂
        change liftGrid L' (rotCW m (r₁', r')).1 c₁ =
          liftGrid L' (rotCW m (r₂', r')).1 c₂ at heq
        rw [h1_snd, h2_snd, liftGrid_rotCW, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        have hc₁Lt := c₁.isLt
        have hc₂Lt := c₂.isLt
        by_cases h1 : isCircled (m + 1) r₁' r' = true <;>
          by_cases h2 : isCircled (m + 1) r₂' r' = true <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
        · have hL' : L' r₁' r' = L' r₂' r' := Fin.ext (by omega)
          have hr'_eq := congrArg Fin.val (L'.col_injective r' hL')
          dsimp only [r₁', r₂'] at hr'_eq
          exact Fin.ext (by omega)
        · have hb1 := (ht' r₁' r').2 h1
          have hb2 := (ht' r₂' r').1 (Bool.eq_false_iff.mpr h2)
          omega
        · have hb1 := (ht' r₁' r').1 (Bool.eq_false_iff.mpr h1)
          have hb2 := (ht' r₂' r').2 h2
          omega
        · have hL' : L' r₁' r' = L' r₂' r' := Fin.ext (by omega)
          have hr'_eq := congrArg Fin.val (L'.col_injective r' hL')
          dsimp only [r₁', r₂'] at hr'_eq
          exact Fin.ext (by omega)
  · dsimp only at heq
    by_cases hc : c.val = 0
    · have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc
      subst hc'
      by_cases hr1 : r₁.val = 0 <;> by_cases hr2 : r₂.val = 0
      · exact Fin.ext (by omega)
      · let i₂ : Fin (m + 1) := ⟨r₂.val - 1, by omega⟩
        have hr₁' : r₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr1
        have hr₂' : r₂ = ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ :=
          Fin.ext (by dsimp only [i₂]; omega)
        rw [hr₁', hr₂', liftGrid_zero_zero, liftGrid_succ_zero] at heq
        have hlt := colUncircledCount_lt (m + 1) (by omega) i₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · let i₁ : Fin (m + 1) := ⟨r₁.val - 1, by omega⟩
        have hr₁' : r₁ = ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩ :=
          Fin.ext (by dsimp only [i₁]; omega)
        have hr₂' : r₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr2
        rw [hr₁', hr₂', liftGrid_succ_zero, liftGrid_zero_zero] at heq
        have hlt := colUncircledCount_lt (m + 1) (by omega) i₁
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · let i₁ : Fin (m + 1) := ⟨r₁.val - 1, by omega⟩
        let i₂ : Fin (m + 1) := ⟨r₂.val - 1, by omega⟩
        have hr₁' : r₁ = ⟨i₁.val + 1, Nat.succ_lt_succ i₁.isLt⟩ :=
          Fin.ext (by dsimp only [i₁]; omega)
        have hr₂' : r₂ = ⟨i₂.val + 1, Nat.succ_lt_succ i₂.isLt⟩ :=
          Fin.ext (by dsimp only [i₂]; omega)
        rw [hr₁', hr₂', liftGrid_succ_zero, liftGrid_succ_zero] at heq
        have hval : colUncircledCount (m + 1) i₁ = colUncircledCount (m + 1) i₂ :=
          congrArg Fin.val heq
        have hi_eq := (uncircledCount_bijective (m + 1) (by omega)).2.1 (Fin.ext hval)
        have hi_val := congrArg Fin.val hi_eq
        dsimp only [i₁, i₂] at hi_val
        exact Fin.ext (by omega)
    · let c' : Fin (m + 1) := ⟨c.val - 1, by omega⟩
      have hc' : c = ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ :=
        Fin.ext (by dsimp only [c']; omega)
      rw [hc'] at heq
      by_cases hr1 : r₁.val = 0 <;> by_cases hr2 : r₂.val = 0
      · exact Fin.ext (by omega)
      · have hr₁' : r₁ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr1
        let q₂ : Fin (m + 1) × Fin (m + 1) := ⟨⟨m - c'.val, by omega⟩, ⟨r₂.val - 1, by omega⟩⟩
        have hrot₂ : (r₂, (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2))) =
            rotCW m q₂ := by
          ext
          · simp [q₂]; omega
          · simp [q₂]; omega
        have h2_fst : r₂ = (rotCW m q₂).1 := congrArg Prod.fst hrot₂
        have h2_snd : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
            (rotCW m q₂).2 := congrArg Prod.snd hrot₂
        rw [hr₁', liftGrid_zero_succ, h2_fst, h2_snd, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        split_ifs at hval with hcirc
        · have hb := (ht' q₂.1 q₂.2).2 hcirc
          dsimp only [q₂, c'] at hb hval
          omega
        · have hb := (ht' q₂.1 q₂.2).1 (Bool.eq_false_iff.mpr hcirc)
          dsimp only [q₂, c'] at hb hval
          omega
      · have hr₂' : r₂ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr2
        let q₁ : Fin (m + 1) × Fin (m + 1) := ⟨⟨m - c'.val, by omega⟩, ⟨r₁.val - 1, by omega⟩⟩
        have hrot₁ : (r₁, (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2))) =
            rotCW m q₁ := by
          ext
          · simp [q₁]; omega
          · simp [q₁]; omega
        have h1_fst : r₁ = (rotCW m q₁).1 := congrArg Prod.fst hrot₁
        have h1_snd : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
            (rotCW m q₁).2 := congrArg Prod.snd hrot₁
        rw [hr₂', liftGrid_zero_succ, h1_fst, h1_snd, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        split_ifs at hval with hcirc
        · have hb := (ht' q₁.1 q₁.2).2 hcirc
          dsimp only [q₁, c'] at hb hval
          omega
        · have hb := (ht' q₁.1 q₁.2).1 (Bool.eq_false_iff.mpr hcirc)
          dsimp only [q₁, c'] at hb hval
          omega
      · let r₀' : Fin (m + 1) := ⟨m - c'.val, by omega⟩
        let c₁' : Fin (m + 1) := ⟨r₁.val - 1, by omega⟩
        let c₂' : Fin (m + 1) := ⟨r₂.val - 1, by omega⟩
        have hrot₁ : (r₁, (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2))) =
            rotCW m (r₀', c₁') := by
          ext
          · simp [c₁']; omega
          · simp [r₀']; omega
        have hrot₂ : (r₂, (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2))) =
            rotCW m (r₀', c₂') := by
          ext
          · simp [c₂']; omega
          · simp [r₀']; omega
        have h1_fst : r₁ = (rotCW m (r₀', c₁')).1 := congrArg Prod.fst hrot₁
        have h1_snd : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
            (rotCW m (r₀', c₁')).2 := congrArg Prod.snd hrot₁
        have h2_fst : r₂ = (rotCW m (r₀', c₂')).1 := congrArg Prod.fst hrot₂
        have h2_snd : (⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ : Fin (m + 2)) =
            (rotCW m (r₀', c₂')).2 := congrArg Prod.snd hrot₂
        have hsnd_eq : (rotCW m (r₀', c₁')).2 = (rotCW m (r₀', c₂')).2 :=
          h1_snd.symm.trans h2_snd
        rw [h1_fst, h1_snd, liftGrid_rotCW] at heq
        rw [h2_fst, hsnd_eq, liftGrid_rotCW] at heq
        have hval := congrArg Fin.val heq
        by_cases h1 : isCircled (m + 1) r₀' c₁' = true <;>
          by_cases h2 : isCircled (m + 1) r₀' c₂' = true <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
        · have hL' : L' r₀' c₁' = L' r₀' c₂' := Fin.ext (by omega)
          have hc'_eq := congrArg Fin.val (L'.row_injective r₀' hL')
          dsimp only [c₁', c₂'] at hc'_eq
          exact Fin.ext (by omega)
        · have hb1 := (ht' r₀' c₁').2 h1
          have hb2 := (ht' r₀' c₂').1 (Bool.eq_false_iff.mpr h2)
          omega
        · have hb1 := (ht' r₀' c₁').1 (Bool.eq_false_iff.mpr h1)
          have hb2 := (ht' r₀' c₂').2 h2
          omega
        · have hL' : L' r₀' c₁' = L' r₀' c₂' := Fin.ext (by omega)
          have hc'_eq := congrArg Fin.val (L'.row_injective r₀' hL')
          dsimp only [c₁', c₂'] at hc'_eq
          exact Fin.ext (by omega)

/-- Bundled lifted Pulsar puzzle of size `m + 2` built from `L'` of size `m + 1`. -/
@[expose] def liftPuzzle {m : ℕ} {L' : LatinSquare (Fin (m + 1))} (ht' : HasTieredEntries L') :
    LatinSquare (Fin (m + 2)) :=
  ⟨liftGrid L', (liftGrid_isLatinSquare ht').1, (liftGrid_isLatinSquare ht').2⟩

theorem liftPuzzle_isPulsarPuzzle {m : ℕ} {L' : LatinSquare (Fin (m + 1))}
    (hL' : IsPulsarPuzzle L') (ht' : HasTieredEntries L') :
    IsPulsarPuzzle (liftPuzzle ht') := by
  intro r₀ c₀ hcirc₀
  let v := liftPuzzle ht' r₀ c₀
  by_cases hv0 : v.val = 0
  · have hv_eq0 : v = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hv0
    have hrow0 : rowUncircledCount (m + 1) ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
      cases m with
      | zero =>
        change (Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card = 0
        simp
      | succ k => exact rowUncircledCount_zero k
    have htr : liftPuzzle ht' ⟨0, Nat.zero_lt_succ _⟩ ⟨m + 1, by omega⟩ =
        ⟨0, Nat.zero_lt_succ _⟩ := by
      have h0 : (⟨m - (m + 1 - 1), by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [liftPuzzle, liftGrid, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        h0]
      exact Fin.ext hrow0
    let S_big := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
      isCircled (m + 2) p.1 p.2 = true ∧ liftPuzzle ht' p.1 p.2 = v)
    have hS_eq : S_big = {((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩)} := by
      ext ⟨r, c⟩
      simp only [S_big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hcirc, hval⟩
        rw [hv_eq0] at hval
        by_cases hr0 : r.val = 0
        · have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
          rw [hr'] at hval
          exact ⟨hr', (liftPuzzle ht').row_injective ⟨0, Nat.zero_lt_succ _⟩ (hval.trans htr.symm)⟩
        · exfalso
          have hc0 : c.val ≠ 0 := by
            intro hc0
            have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
            subst hc'
            rw [isCircled_zero_col m r (by omega)] at hcirc
            exact absurd hcirc (by decide)
          let q := rotCCW m r c (by omega) (by omega)
          have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
          have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
          have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
          have hcirc_q : isCircled (m + 1) q.1 q.2 = true := by
            rw [← isCircled_rotCW m q, h1, h2]
            exact hcirc
          rw [← h1, ← h2] at hval
          simp only [liftPuzzle, liftGrid_rotCW, hcirc_q, ↓reduceIte] at hval
          have : (L' q.1 q.2).val + 1 = 0 := congrArg Fin.val hval
          omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, htr.trans hv_eq0.symm⟩
    change S_big.card = v.val + 1
    rw [hS_eq, Finset.card_singleton, hv0]
  · have hv_pos : 1 ≤ v.val := by omega
    let w : Fin (m + 1) := ⟨v.val - 1, by omega⟩
    obtain ⟨c_top, hc_top⟩ := (liftPuzzle ht').row_surjective ⟨0, Nat.zero_lt_succ _⟩ v
    let S_small := Finset.univ.filter (fun q : Fin (m + 1) × Fin (m + 1) ↦
      isCircled (m + 1) q.1 q.2 = true ∧ L' q.1 q.2 = w)
    let S_big := Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
      isCircled (m + 2) p.1 p.2 = true ∧ liftPuzzle ht' p.1 p.2 = v)
    have hS_big_eq : S_big =
        insert ((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), c_top) (S_small.image (rotCW m)) := by
      ext ⟨r, c⟩
      simp only [S_big, S_small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Prod.mk.injEq, Finset.mem_image]
      constructor
      · rintro ⟨hcirc, hval⟩
        by_cases hr0 : r.val = 0
        · left
          have hr_eq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
          rw [hr_eq] at hval
          exact ⟨hr_eq, (liftPuzzle ht').row_injective ⟨0, Nat.zero_lt_succ _⟩
            (hval.trans hc_top.symm)⟩
        · right
          have hc0 : c.val ≠ 0 := by
            intro hc0
            have hc_eq : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
            subst hc_eq
            rw [isCircled_zero_col m r (by omega)] at hcirc
            exact absurd hcirc (by decide)
          let q := rotCCW m r c (by omega) (by omega)
          have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
          have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
          have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
          have hcirc_q : isCircled (m + 1) q.1 q.2 = true := by
            rw [← isCircled_rotCW m q, h1, h2]
            exact hcirc
          refine ⟨q, ⟨hcirc_q, ?_⟩, hrot⟩
          have hL_q : liftPuzzle ht' (rotCW m q).1 (rotCW m q).2 = v := by rw [h1, h2]; exact hval
          simp only [liftPuzzle, liftGrid_rotCW, hcirc_q, ↓reduceIte] at hL_q
          have hq_val := congrArg Fin.val hL_q
          dsimp only at hq_val
          exact Fin.ext (by dsimp only [w]; omega)
      · rintro (⟨rfl, rfl⟩ | ⟨q, ⟨hcirc_q, hval_q⟩, hrot⟩)
        · exact ⟨rfl, hc_top⟩
        · have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
          have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
          rw [← h1, ← h2, isCircled_rotCW]
          refine ⟨hcirc_q, ?_⟩
          simp only [liftPuzzle, liftGrid_rotCW, hcirc_q, ↓reduceIte]
          have hq_val := congrArg Fin.val hval_q
          dsimp only [w] at hq_val
          exact Fin.ext (by dsimp only; omega)
    have hnot_mem : ((⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)), c_top) ∉ S_small.image (rotCW m) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro q _ hrot
      have : (rotCW m q).1.val = 0 := congrArg (fun p ↦ p.1.val) hrot
      simp at this
    have hcard_small : S_small.card = w.val + 1 := by
      have hne : S_small.Nonempty := by
        obtain ⟨c_w, hc_w⟩ := L'.row_surjective ⟨0, Nat.zero_lt_succ _⟩ w
        exact ⟨(⟨0, Nat.zero_lt_succ _⟩, c_w), by
          simp only [S_small, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨isCircled_zero_row_of_pos (m + 1) (by omega) c_w, hc_w⟩⟩
      obtain ⟨q₀, hq₀⟩ := hne
      simp only [S_small, Finset.mem_filter, Finset.mem_univ, true_and] at hq₀
      have hc := hL' q₀.1 q₀.2 hq₀.1
      rw [hq₀.2] at hc
      exact hc
    change S_big.card = v.val + 1
    rw [hS_big_eq, Finset.card_insert_of_notMem hnot_mem,
      Finset.card_image_of_injective _ (rotCW_injective m), hcard_small]
    dsimp only [w]
    omega

theorem liftPuzzle_hasTieredEntries {m : ℕ} {L' : LatinSquare (Fin (m + 1))}
    (ht' : HasTieredEntries L') : HasTieredEntries (liftPuzzle ht') := by
  intro r c
  by_cases hr : r.val = 0
  · have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
    subst hr'
    have hcirc : isCircled (m + 2) ⟨0, Nat.zero_lt_succ _⟩ c = true := isCircled_zero_row m c
    refine ⟨fun h ↦ by rw [hcirc] at h; exact absurd h (by decide), fun _ ↦ ?_⟩
    rw [rowUncircledCount_zero]
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases hc : c.val = 0
    · have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc
      subst hc'
      rw [colUncircledCount_zero]
      simp [liftPuzzle, liftGrid]
    · let c' : Fin (m + 1) := ⟨c.val - 1, by omega⟩
      have hc' : c = ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ :=
        Fin.ext (by dsimp only [c']; omega)
      rw [hc', colUncircledCount_succ]
      simp [liftPuzzle, liftGrid]
  · by_cases hc : c.val = 0
    · have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc
      subst hc'
      have hcirc : isCircled (m + 2) r ⟨0, Nat.zero_lt_succ _⟩ = false :=
        isCircled_zero_col m r (by omega)
      refine ⟨fun _ ↦ ?_, fun h ↦ by rw [hcirc] at h; exact absurd h (by decide)⟩
      let r' : Fin (m + 1) := ⟨r.val - 1, by omega⟩
      have hr' : r = ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ :=
        Fin.ext (by dsimp only [r']; omega)
      rw [hr', rowUncircledCount_succ, colUncircledCount_zero]
      simp only [liftPuzzle, liftGrid_succ_zero]
      have hlt := colUncircledCount_lt (m + 1) (by omega) r'
      omega
    · let q := rotCCW m r c (by omega) (by omega)
      have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
      have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
      have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
      rw [← h1, ← h2, isCircled_rotCW]
      have hsub : (⟨m - (m - q.1.val), by omega⟩ : Fin (m + 1)) = q.1 := by
        have hq1 := q.1.isLt
        ext; dsimp only; omega
      have hrow_cnt : rowUncircledCount (m + 2) (rotCW m q).1 =
          1 + colUncircledCount (m + 1) q.2 := rowUncircledCount_succ m q.2
      have hcol_cnt : colUncircledCount (m + 2) (rotCW m q).2 =
          rowUncircledCount (m + 1) q.1 := by
        have hcs := colUncircledCount_succ m ⟨m - q.1.val, by omega⟩
        have hfst : (⟨(⟨m - q.1.val, by omega⟩ : Fin (m + 1)).val + 1,
            Nat.succ_lt_succ (⟨m - q.1.val, by omega⟩ : Fin (m + 1)).isLt⟩ : Fin (m + 2)) =
            (rotCW m q).2 := by
          have hq1 := q.1.isLt
          ext; simp; omega
        rw [hfst, hsub] at hcs
        exact hcs
      rw [hrow_cnt, hcol_cnt]
      simp only [liftPuzzle, liftGrid_rotCW]
      constructor
      · intro huncirc
        simp only [huncirc, Bool.false_eq_true, ↓reduceIte]
        have hb := (ht' q.1 q.2).1 huncirc
        omega
      · intro hcirc
        simp only [hcirc, ↓reduceIte]
        have hb := (ht' q.1 q.2).2 hcirc
        omega

@[simp]
lemma restrictPuzzle_liftPuzzle {m : ℕ} {L' : LatinSquare (Fin (m + 1))}
    (hL' : IsPulsarPuzzle L') (ht' : HasTieredEntries L') :
    restrictPuzzle (liftPuzzle_isPulsarPuzzle hL' ht') = L' := by
  refine LatinSquare.ext fun r' c' ↦ ?_
  simp only [restrictPuzzle, restrictGrid, liftPuzzle, liftGrid_rotCW]
  split_ifs with hcirc
  · ext; dsimp only; omega
  · rfl

theorem IsPulsarPuzzle.eq_liftPuzzle {m : ℕ} {L : LatinSquare (Fin (m + 2))}
    (hL : IsPulsarPuzzle L) (ht' : HasTieredEntries (restrictPuzzle hL)) :
    liftPuzzle ht' = L := by
  refine LatinSquare.ext fun r c ↦ ?_
  by_cases hr : r.val = 0
  · have hr' : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr
    subst hr'
    by_cases hc : c.val = 0
    · have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc
      subst hc'
      exact hL.corner_values.2.2.symm
    · obtain ⟨r₀, hr₀⟩ := L.col_surjective c (liftPuzzle ht' ⟨0, Nat.zero_lt_succ _⟩ c)
      dsimp only at hr₀
      by_cases hr₀0 : r₀.val = 0
      · have hr₀' : r₀ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr₀0
        rw [hr₀'] at hr₀
        exact hr₀.symm
      · exfalso
        let q := rotCCW m r₀ c (by omega) (by omega)
        have hrot : rotCW m q = (r₀, c) := rotCW_rotCCW m r₀ c (by omega) (by omega)
        have h1 : (rotCW m q).1 = r₀ := congrArg Prod.fst hrot
        have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
        have hagree : liftPuzzle ht' r₀ c = L r₀ c := by
          rw [← h1, ← h2]
          simp only [liftPuzzle, liftGrid_rotCW]
          dsimp only [restrictPuzzle, restrictGrid]
          split_ifs with hcirc
          · have hb := (hL.inner_bounds q).1 hcirc
            rcases q with ⟨q1, q2⟩
            ext; dsimp only; omega
          · rfl
        have hr_eq := (liftPuzzle ht').col_injective c (hr₀.symm.trans hagree.symm)
        have : (0 : ℕ) = r₀.val := congrArg Fin.val hr_eq
        omega
  · by_cases hc : c.val = 0
    · have hc' : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc
      subst hc'
      obtain ⟨c₀, hc₀⟩ := L.row_surjective r (liftPuzzle ht' r ⟨0, Nat.zero_lt_succ _⟩)
      by_cases hc₀0 : c₀.val = 0
      · have hc₀' : c₀ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc₀0
        rw [hc₀'] at hc₀
        exact hc₀.symm
      · exfalso
        let q := rotCCW m r c₀ (by omega) (by omega)
        have hrot : rotCW m q = (r, c₀) := rotCW_rotCCW m r c₀ (by omega) (by omega)
        have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
        have h2 : (rotCW m q).2 = c₀ := congrArg Prod.snd hrot
        have hagree : liftPuzzle ht' r c₀ = L r c₀ := by
          rw [← h1, ← h2]
          simp only [liftPuzzle, liftGrid_rotCW]
          dsimp only [restrictPuzzle, restrictGrid]
          split_ifs with hcirc
          · have hb := (hL.inner_bounds q).1 hcirc
            rcases q with ⟨q1, q2⟩
            ext; dsimp only; omega
          · rfl
        have hc_eq := (liftPuzzle ht').row_injective r (hc₀.symm.trans hagree.symm)
        have : (0 : ℕ) = c₀.val := congrArg Fin.val hc_eq
        omega
    · let q := rotCCW m r c (by omega) (by omega)
      have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
      have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
      have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
      rw [← h1, ← h2]
      simp only [liftPuzzle, liftGrid_rotCW]
      dsimp only [restrictPuzzle, restrictGrid]
      split_ifs with hcirc
      · have hb := (hL.inner_bounds q).1 hcirc
        rcases q with ⟨q1, q2⟩
        ext; dsimp only; omega
      · rfl

/-! ### Existence and Uniqueness of Pulsar Puzzles -/

/-- Every positive size `N ≥ 1` admits a unique Pulsar puzzle. -/
theorem existsUnique_pulsarPuzzle (N : ℕ) (hN : 1 ≤ N) :
    ∃! L : LatinSquare (Fin N), IsPulsarPuzzle L := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨⟨fun _ _ ↦ 0,
        fun _ ↦ ⟨fun a b _ ↦ Fin.ext (by omega), fun x ↦ ⟨0, Fin.ext (by omega)⟩⟩,
        fun _ ↦ ⟨fun a b _ ↦ Fin.ext (by omega), fun x ↦ ⟨0, Fin.ext (by omega)⟩⟩⟩, ?_, ?_⟩
      · intro r c _
        change (Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ true = true ∧ (0 : Fin 1) = 0)).card =
          (0 : Fin 1).val + 1
        simp
      · intro L _
        refine LatinSquare.ext fun r c ↦ ?_
        exact Fin.ext (by omega)
    | succ m =>
      obtain ⟨L', hL', huniq'⟩ := ih (by omega)
      have ht' := hL'.hasTieredEntries
      refine ⟨liftPuzzle ht', liftPuzzle_isPulsarPuzzle hL' ht', fun L hL ↦ ?_⟩
      have hres_eq : restrictPuzzle hL = L' := huniq' (restrictPuzzle hL) hL.isPulsarPuzzle_restrict
      have hL_eq : L = liftPuzzle (hL.isPulsarPuzzle_restrict.hasTieredEntries) :=
        (hL.eq_liftPuzzle _).symm
      rw [hL_eq]
      congr 1

/-- The unique Pulsar puzzle of size `N ≥ 1`. -/
noncomputable def pulsarPuzzle (N : ℕ) (hN : 1 ≤ N) : LatinSquare (Fin N) :=
  Classical.choose (existsUnique_pulsarPuzzle N hN)

lemma isPulsarPuzzle_pulsarPuzzle (N : ℕ) (hN : 1 ≤ N) :
    IsPulsarPuzzle (pulsarPuzzle N hN) :=
  (Classical.choose_spec (existsUnique_pulsarPuzzle N hN)).1

lemma hasTieredEntries_pulsarPuzzle (N : ℕ) (hN : 1 ≤ N) :
    HasTieredEntries (pulsarPuzzle N hN) :=
  (isPulsarPuzzle_pulsarPuzzle N hN).hasTieredEntries

lemma eq_pulsarPuzzle_of_isPulsarPuzzle {N : ℕ} (hN : 1 ≤ N) {L : LatinSquare (Fin N)}
    (hL : IsPulsarPuzzle L) : L = pulsarPuzzle N hN :=
  (Classical.choose_spec (existsUnique_pulsarPuzzle N hN)).2 L hL

lemma liftPuzzle_pulsarPuzzle (m : ℕ) :
    liftPuzzle (hasTieredEntries_pulsarPuzzle (m + 1) (by omega)) =
      pulsarPuzzle (m + 2) (by omega) :=
  eq_pulsarPuzzle_of_isPulsarPuzzle (by omega)
    (liftPuzzle_isPulsarPuzzle (isPulsarPuzzle_pulsarPuzzle (m + 1) (by omega)) _)

end Papers.arxiv_2510_17893
