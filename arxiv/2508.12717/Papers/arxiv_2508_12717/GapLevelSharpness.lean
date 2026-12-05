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

public import Papers.arxiv_2508_12717.GapLevelMain

/-!
# Sharpness, Boundary Classifications, and Erratum Repair for Gap-Level Statistics

This module establishes the sharpness counterexamples, erratum repair, exact `↔` Euler--Mahonian
parameter classifications, and computational non-vacuity witness for the Section 1 remarks of
`arXiv:2508.12717` (`New_r_Euler_Mahonian_statistics.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.not_isREulerMahonian_rExcedanceCount_denert`,
  `Papers.arxiv_2508_12717.isREulerMahonian_rExcedanceCount_denert_iff`: failure of
  $(r\mathrm{exc}, \mathrm{den})$ for `2 ≤ r` and exact classification `r = 1` for `1 ≤ r`.
* `Papers.arxiv_2508_12717.gGapLevelDenert_add_two_eq_add_one`,
  `Papers.arxiv_2508_12717.erratum_remark_gapLevel_add_two_isREulerMahonian`: exact identity
  $g\mathrm{den}_{g+2} = g\mathrm{den}_{g+1}$ and disproof of the unqualified `h > g + l`
  non-equidistribution remark at `l = 1`, `h = g + 2` (`1 ≤ g`).
* `Papers.arxiv_2508_12717.not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_of_two_le`
  and
  `Papers.arxiv_2508_12717.not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_one_of_ge`
  with
  `Papers.arxiv_2508_12717.not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`,
  `Papers.arxiv_2508_12717.isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff`, and
  `Papers.arxiv_2508_12717.not_isEulerMahonian_excedanceCount_rLevelDenert_four`: sharp
  non-equidistribution theorems above the `g + l` bound and complete `↔` classification of all
  `(g + l - 1)`-Euler--Mahonian triples `(g, l, h)` with `1 ≤ g, l, h`.
* `Papers.arxiv_2508_12717.gapLevelMain_witness`: computational non-vacuity and
  joint-satisfiability witness on `Fin 4` and `Fin 5` at `(g, l, h) = (2, 2, 3)` and the
  `l = 1, h = g + 2` boundary case.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex` (`arXiv:2508.12717`):
  - Section 1.3, Remark (lines 358--360): `not_isREulerMahonian_rExcedanceCount_denert`,
    `isREulerMahonian_rExcedanceCount_denert_iff`.
  - Section 1.3, Remark (lines 368--373): `gGapLevelDenert_add_two_eq_add_one`,
    `erratum_remark_gapLevel_add_two_isREulerMahonian`,
    `not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_of_two_le`,
    `not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_one_of_ge`,
    `not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`,
    `isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff`,
    `not_isEulerMahonian_excedanceCount_rLevelDenert_four`.

## Formalization Notes

- `New_r_Euler_Mahonian_statistics.tex:368-373` (`arXiv:2508.12717`,
  Remark after `\label{mian-general-theorem}`): The source Remark asserts without restriction that
  $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ is not $(g + \ell - 1)$-Euler--Mahonian whenever
  `h > g + l`. For `l = 1` and `h = g + 2` (`= g + l + 1`), however, `gGapLevelDenert g (g + 2) =
  gGapLevelDenert g (g + 1)` identically on every permutation `σ`
  (`gGapLevelDenert_add_two_eq_add_one`), so for all `1 ≤ g`,
  `(gGapLevelExcedanceCount g 1, gGapLevelDenert g (g + 2))` is `(g + 1 - 1)`-Euler--Mahonian
  (`erratum_remark_gapLevel_add_two_isREulerMahonian`). For all remaining triples with `1 ≤ g`,
  `1 ≤ l`, `g + l < h`, and `¬ (l = 1 ∧ h = g + 2)`, non-equidistribution holds
  (`not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`), giving the exact
  necessary and sufficient condition `h ≤ g + l ∨ (l = 1 ∧ h = g + 2)`
  (`isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff`).
-/

public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Sharpness counterexamples and exact parameter classifications -/

section Sharpness

private lemma rDescent_at_unique_ends {m : ℕ} (τ : Perm (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ τ.rDescentSet m) :
    ∃ h : (i : ℕ) + 1 < m + 1, τ i = Fin.last m ∧ τ ⟨(i : ℕ) + 1, h⟩ = 0 := by
  rw [mem_rDescentSet_iff, isRDescentAt_iff] at hi
  obtain ⟨h, hle⟩ := hi
  have h1 : (τ i : ℕ) < m + 1 := (τ i).isLt
  refine ⟨h, Fin.ext ?_, Fin.ext ?_⟩ <;> simp only [Fin.val_last, Fin.val_zero] <;> omega

private lemma rInv_pair_injOn {n : ℕ} (a a' : Fin n) (S : Finset (Fin n)) (ha : a ∉ S) :
    Set.InjOn (fun k : Fin n ↦ if k < a then (k, a') else (a, k)) S := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hk₁_ne : k₁ ≠ a := fun h ↦ ha (h ▸ hk₁)
  have hk₂_ne : k₂ ≠ a := fun h ↦ ha (h ▸ hk₂)
  by_cases h1 : k₁ < a <;> by_cases h2 : k₂ < a <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
  · exact heq.1
  · exact absurd heq.1 hk₁_ne
  · exact absurd heq.1.symm hk₂_ne
  · exact heq.2

/-- For `2 ≤ r`, `(rExcedanceCount r, denert)` is not `r`-Euler--Mahonian. -/
theorem not_isREulerMahonian_rExcedanceCount_denert {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsREulerMahonian r (fun _ σ ↦ (σ.rExcedanceCount r, σ.denert)) := by
  intro h
  rw [isREulerMahonian_def, isStatEquidistributed_iff_card_filter] at h
  have hn := h (r + 1) (1, 1)
  let σ : Perm (Fin (r + 1)) := insertMaxPerm 0 (1 : Perm (Fin r))
  have hσ_rExc : σ.rExcedanceSet r = {0} := by
    ext i
    rw [mem_rExcedanceSet_iff, Finset.mem_singleton]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [σ, insertMaxPerm_apply_self, Fin.val_zero, zero_add, Fin.val_last, le_refl,
        eq_self]
    · simp only [Fin.succ_ne_zero, iff_false, not_le]
      have hsj : j.succ = (0 : Fin (r + 1)).succAbove j := rfl
      rw [show σ j.succ = (j.castSucc : Fin (r + 1)) by
        dsimp only [σ]; rw [hsj, insertMaxPerm_apply_succAbove, Perm.one_apply]]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  have hσ_exc : σ.excedanceSet = {0} := by
    ext i
    rw [mem_excedanceSet_iff, Finset.mem_singleton]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [σ, insertMaxPerm_apply_self, Fin.lt_def, Fin.val_zero, Fin.val_last, eq_self,
        iff_true]
      omega
    · simp only [Fin.succ_ne_zero, iff_false, not_lt]
      have hsj : j.succ = (0 : Fin (r + 1)).succAbove j := rfl
      rw [show σ j.succ = (j.castSucc : Fin (r + 1)) by
        dsimp only [σ]; rw [hsj, insertMaxPerm_apply_succAbove, Perm.one_apply]]
      exact Fin.le_def.mpr (by simp)
  have hσ_compl_inv : ((({0} : Finset (Fin (r + 1)))ᶜ).inversions σ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_inversions, Finset.mem_compl, Finset.mem_singleton, Finset.mem_compl,
      Finset.mem_singleton] at hab
    obtain ⟨ha, hb, hab_lt, hσ_lt⟩ := hab
    obtain ⟨ja, rfl⟩ := Fin.exists_succ_eq.mpr ha
    obtain ⟨jb, rfl⟩ := Fin.exists_succ_eq.mpr hb
    have hsa : ja.succ = (0 : Fin (r + 1)).succAbove ja := rfl
    have hsb : jb.succ = (0 : Fin (r + 1)).succAbove jb := rfl
    dsimp only [σ] at hσ_lt
    rw [hsa, hsb, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove, Perm.one_apply,
      Perm.one_apply, Fin.castSucc_lt_castSucc_iff] at hσ_lt
    exact lt_asymm (Fin.succ_lt_succ_iff.mp hab_lt) hσ_lt
  have hσ_den : σ.denert = 1 := by
    rw [denert_def, hσ_exc, Finset.sum_singleton, Finset.inversions_singleton, Finset.card_empty,
      hσ_compl_inv]
    rfl
  have hσ_pair : (σ.rExcedanceCount r, σ.denert) = (1, 1) := by
    rw [rExcedanceCount_def, hσ_rExc, Finset.card_singleton, hσ_den]
  have hpos : 0 < (Finset.univ.filter fun π : Perm (Fin (r + 1)) ↦
      (π.rExcedanceCount r, π.denert) = (1, 1)).card :=
    Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_pair⟩⟩
  have hzero : (Finset.univ.filter fun τ : Perm (Fin (r + 1)) ↦
      (τ.rDescentCount r, τ.rMajorIndex r) = (1, 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hτ
    have hdes : τ.rDescentCount r = 1 := (Prod.ext_iff.mp hτ).1
    have hmaj : τ.rMajorIndex r = 1 := (Prod.ext_iff.mp hτ).2
    have hne : (τ.rDescentSet r).Nonempty := Finset.card_pos.mp (by rw [← rDescentCount_def]; omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨h_lt, hτi, hτ1⟩ := rDescent_at_unique_ends τ hi
    have hsum_le : (i : ℕ) + 1 ≤ ∑ j ∈ τ.rDescentSet r, ((j : ℕ) + 1) :=
      Finset.single_le_sum (f := fun j : Fin (r + 1) ↦ (j : ℕ) + 1) (fun _ _ ↦ Nat.zero_le _) hi
    by_cases hi0 : i = 0
    · subst hi0
      let i1 : Fin (r + 1) := ⟨(0 : Fin (r + 1)).val + 1, h_lt⟩
      let k : Fin (r + 1) := ⟨2, by omega⟩
      have h0k : (0 : Fin (r + 1)) < k := by rw [Fin.lt_def, Fin.val_zero]; simp [k]
      have hki1 : k ≠ i1 := fun heq ↦ by have := congrArg Fin.val heq; simp [i1, k] at this
      have hτk_lt : τ k < τ 0 := by
        rw [hτi, Fin.lt_last_iff_ne_last]
        exact fun heq ↦ h0k.ne' (τ.injective (heq.trans hτi.symm))
      have hτk_pos : 0 < (τ k : ℕ) := by
        by_contra h0
        have hτk0 : τ k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        exact hki1 (τ.injective (hτk0.trans hτ1.symm))
      have hk_mem : (0, k) ∈ τ.rInversions r := by
        rw [mem_rInversions_iff]
        dsimp only
        refine ⟨h0k, hτk_lt, ?_⟩
        rw [hτi, Fin.val_last]
        omega
      have hinv_pos : 1 ≤ (τ.rInversions r).card := Finset.card_pos.mpr ⟨(0, k), hk_mem⟩
      rw [rMajorIndex_def] at hmaj
      omega
    · have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
      rw [rMajorIndex_def] at hmaj
      omega
  omega

/-- For `1 ≤ r`, the pair `(rExcedanceCount r, denert)` is `r`-Euler--Mahonian if and only if
`r = 1`. -/
theorem isREulerMahonian_rExcedanceCount_denert_iff {r : ℕ} (hr : 1 ≤ r) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rExcedanceCount r, σ.denert)) ↔ r = 1 := by
  constructor
  · intro h
    by_contra hrne
    exact not_isREulerMahonian_rExcedanceCount_denert (by omega) h
  · rintro rfl
    have h1 := gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian
      (g := 1) (l := 1) (h := 1) le_rfl le_rfl le_rfl (by omega)
    simpa only [Nat.add_sub_cancel, gGapLevelExcedanceCount_one_right, rExcedanceCount_one,
      gGapLevelDenert_one_right, rDenert_one] using h1

/-- Shifting the level parameter from `g + 1` to `g + 2` leaves `gGapLevelDenert` invariant on
every permutation `σ : Perm (Fin n)`. -/
theorem gGapLevelDenert_add_two_eq_add_one {n g : ℕ} (σ : Perm (Fin n)) :
    σ.gGapLevelDenert g (g + 2) = σ.gGapLevelDenert g (g + 1) := by
  rcases n with _ | m
  · rw [gGapLevelDenert_zero, gGapLevelDenert_zero]
  · let P1 := σ.gGapLevelExcedanceLetterPos g (g + 1)
    let P2 := σ.gGapLevelExcedanceLetterPos g (g + 2)
    have hP2_sub : P2 ⊆ P1 := fun i hi ↦ by
      rw [mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢
      exact ⟨hi.1, by omega⟩
    by_cases hP : P1 = P2
    · rw [gGapLevelDenert_def, gGapLevelDenert_def]
      change (∑ i ∈ P2, ((i : ℕ) + g)) + (P2.inversions σ).card + (P2ᶜ.inversions σ).card =
        (∑ i ∈ P1, ((i : ℕ) + g)) + (P1.inversions σ).card + (P1ᶜ.inversions σ).card
      rw [hP]
    · obtain ⟨x, hx1, hx2⟩ :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hP2_sub, Ne.symm hP⟩)
      rw [mem_gGapLevelExcedanceLetterPos_iff] at hx1 hx2
      have hx0 : x = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hx0
      have hσ0 : (σ 0 : ℕ) = g := by omega
      have hgm : g < m + 1 := hσ0 ▸ (σ 0).isLt
      have h0_not_P2 : (0 : Fin (m + 1)) ∉ P2 := by
        rw [mem_gGapLevelExcedanceLetterPos_iff]; omega
      have hP1_eq : P1 = insert 0 P2 := by
        ext i
        simp only [Finset.mem_insert, mem_gGapLevelExcedanceLetterPos_iff, P1, P2]
        constructor
        · intro hi
          by_cases hi0 : i = 0
          · exact Or.inl hi0
          · right
            have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            exact ⟨hi.1, by omega⟩
        · rintro (rfl | hi)
          · exact ⟨by simp [hσ0], by omega⟩
          · exact ⟨hi.1, by omega⟩
      have h0_not_P1c : (0 : Fin (m + 1)) ∉ P1ᶜ := by simp [hP1_eq]
      have hP2c_eq : P2ᶜ = insert 0 P1ᶜ := by
        ext i; by_cases hi0 : i = 0 <;> simp [hi0, h0_not_P2, hP1_eq]
      have hsum : (∑ i ∈ P1, ((i : ℕ) + g)) = g + ∑ i ∈ P2, ((i : ℕ) + g) := by
        rw [hP1_eq, Finset.sum_insert h0_not_P2, Fin.val_zero, zero_add]
      have hP1_inv : (P1.inversions σ).card = (P2.inversions σ).card := by
        rw [hP1_eq, Finset.card_inversions_insert σ h0_not_P2]
        have hleft : (P2.filter fun b ↦ b < 0 ∧ σ 0 < σ b).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun b _ hb ↦ absurd hb.1 (Fin.not_lt_zero b)
        have hright : (P2.filter fun b ↦ 0 < b ∧ σ b < σ 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b hb ⟨_, hlt⟩
          rw [mem_gGapLevelExcedanceLetterPos_iff] at hb
          have hlt_nat : (σ b : ℕ) < (σ 0 : ℕ) := Fin.lt_def.mp hlt
          omega
        rw [hleft, hright, add_zero, add_zero]
      have hP2c_inv : (P2ᶜ.inversions σ).card = (P1ᶜ.inversions σ).card + g := by
        rw [hP2c_eq, Finset.card_inversions_insert σ h0_not_P1c]
        have hleft : (P1ᶜ.filter fun b ↦ b < 0 ∧ σ 0 < σ b).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun b _ hb ↦ absurd hb.1 (Fin.not_lt_zero b)
        have hright_eq :
            (P1ᶜ.filter fun b ↦ 0 < b ∧ σ b < σ 0) =
              Finset.univ.filter fun b : Fin (m + 1) ↦ (σ b : ℕ) < g := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, P1,
            mem_gGapLevelExcedanceLetterPos_iff, Fin.lt_def, Fin.val_zero, hσ0]
          refine ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hbg ↦ ?_⟩
          have hb0 : 0 < (b : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ by
            have hb_eq : b = 0 := Fin.ext h0; rw [hb_eq] at hbg; omega
          exact ⟨fun h ↦ by omega, hb0, hbg⟩
        have hbij :
            (Finset.univ.filter fun b : Fin (m + 1) ↦ (σ b : ℕ) < g).card =
              (Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) < g).card :=
          Finset.card_bij (fun b _ ↦ σ b)
            (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h ↦ σ.injective h)
            (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
        have hright : (P1ᶜ.filter fun b ↦ 0 < b ∧ σ b < σ 0).card = g := by
          rw [hright_eq, hbij, Fin.card_filter_val_lt, Nat.min_eq_right hgm.le]
        rw [hleft, add_zero, hright]
      rw [gGapLevelDenert_def, gGapLevelDenert_def]
      change (∑ i ∈ P2, ((i : ℕ) + g)) + (P2.inversions σ).card + (P2ᶜ.inversions σ).card =
        (∑ i ∈ P1, ((i : ℕ) + g)) + (P1.inversions σ).card + (P1ᶜ.inversions σ).card
      rw [hsum, hP1_inv, hP2c_inv]
      omega

/-- For `1 ≤ g`, the pair `(gGapLevelExcedanceCount g 1, gGapLevelDenert g (g + 2))` is
`(g + 1 - 1)`-Euler--Mahonian, disproving the unqualified `h > g + l` non-equidistribution
claim at `l = 1` and `h = g + 2`. -/
theorem erratum_remark_gapLevel_add_two_isREulerMahonian {g : ℕ} (hg : 1 ≤ g) :
    IsREulerMahonian (g + 1 - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g (g + 2))) := by
  have heq :
      (fun n (σ : Perm (Fin n)) ↦
          (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g (g + 2))) =
        fun _ σ ↦ (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g (g + 1)) := by
    funext n σ
    rw [gGapLevelDenert_add_two_eq_add_one σ]
  rw [heq]
  exact gGapLevelExcedanceCount_gGapLevelDenert_add_isREulerMahonian hg le_rfl

/-- For `1 ≤ g`, `2 ≤ l`, and `g + l + 1 ≤ h`, `(gGapLevelExcedanceCount g l, gGapLevelDenert g h)`
is not `(g + l - 1)`-Euler--Mahonian. -/
theorem not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_of_two_le {g l h : ℕ}
    (hg : 1 ≤ g) (hl : 2 ≤ l) (hh : g + l + 1 ≤ h) :
    ¬ IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) := by
  intro heq
  rw [isREulerMahonian_def, isStatEquidistributed_iff_card_filter] at heq
  let m := g + l - 1
  have hm_succ : m + 1 = g + l := by omega
  have hn := heq (m + 1) (1, g)
  let p : Fin (m + 1) := ⟨l - 1, by omega⟩
  let σ : Perm (Fin (m + 1)) := insertMaxPerm p (1 : Perm (Fin m))
  have hσ_exc : σ.gGapLevelExcedanceSet g l = {p} := by
    ext i
    rw [mem_gGapLevelExcedanceSet_iff, Finset.mem_singleton]
    by_cases hip : i = p
    · subst hip
      simp only [σ, insertMaxPerm_apply_self, Fin.val_last, eq_self, iff_true, p]
      omega
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip
      have hj_ne : p.succAbove j ≠ p := Fin.succAbove_ne p j
      simp only [hj_ne, iff_false, not_and]
      intro hig _
      have hσj : σ (p.succAbove j) = j.castSucc := by
        dsimp only [σ]; rw [insertMaxPerm_apply_succAbove, Perm.one_apply]
      rw [hσj, Fin.val_castSucc] at hig
      have hle : (j : ℕ) ≤ (p.succAbove j : ℕ) := by
        rcases lt_or_ge j.castSucc p with hlt | hge
        · rw [Fin.succAbove_of_castSucc_lt p j hlt, Fin.val_castSucc]
        · rw [Fin.succAbove_of_le_castSucc p j hge, Fin.val_succ]; omega
      omega
  have hσ_den : σ.gGapLevelDenert g h = g := by
    rw [gGapLevelDenert_eq_card_inversionsSet_of_lt σ g (by omega : m + 1 < h)]
    dsimp only [σ]
    rw [card_inversionsSet_insertMaxPerm, card_inversionsSet_perm_one, zero_add]
    simp only [p]; omega
  have hσ_pair : (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h) = (1, g) := by
    rw [gGapLevelExcedanceCount_def, hσ_exc, Finset.card_singleton, hσ_den]
  have hpos : 0 < (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
      (π.gGapLevelExcedanceCount g l, π.gGapLevelDenert g h) = (1, g)).card :=
    Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_pair⟩⟩
  have hzero : (Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦
      (τ.rDescentCount m, τ.rMajorIndex m) = (1, g)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hτ
    have hdes : τ.rDescentCount m = 1 := (Prod.ext_iff.mp hτ).1
    have hmaj : τ.rMajorIndex m = g := (Prod.ext_iff.mp hτ).2
    have hne : (τ.rDescentSet m).Nonempty := Finset.card_pos.mp (by rw [← rDescentCount_def]; omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨h_lt, hτi, hτ1⟩ := rDescent_at_unique_ends τ hi
    let i1 : Fin (m + 1) := ⟨(i : ℕ) + 1, h_lt⟩
    let S : Finset (Fin (m + 1)) := (Finset.univ.erase i).erase i1
    have hii1 : i ≠ i1 := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [i1]))
    have hS_card : S.card = m - 1 := by
      have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin (m + 1))).erase i :=
        Finset.mem_erase.mpr ⟨hii1.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    let f : Fin (m + 1) → Fin (m + 1) × Fin (m + 1) := fun k ↦
      if k < i then (k, i1) else (i, k)
    have hf_maps : ∀ k ∈ S, f k ∈ τ.rInversions m := by
      intro k hk
      have hki1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [mem_rInversions_iff]
      by_cases hlt : k < i
      · simp only [f, hlt, ↓reduceIte]
        have hk_i1 : k < i1 := hlt.trans (Fin.lt_def.mpr (by simp [i1]))
        have hτ_lt : τ i1 < τ k := by
          rw [hτ1]
          exact Fin.pos_iff_ne_zero.mpr fun heq ↦ hki1 (τ.injective (heq.trans hτ1.symm))
        have hτk_lt : (τ k : ℕ) < m := by
          have hk_ne_last : τ k ≠ Fin.last m := fun heq ↦ hki (τ.injective (heq.trans hτi.symm))
          have h1 := (τ k).isLt
          have h2 : (τ k : ℕ) ≠ m := fun heq ↦ hk_ne_last (Fin.ext (by simp [heq]))
          omega
        refine ⟨hk_i1, hτ_lt, ?_⟩
        rw [hτ1, Fin.val_zero, zero_add]
        exact hτk_lt
      · simp only [f, hlt, ↓reduceIte]
        have hi1k : i1 < k := Fin.lt_def.mpr (by
          have hk_ge : (i : ℕ) ≤ (k : ℕ) := not_lt.mp hlt
          have hk_ne : (k : ℕ) ≠ (i : ℕ) := fun heq ↦ hki (Fin.ext heq)
          have hk_ne1 : (k : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hki1 (Fin.ext heq)
          simp only [i1]; omega)
        have hik : i < k := (Fin.lt_def.mpr (by simp [i1])).trans hi1k
        have hτ_lt : τ k < τ i := by
          rw [hτi, Fin.lt_last_iff_ne_last]
          exact fun heq ↦ hki (τ.injective (heq.trans hτi.symm))
        have hτk_pos : 0 < (τ k : ℕ) := by
          by_contra h0
          have hτk0 : τ k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          exact hki1 (τ.injective (hτk0.trans hτ1.symm))
        refine ⟨hik, hτ_lt, ?_⟩
        rw [hτi, Fin.val_last]
        omega
    have hinv_le : m - 1 ≤ (τ.rInversions m).card := by
      rw [← hS_card]
      exact Finset.card_le_card_of_injOn f hf_maps (rInv_pair_injOn i i1 S (by simp [S]))
    have hsum_le : 1 ≤ ∑ j ∈ τ.rDescentSet m, ((j : ℕ) + 1) :=
      le_trans (by omega) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    rw [rMajorIndex_def] at hmaj
    omega
  dsimp only [m] at hn hpos hzero
  omega

private lemma rInv_pair_of_bounds {g : ℕ} (hg : 2 ≤ g) (τ : Perm (Fin (g + 2)))
    {a a' k : Fin (g + 2)} (haa' : a < a') (ha : g ≤ (τ a : ℕ)) (ha' : (τ a' : ℕ) ≤ 1)
    (hka : k ≠ a) (hk1 : 2 ≤ (τ k : ℕ)) (hk2 : (τ k : ℕ) ≤ g - 1) :
    (if k < a then (k, a') else (a, k)) ∈ τ.rInversions g := by
  rw [mem_rInversions_iff]
  by_cases hlt : k < a
  · simp only [hlt, ↓reduceIte]
    exact ⟨hlt.trans haa', Fin.lt_def.mpr (by omega), by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hak : a < k := lt_of_le_of_ne (not_lt.mp hlt) hka.symm
    have ha_lt : (τ a : ℕ) < g + 2 := (τ a).isLt
    exact ⟨hak, Fin.lt_def.mpr (by omega), by omega⟩

private lemma rMajorIndex_ge_of_rDescentCount_eq_two {g : ℕ} (hg : 2 ≤ g)
    (τ : Perm (Fin (g + 2))) (hdes : τ.rDescentCount g = 2) :
    2 * g + 1 ≤ τ.rMajorIndex g := by
  have hlt1 : 1 < (τ.rDescentSet g).card := by rw [← rDescentCount_def, hdes]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt1
  obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂⟩ :
      ∃ i₁ i₂ : Fin (g + 2), i₁ ∈ τ.rDescentSet g ∧ i₂ ∈ τ.rDescentSet g ∧ i₁ < i₂ := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ha, hb, h⟩
    · exact ⟨b, a, hb, ha, h⟩
  rw [mem_rDescentSet_iff, isRDescentAt_iff] at hi₁ hi₂
  obtain ⟨hi₁_lt, hτi₁⟩ := hi₁
  obtain ⟨hi₂_lt, hτi₂⟩ := hi₂
  let i₁' : Fin (g + 2) := ⟨(i₁ : ℕ) + 1, hi₁_lt⟩
  let i₂' : Fin (g + 2) := ⟨(i₂ : ℕ) + 1, hi₂_lt⟩
  have hτi₁_le : (τ i₁ : ℕ) ≤ g + 1 := Nat.le_of_lt_succ (τ i₁).isLt
  have hτi₂_le : (τ i₂ : ℕ) ≤ g + 1 := Nat.le_of_lt_succ (τ i₂).isLt
  have hτi₁'_le : (τ i₁' : ℕ) ≤ 1 := by dsimp only [i₁']; omega
  have hτi₂'_le : (τ i₂' : ℕ) ≤ 1 := by dsimp only [i₂']; omega
  have hτi₁_ge : g ≤ (τ i₁ : ℕ) := by omega
  have hτi₂_ge : g ≤ (τ i₂ : ℕ) := by omega
  have hi₁_i₁' : i₁ < i₁' := Fin.lt_def.mpr (by simp [i₁'])
  have hi₂_i₂' : i₂ < i₂' := Fin.lt_def.mpr (by simp [i₂'])
  have hi₁'_ne_i₂ : i₁' ≠ i₂ := fun heq ↦ by
    have hval : (τ i₁' : ℕ) = (τ i₂ : ℕ) := congrArg (fun x ↦ (τ x : ℕ)) heq; omega
  have hi₁'_i₂ : i₁' < i₂ := lt_of_le_of_ne
    (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi₁₂))) hi₁'_ne_i₂
  have hdes_sub : ({i₁, i₂} : Finset (Fin (g + 2))) ⊆ τ.rDescentSet g := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact (mem_rDescentSet_iff τ g _).mpr ⟨hi₁_lt, hτi₁⟩
    · rw [Finset.mem_singleton.mp hx2]; exact (mem_rDescentSet_iff τ g _).mpr ⟨hi₂_lt, hτi₂⟩
  have hsum_des : 4 ≤ ∑ i ∈ τ.rDescentSet g, ((i : ℕ) + 1) := by
    have hpair_sum : 4 ≤ ∑ i ∈ ({i₁, i₂} : Finset (Fin (g + 2))), ((i : ℕ) + 1) := by
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr hi₁₂.ne), Finset.sum_singleton]
      have h12 : (i₁ : ℕ) + 1 < (i₂ : ℕ) := Fin.lt_def.mp hi₁'_i₂
      omega
    exact hpair_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hdes_sub fun _ _ _ ↦ Nat.zero_le _)
  let S : Finset (Fin (g + 2)) := (((Finset.univ.erase i₁).erase i₁').erase i₂).erase i₂'
  have hi₁_S : i₁ ∉ S := by simp [S]
  have hi₂_S : i₂ ∉ S := by simp [S]
  have hi₂'_S : i₂' ∉ S := by simp [S]
  have hS_card : S.card = g - 2 := by
    have h1 : i₁' ∈ (Finset.univ : Finset (Fin (g + 2))).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁_i₁'.ne', Finset.mem_univ _⟩
    have h2 : i₂ ∈ ((Finset.univ : Finset (Fin (g + 2))).erase i₁).erase i₁' :=
      Finset.mem_erase.mpr ⟨hi₁'_i₂.ne', Finset.mem_erase.mpr ⟨hi₁₂.ne', Finset.mem_univ _⟩⟩
    have h3 : i₂' ∈ (((Finset.univ : Finset (Fin (g + 2))).erase i₁).erase i₁').erase i₂ :=
      Finset.mem_erase.mpr ⟨hi₂_i₂'.ne', Finset.mem_erase.mpr ⟨(hi₁'_i₂.trans hi₂_i₂').ne',
        Finset.mem_erase.mpr ⟨(hi₁₂.trans hi₂_i₂').ne', Finset.mem_univ _⟩⟩⟩
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    omega
  have hS_bounds : ∀ k ∈ S, 2 ≤ (τ k : ℕ) ∧ (τ k : ℕ) ≤ g - 1 := by
    intro k hk
    have hki₂' : k ≠ i₂' := (Finset.mem_erase.mp hk).1
    have hk' := (Finset.mem_erase.mp hk).2
    have hki₂ : k ≠ i₂ := (Finset.mem_erase.mp hk').1
    have hk'' := (Finset.mem_erase.mp hk').2
    have hki₁' : k ≠ i₁' := (Finset.mem_erase.mp hk'').1
    have hki₁ : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk'').2).1
    have hne1 : (τ k : ℕ) ≠ (τ i₁ : ℕ) := fun heq ↦ hki₁ (τ.injective (Fin.ext heq))
    have hne2 : (τ k : ℕ) ≠ (τ i₂ : ℕ) := fun heq ↦ hki₂ (τ.injective (Fin.ext heq))
    have hne12 : (τ i₁ : ℕ) ≠ (τ i₂ : ℕ) := fun heq ↦ hi₁₂.ne (τ.injective (Fin.ext heq))
    have hne1' : (τ k : ℕ) ≠ (τ i₁' : ℕ) := fun heq ↦ hki₁' (τ.injective (Fin.ext heq))
    have hne2' : (τ k : ℕ) ≠ (τ i₂' : ℕ) := fun heq ↦ hki₂' (τ.injective (Fin.ext heq))
    have hne12' : (τ i₁' : ℕ) ≠ (τ i₂' : ℕ) :=
      fun heq ↦ (hi₁'_i₂.trans hi₂_i₂').ne (τ.injective (Fin.ext heq))
    have htk : (τ k : ℕ) < g + 2 := (τ k).isLt
    omega
  let f₁ : Fin (g + 2) → Fin (g + 2) × Fin (g + 2) := fun k ↦ if k < i₁ then (k, i₁') else (i₁, k)
  let f₂ : Fin (g + 2) → Fin (g + 2) × Fin (g + 2) := fun k ↦ if k < i₂ then (k, i₂') else (i₂, k)
  have hf₁_sub : S.image f₁ ⊆ τ.rInversions g := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    exact rInv_pair_of_bounds hg τ hi₁_i₁' hτi₁_ge hτi₁'_le (fun h ↦ hi₁_S (h ▸ hk))
      (hS_bounds k hk).1 (hS_bounds k hk).2
  have hf₂_sub : S.image f₂ ⊆ τ.rInversions g := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    exact rInv_pair_of_bounds hg τ hi₂_i₂' hτi₂_ge hτi₂'_le (fun h ↦ hi₂_S (h ▸ hk))
      (hS_bounds k hk).1 (hS_bounds k hk).2
  have hdisj : Disjoint (S.image f₁) (S.image f₂) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, heq⟩
    by_cases h1 : k₁ < i₁ <;> by_cases h2 : k₂ < i₂ <;>
      simp only [f₁, f₂, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · exact (hi₁'_i₂.trans hi₂_i₂').ne heq.2.symm
    · exact hi₂_S (heq.1 ▸ hk₁)
    · exact hi₁_S (heq.1.symm ▸ hk₂)
    · exact hi₁₂.ne heq.1.symm
  let e : Fin (g + 2) × Fin (g + 2) := if (τ i₁ : ℕ) = g then (i₁, i₂') else (i₁, i₂)
  have he_mem : e ∈ τ.rInversions g := by
    rw [mem_rInversions_iff]
    by_cases h1g : (τ i₁ : ℕ) = g
    · simp only [e, h1g, ↓reduceIte]
      have hsum1 : (τ i₁' : ℕ) + g ≤ (τ i₁ : ℕ) := hτi₁
      have hne12' : (τ i₂' : ℕ) ≠ (τ i₁' : ℕ) :=
        fun heq ↦ (hi₁'_i₂.trans hi₂_i₂').ne' (τ.injective (Fin.ext heq))
      exact ⟨hi₁_i₁'.trans (hi₁'_i₂.trans hi₂_i₂'), Fin.lt_def.mpr (by omega), by omega⟩
    · simp only [e, h1g, ↓reduceIte]
      have hne12 : (τ i₂ : ℕ) ≠ (τ i₁ : ℕ) := fun heq ↦ hi₁₂.ne' (τ.injective (Fin.ext heq))
      exact ⟨hi₁₂, Fin.lt_def.mpr (by omega), by omega⟩
  have he_not : e ∉ S.image f₁ ∪ S.image f₂ := by
    have he1 : e.1 ∉ S := by by_cases h1g : (τ i₁ : ℕ) = g <;> simp [e, h1g, hi₁_S]
    have he2 : e.2 ∉ S := by by_cases h1g : (τ i₁ : ℕ) = g <;> simp [e, h1g, hi₂_S, hi₂'_S]
    intro hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · rcases Finset.mem_image.mp hm₁ with ⟨k, hk, hfk⟩
      rw [← hfk] at he1 he2
      by_cases h1 : k < i₁ <;> simp only [f₁, h1, ↓reduceIte] at he1 he2
      · exact he1 hk
      · exact he2 hk
    · rcases Finset.mem_image.mp hm₂ with ⟨k, hk, hfk⟩
      rw [← hfk] at he1 he2
      by_cases h2 : k < i₂ <;> simp only [f₂, h2, ↓reduceIte] at he1 he2
      · exact he1 hk
      · exact he2 hk
  have hsub_inv : insert e (S.image f₁ ∪ S.image f₂) ⊆ τ.rInversions g := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact he_mem
    · rcases Finset.mem_union.mp hp' with hp₁ | hp₂
      · exact hf₁_sub hp₁
      · exact hf₂_sub hp₂
  have hinv_ge : 2 * (g - 2) + 1 ≤ (τ.rInversions g).card := by
    have hcard_le := Finset.card_le_card hsub_inv
    rw [Finset.card_insert_of_notMem he_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (rInv_pair_injOn i₁ i₁' S hi₁_S),
      Finset.card_image_of_injOn (rInv_pair_injOn i₂ i₂' S hi₂_S), hS_card] at hcard_le
    omega
  rw [rMajorIndex_def]
  omega

/-- For `1 ≤ g` and `g + 3 ≤ h`, `(gGapLevelExcedanceCount g 1, gGapLevelDenert g h)` is not
`(g + 1 - 1)`-Euler--Mahonian. -/
theorem not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_one_of_ge {g h : ℕ}
    (hg : 1 ≤ g) (hh : g + 3 ≤ h) :
    ¬ IsREulerMahonian (g + 1 - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g 1, σ.gGapLevelDenert g h)) := by
  intro heq
  rw [isREulerMahonian_def, isStatEquidistributed_iff_card_filter] at heq
  rcases Nat.eq_or_lt_of_le hg with rfl | hg2
  · have h3 := heq 3 (2, 2)
    let σ : Perm (Fin 3) := ofWord [1, 2, 0] (by decide)
    have hσ_exc : σ.gGapLevelExcedanceCount 1 1 = 2 := by decide
    have hσ_den : σ.gGapLevelDenert 1 h = 2 := by
      rw [gGapLevelDenert_eq_card_inversionsSet_of_lt σ 1 (by omega : 3 < h),
        card_inversionsSet_eq_card_filter]
      decide
    have hpos : 0 < (Finset.univ.filter fun π : Perm (Fin 3) ↦
        (π.gGapLevelExcedanceCount 1 1, π.gGapLevelDenert 1 h) = (2, 2)).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Prod.ext hσ_exc hσ_den⟩⟩
    have hzero : (Finset.univ.filter fun τ : Perm (Fin 3) ↦
        (τ.rDescentCount (1 + 1 - 1), τ.rMajorIndex (1 + 1 - 1)) = (2, 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _ hτ
      have hdes : τ.descentCount = 2 := by
        simpa only [Nat.add_sub_cancel, rDescentCount_one] using (Prod.ext_iff.mp hτ).1
      have hmaj : τ.majorIndex = 2 := by
        simpa only [Nat.add_sub_cancel, rMajorIndex_one] using (Prod.ext_iff.mp hτ).2
      have hsub : τ.descentSet ⊆ {0, 1} := by
        intro i hi
        have hi_lt : (i : ℕ) + 1 < 3 := ((mem_descentSet_iff τ i).mp hi).1
        fin_cases i
        · simp
        · simp
        · exact absurd hi_lt (by decide)
      have hset : τ.descentSet = {0, 1} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [← descentCount_def, hdes]; decide)
      have hmaj3 : τ.majorIndex = 3 := by rw [majorIndex_def, hset]; decide
      omega
    omega
  · have hn := heq (g + 2) (2, 2 * g)
    have h1val : ((1 : Fin (g + 2)) : ℕ) = 1 := by simp
    let σ₀ : Perm (Fin (g + 1)) := insertMaxPerm 0 (1 : Perm (Fin g))
    let σ : Perm (Fin (g + 2)) := insertMaxPerm 1 σ₀
    have hσ0 : (σ 0 : ℕ) = g := by
      have hsa : (1 : Fin (g + 2)).succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt 1 0 (Fin.lt_def.mpr (by simp))
      dsimp only [σ]
      rw [← hsa, insertMaxPerm_apply_succAbove, Fin.val_castSucc]
      simp [σ₀]
    have hσ1 : (σ 1 : ℕ) = g + 1 := by
      dsimp only [σ]; rw [insertMaxPerm_apply_self, Fin.val_last]
    have hσ_succ (j : Fin g) : (σ j.succ.succ : ℕ) = (j : ℕ) := by
      have hsa1 : (1 : Fin (g + 2)).succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc 1 j.succ (Fin.le_def.mpr (by simp))
      have hsa0 : (0 : Fin (g + 1)).succAbove j = j.succ := rfl
      dsimp only [σ]
      rw [← hsa1, insertMaxPerm_apply_succAbove, Fin.val_castSucc]
      dsimp only [σ₀]
      rw [← hsa0, insertMaxPerm_apply_succAbove, Perm.one_apply, Fin.val_castSucc]
    have hσ_exc : σ.gGapLevelExcedanceSet g 1 = {0, 1} := by
      ext i
      rw [mem_gGapLevelExcedanceSet_iff, Finset.mem_insert, Finset.mem_singleton]
      refine Fin.cases ?_ (fun j₁ ↦ Fin.cases ?_ (fun j ↦ ?_) j₁) i
      · simp [hσ0]
      · have h01 : (0 : Fin (g + 1)).succ = 1 := rfl
        simp [h01, hσ1]; omega
      · have hne0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have hne1 : j.succ.succ ≠ 1 := fun h ↦ by have hv := congrArg Fin.val h; simp at hv
        simp only [hne0, hne1, or_self, iff_false, not_and]
        intro hle _
        rw [hσ_succ j, Fin.val_succ, Fin.val_succ] at hle
        omega
    have hσ_exc_card : σ.gGapLevelExcedanceCount g 1 = 2 := by
      rw [gGapLevelExcedanceCount_def, hσ_exc,
        Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv),
        Finset.card_singleton]
    have hσ_den : σ.gGapLevelDenert g h = 2 * g := by
      rw [gGapLevelDenert_eq_card_inversionsSet_of_lt σ g (by omega : g + 2 < h)]
      dsimp only [σ, σ₀]
      rw [card_inversionsSet_insertMaxPerm, card_inversionsSet_insertMaxPerm,
        card_inversionsSet_perm_one, zero_add, h1val, Fin.val_zero]
      omega
    have hpos : 0 < (Finset.univ.filter fun π : Perm (Fin (g + 2)) ↦
        (π.gGapLevelExcedanceCount g 1, π.gGapLevelDenert g h) = (2, 2 * g)).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Prod.ext hσ_exc_card hσ_den⟩⟩
    have hzero : (Finset.univ.filter fun τ : Perm (Fin (g + 2)) ↦
        (τ.rDescentCount (g + 1 - 1), τ.rMajorIndex (g + 1 - 1)) = (2, 2 * g)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _ hτ
      have hdes : τ.rDescentCount g = 2 := by
        simpa only [Nat.add_sub_cancel] using (Prod.ext_iff.mp hτ).1
      have hmaj : τ.rMajorIndex g = 2 * g := by
        simpa only [Nat.add_sub_cancel] using (Prod.ext_iff.mp hτ).2
      have hge := rMajorIndex_ge_of_rDescentCount_eq_two hg2 τ hdes
      omega
    omega

/-- Sharp repaired non-equidistribution theorem above the `g + l` level bound: for `1 ≤ g`,
`1 ≤ l`, `g + l < h`, and `¬ (l = 1 ∧ h = g + 2)`,
`(gGapLevelExcedanceCount g l, gGapLevelDenert g h)` is not `(g + l - 1)`-Euler--Mahonian. -/
theorem not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired {g l h : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : g + l < h) (hne : ¬ (l = 1 ∧ h = g + 2)) :
    ¬ IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · exact not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_one_of_ge hg (by omega)
  · exact not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_of_two_le hg hl2 (by omega)

/-- For `1 ≤ g`, `1 ≤ l`, and `1 ≤ h`, the pair
`(gGapLevelExcedanceCount g l, gGapLevelDenert g h)` is `(g + l - 1)`-Euler--Mahonian if and only
if `h ≤ g + l` or `l = 1 ∧ h = g + 2`. -/
theorem isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_iff {g l h : ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) (hh : 1 ≤ h) :
    IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) ↔
      h ≤ g + l ∨ (l = 1 ∧ h = g + 2) := by
  constructor
  · intro hEM
    by_contra hnot
    push Not at hnot
    exact not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired
      hg hl hnot.1 (fun ⟨hl1, hh2⟩ ↦ hnot.2 hl1 hh2) hEM
  · rintro (hhle | ⟨rfl, rfl⟩)
    · exact gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian hg hl hh hhle
    · exact erratum_remark_gapLevel_add_two_isREulerMahonian hg

/-- The pair `(excedanceCount, rLevelDenert 4)` is not Euler--Mahonian (failing already on
`Perm (Fin 3)`). -/
theorem not_isEulerMahonian_excedanceCount_rLevelDenert_four :
    ¬ IsEulerMahonian (fun _ σ ↦ (σ.excedanceCount, σ.rLevelDenert 4)) := by
  have h := not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_one_of_ge
    (g := 1) (h := 4) le_rfl (by omega)
  simpa only [Nat.add_sub_cancel, isREulerMahonian_one_iff, gGapLevelExcedanceCount_one_left,
    rLevelExcedanceCount_one, gGapLevelDenert_one_left] using h

end Sharpness

/-! ### Non-vacuity and joint-satisfiability witness -/

section Witnesses

/-- Concrete non-vacuity and joint-satisfiability witness on `Fin 4` and `Fin 5` at
`(g, l, h) = (2, 2, 3)` and the `l = 1, h = g + 2` boundary case, verifying the joint hypotheses
of `gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian`,
`erratum_remark_gapLevel_add_two_isREulerMahonian`,
`not_isREulerMahonian_gGapLevelExcedanceCount_gGapLevelDenert_repaired`, the auxiliary sets
`gGapLevelA` and `gGapLevelB`, and all regimes of `gGapLevelExcedanceCount_phiGapLevelDen`. -/
theorem gapLevelMain_witness :
    let σ : Perm (Fin 4) := ofWord [0, 3, 1, 2] (by decide)
    let σ' : Perm (Fin 4) := ofWord [2, 3, 0, 1] (by decide)
    let σ'' : Perm (Fin 4) := ofWord [2, 0, 3, 1] (by decide)
    let w2 := phiGapLevelDen 2 3 4 σ 2
    let w3 := phiGapLevelDen 2 3 4 σ 3
    let w4 := phiGapLevelDen 2 3 4 σ 4
    1 ≤ 2 ∧ 1 ≤ 2 ∧ 1 ≤ 3 ∧ 3 ≤ 2 + 2 ∧
      IsREulerMahonian (2 + 2 - 1)
        (fun _ π ↦ (π.gGapLevelExcedanceCount 2 2, π.gGapLevelDenert 2 3)) ∧
      IsREulerMahonian (2 + 1 - 1)
        (fun _ π ↦ (π.gGapLevelExcedanceCount 2 1, π.gGapLevelDenert 2 4)) ∧
      (1 ≤ 2 ∧ 1 ≤ 2 ∧ 2 + 2 < 5 ∧ ¬ (2 = 1 ∧ 5 = 2 + 2)) ∧
      σ.gGapLevelExcedanceCount 2 2 = 1 ∧
      σ.gGapLevelDenert 2 3 = 3 ∧
      σ''.gGapLevelExcedanceLetterPos 2 3 ≠ σ''.gGapLevelExcedanceLetterPos 2 4 ∧
      σ''.gGapLevelDenert 2 4 = 3 ∧
      σ''.gGapLevelDenert 2 3 = 3 ∧
      gGapLevelA σ 2 3 2 = ∅ ∧
      gGapLevelB σ 2 3 2 = {0} ∧
      gGapLevelA σ' 2 3 2 = {0} ∧
      w2.gGapLevelExcedanceCount 2 2 = 1 ∧
      w3.gGapLevelExcedanceCount 2 2 = 1 ∧
      w4.gGapLevelExcedanceCount 2 2 = 2 ∧
      w2.gGapLevelDenert 2 3 = 5 ∧
      w3.gGapLevelDenert 2 3 = 6 ∧
      w4.gGapLevelDenert 2 3 = 7 := by
  intro σ σ' σ'' w2 w3 w4
  have hExc : σ.gGapLevelExcedanceCount 2 2 = 1 := by decide
  have hDen : σ.gGapLevelDenert 2 3 = 3 := by
    simp only [gGapLevelDenert_def, Finset.inversions_eq_filter]; decide
  have hPne : σ''.gGapLevelExcedanceLetterPos 2 3 ≠ σ''.gGapLevelExcedanceLetterPos 2 4 := by
    decide
  have hDen''4 : σ''.gGapLevelDenert 2 4 = 3 := by
    simp only [gGapLevelDenert_def, Finset.inversions_eq_filter]; decide
  have hDen''3 : σ''.gGapLevelDenert 2 3 = 3 := by
    rw [← gGapLevelDenert_add_two_eq_add_one σ'', hDen''4]
  have hA : gGapLevelA σ 2 3 2 = ∅ := by decide
  have hB : gGapLevelB σ 2 3 2 = {0} := by decide
  have hA' : gGapLevelA σ' 2 3 2 = {0} := by decide
  have hstepExc (c : Fin 5) := gGapLevelExcedanceCount_phiGapLevelDen (g := 2) (l := 2) (h := 3)
    (m := 4) (by omega) (by omega) (by omega) (by omega) σ c
  have hstepDen (c : Fin 5) := gGapLevelDenert_phiGapLevelDen (g := 2) (h := 3) (m := 4)
    (by omega) (by omega) σ c
  refine ⟨by omega, by omega, by omega, by omega,
    gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian (g := 2) (l := 2) (h := 3)
      (by omega) (by omega) (by omega) (by omega),
    erratum_remark_gapLevel_add_two_isREulerMahonian (g := 2) (by omega),
    ⟨by omega, by omega, by omega, by omega⟩,
    hExc, hDen, hPne, hDen''4, hDen''3, hA, hB, hA', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [w2]; rw [hstepExc 2, hExc]; decide
  · dsimp only [w3]; rw [hstepExc 3, hExc]; decide
  · dsimp only [w4]; rw [hstepExc 4, hExc]; decide
  · dsimp only [w2]; rw [hstepDen 2, hDen]; decide
  · dsimp only [w3]; rw [hstepDen 3, hDen]; decide
  · dsimp only [w4]; rw [hstepDen 4, hDen]; decide

end Witnesses

end Papers.arxiv_2508_12717
