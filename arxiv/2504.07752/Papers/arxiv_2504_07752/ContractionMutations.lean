module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.MutationTypes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Contraction $f$-Polynomial Differences Across a Single Mutation

Formalization of the contraction face-polynomial difference across a single mutation
(`lem:g-contraction` helper) from Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard
Lean axioms.

## Main declarations

- `fPoly_contractConfig_sub_of_isMutationOfType`: expresses
  $f_{W / w_i}(x, y) - f_{V / v_i}(x, y)$ across a single mutation $V \to W$ of rank $r + 1$ as
  $0$ for $i \notin R$, the type-$(j - 1, k)$ mutation polynomial when $i \in R$ and $Y_i = -1$,
  and the type-$(j, k)$ mutation polynomial when $i \in R$ and $Y_i = 1$.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 3.2 (`lem:g-contraction`, L684–697): `fPoly_contractConfig_sub_of_isMutationOfType`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### Contraction Differences Across Single Mutations -/

section ContractionMutations

private lemma X_mul_fPoly_contractConfig {n r : ℕ} {V : Fin (n + 1) → Fin (r + 1) → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (i : Fin (n + 1)) :
    MvPolynomial.X 0 * fPoly (contractConfig V i) =
      ∑ F ∈ (dissectionFinset V).filter (fun F ↦ F i = 0),
        MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F := by
  classical
  rw [fPoly_def, Finset.mul_sum]
  refine Finset.sum_bij (fun F' _ ↦ Fin.insertNth i 0 F') (fun F' hF' ↦ ?_)
    (fun F₁ _ F₂ _ heq ↦ ?_) (fun F hF ↦ ?_) (fun F' _ ↦ ?_)
  · have hmem : Fin.insertNth i 0 F' ∈ dissectionPatterns V :=
      (dissectionPatterns_contractConfig hrn hV i F').mp ((mem_dissectionFinset_iff _ _).mp hF')
    exact Finset.mem_filter.mpr ⟨(mem_dissectionFinset_iff V _).mpr hmem, by simp⟩
  · ext m
    have := congrFun heq (i.succAbove m)
    simpa using this
  · obtain ⟨hFV, hFi0⟩ := Finset.mem_filter.mp hF
    have hFins : Fin.insertNth (α := fun _ ↦ SignType) i 0 (F ∘ i.succAbove) = F := by
      rw [← hFi0]; exact insertNth_self_comp_succAbove i F
    have hF'mem : F ∘ i.succAbove ∈ dissectionPatterns (contractConfig V i) :=
      (dissectionPatterns_contractConfig hrn hV i _).mpr
        (hFins.symm ▸ (mem_dissectionFinset_iff V F).mp hFV)
    exact ⟨F ∘ i.succAbove, (mem_dissectionFinset_iff _ _).mpr hF'mem, hFins⟩
  · have hz := zeroCount_insertNth i 0 F'
    have hn := negCount_insertNth i 0 F'
    have h0 : ((0 : SignType) = -1) ↔ False := by decide
    simp only [↓reduceIte, h0, zero_add] at hz hn
    rw [hz, hn, add_comm 1 (zeroCount F'), pow_succ']
    ring

private lemma X_mul_sum_simplicialCellFaces_filter_zero {n : ℕ}
    (R : Finset (Fin (n + 1))) (Z : Fin (n + 1) → SignType) (i : Fin (n + 1)) (hi : i ∈ R) :
    ∑ F ∈ (simplicialCellFaces R Z).filter (fun F ↦ F i = 0),
        MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F =
      MvPolynomial.X 0 *
        simplicialCellPoly (Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R)
          (Z ∘ i.succAbove) := by
  classical
  let R' : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R
  let Z' : Fin n → SignType := Z ∘ i.succAbove
  rw [simplicialCellPoly_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun F' _ ↦ Fin.insertNth i 0 F') (fun F' hF' ↦ ?_)
    (fun F₁ _ F₂ _ heq ↦ ?_) (fun F hF ↦ ?_) (fun F' _ ↦ ?_)
  · rw [mem_simplicialCellFaces_iff, simplicialCellPred_def] at hF'
    refine Finset.mem_filter.mpr ⟨(mem_simplicialCellFaces_iff _ _ _).mpr
      ((simplicialCellPred_def _ _ _).mpr ⟨fun m hmR ↦ ?_, ?_, fun m hmR ↦ ?_⟩), by simp⟩
    · rcases eq_or_ne m i with rfl | hne
      · right; simp
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
        have haR' : a ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmR⟩
        simpa [Z'] using hF'.1 a haR'
    · obtain ⟨a, haR', ha_ne⟩ := hF'.2.1
      exact ⟨i.succAbove a, (Finset.mem_filter.mp haR').2, by simpa using ha_ne⟩
    · have hne : m ≠ i := fun h ↦ hmR (h ▸ hi)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
      have haR' : a ∉ R' := fun h ↦ hmR (Finset.mem_filter.mp h).2
      simpa [Z'] using hF'.2.2 a haR'
  · ext m
    have := congrFun heq (i.succAbove m)
    simpa using this
  · obtain ⟨hcell, hFi0⟩ := Finset.mem_filter.mp hF
    rw [mem_simplicialCellFaces_iff, simplicialCellPred_def] at hcell
    have hFins : Fin.insertNth (α := fun _ ↦ SignType) i 0 (F ∘ i.succAbove) = F := by
      rw [← hFi0]; exact insertNth_self_comp_succAbove i F
    refine ⟨F ∘ i.succAbove, (mem_simplicialCellFaces_iff _ _ _).mpr
      ((simplicialCellPred_def _ _ _).mpr ⟨fun a haR' ↦ ?_, ?_, fun a haR' ↦ ?_⟩), hFins⟩
    · exact hcell.1 _ (Finset.mem_filter.mp haR').2
    · obtain ⟨m, hmR, hm_ne⟩ := hcell.2.1
      have hne : m ≠ i := fun h ↦ hm_ne (h ▸ hFi0)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmR⟩, hm_ne⟩
    · have haR : i.succAbove a ∉ R := fun h ↦ haR' (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      exact hcell.2.2 _ haR
  · have hz := zeroCount_insertNth i 0 F'
    have hn := negCount_insertNth i 0 F'
    have h0 : ((0 : SignType) = -1) ↔ False := by decide
    simp only [↓reduceIte, h0, zero_add] at hz hn
    rw [hz, hn, add_comm 1 (zeroCount F'), pow_succ']
    ring

/-- Contraction difference formula across a single mutation `IsSingleMutation V W R hR`
(`1 ≤ r ≤ n`, ambient `Fin (n + 1) → Fin (r + 1) → ℝ`, helper for `lem:g-contraction`):
- if `i ∉ R`, `fPoly (contractConfig W i) = fPoly (contractConfig V i)`;
- if `i ∈ R` and `Y i = -1`, `fPoly (contractConfig W i) - fPoly (contractConfig V i)` equals the
  `eq:f-g-mutation` polynomial at `(r, n, j - 1, k)`;
- if `i ∈ R` and `Y i = 1`, `fPoly (contractConfig W i) - fPoly (contractConfig V i)` equals the
  `eq:f-g-mutation` polynomial at `(r, n, j, k)`. -/
theorem fPoly_contractConfig_sub_of_isMutationOfType {n r j k : ℕ}
    {V W : Fin (n + 1) → Fin (r + 1) → ℝ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {R : Finset (Fin (n + 1))} {hR : R.card = r + 1} {Y : Fin (n + 1) → SignType}
    (hsm : IsSingleMutation V W R hR) (hY : IsMutationCell V W R Y)
    (hj : j = (R.filter fun m ↦ Y m = -1).card)
    (hk : k = (Rᶜ.filter fun m ↦ Y m = -1).card)
    (i : Fin (n + 1)) :
    (i ∉ R → fPoly (contractConfig W i) = fPoly (contractConfig V i)) ∧
    (i ∈ R → Y i = -1 →
      fPoly (contractConfig W i) - fPoly (contractConfig V i) =
        (MvPolynomial.X 1 ^ k - MvPolynomial.X 1 ^ (n - r - k)) *
          ((MvPolynomial.X 0 + 1) ^ (r - (j - 1)) *
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (j - 1) -
           (MvPolynomial.X 0 + 1) ^ (j - 1) *
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r - (j - 1)))) ∧
    (i ∈ R → Y i = 1 →
      fPoly (contractConfig W i) - fPoly (contractConfig V i) =
        (MvPolynomial.X 1 ^ k - MvPolynomial.X 1 ^ (n - r - k)) *
          ((MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j -
           (MvPolynomial.X 0 + 1) ^ j * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r - j))) := by
  classical
  have hsm' := (isSingleMutation_def _ _ _ _).mp hsm
  have hY' := (isMutationCell_def _ _ _ _).mp hY
  have hYsym' := (isMutationCell_def _ _ _ _).mp hY.symm_flip
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hmul_sub : MvPolynomial.X 0 * (fPoly (contractConfig W i) - fPoly (contractConfig V i)) =
      (∑ F ∈ (dissectionFinset W \ dissectionFinset V).filter (fun F ↦ F i = 0),
        MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F) -
      (∑ F ∈ (dissectionFinset V \ dissectionFinset W).filter (fun F ↦ F i = 0),
        MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F) := by
    rw [mul_sub, X_mul_fPoly_contractConfig hrn hsm'.2.1 i,
      X_mul_fPoly_contractConfig hrn hsm'.1 i, sum_sub_sum_eq_sdiff]
    have hs1 : (dissectionFinset W).filter (fun F ↦ F i = 0) \
        (dissectionFinset V).filter (fun F ↦ F i = 0) =
        (dissectionFinset W \ dissectionFinset V).filter (fun F ↦ F i = 0) := by
      ext F; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hs2 : (dissectionFinset V).filter (fun F ↦ F i = 0) \
        (dissectionFinset W).filter (fun F ↦ F i = 0) =
        (dissectionFinset V \ dissectionFinset W).filter (fun F ↦ F i = 0) := by
      ext F; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [hs1, hs2]
  rcases eq_or_lt_of_le hrn with hreq | hr_lt
  · subst hreq
    have hdisW := mem_dissectionPatterns_of_card_eq hsm'.2.1
    have hdisV := mem_dissectionPatterns_of_card_eq hsm'.1
    have h_eq : dissectionFinset W = dissectionFinset V := by
      ext F; simp [mem_dissectionFinset_iff, hdisW F, hdisV F]
    have hzero : fPoly (contractConfig W i) - fPoly (contractConfig V i) = 0 := by
      apply mul_left_cancel₀ hX0
      simp [hmul_sub, h_eq]
    have hk0 : k = 0 := by
      have hle : k ≤ (r + 1) - (r + 1) := by
        rw [hk]
        have := Finset.card_filter_le Rᶜ (fun m ↦ Y m = -1)
        rwa [Finset.card_compl, Fintype.card_fin, hR] at this
      omega
    refine ⟨fun _ ↦ sub_eq_zero.mp hzero, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
      · rw [hzero, hk0]; simp
  · have hW_diff : dissectionFinset W \ dissectionFinset V =
        simplicialCellFaces R Y ∪ simplicialCellFaces R (-Y) := by
      ext F
      simp only [Finset.mem_sdiff, mem_dissectionFinset_iff, Finset.mem_union,
        mem_simplicialCellFaces_iff]
      rw [(isMutationCell_mem_diff_iff (Nat.succ_pos r) (Nat.succ_le_succ hrn) hsm hY F).1]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_lt_succ hr_lt, h⟩⟩
    have hV_diff : dissectionFinset V \ dissectionFinset W =
        simplicialCellFaces R (flipOn R Y) ∪ simplicialCellFaces R (-flipOn R Y) := by
      ext F
      simp only [Finset.mem_sdiff, mem_dissectionFinset_iff, Finset.mem_union,
        mem_simplicialCellFaces_iff]
      rw [(isMutationCell_mem_diff_iff (Nat.succ_pos r) (Nat.succ_le_succ hrn) hsm hY F).2]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.succ_lt_succ hr_lt, h⟩⟩
    have hdisjW : Disjoint ((simplicialCellFaces R Y).filter fun F ↦ F i = 0)
        ((simplicialCellFaces R (-Y)).filter fun F ↦ F i = 0) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
          (disjoint_simplicialCellFaces_neg R hY'.1))
    have hdisjV : Disjoint ((simplicialCellFaces R (flipOn R Y)).filter fun F ↦ F i = 0)
        ((simplicialCellFaces R (-flipOn R Y)).filter fun F ↦ F i = 0) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
          (disjoint_simplicialCellFaces_neg R hYsym'.1))
    rw [hW_diff, hV_diff, Finset.filter_union, Finset.filter_union,
      Finset.sum_union hdisjW, Finset.sum_union hdisjV] at hmul_sub
    have hnotMem : i ∉ R → fPoly (contractConfig W i) = fPoly (contractConfig V i) := fun hiR ↦ by
      have hemp : ∀ Z : Fin (n + 1) → SignType, (∀ m, Z m ≠ 0) →
          (simplicialCellFaces R Z).filter (fun F ↦ F i = 0) = ∅ := fun Z hZ0 ↦ by
        rw [Finset.filter_eq_empty_iff]
        intro F hF hFi0
        rw [mem_simplicialCellFaces_iff, simplicialCellPred_def] at hF
        exact hZ0 i ((hF.2.2 i hiR).symm.trans hFi0)
      rw [hemp Y hY'.1, hemp (-Y) (fun m h ↦ hY'.1 m (by simpa using congrArg (-·) h)),
        hemp (flipOn R Y) hYsym'.1,
        hemp (-flipOn R Y) (fun m h ↦ hYsym'.1 m (by simpa using congrArg (-·) h))] at hmul_sub
      simp only [Finset.sum_empty, add_zero, sub_self] at hmul_sub
      exact sub_eq_zero.mp (mul_left_cancel₀ hX0 (by simpa using hmul_sub))
    have hMem : ∀ (hiR : i ∈ R),
        let R' : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R
        let Y' : Fin n → SignType := Y ∘ i.succAbove
        let j' : ℕ := (R'.filter fun a ↦ Y' a = -1).card
        R'.card = r ∧ (∀ a : Fin n, Y' a ≠ 0) ∧
          k = (R'ᶜ.filter fun a ↦ Y' a = -1).card ∧
          fPoly (contractConfig W i) - fPoly (contractConfig V i) =
            (MvPolynomial.X 1 ^ k - MvPolynomial.X 1 ^ (n - r - k)) *
              ((MvPolynomial.X 0 + 1) ^ (r - j') * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j' -
               (MvPolynomial.X 0 + 1) ^ j' * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r - j')) := by
      intro hiR R' Y' j'
      have hR'_map : R'.map i.succAboveEmb = R.erase i := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_succAboveEmb, Finset.mem_erase, R']
        constructor
        · rintro ⟨a, haR, rfl⟩; exact ⟨Fin.succAbove_ne i a, haR⟩
        · rintro ⟨hne, hmR⟩
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨a, hmR, rfl⟩
      have hR'_card : R'.card = r := by
        have h1 := Finset.card_map (i.succAboveEmb) (s := R')
        rw [hR'_map, Finset.card_erase_of_mem hiR, hR] at h1
        omega
      have hY'0 : ∀ a : Fin n, Y' a ≠ 0 := fun a ↦ hY'.1 (i.succAbove a)
      have hk' : k = (R'ᶜ.filter fun a ↦ Y' a = -1).card := by
        rw [hk]; symm
        refine Finset.card_bij (fun a _ ↦ i.succAbove a) (fun a ha ↦ ?_)
          (fun a₁ _ a₂ _ heq ↦ Fin.succAbove_right_injective heq) (fun m hm ↦ ?_)
        · obtain ⟨haR', haY⟩ := Finset.mem_filter.mp ha
          have haR : i.succAbove a ∉ R := fun h ↦
            (Finset.mem_compl.mp haR') (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr haR, haY⟩
        · obtain ⟨hmR, hmY⟩ := Finset.mem_filter.mp hm
          have hne : m ≠ i := fun h ↦ (Finset.mem_compl.mp hmR) (h ▸ hiR)
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun h ↦
            (Finset.mem_compl.mp hmR) (Finset.mem_filter.mp h).2, hmY⟩, rfl⟩
      have hk'_le : k ≤ n - r := by
        have := Finset.card_filter_le R'ᶜ (fun a ↦ Y' a = -1)
        rw [Finset.card_compl, Fintype.card_fin, hR'_card, ← hk'] at this; exact this
      have hj'_le : j' ≤ r := by
        rw [← hR'_card]; exact Finset.card_filter_le _ _
      have hj'_neg : r - j' = (R'.filter fun a ↦ (-Y') a = -1).card := by
        have := card_filter_neg_add_card_filter_neg_self R' hY'0
        rw [hR'_card] at this; omega
      have hk'_neg : n - r - k = (R'ᶜ.filter fun a ↦ (-Y') a = -1).card := by
        have := card_filter_neg_add_card_filter_neg_self R'ᶜ hY'0
        have hRc : R'ᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hR'_card]
        rw [hRc, ← hk'] at this; omega
      have hj'_flip : r - j' = (R'.filter fun a ↦ flipOn R' Y' a = -1).card := by
        rw [hj'_neg]; congr 1; ext a
        simp only [Finset.mem_filter, flipOn_apply, and_congr_right_iff]
        intro ha; simp [ha]
      have hk'_flip : k = (R'ᶜ.filter fun a ↦ flipOn R' Y' a = -1).card := by
        rw [hk']; congr 1; ext a
        simp only [Finset.mem_filter, Finset.mem_compl, flipOn_apply, and_congr_right_iff]
        intro ha; simp [ha]
      have hflip'0 : ∀ a : Fin n, flipOn R' Y' a ≠ 0 := fun a ↦ by
        by_cases ha : a ∈ R' <;> simp [ha, hY'0 a]
      have hj'_neg_flip : j' = (R'.filter fun a ↦ (-flipOn R' Y') a = -1).card := by
        have := card_filter_neg_add_card_filter_neg_self R' hflip'0
        rw [hR'_card, ← hj'_flip] at this; omega
      have hk'_neg_flip : n - r - k = (R'ᶜ.filter fun a ↦ (-flipOn R' Y') a = -1).card := by
        have := card_filter_neg_add_card_filter_neg_self R'ᶜ hflip'0
        have hRc : R'ᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hR'_card]
        rw [hRc, ← hk'_flip] at this; omega
      have hcomp_neg : (-Y) ∘ i.succAbove = -Y' := by ext a; simp [Y']
      have hcomp_flip : (flipOn R Y) ∘ i.succAbove = flipOn R' Y' := by
        ext a
        simp only [Function.comp_apply, flipOn_apply, Finset.mem_filter, Finset.mem_univ,
          true_and, R', Y']
      have hcomp_neg_flip : (-flipOn R Y) ∘ i.succAbove = -flipOn R' Y' := by
        ext a
        simp only [Function.comp_apply, Pi.neg_apply, flipOn_apply, Finset.mem_filter,
          Finset.mem_univ, true_and, R', Y']
      rw [X_mul_sum_simplicialCellFaces_filter_zero R Y i hiR,
        X_mul_sum_simplicialCellFaces_filter_zero R (-Y) i hiR,
        X_mul_sum_simplicialCellFaces_filter_zero R (flipOn R Y) i hiR,
        X_mul_sum_simplicialCellFaces_filter_zero R (-flipOn R Y) i hiR,
        hcomp_neg, hcomp_flip, hcomp_neg_flip] at hmul_sub
      have hpoly_1 := simplicialCellPoly_eq hR'_card hY'0 rfl hk'
      have hpoly_2 := simplicialCellPoly_eq hR'_card
        (fun a h ↦ hY'0 a (by simpa using congrArg (-·) h)) hj'_neg hk'_neg
      have hpoly_3 := simplicialCellPoly_eq hR'_card hflip'0 hj'_flip hk'_flip
      have hpoly_4 := simplicialCellPoly_eq hR'_card
        (fun a h ↦ hflip'0 a (by simpa using congrArg (-·) h)) hj'_neg_flip hk'_neg_flip
      have hsub1 : r - (r - j') = j' := by omega
      rw [hsub1] at hpoly_2 hpoly_3
      have hfactor :
          MvPolynomial.X 0 * simplicialCellPoly R' Y' +
              MvPolynomial.X 0 * simplicialCellPoly R' (-Y') -
            (MvPolynomial.X 0 * simplicialCellPoly R' (flipOn R' Y') +
              MvPolynomial.X 0 * simplicialCellPoly R' (-flipOn R' Y')) =
          MvPolynomial.X 0 * ((MvPolynomial.X 1 ^ k - MvPolynomial.X 1 ^ (n - r - k)) *
            ((MvPolynomial.X 0 + 1) ^ (r - j') * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j' -
             (MvPolynomial.X 0 + 1) ^ j' * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r - j'))) := by
        rw [hpoly_1, hpoly_2, hpoly_3, hpoly_4]; ring
      rw [hfactor] at hmul_sub
      exact ⟨hR'_card, hY'0, hk', mul_left_cancel₀ hX0 hmul_sub⟩
    refine ⟨hnotMem, fun hiR hYi ↦ ?_, fun hiR hYi ↦ ?_⟩
    · obtain ⟨_, _, _, hres⟩ := hMem hiR
      have hj_eq : (Finset.univ.filter fun a : Fin n ↦
          i.succAbove a ∈ R ∧ Y (i.succAbove a) = -1).card = j - 1 := by
        have hj_map : ((Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R).filter
            fun a ↦ (Y ∘ i.succAbove) a = -1).map i.succAboveEmb =
            (R.filter fun m ↦ Y m = -1).erase i := by
          ext m
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.coe_succAboveEmb, Function.comp_apply, Finset.mem_erase]
          constructor
          · rintro ⟨a, ⟨haR, haY⟩, rfl⟩; exact ⟨Fin.succAbove_ne i a, haR, haY⟩
          · rintro ⟨hne, hmR, hmY⟩
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨a, ⟨hmR, hmY⟩, rfl⟩
        have h1 := Finset.card_map (i.succAboveEmb)
          (s := (Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R).filter
            fun a ↦ (Y ∘ i.succAbove) a = -1)
        have hi_mem : i ∈ R.filter fun m ↦ Y m = -1 := Finset.mem_filter.mpr ⟨hiR, hYi⟩
        rw [hj_map, Finset.card_erase_of_mem hi_mem, ← hj] at h1
        simpa [Finset.filter_filter] using h1.symm
      simpa [hj_eq, Finset.filter_filter] using hres
    · obtain ⟨_, _, _, hres⟩ := hMem hiR
      have hj_eq : (Finset.univ.filter fun a : Fin n ↦
          i.succAbove a ∈ R ∧ Y (i.succAbove a) = -1).card = j := by
        have hj_map : ((Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R).filter
            fun a ↦ (Y ∘ i.succAbove) a = -1).map i.succAboveEmb =
            R.filter fun m ↦ Y m = -1 := by
          ext m
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.coe_succAboveEmb, Function.comp_apply]
          constructor
          · rintro ⟨a, ⟨haR, haY⟩, rfl⟩; exact ⟨haR, haY⟩
          · rintro ⟨hmR, hmY⟩
            have hne : m ≠ i := fun h ↦ by subst h; rw [hYi] at hmY; revert hmY; decide
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨a, ⟨hmR, hmY⟩, rfl⟩
        have h1 := Finset.card_map (i.succAboveEmb)
          (s := (Finset.univ.filter fun a : Fin n ↦ i.succAbove a ∈ R).filter
            fun a ↦ (Y ∘ i.succAbove) a = -1)
        rw [hj_map, ← hj] at h1
        simpa [Finset.filter_filter] using h1.symm
      simpa [hj_eq, Finset.filter_filter] using hres

end ContractionMutations

end Papers.arxiv_2504_07752
end
