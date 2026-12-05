module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.Gamma
public import Papers.arxiv_2501_12083.GammaDenSteps
public import Papers.arxiv_2501_12083.Step1Counting

/-!
# Denert Increment Formula for $\gamma_{n,g,\ell}$ (`arxiv-2501.12083`)

This module proves the Denert-statistic increment identity (`gapLevelDen_gammaMap`, Lemma 3.6 /
Eq. `\label{gammare2}`) for the fourth bijection component $\gamma_{m+1,g,\ell}$ on
`InDomainZ g ℓ hg hℓ hn`, building on the Step 1--2 counting helpers in `GammaDenSteps` to
complete Eqs. `\label{gammare5}`--`\label{gammare10}` across `gammaStep2`, `gammaStep3`, and
`gammaAt`.

## Main declarations

* `wordInvCount_exc_gammaStep2`: Step 2 excedance word inversion increment
  (Eq. `\label{gammare5}`).
* `wordInvCount_exc_gammaStep3`: Step 3 excedance word inversion change (Eq. `\label{gammare8}`).
* `wordInvCount_exc_gammaAt`: Step 4 excedance word inversion change (Eq. `\label{gammare9}`).
* `gapLevelDen_gammaMap`: Lemma 3.6 Denert increment
  `(gammaMap ... π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val`
  (Eq. `\label{gammare2}`).

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L966--976: Denert increment of $\gamma_{n,g,\ell}$.
  - L1113--1184 (`\label{gammare5}`--`\label{gammare10}`): excedance-word inversion counts and
    final Denert assembly for `\label{gammare2}`.

## Formalization Notes

None for the definitions and theorems in this module (see `Step1Counting` for the level-bound
note on `\label{lemgamma2}`).
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

section GammaDenProof

variable {m : ℕ}

/-! ### Section 1: Excedance Word Inversion Counts Across Steps 2--4
(`gammare5`, `gammare8`, `gammare9`) -/

/-- **Equation `gammare5`**: Step 2 increments `(gGapLevelExcWord g ℓ).wordInvCount` by `v'`. -/
theorem wordInvCount_exc_gammaStep2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    ((gammaStep2 π g ℓ hg hn x hx).gGapLevelExcWord g ℓ).wordInvCount =
      (π.gGapLevelExcWord g ℓ).wordInvCount +
        ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
          (π x).val + 1 - g ≤ i.val ∧ i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ).card := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
  let θ := gammaStep2 π g ℓ hg hn x hx
  let I := gammaIList π g ℓ x
  let J := gammaJList π g ℓ x
  let y := (π x).val + 1 - g
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hθ_notJ : ∀ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, i ∉ J →
      θ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := fun i hiE hiJ ↦ by
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · have hi_lt : i.val < ℓ - 1 := by dsimp [ℓ₀] at hlt; exact Fin.lt_def.mp hlt
      have hiI : i ∉ I := fun hm ↦ ((mem_gammaIList_iff π g ℓ x i).mp hm).2.2 hiE
      rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt]
      exact gammaStep2_apply_castSucc_of_notMem π hg hn hx hi_lt hiI hiJ
    · have hi_ge : ℓ - 1 ≤ i.val := by dsimp [ℓ₀] at hle; exact Fin.le_def.mp hle
      rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle]
      exact gammaStep2_apply_succ π hg hn hx hi_ge
  have hθ_J_val : ∀ i ∈ J,
      (π x).val < (θ (ℓ₀.succAbove i)).val ∧
        θ (ℓ₀.succAbove i) ≤ minAddLevelLetter π g ℓ := fun i hiJ ↦ by
    have hiJ' := (mem_gammaJList_iff π g ℓ x i).mp hiJ
    have hlt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
    rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt]
    have hf2 :=
      (gammaStep2_fact2 π hg hn hx i.castSucc).mpr (List.mem_map.mpr ⟨i, hiJ, rfl⟩)
    exact ⟨hf2.2.2.1, hf2.2.2.2⟩
  have hθ_notJ_cmp : ∀ b ∈ π.gGapLevelExcedanceLetterPos g ℓ, b ∉ J →
      (b ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) →
        minAddLevelLetter π g ℓ < θ (ℓ₀.succAbove b)) ∧
      (b.val < y → b ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) →
        (π b).val < (π x).val ∧ θ (ℓ₀.succAbove b) = (π b).castSucc) := fun b hbE hbJ ↦ by
    rw [hθ_notJ b hbE hbJ]
    constructor
    · intro hb_add
      have hlt := minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ
        ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨b, hb_add, rfl⟩)
      rwa [← shiftAddLevelVal_def] at hlt
    · intro hby hb_not_add
      have hgl : (π b).val + 1 < g + ℓ := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hbE hb_not_add; omega
      have hlt : (π b).val < (π x).val := by
        by_contra hnot
        exact hbJ
          ((mem_gammaJList_iff π g ℓ x b).mpr ⟨hby, hbE, Nat.le_of_not_lt hnot, hgl⟩)
      exact ⟨hlt, shiftAddLevelVal_of_not_excp π g ℓ hb_not_add⟩
  let I_π := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧
      p.2 ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ π p.2 < π p.1
  let I_θ' := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧
      p.2 ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ θ (ℓ₀.succAbove p.2) < θ (ℓ₀.succAbove p.1)
  have hbij_θ : (θ.gGapLevelExcWord g ℓ).wordInvCount = I_θ'.card := by
    rw [wordInvCount_gapLevelExcWord_eq_card]
    refine (Finset.card_bij (fun p _ ↦ (ℓ₀.succAbove p.1, ℓ₀.succAbove p.2))
      (fun p hp ↦ by
        obtain ⟨_, h12, hp1, hp2, hval⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.strictMono_succAbove ℓ₀ h12, ?_, ?_, hval⟩
        · rw [show θ = gammaStep2 π g ℓ hg hn x hx from rfl, gapLevelExcp_gammaStep2 π hg hn hx]
          exact Finset.mem_map.mpr ⟨p.1, hp1, rfl⟩
        · rw [show θ = gammaStep2 π g ℓ hg hn x hx from rfl, gapLevelExcp_gammaStep2 π hg hn hx]
          exact Finset.mem_map.mpr ⟨p.2, hp2, rfl⟩)
      (fun _ _ _ _ h ↦ Prod.ext (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).1)
        (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        obtain ⟨_, hq12, hq1E, hq2E, hval⟩ := Finset.mem_filter.mp hq
        rw [show θ = gammaStep2 π g ℓ hg hn x hx from rfl, gapLevelExcp_gammaStep2 π hg hn hx,
          Finset.mem_map] at hq1E hq2E
        obtain ⟨a, haE, haeq⟩ := hq1E
        obtain ⟨b, hbE, hbeq⟩ := hq2E
        have hab : a < b := (Fin.strictMono_succAbove ℓ₀).lt_iff_lt.mp (by
          dsimp at haeq hbeq; rwa [haeq, hbeq])
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haE, hbE, by
          dsimp at haeq hbeq; rwa [haeq, hbeq]⟩, Prod.ext haeq hbeq⟩)).symm
  let J_set : Finset (Fin m) := J.toFinset
  let B_mid := (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin m ↦
    y ≤ i.val ∧ i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ
  have hB_mid_notJ : ∀ b ∈ B_mid, b ∉ J := fun b hb hm ↦ by
    have h1 := (Finset.mem_filter.mp hb).2.1
    have h2 := ((mem_gammaJList_iff π g ℓ x b).mp hm).1; omega
  have hB_mid_not_add : ∀ b ∈ B_mid, b ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
    fun b hb hm ↦ by
      have h1 := (Finset.mem_filter.mp hb).2.2.2
      have h2 := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hm; omega
  let P_eq (F : Finset (Fin m × Fin m)) :=
    F.filter fun p ↦ ¬ (p.1 ∈ J_set ∧ p.2 ∈ B_mid) ∧ ¬ (p.1 ∈ J_set ∧ p.2 ∈ J_set)
  let P_JJ (F : Finset (Fin m × Fin m)) := F.filter fun p ↦ p.1 ∈ J_set ∧ p.2 ∈ J_set
  let P_JB (F : Finset (Fin m × Fin m)) := F.filter fun p ↦ p.1 ∈ J_set ∧ p.2 ∈ B_mid
  have hsplit_F : ∀ F : Finset (Fin m × Fin m),
      F.card = (P_eq F).card + (P_JJ F).card + (P_JB F).card := fun F ↦ by
    have hBJ : ∀ p : Fin m × Fin m, p.2 ∈ B_mid → p.2 ∉ J_set := fun p hb hj ↦
      hB_mid_notJ p.2 hb (List.mem_toFinset.mp hj)
    have hd1 : Disjoint (P_eq F) (P_JJ F) := Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (P_eq F ∪ P_JJ F) (P_JB F) := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · exact (Finset.mem_filter.mp ha).2.1 h2'
      · exact hBJ p h2'.2 (Finset.mem_filter.mp hb).2.2
    have hun : F = P_eq F ∪ P_JJ F ∪ P_JB F := by
      ext p; simp only [P_eq, P_JJ, P_JB, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h1 : p.1 ∈ J_set ∧ p.2 ∈ B_mid
        · exact Or.inr ⟨hp, h1⟩
        · by_cases h2 : p.1 ∈ J_set ∧ p.2 ∈ J_set
          · exact Or.inl (Or.inr ⟨hp, h2⟩)
          · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    conv_lhs => rw [hun]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hP_eq : P_eq I_θ' = P_eq I_π := by
    ext p; simp only [P_eq, I_θ', I_π, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun ⟨hJB, hJJ⟩ ↦ and_congr_right fun h12 ↦
      and_congr_right fun hp1E ↦ and_congr_right fun hp2E ↦ ?_
    by_cases h1J : p.1 ∈ J_set
    · have h2J : p.2 ∉ J_set := fun hm ↦ hJJ ⟨h1J, hm⟩
      have h2B : p.2 ∉ B_mid := fun hm ↦ hJB ⟨h1J, hm⟩
      have h1J' : p.1 ∈ J := List.mem_toFinset.mp h1J
      have h2J' : p.2 ∉ J := fun hm ↦ h2J (List.mem_toFinset.mpr hm)
      have h1_lt : p.1.val < y := ((mem_gammaJList_iff π g ℓ x p.1).mp h1J').1
      have h1_gl : (π p.1).val + 1 < g + ℓ :=
        ((mem_gammaJList_iff π g ℓ x p.1).mp h1J').2.2.2
      have h1_θ := hθ_J_val p.1 h1J'
      by_cases h2_add : p.2 ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
      · have h2_add' := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp h2_add
        have h2_θ := (hθ_notJ_cmp p.2 hp2E h2J').1 h2_add
        have hf1 : ¬ θ (ℓ₀.succAbove p.2) < θ (ℓ₀.succAbove p.1) :=
          not_lt_of_gt (lt_of_le_of_lt h1_θ.2 h2_θ)
        have hf2 : ¬ π p.2 < π p.1 := not_lt.mpr (Fin.le_def.mpr (by omega))
        simp [hf1, hf2]
      · have h2y : p.2.val < y := by
          by_contra hnot
          have h2_ge : y ≤ p.2.val := Nat.le_of_not_lt hnot
          have h2E' := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hp2E
          have h2_add' : (π p.2).val + 1 < g + ℓ := by
            by_contra hge
            exact h2_add ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨h2E'.1, by omega⟩)
          have h2ℓ : p.2.val + 1 < ℓ := by
            by_contra hge
            exact h2_add ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨h2E'.1, by omega⟩)
          exact h2B (Finset.mem_filter.mpr ⟨hp2E, h2_ge, h2ℓ, h2_add'⟩)
        obtain ⟨h2_lt, h2_θ⟩ := (hθ_notJ_cmp p.2 hp2E h2J').2 h2y h2_add
        have ht1 : θ (ℓ₀.succAbove p.2) < θ (ℓ₀.succAbove p.1) := by
          rw [h2_θ]; exact Fin.lt_def.mpr (lt_trans h2_lt h1_θ.1)
        have h1_le := ((mem_gammaJList_iff π g ℓ x p.1).mp h1J').2.2.1
        have ht2 : π p.2 < π p.1 := Fin.lt_def.mpr (lt_of_lt_of_le h2_lt h1_le)
        simp [ht1, ht2]
    · have h1J' : p.1 ∉ J := fun hm ↦ h1J (List.mem_toFinset.mpr hm)
      by_cases h2J : p.2 ∈ J_set
      · have h2J' : p.2 ∈ J := List.mem_toFinset.mp h2J
        have h2y : p.2.val < y := ((mem_gammaJList_iff π g ℓ x p.2).mp h2J').1
        have h1y : p.1.val < y := lt_trans (Fin.lt_def.mp h12) h2y
        have h2_gl : (π p.2).val + 1 < g + ℓ :=
          ((mem_gammaJList_iff π g ℓ x p.2).mp h2J').2.2.2
        have h2_θ := hθ_J_val p.2 h2J'
        by_cases h1_add : p.1 ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
        · have h1_add' := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp h1_add
          have h1_θ := (hθ_notJ_cmp p.1 hp1E h1J').1 h1_add
          have ht1 : θ (ℓ₀.succAbove p.2) < θ (ℓ₀.succAbove p.1) :=
            lt_of_le_of_lt h2_θ.2 h1_θ
          have ht2 : π p.2 < π p.1 := Fin.lt_def.mpr (by omega)
          simp [ht1, ht2]
        · obtain ⟨h1_lt, h1_θ⟩ := (hθ_notJ_cmp p.1 hp1E h1J').2 h1y h1_add
          have hf1 : ¬ θ (ℓ₀.succAbove p.2) < θ (ℓ₀.succAbove p.1) := by
            rw [h1_θ]; exact not_lt_of_gt (Fin.lt_def.mpr (lt_trans h1_lt h2_θ.1))
          have h2_le := ((mem_gammaJList_iff π g ℓ x p.2).mp h2J').2.2.1
          have hf2 : ¬ π p.2 < π p.1 := not_lt_of_gt (Fin.lt_def.mpr (lt_of_lt_of_le h1_lt h2_le))
          simp [hf1, hf2]
      · have h2J' : p.2 ∉ J := fun hm ↦ h2J (List.mem_toFinset.mpr hm)
        rw [hθ_notJ p.1 hp1E h1J', hθ_notJ p.2 hp2E h2J', shiftAddLevelVal_def,
          shiftAddLevelVal_def]
        have h1_excl : π p.1 ∈ π.gGapLevelExcl g ℓ :=
          (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨p.1, hp1E, rfl⟩
        have h2_excl : π p.2 ∈ π.gGapLevelExcl g ℓ :=
          (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨p.2, hp2E, rfl⟩
        constructor
        · intro hlt
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
          · exact h12.ne (π.injective heq)
          · exact lt_asymm hlt
              (shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ h1_excl _ h2_excl hlt')
        · intro hlt; exact shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ h2_excl _ h1_excl hlt
  have hP_JJ : (P_JJ I_θ').card = (P_JJ I_π).card := by
    have hfilt_J : (List.finRange m).filter (fun i ↦ decide (i ∈ J)) = J :=
      filter_finRange_eq_of_sortedLT (sortedLT_gammaJList π g ℓ x)
    have hcard_fn : ∀ (fn : Fin m → Fin (m + 1)),
        (J.map fn).wordInvCount =
          ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
            p.1 < p.2 ∧ p.1 ∈ J_set ∧ p.2 ∈ J_set ∧ fn p.2 < fn p.1).card := fun fn ↦ by
      have h := wordInvCount_map_filter_finRange (fun i : Fin m ↦ decide (i ∈ J)) fn
      rw [hfilt_J] at h; rw [h]; congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        List.mem_toFinset, J_set]; tauto
    have hθ_J : (P_JJ I_θ').card = (J.map fun j ↦ θ j.castSucc).wordInvCount := by
      rw [hcard_fn]
      congr 1; ext ⟨a, b⟩
      simp only [P_JJ, I_θ', Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        J_set]
      constructor
      · rintro ⟨⟨hab, _, _, hval⟩, haJ, hbJ⟩
        have ha_lt : a.castSucc < ℓ₀ := Fin.lt_def.mpr
          (by have := ((mem_gammaJList_iff π g ℓ x a).mp haJ).1; dsimp [ℓ₀, y] at *; omega)
        have hb_lt : b.castSucc < ℓ₀ := Fin.lt_def.mpr
          (by have := ((mem_gammaJList_iff π g ℓ x b).mp hbJ).1; dsimp [ℓ₀, y] at *; omega)
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ a ha_lt,
          Fin.succAbove_of_castSucc_lt ℓ₀ b hb_lt] at hval
        exact ⟨hab, haJ, hbJ, hval⟩
      · rintro ⟨hab, haJ, hbJ, hval⟩
        have ha_lt : a.castSucc < ℓ₀ := Fin.lt_def.mpr
          (by have := ((mem_gammaJList_iff π g ℓ x a).mp haJ).1; dsimp [ℓ₀, y] at *; omega)
        have hb_lt : b.castSucc < ℓ₀ := Fin.lt_def.mpr
          (by have := ((mem_gammaJList_iff π g ℓ x b).mp hbJ).1; dsimp [ℓ₀, y] at *; omega)
        refine ⟨⟨hab, ((mem_gammaJList_iff π g ℓ x a).mp haJ).2.1,
          ((mem_gammaJList_iff π g ℓ x b).mp hbJ).2.1, ?_⟩, haJ, hbJ⟩
        rwa [Fin.succAbove_of_castSucc_lt ℓ₀ a ha_lt, Fin.succAbove_of_castSucc_lt ℓ₀ b hb_lt]
    have hπ_J : (P_JJ I_π).card = (J.map fun j ↦ (π j).castSucc).wordInvCount := by
      rw [hcard_fn]
      congr 1; ext ⟨a, b⟩
      simp only [P_JJ, I_π, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        Fin.castSucc_lt_castSucc_iff, J_set]
      exact ⟨fun ⟨⟨h1, _, _, h4⟩, ha, hb⟩ ↦ ⟨h1, ha, hb, h4⟩, fun ⟨h1, ha, hb, h4⟩ ↦
        ⟨⟨h1, ((mem_gammaJList_iff π g ℓ x a).mp ha).2.1,
          ((mem_gammaJList_iff π g ℓ x b).mp hb).2.1, h4⟩, ha, hb⟩⟩
    rw [hθ_J, hπ_J, gammaStep2_map_J π hg hn hx]
    let p := J.idxOf x
    have hp : p < J.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
    have hJp : (J.map fun j ↦ (π j).castSucc)[p]'(by simp [hp]) = (π x).castSucc := by
      simp [List.getElem_idxOf hp, p]
    have hmin : ∀ z ∈ (J.map fun j ↦ (π j).castSucc).eraseIdx p,
        (J.map fun j ↦ (π j).castSucc)[p]'(by simp [hp]) < z := fun z hz ↦ by
      rw [hJp]
      obtain ⟨k, hk, hkne, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp hz
      have hkJ : k < J.length := by simpa using hk
      rw [List.getElem_map] at hkeq
      have hmem := (mem_gammaJList_iff π g ℓ x J[k]).mp (List.getElem_mem hkJ)
      have hne : J[k] ≠ x := fun h ↦ hkne
        (((nodup_gammaJList π g ℓ x).getElem_inj_iff (hi := hkJ) (hj := hp)).mp
          (h.trans (List.getElem_idxOf hp).symm))
      rw [← hkeq, Fin.castSucc_lt_castSucc_iff]
      exact lt_of_le_of_ne hmem.2.2.1 fun h ↦ hne (π.injective h.symm)
    have hmax : ∀ z ∈ (J.map fun j ↦ (π j).castSucc).eraseIdx p,
        z < minAddLevelLetter π g ℓ := fun z hz ↦ by
      obtain ⟨k, hk, _, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp hz
      have hkJ : k < J.length := by simpa using hk
      rw [List.getElem_map] at hkeq
      have hmem := (mem_gammaJList_iff π g ℓ x J[k]).mp (List.getElem_mem hkJ)
      have hmin_add := add_le_minAddLevelLetter_val_succ π hn
      rw [← hkeq]; exact Fin.lt_def.mpr (by simp; omega)
    have hmv := wordInvCount_moveMinToEnd (J.map fun j ↦ (π j).castSucc)
      (p := p) (by simp [hp]) (minAddLevelLetter π g ℓ) hmin hmax
    simpa [p] using hmv
  have hP_JB : (P_JB I_θ').card = (P_JB I_π).card + B_mid.card := by
    let V_π : Finset (Fin (m + 1)) := J_set.image fun a ↦ (π a).castSucc
    let V_θ : Finset (Fin (m + 1)) := J_set.image fun a ↦ θ a.castSucc
    have hV_eq : V_θ = insert (minAddLevelLetter π g ℓ) (V_π.erase (π x).castSucc) := by
      have hp : J.idxOf x < J.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
      have hle_ins : J.length - 1 - J.idxOf x ≤
          ((J.map fun j ↦ (π j).castSucc).eraseIdx (J.idxOf x)).length := by
        rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
      have hnodup_map : (J.map fun j ↦ (π j).castSucc).Nodup :=
        (nodup_gammaJList π g ℓ x).map fun a b h ↦ π.injective (Fin.castSucc_inj.mp h)
      have her : ((J.map fun j ↦ (π j).castSucc).eraseIdx (J.idxOf x)).toFinset =
          V_π.erase (π x).castSucc := by
        ext w
        rw [List.mem_toFinset, Finset.mem_erase, ← List.mem_toFinset]
        have hget : (J.map fun j ↦ (π j).castSucc)[J.idxOf x]'(by simp [hp]) =
            (π x).castSucc := by simp [List.getElem_idxOf hp]
        constructor
        · intro hw
          have hw_mem := List.mem_of_mem_eraseIdx (List.mem_toFinset.mp hw)
          refine ⟨fun heq ↦ ?_, by simpa [V_π, J_set] using hw_mem⟩
          rw [← hget] at heq
          obtain ⟨k, hk, hkne, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp (List.mem_toFinset.mp hw)
          exact hkne (hnodup_map.getElem_inj_iff.mp (hkeq.trans heq))
        · rintro ⟨hne, hw⟩
          have hw' : w ∈ J.map fun j ↦ (π j).castSucc := by simpa [V_π, J_set] using hw
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hw'
          have hkne : k ≠ J.idxOf x := fun heq ↦ hne (by subst heq; exact hkeq.symm.trans hget)
          exact List.mem_toFinset.mpr (List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hkne, hkeq⟩)
      have h1 : V_θ = (J.map fun j ↦ θ j.castSucc).toFinset := by
        ext w; simp [V_θ, J_set]
      rw [h1, gammaStep2_map_J π hg hn hx]
      change (((J.map fun j ↦ (π j).castSucc).eraseIdx (J.idxOf x)).insertIdx
        (J.length - 1 - J.idxOf x) (minAddLevelLetter π g ℓ)).toFinset = _
      ext w
      rw [List.mem_toFinset, List.mem_insertIdx hle_ins, Finset.mem_insert, ← List.mem_toFinset,
        her]
    have hV_card : ∀ b ∈ B_mid,
        (V_θ.filter fun w ↦ (π b).castSucc < w).card =
          (V_π.filter fun w ↦ (π b).castSucc < w).card + 1 := fun b hb ↦ by
      have hb' := (Finset.mem_filter.mp hb).2
      have hxb : π x < π b := lt_of_ge_y_of_excp π hx (Finset.mem_filter.mp hb).1 hb'.1
      have hmin_add := add_le_minAddLevelLetter_val_succ π hn
      have hnot_x : (π x).castSucc ∉ V_π.filter fun w ↦ (π b).castSucc < w := by
        simp only [Finset.mem_filter, not_and, not_lt]; intro _
        exact Fin.castSucc_le_castSucc_iff.mpr hxb.le
      have hnot_min : minAddLevelLetter π g ℓ ∉ (V_π.erase (π x).castSucc) := by
        intro hm
        have hm' := Finset.mem_of_mem_erase hm
        simp only [V_π, Finset.mem_image, List.mem_toFinset, J_set] at hm'
        obtain ⟨a, haJ, haeq⟩ := hm'
        have ha_gl := ((mem_gammaJList_iff π g ℓ x a).mp haJ).2.2.2
        have hv := congrArg Fin.val haeq; rw [Fin.val_castSucc] at hv; omega
      have hfilt_er : (V_π.erase (π x).castSucc).filter (fun w ↦ (π b).castSucc < w) =
          V_π.filter (fun w ↦ (π b).castSucc < w) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨fun heq ↦ ?_, h1⟩, h2⟩⟩
        rw [heq, Fin.castSucc_lt_castSucc_iff] at h2; exact lt_asymm hxb h2
      rw [hV_eq, Finset.filter_insert, ite_eq_left (Fin.lt_def.mpr (by simp; omega)),
        Finset.card_insert_of_notMem (fun hm ↦ hnot_min (Finset.mem_filter.mp hm).1), hfilt_er]
    have hθ_sum : (P_JB I_θ').card =
        ∑ b ∈ B_mid, (V_θ.filter fun w ↦ (π b).castSucc < w).card := by
      have hfiber := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P_JB I_θ')
        (t := B_mid) (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)
      rw [hfiber]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := (Finset.mem_filter.mp hb).2
      have hb_notJ := hB_mid_notJ b hb
      have hb_not_add := hB_mid_not_add b hb
      have hb_lt : b.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
      have hθb : θ (ℓ₀.succAbove b) = (π b).castSucc := by
        rw [hθ_notJ b (Finset.mem_filter.mp hb).1 hb_notJ,
          shiftAddLevelVal_of_not_excp π g ℓ hb_not_add]
      refine Finset.card_bij (fun p _ ↦ θ p.1.castSucc)
        (fun p hp ↦ by
          obtain ⟨hpI, h1J, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          obtain ⟨_, _, _, _, hval⟩ := Finset.mem_filter.mp hpI
          have h1J' := List.mem_toFinset.mp h1J
          have h1_lt : p.1.castSucc < ℓ₀ := Fin.lt_def.mpr (by
            have := ((mem_gammaJList_iff π g ℓ x p.1).mp h1J').1; dsimp [ℓ₀, y] at *; omega)
          have hpeq : p.2 = b := (Finset.mem_filter.mp hp).2
          rw [hpeq, hθb, Fin.succAbove_of_castSucc_lt ℓ₀ p.1 h1_lt] at hval
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1J, hval⟩)
        (fun a ha b' hb' h ↦ by
          have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb').2
          exact Prod.ext (Fin.castSucc_inj.mp (θ.injective h)) (ha2.trans hb2.symm))
        (fun w hw ↦ by
          obtain ⟨hwV, hwb⟩ := Finset.mem_filter.mp hw
          obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp hwV
          have haJ' := List.mem_toFinset.mp haJ
          have ha_lt : a.castSucc < ℓ₀ := Fin.lt_def.mpr (by
            have := ((mem_gammaJList_iff π g ℓ x a).mp haJ').1; dsimp [ℓ₀, y] at *; omega)
          have hab : a < b := Fin.lt_def.mpr (by
            have := ((mem_gammaJList_iff π g ℓ x a).mp haJ').1; dsimp [y] at *; omega)
          have haE := ((mem_gammaJList_iff π g ℓ x a).mp haJ').2.1
          have hval : θ (ℓ₀.succAbove b) < θ (ℓ₀.succAbove a) := by
            rw [hθb, Fin.succAbove_of_castSucc_lt ℓ₀ a ha_lt]; exact hwb
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haE,
              (Finset.mem_filter.mp hb).1, hval⟩, haJ, hb⟩, rfl⟩, rfl⟩)
    have hπ_sum : (P_JB I_π).card =
        ∑ b ∈ B_mid, (V_π.filter fun w ↦ (π b).castSucc < w).card := by
      have hfiber := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P_JB I_π)
        (t := B_mid) (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)
      rw [hfiber]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := (Finset.mem_filter.mp hb).2
      refine Finset.card_bij (fun p _ ↦ (π p.1).castSucc)
        (fun p hp ↦ by
          obtain ⟨hpI, h1J, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          obtain ⟨_, _, _, _, hval⟩ := Finset.mem_filter.mp hpI
          have hpeq : p.2 = b := (Finset.mem_filter.mp hp).2
          rw [hpeq] at hval
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1J,
            Fin.castSucc_lt_castSucc_iff.mpr hval⟩)
        (fun a ha b' hb' h ↦ by
          have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb').2
          exact Prod.ext (π.injective (Fin.castSucc_inj.mp h)) (ha2.trans hb2.symm))
        (fun w hw ↦ by
          obtain ⟨hwV, hwb⟩ := Finset.mem_filter.mp hw
          obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp hwV
          have haJ' := List.mem_toFinset.mp haJ
          have hab : a < b := Fin.lt_def.mpr (by
            have := ((mem_gammaJList_iff π g ℓ x a).mp haJ').1; dsimp [y] at *; omega)
          have haE := ((mem_gammaJList_iff π g ℓ x a).mp haJ').2.1
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haE, (Finset.mem_filter.mp hb).1,
              Fin.castSucc_lt_castSucc_iff.mp hwb⟩, haJ, hb⟩, rfl⟩, rfl⟩)
    rw [hθ_sum, hπ_sum, Finset.sum_congr rfl hV_card, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_one]
  rw [hbij_θ, wordInvCount_gapLevelExcWord_eq_card]
  change I_θ'.card = I_π.card + B_mid.card
  rw [hsplit_F I_θ', hsplit_F I_π, hP_eq, hP_JJ, hP_JB]
  omega

/-- **Equation `gammare8`**: Step 3 changes `(gGapLevelExcWord g ℓ).wordInvCount` via
`moveIdxPerm` on `K`. -/
theorem wordInvCount_exc_gammaStep3 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let K := gammaKList π g ℓ hg hn x hx
    let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
    ((gammaStep3 π g ℓ hg hn x hx).gGapLevelExcWord g ℓ).wordInvCount + q =
      ((gammaStep2 π g ℓ hg hn x hx).gGapLevelExcWord g ℓ).wordInvCount +
        (K.length - 1 - q) := by
  intro K q
  let θ := gammaStep2 π g ℓ hg hn x hx
  let τ := gammaStep3 π g ℓ hg hn x hx
  let P₃ := gammaStep3Perm π g ℓ hg hn x hx
  have hq : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
  have hq' : K.length - 1 - q < K.length := by omega
  have hK_excp : ∀ z ∈ K, z ∈ θ.gGapLevelExcedanceLetterPos g ℓ := fun z hz ↦ by
    have hzE := ((mem_gammaKList_iff π g ℓ hg hn x hx z).mp hz).2
    change z ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) at hzE
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hzE ⊢; exact ⟨hzE.1, by omega⟩
  have hP₃_mem : ∀ z ∈ K, P₃ z ∈ K := fun z hz ↦ by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
    have hp := perm_moveIdxList K (nodup_gammaKList π g ℓ hg hn x hx) hq hq'
    dsimp only [P₃]; rw [gammaStep3Perm_def, moveIdxPerm_apply_getElem]
    exact hp.symm.mem_iff.mp (List.getElem_mem (hp.length_eq ▸ hr))
  have hτ_min : ∀ z ∈ K, minAddLevelLetter π g ℓ ≤ τ z := fun z hz ↦ by
    dsimp only [τ]; rw [gammaStep3_def, Perm.mul_apply]
    exact minAddLevelLetter_le_of_mem_K π hg hn hx (hP₃_mem z hz)
  have hθ_min : ∀ z ∈ K, minAddLevelLetter π g ℓ ≤ θ z := fun z hz ↦
    minAddLevelLetter_le_of_mem_K π hg hn hx hz
  have hnot_add_lt : ∀ z ∈ θ.gGapLevelExcedanceLetterPos g ℓ,
      z ∉ θ.gGapLevelExcedanceLetterPos g (g + ℓ) → θ z < minAddLevelLetter π g ℓ :=
    fun z hzE hz_not ↦ by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hzE hz_not
      have hmin := add_le_minAddLevelLetter_val_succ π hn
      exact Fin.lt_def.mpr (by omega)
  have hP₃_bij : ∀ z ∈ K, P₃.symm z ∈ K := fun z hz ↦ by
    by_contra hnot
    have hfix : P₃ (P₃.symm z) = P₃.symm z := by
      dsimp only [P₃, K] at hnot ⊢; rw [gammaStep3Perm_def] at hnot ⊢
      exact moveIdxPerm_apply_of_notMem _ _ _ _ hnot
    rw [Equiv.apply_symm_apply] at hfix
    exact hnot (hfix ▸ hz)
  let K_set : Finset (Fin (m + 1)) := K.toFinset
  let I_θ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ θ.gGapLevelExcedanceLetterPos g ℓ ∧
      p.2 ∈ θ.gGapLevelExcedanceLetterPos g ℓ ∧ θ p.2 < θ p.1
  let I_τ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧
      p.2 ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ p.2 < τ p.1
  let P_KK (F : Finset (Fin (m + 1) × Fin (m + 1))) :=
    F.filter fun p ↦ p.1 ∈ K_set ∧ p.2 ∈ K_set
  let P_out (F : Finset (Fin (m + 1) × Fin (m + 1))) :=
    F.filter fun p ↦ p.1 ∉ K_set ∧ p.2 ∉ K_set
  let P_io_lo (F : Finset (Fin (m + 1) × Fin (m + 1))) :=
    F.filter fun p ↦
      p.1 ∈ K_set ∧ p.2 ∉ K_set ∧ p.2 ∉ θ.gGapLevelExcedanceLetterPos g (g + ℓ)
  let P_io_hi (F : Finset (Fin (m + 1) × Fin (m + 1))) :=
    F.filter fun p ↦
      p.1 ∈ K_set ∧ p.2 ∉ K_set ∧ p.2 ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)
  have hτ_excp : τ.gGapLevelExcedanceLetterPos g ℓ = θ.gGapLevelExcedanceLetterPos g ℓ :=
    gapLevelExcp_gammaStep3 π hg hn hx
  have hno_oi : ∀ {F : Finset (Fin (m + 1) × Fin (m + 1))}
      (hF : ∀ p ∈ F, p.1 ∈ K_set ∨ p.2 ∉ K_set),
      F.card = (P_KK F).card + (P_out F).card + (P_io_lo F).card + (P_io_hi F).card := by
    intro F hF
    let F1 := F.filter fun p ↦ p.1 ∈ K_set
    have s1 := Finset.card_filter_add_card_filter_not (s := F) (p := fun p ↦ p.1 ∈ K_set)
    have s2 := Finset.card_filter_add_card_filter_not (s := F1) (p := fun p ↦ p.2 ∈ K_set)
    have s3 := Finset.card_filter_add_card_filter_not
      (s := F1.filter fun p ↦ ¬ p.2 ∈ K_set)
      (p := fun p ↦ p.2 ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ))
    have e0 : F.filter (fun p ↦ ¬ p.1 ∈ K_set) = P_out F := by
      ext p; simp only [P_out, Finset.mem_filter]
      exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, h1, (hF p hp).resolve_left h1⟩, fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩⟩
    have e1 : F1.filter (fun p ↦ p.2 ∈ K_set) = P_KK F := by
      ext p; simp only [F1, P_KK, Finset.mem_filter, and_assoc]
    have e2 : (F1.filter fun p ↦ ¬ p.2 ∈ K_set).filter
        (fun p ↦ p.2 ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)) = P_io_hi F := by
      ext p; simp only [F1, P_io_hi, Finset.mem_filter]; tauto
    have e3 : (F1.filter fun p ↦ ¬ p.2 ∈ K_set).filter
        (fun p ↦ ¬ p.2 ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)) = P_io_lo F := by
      ext p; simp only [F1, P_io_lo, Finset.mem_filter]; tauto
    have hF1 : F.filter (fun p ↦ p.1 ∈ K_set) = F1 := rfl
    rw [hF1, e0] at s1; rw [e1] at s2; rw [e2, e3] at s3; omega
  have hθ_no_oi : ∀ p ∈ I_θ, p.1 ∈ K_set ∨ p.2 ∉ K_set := fun p hp ↦ by
    by_cases h1 : p.1 ∈ K_set
    · exact Or.inl h1
    · refine Or.inr fun h2K ↦ ?_
      obtain ⟨_, h12, hp1E, _, hval⟩ := Finset.mem_filter.mp hp
      have h2K' : p.2 ∈ K := List.mem_toFinset.mp h2K
      have h1_not_add : p.1 ∉ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ h1 <|
        List.mem_toFinset.mpr ((mem_gammaKList_iff π g ℓ hg hn x hx p.1).mpr
          ⟨lt_trans (Fin.lt_def.mp h12) ((mem_gammaKList_iff π g ℓ hg hn x hx p.2).mp h2K').1,
            hm⟩)
      exact not_lt_of_gt hval
        (lt_of_lt_of_le (hnot_add_lt p.1 hp1E h1_not_add) (hθ_min p.2 h2K'))
  have hτ_no_oi : ∀ p ∈ I_τ, p.1 ∈ K_set ∨ p.2 ∉ K_set := fun p hp ↦ by
    by_cases h1 : p.1 ∈ K_set
    · exact Or.inl h1
    · refine Or.inr fun h2K ↦ ?_
      obtain ⟨_, h12, hp1E, _, hval⟩ := Finset.mem_filter.mp hp
      rw [hτ_excp] at hp1E
      have h2K' : p.2 ∈ K := List.mem_toFinset.mp h2K
      have h1_not_add : p.1 ∉ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ h1 <|
        List.mem_toFinset.mpr ((mem_gammaKList_iff π g ℓ hg hn x hx p.1).mpr
          ⟨lt_trans (Fin.lt_def.mp h12) ((mem_gammaKList_iff π g ℓ hg hn x hx p.2).mp h2K').1,
            hm⟩)
      rw [gammaStep3_apply_of_notMem_K π hg hn hx
        (fun hm ↦ h1 (List.mem_toFinset.mpr hm))] at hval
      exact not_lt_of_gt hval
        (lt_of_lt_of_le (hnot_add_lt p.1 hp1E h1_not_add) (hτ_min p.2 h2K'))
  have hP_out : P_out I_τ = P_out I_θ := by
    ext p; simp only [P_out, I_τ, I_θ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_excp,
      List.mem_toFinset, K_set]
    refine and_congr_left fun ⟨h1N, h2N⟩ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [gammaStep3_apply_of_notMem_K π hg hn hx h1N, gammaStep3_apply_of_notMem_K π hg hn hx h2N]
  have hP_io_lo : P_io_lo I_τ = P_io_lo I_θ := by
    ext p; simp only [P_io_lo, I_τ, I_θ, Finset.mem_filter, Finset.mem_univ, true_and, hτ_excp,
      List.mem_toFinset, K_set]
    refine and_congr_left fun ⟨h1K, h2N, h2_not⟩ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun hp2E ↦ ?_
    have hτ2 : τ p.2 = θ p.2 := gammaStep3_apply_of_notMem_K π hg hn hx h2N
    have hlt1 := lt_of_lt_of_le (hnot_add_lt p.2 hp2E h2_not) (hτ_min p.1 h1K)
    have hlt2 := lt_of_lt_of_le (hnot_add_lt p.2 hp2E h2_not) (hθ_min p.1 h1K)
    rw [hτ2]; simp [hlt1, hlt2]
  have hP_io_hi : (P_io_hi I_τ).card = (P_io_hi I_θ).card := by
    refine Finset.card_bij (fun p _ ↦ (P₃ p.1, p.2))
      (fun p hp ↦ by
        obtain ⟨hpI, h1K, h2N, h2_add⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, _, hp2E, hval⟩ := Finset.mem_filter.mp hpI
        rw [hτ_excp] at hp2E
        have h1K' := List.mem_toFinset.mp h1K
        have h2N' : p.2 ∉ K := fun hm ↦ h2N (List.mem_toFinset.mpr hm)
        have h2y : (π x).val + 1 - g ≤ p.2.val := by
          by_contra hlt
          exact h2N'
            ((mem_gammaKList_iff π g ℓ hg hn x hx p.2).mpr ⟨Nat.lt_of_not_ge hlt, h2_add⟩)
        have hP₃_1 : P₃ p.1 ∈ K := hP₃_mem p.1 h1K'
        have h1_lt : P₃ p.1 < p.2 := Fin.lt_def.mpr
          (lt_of_lt_of_le ((mem_gammaKList_iff π g ℓ hg hn x hx (P₃ p.1)).mp hP₃_1).1 h2y)
        have h1E : P₃ p.1 ∈ θ.gGapLevelExcedanceLetterPos g ℓ := hK_excp _ hP₃_1
        have hval' : θ p.2 < θ (P₃ p.1) := by
          dsimp only [τ] at hval
          rwa [gammaStep3_apply_of_notMem_K π hg hn hx h2N',
            gammaStep3_def, Perm.mul_apply] at hval
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_lt, h1E, hp2E,
          hval'⟩, List.mem_toFinset.mpr hP₃_1, h2N, h2_add⟩)
      (fun _ _ _ _ h ↦ Prod.ext (P₃.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
      (fun q hq ↦ by
        obtain ⟨hqI, h1K, h2N, h2_add⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, _, _, hq2E, hval⟩ := Finset.mem_filter.mp hqI
        have h1K' := List.mem_toFinset.mp h1K
        have h2N' : q.2 ∉ K := fun hm ↦ h2N (List.mem_toFinset.mpr hm)
        have h2y : (π x).val + 1 - g ≤ q.2.val := by
          by_contra hlt
          exact h2N'
            ((mem_gammaKList_iff π g ℓ hg hn x hx q.2).mpr ⟨Nat.lt_of_not_ge hlt, h2_add⟩)
        have ha_mem : P₃.symm q.1 ∈ K := hP₃_bij q.1 h1K'
        have ha_lt : P₃.symm q.1 < q.2 := Fin.lt_def.mpr
          (lt_of_lt_of_le
            ((mem_gammaKList_iff π g ℓ hg hn x hx (P₃.symm q.1)).mp ha_mem).1 h2y)
        have haE : P₃.symm q.1 ∈ τ.gGapLevelExcedanceLetterPos g ℓ := hτ_excp ▸ hK_excp _ ha_mem
        have hval' : τ q.2 < τ (P₃.symm q.1) := by
          dsimp only [τ]
          rw [gammaStep3_apply_of_notMem_K π hg hn hx h2N', gammaStep3_def, Perm.mul_apply,
            show (gammaStep3Perm π g ℓ hg hn x hx) (P₃.symm q.1) = q.1 from P₃.apply_symm_apply _]
          exact hval
        exact ⟨(P₃.symm q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ha_lt, haE, hτ_excp ▸ hq2E, hval'⟩,
          List.mem_toFinset.mpr ha_mem, h2N, h2_add⟩, Prod.ext (P₃.apply_symm_apply _) rfl⟩)
  have hfilt_K : (List.finRange (m + 1)).filter (fun i ↦ decide (i ∈ K)) = K :=
    filter_finRange_eq_of_sortedLT (sortedLT_gammaKList π g ℓ hg hn x hx)
  have hcard_fn : ∀ (fn : Perm (Fin (m + 1)))
      (hE : fn.gGapLevelExcedanceLetterPos g ℓ = θ.gGapLevelExcedanceLetterPos g ℓ),
      (P_KK ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
        p.1 < p.2 ∧ p.1 ∈ fn.gGapLevelExcedanceLetterPos g ℓ ∧
          p.2 ∈ fn.gGapLevelExcedanceLetterPos g ℓ ∧ fn p.2 < fn p.1)).card =
        (K.map fn).wordInvCount := fun fn hE ↦ by
    have h := wordInvCount_map_filter_finRange (fun i : Fin (m + 1) ↦ decide (i ∈ K)) fn
    rw [hfilt_K] at h; rw [h]; congr 1; ext ⟨a, b⟩
    simp only [P_KK, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      List.mem_toFinset, K_set, hE]
    exact ⟨fun ⟨⟨h1, _, _, h4⟩, ha, hb⟩ ↦ ⟨ha, hb, h1, h4⟩,
      fun ⟨ha, hb, h1, h4⟩ ↦ ⟨⟨h1, hK_excp a ha, hK_excp b hb, h4⟩, ha, hb⟩⟩
  have hKK_θ : (P_KK I_θ).card = (K.map θ).wordInvCount := hcard_fn θ rfl
  have hKK_τ : (P_KK I_τ).card = (K.map τ).wordInvCount := hcard_fn τ hτ_excp
  have hmap_eq : K.map τ =
      ((K.map θ).eraseIdx q).insertIdx (K.length - 1 - q) ((K.map θ)[q]'(by simp [hq])) := by
    have hlen1 : (K.map τ).length = K.length := List.length_map _
    have hlen2 : (((K.map θ).eraseIdx q).insertIdx (K.length - 1 - q)
        ((K.map θ)[q]'(by simp [hq]))).length = K.length := by
      rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
      split_ifs <;> omega
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun r hr _ ↦ ?_
    have hrK : r < K.length := by simpa using hr
    have hget_τ : (K.map τ)[r]'hr = τ (K[r]'hrK) := List.getElem_map _
    rw [hget_τ]
    dsimp only [τ]
    rw [gammaStep3_def, Perm.mul_apply, gammaStep3Perm_def,
      moveIdxPerm_apply_getElem K (nodup_gammaKList π g ℓ hg hn x hx) hq hq' hrK]
    have hle1 : K.length - 1 - q ≤ (K.eraseIdx q).length := by
      rw [List.length_eraseIdx, ite_eq_left hq]; omega
    have hle2 : K.length - 1 - q ≤ ((K.map θ).eraseIdx q).length := by
      rw [List.length_eraseIdx, List.length_map, ite_eq_left hq]; omega
    rw [List.getElem_insertIdx, List.getElem_insertIdx]
    split_ifs with h1 h2
    · rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
      split_ifs <;> simp only [θ, List.getElem_map]
    · simp only [θ, List.getElem_map]
    · rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
      split_ifs <;> simp only [θ, List.getElem_map]
  have hmin : ∀ w ∈ (K.map θ).eraseIdx q, (K.map θ)[q]'(by simp [hq]) < w := fun w hw ↦ by
    obtain ⟨k, hk, hkne, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp hw
    have hkK : k < K.length := by simpa using hk
    rw [List.getElem_map] at hkeq
    rw [List.getElem_map, List.getElem_idxOf hq, gammaStep2_apply_step3Target π hg hn hx]
    have hle := minAddLevelLetter_le_of_mem_K π hg hn hx (List.getElem_mem hkK)
    have hne : θ K[k] ≠ minAddLevelLetter π g ℓ := fun h ↦ hkne <| by
      rw [← gammaStep2_apply_step3Target π hg hn hx, ← List.getElem_idxOf hq] at h
      exact ((nodup_gammaKList π g ℓ hg hn x hx).getElem_inj_iff (hi := hkK) (hj := hq)).mp
        (θ.injective h)
    rw [← hkeq]; exact lt_of_le_of_ne hle hne.symm
  have hmv := wordInvCount_moveMinTo (K.map θ) (p := q) (q := K.length - 1 - q)
    (by simp [hq]) (by simp [hq']) hmin
  rw [← hmap_eq] at hmv
  rw [wordInvCount_gapLevelExcWord_eq_card τ g ℓ,
    wordInvCount_gapLevelExcWord_eq_card θ g ℓ]
  change I_τ.card + q = I_θ.card + (K.length - 1 - q)
  rw [hno_oi hτ_no_oi, hno_oi hθ_no_oi, hP_out, hP_io_lo, hP_io_hi, hKK_τ, hKK_θ]
  omega

/-! ### Section 2: Step 4 Rotation and `gapLevelDen_gammaMap` (Eqs. `gammare9`, `gammare2`) -/

/-- **Equation `gammare9`**: Step 4 changes `(gGapLevelExcWord g ℓ).wordInvCount` via
`rotDownPerm` on `leftAddExcl τ g ℓ`. -/
theorem wordInvCount_exc_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let K := gammaKList π g ℓ hg hn x hx
    let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
    ((gammaAt π g ℓ hg hn x hx).gGapLevelExcWord g ℓ).wordInvCount + (K.length - 1 - q) =
      ((gammaStep3 π g ℓ hg hn x hx).gGapLevelExcWord g ℓ).wordInvCount + q +
        ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
          (π x).val + 1 - g ≤ i.val ∧ i.val + 1 < ℓ).card := by
  intro K q
  let θ := gammaStep2 π g ℓ hg hn x hx
  let τ := gammaStep3 π g ℓ hg hn x hx
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hq : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
  have hq' : K.length - 1 - q < K.length := by omega
  let pos := K[K.length - 1 - q]'hq'
  have hpos_K := (mem_gammaKList_iff π g ℓ hg hn x hx pos).mp (List.getElem_mem hq')
  have hpos_lt : pos.val + 1 < ℓ := by omega
  have hpos_excp : pos ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    dsimp only [τ]; rw [gapLevelExcp_add_gammaStep3 π hg hn hx]; exact hpos_K.2
  have hne_τ : (leftAddExcl τ g ℓ).Nonempty :=
    ⟨τ pos, (mem_leftAddExcl_iff τ g ℓ _).mpr ⟨pos, ⟨hpos_lt, hpos_excp⟩, rfl⟩⟩
  have htgt := gammaStep3_apply_target π hg hn hx
  dsimp only at htgt
  change τ pos = minAddLevelLetter π g ℓ at htgt
  have hmin_mem : minAddLevelLetter π g ℓ ∈ leftAddExcl τ g ℓ := by
    rw [← htgt]
    exact (mem_leftAddExcl_iff τ g ℓ _).mpr ⟨pos, ⟨hpos_lt, hpos_excp⟩, rfl⟩
  have hpos_min : τ pos = (leftAddExcl τ g ℓ).min' hne_τ :=
    htgt.trans (le_antisymm
      (Finset.le_min' _ _ _ fun _ hv ↦ minAddLevelLetter_le_of_mem_leftAddExcl π hg hn hx hv)
      (Finset.min'_le _ _ hmin_mem))
  have hrot := wordInvCount_gapLevelExcWord_rotDownPerm_mul τ hg hℓ le_rfl (by omega)
    hpos_lt hpos_excp hpos_min
  rw [← gammaAt_def] at hrot
  let L_add :=
    (τ.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun j : Fin (m + 1) ↦ j.val + 1 < ℓ
  have hKs : K.SortedLT := sortedLT_gammaKList π g ℓ hg hn x hx
  have hlt_card : (L_add.filter fun j ↦ j < pos).card = K.length - 1 - q := by
    rw [← Fintype.card_fin (K.length - 1 - q), ← Finset.card_univ]
    refine (Finset.card_bij (fun (r : Fin (K.length - 1 - q)) _ ↦ K[r.val]'(by omega))
      (fun r _ ↦ by
        have hrK : r.val < K.length := by omega
        have hm := (mem_gammaKList_iff π g ℓ hg hn x hx K[r.val]).mp (List.getElem_mem hrK)
        have hE : K[r.val] ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
          dsimp only [τ]; rw [gapLevelExcp_add_gammaStep3 π hg hn hx]; exact hm.2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hE, by omega⟩, hKs.getElem_lt_getElem_of_lt r.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext ((nodup_gammaKList π g ℓ hg hn x hx).getElem_inj_iff.mp h))
      (fun j hj ↦ by
        obtain ⟨hjL, hjpos⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjE, _⟩ := Finset.mem_filter.mp hjL
        have hjy : j.val < (π x).val + 1 - g := lt_trans (Fin.lt_def.mp hjpos) hpos_K.1
        have hjK : j ∈ K := (mem_gammaKList_iff π g ℓ hg hn x hx j).mpr
          ⟨hjy, (gapLevelExcp_add_gammaStep3 π hg hn hx).symm ▸ hjE⟩
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hjK
        have hr_lt : r < K.length - 1 - q := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
          · exact lt_irrefl _ hjpos
          · exact lt_asymm hjpos (hKs.getElem_lt_getElem_of_lt hlt)
        exact ⟨⟨r, hr_lt⟩, Finset.mem_univ _, rfl⟩)).symm
  have hgt_card : (L_add.filter fun j ↦ pos < j).card = q +
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
        (π x).val + 1 - g ≤ i.val ∧ i.val + 1 < ℓ).card := by
    let A₁ := (L_add.filter fun j ↦ pos < j).filter fun j ↦ j.val < (π x).val + 1 - g
    let A₂ := (L_add.filter fun j ↦ pos < j).filter fun j ↦ (π x).val + 1 - g ≤ j.val
    have hd : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hun : L_add.filter (fun j ↦ pos < j) = A₁ ∪ A₂ := by
      ext j; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj; by_cases hjy : j.val < (π x).val + 1 - g
        · exact Or.inl ⟨hj, hjy⟩
        · exact Or.inr ⟨hj, Nat.le_of_not_lt hjy⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hA₁ : A₁.card = q := by
      rw [← Fintype.card_fin q, ← Finset.card_univ]
      refine (Finset.card_bij (fun (r : Fin q) _ ↦ K[K.length - q + r.val]'(by omega))
        (fun r _ ↦ by
          have hrK : K.length - q + r.val < K.length := by have := r.isLt; omega
          have hm := (mem_gammaKList_iff π g ℓ hg hn x hx _).mp (List.getElem_mem hrK)
          have hE : K[K.length - q + r.val] ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
            dsimp only [τ]; rw [gapLevelExcp_add_gammaStep3 π hg hn hx]; exact hm.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hE, by omega⟩,
              hKs.getElem_lt_getElem_of_lt (by have := r.isLt; omega)⟩, hm.1⟩)
        (fun a _ b _ h ↦ by
          have hinj := (nodup_gammaKList π g ℓ hg hn x hx).getElem_inj_iff.mp h
          exact Fin.ext (by omega))
        (fun j hj ↦ by
          obtain ⟨hjL, hjy⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjL', hposj⟩ := Finset.mem_filter.mp hjL
          obtain ⟨hjE, _⟩ := Finset.mem_filter.mp hjL'
          have hjK : j ∈ K := (mem_gammaKList_iff π g ℓ hg hn x hx j).mpr
            ⟨hjy, (gapLevelExcp_add_gammaStep3 π hg hn hx).symm ▸ hjE⟩
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hjK
          have hr_gt : K.length - 1 - q < r := by
            by_contra hle
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
            · exact lt_irrefl _ hposj
            · exact lt_asymm hposj (hKs.getElem_lt_getElem_of_lt hlt)
          refine ⟨⟨r - (K.length - q), by omega⟩, Finset.mem_univ _, ?_⟩
          change K[K.length - q + (r - (K.length - q))]'_ = K[r]'hr
          congr 1; omega)).symm
    have hA₂ : A₂.card = ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i : Fin m ↦
        (π x).val + 1 - g ≤ i.val ∧ i.val + 1 < ℓ).card := by
      refine Finset.card_bij (fun j hj ↦ ⟨j.val, by
          obtain ⟨hjL, _⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjL', _⟩ := Finset.mem_filter.mp hjL
          have := (Finset.mem_filter.mp hjL').2; omega⟩)
        (fun j hj ↦ by
          obtain ⟨hjL, hjy⟩ := Finset.mem_filter.mp hj
          obtain ⟨hjL', _⟩ := Finset.mem_filter.mp hjL
          obtain ⟨hjE, hjℓ⟩ := Finset.mem_filter.mp hjL'
          dsimp only [τ] at hjE
          rw [gapLevelExcp_add_gammaStep3 π hg hn hx,
            mem_gapLevelExcp_add_gammaStep2_iff π hg hn hx] at hjE
          rcases hjE with rfl | ⟨i, hiE, hieq⟩
          · have hlt := ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp
              (gammaStep3Target_mem_K π hg hn hx)).1
            omega
          · have hilt : i.castSucc < ℓ₀ := by
              by_contra hnot
              rw [Fin.succAbove_of_le_castSucc ℓ₀ i (not_lt.mp hnot)] at hieq
              have hv := congrArg Fin.val hieq; simp only [Fin.val_succ] at hv
              have : ℓ₀.val ≤ i.val := not_lt.mp hnot; dsimp [ℓ₀] at this; omega
            rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt] at hieq
            have hieq_m : (⟨j.val, by omega⟩ : Fin m) = i :=
              Fin.ext (congrArg Fin.val hieq).symm
            rw [hieq_m]
            exact Finset.mem_filter.mpr ⟨hiE,
              by rw [← hieq, Fin.val_castSucc] at hjy; exact hjy,
              by rw [← hieq, Fin.val_castSucc] at hjℓ; exact hjℓ⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun i hi ↦ by
          obtain ⟨hiE, hiy, hiℓ⟩ := Finset.mem_filter.mp hi
          have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
          have hmem_θ : i.castSucc ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) :=
            (mem_gapLevelExcp_add_gammaStep2_iff π hg hn hx i.castSucc).mpr
              (Or.inr ⟨i, hiE, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩)
          have hmem_τ : i.castSucc ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
            dsimp only [τ]; rw [gapLevelExcp_add_gammaStep3 π hg hn hx]; exact hmem_θ
          have hpos_lt_i : pos < i.castSucc := Fin.lt_def.mpr (by simp; omega)
          exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hmem_τ, by simpa using hiℓ⟩, hpos_lt_i⟩, by simpa using hiy⟩,
            Fin.ext rfl⟩)
    rw [hun, Finset.card_union_of_disjoint hd, hA₁, hA₂]
  dsimp only [L_add] at hlt_card hgt_card hrot
  rw [hlt_card, hgt_card] at hrot
  dsimp only [K, q, pos, τ] at hrot ⊢
  omega

/-- **Lemma 3.6**: $\gamma_{m+1,g,\ell}$ increments
`gGapLevelDenert g ℓ` by `c.val` on $\mathcal{Z}_{m+1,g,\ell}$. -/
theorem gapLevelDen_gammaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hZ : InDomainZ g ℓ hg hℓ hn π c) :
    (gammaMap g ℓ hg hℓ hn π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val := by
  rw [inDomainZ_iff] at hZ
  obtain ⟨x, hx, hcx⟩ := hZ
  rw [gammaMap_eq_gammaAt hg hℓ hn hx hcx]
  let θ := gammaStep2 π g ℓ hg hn x hx
  let τ := gammaStep3 π g ℓ hg hn x hx
  let τ' := gammaAt π g ℓ hg hn x hx
  have hsum : ∑ j ∈ τ'.gGapLevelExcedanceLetterPos g ℓ, (j.val + g) =
      (∑ i ∈ π.gGapLevelExcedanceLetterPos g ℓ, (i.val + g)) + π.gGapLevelExcedanceCount g ℓ := by
    dsimp only [τ']
    rw [gapLevelExcp_gammaAt π hg hn hx, gapLevelExcp_gammaStep3 π hg hn hx]
    exact sum_gapLevelExcp_gammaStep2 π hg hn hx
  have hnexc_τ : τ.gGapLevelNexcWord g ℓ = θ.gGapLevelNexcWord g ℓ := by
    rw [Perm.gGapLevelNexcWord_def, Perm.gGapLevelNexcWord_def, gapLevelExcp_gammaStep3 π hg hn hx]
    refine List.map_congr_left fun z hz ↦ ?_
    have hzN : z ∉ θ.gGapLevelExcedanceLetterPos g ℓ :=
      decide_eq_true_eq.mp (List.mem_filter.mp hz).2
    refine gammaStep3_apply_of_notMem_K π hg hn hx fun hzK ↦ hzN ?_
    have hzE := ((mem_gammaKList_iff π g ℓ hg hn x hx z).mp hzK).2
    change z ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) at hzE
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hzE ⊢; exact ⟨hzE.1, by omega⟩
  have hnexc_τ' : τ'.gGapLevelNexcWord g ℓ = τ.gGapLevelNexcWord g ℓ := by
    rw [Perm.gGapLevelNexcWord_def, Perm.gGapLevelNexcWord_def, gapLevelExcp_gammaAt π hg hn hx]
    refine List.map_congr_left fun z hz ↦ ?_
    exact gammaAt_apply_of_not_excp π hg hn hx (decide_eq_true_eq.mp (List.mem_filter.mp hz).2)
  have hnexc_θ := wordInvCount_nexc_gammaStep2 π hg hn hx
  have hexc_θ := wordInvCount_exc_gammaStep2 π hg hn hx
  have hexc_τ := wordInvCount_exc_gammaStep3 π hg hn hx
  have hexc_τ' := wordInvCount_exc_gammaAt π hg hℓ hn hx
  have hc := denLabel_val_prefixC_eq π hg hℓ hn hx
  dsimp only at hexc_τ hexc_τ' hc
  rw [← hcx]
  rw [Perm.gGapLevelDenert_eq_sum_add_wordInvCount,
    Perm.gGapLevelDenert_eq_sum_add_wordInvCount]
  change (∑ j ∈ τ'.gGapLevelExcedanceLetterPos g ℓ, (j.val + g)) +
      (τ'.gGapLevelExcWord g ℓ).wordInvCount +
      (τ'.gGapLevelNexcWord g ℓ).wordInvCount = _
  rw [hsum, hnexc_τ', hnexc_τ]
  dsimp only [θ, τ, τ'] at *
  omega

end GammaDenProof

end Papers.arxiv_2501_12083
