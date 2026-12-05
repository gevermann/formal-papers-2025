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

public import Papers.arxiv_2501_12083.BetaGen

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# The Map $\alpha_{n,g,\ell}$ for `arxiv-2501.12083`

This module constructs the injection $\alpha_{m+1,g,\ell}$ (`alphaAt`, `alphaMap`) from
`InDomainX g ℓ hg hℓ hn` into `InPermSet1 g ℓ hn` on `Fin (m + 1)`, proves Facts 1--5,
establishes Lemma 3.2 (`gapLevelExc_alphaMap`, `gapLevelDen_alphaMap`,
`gapLevelDen_add_alphaMap`) via a uniform level formula `alphaAt_gapLevelDen_level` for
`ℓ ≤ L ≤ g + ℓ`, proves Lemma 3.3 (`alphaMap_mem_inPermSet1`, `alphaMap_injOn`), and packages
the Section 4 `addLevelDenLabel` properties (`alphaMap_eq_alphaAt_addLevel`,
`alphaMap_spec_addLevel`).

## Main declarations

* `alphaAt`, `alphaAt_def`, `alphaMap`, `alphaMap_def`, `alphaMap_eq_alphaAt`,
  `alphaMap_eq_alphaAt_addLevel`: Step 1--2 construction of $\alpha_{m+1,g,\ell}$.
* `alphaAt_fact1`, `alphaAt_fact2`, `alphaAt_fact3`, `alphaAt_fact4`, `alphaAt_fact5`,
  `gapLevelExcp_add_alphaAt`, `gapLevelExcp_alphaAt`, `gapLevelExcl_add_alphaAt`: Facts 1--5 and
  excedance characterizations.
* `gapLevelExc_alphaMap`, `alphaAt_gapLevelDen_level`, `gapLevelDen_alphaMap`,
  `gapLevelDen_add_alphaMap`: Lemma 3.2.
* `alphaMap_mem_inPermSet1`, `alphaMap_injOn`: Lemma 3.3.
* `alphaMap_spec_addLevel`: Lemma 4.2.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L503--518: definition of $\alpha_{n,g,\ell}$.
  - L532--614: Facts 1--4 and
    Lemma 3.2.
  - L621--688: Fact 5 and Lemma 3.3.
  - L1549--1559: Lemma 4.2.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Construction and Evaluation of $\alpha_{m+1,g,\ell}$ -/

section AlphaDef

variable {m : ℕ}

/-- The permutation $\alpha_{m+1,g,\ell}(\pi, c)$ at an explicit index `x : Fin m`, defined as
`prefixPermMid π g ℓ hn (prefixA π g ℓ) x`. -/
noncomputable def alphaAt (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    Perm (Fin (m + 1)) :=
  prefixPermMid π g ℓ hn (prefixA π g ℓ) x

theorem alphaAt_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    alphaAt π g ℓ hn x = prefixPermMid π g ℓ hn (prefixA π g ℓ) x := by rfl

/-- The map $\alpha_{m+1,g,\ell} : \mathcal{X}_{m+1,g,\ell} \to \mathfrak{S}^{(1)}_{m+1,g,\ell}$
(totalized outside $\mathcal{X}_{m+1,g,\ell}$). -/
noncomputable def alphaMap (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
  if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixA π g ℓ then
    alphaAt π g ℓ hn ⟨x₀.val, hx.1⟩
  else 1

theorem alphaMap_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    alphaMap g ℓ hg hℓ hn π c =
      let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
      if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixA π g ℓ then
        alphaAt π g ℓ hn ⟨x₀.val, hx.1⟩
      else 1 := by rfl

theorem alphaMap_eq_alphaAt {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} {x : Fin m} (hx : x ∈ prefixA π g ℓ)
    (hcx : denLabel π g ℓ hg hℓ hn x.castSucc = c) :
    alphaMap g ℓ hg hℓ hn π c = alphaAt π g ℓ hn x := by
  have hx₀ : (denLabel π g ℓ hg hℓ hn).symm c = x.castSucc :=
    (Equiv.symm_apply_eq _).mpr hcx.symm
  have hlt_x : ((denLabel π g ℓ hg hℓ hn).symm c).val < m := by rw [hx₀]; exact x.isLt
  have hx_eq : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hlt_x⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  have hcond : ∃ hlt : ((denLabel π g ℓ hg hℓ hn).symm c).val < m,
      (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hlt⟩ : Fin m) ∈ prefixA π g ℓ :=
    ⟨hlt_x, hx_eq ▸ hx⟩
  rw [alphaMap_def, dite_eq_left hcond]
  have hxeq : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hcond.1⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  subst hxeq; rfl

/-- Section 4 agreement of `alphaMap` when `c` is given by `addLevelDenLabel`. -/
theorem alphaMap_eq_alphaAt_addLevel {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} {x : Fin m} (hx : x ∈ prefixA π g ℓ)
    (hcx : addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c) :
    alphaMap g ℓ hg hℓ hn π c = alphaAt π g ℓ hn x := by
  rw [addLevelDenLabel_eq_denLabel_of_mem_prefixA π hg hℓ hn hx] at hcx
  exact alphaMap_eq_alphaAt hg hℓ hn hx hcx

private lemma prefixA_val_lt (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ j ∈ prefixA π g ℓ, j.val + 1 < ℓ := fun j hj ↦
  ((mem_prefixA_iff π g ℓ j).mp hj).2

private lemma prefixA_castSucc_lt (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1)
    (hℓ : 1 ≤ ℓ) :
    ∀ j ∈ prefixA π g ℓ, j.castSucc < (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) := fun j hj ↦
  Fin.lt_def.mpr (by have := prefixA_val_lt π g ℓ j hj; dsimp; omega)

private lemma minAddLevelLetter_lt_shiftAddLevelVal_of_mem_prefixA (π : Perm (Fin m))
    {g ℓ : ℕ} {i : Fin m} (hi : i ∈ prefixA π g ℓ) :
    minAddLevelLetter π g ℓ < shiftAddLevelVal π g ℓ i := by
  have hiE := ((mem_prefixA_iff_excp_add π g ℓ i).mp hi).1
  have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
    (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
  rw [shiftAddLevelVal_def]
  exact minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ hvE

private lemma add_le_shiftAddLevelVal_of_mem_prefixA (π : Perm (Fin m)) {g ℓ : ℕ}
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i ∈ prefixA π g ℓ) :
    g + ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1 := by
  have hmin := add_le_minAddLevelLetter_val_succ π hn
  have hlt : (minAddLevelLetter π g ℓ).val < (shiftAddLevelVal π g ℓ i).val :=
    minAddLevelLetter_lt_shiftAddLevelVal_of_mem_prefixA π hi
  omega

/-- Evaluation of `alphaAt` at `x.castSucc`: equals `minAddLevelLetter π g ℓ`. -/
theorem alphaAt_apply_self (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    alphaAt π g ℓ hn x x.castSucc = minAddLevelLetter π g ℓ := by
  rw [alphaAt_def, prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_self (prefixA π g ℓ) ⟨ℓ - 1, by omega⟩
      (prefixA_castSucc_lt π hn hℓ) hx,
    Perm.insertMaxPerm_apply_self, minAddLevelLetter_def]

/-- Evaluation of `alphaAt` at `⟨ℓ - 1, _⟩`: equals `shiftAddLevelVal π g ℓ (prefixA.max')`. -/
theorem alphaAt_apply_level (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    alphaAt π g ℓ hn x ⟨ℓ - 1, by omega⟩ =
      shiftAddLevelVal π g ℓ ((prefixA π g ℓ).max' ⟨x, hx⟩) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hmax_lt := prefixA_castSucc_lt π hn hℓ _ (Finset.max'_mem (prefixA π g ℓ) ⟨x, hx⟩)
  rw [alphaAt_def, prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_level (prefixA π g ℓ) ℓ₀ (prefixA_castSucc_lt π hn hℓ) hx,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ _ hmax_lt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def]

/-- Evaluation of `alphaAt` at `i.castSucc` for `i ∈ prefixA π g ℓ` with `x < i`. -/
theorem alphaAt_apply_of_mem_gt (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {x i : Fin m} (hx : x ∈ prefixA π g ℓ) (hi : i ∈ prefixA π g ℓ) (hxi : x < i) :
    alphaAt π g ℓ hn x i.castSucc =
      shiftAddLevelVal π g ℓ
        (((prefixA π g ℓ).filter fun j ↦ j < i).max' ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let prev := ((prefixA π g ℓ).filter fun j ↦ j < i).max'
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  have hprev_mem : prev ∈ prefixA π g ℓ := (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  have hprev_lt := prefixA_castSucc_lt π hn hℓ prev hprev_mem
  rw [alphaAt_def, prefixPermMid_def, Perm.mul_apply, Perm.mul_apply,
    formPerm_prefixCycleList_apply_of_mem_gt (prefixA π g ℓ) ℓ₀ (prefixA_castSucc_lt π hn hℓ)
      hx hi hxi,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ prev hprev_lt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def]

/-- Evaluation of `alphaAt` at `i.castSucc` when `i.val + 1 < ℓ` and `¬ (i ∈ prefixA ∧ x ≤ i)`. -/
theorem alphaAt_apply_castSucc_of_lt_notMem (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1)
    {x i : Fin m} (hi_lt : i.val + 1 < ℓ) (hi : ¬ (i ∈ prefixA π g ℓ ∧ x ≤ i)) :
    alphaAt π g ℓ hn x i.castSucc = shiftAddLevelVal π g ℓ i := by
  rw [alphaAt_def]; exact prefixPermMid_apply_castSucc_of_lt_notMem hi_lt hi

/-- Evaluation of `alphaAt` at `i.succ` when `ℓ - 1 ≤ i.val`. -/
theorem alphaAt_apply_succ_of_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1)
    {x i : Fin m} (hi_ge : ℓ - 1 ≤ i.val) :
    alphaAt π g ℓ hn x i.succ = shiftAddLevelVal π g ℓ i := by
  rw [alphaAt_def]; exact prefixPermMid_apply_succ_of_ge (prefixA_val_lt π g ℓ) hi_ge

/-- Evaluation of `alphaAt` at `ℓ₀.succAbove i` when `¬ (i ∈ prefixA ∧ x ≤ i)`. -/
theorem alphaAt_apply_succAbove_of_not_cycle (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1)
    {x i : Fin m} (hi : ¬ (i ∈ prefixA π g ℓ ∧ x ≤ i)) :
    alphaAt π g ℓ hn x ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i) =
      shiftAddLevelVal π g ℓ i := by
  rw [alphaAt_def]
  exact prefixPermMid_apply_succAbove_of_not_cycle (prefixA_val_lt π g ℓ) hi

end AlphaDef

/-! ### Section 2: Facts 1--5 and Excedance Characterizations -/

section Facts

variable {m : ℕ}

/-- **Fact 1**: strictly left of `ℓ₀ = ⟨ℓ - 1, _⟩`, the `(g, g + ℓ)`-excedance places of
`σ = shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π` are `{i.castSucc | i ∈ prefixA}`. -/
theorem alphaAt_fact1 (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1) (i : Fin m)
    (hi : i.val + 1 < ℓ) :
    i.castSucc ∈ (shiftAddLevelCycle π g ℓ *
        Perm.insertMaxPerm ⟨ℓ - 1, by omega⟩ π).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ prefixA π g ℓ := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mul_apply,
    ← Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Perm.insertMaxPerm_apply_succAbove,
    ← shiftAddLevelVal_def, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Fin.val_castSucc,
    mem_excp_add_shiftAddLevelVal_iff π g ℓ i, mem_prefixA_iff_excp_add]
  exact ⟨fun h ↦ ⟨h, hi⟩, fun h ↦ h.1⟩

/-- **Fact 2**: weakly left of `ℓ₀`, the `(g, g + ℓ)`-excedance places of `alphaAt π g ℓ hn x`
are precisely `ℓ₀` together with `{i.castSucc | i ∈ prefixA π g ℓ}`. -/
theorem alphaAt_fact2 (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) (j : Fin (m + 1)) :
    (j.val ≤ ℓ - 1 ∧ j ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ)) ↔
      j = ⟨ℓ - 1, by omega⟩ ∨ ∃ i ∈ prefixA π g ℓ, i.castSucc = j := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hℓ₀_in : ℓ₀ ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, alphaAt_apply_level π hℓ hn hx]
    have hmax_mem := Finset.max'_mem (prefixA π g ℓ) ⟨x, hx⟩
    have hadd := add_le_shiftAddLevelVal_of_mem_prefixA π hn hmax_mem
    dsimp [ℓ₀]; omega
  rcases eq_or_ne j ℓ₀ with rfl | hjℓ
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by dsimp [ℓ₀]; omega, hℓ₀_in⟩⟩
  · constructor
    · rintro ⟨hj_le, hjE⟩
      have hj_lt : j.val + 1 < ℓ := by
        have hne : j.val ≠ ℓ - 1 := fun h ↦ hjℓ (Fin.ext h)
        omega
      let i : Fin m := ⟨j.val, by omega⟩
      have hieq : i.castSucc = j := Fin.ext rfl
      refine Or.inr ⟨i, ?_, hieq⟩
      rw [mem_prefixA_iff_excp_add]; refine ⟨?_, hj_lt⟩
      by_cases hiA : i ∈ prefixA π g ℓ
      · exact ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
      · rw [← hieq, Perm.mem_gGapLevelExcedanceLetterPos_iff,
          alphaAt_apply_castSucc_of_lt_notMem π hn hj_lt fun h ↦ hiA h.1, Fin.val_castSucc,
          mem_excp_add_shiftAddLevelVal_iff] at hjE
        exact hjE
    · rintro (rfl | ⟨i, hiA, rfl⟩)
      · exact absurd rfl hjℓ
      · have hilt := prefixA_val_lt π g ℓ i hiA
        refine ⟨by dsimp; omega, ?_⟩
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]
        rcases lt_trichotomy i x with hix | rfl | hxi
        · rw [alphaAt_apply_castSucc_of_lt_notMem π hn hilt fun h ↦ not_le_of_gt hix h.2,
            Fin.val_castSucc, mem_excp_add_shiftAddLevelVal_iff]
          exact ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
        · rw [alphaAt_apply_self π hℓ hn hx]
          have hmin := add_le_minAddLevelLetter_val_succ π hn
          dsimp; omega
        · rw [alphaAt_apply_of_mem_gt π hℓ hn hx hiA hxi]
          have hprev_mem := (Finset.mem_filter.mp (Finset.max'_mem
            ((prefixA π g ℓ).filter fun j ↦ j < i) ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩)).1
          have hadd := add_le_shiftAddLevelVal_of_mem_prefixA π hn hprev_mem
          dsimp; omega

/-- **Fact 3**: strictly left of `ℓ₀`, `alphaAt π g ℓ hn x` preserves both `(g, ℓ)`- and
`(g, g + ℓ)`-excedance places, and `ℓ₀` becomes a `(g, g + ℓ)`-excedance place. -/
theorem alphaAt_fact3 (π : Perm (Fin m)) {g ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    (∀ i : Fin m, i.val + 1 < ℓ →
      (i.castSucc ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ↔
        i ∈ π.gGapLevelExcedanceLetterPos g ℓ) ∧
      (i.castSucc ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
        i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ))) ∧
    (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ∈
      (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) := by
  have hℓ₀ := ((alphaAt_fact2 π hℓ hn hx ⟨ℓ - 1, by omega⟩).mpr (Or.inl rfl)).2
  refine ⟨fun i hi_lt ↦ ⟨?_, ?_⟩, hℓ₀⟩
  · by_cases hiA : i ∈ prefixA π g ℓ
    · have hi_add := ((alphaAt_fact2 π hℓ hn hx i.castSucc).mpr (Or.inr ⟨i, hiA, rfl⟩)).2
      have hi_ℓ : i.castSucc ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi_add ⊢; exact ⟨hi_add.1, by omega⟩
      have hi_π : i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
        have := ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢; exact ⟨this.1, by omega⟩
      simp [hi_ℓ, hi_π]
    · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
        alphaAt_apply_castSucc_of_lt_notMem π hn hi_lt fun h ↦ hiA h.1, Fin.val_castSucc,
        mem_excp_shiftAddLevelVal_iff]
  · by_cases hiA : i ∈ prefixA π g ℓ
    · have hi_add := ((alphaAt_fact2 π hℓ hn hx i.castSucc).mpr (Or.inr ⟨i, hiA, rfl⟩)).2
      have hi_π := ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
      simp [hi_add, hi_π]
    · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
        alphaAt_apply_castSucc_of_lt_notMem π hn hi_lt fun h ↦ hiA h.1, Fin.val_castSucc,
        mem_excp_add_shiftAddLevelVal_iff]

/-- **Fact 4**: for `ℓ - 1 ≤ i.val`, `i.succ` is a `(g, ℓ)`-excedance (and `(g, g + ℓ)`-excedance)
place of `alphaAt π g ℓ hn x` iff `i` is a `(g, ℓ)`-excedance (and `(g, g + ℓ)`-excedance) place
of `π`. -/
theorem alphaAt_fact4 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (x i : Fin m) (hi : ℓ - 1 ≤ i.val) :
    (i.succ ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ) ∧
    (i.succ ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  have h1 : i.succ ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
    rw [alphaAt_def]
    exact mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ (prefixA_val_lt π g ℓ) hi
  refine ⟨h1, ?_⟩
  rw [← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) _ (by simp; omega),
    ← mem_gapLevelExcp_level_of_ge hg hℓ le_rfl (by omega) π hi]
  exact h1

/-- Exact description of `(alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g L` uniformly for
`ℓ ≤ L ≤ g + ℓ`. -/
theorem gapLevelExcp_alphaAt_level (π : Perm (Fin m)) {g ℓ L : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) {x : Fin m}
    (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g L =
      insert ⟨ℓ - 1, by omega⟩
        ((π.gGapLevelExcedanceLetterPos g L).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  ext j; simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
  refine Fin.succAboveCases ℓ₀ ?_ ?_ j
  · have hℓ₀_add := (alphaAt_fact3 π hℓ hn hx).2
    have hℓ₀_L : ℓ₀ ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g L := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hℓ₀_add ⊢
      exact ⟨hℓ₀_add.1, le_trans hL₂ hℓ₀_add.2⟩
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hℓ₀_L⟩
  · intro i
    have hinj : (ℓ₀.succAbove i = ℓ₀ ∨ ∃ a ∈ π.gGapLevelExcedanceLetterPos g L,
        ℓ₀.succAbove a = ℓ₀.succAbove i) ↔ i ∈ π.gGapLevelExcedanceLetterPos g L := by
      refine ⟨?_, fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
      rintro (h | ⟨a, ha, heq⟩)
      · exact absurd h (ℓ₀.succAbove_ne i)
      · exact ℓ₀.succAbove_right_injective heq ▸ ha
    rw [hinj]
    rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt]
      have hi_lt : i.val + 1 < ℓ := by have : i.val < ℓ₀.val := hilt; dsimp [ℓ₀] at this; omega
      by_cases hiA : i ∈ prefixA π g ℓ
      · have hL : i.castSucc ∈ (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g L := by
          have := (alphaAt_fact3 π hℓ hn hx).1 i hi_lt |>.2.mpr
            ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢
          exact ⟨this.1, le_trans hL₂ this.2⟩
        have hπ : i ∈ π.gGapLevelExcedanceLetterPos g L := by
          have := ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢
          exact ⟨this.1, le_trans hL₂ this.2⟩
        simp [hL, hπ]
      · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
          alphaAt_apply_castSucc_of_lt_notMem π hn hi_lt fun h ↦ hiA h.1, Fin.val_castSucc]
        have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
          hiA ((mem_prefixA_iff_excp_add π g ℓ i).mpr ⟨hm, hi_lt⟩)
        rw [shiftAddLevelVal_of_not_excp π g ℓ hi_not_add, Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile]
      have hi_ge : ℓ - 1 ≤ i.val := hile
      rw [mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ _ (by simp; omega),
        mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π hi_ge]
      exact (alphaAt_fact4 π hg hℓ hn x i hi_ge).2

/-- Exact description of `(alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ)`. -/
theorem gapLevelExcp_add_alphaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) =
      insert ⟨ℓ - 1, by omega⟩
        ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) :=
  gapLevelExcp_alphaAt_level π hg hℓ hn (by omega) le_rfl hx

/-- Exact description of `(alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ`. -/
theorem gapLevelExcp_alphaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ =
      insert ⟨ℓ - 1, by omega⟩
        ((π.gGapLevelExcedanceLetterPos g ℓ).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) :=
  gapLevelExcp_alphaAt_level π hg hℓ hn le_rfl (by omega) hx

private lemma gapLevelExcl_add_shiftAddLevel_mul_insertMax (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
    (shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  dsimp only
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let σ := shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π
  let T := insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)
  have hσ_excp : σ.gGapLevelExcedanceLetterPos g (g + ℓ) =
      insert ℓ₀ ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).map ℓ₀.succAboveEmb) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    refine Fin.succAboveCases ℓ₀ ?_ ?_ j
    · have hmin := add_le_minAddLevelLetter_val_succ π hn
      have hℓ_in : ℓ₀ ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]; dsimp [σ]
        rw [Perm.insertMaxPerm_apply_self, ← minAddLevelLetter_def]
        dsimp [ℓ₀]; omega
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hℓ_in⟩
    · intro i
      have hinj : (ℓ₀.succAbove i = ℓ₀ ∨ ∃ a ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
          ℓ₀.succAbove a = ℓ₀.succAbove i) ↔ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        refine ⟨?_, fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
        rintro (h | ⟨a, ha, heq⟩)
        · exact absurd h (ℓ₀.succAbove_ne i)
        · exact ℓ₀.succAbove_right_injective heq ▸ ha
      rw [hinj, Perm.mem_gGapLevelExcedanceLetterPos_iff]
      have hval : σ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := by
        dsimp [σ]; rw [Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]
      rw [hval]
      rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
      · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Fin.val_castSucc]
        exact mem_excp_add_shiftAddLevelVal_iff π g ℓ i
      · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile, Fin.val_succ]
        have hi_ge : ℓ - 1 ≤ i.val := hile
        constructor
        · intro ⟨h1, h2⟩; exact (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mp ⟨by omega, h2⟩
        · intro hiE
          have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
            (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
          have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
            rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; omega
  have hpre : (σ.gGapLevelExcedanceLetterPos g (g + ℓ)).image σ =
      T.image (shiftAddLevelCycle π g ℓ) := by
    ext w; simp only [Finset.mem_image, hσ_excp, Finset.mem_insert, Finset.mem_map,
      Fin.succAboveEmb_apply, T]
    constructor
    · rintro ⟨j, rfl | ⟨i, hiE, rfl⟩, rfl⟩
      · exact ⟨Fin.last m, Or.inl rfl, by
          dsimp [σ]; rw [Perm.insertMaxPerm_apply_self]⟩
      · exact ⟨(π i).castSucc, Or.inr ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr
          ⟨i, hiE, rfl⟩, rfl⟩, by
          dsimp [σ]; rw [Perm.insertMaxPerm_apply_succAbove]⟩
    · rintro ⟨u, rfl | ⟨v, hvE, rfl⟩, rfl⟩
      · exact ⟨ℓ₀, Or.inl rfl, by dsimp [σ]; rw [Perm.insertMaxPerm_apply_self]⟩
      · obtain ⟨i, hiE, rfl⟩ := (Perm.mem_gGapLevelExcl_iff _ _ _ _).mp hvE
        exact ⟨ℓ₀.succAbove i, Or.inr ⟨i, hiE, rfl⟩, by
          dsimp [σ]; rw [Perm.insertMaxPerm_apply_succAbove]⟩
  rw [Perm.gGapLevelExcl_def, hpre, shiftAddLevelCycle_image_excl_add]

/-- **Fact 5**: `(alphaAt π g ℓ hn x).gGapLevelExcl g (g + ℓ)` equals
`insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)`. -/
theorem gapLevelExcl_add_alphaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let σ := shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π
  let P := (prefixCycleList (prefixA π g ℓ) x ℓ₀).formPerm
  let S := insert ℓ₀ ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).map ℓ₀.succAboveEmb)
  have hS_img : S.image P = S := by
    refine image_perm_eq_of_mapsTo P S fun j hj ↦ ?_
    by_cases hjP : j ∈ prefixCycleList (prefixA π g ℓ) x ℓ₀
    · have hPj : P j ∈ prefixCycleList (prefixA π g ℓ) x ℓ₀ :=
        (mem_formPerm_iff_of_nodup
          (nodup_prefixCycleList _ x ℓ₀ (prefixA_castSucc_lt π hn hℓ)) j).mpr hjP
      rw [mem_prefixCycleList_iff] at hPj
      rcases hPj with h | ⟨i, hiA, _, h⟩
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨i, ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1,
            Fin.succAbove_of_castSucc_lt ℓ₀ i (prefixA_castSucc_lt π hn hℓ i hiA)⟩)
    · rwa [formPerm_prefixCycleList_apply_of_notMem _ _ _ hjP]
  have hσ_excp : σ.gGapLevelExcedanceLetterPos g (g + ℓ) = S := by
    ext j; simp only [S, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    refine Fin.succAboveCases ℓ₀ ?_ ?_ j
    · have hmin := add_le_minAddLevelLetter_val_succ π hn
      have hℓ_in : ℓ₀ ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]; dsimp [σ]
        rw [Perm.insertMaxPerm_apply_self, ← minAddLevelLetter_def]
        dsimp [ℓ₀]; omega
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hℓ_in⟩
    · intro i
      have hinj : (ℓ₀.succAbove i = ℓ₀ ∨ ∃ a ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
          ℓ₀.succAbove a = ℓ₀.succAbove i) ↔ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        refine ⟨?_, fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
        rintro (h | ⟨a, ha, heq⟩)
        · exact absurd h (ℓ₀.succAbove_ne i)
        · exact ℓ₀.succAbove_right_injective heq ▸ ha
      rw [hinj, Perm.mem_gGapLevelExcedanceLetterPos_iff]
      have hval : σ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := by
        dsimp [σ]; rw [Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]
      rw [hval]
      rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
      · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Fin.val_castSucc]
        exact mem_excp_add_shiftAddLevelVal_iff π g ℓ i
      · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile, Fin.val_succ]
        have hi_ge : ℓ - 1 ≤ i.val := hile
        constructor
        · intro ⟨h1, h2⟩; exact (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mp ⟨by omega, h2⟩
        · intro hiE
          have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
            (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
          have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
            rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; omega
  have hτ_eq : alphaAt π g ℓ hn x = σ * P := by rw [alphaAt_def, prefixPermMid_def]
  rw [Perm.gGapLevelExcl_def, gapLevelExcp_add_alphaAt π hg hℓ hn hx]
  change S.image (alphaAt π g ℓ hn x) = _
  rw [hτ_eq, Perm.coe_mul, Finset.image_comp, hS_img, ← hσ_excp, ← Perm.gGapLevelExcl_def]
  exact gapLevelExcl_add_shiftAddLevel_mul_insertMax π hg hℓ hn

/-- Alias for `gapLevelExcl_add_alphaAt` as Fact 5. -/
theorem alphaAt_fact5 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) :=
  gapLevelExcl_add_alphaAt π hg hℓ hn hx

end Facts

/-! ### Section 3: Lemma 3.2 (Excedance Increment and Denert Additivity) -/

section Lemma32

variable {m : ℕ}

/-- **Lemma 3.2**: $\alpha_{m+1,g,\ell}$ increments
`gGapLevelExcedanceCount g ℓ` by `1` on $\mathcal{X}_{m+1,g,\ell}$. -/
theorem gapLevelExc_alphaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    (alphaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      π.gGapLevelExcedanceCount g ℓ + 1 := by
  rw [inDomainX_iff] at hX
  obtain ⟨x, hx, hcx⟩ := hX
  rw [alphaMap_eq_alphaAt hg hℓ hn hx hcx]
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  rw [Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos,
    Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos,
    gapLevelExcp_alphaAt π hg hℓ hn hx]
  have hℓ₀_not : ℓ₀ ∉ (π.gGapLevelExcedanceLetterPos g ℓ).map ℓ₀.succAboveEmb := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply]
    rintro ⟨i, _, hi⟩; exact ℓ₀.succAbove_ne i hi
  rw [Finset.filter_insert]
  split_ifs with hℓ₀
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hℓ₀_not (Finset.mem_filter.mp hm).1)]
    congr 1
    refine Finset.card_bij (fun j _ ↦ ⟨j.val - 1, by omega⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjM, hjℓ⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hiE, rfl⟩ := Finset.mem_map.mp hjM
      rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
      · rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i hlt,
          Fin.val_castSucc] at hjℓ
        have : i.val < ℓ₀.val := hlt; dsimp [ℓ₀] at this; omega
      · have hsucc : ℓ₀.succAboveEmb i = i.succ := by
          rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i hle]
        have hieq : (⟨(ℓ₀.succAboveEmb i).val - 1, by
            have := (ℓ₀.succAboveEmb i).isLt; omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp only; rw [hsucc, Fin.val_succ]; omega)
        rw [hieq]; exact Finset.mem_filter.mpr ⟨hiE, by
          have : ℓ₀.val ≤ i.val := hle; dsimp [ℓ₀] at this; omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hjM₁, hjℓ₁⟩ := Finset.mem_filter.mp hj₁
      obtain ⟨hjM₂, hjℓ₂⟩ := Finset.mem_filter.mp hj₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hjM₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hjM₂
      have hge1 : ℓ₀ ≤ i₁.castSucc := by
        by_contra hnot
        rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i₁ (not_le.mp hnot),
          Fin.val_castSucc] at hjℓ₁
        have : i₁.val < ℓ₀.val := not_le.mp hnot; dsimp [ℓ₀] at this; omega
      have hge2 : ℓ₀ ≤ i₂.castSucc := by
        by_contra hnot
        rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i₂ (not_le.mp hnot),
          Fin.val_castSucc] at hjℓ₂
        have : i₂.val < ℓ₀.val := not_le.mp hnot; dsimp [ℓ₀] at this; omega
      rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₁ hge1,
        Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₂ hge2]
      have hv := congrArg Fin.val heq
      rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₁ hge1,
        Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₂ hge2] at hv
      simp only [Fin.val_succ] at hv
      exact congrArg Fin.succ (Fin.ext (by omega))
    · intro i hi
      obtain ⟨hiE, hiℓ⟩ := Finset.mem_filter.mp hi
      have hle : ℓ₀ ≤ i.castSucc := Fin.le_def.mpr (by dsimp [ℓ₀]; omega)
      refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
          ⟨i, hiE, by
            rw [Fin.succAboveEmb_apply]; exact Fin.succAbove_of_le_castSucc ℓ₀ i hle⟩,
        by simp; omega⟩, Fin.ext (by simp)⟩
  · exfalso; dsimp [ℓ₀] at hℓ₀; omega

private lemma wordInvCount_nexc_alphaAt (π : Perm (Fin m)) {g ℓ L : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    ((alphaAt π g ℓ hn x).gGapLevelNexcWord g L).wordInvCount =
      (π.gGapLevelNexcWord g L).wordInvCount := by
  let τ := alphaAt π g ℓ hn x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hτ_excp := gapLevelExcp_alphaAt_level π hg hℓ hn hL₁ hL₂ hx
  have hτ_nexc : ∀ i : Fin m, i ∉ π.gGapLevelExcedanceLetterPos g L →
      ℓ₀.succAbove i ∉ τ.gGapLevelExcedanceLetterPos g L ∧
        τ (ℓ₀.succAbove i) = (π i).castSucc := by
    intro i hiN
    have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm
      exact hiN ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr
        ⟨hm.1, le_trans hL₂ hm.2⟩)
    have hiA : i ∉ prefixA π g ℓ := fun hm ↦
      hi_not_add ((mem_prefixA_iff_excp_add π g ℓ i).mp hm).1
    refine ⟨?_, ?_⟩
    · rw [show (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) = ℓ₀ from rfl] at hτ_excp
      rw [hτ_excp, Finset.mem_insert, Finset.mem_map]
      simp only [Fin.succAboveEmb_apply]
      rintro (heq | ⟨k, hk, hkeq⟩)
      · exact ℓ₀.succAbove_ne i heq
      · exact hiN (ℓ₀.succAbove_right_injective hkeq ▸ hk)
    · rw [alphaAt_apply_succAbove_of_not_cycle π hn fun h ↦ hiA h.1,
        shiftAddLevelVal_of_not_excp π g ℓ hi_not_add]
  rw [wordInvCount_gapLevelNexcWord_eq_card, wordInvCount_gapLevelNexcWord_eq_card]
  refine (Finset.card_bij (fun p _ ↦ (ℓ₀.succAbove p.1, ℓ₀.succAbove p.2))
    (fun p hp ↦ by
      obtain ⟨hp12, hp1N, hp2N, hpval⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.strictMono_succAbove ℓ₀ hp12,
        (hτ_nexc p.1 hp1N).1, (hτ_nexc p.2 hp2N).1, ?_⟩
      rw [(hτ_nexc p.1 hp1N).2, (hτ_nexc p.2 hp2N).2, Fin.castSucc_lt_castSucc_iff]
      exact hpval)
    (fun _ _ _ _ h ↦ Prod.ext (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).1)
      (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).2))
    (fun q hq ↦ by
      obtain ⟨hq12, hq1N, hq2N, hqval⟩ := (Finset.mem_filter.mp hq).2
      have hq1_ne : q.1 ≠ ℓ₀ := fun heq ↦ hq1N (by
        rw [hτ_excp, heq]; exact Finset.mem_insert_self _ _)
      have hq2_ne : q.2 ≠ ℓ₀ := fun heq ↦ hq2N (by
        rw [hτ_excp, heq]; exact Finset.mem_insert_self _ _)
      obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hq1_ne
      obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hq2_ne
      have hi1N : i₁ ∉ π.gGapLevelExcedanceLetterPos g L := fun hm ↦ hq1N (by
        rw [hτ_excp]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i₁, hm, hi₁⟩))
      have hi2N : i₂ ∉ π.gGapLevelExcedanceLetterPos g L := fun hm ↦ hq2N (by
        rw [hτ_excp]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i₂, hm, hi₂⟩))
      have hi12 : i₁ < i₂ := (Fin.strictMono_succAbove ℓ₀).lt_iff_lt.mp (by rwa [hi₁, hi₂])
      have hval : π i₂ < π i₁ := by
        rw [← Fin.castSucc_lt_castSucc_iff, ← (hτ_nexc i₁ hi1N).2, ← (hτ_nexc i₂ hi2N).2,
          hi₁, hi₂]
        exact hqval
      exact ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi12, hi1N, hi2N, hval⟩,
        Prod.ext hi₁ hi₂⟩)).symm

private lemma wordInvCount_exc_alphaAt (π : Perm (Fin m)) {g ℓ L : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    {x : Fin m} (hx : x ∈ prefixA π g ℓ) :
    ((alphaAt π g ℓ hn x).gGapLevelExcWord g L).wordInvCount =
      (π.gGapLevelExcWord g L).wordInvCount + ((prefixA π g ℓ).filter fun j ↦ j < x).card := by
  let τ := alphaAt π g ℓ hn x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let A := prefixA π g ℓ
  let S₀ := π.gGapLevelExcedanceLetterPos g L
  let S₀_hi := π.gGapLevelExcedanceLetterPos g (g + ℓ)
  let S₀_lo := S₀.filter fun i ↦ i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ)
  let S_hi' := insert ℓ₀ (S₀_hi.map ℓ₀.succAboveEmb)
  let S_lo := S₀_lo.map Fin.castSuccEmb
  have hS₀_lo_lt : ∀ i ∈ S₀_lo, i.val + 1 < ℓ ∧ i ∉ A := fun i hi ↦ by
    obtain ⟨hiL, hiN⟩ := Finset.mem_filter.mp hi
    have hi_lt : i.val + 1 < ℓ := by
      by_contra hnot
      exact hiN ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π (by omega)).mp hiL)
    exact ⟨hi_lt, fun hm ↦ hiN ((mem_prefixA_iff_excp_add π g ℓ i).mp hm).1⟩
  have hS_τ_eq : τ.gGapLevelExcedanceLetterPos g L = S_lo ∪ S_hi' := by
    rw [gapLevelExcp_alphaAt_level π hg hℓ hn hL₁ hL₂ hx]
    ext j; simp only [S_lo, S_hi', S₀_lo, S₀_hi, S₀, Finset.mem_union, Finset.mem_insert,
      Finset.mem_map, Finset.mem_filter, Fin.succAboveEmb_apply]
    constructor
    · rintro (rfl | ⟨i, hiL, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · by_cases hi_add : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
        · exact Or.inr (Or.inr ⟨i, hi_add, rfl⟩)
        · have hi_lt : i.val + 1 < ℓ := by
            by_contra hnot
            exact hi_add ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π (by omega)).mp hiL)
          have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
          exact Or.inl ⟨i, ⟨hiL, hi_add⟩,
            (Fin.castSuccEmb_apply i).trans (Fin.succAbove_of_castSucc_lt ℓ₀ i hilt).symm⟩
    · rintro (⟨i, ⟨hiL, hiN⟩, rfl⟩ | rfl | ⟨i, hi_add, rfl⟩)
      · have hi_lt : i.val + 1 < ℓ := by
          by_contra hnot
          exact hiN ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π (by omega)).mp hiL)
        have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
        exact Or.inr ⟨i, hiL, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩
      · exact Or.inl rfl
      · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi_add
        exact Or.inr ⟨i, (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr
          ⟨hi_add.1, le_trans hL₂ hi_add.2⟩, rfl⟩
  have hS_disj : Disjoint S_lo S_hi' := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj1
    have hilt : i.castSucc < ℓ₀ :=
      Fin.lt_def.mpr (by have := (hS₀_lo_lt i hi).1; dsimp [ℓ₀]; omega)
    rcases Finset.mem_insert.mp hj2 with h | hm
    · exact hilt.ne h
    · obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
      rw [Fin.succAboveEmb_apply, Fin.castSuccEmb_apply,
        ← Fin.succAbove_of_castSucc_lt ℓ₀ i hilt] at hkeq
      have := ℓ₀.succAbove_right_injective hkeq; subst this
      exact (Finset.mem_filter.mp hi).2 hk
  let σ := shiftAddLevelVal π g ℓ
  have hσ_lo : ∀ i ∈ S₀_lo, σ i = (π i).castSucc ∧ τ i.castSucc = (π i).castSucc ∧
      τ i.castSucc < minAddLevelLetter π g ℓ := fun i hi ↦ by
    obtain ⟨hiL, hiN⟩ := Finset.mem_filter.mp hi
    have hval : σ i = (π i).castSucc := shiftAddLevelVal_of_not_excp π g ℓ hiN
    have hτv : τ i.castSucc = (π i).castSucc := by
      rw [alphaAt_apply_castSucc_of_lt_notMem π hn (hS₀_lo_lt i hi).1
        fun h ↦ (hS₀_lo_lt i hi).2 h.1]
      exact hval
    have hmin := add_le_minAddLevelLetter_val_succ π hn
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiN
    have hiL' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g L i).mp hiL
    have hlt_val : (π i).val + 1 < g + ℓ := by omega
    exact ⟨hval, hτv, Fin.lt_def.mpr (by rw [hτv, Fin.val_castSucc]; omega)⟩
  have hσ_hi : ∀ i ∈ S₀_hi, minAddLevelLetter π g ℓ < σ i := fun i hi ↦ by
    have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
      (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi, rfl⟩
    dsimp [σ]; rw [shiftAddLevelVal_def]
    exact minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
  have hτ_hi : ∀ v ∈ S_hi', minAddLevelLetter π g ℓ ≤ τ v ∧
      (τ v = minAddLevelLetter π g ℓ ↔ v = x.castSucc) := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hm
    · have hmax := Finset.max'_mem A ⟨x, hx⟩
      have hlt := minAddLevelLetter_lt_shiftAddLevelVal_of_mem_prefixA π hmax
      rw [alphaAt_apply_level π hℓ hn hx]
      exact ⟨hlt.le, ⟨fun h ↦ absurd h hlt.ne', fun heq ↦ by
        have hv' := congrArg Fin.val heq; have := prefixA_val_lt π g ℓ x hx
        dsimp [ℓ₀] at hv'; omega⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      rw [Fin.succAboveEmb_apply]
      by_cases hix : i ∈ A ∧ x ≤ i
      · have hilt := prefixA_castSucc_lt π hn hℓ i hix.1
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt]
        rcases eq_or_lt_of_le hix.2 with rfl | hlt
        · rw [alphaAt_apply_self π hℓ hn hx]
          exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
        · rw [alphaAt_apply_of_mem_gt π hℓ hn hx hix.1 hlt]
          have hprev := (Finset.mem_filter.mp (Finset.max'_mem
            ((prefixA π g ℓ).filter fun j ↦ j < i) ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩)).1
          have hlt_m := minAddLevelLetter_lt_shiftAddLevelVal_of_mem_prefixA π hprev
          exact ⟨hlt_m.le, ⟨fun h ↦ absurd h hlt_m.ne', fun heq ↦ absurd
            (Fin.castSucc_inj.mp heq) hlt.ne'⟩⟩
      · rw [alphaAt_apply_succAbove_of_not_cycle π hn hix]
        have hlt_m := hσ_hi i hi
        exact ⟨hlt_m.le, ⟨fun h ↦ absurd h hlt_m.ne', fun heq ↦ by
          rw [← Fin.succAbove_of_castSucc_lt ℓ₀ x (prefixA_castSucc_lt π hn hℓ x hx)] at heq
          have hix_eq : i = x := ℓ₀.succAbove_right_injective heq
          exact absurd hix_eq fun h ↦ hix ⟨h ▸ hx, le_of_eq h.symm⟩⟩⟩
  let Iτ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ τ.gGapLevelExcedanceLetterPos g L ∧
      p.2 ∈ τ.gGapLevelExcedanceLetterPos g L ∧ τ p.2 < τ p.1
  let Iπ := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∈ S₀ ∧ π p.2 < π p.1
  let Iσ := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ S₀ ∧ p.2 ∈ S₀ ∧ σ p.2 < σ p.1
  have hIπ_eq : Iπ.card = Iσ.card := by
    congr 1; ext p; simp only [Iπ, Iσ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun h12 ↦ and_congr_right fun hp1 ↦ and_congr_right fun hp2 ↦ ?_
    have hexcl : ∀ i ∈ S₀, π i ∈ π.gGapLevelExcl g ℓ := fun i hi ↦ by
      rw [Perm.mem_gGapLevelExcl_iff]; refine ⟨i, ?_, rfl⟩
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢
      exact ⟨hi.1, le_trans hL₁ hi.2⟩
    constructor
    · intro hlt
      dsimp [σ]; rw [shiftAddLevelVal_def, shiftAddLevelVal_def]
      exact shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ (hexcl p.2 hp2) _ (hexcl p.1 hp1) hlt
    · intro hlt; by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt'
      · exact h12.ne (π.injective heq)
      · dsimp [σ] at hlt; rw [shiftAddLevelVal_def, shiftAddLevelVal_def] at hlt
        exact lt_asymm hlt
          (shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ (hexcl p.1 hp1) _
            (hexcl p.2 hp2) hlt')
  let Bτ_ll := Iτ.filter fun p ↦ p.1 ∈ S_lo ∧ p.2 ∈ S_lo
  let Bτ_hl := Iτ.filter fun p ↦ p.1 ∈ S_hi' ∧ p.2 ∈ S_lo
  let Bτ_hh := Iτ.filter fun p ↦ p.1 ∈ S_hi' ∧ p.2 ∈ S_hi'
  let Bσ_ll := Iσ.filter fun p ↦ p.1 ∈ S₀_lo ∧ p.2 ∈ S₀_lo
  let Bσ_hl := Iσ.filter fun p ↦ p.1 ∈ S₀_hi ∧ p.2 ∈ S₀_lo
  let Bσ_hh := Iσ.filter fun p ↦ p.1 ∈ S₀_hi ∧ p.2 ∈ S₀_hi
  have hIτ_split : Iτ.card = Bτ_ll.card + Bτ_hl.card + Bτ_hh.card := by
    have hd12 : Disjoint Bτ_ll Bτ_hl := Finset.disjoint_left.mpr fun p h1 h2 ↦
      Finset.disjoint_left.mp hS_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hd13 : Disjoint Bτ_ll Bτ_hh := Finset.disjoint_left.mpr fun p h1 h3 ↦
      Finset.disjoint_left.mp hS_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2.1
    have hd23 : Disjoint Bτ_hl Bτ_hh := Finset.disjoint_left.mpr fun p h2 h3 ↦
      Finset.disjoint_left.mp hS_disj (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2.2
    have hun : Iτ = Bτ_ll ∪ Bτ_hl ∪ Bτ_hh := by
      ext p; simp only [Bτ_ll, Bτ_hl, Bτ_hh, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hp' := hp; simp only [Iτ, Finset.mem_filter, Finset.mem_univ, true_and, hS_τ_eq,
          Finset.mem_union] at hp'
        rcases hp'.2.1 with h1L | h1H
        · rcases hp'.2.2.1 with h2L | h2H
          · exact Or.inl (Or.inl ⟨hp, h1L, h2L⟩)
          · exfalso
            obtain ⟨i, hi, h1eq⟩ := Finset.mem_map.mp h1L
            rw [Fin.castSuccEmb_apply] at h1eq
            have hlt_p := hp'.2.2.2; rw [← h1eq] at hlt_p
            exact lt_asymm hlt_p (lt_of_lt_of_le (hσ_lo i hi).2.2 (hτ_hi p.2 h2H).1)
        · rcases hp'.2.2.1 with h2L | h2H
          · exact Or.inl (Or.inr ⟨hp, h1H, h2L⟩)
          · exact Or.inr ⟨hp, h1H, h2H⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  have hIσ_split : Iσ.card = Bσ_ll.card + Bσ_hl.card + Bσ_hh.card := by
    have hS₀_disj : Disjoint S₀_lo S₀_hi := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (Finset.mem_filter.mp h1).2 h2
    have hd12 : Disjoint Bσ_ll Bσ_hl := Finset.disjoint_left.mpr fun p h1 h2 ↦
      Finset.disjoint_left.mp hS₀_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hd13 : Disjoint Bσ_ll Bσ_hh := Finset.disjoint_left.mpr fun p h1 h3 ↦
      Finset.disjoint_left.mp hS₀_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2.1
    have hd23 : Disjoint Bσ_hl Bσ_hh := Finset.disjoint_left.mpr fun p h2 h3 ↦
      Finset.disjoint_left.mp hS₀_disj (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2.2
    have hun : Iσ = Bσ_ll ∪ Bσ_hl ∪ Bσ_hh := by
      ext p; simp only [Bσ_ll, Bσ_hl, Bσ_hh, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hp' := hp; simp only [Iσ, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
        by_cases h1H : p.1 ∈ S₀_hi
        · by_cases h2H : p.2 ∈ S₀_hi
          · exact Or.inr ⟨hp, h1H, h2H⟩
          · exact Or.inl (Or.inr ⟨hp, h1H, Finset.mem_filter.mpr ⟨hp'.2.2.1, h2H⟩⟩)
        · have h1L : p.1 ∈ S₀_lo := Finset.mem_filter.mpr ⟨hp'.2.1, h1H⟩
          by_cases h2H : p.2 ∈ S₀_hi
          · exfalso
            have hlt1 : σ p.1 < minAddLevelLetter π g ℓ := by
              rw [(hσ_lo p.1 h1L).1, ← (hσ_lo p.1 h1L).2.1]
              exact (hσ_lo p.1 h1L).2.2
            exact lt_asymm hp'.2.2.2 (lt_trans hlt1 (hσ_hi p.2 h2H))
          · exact Or.inl (Or.inl ⟨hp, h1L, Finset.mem_filter.mpr ⟨hp'.2.2.1, h2H⟩⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  have hll : Bτ_ll.card = Bσ_ll.card := by
    refine (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc))
      (fun p hp ↦ by
        obtain ⟨hpI, h1, h2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, h12, hp1, hp2, hval⟩ := Finset.mem_filter.mp hpI
        have hτ1 : τ p.1.castSucc = σ p.1 := by
          rw [(hσ_lo p.1 h1).2.1, (hσ_lo p.1 h1).1]
        have hτ2 : τ p.2.castSucc = σ p.2 := by
          rw [(hσ_lo p.2 h2).2.1, (hσ_lo p.2 h2).1]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mpr h12,
          hS_τ_eq ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p.1, h1, rfl⟩),
          hS_τ_eq ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p.2, h2, rfl⟩),
          by rwa [hτ1, hτ2]⟩, Finset.mem_map.mpr ⟨p.1, h1, rfl⟩,
          Finset.mem_map.mpr ⟨p.2, h2, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_inj.mp (Prod.ext_iff.mp h).1)
        (Fin.castSucc_inj.mp (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        obtain ⟨hqI, h1, h2⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, h12, _, _, hval⟩ := Finset.mem_filter.mp hqI
        obtain ⟨i₁, hi₁, h1eq⟩ := Finset.mem_map.mp h1
        obtain ⟨i₂, hi₂, h2eq⟩ := Finset.mem_map.mp h2
        rw [Fin.castSuccEmb_apply] at h1eq h2eq
        have hσ1 : σ i₁ = τ i₁.castSucc := by
          rw [(hσ_lo i₁ hi₁).1, (hσ_lo i₁ hi₁).2.1]
        have hσ2 : σ i₂ = τ i₂.castSucc := by
          rw [(hσ_lo i₂ hi₂).1, (hσ_lo i₂ hi₂).2.1]
        exact ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mp (h1eq ▸ h2eq ▸ h12), (Finset.mem_filter.mp hi₁).1,
          (Finset.mem_filter.mp hi₂).1, by rwa [hσ1, hσ2, h1eq, h2eq]⟩, hi₁, hi₂⟩,
          Prod.ext h1eq h2eq⟩)).symm
  have hhl : Bτ_hl.card = Bσ_hl.card := by
    refine (Finset.card_bij (fun p _ ↦ (ℓ₀.succAbove p.1, p.2.castSucc))
      (fun p hp ↦ by
        obtain ⟨hpI, h1, h2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, h12, _, _, _⟩ := Finset.mem_filter.mp hpI
        have hp1τ : ℓ₀.succAbove p.1 ∈ S_hi' := Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨p.1, h1, rfl⟩)
        have hp2τ : p.2.castSucc ∈ S_lo := Finset.mem_map.mpr ⟨p.2, h2, rfl⟩
        have h2lt : p.2.castSucc < ℓ₀ :=
          Fin.lt_def.mpr (by have := (hS₀_lo_lt p.2 h2).1; dsimp [ℓ₀]; omega)
        have hlt' : ℓ₀.succAbove p.1 < p.2.castSucc := by
          have hp1lt : p.1.castSucc < ℓ₀ :=
            lt_trans (Fin.castSucc_lt_castSucc_iff.mpr h12) h2lt
          rwa [Fin.succAbove_of_castSucc_lt ℓ₀ p.1 hp1lt, Fin.castSucc_lt_castSucc_iff]
        have hval : τ p.2.castSucc < τ (ℓ₀.succAbove p.1) :=
          lt_of_lt_of_le (hσ_lo p.2 h2).2.2 (hτ_hi _ hp1τ).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt',
          hS_τ_eq ▸ Finset.mem_union_right _ hp1τ, hS_τ_eq ▸ Finset.mem_union_left _ hp2τ,
          hval⟩, hp1τ, hp2τ⟩)
      (fun _ _ _ _ h ↦ Prod.ext (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).1)
        (Fin.castSucc_inj.mp (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        obtain ⟨hqI, h1, h2⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, h12, _, _, _⟩ := Finset.mem_filter.mp hqI
        obtain ⟨i₂, hi₂, h2eq⟩ := Finset.mem_map.mp h2
        rw [Fin.castSuccEmb_apply] at h2eq
        have h2lt : i₂.castSucc < ℓ₀ :=
          Fin.lt_def.mpr (by have := (hS₀_lo_lt i₂ hi₂).1; dsimp [ℓ₀]; omega)
        have h1ne : q.1 ≠ ℓ₀ := (lt_trans h12 (h2eq ▸ h2lt)).ne
        rcases Finset.mem_insert.mp h1 with h1eq | hm
        · exact absurd h1eq h1ne
        · obtain ⟨i₁, hi₁, h1eq⟩ := Finset.mem_map.mp hm
          rw [Fin.succAboveEmb_apply] at h1eq
          have hi12 : i₁ < i₂ := by
            have hlt1 : ℓ₀.succAbove i₁ < i₂.castSucc := by rw [h1eq, h2eq]; exact h12
            by_contra hnot
            rcases lt_or_ge i₁.castSucc ℓ₀ with hlt_1 | hle_1
            · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i₁ hlt_1,
                Fin.castSucc_lt_castSucc_iff] at hlt1
              exact hnot hlt1
            · rw [Fin.succAbove_of_le_castSucc ℓ₀ i₁ hle_1] at hlt1
              exact lt_asymm
                (lt_of_lt_of_le h2lt (le_trans hle_1 (Fin.castSucc_le_succ i₁))) hlt1
          have hi1L : i₁ ∈ S₀ := by
            rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi₁ ⊢
            exact ⟨hi₁.1, le_trans hL₂ hi₁.2⟩
          have hσ_val : σ i₂ < σ i₁ := by
            have h1' : σ i₂ < minAddLevelLetter π g ℓ := by
              rw [(hσ_lo i₂ hi₂).1, ← (hσ_lo i₂ hi₂).2.1]
              exact (hσ_lo i₂ hi₂).2.2
            exact lt_trans h1' (hσ_hi i₁ hi₁)
          exact ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi12,
            hi1L, (Finset.mem_filter.mp hi₂).1, hσ_val⟩, hi₁, hi₂⟩,
            Prod.ext h1eq h2eq⟩)).symm
  let Bτ_hh_ne := Bτ_hh.filter fun p ↦ p.1 ≠ x.castSucc ∧ p.2 ≠ x.castSucc
  let Bτ_hh_x := Bτ_hh.filter fun p ↦ p.2 = x.castSucc
  have hBτ_hh_split : Bτ_hh.card = Bτ_hh_ne.card + Bτ_hh_x.card := by
    have hd : Disjoint Bτ_hh_ne Bτ_hh_x := Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
    have hun : Bτ_hh = Bτ_hh_ne ∪ Bτ_hh_x := by
      ext p; simp only [Bτ_hh_ne, Bτ_hh_x, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h2 : p.2 = x.castSucc
        · exact Or.inr ⟨hp, h2⟩
        · by_cases h1 : p.1 = x.castSucc
          · exfalso
            have hp' := (Finset.mem_filter.mp hp).1
            have h2H := (Finset.mem_filter.mp hp).2.2
            have hval := (Finset.mem_filter.mp hp').2.2.2.2
            rw [h1, alphaAt_apply_self π hℓ hn hx] at hval
            exact not_le_of_gt hval (hτ_hi p.2 h2H).1
          · exact Or.inl ⟨hp, h1, h2⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hun, Finset.card_union_of_disjoint hd]
  have hx_mem_S : x.castSucc ∈ S_hi' := Finset.mem_insert_of_mem (Finset.mem_map.mpr
    ⟨x, ((mem_prefixA_iff_excp_add π g ℓ x).mp hx).1,
      Fin.succAbove_of_castSucc_lt ℓ₀ x (prefixA_castSucc_lt π hn hℓ x hx)⟩)
  have hBτ_hh_x_eq : Bτ_hh_x.card = (A.filter fun j ↦ j < x).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ (j.castSucc, x.castSucc))
      (fun j hj ↦ by
        obtain ⟨hjA, hjx⟩ := Finset.mem_filter.mp hj
        have hj_mem : j.castSucc ∈ S_hi' := Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨j, ((mem_prefixA_iff_excp_add π g ℓ j).mp hjA).1,
            Fin.succAbove_of_castSucc_lt ℓ₀ j (prefixA_castSucc_lt π hn hℓ j hjA)⟩)
        have hlt_min : τ x.castSucc < τ j.castSucc := by
          rw [alphaAt_apply_self π hℓ hn hx]
          exact lt_of_le_of_ne (hτ_hi j.castSucc hj_mem).1
            (fun h ↦ hjx.ne (Fin.castSucc_inj.mp ((hτ_hi j.castSucc hj_mem).2.mp h.symm)))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hjx,
            hS_τ_eq ▸ Finset.mem_union_right _ hj_mem,
            hS_τ_eq ▸ Finset.mem_union_right _ hx_mem_S, hlt_min⟩, hj_mem, hx_mem_S⟩, rfl⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (Prod.ext_iff.mp h).1)
      (fun q hq ↦ by
        obtain ⟨hqB, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqI, hq1H, _⟩ := Finset.mem_filter.mp hqB
        obtain ⟨_, hq12, _, _, _⟩ := Finset.mem_filter.mp hqI
        rw [hq2] at hq12
        have hlt_ℓ : q.1.val + 1 < ℓ := by
          have hx_lt := prefixA_val_lt π g ℓ x hx
          have : q.1.val < x.val := hq12
          omega
        let j : Fin m := ⟨q.1.val, by omega⟩
        have hjeq : j.castSucc = q.1 := Fin.ext rfl
        have hj_add : j ∈ S₀_hi := by
          rcases Finset.mem_insert.mp hq1H with h | hm
          · rw [h] at hlt_ℓ; dsimp [ℓ₀] at hlt_ℓ; omega
          · obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
            have hk_lt : k.castSucc < ℓ₀ := by
              by_contra hnot
              have hle : ℓ₀ ≤ k.castSucc := not_lt.mp hnot
              rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ k hle] at hkeq
              have hv := congrArg Fin.val hkeq
              have hle' : ℓ - 1 ≤ k.val := hle
              simp only [Fin.val_succ] at hv; omega
            rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ k hk_lt] at hkeq
            have hkj : k = j := Fin.castSucc_inj.mp (hkeq.trans hjeq.symm)
            exact hkj ▸ hk
        have hjA : j ∈ A := (mem_prefixA_iff_excp_add π g ℓ j).mpr ⟨hj_add, hlt_ℓ⟩
        have hjx : j < x := Fin.castSucc_lt_castSucc_iff.mp (hjeq.symm ▸ hq12)
        exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hjx⟩, Prod.ext hjeq hq2.symm⟩)
  let f_pos (i : Fin m) : Fin (m + 1) :=
    if i ∈ A ∧ x ≤ i then
      if hne : (A.filter fun j ↦ i < j).Nonempty then
        ((A.filter fun j ↦ i < j).min' hne).castSucc
      else ℓ₀
    else ℓ₀.succAbove i
  have hf_mem : ∀ i ∈ S₀_hi,
      f_pos i ∈ S_hi' ∧ f_pos i ≠ x.castSucc ∧ τ (f_pos i) = σ i := by
    intro i hi
    dsimp only [f_pos]
    split_ifs with hix hne
    · let nxt := (A.filter fun j ↦ i < j).min' hne
      have hnxtA : nxt ∈ A := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
      have hi_lt_nxt : i < nxt := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hx_lt_nxt : x < nxt := lt_of_le_of_lt hix.2 hi_lt_nxt
      have hprev_eq : (A.filter fun j ↦ j < nxt).max'
          ⟨x, Finset.mem_filter.mpr ⟨hx, hx_lt_nxt⟩⟩ = i := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun w hw ↦ ?_
          obtain ⟨hwA, hwnxt⟩ := Finset.mem_filter.mp hw
          by_contra hnot
          exact not_lt_of_ge
            (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwA, lt_of_not_ge hnot⟩)) hwnxt
        · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hix.1, hi_lt_nxt⟩)
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨nxt, ((mem_prefixA_iff_excp_add π g ℓ nxt).mp hnxtA).1,
            Fin.succAbove_of_castSucc_lt ℓ₀ nxt (prefixA_castSucc_lt π hn hℓ nxt hnxtA)⟩),
        fun heq ↦ hx_lt_nxt.ne' (Fin.castSucc_inj.mp heq), ?_⟩
      rw [alphaAt_apply_of_mem_gt π hℓ hn hx hnxtA hx_lt_nxt, hprev_eq]
    · have hmax_eq : A.max' ⟨x, hx⟩ = i := le_antisymm (by
        by_contra hlt; exact hne ⟨A.max' ⟨x, hx⟩, Finset.mem_filter.mpr
          ⟨Finset.max'_mem A ⟨x, hx⟩, lt_of_not_ge hlt⟩⟩) (Finset.le_max' A i hix.1)
      refine ⟨Finset.mem_insert_self _ _, fun heq ↦ ?_, ?_⟩
      · have hv := congrArg Fin.val heq
        have := prefixA_val_lt π g ℓ x hx; dsimp [ℓ₀] at hv; omega
      · rw [alphaAt_apply_level π hℓ hn hx, hmax_eq]
    · refine ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩), fun heq ↦ ?_, ?_⟩
      · rw [← Fin.succAbove_of_castSucc_lt ℓ₀ x (prefixA_castSucc_lt π hn hℓ x hx)] at heq
        have := ℓ₀.succAbove_right_injective heq; subst this; exact hix ⟨hx, le_rfl⟩
      · exact alphaAt_apply_succAbove_of_not_cycle π hn hix
  have hf_strict : ∀ a ∈ S₀_hi, ∀ b ∈ S₀_hi, a < b → f_pos a < f_pos b := by
    intro a ha b hb hab
    have hlt_of_ge : ∀ {u v : Fin m}, u ∈ A → ℓ₀ ≤ v.castSucc → u.castSucc < v.succ :=
      fun {u v} hu hv ↦ by
        have h1 : u.val + 1 < ℓ := prefixA_val_lt π g ℓ u hu
        have h2 : ℓ - 1 ≤ v.val := hv
        exact Fin.lt_def.mpr (by simp; omega)
    have hlt_of_not_ge : ∀ {u v : Fin m}, ¬ (u ∈ A ∧ x ≤ u) → v ∈ A → u < v →
        ℓ₀.succAbove u < v.castSucc := fun {u v} _ hv huv ↦ by
      have hvℓ : v.val + 1 < ℓ := prefixA_val_lt π g ℓ v hv
      have hu_lt : u.castSucc < ℓ₀ :=
        Fin.lt_def.mpr (by dsimp [ℓ₀]; have : u.val < v.val := huv; omega)
      rw [Fin.succAbove_of_castSucc_lt ℓ₀ u hu_lt, Fin.castSucc_lt_castSucc_iff]; exact huv
    dsimp only [f_pos]
    by_cases hax : a ∈ A ∧ x ≤ a <;> by_cases hbx : b ∈ A ∧ x ≤ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hax h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hbx h)]
      have hane : (A.filter fun j ↦ a < j).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbx.1, hab⟩⟩
      rw [dite_eq_left hane]
      split_ifs with hbne
      · have hmin_le : (A.filter fun j ↦ a < j).min' hane ≤ b :=
          Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hbx.1, hab⟩)
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (lt_of_le_of_lt hmin_le (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2)
      · exact prefixA_castSucc_lt π hn hℓ _ (Finset.mem_filter.mp (Finset.min'_mem _ hane)).1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hax h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbx)]
      have hb_ge : ℓ₀ ≤ b.castSucc := by
        by_contra hnot
        have hbℓ : b.val + 1 < ℓ := by
          have : b.val < ℓ₀.val := not_le.mp hnot; dsimp [ℓ₀] at this; omega
        exact hbx ⟨(mem_prefixA_iff_excp_add π g ℓ b).mpr ⟨hb, hbℓ⟩, le_trans hax.2 hab.le⟩
      rw [Fin.succAbove_of_le_castSucc ℓ₀ b hb_ge]
      split_ifs with hane
      · exact hlt_of_ge (Finset.mem_filter.mp (Finset.min'_mem _ hane)).1 hb_ge
      · exact Fin.lt_def.mpr (by have h1 : ℓ - 1 ≤ b.val := hb_ge; dsimp [ℓ₀]; simp; omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hax),
        ite_eq_left_iff.mpr (fun h ↦ absurd hbx h)]
      have ha_lt : a.castSucc < ℓ₀ := by
        have hbℓ : b.val + 1 < ℓ := prefixA_val_lt π g ℓ b hbx.1
        exact Fin.lt_def.mpr (by dsimp [ℓ₀]; have : a.val < b.val := hab; omega)
      split_ifs with hbne
      · exact lt_trans (hlt_of_not_ge hax hbx.1 hab)
          (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2)
      · rwa [Fin.succAbove_of_castSucc_lt ℓ₀ a ha_lt]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hax),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbx)]
      exact Fin.strictMono_succAbove ℓ₀ hab
  have hf_img : S₀_hi.image f_pos = S_hi'.erase x.castSucc := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i hi ↦
      Finset.mem_erase.mpr ⟨(hf_mem i hi).2.1, (hf_mem i hi).1⟩) ?_
    rw [Finset.card_image_of_injOn fun a ha b hb heq ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd heq (hf_strict a ha b hb hab).ne
      · rfl
      · exact absurd heq.symm (hf_strict b hb a ha hba).ne]
    rw [Finset.card_erase_of_mem hx_mem_S]
    have hℓ₀_not : ℓ₀ ∉ S₀_hi.map ℓ₀.succAboveEmb := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply]
      rintro ⟨i, _, hi⟩; exact ℓ₀.succAbove_ne i hi
    have hS_hi_card : S_hi'.card = S₀_hi.card + 1 := by
      rw [Finset.card_insert_of_notMem hℓ₀_not, Finset.card_map]
    omega
  have hhh_ne : Bτ_hh_ne.card = Bσ_hh.card := by
    refine (Finset.card_bij (fun p _ ↦ (f_pos p.1, f_pos p.2))
      (fun p hp ↦ by
        obtain ⟨hpI, h1H, h2H⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, h12, _, _, hval⟩ := Finset.mem_filter.mp hpI
        have h1τ := hf_mem p.1 h1H
        have h2τ := hf_mem p.2 h2H
        have h1L : p.1 ∈ S₀ := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at h1H ⊢
          exact ⟨h1H.1, le_trans hL₂ h1H.2⟩
        have h2L : p.2 ∈ S₀ := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at h2H ⊢
          exact ⟨h2H.1, le_trans hL₂ h2H.2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hf_strict p.1 h1H p.2 h2H h12,
            hS_τ_eq ▸ Finset.mem_union_right _ h1τ.1, hS_τ_eq ▸ Finset.mem_union_right _ h2τ.1,
            by rwa [h1τ.2.2, h2τ.2.2]⟩, h1τ.1, h2τ.1⟩, h1τ.2.1, h2τ.2.1⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hp1_1 := (Finset.mem_filter.mp hp₁).2.1
        have hp1_2 := (Finset.mem_filter.mp hp₁).2.2
        have hp2_1 := (Finset.mem_filter.mp hp₂).2.1
        have hp2_2 := (Finset.mem_filter.mp hp₂).2.2
        have hinj : ∀ a ∈ S₀_hi, ∀ b ∈ S₀_hi, f_pos a = f_pos b → a = b := fun a ha b hb h ↦ by
          rcases lt_trichotomy a b with h1 | rfl | h2
          · exact absurd h (hf_strict a ha b hb h1).ne
          · rfl
          · exact absurd h.symm (hf_strict b hb a ha h2).ne
        exact Prod.ext (hinj _ hp1_1 _ hp2_1 (Prod.ext_iff.mp heq).1)
          (hinj _ hp1_2 _ hp2_2 (Prod.ext_iff.mp heq).2))
      (fun q hq ↦ by
        obtain ⟨hqB, hq1_ne, hq2_ne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqI, hq1H, hq2H⟩ := Finset.mem_filter.mp hqB
        obtain ⟨_, h12, _, _, hval⟩ := Finset.mem_filter.mp hqI
        have hq1E : q.1 ∈ S_hi'.erase x.castSucc := Finset.mem_erase.mpr ⟨hq1_ne, hq1H⟩
        have hq2E : q.2 ∈ S_hi'.erase x.castSucc := Finset.mem_erase.mpr ⟨hq2_ne, hq2H⟩
        rw [← hf_img, Finset.mem_image] at hq1E hq2E
        obtain ⟨a, ha, haeq⟩ := hq1E
        obtain ⟨b, hb, hbeq⟩ := hq2E
        have hab : a < b := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
          · exact h12.ne (haeq.symm.trans hbeq)
          · exact lt_asymm h12 (haeq ▸ hbeq ▸ hf_strict b hb a ha hba)
        have haL : a ∈ S₀ := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at ha ⊢
          exact ⟨ha.1, le_trans hL₂ ha.2⟩
        have hbL : b ∈ S₀ := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hb ⊢
          exact ⟨hb.1, le_trans hL₂ hb.2⟩
        have hσval : σ b < σ a := by
          rw [← (hf_mem a ha).2.2, ← (hf_mem b hb).2.2, haeq, hbeq]; exact hval
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haL, hbL, hσval⟩, ha, hb⟩,
          Prod.ext haeq hbeq⟩)).symm
  rw [wordInvCount_gapLevelExcWord_eq_card, wordInvCount_gapLevelExcWord_eq_card]
  change Iτ.card = Iπ.card + (A.filter fun j ↦ j < x).card
  rw [hIπ_eq, hIτ_split, hIσ_split, hll, hhl, hBτ_hh_split, hBτ_hh_x_eq, hhh_ne]
  omega

/-- Uniform $(g, L)$-level Denert increment identity for `alphaAt` when `ℓ ≤ L ≤ g + ℓ` and
`x ∈ prefixA π g ℓ`. -/
theorem alphaAt_gapLevelDen_level (π : Perm (Fin m)) {g ℓ L : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ) {x : Fin m}
    (hx : x ∈ prefixA π g ℓ) :
    (alphaAt π g ℓ hn x).gGapLevelDenert g L =
      π.gGapLevelDenert g L +
        (π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1 +
          ((prefixA π g ℓ).filter fun j ↦ j < x).card) := by
  let τ := alphaAt π g ℓ hn x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hℓ₀_not : ℓ₀ ∉ (π.gGapLevelExcedanceLetterPos g L).map ℓ₀.succAboveEmb := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply]
    rintro ⟨i, _, hi⟩; exact ℓ₀.succAbove_ne i hi
  have hsum : ∑ j ∈ τ.gGapLevelExcedanceLetterPos g L, ((j : ℕ) + g) =
      (∑ i ∈ π.gGapLevelExcedanceLetterPos g L, ((i : ℕ) + g)) +
        (π.gGapLevelExcedanceCount g ℓ + g + ℓ - 1) := by
    rw [gapLevelExcp_alphaAt_level π hg hℓ hn hL₁ hL₂ hx, Finset.sum_insert hℓ₀_not,
      Finset.sum_map]
    have hterm : ∀ i ∈ π.gGapLevelExcedanceLetterPos g L,
        ((ℓ₀.succAboveEmb i : ℕ) + g) =
        ((i : ℕ) + g) + if ℓ - 1 ≤ i.val then 1 else 0 := fun i _ ↦ by
      rw [Fin.succAboveEmb_apply]
      rcases lt_or_ge i.castSucc ℓ₀ with h | h
      · have hlt : ¬ (ℓ - 1 ≤ i.val) := by
          have : i.val < ℓ₀.val := h; dsimp [ℓ₀] at this; omega
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ i h, Fin.val_castSucc,
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt), add_zero]
      · have hge : ℓ - 1 ≤ i.val := h
        rw [Fin.succAbove_of_le_castSucc ℓ₀ i h, Fin.val_succ,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hge h')]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero,
      card_filter_lt_of_ge_level hg hℓ π hL₁ hL₂]
    dsimp [ℓ₀]; omega
  rw [Perm.gGapLevelDenert_eq_sum_add_wordInvCount,
    Perm.gGapLevelDenert_eq_sum_add_wordInvCount, hsum,
    wordInvCount_exc_alphaAt π hg hℓ hn hL₁ hL₂ hx,
    wordInvCount_nexc_alphaAt π hg hℓ hn hL₁ hL₂ hx]
  omega

/-- **Lemma 3.2**: `alphaMap` increments
`gGapLevelDenert g ℓ` by `c.val` on $\mathcal{X}_{m+1,g,\ell}$. -/
theorem gapLevelDen_alphaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    (alphaMap g ℓ hg hℓ hn π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val := by
  rw [inDomainX_iff] at hX
  obtain ⟨x, hx, hcx⟩ := hX
  rw [alphaMap_eq_alphaAt hg hℓ hn hx hcx,
    alphaAt_gapLevelDen_level π hg hℓ hn le_rfl (by omega) hx, ← hcx,
    denLabel_apply_prefixA π hg hℓ hn hx]

/-- **Lemma 3.2**: `alphaMap` increments
`gGapLevelDenert g (g + ℓ)` by `c.val` on $\mathcal{X}_{m+1,g,\ell}$. -/
theorem gapLevelDen_add_alphaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    (alphaMap g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) =
      π.gGapLevelDenert g (g + ℓ) + c.val := by
  rw [inDomainX_iff] at hX
  obtain ⟨x, hx, hcx⟩ := hX
  rw [alphaMap_eq_alphaAt hg hℓ hn hx hcx,
    alphaAt_gapLevelDen_level π hg hℓ hn (by omega) le_rfl hx, ← hcx,
    denLabel_apply_prefixA π hg hℓ hn hx]

end Lemma32

/-! ### Section 4: Lemma 3.3 and Lemma 4.2 (Codomain Membership and Injectivity) -/

section Lemma33And42

variable {m : ℕ}

/-- **Lemma 3.3, part 1**: on $\mathcal{X}_{m+1,g,\ell}$, `alphaMap` lands in
$\mathfrak{S}^{(1)}_{m+1,g,\ell}$. -/
theorem alphaMap_mem_inPermSet1 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hX : InDomainX g ℓ hg hℓ hn π c) :
    InPermSet1 g ℓ hn (alphaMap g ℓ hg hℓ hn π c) := by
  rw [inDomainX_iff] at hX
  obtain ⟨x, hx, hcx⟩ := hX
  rw [alphaMap_eq_alphaAt hg hℓ hn hx hcx]
  set τ := alphaAt π g ℓ hn x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hmax_mem : (prefixA π g ℓ).max' ⟨x, hx⟩ ∈ prefixA π g ℓ :=
    Finset.max'_mem (prefixA π g ℓ) ⟨x, hx⟩
  have hℓ₀_ge : g + ℓ ≤ (τ ℓ₀).val + 1 := by
    dsimp [τ]; rw [alphaAt_apply_level π hℓ hn hx]
    exact add_le_shiftAddLevelVal_of_mem_prefixA π hn hmax_mem
  rw [inPermSet1_iff]; refine ⟨?_, hℓ₀_ge⟩
  rw [inPermSet_iff]
  intro z hz hgf
  have hExcl : τ.gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) :=
    gapLevelExcl_add_alphaAt π hg hℓ hn hx
  rcases eq_or_lt_of_le hz with hz_eq | hz_lt
  · have hzeq : z = ℓ₀ := Fin.ext hz_eq.symm
    subst hzeq
    rw [Perm.isGapLevelGrandeFixedAt_iff] at hgf
    rcases hgf with ⟨hlast, hge⟩ | ⟨heq, hlev⟩ | ⟨_, hfor⟩
    · dsimp [ℓ₀] at hge hℓ₀_ge; omega
    · dsimp [ℓ₀] at heq hℓ₀_ge; omega
    · have hw_mem : minAddLevelLetter π g ℓ ∈ τ.gGapLevelExcl g (g + ℓ) := by
        rw [← alphaAt_apply_self π hℓ hn hx]
        refine (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨x.castSucc, ?_, rfl⟩
        exact (alphaAt_fact3 π hℓ hn hx).1 x (prefixA_val_lt π g ℓ x hx) |>.2.mpr
          ((mem_prefixA_iff_excp_add π g ℓ x).mp hx).1
      have hmin_ge := add_le_minAddLevelLetter_val_succ π hn
      have hmin_lt : minAddLevelLetter π g ℓ < τ ℓ₀ := by
        dsimp [τ, ℓ₀]; rw [alphaAt_apply_level π hℓ hn hx]
        exact minAddLevelLetter_lt_shiftAddLevelVal_of_mem_prefixA π hmax_mem
      exact hfor (minAddLevelLetter π g ℓ) hw_mem ⟨by dsimp [ℓ₀]; omega, hmin_lt⟩
  · let i : Fin m := ⟨z.val - 1, by omega⟩
    have hisucc : i.succ = z := Fin.ext (by dsimp [i]; omega)
    have hi_ge : ℓ - 1 ≤ i.val := by dsimp [i]; omega
    have hτi : τ i.succ = shiftAddLevelVal π g ℓ i :=
      alphaAt_apply_succ_of_ge π hn hi_ge
    rw [← hisucc, Perm.isGapLevelGrandeFixedAt_iff] at hgf
    rcases hgf with ⟨hlast, hge⟩ | ⟨heq, hlev⟩ | ⟨hzE, hfor⟩
    · have hlast_mem : τ i.succ = Fin.last m := Fin.ext (by simpa using hlast)
      rw [hτi] at hlast_mem
      by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
      · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; have := (π i).isLt
        rw [Fin.val_succ] at hge; omega
      · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE] at hlast_mem
        exact Fin.castSucc_ne_last (π i) hlast_mem
    · rw [hτi] at heq hlev; rw [Fin.val_succ] at heq
      by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
      · have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
          (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
        have hgt := castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
        rw [← shiftAddLevelVal_def] at hgt
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
        have h1 : (π i).val < (shiftAddLevelVal π g ℓ i).val := hgt
        omega
      · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE, Fin.val_castSucc] at heq
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; omega
    · have hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
        (alphaAt_fact4 π hg hℓ hn x i hi_ge).2.mp hzE
      have hw_mem : (π i).castSucc ∈ τ.gGapLevelExcl g (g + ℓ) := by
        rw [hExcl]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩)
      have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
        rw [shiftAddLevelVal_def]
        exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ
          ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩)
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
      exact hfor (π i).castSucc hw_mem
        ⟨by rw [Fin.val_succ, Fin.val_castSucc]; omega, by rw [hτi]; exact hgt⟩

/-- **Lemma 3.3, part 2**: `alphaMap` is injective on
$\mathcal{X}_{m+1,g,\ell}$. -/
theorem alphaMap_injOn {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ alphaMap g ℓ hg hℓ hn p.1 p.2)
      {p | InDomainX g ℓ hg hℓ hn p.1 p.2} := by
  rintro ⟨π₁, c₁⟩ hX₁ ⟨π₂, c₂⟩ hX₂ heq
  rw [Set.mem_ofPred_eq, inDomainX_iff] at hX₁ hX₂
  obtain ⟨x₁, hx₁, hcx₁⟩ := hX₁
  obtain ⟨x₂, hx₂, hcx₂⟩ := hX₂
  have hα_eq : alphaAt π₁ g ℓ hn x₁ = alphaAt π₂ g ℓ hn x₂ := by
    rw [← alphaMap_eq_alphaAt hg hℓ hn hx₁ hcx₁, ← alphaMap_eq_alphaAt hg hℓ hn hx₂ hcx₂]
    exact heq
  have hmin_eq : minAddLevelLetter π₁ g ℓ = minAddLevelLetter π₂ g ℓ := by
    have hEx₁ := gapLevelExcl_add_alphaAt π₁ hg hℓ hn hx₁
    have hEx₂ := gapLevelExcl_add_alphaAt π₂ hg hℓ hn hx₂
    have hne : (insert (Fin.last m)
        ((π₁.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)).Nonempty :=
      ⟨Fin.last m, Finset.mem_insert_self _ _⟩
    have hmin_of : ∀ (π : Perm (Fin m)),
        (insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)).min'
          ⟨Fin.last m, Finset.mem_insert_self _ _⟩ = minAddLevelLetter π g ℓ := fun π ↦ by
      by_cases hE : (π.gGapLevelExcl g (g + ℓ)).Nonempty
      · rw [minAddLevelLetter_eq_min' π hE]
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨_, Finset.min'_mem _ hE, rfl⟩))
        · refine Finset.le_min' _ _ _ fun w hw ↦ ?_
          rcases Finset.mem_insert.mp hw with rfl | hm
          · exact Fin.le_last _
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hm
            exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ v hv)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hE, minAddLevelLetter_eq_last_of_empty π
          (Finset.not_nonempty_iff_eq_empty.mp hE)]
        simp
    have hEx_eq : insert (Fin.last m) ((π₁.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) =
        insert (Fin.last m) ((π₂.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
      rw [← hEx₁, ← hEx₂, hα_eq]
    calc minAddLevelLetter π₁ g ℓ
        = (insert (Fin.last m)
            ((π₁.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)).min' hne :=
          (hmin_of π₁).symm
      _ = (insert (Fin.last m)
            ((π₂.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)).min' _ := by
          congr 1
      _ = minAddLevelLetter π₂ g ℓ := hmin_of π₂
  have hx_eq : x₁ = x₂ := Fin.castSucc_inj.mp ((alphaAt π₂ g ℓ hn x₂).injective (by
    rw [alphaAt_apply_self π₂ hℓ hn hx₂, ← hmin_eq, ← alphaAt_apply_self π₁ hℓ hn hx₁, hα_eq]))
  subst hx_eq
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hU_eq : (prefixA π₁ g ℓ).filter (fun i ↦ x₁.val ≤ i.val) =
      (prefixA π₂ g ℓ).filter (fun i ↦ x₁.val ≤ i.val) := by
    ext i; simp only [Finset.mem_filter]
    have hmem : ∀ (π : Perm (Fin m)) (hx : x₁ ∈ prefixA π g ℓ) (hi_le : x₁.val ≤ i.val),
        i ∈ prefixA π g ℓ ↔
          i.val + 1 < ℓ ∧
            i.castSucc ∈ (alphaAt π g ℓ hn x₁).gGapLevelExcedanceLetterPos g (g + ℓ) :=
      fun π hx _ ↦ ⟨fun hiA ↦ ⟨prefixA_val_lt π g ℓ i hiA,
          (alphaAt_fact3 π hℓ hn hx).1 i (prefixA_val_lt π g ℓ i hiA) |>.2.mpr
            ((mem_prefixA_iff_excp_add π g ℓ i).mp hiA).1⟩,
        fun ⟨hiℓ, hiE⟩ ↦ (mem_prefixA_iff_excp_add π g ℓ i).mpr
          ⟨((alphaAt_fact3 π hℓ hn hx).1 i hiℓ).2.mp hiE, hiℓ⟩⟩
    constructor
    · rintro ⟨hi1, hi_le⟩
      have h1 := (hmem π₁ hx₁ hi_le).mp hi1
      rw [hα_eq] at h1
      exact ⟨(hmem π₂ hx₂ hi_le).mpr h1, hi_le⟩
    · rintro ⟨hi2, hi_le⟩
      have h2 := (hmem π₂ hx₂ hi_le).mp hi2
      rw [← hα_eq] at h2
      exact ⟨(hmem π₁ hx₁ hi_le).mpr h2, hi_le⟩
  have hcyc_eq : prefixCycleList (prefixA π₁ g ℓ) x₁ ℓ₀ =
      prefixCycleList (prefixA π₂ g ℓ) x₁ ℓ₀ := by
    rw [prefixCycleList_def, prefixCycleList_def, hU_eq]
  have hσ_eq : shiftAddLevelCycle π₁ g ℓ * Perm.insertMaxPerm ℓ₀ π₁ =
      shiftAddLevelCycle π₂ g ℓ * Perm.insertMaxPerm ℓ₀ π₂ := by
    have h1 := hα_eq
    rw [alphaAt_def, alphaAt_def, prefixPermMid_def, prefixPermMid_def] at h1
    change _ * (prefixCycleList (prefixA π₁ g ℓ) x₁ ℓ₀).formPerm =
      _ * (prefixCycleList (prefixA π₂ g ℓ) x₁ ℓ₀).formPerm at h1
    rwa [hcyc_eq, mul_right_cancel_iff] at h1
  have hExcl_eq : π₁.gGapLevelExcl g (g + ℓ) = π₂.gGapLevelExcl g (g + ℓ) := by
    have hσ_ex := congrArg (fun σ : Perm (Fin (m + 1)) ↦ σ.gGapLevelExcl g (g + ℓ)) hσ_eq
    rw [gapLevelExcl_add_shiftAddLevel_mul_insertMax π₁ hg hℓ hn,
      gapLevelExcl_add_shiftAddLevel_mul_insertMax π₂ hg hℓ hn] at hσ_ex
    ext v
    have hmem_v := congrArg (fun T : Finset (Fin (m + 1)) ↦ v.castSucc ∈ T) hσ_ex
    simpa [Fin.castSucc_ne_last] using hmem_v
  have hshift_eq : shiftAddLevelCycle π₁ g ℓ = shiftAddLevelCycle π₂ g ℓ := by
    rw [shiftAddLevelCycle_def, shiftAddLevelCycle_def, Perm.gapLevelLiuCycleList_def,
      Perm.gapLevelLiuCycleList_def, Perm.gapLevelLiuTail_def, Perm.gapLevelLiuTail_def,
      hExcl_eq]
  have hins_eq : Perm.insertMaxPerm ℓ₀ π₁ = Perm.insertMaxPerm ℓ₀ π₂ := by
    rw [hshift_eq, mul_left_cancel_iff] at hσ_eq; exact hσ_eq
  have hπ : π₁ = π₂ := Equiv.ext fun i ↦ by
    simpa only [Perm.insertMaxPerm_apply_succAbove, Fin.castSucc_inj] using
      DFunLike.congr_fun hins_eq (ℓ₀.succAbove i)
  subst hπ
  exact Prod.ext rfl (hcx₁.symm.trans hcx₂)

/-- **Lemma 4.2**: Section 4
specification of `alphaMap` on `InDomainX` with respect to `addLevelDenLabel`, `InPermSet1`,
`gGapLevelExcedanceCount g ℓ`, `gGapLevelDenert g (g + ℓ)`, and injectivity. -/
theorem alphaMap_spec_addLevel {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    (∀ π c, (∃ x ∈ prefixA π g ℓ, addLevelDenLabel π g ℓ hg hℓ hn x.castSucc = c) →
      InPermSet1 g ℓ hn (alphaMap g ℓ hg hℓ hn π c) ∧
      (alphaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
        π.gGapLevelExcedanceCount g ℓ + 1 ∧
      (alphaMap g ℓ hg hℓ hn π c).gGapLevelDenert g (g + ℓ) =
        π.gGapLevelDenert g (g + ℓ) + c.val) ∧
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ alphaMap g ℓ hg hℓ hn p.1 p.2)
      {p | ∃ x ∈ prefixA p.1 g ℓ, addLevelDenLabel p.1 g ℓ hg hℓ hn x.castSucc = p.2} := by
  have heq_set :
      {p : Perm (Fin m) × Fin (m + 1) |
        ∃ x ∈ prefixA p.1 g ℓ, addLevelDenLabel p.1 g ℓ hg hℓ hn x.castSucc = p.2} =
      {p : Perm (Fin m) × Fin (m + 1) | InDomainX g ℓ hg hℓ hn p.1 p.2} := by
    ext p; exact (inDomainX_iff_addLevel g ℓ hg hℓ hn p.1 p.2).symm
  refine ⟨fun π c hc ↦ ?_, heq_set ▸ alphaMap_injOn hg hℓ hn⟩
  have hX : InDomainX g ℓ hg hℓ hn π c := (inDomainX_iff_addLevel g ℓ hg hℓ hn π c).mpr hc
  exact ⟨alphaMap_mem_inPermSet1 hg hℓ hn hX, gapLevelExc_alphaMap hg hℓ hn hX,
    gapLevelDen_add_alphaMap hg hℓ hn hX⟩

end Lemma33And42

end Papers.arxiv_2501_12083
