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

public import Papers.arxiv_2501_12083.BetaGenDen

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# The Map $\beta_{n,g,\ell}$ for `arxiv-2501.12083`

This module instantiates the unified Step 1--3 construction from `BetaGen` and `BetaGenDen` on the
prefix set `prefixB π g ℓ` to define `betaMid`, `betaAt`, and `betaMap`, establishes Facts
$1'$--$5'$ (`beta_fact1'` through `beta_fact5'`), and proves Lemma 3.4 (`gapLevelExc_betaMap`,
`gapLevelDen_betaMap`) and Lemma 3.5 (`betaAt_isProperPerm`, `betaMap_mem_inPermSet2`,
`betaMap_injOn`).

## Main declarations

* `betaMid`, `betaAt`, `betaMap`, `betaMap_eq_betaAt`: the $\beta_{n,g,\ell}$ construction on
  `prefixB π g ℓ`.
* `prefixB_spec`, `prefixB_iff_not_excp`, `beta_fact1'`, `gapLevelExcp_betaMid`, `beta_fact2'`,
  `beta_fact3'`, `beta_fact4'`, `beta_fact5'`: `prefixB` specifications and Facts $1'$--$5'$.
* `gapLevelExc_betaMap`, `gapLevelDen_betaMap`: Lemma 3.4.
* `betaAt_isProperPerm`, `betaMap_mem_inPermSet2`, `betaMap_injOn`: Lemma 3.5.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L693--714: definition of $\beta_{n,g,\ell}$.
  - L733--835: Facts $1'$--$5'$ and
    Lemma 3.4.
  - L841--893: Lemma 3.5.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Definition of $\beta_{m+1,g,\ell}$ -/

section BetaDef

variable {m : ℕ}

/-- The intermediate Step 1+2 permutation $\theta$ for $\beta_{m+1,g,\ell}$ at `x : Fin m`. -/
noncomputable def betaMid (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : Perm (Fin (m + 1)) :=
  prefixPermMid π g ℓ hn (prefixB π g ℓ) x

theorem betaMid_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    betaMid π g ℓ hn x = prefixPermMid π g ℓ hn (prefixB π g ℓ) x := by rfl

/-- The Step 1+2+3 permutation $\beta_{m+1,g,\ell}(\pi, c)$ evaluated at explicit `x : Fin m`. -/
noncomputable def betaAt (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : Perm (Fin (m + 1)) :=
  betaGen π g ℓ hn (prefixB π g ℓ) x

theorem betaAt_def (π : Perm (Fin m)) (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (x : Fin m) :
    betaAt π g ℓ hn x = betaGen π g ℓ hn (prefixB π g ℓ) x := by rfl

/-- The map $\beta_{m+1,g,\ell} : \mathcal{Y}_{m+1,g,\ell} \to \mathfrak{S}^{(2)}_{m+1,g,\ell}$
(totalized to `1` outside $\mathcal{Y}_{m+1,g,\ell}$). -/
noncomputable def betaMap (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
  if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ then
    betaAt π g ℓ hn ⟨x₀.val, hx.1⟩
  else 1

theorem betaMap_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    betaMap g ℓ hg hℓ hn π c =
      let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
      if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixB π g ℓ then
        betaAt π g ℓ hn ⟨x₀.val, hx.1⟩
      else 1 := by rfl

/-- Evaluation of `betaMap` when `c` is the `denLabel` of `x.castSucc` for `x ∈ prefixB π g ℓ`.
-/
theorem betaMap_eq_betaAt {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} {x : Fin m} (hx : x ∈ prefixB π g ℓ)
    (hcx : denLabel π g ℓ hg hℓ hn x.castSucc = c) :
    betaMap g ℓ hg hℓ hn π c = betaAt π g ℓ hn x := by
  have hx₀ : (denLabel π g ℓ hg hℓ hn).symm c = x.castSucc :=
    (Equiv.symm_apply_eq _).mpr hcx.symm
  have hlt_x : ((denLabel π g ℓ hg hℓ hn).symm c).val < m := by
    rw [hx₀]; exact x.isLt
  have hx_eq₀ : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hlt_x⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  rw [betaMap_def]; dsimp only
  split_ifs with hcond
  · have hxeq : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hcond.1⟩ : Fin m) = x :=
      Fin.ext (by simpa using congrArg Fin.val hx₀)
    rw [hxeq]
  · exact absurd ⟨hlt_x, hx_eq₀ ▸ hx⟩ hcond

end BetaDef

/-! ### Section 2: `prefixB` Specifications and Facts $1'$--$5'$ -/

section Facts

variable {m : ℕ}

/-- Every `i ∈ prefixB π g ℓ` satisfies `i.val + 1 < ℓ` and `(π i).val + 1 < g + ℓ`. -/
theorem prefixB_spec (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ i ∈ prefixB π g ℓ, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ := by
  intro i hi
  rw [mem_prefixB_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi
  omega

/-- Left of `ℓ - 1`, `prefixB π g ℓ` coincides with non-`(g, ℓ)`-excedance indices of `π`. -/
theorem prefixB_iff_not_excp (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ prefixB π g ℓ ↔ i ∉ π.gGapLevelExcedanceLetterPos g ℓ) := by
  intro i hi
  rw [mem_prefixB_iff]
  exact and_iff_left hi

/-- **Fact $1'$**: `prefixB π g ℓ` consists precisely of the non-`(g, ℓ)`-excedance positions of
the Step-1 permutation `shiftAddLevelVal π g ℓ` strictly left of `ℓ - 1`. -/
theorem beta_fact1' (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixB π g ℓ ↔
      i.val + 1 < ℓ ∧
        ¬ (i.val + g ≤ (shiftAddLevelVal π g ℓ i).val ∧
          ℓ ≤ (shiftAddLevelVal π g ℓ i).val + 1) := by
  rw [mem_prefixB_iff, mem_excp_shiftAddLevelVal_iff, and_comm]

/-- Exact characterization of `(betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ`. -/
theorem gapLevelExcp_betaMid {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {x : Fin m}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixB π g ℓ) :
    (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ =
      insert x.castSucc
        ((π.gGapLevelExcedanceLetterPos g ℓ).map
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  rw [betaMid_def]
  exact gapLevelExcp_prefixPermMid_eq_of_level hg hℓ (prefixB_spec π g ℓ) hx le_rfl (by omega)
    (prefixB_iff_not_excp π g ℓ)

/-- **Fact $2'$**: the non-`(g, ℓ)`-excedance positions of `betaMid π g ℓ hn x` weakly left of
`ℓ - 1` are `⟨ℓ - 1, _⟩` together with `i.castSucc` for `i ∈ prefixB π g ℓ \ {x}`. -/
theorem beta_fact2' {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {x : Fin m}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixB π g ℓ) (j : Fin (m + 1)) :
    (j.val ≤ ℓ - 1 ∧ j ∉ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ) ↔
      j = ⟨ℓ - 1, by omega⟩ ∨ ∃ i ∈ prefixB π g ℓ, i ≠ x ∧ i.castSucc = j := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  rw [gapLevelExcp_betaMid hg hℓ hx]
  simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
  change (j.val ≤ ℓ - 1 ∧
    ¬ (j = x.castSucc ∨
      ∃ a ∈ π.gGapLevelExcedanceLetterPos g ℓ, ℓ₀.succAbove a = j)) ↔ _
  constructor
  · rintro ⟨hjℓ, hjN⟩
    push Not at hjN
    rcases eq_or_lt_of_le hjℓ with hjeq | hjlt
    · exact Or.inl (Fin.ext hjeq)
    · refine Or.inr ⟨⟨j.val, by omega⟩, (prefixB_iff_not_excp π g ℓ _ (by dsimp; omega)).mpr
        fun hE ↦ ?_, fun heq ↦ hjN.1 (by rw [← heq]; rfl), Fin.ext rfl⟩
      exact hjN.2 ⟨j.val, by omega⟩ hE (Fin.succAbove_of_castSucc_lt ℓ₀ ⟨j.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)))
  · rintro (rfl | ⟨i, hiB, hne, rfl⟩)
    · refine ⟨by dsimp [ℓ₀]; omega, fun h ↦ ?_⟩
      rcases h with heq | ⟨k, _, hkeq⟩
      · have := (prefixB_spec π g ℓ x hx).1
        have hv := congrArg Fin.val heq; dsimp [ℓ₀] at hv; omega
      · exact ℓ₀.succAbove_ne k hkeq
    · have hilt : i.val + 1 < ℓ := (prefixB_spec π g ℓ i hiB).1
      refine ⟨by dsimp; omega, fun h ↦ ?_⟩
      rcases h with heq | ⟨k, hkE, hkeq⟩
      · exact hne (Fin.castSucc_inj.mp heq)
      · have hlt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
        have hki : k = i := ℓ₀.succAbove_right_injective
          (hkeq.trans (Fin.succAbove_of_castSucc_lt ℓ₀ i hlt).symm)
        exact (prefixB_iff_not_excp π g ℓ i hilt).mp hiB (hki ▸ hkE)

/-- **Fact $3'$**: strictly left of `ℓ - 1` and away from `x`, `betaMid` preserves `(g, ℓ)`-
excedance places, while `x.castSucc` becomes a `(g, ℓ)`-excedance place and `⟨ℓ - 1, _⟩` is
not a `(g, ℓ)`-excedance place. -/
theorem beta_fact3' {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {x : Fin m}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixB π g ℓ) :
    (∀ i : Fin m, i.val + 1 < ℓ → i ≠ x →
      (i.castSucc ∈ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ↔
        i ∈ π.gGapLevelExcedanceLetterPos g ℓ)) ∧
    x.castSucc ∈ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ∧
    (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ∉
      (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  refine ⟨fun i hiℓ hne ↦ ?_, ?_, ?_⟩
  · rw [gapLevelExcp_betaMid hg hℓ hx]
    simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    change (i.castSucc = x.castSucc ∨
      ∃ a ∈ π.gGapLevelExcedanceLetterPos g ℓ, ℓ₀.succAbove a = i.castSucc) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ
    have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
    constructor
    · rintro (heq | ⟨k, hkE, hkeq⟩)
      · exact absurd (Fin.castSucc_inj.mp heq) hne
      · have hki : k = i := ℓ₀.succAbove_right_injective
          (hkeq.trans (Fin.succAbove_of_castSucc_lt ℓ₀ i hilt).symm)
        exact hki ▸ hkE
    · intro hiE
      exact Or.inr ⟨i, hiE, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩
  · rw [gapLevelExcp_betaMid hg hℓ hx]
    exact Finset.mem_insert_self _ _
  · rw [betaMid_def]
    exact not_mem_gapLevelExcp_prefixPermMid_level hℓ (prefixB_spec π g ℓ) hx

/-- **Fact $4'$**: weakly right of `ℓ - 1`, `i.succ` is a `(g, ℓ)`-excedance place of `betaMid`
iff `i` is a `(g, ℓ)`-excedance place of `π`. -/
theorem beta_fact4' {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {x : Fin m}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) {i : Fin m} (hi : ℓ - 1 ≤ i.val) :
    i.succ ∈ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
  rw [betaMid_def]
  exact mem_gapLevelExcp_prefixPermMid_succ_iff hg hℓ (fun j hj ↦ (prefixB_spec π g ℓ j hj).1) hi

/-- **Fact $5'$**: the `(g, g + ℓ)`-excedance letters of `betaMid π g ℓ hn x` are
`insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)`. -/
theorem beta_fact5' {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {x : Fin m}
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hx : x ∈ prefixB π g ℓ) :
    (betaMid π g ℓ hn x).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  rw [betaMid_def]
  exact gapLevelExcl_add_prefixPermMid hg hℓ (prefixB_spec π g ℓ) hx

end Facts

/-! ### Section 3: Excedance Preservation and Denert Increment for $\beta$ -/

section Lemma34

variable {m : ℕ}

/-- `betaMap` preserves `gGapLevelExcedanceCount g ℓ` on `InDomainY`. -/
theorem gapLevelExc_betaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hY : InDomainY g ℓ hg hℓ hn π c) :
    (betaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ = π.gGapLevelExcedanceCount g ℓ := by
  obtain ⟨x, hxB, hcx⟩ := (inDomainY_iff g ℓ hg hℓ hn π c).mp hY
  rw [betaMap_eq_betaAt hg hℓ hn hxB hcx, betaAt_def]
  exact betaGen_gapLevelExc hg hℓ (prefixB_spec π g ℓ) hxB

/-- On `InDomainY`, `betaMap` increments `gGapLevelDenert g ℓ` by `c.val`. -/
theorem gapLevelDen_betaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hY : InDomainY g ℓ hg hℓ hn π c) :
    (betaMap g ℓ hg hℓ hn π c).gGapLevelDenert g ℓ = π.gGapLevelDenert g ℓ + c.val := by
  obtain ⟨x, hxB, hcx⟩ := (inDomainY_iff g ℓ hg hℓ hn π c).mp hY
  rw [betaMap_eq_betaAt hg hℓ hn hxB hcx, betaAt_def]
  have hgen := betaGen_gapLevelDen (π := π) (g := g) (ℓ := ℓ) (hn := hn) (S := prefixB π g ℓ)
    (x := x) hg hℓ (prefixB_spec π g ℓ) hxB le_rfl (by omega) (prefixB_iff_not_excp π g ℓ)
  have hden : c.val =
      g + (π.gGapLevelExcl g ℓ).card + ((prefixB π g ℓ).filter fun j ↦ j < x).card :=
    hcx ▸ denLabel_apply_prefixB π hg hℓ hn hxB
  have hexcl := card_prefixA_add_card_prefixC_add_gapLevelExc π g ℓ
  let AC := prefixA π g ℓ ∪ prefixC π g ℓ
  have hAC_card : AC.card = (prefixA π g ℓ).card + (prefixC π g ℓ).card :=
    Finset.card_union_of_disjoint (disjoint_prefixA_prefixC π g ℓ)
  have hAC_eq : AC = (π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ i.val + 1 < ℓ := by
    ext i
    simp only [AC, Finset.mem_union, mem_prefixA_iff, mem_prefixC_iff, Finset.mem_filter,
      Perm.mem_gGapLevelExcedanceLetterPos_iff]
    omega
  have hx_not_AC : x ∉ AC := fun h ↦ by
    rw [hAC_eq, Finset.mem_filter] at h
    exact (prefixB_iff_not_excp π g ℓ x (prefixB_spec π g ℓ x hxB).1).mp hxB h.1
  have hAC_split : AC.card =
      (AC.filter fun j ↦ j < x).card + (AC.filter fun j ↦ x < j).card := by
    have h := Finset.card_filter_add_card_filter_not (s := AC) (p := fun j ↦ j < x)
    have hnot : AC.filter (fun j ↦ ¬ j < x) = AC.filter fun j ↦ x < j := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hj, hnot⟩ ↦ ⟨hj, lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
        hx_not_AC (heq ▸ hj)⟩, fun ⟨hj, hxj⟩ ↦ ⟨hj, lt_asymm hxj⟩⟩
    rw [hnot] at h; exact h.symm
  have hAC_gt : (AC.filter fun j ↦ x < j).card =
      ((π.gGapLevelExcedanceLetterPos g ℓ).filter fun i ↦ x < i ∧ i.val + 1 < ℓ).card := by
    congr 1; ext i
    simp only [hAC_eq, Finset.mem_filter]
    tauto
  have hlt_disj : Disjoint (AC.filter fun j ↦ j < x) ((prefixB π g ℓ).filter fun j ↦ j < x) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have hjAC := (Finset.mem_filter.mp hj1).1
      have hjB := (Finset.mem_filter.mp hj2).1
      rw [hAC_eq, Finset.mem_filter] at hjAC
      exact (prefixB_iff_not_excp π g ℓ j hjAC.2).mp hjB hjAC.1
  have hlt_union : (AC.filter fun j ↦ j < x) ∪ ((prefixB π g ℓ).filter fun j ↦ j < x) =
      Finset.univ.filter fun j : Fin m ↦ j < x := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hAC_eq,
      mem_prefixB_iff]
    have hxℓ := (prefixB_spec π g ℓ x hxB).1
    constructor
    · rintro (⟨⟨_, _⟩, hjx⟩ | ⟨⟨_, _⟩, hjx⟩) <;> exact hjx
    · intro hjx
      have hjℓ : j.val + 1 < ℓ := by have : j.val < x.val := hjx; omega
      by_cases hjE : j ∈ π.gGapLevelExcedanceLetterPos g ℓ
      · exact Or.inl ⟨⟨hjE, hjℓ⟩, hjx⟩
      · exact Or.inr ⟨⟨hjE, hjℓ⟩, hjx⟩
  have hlt_card : (Finset.univ.filter fun j : Fin m ↦ j < x).card = x.val :=
    (Finset.card_bij
      (s := Finset.univ.filter fun j : Fin m ↦ j < x)
      (t := (Finset.univ : Finset (Fin x.val)))
      (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin x.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin x.val → ℕ) h))
      (fun b _ ↦ ⟨⟨b.val, Nat.lt_trans b.isLt x.isLt⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
  have hx_sum : (AC.filter fun j ↦ j < x).card + ((prefixB π g ℓ).filter fun j ↦ j < x).card =
      x.val := by
    rw [← Finset.card_union_of_disjoint hlt_disj, hlt_union, hlt_card]
  omega

end Lemma34

/-! ### Section 4: Properness, Codomain Membership, and Injectivity for $\beta$ -/

section Lemma35

variable {m : ℕ}

/-- Every image `betaAt π g ℓ hn x` for `x ∈ prefixB π g ℓ` is a proper permutation. -/
theorem betaAt_isProperPerm {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {x : Fin m} (hx : x ∈ prefixB π g ℓ) :
    IsProperPerm g ℓ (betaAt π g ℓ hn x) := by
  rw [betaAt_def]
  let τ := betaGen π g ℓ hn (prefixB π g ℓ) x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hx_spec := prefixB_spec π g ℓ x hx
  have hIn : InPermSet g ℓ τ := betaGen_inPermSet hg hℓ (prefixB_spec π g ℓ) hx
  have hNot1 : ¬ InPermSet1 g ℓ hn τ := betaGen_not_inPermSet1 hℓ (prefixB_spec π g ℓ) hx
  have hne : (leftExcpSet g ℓ τ).Nonempty :=
    leftExcpSet_nonempty_of_inPermSet_not_inPermSet1 hg hℓ hn hIn hNot1
  have hmax : maxLeftExcpPos g ℓ τ hne = x.castSucc :=
    maxLeftExcpPos_betaGen hg hℓ (prefixB_spec π g ℓ) hx hne
  rw [isProperPerm_iff]
  refine ⟨hne, ?_⟩
  dsimp only
  change let x' := maxLeftExcpPos g ℓ τ hne;
    let L := betweenNexcpDesc g ℓ τ x';
    ∀ (j : ℕ) (hj : j < L.length),
      let nextPos : Fin (m + 1) := if h : j + 1 < L.length then L[j + 1] else x';
      (τ L[j]).val + 1 < ℓ ∨ (τ L[j]).val < nextPos.val + g
  simp_rw [hmax]
  let L := betweenNexcpDesc g ℓ τ x.castSucc
  have hL_sorted : L.SortedGT := by
    dsimp [L]; rw [betweenNexcpDesc_def]; exact (Finset.sortedLT_sort _).reverse
  have hL_pw : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[b] < L[a] :=
    List.pairwise_iff_getElem.mp hL_sorted.pairwise
  have hτ_excp : τ.gGapLevelExcedanceLetterPos g ℓ =
      (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ := by
    dsimp [τ]; rw [betaMid_def]
    exact betaGen_gapLevelExcp_level le_rfl (by omega)
  have hL_mem : ∀ z : Fin (m + 1),
      z ∈ L ↔ z = ℓ₀ ∨ ∃ i ∈ prefixB π g ℓ, x < i ∧ i.castSucc = z := fun z ↦ by
    dsimp [L]
    rw [mem_betweenNexcpDesc_iff, hτ_excp]
    constructor
    · rintro ⟨hxz, hzℓ, hzN⟩
      rcases (beta_fact2' hg hℓ hx z).mp ⟨hzℓ, hzN⟩ with rfl | ⟨i, hiB, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hiB, Fin.castSucc_lt_castSucc_iff.mp hxz, rfl⟩
    · rintro (rfl | ⟨i, hiB, hxi, rfl⟩)
      · exact ⟨by dsimp [ℓ₀]; omega,
          ((beta_fact2' (hn := hn) hg hℓ hx ℓ₀).mpr (Or.inl rfl)).1,
          ((beta_fact2' (hn := hn) hg hℓ hx ℓ₀).mpr (Or.inl rfl)).2⟩
      · have hfac := (beta_fact2' (hn := hn) hg hℓ hx i.castSucc).mpr
          (Or.inr ⟨i, hiB, hxi.ne', rfl⟩)
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hxi, hfac.1, hfac.2⟩
  have hτ_eq_mid : ∀ z ∈ L, τ z = betaMid π g ℓ hn x z := fun z hz ↦ by
    have hzN : z ∉ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g ℓ := by
      dsimp [L] at hz; rw [mem_betweenNexcpDesc_iff, hτ_excp] at hz; exact hz.2.2
    have hzN_add : z ∉ (betaMid π g ℓ hn x).gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm
      exact hzN ((Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨hm.1, by omega⟩)
    dsimp [τ]; rw [betaMid_def]
    exact betaGen_apply_of_not_left_excp z fun ⟨_, hm⟩ ↦ hzN_add hm
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil
    (List.ne_nil_of_mem ((hL_mem ℓ₀).mpr (Or.inl rfl)))
  have hL_zero : L[0]'hL_pos = ℓ₀ := by
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem ((hL_mem ℓ₀).mpr (Or.inl rfl))
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact hreq
    · exfalso
      have hlt : L[r] < L[0] := hL_pw 0 r hL_pos hr hr_pos
      rcases (hL_mem L[0]).mp (List.getElem_mem hL_pos) with h0 | ⟨i, hiB, _, hi_eq⟩
      · rw [hreq, h0] at hlt; exact lt_irrefl _ hlt
      · have hiℓ := (prefixB_spec π g ℓ i hiB).1
        have hlt' : ℓ₀ < i.castSucc := hreq ▸ hi_eq ▸ hlt
        have : ℓ₀.val < i.val := hlt'
        dsimp [ℓ₀] at this; omega
  intro j hj
  rcases j with _ | j
  · let k := (prefixB π g ℓ).max' ⟨x, hx⟩
    have hτ0 : τ (L[0]'hj) = (π k).castSucc := by
      rw [hτ_eq_mid _ (List.getElem_mem hj), hL_zero, betaMid_def]
      exact prefixPermMid_apply_level hℓ (prefixB_spec π g ℓ) hx
    have hkB : k ∈ prefixB π g ℓ := Finset.max'_mem _ _
    have hnext_eq : (if h : 0 + 1 < L.length then L[0 + 1] else x.castSucc) = k.castSucc := by
      rcases eq_or_lt_of_le (Finset.le_max' (prefixB π g ℓ) x hx) with hxk | hxk
      · change x = k at hxk
        split_ifs with h1
        · exfalso
          have hlt0 : L[1] < L[0] := hL_pw 0 1 hj h1 Nat.zero_lt_one
          rcases (hL_mem L[1]).mp (List.getElem_mem h1) with h0 | ⟨i, hiB, hxi, _⟩
          · rw [hL_zero, h0] at hlt0; exact lt_irrefl _ hlt0
          · exact not_le_of_gt hxi ((Finset.le_max' (prefixB π g ℓ) i hiB).trans_eq hxk.symm)
        · exact congrArg Fin.castSucc hxk
      · change x < k at hxk
        obtain ⟨r, hr, hreq⟩ :=
          List.getElem_of_mem ((hL_mem k.castSucc).mpr (Or.inr ⟨k, hkB, hxk, rfl⟩))
        have hr_ne : r ≠ 0 := fun h0 ↦ by
          subst h0; rw [hL_zero] at hreq
          have := (prefixB_spec π g ℓ k hkB).1
          have hv := congrArg Fin.val hreq; dsimp [ℓ₀] at hv; omega
        have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
        split_ifs with h1
        · have hlt0 : L[1] < L[0] := hL_pw 0 1 hj h1 Nat.zero_lt_one
          rcases (hL_mem L[1]).mp (List.getElem_mem h1) with h0 | ⟨i, hiB, _, hi_eq⟩
          · rw [hL_zero, h0] at hlt0; exact absurd hlt0 (lt_irrefl _)
          · have hle_k : L[1] ≤ L[r] := by
              rw [hreq, ← hi_eq, Fin.castSucc_le_castSucc_iff]
              exact Finset.le_max' (prefixB π g ℓ) i hiB
            rcases eq_or_lt_of_le hr_pos with rfl | h1r
            · exact hreq
            · exact absurd (hL_pw 1 r h1 hr h1r) (not_lt_of_ge hle_k)
        · omega
    have hk_not : k ∉ π.gGapLevelExcedanceLetterPos g ℓ :=
      (prefixB_iff_not_excp π g ℓ k (prefixB_spec π g ℓ k hkB).1).mp hkB
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hk_not
    rw [hτ0, hnext_eq, Fin.val_castSucc, Fin.val_castSucc]
    omega
  · have hlt0 : L[j + 1] < L[0] := hL_pw 0 (j + 1) hL_pos hj (Nat.zero_lt_succ j)
    have hne0 : L[j + 1] ≠ ℓ₀ := fun h ↦ by rw [hL_zero, h] at hlt0; exact lt_irrefl _ hlt0
    rcases (hL_mem L[j + 1]).mp (List.getElem_mem hj) with h0 | ⟨i, hiB, hxi, hi_eq⟩
    · exact absurd h0 hne0
    · let W := (prefixB π g ℓ).filter fun w ↦ w < i
      have hW_ne : W.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
      let prev := W.max' hW_ne
      have hprev_mem := Finset.mem_filter.mp (Finset.max'_mem W hW_ne)
      have hprevB : prev ∈ prefixB π g ℓ := hprev_mem.1
      have hprev_lt : prev < i := hprev_mem.2
      have hτj : τ (L[j + 1]'hj) = (π prev).castSucc := by
        rw [hτ_eq_mid _ (List.getElem_mem hj), ← hi_eq, betaMid_def]
        exact prefixPermMid_apply_of_mem_gt hℓ (prefixB_spec π g ℓ) hx hiB hxi
      have hnext_eq : (if h : (j + 1) + 1 < L.length then L[(j + 1) + 1] else x.castSucc) =
          prev.castSucc := by
        have hxp_le := Finset.le_max' W x (Finset.mem_filter.mpr ⟨hx, hxi⟩)
        rcases eq_or_lt_of_le hxp_le with hxp | hxp
        · change x = prev at hxp
          split_ifs with h2
          · exfalso
            have hltj : L[j + 2] < L[j + 1] := hL_pw (j + 1) (j + 2) hj h2 (Nat.lt_succ_self _)
            have hlt0' : L[j + 2] < L[0] := lt_trans hltj hlt0
            rcases (hL_mem L[j + 2]).mp (List.getElem_mem h2) with h0 | ⟨w, hwB, hxw, hw_eq⟩
            · rw [hL_zero, h0] at hlt0'; exact lt_irrefl _ hlt0'
            · have hwi : w < i := Fin.castSucc_lt_castSucc_iff.mp (hw_eq ▸ hi_eq ▸ hltj)
              have hwW : w ∈ W := Finset.mem_filter.mpr ⟨hwB, hwi⟩
              exact not_le_of_gt hxw ((Finset.le_max' W w hwW).trans_eq hxp.symm)
          · exact congrArg Fin.castSucc hxp
        · change x < prev at hxp
          obtain ⟨r, hr, hreq⟩ :=
            List.getElem_of_mem ((hL_mem prev.castSucc).mpr (Or.inr ⟨prev, hprevB, hxp, rfl⟩))
          have hj_lt_r : j + 1 < r := by
            by_contra hnot
            rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hrj
            · rw [← hi_eq] at hreq; exact hprev_lt.ne' (Fin.castSucc_inj.mp hreq)
            · have hlt_r : L[j + 1] < L[r] := hL_pw r (j + 1) hr hj hrj
              rw [hreq, ← hi_eq, Fin.castSucc_lt_castSucc_iff] at hlt_r
              exact lt_asymm hprev_lt hlt_r
          split_ifs with h2
          · have hltj : L[j + 2] < L[j + 1] := hL_pw (j + 1) (j + 2) hj h2 (Nat.lt_succ_self _)
            have hlt0' : L[j + 2] < L[0] := lt_trans hltj hlt0
            rcases (hL_mem L[j + 2]).mp (List.getElem_mem h2) with h0 | ⟨w, hwB, _, hw_eq⟩
            · rw [hL_zero, h0] at hlt0'; exact absurd hlt0' (lt_irrefl _)
            · have hwi : w < i := Fin.castSucc_lt_castSucc_iff.mp (hw_eq ▸ hi_eq ▸ hltj)
              have hle_p : L[j + 2] ≤ L[r] := by
                rw [hreq, ← hw_eq, Fin.castSucc_le_castSucc_iff]
                exact Finset.le_max' W w (Finset.mem_filter.mpr ⟨hwB, hwi⟩)
              rcases eq_or_lt_of_le (show j + 2 ≤ r from hj_lt_r) with rfl | hjr
              · exact hreq
              · exact absurd (hL_pw (j + 2) r h2 hr hjr) (not_lt_of_ge hle_p)
          · omega
      have hprev_not : prev ∉ π.gGapLevelExcedanceLetterPos g ℓ :=
        (prefixB_iff_not_excp π g ℓ prev (prefixB_spec π g ℓ prev hprevB).1).mp hprevB
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hprev_not
      rw [hτj, hnext_eq, Fin.val_castSucc, Fin.val_castSucc]
      omega

/-- On `InDomainY`, `betaMap` maps into `InPermSet2`. -/
theorem betaMap_mem_inPermSet2 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hY : InDomainY g ℓ hg hℓ hn π c) :
    InPermSet2 g ℓ hn (betaMap g ℓ hg hℓ hn π c) := by
  obtain ⟨x, hxB, hcx⟩ := (inDomainY_iff g ℓ hg hℓ hn π c).mp hY
  rw [betaMap_eq_betaAt hg hℓ hn hxB hcx, inPermSet2_iff]
  refine ⟨?_, ?_, betaAt_isProperPerm hg hℓ hn hxB⟩
  · rw [betaAt_def]; exact betaGen_inPermSet hg hℓ (prefixB_spec π g ℓ) hxB
  · rw [betaAt_def]; exact betaGen_not_inPermSet1 hℓ (prefixB_spec π g ℓ) hxB

/-- `betaMap` is injective on `InDomainY`. -/
theorem betaMap_injOn {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ betaMap g ℓ hg hℓ hn p.1 p.2)
      {p | InDomainY g ℓ hg hℓ hn p.1 p.2} := by
  rintro ⟨π₁, c₁⟩ hY₁ ⟨π₂, c₂⟩ hY₂ heq
  obtain ⟨x₁, hx₁, hcx₁⟩ := (inDomainY_iff g ℓ hg hℓ hn π₁ c₁).mp hY₁
  obtain ⟨x₂, hx₂, hcx₂⟩ := (inDomainY_iff g ℓ hg hℓ hn π₂ c₂).mp hY₂
  dsimp only at heq
  rw [betaMap_eq_betaAt hg hℓ hn hx₁ hcx₁, betaMap_eq_betaAt hg hℓ hn hx₂ hcx₂,
    betaAt_def, betaAt_def] at heq
  obtain ⟨rfl, rfl⟩ := betaGen_eq_imp_recover hg hℓ hn le_rfl (by omega)
    (prefixB_spec π₁ g ℓ) hx₁ (prefixB_iff_not_excp π₁ g ℓ)
    (prefixB_spec π₂ g ℓ) hx₂ (prefixB_iff_not_excp π₂ g ℓ) heq
  rw [← hcx₁, ← hcx₂]

end Lemma35

end Papers.arxiv_2501_12083
