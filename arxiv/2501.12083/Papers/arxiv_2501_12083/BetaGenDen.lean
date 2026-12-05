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

/-!
# Unified Denert Increment and Recovery for $\beta_{n,g,\ell}$ and $\beta^*_{n,g,\ell}$

This module completes the unified Step 2 and Step 3 Denert-statistic analysis and recovery
argument over arbitrary qualifying prefix index sets `S : Finset (Fin m)` and levels
`ℓ ≤ L ≤ g + ℓ` for `betaGen`.

## Main declarations

* `wordInvCount_nexc_prefixPermMid`: invariance of `gGapLevelNexcWord` inversion count across
  Step 1+2 (`prefixPermMid`).
* `wordInvCount_exc_prefixPermMid`: change in `gGapLevelExcWord` inversion count across Step 1+2.
* `betaGen_gapLevelDen`: unified $(g, L)$-level Denert increment formula for `betaGen`.
* `betaGen_eq_imp_recover`: unified recovery of `(π, x)` from `betaGen π g ℓ hn S x`.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L780--835: Denert increment of
    $\beta_{n,g,\ell}$.
  - L884--893: inverse recovery procedure from $\tau$ via $\theta$ and
    $\sigma$ to $\pi$.
  - L1596--1607: corresponding Denert increment and
    injectivity for $\beta^*_{n,g,\ell}$.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

section BetaGenDenAndRecover

variable {m : ℕ}

/-- Step 1+2 (`prefixPermMid`) preserves the inversion count of `gGapLevelNexcWord g L` when
`ℓ ≤ L ≤ g + ℓ` and `S` agrees with the prefix non-excedance indices at level `L`. -/
theorem wordInvCount_nexc_prefixPermMid {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1}
    {S : Finset (Fin m)} {x : Fin m} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    {L : ℕ} (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    (hSL : ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ S ↔ i ∉ π.gGapLevelExcedanceLetterPos g L)) :
    ((prefixPermMid π g ℓ hn S x).gGapLevelNexcWord g L).wordInvCount =
      (π.gGapLevelNexcWord g L).wordInvCount := by
  let θ := prefixPermMid π g ℓ hn S x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let f (i : Fin m) : Fin (m + 1) :=
    if i < x then i.castSucc
    else if i.val + 1 < ℓ then
      if hne : (S.filter fun j ↦ i < j).Nonempty then
        ((S.filter fun j ↦ i < j).min' hne).castSucc
      else ℓ₀
    else i.succ
  have hf_mem : ∀ i ∉ π.gGapLevelExcedanceLetterPos g L,
      f i ∉ θ.gGapLevelExcedanceLetterPos g L ∧ θ (f i) = (π i).castSucc := by
    intro i hiN
    rw [gapLevelExcp_prefixPermMid_eq_of_level hg hℓ hS hxS hL₁ hL₂ hSL]
    simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply, not_or, not_exists,
      not_and]
    dsimp only [f]
    split_ifs with hix hilt hne
    · have hnot : ¬ (i ∈ S ∧ x ≤ i) := fun h ↦ not_le_of_gt hix h.2
      have hi_lt : i.val + 1 < ℓ := by
        have := (hS x hxS).1; have : i.val < x.val := hix; omega
      have hiS : i ∈ S := (hSL i hi_lt).mpr hiN
      refine ⟨⟨fun h ↦ hix.ne (Fin.castSucc_inj.mp h), fun k hk hkeq ↦ ?_⟩, ?_⟩
      · have hlt : k.castSucc < ℓ₀ := by
          by_contra hnot_k
          have hle : ℓ - 1 ≤ k.val := by
            dsimp [ℓ₀] at hnot_k; exact Fin.le_def.mp (not_lt.mp hnot_k)
          rw [Fin.succAbove_of_le_castSucc ℓ₀ k (not_lt.mp hnot_k)] at hkeq
          have hv := congrArg Fin.val hkeq
          simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ k hlt, Fin.castSucc_inj] at hkeq; subst hkeq
        exact hiN hk
      · rw [prefixPermMid_apply_castSucc_of_lt_notMem (hS i hiS).1 hnot,
          shiftAddLevelVal_eq_castSucc_of_mem hS hiS]
    · let nxt := (S.filter fun j ↦ i < j).min' hne
      have hnxt_mem : nxt ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
      have hi_lt_nxt : i < nxt := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hx_lt_nxt : x < nxt := lt_of_le_of_lt (not_lt.mp hix) hi_lt_nxt
      have hnxt_notL : nxt ∉ π.gGapLevelExcedanceLetterPos g L :=
        (hSL nxt (hS nxt hnxt_mem).1).mp hnxt_mem
      have hiS : i ∈ S := (hSL i hilt).mpr hiN
      have hprev_eq : (S.filter fun j ↦ j < nxt).max'
          ⟨x, Finset.mem_filter.mpr ⟨hxS, hx_lt_nxt⟩⟩ = i := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun w hw ↦ ?_
          obtain ⟨hwS, hwnxt⟩ := Finset.mem_filter.mp hw
          by_contra hwi
          exact not_lt_of_ge (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwS, lt_of_not_ge hwi⟩))
            hwnxt
        · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hiS, hi_lt_nxt⟩)
      refine ⟨⟨fun h ↦ hx_lt_nxt.ne' (Fin.castSucc_inj.mp h), fun k hk hkeq ↦ ?_⟩, ?_⟩
      · have hlt : k.castSucc < ℓ₀ := by
          by_contra hnot_k
          have hle : ℓ - 1 ≤ k.val := by
            dsimp [ℓ₀] at hnot_k; exact Fin.le_def.mp (not_lt.mp hnot_k)
          rw [Fin.succAbove_of_le_castSucc ℓ₀ k (not_lt.mp hnot_k)] at hkeq
          have := (hS nxt hnxt_mem).1; have hv := congrArg Fin.val hkeq
          simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ k hlt, Fin.castSucc_inj] at hkeq; subst hkeq
        exact hnxt_notL hk
      · rw [prefixPermMid_apply_of_mem_gt hℓ hS hxS hnxt_mem hx_lt_nxt, hprev_eq]
    · have hiS : i ∈ S := (hSL i hilt).mpr hiN
      have hmax_eq : S.max' ⟨x, hxS⟩ = i := le_antisymm (by
        by_contra hlt; exact hne ⟨S.max' ⟨x, hxS⟩, Finset.mem_filter.mpr
          ⟨Finset.max'_mem S ⟨x, hxS⟩, lt_of_not_ge hlt⟩⟩) (Finset.le_max' S i hiS)
      refine ⟨⟨fun h ↦ by
          have := (hS x hxS).1; have hv := congrArg Fin.val h; dsimp [ℓ₀] at hv; omega,
        fun k _ hkeq ↦ ℓ₀.succAbove_ne k hkeq⟩, ?_⟩
      rw [prefixPermMid_apply_level hℓ hS hxS, hmax_eq]
    · have hi_ge : ℓ - 1 ≤ i.val := by omega
      have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
        hiN ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π hi_ge).mpr hm)
      refine ⟨⟨fun h ↦ by
          have := (hS x hxS).1; have hv := congrArg Fin.val h; simp at hv; omega,
        fun k hk hkeq ↦ ?_⟩, ?_⟩
      · have hle : ℓ₀ ≤ k.castSucc := by
          by_contra hnot_k
          have hlt_k : k.castSucc < ℓ₀ := not_le.mp hnot_k
          rw [Fin.succAbove_of_castSucc_lt ℓ₀ k hlt_k] at hkeq
          have hlt_v : k.val < ℓ - 1 := by dsimp [ℓ₀] at hlt_k; exact Fin.lt_def.mp hlt_k
          have hv := congrArg Fin.val hkeq
          simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        rw [Fin.succAbove_of_le_castSucc ℓ₀ k hle, Fin.succ_inj] at hkeq; subst hkeq; exact hiN hk
      · rw [prefixPermMid_apply_succ_of_ge (fun j hj ↦ (hS j hj).1) hi_ge,
          shiftAddLevelVal_of_not_excp π g ℓ hi_not_add]
  have hf_lt : ∀ u, u < x → f u = u.castSucc := fun u hu ↦ by
    dsimp only [f]; simp [hu]
  have hf_mid : ∀ u (hux : ¬ u < x) (huℓ : u.val + 1 < ℓ)
      (hne : (S.filter fun j ↦ u < j).Nonempty),
      f u = ((S.filter fun j ↦ u < j).min' hne).castSucc := fun u hux huℓ hne ↦ by
    dsimp only [f]; simp [hux, huℓ, hne]
  have hf_lvl : ∀ u (hux : ¬ u < x) (huℓ : u.val + 1 < ℓ)
      (hne : ¬ (S.filter fun j ↦ u < j).Nonempty),
      f u = ℓ₀ := fun u hux huℓ hne ↦ by
    dsimp only [f]; simp [hux, huℓ, hne]
  have hf_ge : ∀ u (hux : ¬ u < x) (huℓ : ¬ u.val + 1 < ℓ),
      f u = u.succ := fun u hux huℓ ↦ by
    dsimp only [f]; simp [hux, huℓ]
  have hf_strict : ∀ a ∉ π.gGapLevelExcedanceLetterPos g L,
      ∀ b ∉ π.gGapLevelExcedanceLetterPos g L, a < b → f a < f b := by
    intro a ha b hb hab
    by_cases hax : a < x
    · rw [hf_lt a hax]
      by_cases hbx : b < x
      · rw [hf_lt b hbx, Fin.castSucc_lt_castSucc_iff]; exact hab
      · by_cases hbl : b.val + 1 < ℓ
        · by_cases hbne : (S.filter fun j ↦ b < j).Nonempty
          · rw [hf_mid b hbx hbl hbne, Fin.castSucc_lt_castSucc_iff]
            exact lt_trans hab (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2
          · rw [hf_lvl b hbx hbl hbne]
            have := (hS x hxS).1; have : a.val < x.val := hax
            exact Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
        · rw [hf_ge b hbx hbl]
          have := (hS x hxS).1; have : a.val < x.val := hax
          exact Fin.lt_def.mpr (by simp; omega)
    · have hbx : ¬ b < x := fun h ↦ hax (lt_trans hab h)
      by_cases hal : a.val + 1 < ℓ
      · by_cases hane : (S.filter fun j ↦ a < j).Nonempty
        · rw [hf_mid a hax hal hane]
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hane)).1
          have hmem_lt := (hS _ hmem).1
          by_cases hbl : b.val + 1 < ℓ
          · have hmin_le : (S.filter fun j ↦ a < j).min' hane ≤ b :=
              Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨(hSL b hbl).mpr hb, hab⟩)
            by_cases hbne : (S.filter fun j ↦ b < j).Nonempty
            · rw [hf_mid b hbx hbl hbne, Fin.castSucc_lt_castSucc_iff]
              exact lt_of_le_of_lt hmin_le (Finset.mem_filter.mp (Finset.min'_mem _ hbne)).2
            · rw [hf_lvl b hbx hbl hbne]
              exact Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
          · rw [hf_ge b hbx hbl]
            exact Fin.lt_def.mpr (by simp; omega)
        · rw [hf_lvl a hax hal hane]
          have hbl : ¬ b.val + 1 < ℓ := fun hm ↦
            hane ⟨b, Finset.mem_filter.mpr ⟨(hSL b hm).mpr hb, hab⟩⟩
          rw [hf_ge b hbx hbl]
          exact Fin.lt_def.mpr (by dsimp [ℓ₀]; simp; omega)
      · have hbl : ¬ b.val + 1 < ℓ := fun hm ↦ hal (by have : a.val < b.val := hab; omega)
        rw [hf_ge a hax hal, hf_ge b hbx hbl]
        exact Fin.lt_def.mpr (Nat.succ_lt_succ hab)
  let N_π : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ i ∉ π.gGapLevelExcedanceLetterPos g L
  let N_θ : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦ j ∉ θ.gGapLevelExcedanceLetterPos g L
  have himg : N_π.image f = N_θ := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_mem i (Finset.mem_filter.mp hi).2).1⟩) ?_
    rw [Finset.card_image_of_injOn fun a ha b hb h ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact absurd h
          (hf_strict a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2 hab).ne
      · rfl
      · exact absurd h.symm
          (hf_strict b (Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).2 hba).ne]
    have hc_π := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ i ∈ π.gGapLevelExcedanceLetterPos g L)
    have hc_θ := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + 1))))
      (p := fun j ↦ j ∈ θ.gGapLevelExcedanceLetterPos g L)
    have hE_θ : (θ.gGapLevelExcedanceLetterPos g L).card =
        (π.gGapLevelExcedanceLetterPos g L).card + 1 := by
      rw [gapLevelExcp_prefixPermMid_eq_of_level hg hℓ hS hxS hL₁ hL₂ hSL,
        Finset.card_insert_of_notMem (fun hm ↦ by
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
          rw [Fin.succAboveEmb_apply] at hkeq
          have hk_lt : k.castSucc < ℓ₀ := by
            by_contra hnot
            have hle : ℓ - 1 ≤ k.val := by dsimp [ℓ₀] at hnot; exact Fin.le_def.mp (not_lt.mp hnot)
            rw [Fin.succAbove_of_le_castSucc ℓ₀ k (not_lt.mp hnot)] at hkeq
            have := (hS x hxS).1; have hv := congrArg Fin.val hkeq
            simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
          rw [Fin.succAbove_of_castSucc_lt ℓ₀ k hk_lt, Fin.castSucc_inj] at hkeq
          rw [hkeq] at hk; exact (hSL x (hS x hxS).1).mp hxS hk), Finset.card_map]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]
      at hc_π hc_θ
    dsimp only [N_π, N_θ]; omega
  rw [wordInvCount_gapLevelNexcWord_eq_card, wordInvCount_gapLevelNexcWord_eq_card]
  refine (Finset.card_bij (fun p _ ↦ (f p.1, f p.2))
    (fun p hp ↦ by
      obtain ⟨hp12, hp1, hp2, hval⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_strict p.1 hp1 p.2 hp2 hp12,
        (hf_mem p.1 hp1).1, (hf_mem p.2 hp2).1, by
        rw [(hf_mem p.1 hp1).2, (hf_mem p.2 hp2).2, Fin.castSucc_lt_castSucc_iff]; exact hval⟩)
    (fun a ha b hb h ↦ by
      have ha1 := (Finset.mem_filter.mp ha).2.2.1; have ha2 := (Finset.mem_filter.mp ha).2.2.2.1
      have hb1 := (Finset.mem_filter.mp hb).2.2.1; have hb2 := (Finset.mem_filter.mp hb).2.2.2.1
      have hinj : ∀ u v, u ∉ π.gGapLevelExcedanceLetterPos g L →
          v ∉ π.gGapLevelExcedanceLetterPos g L → f u = f v → u = v :=
        fun u v hu hv huv ↦ by
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · exact absurd huv (hf_strict u hu v hv hlt).ne
          · rfl
          · exact absurd huv.symm (hf_strict v hv u hu hgt).ne
      exact Prod.ext (hinj _ _ ha1 hb1 (Prod.ext_iff.mp h).1)
        (hinj _ _ ha2 hb2 (Prod.ext_iff.mp h).2))
    (fun q hq ↦ by
      obtain ⟨hq12, hq1, hq2, hqval⟩ := (Finset.mem_filter.mp hq).2
      have hq1' : q.1 ∈ N_θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩
      have hq2' : q.2 ∈ N_θ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2⟩
      rw [← himg, Finset.mem_image] at hq1' hq2'
      obtain ⟨a, ha, haeq⟩ := hq1'; obtain ⟨b, hb, hbeq⟩ := hq2'
      have haN := (Finset.mem_filter.mp ha).2; have hbN := (Finset.mem_filter.mp hb).2
      have hab : a < b := by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · exact hq12.ne (haeq.symm.trans hbeq)
        · exact lt_asymm hq12 (haeq ▸ hbeq ▸ hf_strict b hbN a haN hba)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, haN, hbN, ?_⟩,
        Prod.ext haeq hbeq⟩
      rw [← Fin.castSucc_lt_castSucc_iff, ← (hf_mem a haN).2, ← (hf_mem b hbN).2, haeq, hbeq]
      exact hqval)).symm

/-- Step 1+2 (`prefixPermMid`) increments the inversion count of `gGapLevelExcWord g L` by
`p' + (q - q')`, where `p'` counts `(g, g + ℓ)`-excedance places left of `x` and `q, q'` count
prefix `(g, L)`- and `(g, g + ℓ)`-excedance places strictly between `x` and `ℓ - 1`. -/
theorem wordInvCount_exc_prefixPermMid {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1}
    {S : Finset (Fin m)} {x : Fin m} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    {L : ℕ} (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    (hSL : ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ S ↔ i ∉ π.gGapLevelExcedanceLetterPos g L)) :
    ((prefixPermMid π g ℓ hn S x).gGapLevelExcWord g L).wordInvCount =
      (π.gGapLevelExcWord g L).wordInvCount +
        ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦ i < x).card +
        (((π.gGapLevelExcedanceLetterPos g L).filter fun i ↦
            x < i ∧ i.val + 1 < ℓ).card -
          ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦
            x < i ∧ i.val + 1 < ℓ).card) := by
  let θ := prefixPermMid π g ℓ hn S x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hx_lt_ℓ₀ : x.castSucc < ℓ₀ := Fin.lt_def.mpr (by have := (hS x hxS).1; dsimp [ℓ₀]; omega)
  have hℓ₀_x : ℓ₀.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt ℓ₀ x hx_lt_ℓ₀
  have hx_notL : x ∉ π.gGapLevelExcedanceLetterPos g L := (hSL x (hS x hxS).1).mp hxS
  have hθ_excp := gapLevelExcp_prefixPermMid_eq_of_level (hn := hn) hg hℓ hS hxS hL₁ hL₂ hSL
  have hθ_succ : ∀ i ∈ π.gGapLevelExcedanceLetterPos g L,
      θ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := by
    intro i hi; refine prefixPermMid_apply_succAbove_of_not_cycle (fun j hj ↦ (hS j hj).1)
      fun ⟨hiS, _⟩ ↦ ?_
    exact (hSL i (hS i hiS).1).mp hiS hi
  have hθ_cmp : ∀ i ∈ π.gGapLevelExcedanceLetterPos g L,
      (θ x.castSucc < θ (ℓ₀.succAbove i) ↔ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)) ∧
      (θ (ℓ₀.succAbove i) < θ x.castSucc ↔ i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
    intro i hi
    rw [prefixPermMid_apply_self hℓ hS hxS, hθ_succ i hi]
    by_cases hi_add : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
    · have hlt := minAddLevelLetter_lt_shiftAddLevelCycle_of_mem π g ℓ
        ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi_add, rfl⟩)
      rw [← shiftAddLevelVal_def] at hlt
      simp [hi_add, hlt, lt_asymm hlt]
    · rw [shiftAddLevelVal_of_not_excp π g ℓ hi_add]
      have h1 : (π i).val + 1 < g + ℓ := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi hi_add; omega
      have h2 := add_le_minAddLevelLetter_val_succ π hn
      have hlt : (π i).castSucc < minAddLevelLetter π g ℓ := Fin.lt_def.mpr (by simp; omega)
      simp [hi_add, hlt, lt_asymm hlt]
  let Iθ := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p ↦
    p.1 < p.2 ∧ p.1 ∈ θ.gGapLevelExcedanceLetterPos g L ∧
      p.2 ∈ θ.gGapLevelExcedanceLetterPos g L ∧ θ p.2 < θ p.1
  let P₁ := Iθ.filter fun p ↦ p.1 ≠ x.castSucc ∧ p.2 ≠ x.castSucc
  let P₂ := Iθ.filter fun p ↦ p.2 = x.castSucc
  let P₃ := Iθ.filter fun p ↦ p.1 = x.castSucc
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  have hd13 : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun p h1 h3 ↦
    (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2
  have hd23 : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun p h2 h3 ↦ by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
    rw [(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h3).2] at hlt
    exact lt_irrefl _ hlt
  have hun : Iθ = P₁ ∪ P₂ ∪ P₃ := by
    ext p; simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p.1 = x.castSucc
      · exact Or.inr ⟨hp, h1⟩
      · by_cases h2 : p.2 = x.castSucc
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hexcl_ℓ : ∀ {i : Fin m},
      i ∈ π.gGapLevelExcedanceLetterPos g L → π i ∈ π.gGapLevelExcl g ℓ :=
    fun {i} hi ↦ (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢
      exact ⟨hi.1, le_trans hL₁ hi.2⟩, rfl⟩
  have hP₁ : P₁.card = (π.gGapLevelExcWord g L).wordInvCount := by
    rw [wordInvCount_gapLevelExcWord_eq_card]
    refine (Finset.card_bij (fun p _ ↦ (ℓ₀.succAbove p.1, ℓ₀.succAbove p.2))
      (fun p hp ↦ by
        obtain ⟨hp12, hp1E, hp2E, hpval⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.strictMono_succAbove ℓ₀ hp12,
          hθ_excp ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p.1, hp1E, rfl⟩),
          hθ_excp ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p.2, hp2E, rfl⟩), ?_⟩,
          fun h ↦ hx_notL (ℓ₀.succAbove_right_injective (h.trans hℓ₀_x.symm) ▸ hp1E),
          fun h ↦ hx_notL (ℓ₀.succAbove_right_injective (h.trans hℓ₀_x.symm) ▸ hp2E)⟩
        rw [hθ_succ p.1 hp1E, hθ_succ p.2 hp2E, shiftAddLevelVal_def, shiftAddLevelVal_def]
        exact shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ (hexcl_ℓ hp2E) _ (hexcl_ℓ hp1E) hpval)
      (fun _ _ _ _ h ↦ Prod.ext (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).1)
        (ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).2))
      (fun q hq ↦ by
        obtain ⟨hqI, hq1_ne, hq2_ne⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq12, hq1E, hq2E, hqval⟩ := Finset.mem_filter.mp hqI
        rw [hθ_excp, Finset.mem_insert, Finset.mem_map] at hq1E hq2E
        obtain ⟨p₁, hp1E, hp1_eq⟩ := hq1E.resolve_left hq1_ne
        obtain ⟨p₂, hp2E, hp2_eq⟩ := hq2E.resolve_left hq2_ne
        have hp12 : p₁ < p₂ := (Fin.strictMono_succAbove ℓ₀).lt_iff_lt.mp
          (by dsimp at hp1_eq hp2_eq; rwa [hp1_eq, hp2_eq])
        have hpval : π p₂ < π p₁ := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
          · exact hp12.ne (π.injective heq)
          · have hmono := shiftAddLevelCycle_strictMonoOn_excl π g ℓ _ (hexcl_ℓ hp1E)
              _ (hexcl_ℓ hp2E) hlt
            rw [← shiftAddLevelVal_def, ← shiftAddLevelVal_def, ← hθ_succ p₁ hp1E,
              ← hθ_succ p₂ hp2E] at hmono
            dsimp at hp1_eq hp2_eq; rw [hp1_eq, hp2_eq] at hmono; exact lt_asymm hqval hmono
        exact ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp12, hp1E, hp2E, hpval⟩,
          Prod.ext hp1_eq hp2_eq⟩)).symm
  have hP₂ : P₂.card =
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦ i < x).card := by
    refine (Finset.card_bij (fun i _ ↦ (ℓ₀.succAbove i, x.castSucc))
      (fun i hi ↦ by
        obtain ⟨hi_add, hix⟩ := Finset.mem_filter.mp hi
        have hiL : i ∈ π.gGapLevelExcedanceLetterPos g L := by
          rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi_add ⊢
          exact ⟨hi_add.1, le_trans hL₂ hi_add.2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← hℓ₀_x]; exact Fin.strictMono_succAbove ℓ₀ hix,
          hθ_excp ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiL, rfl⟩),
          hθ_excp ▸ Finset.mem_insert_self _ _, (hθ_cmp i hiL).1.mpr hi_add⟩, rfl⟩)
      (fun _ _ _ _ h ↦ ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).1)
      (fun q hq ↦ by
        obtain ⟨hqI, hq2_eq⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq12, hq1E, _, hqval⟩ := Finset.mem_filter.mp hqI
        rw [hq2_eq] at hq12 hqval
        rw [hθ_excp, Finset.mem_insert, Finset.mem_map] at hq1E
        obtain ⟨i, hiL, hi_eq⟩ := hq1E.resolve_left hq12.ne
        have hix : i < x := (Fin.strictMono_succAbove ℓ₀).lt_iff_lt.mp
          (by dsimp at hi_eq; rwa [hi_eq, hℓ₀_x])
        exact ⟨i, Finset.mem_filter.mpr ⟨(hθ_cmp i hiL).1.mp
            (by dsimp at hi_eq; rwa [hi_eq]), hix⟩, Prod.ext hi_eq hq2_eq.symm⟩)).symm
  let B := (π.gGapLevelExcedanceLetterPos g L).filter fun i ↦ x < i ∧ i.val + 1 < ℓ
  let A := (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦ x < i ∧ i.val + 1 < ℓ
  have hAB : A ⊆ B := fun i hi ↦ by
    obtain ⟨hi_add, hrest⟩ := Finset.mem_filter.mp hi
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi_add
    exact Finset.mem_filter.mpr ⟨(Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr
      ⟨hi_add.1, le_trans hL₂ hi_add.2⟩, hrest⟩
  have hP₃ : P₃.card = B.card - A.card := by
    rw [← Finset.card_sdiff_of_subset hAB]
    refine (Finset.card_bij (fun i _ ↦ (x.castSucc, ℓ₀.succAbove i))
      (fun i hi ↦ by
        obtain ⟨hiB, hi_not⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hiL, hxi, hiℓ⟩ := Finset.mem_filter.mp hiB
        have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦
          hi_not (Finset.mem_filter.mpr ⟨hm, hxi, hiℓ⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [← hℓ₀_x]; exact Fin.strictMono_succAbove ℓ₀ hxi,
          hθ_excp ▸ Finset.mem_insert_self _ _,
          hθ_excp ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiL, rfl⟩),
          (hθ_cmp i hiL).2.mpr hi_not_add⟩, rfl⟩)
      (fun _ _ _ _ h ↦ ℓ₀.succAbove_right_injective (Prod.ext_iff.mp h).2)
      (fun q hq ↦ by
        obtain ⟨hqI, hq1_eq⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq12, _, hq2E, hqval⟩ := Finset.mem_filter.mp hqI
        rw [hq1_eq] at hq12 hqval
        rw [hθ_excp, Finset.mem_insert, Finset.mem_map] at hq2E
        obtain ⟨i, hiL, hi_eq⟩ := hq2E.resolve_left hq12.ne'
        have hxi : x < i := (Fin.strictMono_succAbove ℓ₀).lt_iff_lt.mp
          (by dsimp at hi_eq; rwa [hℓ₀_x, hi_eq])
        have hi_not_add : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
          (hθ_cmp i hiL).2.mp (by dsimp at hi_eq; rwa [hi_eq])
        have hiℓ : i.val + 1 < ℓ := by
          by_contra hnot
          exact hi_not_add ((mem_gapLevelExcp_level_of_ge hg hℓ hL₁ hL₂ π (by omega)).mp hiL)
        exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hiL, hxi, hiℓ⟩,
            fun hm ↦ hi_not_add (Finset.mem_filter.mp hm).1⟩, Prod.ext hq1_eq.symm hi_eq⟩)).symm
  rw [wordInvCount_gapLevelExcWord_eq_card θ g L]
  change Iθ.card = _
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hP₁, hP₂, hP₃]

/-- Unified $(g, L)$-level Denert increment identity for `betaGen` when `ℓ ≤ L ≤ g + ℓ` and
`S` agrees with the prefix non-excedance indices at level `L`. -/
theorem betaGen_gapLevelDen {π : Perm (Fin m)} {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1}
    {S : Finset (Fin m)} {x : Fin m} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hS : ∀ i ∈ S, i.val + 1 < ℓ ∧ (π i).val + 1 < g + ℓ) (hxS : x ∈ S)
    {L : ℕ} (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    (hSL : ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ S ↔ i ∉ π.gGapLevelExcedanceLetterPos g L)) :
    (betaGen π g ℓ hn S x).gGapLevelDenert g L =
      π.gGapLevelDenert g L + (x.val + g + π.gGapLevelExcedanceCount g ℓ +
        ((π.gGapLevelExcedanceLetterPos g L).filter
          fun i ↦ x < i ∧ i.val + 1 < ℓ).card) := by
  let θ := prefixPermMid π g ℓ hn S x
  let τ := betaGen π g ℓ hn S x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hx_lt_ℓ₀ : x.castSucc < ℓ₀ :=
    Fin.lt_def.mpr (by have := (hS x hxS).1; dsimp [ℓ₀]; omega)
  have hℓ₀_x : ℓ₀.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt ℓ₀ x hx_lt_ℓ₀
  have hx_notL : x ∉ π.gGapLevelExcedanceLetterPos g L := (hSL x (hS x hxS).1).mp hxS
  have hθ_excp :=
    gapLevelExcp_prefixPermMid_eq_of_level (hn := hn) hg hℓ hS hxS hL₁ hL₂ hSL
  have hτ_excp : τ.gGapLevelExcedanceLetterPos g L = θ.gGapLevelExcedanceLetterPos g L :=
    betaGen_gapLevelExcp_level hL₁ hL₂
  have hsum_θ : ∑ j ∈ θ.gGapLevelExcedanceLetterPos g L, (j.val + g) =
      (∑ i ∈ π.gGapLevelExcedanceLetterPos g L, (i.val + g)) + x.val + g +
        π.gGapLevelExcedanceCount g ℓ := by
    rw [hθ_excp, Finset.sum_insert (fun hm ↦ by
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
        exact hx_notL (ℓ₀.succAbove_right_injective
          ((show ℓ₀.succAbove k = x.castSucc from hkeq).trans hℓ₀_x.symm) ▸ hk)),
      Finset.sum_map]
    have hterm : ∀ i ∈ π.gGapLevelExcedanceLetterPos g L, ((ℓ₀.succAboveEmb i).val + g) =
        (i.val + g) + if ℓ - 1 ≤ i.val then 1 else 0 := fun i _ ↦ by
      dsimp [Fin.succAboveEmb_apply]
      rcases lt_or_ge i.castSucc ℓ₀ with h | h
      · have hlt : ¬ (ℓ - 1 ≤ i.val) := by
          have : i.val < ℓ₀.val := h; dsimp [ℓ₀] at this; omega
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ i h, Fin.val_castSucc,
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt), add_zero]
      · have hge : ℓ - 1 ≤ i.val := h
        rw [Fin.succAbove_of_le_castSucc ℓ₀ i h, Fin.val_succ,
          ite_eq_left_iff.mpr (fun h' ↦ absurd hge h')]
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, smul_eq_mul, mul_one, add_zero,
      card_filter_lt_of_ge_level hg hℓ π hL₁ hL₂, Fin.val_castSucc]
    omega
  have hnexc_τ : τ.gGapLevelNexcWord g L = θ.gGapLevelNexcWord g L := by
    rw [Perm.gGapLevelNexcWord_def, Perm.gGapLevelNexcWord_def, hτ_excp]
    refine List.map_congr_left fun j hj ↦ ?_
    have hjN : j ∉ θ.gGapLevelExcedanceLetterPos g L :=
      decide_eq_true_eq.mp (List.mem_filter.mp hj).2
    refine betaGen_apply_of_not_left_excp j fun ⟨_, hj_add⟩ ↦ hjN ?_
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hj_add ⊢
    exact ⟨hj_add.1, le_trans hL₂ hj_add.2⟩
  have hexc_rot := wordInvCount_gapLevelExcWord_rotDownPerm_mul θ hg hℓ hL₁ hL₂
    (pos := x.castSucc) (by simpa using (hS x hxS).1)
    (mem_gapLevelExcp_prefixPermMid_self hℓ hS hxS)
    (prefixPermMid_apply_self_eq_min' hg hℓ hS hxS)
  have hβ_word : (τ.gGapLevelExcWord g L).wordInvCount =
      ((rotDownPerm θ g ℓ * θ).gGapLevelExcWord g L).wordInvCount := by
    dsimp only [τ, θ]; rw [betaGen_def]
  let L_add := (θ.gGapLevelExcedanceLetterPos g (g + ℓ)).filter
    fun j : Fin (m + 1) ↦ j.val + 1 < ℓ
  have hL_lt : (L_add.filter fun j ↦ j < x.castSucc).card =
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦ i < x).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.val,
        have hjx : j < x.castSucc := (Finset.mem_filter.mp hj).2
        lt_trans hjx x.isLt⟩)
      (fun j hj ↦ by
        obtain ⟨hjA, hjx⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjE, hjℓ⟩ := Finset.mem_filter.mp hjA
        rw [mem_gapLevelExcp_add_prefixPermMid_iff hg hℓ hS hxS] at hjE
        obtain ⟨i, hiE, rfl⟩ := hjE.resolve_left hjx.ne
        have hilt : i.castSucc < ℓ₀ := by
          by_contra hnot
          have hle : ℓ - 1 ≤ i.val := by
            dsimp [ℓ₀] at hnot; exact Fin.le_def.mp (not_lt.mp hnot)
          rw [Fin.succAbove_of_le_castSucc ℓ₀ i (not_lt.mp hnot)] at hjℓ
          simp only [Fin.val_succ] at hjℓ; omega
        have hsucc := Fin.succAbove_of_castSucc_lt ℓ₀ i hilt
        rw [hsucc] at hjx
        have hmem : i ∈ (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter fun i ↦ i < x :=
          Finset.mem_filter.mpr ⟨hiE, Fin.castSucc_lt_castSucc_iff.mp hjx⟩
        convert hmem using 1
        exact Fin.ext ((congrArg Fin.val hsucc).trans (Fin.val_castSucc i)))
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun i hi ↦ by
        obtain ⟨hiE, hix⟩ := Finset.mem_filter.mp hi
        have hilt : i.castSucc < ℓ₀ :=
          lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hix) hx_lt_ℓ₀
        have hiℓ : i.val + 1 < ℓ := by
          have := (hS x hxS).1; have : i.val < x.val := hix; omega
        refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_gapLevelExcp_add_prefixPermMid_iff hg hℓ hS hxS _).mpr
            (Or.inr ⟨i, hiE, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩), hiℓ⟩,
          Fin.castSucc_lt_castSucc_iff.mpr hix⟩, Fin.ext rfl⟩)
  have hL_gt : (L_add.filter fun j ↦ x.castSucc < j).card =
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter
        fun i ↦ x < i ∧ i.val + 1 < ℓ).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.val,
        have hjℓ : j.val + 1 < ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        by omega⟩)
      (fun j hj ↦ by
        obtain ⟨hjA, hxj⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjE, hjℓ⟩ := Finset.mem_filter.mp hjA
        rw [mem_gapLevelExcp_add_prefixPermMid_iff hg hℓ hS hxS] at hjE
        obtain ⟨i, hiE, rfl⟩ := hjE.resolve_left hxj.ne'
        have hilt : i.castSucc < ℓ₀ := by
          by_contra hnot
          have hle : ℓ - 1 ≤ i.val := by
            dsimp [ℓ₀] at hnot; exact Fin.le_def.mp (not_lt.mp hnot)
          rw [Fin.succAbove_of_le_castSucc ℓ₀ i (not_lt.mp hnot)] at hjℓ
          simp only [Fin.val_succ] at hjℓ; omega
        have hsucc := Fin.succAbove_of_castSucc_lt ℓ₀ i hilt
        rw [hsucc] at hxj hjℓ
        have hmem : i ∈ (π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter
            fun i ↦ x < i ∧ i.val + 1 < ℓ :=
          Finset.mem_filter.mpr ⟨hiE, Fin.castSucc_lt_castSucc_iff.mp hxj, hjℓ⟩
        convert hmem using 1
        exact Fin.ext ((congrArg Fin.val hsucc).trans (Fin.val_castSucc i)))
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun i hi ↦ by
        obtain ⟨hiE, hxi, hiℓ⟩ := Finset.mem_filter.mp hi
        have hilt : i.castSucc < ℓ₀ := Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
        refine ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_gapLevelExcp_add_prefixPermMid_iff hg hℓ hS hxS _).mpr
            (Or.inr ⟨i, hiE, Fin.succAbove_of_castSucc_lt ℓ₀ i hilt⟩), hiℓ⟩,
          Fin.castSucc_lt_castSucc_iff.mpr hxi⟩, Fin.ext rfl⟩)
  have hle_q :
      ((π.gGapLevelExcedanceLetterPos g (g + ℓ)).filter
        fun i ↦ x < i ∧ i.val + 1 < ℓ).card ≤
      ((π.gGapLevelExcedanceLetterPos g L).filter
        fun i ↦ x < i ∧ i.val + 1 < ℓ).card :=
    Finset.card_le_card fun i hi ↦ by
      obtain ⟨hi_add, hrest⟩ := Finset.mem_filter.mp hi
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi_add
      exact Finset.mem_filter.mpr
        ⟨(Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr
          ⟨hi_add.1, le_trans hL₂ hi_add.2⟩, hrest⟩
  have hexc_θ := wordInvCount_exc_prefixPermMid (hn := hn) hg hℓ hS hxS hL₁ hL₂ hSL
  have hnexc_θ := wordInvCount_nexc_prefixPermMid (hn := hn) hg hℓ hS hxS hL₁ hL₂ hSL
  dsimp only [L_add] at hL_lt hL_gt
  dsimp only [θ, τ] at hexc_rot hβ_word
  rw [hL_lt, hL_gt] at hexc_rot
  rw [Perm.gGapLevelDenert_eq_sum_add_wordInvCount,
    Perm.gGapLevelDenert_eq_sum_add_wordInvCount, hτ_excp, hsum_θ, hnexc_τ, hnexc_θ, hβ_word]
  omega

private lemma gapLevelExcl_add_shiftAddLevel_mul_insertMaxPerm {m g ℓ : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) (π : Perm (Fin m)) :
    let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
    (shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  dsimp only
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let σ := shiftAddLevelCycle π g ℓ * Perm.insertMaxPerm ℓ₀ π
  let T := insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)
  have hσ_excp : ∀ j : Fin (m + 1), j ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      j = ℓ₀ ∨ ∃ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ), ℓ₀.succAbove i = j := fun j ↦ by
    rcases eq_or_ne j ℓ₀ with rfl | hjℓ
    · have hmin := add_le_minAddLevelLetter_val_succ π hn
      have hℓ_in : ℓ₀ ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mul_apply,
          Perm.insertMaxPerm_apply_self, ← minAddLevelLetter_def]
        dsimp [ℓ₀]; omega
      simp [hℓ_in]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjℓ
      have hne_ℓ : ℓ₀.succAbove i ≠ ℓ₀ := ℓ₀.succAbove_ne i
      have hval : σ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := by
        rw [Perm.mul_apply, Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]
      have hiff : ℓ₀.succAbove i ∈ σ.gGapLevelExcedanceLetterPos g (g + ℓ) ↔
          i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, hval]
        rcases lt_or_ge i.castSucc ℓ₀ with hilt | hile
        · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hilt, Fin.val_castSucc]
          exact mem_excp_add_shiftAddLevelVal_iff π g ℓ i
        · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hile, Fin.val_succ]
          constructor
          · intro ⟨h1, h2⟩
            exact (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mp ⟨by omega, h2⟩
          · intro hiE
            have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
              (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
            have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
              rw [shiftAddLevelVal_def]
              exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
            rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; omega
      rw [hiff]
      refine ⟨fun hiE ↦ Or.inr ⟨i, hiE, rfl⟩, ?_⟩
      rintro (heq | ⟨k, hk, hkeq⟩)
      · exact absurd heq hne_ℓ
      · exact (ℓ₀.succAbove_right_injective hkeq) ▸ hk
  have hpre :
      (σ.gGapLevelExcedanceLetterPos g (g + ℓ)).image σ =
        T.image (shiftAddLevelCycle π g ℓ) := by
    ext w; simp only [Finset.mem_image, hσ_excp]
    constructor
    · rintro ⟨j, rfl | ⟨i, hiE, rfl⟩, rfl⟩
      · exact ⟨Fin.last m, Finset.mem_insert_self _ _, by
          rw [Perm.mul_apply, Perm.insertMaxPerm_apply_self]⟩
      · exact ⟨(π i).castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩),
          by rw [Perm.mul_apply, Perm.insertMaxPerm_apply_succAbove]⟩
    · rintro ⟨u, huT, rfl⟩
      rcases Finset.mem_insert.mp huT with rfl | huM
      · exact ⟨ℓ₀, Or.inl rfl, by rw [Perm.mul_apply, Perm.insertMaxPerm_apply_self]⟩
      · obtain ⟨v, hvE, rfl⟩ := Finset.mem_map.mp huM
        obtain ⟨i, hiE, rfl⟩ := (Perm.mem_gGapLevelExcl_iff _ _ _ _).mp hvE
        exact ⟨ℓ₀.succAbove i, Or.inr ⟨i, hiE, rfl⟩,
          by rw [Perm.mul_apply, Perm.insertMaxPerm_apply_succAbove, Fin.castSuccEmb_apply]⟩
  rw [Perm.gGapLevelExcl_def, hpre, shiftAddLevelCycle_image_excl_add]

/-- Unified inverse recovery for `betaGen`: if `betaGen π₁ g ℓ hn S₁ x₁ = betaGen π₂ g ℓ hn S₂ x₂`
and `S₁, S₂` match the prefix non-excedance indices at a common level `L` with `ℓ ≤ L ≤ g + ℓ`,
then `π₁ = π₂` and `x₁ = x₂`. -/
theorem betaGen_eq_imp_recover {g ℓ L : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) (hL₁ : ℓ ≤ L) (hL₂ : L ≤ g + ℓ)
    {π₁ π₂ : Perm (Fin m)} {S₁ S₂ : Finset (Fin m)} {x₁ x₂ : Fin m}
    (hS₁ : ∀ i ∈ S₁, i.val + 1 < ℓ ∧ (π₁ i).val + 1 < g + ℓ) (hxS₁ : x₁ ∈ S₁)
    (hSL₁ : ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ S₁ ↔ i ∉ π₁.gGapLevelExcedanceLetterPos g L))
    (hS₂ : ∀ i ∈ S₂, i.val + 1 < ℓ ∧ (π₂ i).val + 1 < g + ℓ) (hxS₂ : x₂ ∈ S₂)
    (hSL₂ : ∀ i : Fin m, i.val + 1 < ℓ →
      (i ∈ S₂ ↔ i ∉ π₂.gGapLevelExcedanceLetterPos g L))
    (heq : betaGen π₁ g ℓ hn S₁ x₁ = betaGen π₂ g ℓ hn S₂ x₂) :
    π₁ = π₂ ∧ x₁ = x₂ := by
  have hne₁ : (leftExcpSet g ℓ (betaGen π₁ g ℓ hn S₁ x₁)).Nonempty :=
    leftExcpSet_nonempty_of_inPermSet_not_inPermSet1 hg hℓ hn
      (betaGen_inPermSet hg hℓ hS₁ hxS₁) (betaGen_not_inPermSet1 hℓ hS₁ hxS₁)
  have hne₂ : (leftExcpSet g ℓ (betaGen π₂ g ℓ hn S₂ x₂)).Nonempty := heq ▸ hne₁
  have hx_eq : x₁ = x₂ := Fin.castSucc_inj.mp (by
    rw [← maxLeftExcpPos_betaGen hg hℓ hS₁ hxS₁ hne₁,
      ← maxLeftExcpPos_betaGen hg hℓ hS₂ hxS₂ hne₂]
    congr 1)
  subst hx_eq
  have hrot_eq : rotDownPerm (prefixPermMid π₁ g ℓ hn S₁ x₁) g ℓ =
      rotDownPerm (prefixPermMid π₂ g ℓ hn S₂ x₁) g ℓ := by
    rw [← rotDownPerm_betaGen (π := π₁) (hn := hn) (S := S₁) (x := x₁),
      ← rotDownPerm_betaGen (π := π₂) (hn := hn) (S := S₂) (x := x₁), heq]
  have hθ_eq : prefixPermMid π₁ g ℓ hn S₁ x₁ = prefixPermMid π₂ g ℓ hn S₂ x₁ := by
    have h1 := heq; rw [betaGen_def, betaGen_def, hrot_eq, mul_left_cancel_iff] at h1; exact h1
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hU_eq : S₁.filter (fun i ↦ x₁.val ≤ i.val) = S₂.filter (fun i ↦ x₁.val ≤ i.val) := by
    ext i; simp only [Finset.mem_filter]
    have hmem : ∀ (π : Perm (Fin m)) (S : Finset (Fin m))
        (hS : ∀ j ∈ S, j.val + 1 < ℓ ∧ (π j).val + 1 < g + ℓ) (hxS : x₁ ∈ S)
        (hSL : ∀ j : Fin m, j.val + 1 < ℓ →
          (j ∈ S ↔ j ∉ π.gGapLevelExcedanceLetterPos g L))
        (hi_le : x₁.val ≤ i.val),
        i ∈ S ↔ i = x₁ ∨ (x₁ < i ∧ i.val + 1 < ℓ ∧
          i.castSucc ∉ (prefixPermMid π g ℓ hn S x₁).gGapLevelExcedanceLetterPos g L) := by
      intro π S hS hxS hSL hi_le
      rw [gapLevelExcp_prefixPermMid_eq_of_level hg hℓ hS hxS hL₁ hL₂ hSL]
      simp only [Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply, not_or, not_exists,
        not_and]
      rcases eq_or_lt_of_le hi_le with hxi | hxi
      · have : i = x₁ := Fin.ext hxi.symm; subst this; simp [hxS]
      · have hxi' : x₁ < i := Fin.lt_def.mpr hxi
        refine ⟨fun hiS ↦ Or.inr ⟨hxi', (hS i hiS).1, fun heq_x ↦ hxi'.ne'
            (Fin.castSucc_inj.mp heq_x), fun k hk hkeq ↦ ?_⟩, ?_⟩
        · have hilt : k.castSucc < ℓ₀ := by
            by_contra hnot
            have hle : ℓ - 1 ≤ k.val := by
              dsimp [ℓ₀] at hnot; exact Fin.le_def.mp (not_lt.mp hnot)
            rw [Fin.succAbove_of_le_castSucc ℓ₀ k (not_lt.mp hnot)] at hkeq
            have := (hS i hiS).1; have hv := congrArg Fin.val hkeq
            simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
          rw [Fin.succAbove_of_castSucc_lt ℓ₀ k hilt, Fin.castSucc_inj] at hkeq
          rw [hkeq] at hk; exact (hSL i (hS i hiS).1).mp hiS hk
        · rintro (rfl | ⟨_, hiℓ, _, hnot⟩)
          · exact absurd hxi' (lt_irrefl _)
          · exact (hSL i hiℓ).mpr fun hiL ↦ hnot i hiL
              (Fin.succAbove_of_castSucc_lt ℓ₀ i (Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)))
    constructor
    · rintro ⟨hi1, hi_le⟩
      exact ⟨((hmem π₂ S₂ hS₂ hxS₂ hSL₂ hi_le).mpr (by
        have h1 := (hmem π₁ S₁ hS₁ hxS₁ hSL₁ hi_le).mp hi1
        rwa [hθ_eq] at h1)), hi_le⟩
    · rintro ⟨hi2, hi_le⟩
      exact ⟨((hmem π₁ S₁ hS₁ hxS₁ hSL₁ hi_le).mpr (by
        have h2 := (hmem π₂ S₂ hS₂ hxS₂ hSL₂ hi_le).mp hi2
        rwa [← hθ_eq] at h2)), hi_le⟩
  have hcyc_eq : prefixCycleList S₁ x₁ ℓ₀ = prefixCycleList S₂ x₁ ℓ₀ := by
    rw [prefixCycleList_def, prefixCycleList_def, hU_eq]
  have hσ_eq : shiftAddLevelCycle π₁ g ℓ * Perm.insertMaxPerm ℓ₀ π₁ =
      shiftAddLevelCycle π₂ g ℓ * Perm.insertMaxPerm ℓ₀ π₂ := by
    have h1 := hθ_eq
    rw [prefixPermMid_def, prefixPermMid_def] at h1
    change _ * (prefixCycleList S₁ x₁ ℓ₀).formPerm =
      _ * (prefixCycleList S₂ x₁ ℓ₀).formPerm at h1
    rwa [hcyc_eq, mul_right_cancel_iff] at h1
  have hExcl_eq : π₁.gGapLevelExcl g (g + ℓ) = π₂.gGapLevelExcl g (g + ℓ) := by
    have hσ_ex := congrArg (fun σ : Perm (Fin (m + 1)) ↦ σ.gGapLevelExcl g (g + ℓ)) hσ_eq
    rw [gapLevelExcl_add_shiftAddLevel_mul_insertMaxPerm hg hℓ hn π₁,
      gapLevelExcl_add_shiftAddLevel_mul_insertMaxPerm hg hℓ hn π₂] at hσ_ex
    ext v
    have hmem_v := congrArg (fun T : Finset (Fin (m + 1)) ↦ v.castSucc ∈ T) hσ_ex
    simpa [Fin.castSucc_ne_last] using hmem_v
  have hshift_eq : shiftAddLevelCycle π₁ g ℓ = shiftAddLevelCycle π₂ g ℓ := by
    rw [shiftAddLevelCycle_def, shiftAddLevelCycle_def, Perm.gapLevelLiuCycleList_def,
      Perm.gapLevelLiuCycleList_def, Perm.gapLevelLiuTail_def, Perm.gapLevelLiuTail_def,
      hExcl_eq]
  have hins_eq : Perm.insertMaxPerm ℓ₀ π₁ = Perm.insertMaxPerm ℓ₀ π₂ := by
    rw [hshift_eq, mul_left_cancel_iff] at hσ_eq; exact hσ_eq
  refine ⟨Equiv.ext fun i ↦ ?_, rfl⟩
  simpa only [Perm.insertMaxPerm_apply_succAbove, Fin.castSucc_inj] using
    DFunLike.congr_fun hins_eq (ℓ₀.succAbove i)

end BetaGenDenAndRecover

end Papers.arxiv_2501_12083
