module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.ParentDistance

import Mathlib.Data.Finset.Card

/-!
# Approximate Cartesian Forest Matching (`arXiv:2506.02704`, §4)

Formalizes Section 4 (`main.tex:447-484`): the adjacent-swap `≤ 3` mismatch theorem for the
Skipped-Number representation (both signed and absolute-value forms, with sharpness witness)
and prefix/suffix invariance of `PD` and `PD_RL` under single substitutions and deletions.
-/

public section

namespace Papers.arxiv_2506_02704

/-! ### Section 4: Approximate Cartesian Forest Matching (`main.tex:447-484`) -/

/-- Swap the adjacent elements at 0-based positions `i` and `i + 1` in `x`. -/
def swapAdj {α : Type*} (x : List α) (i : ℕ) : List α :=
  if h : i + 1 < x.length then
    (x.set i x[i + 1]).set (i + 1) x[i]
  else x

@[simp] theorem length_swapAdj {α : Type*} (x : List α) (i : ℕ) :
    (swapAdj x i).length = x.length := by
  unfold swapAdj
  split_ifs <;> simp

/-- Element access on `swapAdj x i` when `i + 1 < x.length`. -/
theorem swapAdj_getElem {α : Type*} {x : List α} {i : ℕ} (hi : i + 1 < x.length)
    (k : ℕ) (hk : k < (swapAdj x i).length) :
    (swapAdj x i)[k] =
      if k = i then x[i + 1]
      else if k = i + 1 then x[i]
      else x[k]'(by simpa using hk) := by
  have hk' : k < x.length := by simpa using hk
  simp only [swapAdj, hi, ↓reduceDIte]
  by_cases h1 : k = i + 1
  · subst h1
    simp [List.getElem_set_self]
  · rw [List.getElem_set_ne (by omega)]
    by_cases h2 : k = i
    · subst h2; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      simp [h2, h1]

/-- Swapping adjacent elements twice recovers the original sequence. -/
theorem swapAdj_swapAdj {α : Type*} (x : List α) (i : ℕ) :
    swapAdj (swapAdj x i) i = x := by
  by_cases hi : i + 1 < x.length
  · refine List.ext_getElem (by simp) ?_
    intro k hk1 hk2
    rw [swapAdj_getElem (by simpa using hi), swapAdj_getElem hi, swapAdj_getElem hi,
      swapAdj_getElem hi]
    by_cases h1 : k = i
    · simp only [h1, ↓reduceIte, show i + 1 ≠ i by omega]
    · by_cases h2 : k = i + 1
      · simp only [h2, ↓reduceIte, show i + 1 ≠ i by omega]
      · simp only [h1, h2, ↓reduceIte]
  · simp [swapAdj, hi]

private theorem skippedNumberAt_congr {α : Type*} [LinearOrder α] {u v : List α} (h : u = v)
    (k : ℕ) (hu : k < u.length) (hv : k < v.length) :
    skippedNumberAt u ⟨k, hu⟩ = skippedNumberAt v ⟨k, hv⟩ := by
  subst h; rfl

/-- Core asymmetric case: if `x[i] < x[i + 1]`, then every position `h` where
`skippedNumberAt x h ≠ skippedNumberAt (swapAdj x i) h` belongs to `{i, i + 1}` or is the
referent `r_b = referentAt x (i + 1)`. -/
private theorem skippedNumberAt_swapAdj_eq_of_lt {α : Type*} [LinearOrder α]
    (x : List α) (i : ℕ) (hi : i + 1 < x.length) (hord : x[i] < x[i + 1])
    (h : Fin x.length)
    (hne_i : h.val ≠ i) (hne_i1 : h.val ≠ i + 1)
    (hne_rb : ((h.val + 1 : ℕ) : ℤ) ≠ referentAt x ⟨i + 1, hi⟩) :
    skippedNumberAt x h = skippedNumberAt (swapAdj x i) ⟨h.val, by simp⟩ := by
  set y := swapAdj x i
  have hy_len : y.length = x.length := length_swapAdj x i
  set hy : Fin y.length := ⟨h.val, hy_len.symm ▸ h.isLt⟩
  have hy_get : ∀ (k : ℕ) (hk : k < x.length),
      y[k]'(hy_len.symm ▸ hk) =
        if k = i then x[i + 1] else if k = i + 1 then x[i] else x[k] := fun k hk =>
    swapAdj_getElem hi k (hy_len.symm ▸ hk)
  have hyi : y[i]'(by omega) = x[i + 1] := by simpa using hy_get i (by omega)
  have hyi1 : y[i + 1]'(by omega) = x[i] := by
    simpa [show i + 1 ≠ i by omega] using hy_get (i + 1) hi
  have hyh : y[hy] = x[h] := by
    simpa [hy, hne_i, hne_i1] using hy_get h.val h.isLt
  -- Step 1: Compare `skippedCountAt x h` and `skippedCountAt y hy`.
  have hcnt : skippedCountAt x h = skippedCountAt y hy := by
    rw [skippedCountAt_eq, skippedCountAt_eq]
    by_cases hh_lt : h.val < i
    · -- All `j < h` and `k ≤ h` lie below `i`, so `x` and `y` agree on `[0..h]`.
      refine Finset.card_bij (fun j _ => ⟨j.val, hy_len.symm ▸ j.isLt⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with ⟨hjh, href⟩
        have ⟨_, hle, hmid⟩ := (referentAt_eq_succ_iff x j h).mp href
        refine ⟨hjh, (referentAt_eq_succ_iff y ⟨j.val, hy_len.symm ▸ j.isLt⟩ hy).mpr ?_⟩
        have hj_lt : j.val < i := by change j.val < h.val at hjh; omega
        have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
          simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using hy_get j.val j.isLt
        refine ⟨hjh, by simpa [hyj, hyh] using hle, fun k hjk hkh => ?_⟩
        have hk_lt : k.val < i := by change k.val < h.val at hkh; omega
        have hyk : y[k] = x[k.val]'(by omega) := by
          simpa [show k.val ≠ i by omega, show k.val ≠ i + 1 by omega] using hy_get k.val (by omega)
        change y[j.val]'(hy_len.symm ▸ j.isLt) < y[k]
        rw [hyj, hyk]
        exact hmid ⟨k.val, by omega⟩ hjk hkh
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (Fin.val (n := y.length)) heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨hjh, href⟩
        have ⟨_, hle, hmid⟩ := (referentAt_eq_succ_iff y j hy).mp href
        have hj_lt : j.val < i := by change j.val < h.val at hjh; omega
        have hyj : y[j] = x[j.val]'(by omega) := by
          simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using hy_get j.val (by omega)
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjh, ?_⟩, Fin.ext rfl⟩
        rw [referentAt_eq_succ_iff]
        refine ⟨hjh, by simpa [hyj, hyh] using hle, fun k hjk hkh => ?_⟩
        have hk_lt : k.val < i := by change k.val < h.val at hkh; omega
        have hyk : y[k.val]'(hy_len.symm ▸ k.isLt) = x[k] := by
          simpa [show k.val ≠ i by omega, show k.val ≠ i + 1 by omega] using hy_get k.val k.isLt
        change x[j.val]'(by omega) < x[k]
        rw [← hyj, ← hyk]
        exact hmid ⟨k.val, hy_len.symm ▸ k.isLt⟩ hjk hkh
    · -- Here `i + 1 < h.val`.
      have hh_gt : i + 1 < h.val := by omega
      -- For `j < h` with `j ≠ i, i + 1`: `referentAt x j = h + 1 ↔ referentAt y j = h + 1`.
      have href_other : ∀ (j : Fin x.length), j < h → j.val ≠ i → j.val ≠ i + 1 →
          (referentAt x j = ((h.val + 1 : ℕ) : ℤ) ↔
            referentAt y ⟨j.val, hy_len.symm ▸ j.isLt⟩ = ((hy.val + 1 : ℕ) : ℤ)) := by
        intro j hjh hji hji1
        let jy : Fin y.length := ⟨j.val, hy_len.symm ▸ j.isLt⟩
        have hyj : y[jy] = x[j] := by
          simpa [jy, hji, hji1] using hy_get j.val j.isLt
        change referentAt x j = ((h.val + 1 : ℕ) : ℤ) ↔
          referentAt y jy = ((hy.val + 1 : ℕ) : ℤ)
        rw [referentAt_eq_succ_iff x j h, referentAt_eq_succ_iff y jy hy]
        have hmid_iff :
            (∀ k : Fin x.length, j < k → k < h → x[j] < x[k]) ↔
            (∀ k : Fin y.length, jy < k → k < hy → y[jy] < y[k]) := by
          rw [hyj]
          constructor
          · intro hall k hjk hkh
            by_cases hki : k.val = i
            · have hk1 : j.val < i := by change j.val < k.val at hjk; omega
              have := hall ⟨i + 1, hi⟩ (by change j.val < i + 1; omega)
                (by change i + 1 < h.val; omega)
              simpa [hki, hyi] using this
            · by_cases hki1 : k.val = i + 1
              · have hk1 : j.val < i := by change j.val < k.val at hjk; omega
                have := hall ⟨i, by omega⟩ (by change j.val < i; omega)
                  (by change i < h.val; omega)
                simpa [hki1, hyi1] using this
              · have hyk : y[k] = x[k.val]'(by omega) := by
                  simpa [hki, hki1] using hy_get k.val (by omega)
                rw [hyk]
                exact hall ⟨k.val, by omega⟩ hjk hkh
          · intro hall k hjk hkh
            by_cases hki : k.val = i
            · have hk1 : j.val < i := by change j.val < k.val at hjk; omega
              have := hall ⟨i + 1, by omega⟩ (by change j.val < i + 1; omega)
                (by change i + 1 < h.val; omega)
              simpa [hki, hyi1] using this
            · by_cases hki1 : k.val = i + 1
              · have hk1 : j.val < i := by change j.val < k.val at hjk; omega
                have := hall ⟨i, by omega⟩ (by change j.val < i; omega)
                  (by change i < h.val; omega)
                simpa [hki1, hyi] using this
              · have hyk : y[k.val]'(hy_len.symm ▸ k.isLt) = x[k] := by
                  simpa [hki, hki1] using hy_get k.val k.isLt
                rw [← hyk]
                exact hall ⟨k.val, hy_len.symm ▸ k.isLt⟩ hjk hkh
        have hjh' : jy < hy := hjh
        rw [hyj] at hmid_iff
        simp only [hyj, hyh, hjh, hjh', true_and]
        exact and_congr_right fun _ => hmid_iff
      -- `j = i` in `x` vs `j = i + 1` in `y`: same value `x[i]` and matching suffixes past `i + 1`.
      have href_a : referentAt x ⟨i, by omega⟩ = ((h.val + 1 : ℕ) : ℤ) ↔
          referentAt y ⟨i + 1, by omega⟩ = ((hy.val + 1 : ℕ) : ℤ) := by
        let ix : Fin x.length := ⟨i, by omega⟩
        let i1y : Fin y.length := ⟨i + 1, by omega⟩
        have hyi1' : y[i1y] = x[ix] := hyi1
        change referentAt x ix = ((h.val + 1 : ℕ) : ℤ) ↔
          referentAt y i1y = ((hy.val + 1 : ℕ) : ℤ)
        rw [referentAt_eq_succ_iff x ix h, referentAt_eq_succ_iff y i1y hy]
        have hlt1 : ix < h := by change i < h.val; omega
        have hlt2 : i1y < hy := by change i + 1 < h.val; omega
        simp only [hyi1', hyh, hlt1, hlt2, true_and]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · intro hall k hk1 hk2
          have hki : k.val ≠ i := by change i + 1 < k.val at hk1; omega
          have hki1 : k.val ≠ i + 1 := by change i + 1 < k.val at hk1; omega
          have hyk : y[k] = x[k.val]'(by omega) := by
            simpa [hki, hki1] using hy_get k.val (by omega)
          rw [hyk]
          exact hall ⟨k.val, by omega⟩ (by change i < k.val; change i + 1 < k.val at hk1; omega) hk2
        · intro hall k hk1 hk2
          by_cases hki1 : k.val = i + 1
          · simpa [hki1] using hord
          · have hkgt : i + 1 < k.val := by change i < k.val at hk1; omega
            have hyk : y[k.val]'(hy_len.symm ▸ k.isLt) = x[k] := by
              simpa [show k.val ≠ i by omega, hki1] using hy_get k.val k.isLt
            rw [← hyk]
            exact hall ⟨k.val, hy_len.symm ▸ k.isLt⟩ hkgt hk2
      -- At `j = i + 1` in `x`: `referentAt x (i + 1) ≠ h + 1` by `hne_rb`.
      -- At `j = i` in `y`: `y[i] = x[i + 1] > x[i] = y[i + 1]`, so `referentAt y i = i + 2`.
      have href_yi_ne : referentAt y ⟨i, by omega⟩ ≠ ((hy.val + 1 : ℕ) : ℤ) := by
        intro heq
        have ⟨_, _, hmid⟩ := (referentAt_eq_succ_iff y ⟨i, by omega⟩ hy).mp heq
        have hlt_y : y[i]'(by omega) < y[i + 1]'(by omega) :=
          hmid ⟨i + 1, by omega⟩ (by change i < i + 1; omega) hh_gt
        rw [hyi, hyi1] at hlt_y
        exact not_lt.mpr (le_of_lt hord) hlt_y
      -- Biject the two filtered Finsets by swapping `i ↔ i + 1` and fixing all other indices!
      have hi_lt : i < x.length := by clear * - hi; omega
      have hi1_y : i + 1 < y.length := hy_len.symm ▸ hi
      have hi_y : i < y.length := by clear * - hi1_y; omega
      refine Finset.card_bij
        (fun j _ => ⟨if j.val = i then i + 1 else j.val, by split_ifs <;> omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with ⟨hjh, href⟩
        by_cases hji : j.val = i
        · have hjfin : j = ⟨i, hi_lt⟩ := Fin.ext hji
          rw [hjfin] at href ⊢
          simp only [↓reduceIte]
          exact ⟨by change i + 1 < h.val; omega, href_a.mp href⟩
        · have hji1 : j.val ≠ i + 1 := by
            intro h1
            have hjfin : j = ⟨i + 1, hi⟩ := Fin.ext h1
            rw [hjfin] at href
            exact hne_rb href.symm
          simp only [hji, ↓reduceIte]
          exact ⟨hjh, (href_other j hjh hji hji1).mp href⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have h1ne : j₁.val ≠ i + 1 := fun h1 =>
          hne_rb ((show j₁ = (⟨i + 1, hi⟩ : Fin x.length) from Fin.ext h1) ▸ hj₁.2).symm
        have h2ne : j₂.val ≠ i + 1 := fun h2 =>
          hne_rb ((show j₂ = (⟨i + 1, hi⟩ : Fin x.length) from Fin.ext h2) ▸ hj₂.2).symm
        have hv := congrArg (Fin.val (n := y.length)) heq
        dsimp only at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨hjh, href⟩
        have hji : j.val ≠ i := fun h1 =>
          href_yi_ne ((show j = (⟨i, hi_y⟩ : Fin y.length) from Fin.ext h1) ▸ href)
        by_cases hji1 : j.val = i + 1
        · have hjfin : j = ⟨i + 1, hi1_y⟩ := Fin.ext hji1
          rw [hjfin] at href ⊢
          refine ⟨⟨i, hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change i < h.val; omega, href_a.mpr href⟩, by ext; simp⟩
        · refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjh,
            (href_other ⟨j.val, by omega⟩ hjh hji hji1).mpr href⟩, by ext; simp [hji]⟩
  -- Step 2: Compare sign conditions `smallIdx x h < equalIdx x h ↔ smallIdx y hy < equalIdx y hy`.
  have hsign : (smallIdx x h < equalIdx x h) ↔ (smallIdx y hy < equalIdx y hy) := by
    by_cases hh_lt : h.val < i
    · have hsm : smallIdx x h = smallIdx y hy := by
        refine le_antisymm ?_ ?_
        · rw [smallIdx_le_iff]
          intro j hj hlt
          have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
            simpa [show j.val ≠ i by change j.val < h.val at hj; omega,
              show j.val ≠ i + 1 by change j.val < h.val at hj; omega] using hy_get j.val j.isLt
          exact le_smallIdx (x := y) (h := hy) (j := ⟨j.val, hy_len.symm ▸ j.isLt⟩) hj
            (by simpa [hyj, hyh] using hlt)
        · rw [smallIdx_le_iff]
          intro j hj hlt
          have hyj : y[j] = x[j.val]'(by omega) := by
            simpa [show j.val ≠ i by change j.val < h.val at hj; omega,
              show j.val ≠ i + 1 by change j.val < h.val at hj; omega] using hy_get j.val (by omega)
          exact le_smallIdx (x := x) (h := h) (j := ⟨j.val, by omega⟩) hj
            (by simpa [hyj, hyh] using hlt)
      have heq : equalIdx x h = equalIdx y hy := by
        refine le_antisymm ?_ ?_
        · rw [equalIdx_le_iff]
          intro j hj hveq
          have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
            simpa [show j.val ≠ i by change j.val < h.val at hj; omega,
              show j.val ≠ i + 1 by change j.val < h.val at hj; omega] using hy_get j.val j.isLt
          exact le_equalIdx (x := y) (h := hy) (j := ⟨j.val, hy_len.symm ▸ j.isLt⟩) hj
            (by simpa [hyj, hyh] using hveq)
        · rw [equalIdx_le_iff]
          intro j hj hveq
          have hyj : y[j] = x[j.val]'(by omega) := by
            simpa [show j.val ≠ i by change j.val < h.val at hj; omega,
              show j.val ≠ i + 1 by change j.val < h.val at hj; omega] using hy_get j.val (by omega)
          exact le_equalIdx (x := x) (h := h) (j := ⟨j.val, by omega⟩) hj
            (by simpa [hyj, hyh] using hveq)
      rw [hsm, heq]
    · have hh_gt : i + 1 < h.val := by omega
      -- Case split on whether some `k ∈ (i + 1, h)` has `x[k] ≤ x[h]`.
      by_cases hex : ∃ k : Fin x.length, i + 1 < k.val ∧ k < h ∧ x[k] ≤ x[h]
      · -- Both `max(sm, eq)` lie strictly above `i + 2`, where `x` and `y` agree identically.
        rcases hex with ⟨k₀, hk₀1, hk₀2, hk₀le⟩
        have hpos_x : i + 2 < max (smallIdx x h) (equalIdx x h) := by
          rcases lt_or_eq_of_le hk₀le with hlt | heq
          · have := le_smallIdx hk₀2 hlt; omega
          · have := le_equalIdx hk₀2 heq; omega
        have hyk₀ : y[k₀.val]'(hy_len.symm ▸ k₀.isLt) = x[k₀] := by
          simpa [show k₀.val ≠ i by omega, show k₀.val ≠ i + 1 by omega] using hy_get k₀.val k₀.isLt
        have hpos_y : i + 2 < max (smallIdx y hy) (equalIdx y hy) := by
          rcases lt_or_eq_of_le hk₀le with hlt | heq
          · have h1 := le_smallIdx (x := y) (h := hy) (j := ⟨k₀.val, hy_len.symm ▸ k₀.isLt⟩) hk₀2
              (by simpa [hyk₀, hyh] using hlt)
            dsimp only at h1; omega
          · have h1 := le_equalIdx (x := y) (h := hy) (j := ⟨k₀.val, hy_len.symm ▸ k₀.isLt⟩) hk₀2
              (by simpa [hyk₀, hyh] using heq)
            dsimp only at h1; omega
        have hgt_sm : ∀ t, i + 2 < t → (smallIdx x h = t ↔ smallIdx y hy = t) := by
          intro t ht
          cases t with
          | zero => omega
          | succ m =>
            have hm_gt : i + 1 < m := by omega
            constructor
            · intro hsm
              obtain ⟨hm', hmh, hmx, hno⟩ := spec_of_smallIdx_eq_succ hsm
              have hym : y[m]'(by omega) = x[m] := by
                simpa [show m ≠ i by omega, show m ≠ i + 1 by omega] using hy_get m hm'
              refine le_antisymm ?_ (le_smallIdx (x := y) (h := hy) (j := ⟨m, by omega⟩) hmh
                (by simpa [hym, hyh] using hmx))
              rw [smallIdx_le_iff]
              intro j hj hlt
              by_cases hjm : j.val ≤ m
              · omega
              · have hyj : y[j] = x[j.val]'(by omega) := by
                  simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                    hy_get j.val (by omega)
                rw [hyj, hyh] at hlt
                exact absurd hlt (hno ⟨j.val, by omega⟩ (by dsimp only; omega)
                  (by change j.val < h.val; change j.val < hy.val at hj; exact hj))
            · intro hsm
              obtain ⟨hm', hmh, hmy, hno⟩ := spec_of_smallIdx_eq_succ hsm
              have hym : y[m] = x[m]'(by omega) := by
                simpa [show m ≠ i by omega, show m ≠ i + 1 by omega] using hy_get m (by omega)
              refine le_antisymm ?_ (le_smallIdx (x := x) (h := h) (j := ⟨m, by omega⟩) hmh
                (by simpa [hym, hyh] using hmy))
              rw [smallIdx_le_iff]
              intro j hj hlt
              by_cases hjm : j.val ≤ m
              · omega
              · have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
                  simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                    hy_get j.val j.isLt
                rw [← hyj, ← hyh] at hlt
                exact absurd hlt (hno ⟨j.val, hy_len.symm ▸ j.isLt⟩ (by dsimp only; omega)
                  (by change j.val < hy.val; change j.val < h.val at hj; exact hj))
        have hgt_eq : ∀ t, i + 2 < t → (equalIdx x h = t ↔ equalIdx y hy = t) := by
          intro t ht
          cases t with
          | zero => omega
          | succ m =>
            have hm_gt : i + 1 < m := by omega
            constructor
            · intro heq'
              obtain ⟨hm', hmh, hmx, hno⟩ := spec_of_equalIdx_eq_succ heq'
              have hym : y[m]'(by omega) = x[m] := by
                simpa [show m ≠ i by omega, show m ≠ i + 1 by omega] using hy_get m hm'
              refine le_antisymm ?_ (le_equalIdx (x := y) (h := hy) (j := ⟨m, by omega⟩) hmh
                (by simpa [hym, hyh] using hmx))
              rw [equalIdx_le_iff]
              intro j hj hveq
              by_cases hjm : j.val ≤ m
              · omega
              · have hyj : y[j] = x[j.val]'(by omega) := by
                  simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                    hy_get j.val (by omega)
                rw [hyj, hyh] at hveq
                exact absurd hveq (hno ⟨j.val, by omega⟩ (by dsimp only; omega)
                  (by change j.val < h.val; change j.val < hy.val at hj; exact hj))
            · intro heq'
              obtain ⟨hm', hmh, hmy, hno⟩ := spec_of_equalIdx_eq_succ heq'
              have hym : y[m] = x[m]'(by omega) := by
                simpa [show m ≠ i by omega, show m ≠ i + 1 by omega] using hy_get m (by omega)
              refine le_antisymm ?_ (le_equalIdx (x := x) (h := h) (j := ⟨m, by omega⟩) hmh
                (by simpa [hym, hyh] using hmy))
              rw [equalIdx_le_iff]
              intro j hj hveq
              by_cases hjm : j.val ≤ m
              · omega
              · have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
                  simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                    hy_get j.val j.isLt
                rw [← hyj, ← hyh] at hveq
                exact absurd hveq (hno ⟨j.val, hy_len.symm ▸ j.isLt⟩ (by dsimp only; omega)
                  (by change j.val < hy.val; change j.val < h.val at hj; exact hj))
        constructor
        · intro hlt
          have heq_gt : i + 2 < equalIdx x h := by omega
          have heqy : equalIdx y hy = equalIdx x h := (hgt_eq _ heq_gt).mp rfl
          by_contra hge
          have hsm_gt : i + 2 < smallIdx y hy := by omega
          have hsmx : smallIdx x h = smallIdx y hy := (hgt_sm _ hsm_gt).mpr rfl
          have := (smallIdx_eq_equalIdx_iff x h).mp
          omega
        · intro hlt
          have heq_gt : i + 2 < equalIdx y hy := by omega
          have heqx : equalIdx x h = equalIdx y hy := (hgt_eq _ heq_gt).mpr rfl
          by_contra hge
          have hsm_gt : i + 2 < smallIdx x h := by omega
          have hsmy : smallIdx y hy = smallIdx x h := (hgt_sm _ hsm_gt).mp rfl
          have := (smallIdx_eq_equalIdx_iff y hy).mp
          omega
      · -- No `k ∈ (i + 1, h)` has `x[k] ≤ x[h]`, i.e. every `k ∈ (i + 1, h)` has `x[h] < x[k]`.
        have hmid : ∀ k : Fin x.length, i + 1 < k.val → k < h → x[h] < x[k] := by
          intro k hk1 hk2
          by_contra hnot
          exact hex ⟨k, hk1, hk2, not_lt.mp hnot⟩
        -- Note `x[h] ≠ x[i + 1]`, else `referentAt x (i + 1) = h + 1`, contradicting `hne_rb`.
        have hne_b : x[h] ≠ x[i + 1] := by
          intro heqb
          apply hne_rb
          symm
          rw [referentAt_eq_succ_iff]
          exact ⟨hh_gt, le_of_eq heqb, fun k hk1 hk2 => heqb ▸ hmid k hk1 hk2⟩
        -- Split on `x[h]` relative to `x[i] < x[i + 1]`.
        rcases lt_trichotomy x[h] x[i] with hlt_a | heq_a | hgt_a
        · -- `x[h] < x[i] < x[i + 1]`: neither `i` nor `i + 1` is `≤ x[h]`.
          have hsm : smallIdx x h = smallIdx y hy := by
            refine le_antisymm ?_ ?_
            · rw [smallIdx_le_iff]
              intro j hj hlt
              have hji : j.val < i := by
                by_contra hge
                by_cases h1 : j.val = i
                · have hxj : x[j] = x[i] := by simp [h1]
                  rw [hxj] at hlt; exact not_lt.mpr (le_of_lt hlt_a) hlt
                · by_cases h2 : j.val = i + 1
                  · have hxj : x[j] = x[i + 1] := by simp [h2]
                    rw [hxj] at hlt; exact not_lt.mpr (le_of_lt (lt_trans hlt_a hord)) hlt
                  · exact not_lt.mpr (le_of_lt (hmid j (by omega) hj)) hlt
              have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
                simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                  hy_get j.val j.isLt
              exact le_smallIdx (x := y) (h := hy) (j := ⟨j.val, hy_len.symm ▸ j.isLt⟩) hj
                (by simpa [hyj, hyh] using hlt)
            · rw [smallIdx_le_iff]
              intro j hj hlt
              have hji : j.val < i := by
                by_contra hge
                by_cases h1 : j.val = i
                · have : y[j] = x[i + 1] := by simpa [h1] using hyi
                  rw [this, hyh] at hlt; exact not_lt.mpr (le_of_lt (lt_trans hlt_a hord)) hlt
                · by_cases h2 : j.val = i + 1
                  · have : y[j] = x[i] := by simpa [h2] using hyi1
                    rw [this, hyh] at hlt; exact not_lt.mpr (le_of_lt hlt_a) hlt
                  · have hyj : y[j] = x[j.val]'(by omega) := by
                      simpa [h1, h2] using hy_get j.val (by omega)
                    rw [hyj, hyh] at hlt
                    exact not_lt.mpr (le_of_lt (hmid ⟨j.val, by omega⟩ (by dsimp only; omega)
                      (by change j.val < h.val; change j.val < hy.val at hj; exact hj))) hlt
              have hyj : y[j] = x[j.val]'(by omega) := by
                simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                  hy_get j.val (by omega)
              exact le_smallIdx (x := x) (h := h) (j := ⟨j.val, by omega⟩) hj
                (by simpa [hyj, hyh] using hlt)
          have heq : equalIdx x h = equalIdx y hy := by
            refine le_antisymm ?_ ?_
            · rw [equalIdx_le_iff]
              intro j hj hveq
              have hji : j.val < i := by
                by_contra hge
                by_cases h1 : j.val = i
                · have hxj : x[j] = x[i] := by simp [h1]
                  rw [hxj] at hveq; exact ne_of_gt hlt_a hveq
                · by_cases h2 : j.val = i + 1
                  · have hxj : x[j] = x[i + 1] := by simp [h2]
                    rw [hxj] at hveq; exact ne_of_gt (lt_trans hlt_a hord) hveq
                  · exact ne_of_gt (hmid j (by omega) hj) hveq
              have hyj : y[j.val]'(hy_len.symm ▸ j.isLt) = x[j] := by
                simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                  hy_get j.val j.isLt
              exact le_equalIdx (x := y) (h := hy) (j := ⟨j.val, hy_len.symm ▸ j.isLt⟩) hj
                (by simpa [hyj, hyh] using hveq)
            · rw [equalIdx_le_iff]
              intro j hj hveq
              have hji : j.val < i := by
                by_contra hge
                by_cases h1 : j.val = i
                · have : y[j] = x[i + 1] := by simpa [h1] using hyi
                  rw [this, hyh] at hveq; exact ne_of_gt (lt_trans hlt_a hord) hveq
                · by_cases h2 : j.val = i + 1
                  · have : y[j] = x[i] := by simpa [h2] using hyi1
                    rw [this, hyh] at hveq; exact ne_of_gt hlt_a hveq
                  · have hyj : y[j] = x[j.val]'(by omega) := by
                      simpa [h1, h2] using hy_get j.val (by omega)
                    rw [hyj, hyh] at hveq
                    exact ne_of_gt (hmid ⟨j.val, by omega⟩ (by dsimp only; omega)
                      (by change j.val < h.val; change j.val < hy.val at hj; exact hj)) hveq
              have hyj : y[j] = x[j.val]'(by omega) := by
                simpa [show j.val ≠ i by omega, show j.val ≠ i + 1 by omega] using
                  hy_get j.val (by omega)
              exact le_equalIdx (x := x) (h := h) (j := ⟨j.val, by omega⟩) hj
                (by simpa [hyj, hyh] using hveq)
          rw [hsm, heq]
        · -- `x[h] = x[i] < x[i + 1]`: both `smallIdx < equalIdx`.
          have hx_lt : smallIdx x h < equalIdx x h := by
            have heq_ge : i + 1 ≤ equalIdx x h :=
              le_equalIdx (j := ⟨i, by omega⟩) (by change i < h.val; omega) heq_a.symm
            have hsm_le : smallIdx x h ≤ i := by
              rw [smallIdx_le_iff]
              intro j hj hlt
              by_contra hgt
              by_cases h1 : j.val = i
              · have hxj : x[j] = x[i] := by simp [h1]
                rw [hxj] at hlt; exact not_lt.mpr (le_of_eq heq_a) hlt
              · by_cases h2 : j.val = i + 1
                · have hxj : x[j] = x[i + 1] := by simp [h2]
                  rw [hxj] at hlt; exact not_lt.mpr (le_of_lt (heq_a ▸ hord)) hlt
                · exact not_lt.mpr (le_of_lt (hmid j (by omega) hj)) hlt
            omega
          have hy_lt : smallIdx y hy < equalIdx y hy := by
            have heq_ge : i + 2 ≤ equalIdx y hy :=
              le_equalIdx (x := y) (h := hy) (j := ⟨i + 1, by omega⟩) hh_gt
                (show y[i + 1]'(by omega) = y[hy] by rw [hyi1, hyh, heq_a])
            have hsm_le : smallIdx y hy ≤ i := by
              rw [smallIdx_le_iff]
              intro j hj hlt
              by_contra hgt
              by_cases h1 : j.val = i
              · have : y[j] = x[i + 1] := by simpa [h1] using hyi
                rw [this, hyh, heq_a] at hlt; exact not_lt.mpr (le_of_lt hord) hlt
              · by_cases h2 : j.val = i + 1
                · have : y[j] = x[i] := by simpa [h2] using hyi1
                  rw [this, hyh, heq_a] at hlt; exact lt_irrefl _ hlt
                · have hyj : y[j] = x[j.val]'(by omega) := by
                    simpa [h1, h2] using hy_get j.val (by omega)
                  rw [hyj, hyh] at hlt
                  exact not_lt.mpr (le_of_lt (hmid ⟨j.val, by omega⟩ (by dsimp only; omega)
                    (by change j.val < h.val; change j.val < hy.val at hj; exact hj))) hlt
            omega
          simp [hx_lt, hy_lt]
        · -- `x[i] < x[h]` and `x[h] ≠ x[i + 1]`: in BOTH `x` and `y`, `smallIdx > equalIdx`!
          have hx_not : ¬(smallIdx x h < equalIdx x h) := by
            have hsm_ge : i + 1 ≤ smallIdx x h :=
              le_smallIdx (j := ⟨i, by omega⟩) (by change i < h.val; omega) hgt_a
            have heq_le : equalIdx x h ≤ i := by
              rw [equalIdx_le_iff]
              intro j hj hveq
              by_contra hgt
              by_cases h1 : j.val = i
              · have hxj : x[j] = x[i] := by simp [h1]
                rw [hxj] at hveq; exact ne_of_lt hgt_a hveq
              · by_cases h2 : j.val = i + 1
                · have hxj : x[j] = x[i + 1] := by simp [h2]
                  rw [hxj] at hveq; exact hne_b hveq.symm
                · exact ne_of_gt (hmid j (by omega) hj) hveq
            omega
          have hy_not : ¬(smallIdx y hy < equalIdx y hy) := by
            have hsm_ge : i + 2 ≤ smallIdx y hy :=
              le_smallIdx (x := y) (h := hy) (j := ⟨i + 1, by omega⟩) hh_gt
                (show y[i + 1]'(by omega) < y[hy] by rw [hyi1, hyh]; exact hgt_a)
            have heq_le : equalIdx y hy ≤ i := by
              rw [equalIdx_le_iff]
              intro j hj hveq
              by_contra hgt
              by_cases h1 : j.val = i
              · have : y[j] = x[i + 1] := by simpa [h1] using hyi
                rw [this, hyh] at hveq; exact hne_b hveq.symm
              · by_cases h2 : j.val = i + 1
                · have : y[j] = x[i] := by simpa [h2] using hyi1
                  rw [this, hyh] at hveq; exact ne_of_lt hgt_a hveq
                · have hyj : y[j] = x[j.val]'(by omega) := by
                    simpa [h1, h2] using hy_get j.val (by omega)
                  rw [hyj, hyh] at hveq
                  exact ne_of_gt (hmid ⟨j.val, by omega⟩ (by dsimp only; omega)
                    (by change j.val < h.val; change j.val < hy.val at hj; exact hj)) hveq
            omega
          simp [hx_not, hy_not]
  rw [skippedNumberAt_eq, skippedNumberAt_eq, hcnt]
  simp only [hsign]
  rfl

/-- **Section 4 Theorem (Signed version, `main.tex:454-463`)**: swapping two adjacent elements
`x[i]` and `x[i + 1]` causes at most `3` mismatches between the signed Skipped-Number
representations `SN_x` and `SN_y`. -/
theorem card_skippedNumber_swapAdj_ne_le_three {α : Type*} [LinearOrder α]
    (x : List α) (i : ℕ) (hi : i + 1 < x.length) :
    (Finset.univ.filter fun h : Fin x.length =>
      skippedNumberAt x h ≠
        skippedNumberAt (swapAdj x i) ⟨h.val, by simp⟩).card ≤ 3 := by
  have hi_lt : i < x.length := by omega
  rcases lt_trichotomy x[i] x[i + 1] with hlt | heq | hgt
  · let rFin : Finset (Fin x.length) :=
      if hr : ∃ k : Fin x.length, ((k.val + 1 : ℕ) : ℤ) = referentAt x ⟨i + 1, hi⟩
      then {⟨i, hi_lt⟩, ⟨i + 1, hi⟩, hr.choose}
      else {⟨i, hi_lt⟩, ⟨i + 1, hi⟩}
    have hsub : (Finset.univ.filter fun h : Fin x.length =>
        skippedNumberAt x h ≠
          skippedNumberAt (swapAdj x i) ⟨h.val, by simp⟩) ⊆ rFin := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      by_cases h1 : h.val = i
      · have hfin : h = ⟨i, hi_lt⟩ := Fin.ext h1
        rw [hfin]; simp only [rFin]; split_ifs <;> simp
      · by_cases h2 : h.val = i + 1
        · have hfin : h = ⟨i + 1, hi⟩ := Fin.ext h2
          rw [hfin]; simp only [rFin]; split_ifs <;> simp
        · have h3 : ((h.val + 1 : ℕ) : ℤ) = referentAt x ⟨i + 1, hi⟩ := by
            by_contra hne
            exact hh (skippedNumberAt_swapAdj_eq_of_lt x i hi hlt h h1 h2 hne)
          have hex : ∃ k : Fin x.length, ((k.val + 1 : ℕ) : ℤ) = referentAt x ⟨i + 1, hi⟩ :=
            ⟨h, h3⟩
          have hch : hex.choose = h := by
            have := hex.choose_spec
            exact Fin.ext (by omega)
          simp only [rFin, hex, ↓reduceDIte, hch, Finset.mem_insert, Finset.mem_singleton, or_true]
    have hcard : rFin.card ≤ 3 := by
      dsimp only [rFin]
      split_ifs
      · calc ({⟨i, hi_lt⟩, ⟨i + 1, hi⟩, _} : Finset (Fin x.length)).card
            ≤ ({⟨i + 1, hi⟩, _} : Finset (Fin x.length)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl
      · exact le_trans Finset.card_le_two (by decide)
    exact le_trans (Finset.card_le_card hsub) hcard
  · -- `x[i] = x[i + 1]`: swap leaves `x` unchanged, so 0 mismatches.
    have hsame : swapAdj x i = x := by
      refine List.ext_getElem (by simp) ?_
      intro k hk1 hk2
      rw [swapAdj_getElem hi]
      split_ifs with h1 h2
      · subst h1; exact heq.symm
      · subst h2; exact heq
      · rfl
    have hempty : (Finset.univ.filter fun h : Fin x.length =>
        skippedNumberAt x h ≠
          skippedNumberAt (swapAdj x i) ⟨h.val, by simp⟩) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun h _ => ?_
      simp only [not_not]
      exact skippedNumberAt_congr hsame.symm h.val h.isLt (by simp)
    rw [hempty]; simp
  · -- `x[i] > x[i + 1]`: apply the `<` case to `y = swapAdj x i`!
    set y := swapAdj x i
    have hy_len : y.length = x.length := length_swapAdj x i
    have hyi : i + 1 < y.length := hy_len.symm ▸ hi
    have hyi_lt : i < y.length := by clear * - hyi; omega
    have hy_ord : y[i]'hyi_lt < y[i + 1]'hyi := by
      have h1 := swapAdj_getElem hi i (by rw [length_swapAdj]; exact hi_lt)
      have h2 := swapAdj_getElem hi (i + 1) (by rw [length_swapAdj]; exact hi)
      change (swapAdj x i)[i]'(by rw [length_swapAdj]; exact hi_lt) <
        (swapAdj x i)[i + 1]'(by rw [length_swapAdj]; exact hi)
      rw [h1, h2]
      simpa [show i + 1 ≠ i by omega] using hgt
    have hy_swap : swapAdj y i = x := swapAdj_swapAdj x i
    have hlt_case : (Finset.univ.filter fun h : Fin y.length =>
        skippedNumberAt y h ≠
          skippedNumberAt (swapAdj y i) ⟨h.val, by simp⟩).card ≤ 3 := by
      let rFin : Finset (Fin y.length) :=
        if hr : ∃ k : Fin y.length, ((k.val + 1 : ℕ) : ℤ) = referentAt y ⟨i + 1, hyi⟩
        then {⟨i, hyi_lt⟩, ⟨i + 1, hyi⟩, hr.choose}
        else {⟨i, hyi_lt⟩, ⟨i + 1, hyi⟩}
      have hsub : (Finset.univ.filter fun h : Fin y.length =>
          skippedNumberAt y h ≠ skippedNumberAt (swapAdj y i) ⟨h.val, by simp⟩) ⊆
          rFin := by
        intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        by_cases h1 : h.val = i
        · have hfin : h = ⟨i, hyi_lt⟩ := Fin.ext h1
          rw [hfin]; simp only [rFin]; split_ifs <;> simp
        · by_cases h2 : h.val = i + 1
          · have hfin : h = ⟨i + 1, hyi⟩ := Fin.ext h2
            rw [hfin]; simp only [rFin]; split_ifs <;> simp
          · have h3 : ((h.val + 1 : ℕ) : ℤ) = referentAt y ⟨i + 1, hyi⟩ := by
              by_contra hne
              exact hh (skippedNumberAt_swapAdj_eq_of_lt y i hyi hy_ord h h1 h2 hne)
            have hex : ∃ k : Fin y.length, ((k.val + 1 : ℕ) : ℤ) = referentAt y ⟨i + 1, hyi⟩ :=
              ⟨h, h3⟩
            have hch : hex.choose = h := Fin.ext (by have := hex.choose_spec; omega)
            simp only [rFin, hex, ↓reduceDIte, hch, Finset.mem_insert, Finset.mem_singleton,
              or_true]
      have hcard : rFin.card ≤ 3 := by
        dsimp only [rFin]
        split_ifs
        · calc ({⟨i, hyi_lt⟩, ⟨i + 1, hyi⟩, _} : Finset (Fin y.length)).card
              ≤ ({⟨i + 1, hyi⟩, _} : Finset (Fin y.length)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        · exact le_trans Finset.card_le_two (by decide)
      exact le_trans (Finset.card_le_card hsub) hcard
    have hcard_eq :
        (Finset.univ.filter fun h : Fin x.length =>
          skippedNumberAt x h ≠ skippedNumberAt y ⟨h.val, hy_len.symm ▸ h.isLt⟩).card =
        (Finset.univ.filter fun h : Fin y.length =>
          skippedNumberAt y h ≠
            skippedNumberAt (swapAdj y i) ⟨h.val, by simp⟩).card := by
      refine Finset.card_bij (fun h _ => ⟨h.val, hy_len.symm ▸ h.isLt⟩) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        intro heq
        apply hh
        have hrew := skippedNumberAt_congr hy_swap h.val (by simp [hy_len]) h.isLt
        rw [hrew] at heq
        exact heq.symm
      · intro h₁ _ h₂ _ heq
        exact Fin.ext (congrArg (Fin.val (n := y.length)) heq)
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨⟨h.val, hy_len ▸ h.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        intro heq
        apply hh
        have hrew := skippedNumberAt_congr hy_swap h.val (by simp) (hy_len ▸ h.isLt)
        rw [hrew]
        exact heq.symm
    rw [hcard_eq]
    exact hlt_case

/-- **Section 4 Theorem (Absolute-value version, `main.tex:461-463`)**: swapping two adjacent
elements causes at most `3` mismatches between the absolute values of `SN_x` and `SN_y`. -/
theorem card_skippedNumber_abs_swapAdj_ne_le_three {α : Type*} [LinearOrder α]
    (x : List α) (i : ℕ) (hi : i + 1 < x.length) :
    (Finset.univ.filter fun h : Fin x.length =>
      (skippedNumberAt x h).natAbs ≠
        (skippedNumberAt (swapAdj x i) ⟨h.val, by simp⟩).natAbs).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (card_skippedNumber_swapAdj_ne_le_three x i hi)
  intro h hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  intro heq
  exact hh (congrArg Int.natAbs heq)

/-- Sharpness witness for the Section 4 adjacent-swap bound: swapping positions `1` and `2`
in `[0, 0, 1, 0]` achieves exactly `3` mismatches (both signed and absolute value). -/
theorem exists_swapAdj_three_mismatches :
    let x : List ℕ := [0, 0, 1, 0]
    (Finset.univ.filter fun h : Fin x.length =>
      (skippedNumberAt x h).natAbs ≠
        (skippedNumberAt (swapAdj x 1) ⟨h.val, by simp⟩).natAbs).card = 3 := by
  dsimp only
  let x : List ℕ := [0, 0, 1, 0]
  let y : List ℕ := [0, 1, 0, 0]
  have hy_eq : swapAdj x 1 = y := by decide
  have hrx0 : referentAt x ⟨0, by decide⟩ = 2 := by
    change referentAt x ⟨0, by decide⟩ = (((⟨1, by decide⟩ : Fin x.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    change 0 < j.val at h1; change j.val < 1 at h2; omega
  have hrx1 : referentAt x ⟨1, by decide⟩ = 4 := by
    change referentAt x ⟨1, by decide⟩ = (((⟨3, by decide⟩ : Fin x.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    have hjv : j.val = 2 := by change 1 < j.val at h1; change j.val < 3 at h2; omega
    have hj : j = ⟨2, by decide⟩ := Fin.ext hjv
    subst hj; decide
  have hrx2 : referentAt x ⟨2, by decide⟩ = 4 := by
    change referentAt x ⟨2, by decide⟩ = (((⟨3, by decide⟩ : Fin x.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    change 2 < j.val at h1; change j.val < 3 at h2; omega
  have hry0 : referentAt y ⟨0, by decide⟩ = 3 := by
    change referentAt y ⟨0, by decide⟩ = (((⟨2, by decide⟩ : Fin y.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    have hjv : j.val = 1 := by change 0 < j.val at h1; change j.val < 2 at h2; omega
    have hj : j = ⟨1, by decide⟩ := Fin.ext hjv
    subst hj; decide
  have hry1 : referentAt y ⟨1, by decide⟩ = 3 := by
    change referentAt y ⟨1, by decide⟩ = (((⟨2, by decide⟩ : Fin y.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    change 1 < j.val at h1; change j.val < 2 at h2; omega
  have hry2 : referentAt y ⟨2, by decide⟩ = 4 := by
    change referentAt y ⟨2, by decide⟩ = (((⟨3, by decide⟩ : Fin y.length).val + 1 : ℕ) : ℤ)
    rw [referentAt_eq_succ_iff]
    refine ⟨by decide, by decide, fun j h1 h2 => ?_⟩
    change 2 < j.val at h1; change j.val < 3 at h2; omega
  have hcx : ∀ h : Fin x.length, skippedCountAt x h =
      match h.val with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 2 := by
    intro ⟨v, hv⟩
    rw [skippedCountAt_eq]
    have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp [x] at hv; omega
    rcases hv4 with rfl | rfl | rfl | rfl <;> dsimp only
    · have hf : (Finset.univ.filter fun j : Fin x.length =>
          j < ⟨0, hv⟩ ∧ referentAt x j = 1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hlt; change j.val < 0 at hlt; omega
      exact congrArg Finset.card hf
    · have hf : (Finset.univ.filter fun j : Fin x.length =>
          j < ⟨1, hv⟩ ∧ referentAt x j = 2) = {⟨0, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, _⟩; change j < 1 at hlt; omega
        · rintro rfl; exact ⟨Fin.mk_lt_mk.mpr (by omega), hrx0⟩
      exact congrArg Finset.card hf
    · have hf : (Finset.univ.filter fun j : Fin x.length =>
          j < ⟨2, hv⟩ ∧ referentAt x j = 3) = ∅ := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hlt href
        have hj2 : j = 0 ∨ j = 1 := by change j < 2 at hlt; omega
        rcases hj2 with rfl | rfl
        · rw [hrx0] at href; omega
        · rw [hrx1] at href; omega
      exact congrArg Finset.card hf
    · have hf : (Finset.univ.filter fun j : Fin x.length =>
          j < ⟨3, hv⟩ ∧ referentAt x j = 4) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, href⟩
          have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by change j < 3 at hlt; omega
          rcases hj3 with rfl | rfl | rfl
          · rw [hrx0] at href; omega
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Fin.mk_lt_mk.mpr (by omega), hrx1⟩
          · exact ⟨Fin.mk_lt_mk.mpr (by omega), hrx2⟩
      exact (congrArg Finset.card hf).trans (by decide)
  have hcy : ∀ h : Fin y.length, skippedCountAt y h =
      match h.val with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 1 := by
    intro ⟨v, hv⟩
    rw [skippedCountAt_eq]
    have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp [y] at hv; omega
    rcases hv4 with rfl | rfl | rfl | rfl <;> dsimp only
    · have hf : (Finset.univ.filter fun j : Fin y.length =>
          j < ⟨0, hv⟩ ∧ referentAt y j = 1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hlt; change j.val < 0 at hlt; omega
      exact congrArg Finset.card hf
    · have hf : (Finset.univ.filter fun j : Fin y.length =>
          j < ⟨1, hv⟩ ∧ referentAt y j = 2) = ∅ := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hlt href
        have hj0 : j = 0 := by change j < 1 at hlt; omega
        subst hj0; rw [hry0] at href; omega
      exact congrArg Finset.card hf
    · have hf : (Finset.univ.filter fun j : Fin y.length =>
          j < ⟨2, hv⟩ ∧ referentAt y j = 3) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, _⟩; change j < 2 at hlt; omega
        · rintro (rfl | rfl)
          · exact ⟨Fin.mk_lt_mk.mpr (by omega), hry0⟩
          · exact ⟨Fin.mk_lt_mk.mpr (by omega), hry1⟩
      exact (congrArg Finset.card hf).trans (by decide)
    · have hf : (Finset.univ.filter fun j : Fin y.length =>
          j < ⟨3, hv⟩ ∧ referentAt y j = 4) = {⟨2, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, href⟩
          have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by change j < 3 at hlt; omega
          rcases hj3 with rfl | rfl | rfl
          · rw [hry0] at href; omega
          · rw [hry1] at href; omega
          · rfl
        · rintro rfl; exact ⟨Fin.mk_lt_mk.mpr (by omega), hry2⟩
      exact congrArg Finset.card hf
  have hset : (Finset.univ.filter fun h : Fin x.length =>
      (skippedNumberAt x h).natAbs ≠
        (skippedNumberAt (swapAdj x 1) ⟨h.val, by simp⟩).natAbs) =
      ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin x.length)) := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    have hrew := skippedNumberAt_congr hy_eq v (by simp [x] at hv ⊢; omega)
      (by simp [x, y] at hv ⊢; omega)
    rw [hrew, skippedNumberAt_natAbs, skippedNumberAt_natAbs, hcx, hcy]
    have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp [x] at hv; omega
    rcases hv4 with rfl | rfl | rfl | rfl <;> simp
  exact (congrArg Finset.card hset).trans (by decide)

/-! ### Section 4: Prefix/Suffix Invariance of `PD` and `PD_RL` under 1 Edit (`main.tex:470-477`) -/

/-- Under a single substitution at position `i` (`x` and `y` agree on all `k ≠ i`), the
left-to-right Parent-Distance representations agree on the entire prefix `[0 .. i - 1]`. -/
theorem parentDistance_prefix_of_single_subst {α : Type*} [LinearOrder α]
    {x y : List α} (hlen : x.length = y.length) (i : ℕ)
    (hagree : ∀ (k : ℕ) (hk : k < x.length), k < i → x[k] = y[k]'(hlen ▸ hk)) :
    (parentDistance x).take i = (parentDistance y).take i := by
  refine List.ext_getElem (by simp [hlen]) ?_
  intro k hk1 hk2
  have hkx : k < x.length := by simp at hk1; omega
  have hki : k < i := by simp at hk1; omega
  simp only [List.getElem_take, parentDistance_getElem]
  have hsm : smallIdx x ⟨k, hkx⟩ = smallIdx y ⟨k, hlen ▸ hkx⟩ := by
    refine le_antisymm ?_ ?_
    · rw [smallIdx_le_iff]
      intro j hj hlt
      have hji : j.val < i := by change j.val < k at hj; omega
      exact le_smallIdx (x := y) (h := ⟨k, hlen ▸ hkx⟩) (j := ⟨j.val, hlen ▸ j.isLt⟩) hj
        (show y[j.val]'(hlen ▸ j.isLt) < y[k]'(hlen ▸ hkx) by
          rw [← hagree j.val j.isLt hji, ← hagree k hkx hki]; exact hlt)
    · rw [smallIdx_le_iff]
      intro j hj hlt
      have hji : j.val < i := by change j.val < k at hj; omega
      exact le_smallIdx (x := x) (h := ⟨k, hkx⟩) (j := ⟨j.val, hlen.symm ▸ j.isLt⟩) hj
        (show x[j.val]'(hlen.symm ▸ j.isLt) < x[k]'hkx by
          rw [hagree j.val (hlen.symm ▸ j.isLt) hji, hagree k hkx hki]; exact hlt)
  have heq : equalIdx x ⟨k, hkx⟩ = equalIdx y ⟨k, hlen ▸ hkx⟩ := by
    refine le_antisymm ?_ ?_
    · rw [equalIdx_le_iff]
      intro j hj hveq
      have hji : j.val < i := by change j.val < k at hj; omega
      exact le_equalIdx (x := y) (h := ⟨k, hlen ▸ hkx⟩) (j := ⟨j.val, hlen ▸ j.isLt⟩) hj
        (show y[j.val]'(hlen ▸ j.isLt) = y[k]'(hlen ▸ hkx) by
          rw [← hagree j.val j.isLt hji, ← hagree k hkx hki]; exact hveq)
    · rw [equalIdx_le_iff]
      intro j hj hveq
      have hji : j.val < i := by change j.val < k at hj; omega
      exact le_equalIdx (x := x) (h := ⟨k, hkx⟩) (j := ⟨j.val, hlen.symm ▸ j.isLt⟩) hj
        (show x[j.val]'(hlen.symm ▸ j.isLt) = x[k]'hkx by
          rw [hagree j.val (hlen.symm ▸ j.isLt) hji, hagree k hkx hki]; exact hveq)
  rw [parentDistanceAt_eq, parentDistanceAt_eq, hsm, heq]

/-- Under a single substitution at position `i`, the right-to-left Parent-Distance
representations agree on the entire suffix `[i + 1 .. m - 1]`. -/
theorem parentDistanceRL_suffix_of_single_subst {α : Type*} [LinearOrder α]
    {x y : List α} (hlen : x.length = y.length) (i : ℕ)
    (hagree : ∀ (k : ℕ) (hk : k < x.length), i < k → x[k] = y[k]'(hlen ▸ hk)) :
    (parentDistanceRL x).drop (i + 1) = (parentDistanceRL y).drop (i + 1) := by
  have hrev_agree : ∀ (k : ℕ) (hk : k < x.reverse.length), k < x.length - (i + 1) →
      x.reverse[k] = y.reverse[k]'(by rw [List.length_reverse, ← hlen]; simpa using hk) := by
    intro k hk hlt
    have hk' : k < x.length := by simpa using hk
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : x.length - 1 - k = y.length - 1 - k := by omega
    simpa [hidx] using hagree (x.length - 1 - k) (by omega) (by omega)
  have htake := parentDistance_prefix_of_single_subst (by simp [hlen])
    (x.length - (i + 1)) hrev_agree
  rw [parentDistanceRL_eq, parentDistanceRL_eq]
  have hdrop_rev : ∀ (l : List ℤ) (d : ℕ), l.reverse.drop d = (l.take (l.length - d)).reverse := by
    intro l d
    refine List.ext_getElem (by simp) ?_
    intro k hk1 hk2
    simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.length_take]
    congr 1; simp at hk1; omega
  rw [hdrop_rev, hdrop_rev, length_parentDistance, length_parentDistance, List.length_reverse,
    List.length_reverse, ← hlen, htake]

/-- Under a single deletion of position `i` (`y = u ++ v`, `x = u ++ a :: v`), `PD` agrees
on the prefix `u` and `PD_RL` agrees on the suffix `v` (`main.tex:470-477`). -/
theorem parentDistance_and_RL_of_delete {α : Type*} [LinearOrder α]
    (u v : List α) (a : α) :
    (parentDistance (u ++ a :: v)).take u.length = (parentDistance (u ++ v)).take u.length ∧
    (parentDistanceRL (u ++ a :: v)).drop (u.length + 1) =
      (parentDistanceRL (u ++ v)).drop u.length := by
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by simp) ?_
    intro k hk1 hk2
    have hku : k < u.length := by simp at hk1; omega
    simp only [List.getElem_take, parentDistance_getElem]
    rw [parentDistanceAt_append_left u (a :: v) ⟨k, hku⟩,
      parentDistanceAt_append_left u v ⟨k, hku⟩]
  · rw [parentDistanceRL_eq, parentDistanceRL_eq]
    have hdrop_rev : ∀ (l : List ℤ) (d : ℕ),
        l.reverse.drop d = (l.take (l.length - d)).reverse := by
      intro l d
      refine List.ext_getElem (by simp) ?_
      intro k hk1 hk2
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.length_take]
      congr 1; simp at hk1; omega
    rw [hdrop_rev, hdrop_rev]
    have hlen1 : (parentDistance (u ++ a :: v).reverse).length - (u.length + 1) = v.length := by
      simp
    have hlen2 : (parentDistance (u ++ v).reverse).length - u.length = v.length := by
      simp
    rw [hlen1, hlen2]
    congr 1
    have hrev1 : (u ++ a :: v).reverse = v.reverse ++ (a :: u.reverse) := by simp
    have hrev2 : (u ++ v).reverse = v.reverse ++ u.reverse := by simp
    rw [hrev1, hrev2]
    refine List.ext_getElem (by simp) ?_
    intro k hk1 hk2
    have hkv : k < v.reverse.length := by simp at hk1 ⊢; omega
    simp only [List.getElem_take, parentDistance_getElem]
    rw [parentDistanceAt_append_left v.reverse (a :: u.reverse) ⟨k, hkv⟩,
      parentDistanceAt_append_left v.reverse u.reverse ⟨k, hkv⟩]


end Papers.arxiv_2506_02704
