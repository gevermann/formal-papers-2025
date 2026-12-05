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
public import Papers.arxiv_2501_12083.Step1Counting

/-!
# Codomain Membership and Injectivity of $\gamma_{n,g,\ell}$ (`arxiv-2501.12083`)

This module proves that $\gamma_{m+1,g,\ell}$ maps $\mathcal{Z}_{m+1,g,\ell}$ into the
improper codomain subset $\mathfrak{S}^{(3)}_{m+1,g,\ell}$ (`gammaMap_mem_inPermSet3`,
Lemma 3.8 / `\label{lemgamma3}`) and is injective on $\mathcal{Z}_{m+1,g,\ell}$
(`gammaMap_injOn`, Lemma 3.9 / `\label{lemgamma4}`) via explicit four-step inverse recovery
without depending on `GammaDen`.

## Main declarations

* `gammaMap_mem_inPermSet3`: codomain membership `InPermSet3 g ℓ hn (gammaMap g ℓ hg hℓ hn π c)`
  for `(π, c) ∈ InDomainZ g ℓ hg hℓ hn`.
* `gammaMap_injOn`: injectivity of `gammaMap g ℓ hg hℓ hn` on `InDomainZ g ℓ hg hℓ hn`.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L1186--1217: codomain membership in $\mathfrak{S}^{(3)}_{n,g,\ell}$.
  - L1219--1272: injectivity of $\gamma_{n,g,\ell}$ via four-step inverse
    recovery.

## Formalization Notes

In `main.tex` L1217, L1229, and L1262, the text writes $\tau'_{r_k} > \ell$ and
$\tau_{c_{k'}} > \ell$ where the definition of improperness (`\label{lemgamma3}` / `IsProperPerm`)
requires $\ge \ell$ (`ℓ ≤ (τ L[j]).val + 1` in 0-indexed coordinates, which also covers `g = 1`
when `(π x).val + 1 = ℓ`). Both `gammaMap_mem_inPermSet3` and `gammaMap_injOn` use the exact
negation of `IsProperPerm`.
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

section GammaProofs

variable {m : ℕ}

/-! ### Section 1: Shared Left-Maximum and Between-Non-Excedance Helpers -/

private lemma gammaAt_inPermSet (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    InPermSet g ℓ (gammaAt π g ℓ hg hn x hx) := by
  let θ := gammaStep2 π g ℓ hg hn x hx
  let τ' := gammaAt π g ℓ hg hn x hx
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hExcl : τ'.gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
    dsimp only [τ']
    rw [gapLevelExcl_add_gammaAt π hg hn hx, gapLevelExcl_add_gammaStep3 π hg hn hx,
      gammaStep2_fact5 π hg hn hx]
  have hExcp : τ'.gGapLevelExcedanceLetterPos g (g + ℓ) =
      θ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    dsimp only [τ']
    rw [gapLevelExcp_add_gammaAt π hg hn hx, gapLevelExcp_add_gammaStep3 π hg hn hx]
  rw [inPermSet_iff]
  intro z hz hgf
  have hτ'z : τ' z = θ z := gammaAt_apply_of_ge π hg hn hx hz
  rw [Perm.isGapLevelGrandeFixedAt_iff] at hgf
  rcases eq_or_ne z ℓ₀ with rfl | hz_ne
  · have hnot := (gammaStep2_fact3 π hg hn hx).2
    rw [show (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) = ℓ₀ from rfl] at hnot
    change ℓ₀ ∉ θ.gGapLevelExcedanceLetterPos g ℓ at hnot
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hnot
    have hℓ₀ : ℓ₀.val = ℓ - 1 := rfl
    rcases hgf with ⟨hlast, _⟩ | ⟨heq, hlev⟩ | ⟨hzE, _⟩
    · rw [hτ'z] at hlast; exact hnot ⟨by omega, by omega⟩
    · rw [hτ'z] at heq hlev; exact hnot ⟨by omega, by omega⟩
    · rw [hExcp, Perm.mem_gGapLevelExcedanceLetterPos_iff] at hzE
      exact hnot ⟨hzE.1, by omega⟩
  · have hz_gt : ℓ - 1 < z.val := lt_of_le_of_ne hz fun h ↦ hz_ne (Fin.ext h.symm)
    let i : Fin m := ⟨z.val - 1, by omega⟩
    have hisucc : i.succ = z := Fin.ext (by dsimp [i]; omega)
    have hzv : z.val = i.val + 1 := by rw [← hisucc, Fin.val_succ]
    have hi_ge : ℓ - 1 ≤ i.val := by dsimp [i]; omega
    have hθz : θ z = shiftAddLevelVal π g ℓ i := by
      rw [← hisucc]; exact gammaStep2_apply_succ π hg hn hx hi_ge
    rcases hgf with ⟨hlast, hge⟩ | ⟨heq, hlev⟩ | ⟨hzE, hfor⟩
    · have hlast_mem : shiftAddLevelVal π g ℓ i = Fin.last m :=
        Fin.ext (by rw [← hθz, ← hτ'z]; dsimp only [τ']; simp only [Fin.val_last]; omega)
      by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
      · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
        have := (π i).isLt
        omega
      · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE] at hlast_mem
        exact Fin.castSucc_ne_last (π i) hlast_mem
    · rw [hτ'z, hθz] at heq hlev
      rw [hzv] at heq
      by_cases hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)
      · have hvE : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
          (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩
        have hgt : (π i).castSucc < shiftAddLevelVal π g ℓ i := by
          rw [shiftAddLevelVal_def]
          exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hvE
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
        have h1 : (π i).val < (shiftAddLevelVal π g ℓ i).val := hgt
        omega
      · rw [shiftAddLevelVal_of_not_excp π g ℓ hiE, Fin.val_castSucc] at heq hlev
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE; omega
    · have hzE' : i.succ ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [← hExcp, hisucc]; exact hzE
      have hiE : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
        (gammaStep2_fact4 π hg hn hx hi_ge).2.mp hzE'
      have hw_mem : (π i).castSucc ∈ τ'.gGapLevelExcl g (g + ℓ) := by
        rw [hExcl]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩)
      have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
        rw [← Fin.val_castSucc (π i), ← Fin.lt_def, shiftAddLevelVal_def]
        exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ
          ((Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩)
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
      have hτ'_val : τ' z = shiftAddLevelVal π g ℓ i := by rw [hτ'z, hθz]
      exact hfor (π i).castSucc hw_mem
        ⟨by simp only [Fin.val_castSucc]; omega, by rw [hτ'_val]; exact hgt⟩

private lemma gammaAt_not_inPermSet1 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    ¬ InPermSet1 g ℓ hn (gammaAt π g ℓ hg hn x hx) := by
  rw [inPermSet1_iff]
  rintro ⟨_, hge⟩
  have h1 : gammaAt π g ℓ hg hn x hx ⟨ℓ - 1, by omega⟩ =
      gammaStep2 π g ℓ hg hn x hx ⟨ℓ - 1, by omega⟩ :=
    gammaAt_apply_of_ge π hg hn hx (by dsimp; omega)
  have hnot := (gammaStep2_fact3 π hg hn hx).2
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, ← h1] at hnot
  exact hnot ⟨by dsimp; omega, by omega⟩

private lemma leftExcpSet_gammaAt_nonempty (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (leftExcpSet g ℓ (gammaAt π g ℓ hg hn x hx)).Nonempty :=
  leftExcpSet_nonempty_of_inPermSet_not_inPermSet1 hg hℓ hn
    (gammaAt_inPermSet π hg hℓ hn hx) (gammaAt_not_inPermSet1 π hg hℓ hn hx)

private lemma maxLeftExcpPos_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (_hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ)
    (hne : (leftExcpSet g ℓ (gammaAt π g ℓ hg hn x hx)).Nonempty) :
    let K := gammaKList π g ℓ hg hn x hx
    let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
    have hq : K.length - 1 - q < K.length := by
      have hK : K.length = (gammaKList π g ℓ hg hn x hx).length := rfl
      have := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
      dsimp [q]; omega
    maxLeftExcpPos g ℓ (gammaAt π g ℓ hg hn x hx) hne = K[K.length - 1 - q]'hq := by
  intro K q hq
  let τ := gammaStep3 π g ℓ hg hn x hx
  let τ' := gammaAt π g ℓ hg hn x hx
  let k' := K[K.length - 1 - q]'hq
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hk'K := (mem_gammaKList_iff π g ℓ hg hn x hx k').mp (List.getElem_mem hq)
  have hk'_mem : k' ∈ leftExcpSet g ℓ τ' := by
    rw [mem_leftExcpSet_iff]
    have hk'E : k' ∈ τ'.gGapLevelExcedanceLetterPos g (g + ℓ) := by
      dsimp only [τ']
      rw [gapLevelExcp_add_gammaAt π hg hn hx, gapLevelExcp_add_gammaStep3 π hg hn hx]
      exact hk'K.2
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hk'E ⊢
    exact ⟨⟨hk'E.1, by omega⟩, by omega⟩
  have hne_add : (leftAddExcl τ' g ℓ).Nonempty := by
    rw [show τ' = gammaAt π g ℓ hg hn x hx from rfl, leftAddExcl_gammaAt π hg hn hx]
    exact ⟨_, minAddLevelLetter_mem_leftAddExcl π hg hn hx⟩
  have hτ'k' : τ' k' = (leftAddExcl τ' g ℓ).max' hne_add := by
    simpa [K, q, k', τ'] using gammaAt_apply_step3Target π hg hn hx
  have hmin_le_max : minAddLevelLetter π g ℓ ≤ τ' k' := by
    rw [hτ'k']
    refine Finset.le_max' _ _ ?_
    rw [show τ' = gammaAt π g ℓ hg hn x hx from rfl, leftAddExcl_gammaAt π hg hn hx]
    exact minAddLevelLetter_mem_leftAddExcl π hg hn hx
  have hle : ∀ i ∈ leftExcpSet g ℓ τ', τ' i ≤ τ' k' := fun i hi ↦ by
    rw [mem_leftExcpSet_iff] at hi
    by_cases hgl : g + ℓ ≤ (τ' i).val + 1
    · have hiE : i ∈ τ'.gGapLevelExcedanceLetterPos g (g + ℓ) := by
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hi ⊢; exact ⟨hi.1.1, hgl⟩
      rw [hτ'k']
      exact Finset.le_max' _ _ ((mem_leftAddExcl_iff τ' g ℓ _).mpr ⟨i, ⟨hi.2, hiE⟩, rfl⟩)
    · have hmin := add_le_minAddLevelLetter_val_succ π hn
      have : (minAddLevelLetter π g ℓ).val ≤ (τ' k').val := hmin_le_max
      exact Fin.le_def.mpr (by omega)
  have hmax_eq : ((leftExcpSet g ℓ τ').image τ').max' (hne.image τ') = τ' k' :=
    le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hle i hi)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem τ' hk'_mem))
  rw [maxLeftExcpPos_def, hmax_eq, Equiv.symm_apply_apply]

private lemma betweenNexcpDesc_eq_append (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ)
    (σ : Perm (Fin (m + 1)))
    (hσ : σ.gGapLevelExcedanceLetterPos g ℓ =
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ)
    {z : Fin (m + 1)} (hz : z.val < (π x).val + 1 - g) :
    let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
    let Iext := ℓ₀ :: (gammaIList π g ℓ x).map Fin.castSucc
    betweenNexcpDesc g ℓ σ z =
      Iext ++ (betweenNexcpDesc g ℓ σ z).filter fun w ↦
        decide (w.val < (π x).val + 1 - g) := by
  intro ℓ₀ Iext
  let L := betweenNexcpDesc g ℓ σ z
  let L_lo := L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)
  have hIext_gt : Iext.Pairwise (· > ·) := by
    rw [show Iext = ℓ₀ :: (gammaIList π g ℓ x).map Fin.castSucc from rfl, List.pairwise_cons]
    refine ⟨fun w hw ↦ ?_, (pairwise_gt_gammaIList π g ℓ x).map _ fun a b hab ↦
      Fin.castSucc_lt_castSucc_iff.mpr hab⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hi' := ((mem_gammaIList_iff π g ℓ x i).mp hi).2.1
    exact Fin.lt_def.mpr (by dsimp [ℓ₀]; omega)
  have hL_gt : L.Pairwise (· > ·) := by
    dsimp only [L]; rw [betweenNexcpDesc_def]; exact (reverse_sort_sortedGT _).pairwise
  have hLlo_gt : L_lo.Pairwise (· > ·) := hL_gt.filter _
  have h_app_gt : (Iext ++ L_lo).Pairwise (· > ·) := by
    rw [List.pairwise_append]
    refine ⟨hIext_gt, hLlo_gt, fun a ha b hb ↦ ?_⟩
    have ha' := (gammaStep2_fact1 π hg hn hx a).mpr ha
    have hb' := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
    exact Fin.lt_def.mpr (by omega)
  have hmem : ∀ w : Fin (m + 1), w ∈ L ↔ w ∈ Iext ++ L_lo := fun w ↦ by
    simp only [L, L_lo, List.mem_append, List.mem_filter, decide_eq_true_eq,
      mem_betweenNexcpDesc_iff, hσ]
    by_cases hwy : (π x).val + 1 - g ≤ w.val
    · have hnot : ¬ w.val < (π x).val + 1 - g := not_lt.mpr hwy
      simp only [hnot, and_false, or_false]
      rw [← gammaStep2_fact1 π hg hn hx w]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨hwy, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, h2, h3⟩⟩
    · have hlt : w.val < (π x).val + 1 - g := Nat.lt_of_not_ge hwy
      have hnot : w ∉ Iext := fun hm ↦ by
        have := ((gammaStep2_fact1 π hg hn hx w).mpr hm).1; omega
      simp [hnot, hlt]
  have hrev_eq : L.reverse = (Iext ++ L_lo).reverse :=
    (List.sortedLT_iff_pairwise.mpr (List.pairwise_reverse.mpr hL_gt)).eq_of_mem_iff
      (List.sortedLT_iff_pairwise.mpr (List.pairwise_reverse.mpr h_app_gt))
      fun w ↦ by simp only [List.mem_reverse]; exact hmem w
  exact List.reverse_injective hrev_eq

/-! ### Section 2: Lemma 3.8 — Codomain Membership -/

/-- **Lemma 3.8**: $\gamma_{m+1,g,\ell}$ maps $\mathcal{Z}_{m+1,g,\ell}$
into $\mathfrak{S}^{(3)}_{m+1,g,\ell}$. -/
theorem gammaMap_mem_inPermSet3 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hZ : InDomainZ g ℓ hg hℓ hn π c) :
    InPermSet3 g ℓ hn (gammaMap g ℓ hg hℓ hn π c) := by
  rw [inDomainZ_iff] at hZ
  obtain ⟨x, hx, hcx⟩ := hZ
  rw [gammaMap_eq_gammaAt hg hℓ hn hx hcx]
  let θ := gammaStep2 π g ℓ hg hn x hx
  let τ := gammaStep3 π g ℓ hg hn x hx
  let τ' := gammaAt π g ℓ hg hn x hx
  rw [inPermSet3_iff]
  refine ⟨gammaAt_inPermSet π hg hℓ hn hx, gammaAt_not_inPermSet1 π hg hℓ hn hx, ?_⟩
  rw [isProperPerm_iff]
  rintro ⟨hne, hprop⟩
  let K := gammaKList π g ℓ hg hn x hx
  let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
  have hq : K.length - 1 - q < K.length := by
    have hlt := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
    change q < K.length at hlt; omega
  let k' := K[K.length - 1 - q]'hq
  have hk'K := (mem_gammaKList_iff π g ℓ hg hn x hx k').mp (List.getElem_mem hq)
  have hmax_eq : maxLeftExcpPos g ℓ τ' hne = k' := maxLeftExcpPos_gammaAt π hg hℓ hn hx hne
  let I := gammaIList π g ℓ x
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let Iext := ℓ₀ :: I.map Fin.castSucc
  have hτ'_excp : τ'.gGapLevelExcedanceLetterPos g ℓ =
      θ.gGapLevelExcedanceLetterPos g ℓ := by
    dsimp only [τ']
    rw [gapLevelExcp_gammaAt π hg hn hx, gapLevelExcp_gammaStep3 π hg hn hx]
  have hL_eq := betweenNexcpDesc_eq_append π hg hn hx τ' hτ'_excp hk'K.1
  dsimp only at hL_eq
  let L := betweenNexcpDesc g ℓ τ' k'
  change L = Iext ++ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g) at hL_eq
  let j := I.length
  have hj_Iext : j < Iext.length := by
    dsimp only [j, Iext, I]; simp only [List.length_cons, List.length_map]; omega
  have hj_L : j < L.length := by
    rw [hL_eq, List.length_append]; exact Nat.lt_of_lt_of_le hj_Iext (Nat.le_add_right _ _)
  have hLj : L[j]'hj_L = Iext[j]'hj_Iext := by
    have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[j]?) hL_eq
    have hj_app : j < (Iext ++ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)).length := by
      rw [← hL_eq]; exact hj_L
    rw [List.getElem?_eq_getElem hj_L, List.getElem?_eq_getElem hj_app, Option.some.injEq,
      List.getElem_append_left hj_Iext] at hopt
    exact hopt
  have hLj_not_excp : L[j]'hj_L ∉ τ'.gGapLevelExcedanceLetterPos g ℓ :=
    ((mem_betweenNexcpDesc_iff g ℓ τ' k' _).mp (List.getElem_mem hj_L)).2.2
  have hLj_not_τ : L[j]'hj_L ∉ τ.gGapLevelExcedanceLetterPos g ℓ := by
    rw [← gapLevelExcp_gammaAt π hg hn hx]; exact hLj_not_excp
  have hLj_not_K : L[j]'hj_L ∉ K := fun hm ↦ hLj_not_τ <| by
    rw [gapLevelExcp_gammaStep3 π hg hn hx]
    have := ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp hm).2
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢; exact ⟨this.1, by omega⟩
  have hτ'Lj : τ' (L[j]'hj_L) = (π x).castSucc := by
    rw [gammaAt_apply_of_not_excp π hg hn hx hLj_not_τ,
      gammaStep3_apply_of_notMem_K π hg hn hx hLj_not_K, hLj]
    have hval := gammaStep2_apply_Iext_val π hg hn hx (r := j)
      (by simp [j, I])
    dsimp only at hval
    rw [dite_eq_right (lt_irrefl j)] at hval
    exact hval
  let nextPos : Fin (m + 1) := if h : j + 1 < L.length then L[j + 1] else k'
  have hnext_lt : nextPos.val < (π x).val + 1 - g := by
    dsimp only [nextPos]
    split_ifs with hlt
    · have hmem_lo : L[j + 1]'hlt ∈ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g) := by
        have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[j + 1]?) hL_eq
        have hlt_app : j + 1 <
            (Iext ++ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)).length := by
          rw [← hL_eq]; exact hlt
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt_app, Option.some.injEq,
          List.getElem_append_right (by simp [j, Iext])] at hopt
        simp only [j, Iext, List.length_cons, List.length_map] at hopt
        rw [hopt]; exact List.getElem_mem _
      exact decide_eq_true_eq.mp (List.mem_filter.mp hmem_lo).2
    · exact hk'K.1
  have hj_L' : j < (betweenNexcpDesc g ℓ τ' (maxLeftExcpPos g ℓ τ' hne)).length := by
    rw [hmax_eq]; exact hj_L
  have hprop_j := hprop j hj_L'
  dsimp only at hprop_j
  have hL_congr : betweenNexcpDesc g ℓ τ' (maxLeftExcpPos g ℓ τ' hne) = L :=
    congrArg (betweenNexcpDesc g ℓ τ') hmax_eq
  have heq_pos : (betweenNexcpDesc g ℓ τ' (maxLeftExcpPos g ℓ τ' hne))[j]'hj_L' =
      L[j]'hj_L := by
    have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[j]?) hL_congr
    rwa [List.getElem?_eq_getElem hj_L', List.getElem?_eq_getElem hj_L, Option.some.injEq] at hopt
  have heq_next : (if h : j + 1 < (betweenNexcpDesc g ℓ τ' (maxLeftExcpPos g ℓ τ' hne)).length
      then (betweenNexcpDesc g ℓ τ' (maxLeftExcpPos g ℓ τ' hne))[j + 1]
      else maxLeftExcpPos g ℓ τ' hne) = nextPos := by
    dsimp only [nextPos]
    split_ifs with h1 h2 h2
    · have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[j + 1]?) hL_congr
      rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq] at hopt
    · exfalso; exact h2 (hL_congr ▸ h1)
    · exfalso; exact h1 (hL_congr.symm ▸ h2)
    · exact hmax_eq
  rw [heq_pos, heq_next] at hprop_j
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
  change (τ' (L[j]'hj_L)).val + 1 < ℓ ∨ (τ' (L[j]'hj_L)).val < nextPos.val + g at hprop_j
  rw [hτ'Lj, Fin.val_castSucc] at hprop_j
  rcases hprop_j with hlt_ℓ | hlt_g
  · omega
  · omega

/-! ### Section 3: Lemma 3.9 — Injectivity via Four-Step Recovery -/

/-- **Lemma 3.9**: $\gamma_{m+1,g,\ell}$ is injective on
$\mathcal{Z}_{m+1,g,\ell}$. -/
theorem gammaMap_injOn {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1) :
    Set.InjOn (fun p : Perm (Fin m) × Fin (m + 1) ↦ gammaMap g ℓ hg hℓ hn p.1 p.2)
      {p | InDomainZ g ℓ hg hℓ hn p.1 p.2} := by
  rintro ⟨π₁, c₁⟩ hZ₁ ⟨π₂, c₂⟩ hZ₂ hmap_eq
  rw [Set.mem_ofPred_eq, inDomainZ_iff] at hZ₁ hZ₂
  obtain ⟨x₁, hx₁, hcx₁⟩ := hZ₁
  obtain ⟨x₂, hx₂, hcx₂⟩ := hZ₂
  dsimp only at hmap_eq
  rw [gammaMap_eq_gammaAt hg hℓ hn hx₁ hcx₁, gammaMap_eq_gammaAt hg hℓ hn hx₂ hcx₂] at hmap_eq
  let σ₁ := gammaStep1 π₁ g ℓ hg hn
  let σ₂ := gammaStep1 π₂ g ℓ hg hn
  let θ₁ := gammaStep2 π₁ g ℓ hg hn x₁ hx₁
  let θ₂ := gammaStep2 π₂ g ℓ hg hn x₂ hx₂
  let τ₁ := gammaStep3 π₁ g ℓ hg hn x₁ hx₁
  let τ₂ := gammaStep3 π₂ g ℓ hg hn x₂ hx₂
  let τ'₁ := gammaAt π₁ g ℓ hg hn x₁ hx₁
  let τ'₂ := gammaAt π₂ g ℓ hg hn x₂ hx₂
  have hτ'_eq : τ'₁ = τ'₂ := hmap_eq
  -- Step 1 recovery: τ₁ = τ₂ and minAddLevelLetter π₁ = minAddLevelLetter π₂
  have hleft_eq : leftAddExcl τ₁ g ℓ = leftAddExcl τ₂ g ℓ := by
    rw [← leftAddExcl_gammaAt π₁ hg hn hx₁, ← leftAddExcl_gammaAt π₂ hg hn hx₂]
    exact congrArg (fun ρ ↦ leftAddExcl ρ g ℓ) hτ'_eq
  have hrot_eq : rotDownPerm τ₁ g ℓ = rotDownPerm τ₂ g ℓ := by
    rw [rotDownPerm_def, rotDownPerm_def, rotDownList_def, rotDownList_def, hleft_eq]
  have hτ_eq : τ₁ = τ₂ := by
    have h1 : rotDownPerm τ₁ g ℓ * τ₁ = rotDownPerm τ₂ g ℓ * τ₂ := by
      rw [← gammaAt_def, ← gammaAt_def]; exact hτ'_eq
    rwa [hrot_eq, mul_left_cancel_iff] at h1
  have het_eq : minAddLevelLetter π₁ g ℓ = minAddLevelLetter π₂ g ℓ := by
    have hne1 : (leftAddExcl τ₁ g ℓ).Nonempty :=
      ⟨_, minAddLevelLetter_mem_leftAddExcl π₁ hg hn hx₁⟩
    have hne2 : (leftAddExcl τ₂ g ℓ).Nonempty := hleft_eq ▸ hne1
    have hmin1 : minAddLevelLetter π₁ g ℓ = (leftAddExcl τ₁ g ℓ).min' hne1 :=
      le_antisymm (Finset.le_min' _ _ _ fun _ hv ↦ minAddLevelLetter_le_of_mem_leftAddExcl
        π₁ hg hn hx₁ hv) (Finset.min'_le _ _ (minAddLevelLetter_mem_leftAddExcl π₁ hg hn hx₁))
    have hmin2 : minAddLevelLetter π₂ g ℓ = (leftAddExcl τ₂ g ℓ).min' hne2 :=
      le_antisymm (Finset.le_min' _ _ _ fun _ hv ↦ minAddLevelLetter_le_of_mem_leftAddExcl
        π₂ hg hn hx₂ hv) (Finset.min'_le _ _ (minAddLevelLetter_mem_leftAddExcl π₂ hg hn hx₂))
    rw [hmin1, hmin2]
    congr 1
  -- Recover z = maxLeftExcpPos g ℓ τ'₁
  have hne1 : (leftExcpSet g ℓ τ'₁).Nonempty := leftExcpSet_gammaAt_nonempty π₁ hg hℓ hn hx₁
  have hne2 : (leftExcpSet g ℓ τ'₂).Nonempty := hτ'_eq ▸ hne1
  let K₁ := gammaKList π₁ g ℓ hg hn x₁ hx₁
  let K₂ := gammaKList π₂ g ℓ hg hn x₂ hx₂
  let q₁ := K₁.idxOf (gammaStep3Target π₁ g ℓ hg hx₁)
  let q₂ := K₂.idxOf (gammaStep3Target π₂ g ℓ hg hx₂)
  have hq₁ : K₁.length - 1 - q₁ < K₁.length := by
    have hlt := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₁ hg hn hx₁)
    change q₁ < K₁.length at hlt; omega
  have hq₂ : K₂.length - 1 - q₂ < K₂.length := by
    have hlt := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₂ hg hn hx₂)
    change q₂ < K₂.length at hlt; omega
  let z := maxLeftExcpPos g ℓ τ'₁ hne1
  have hz₁ : z = K₁[K₁.length - 1 - q₁]'hq₁ := maxLeftExcpPos_gammaAt π₁ hg hℓ hn hx₁ hne1
  have hz₂ : z = K₂[K₂.length - 1 - q₂]'hq₂ := by
    have hmax_eq : maxLeftExcpPos g ℓ τ'₁ hne1 = maxLeftExcpPos g ℓ τ'₂ hne2 := by
      rw [maxLeftExcpPos_def, maxLeftExcpPos_def]; simp only [hτ'_eq]
    exact (show z = maxLeftExcpPos g ℓ τ'₁ hne1 from rfl).trans
      (hmax_eq.trans (maxLeftExcpPos_gammaAt π₂ hg hℓ hn hx₂ hne2))
  have hz_lt₁ := ((mem_gammaKList_iff π₁ g ℓ hg hn x₁ hx₁ z).mp
    (hz₁ ▸ List.getElem_mem hq₁)).1
  have hz_lt₂ := ((mem_gammaKList_iff π₂ g ℓ hg hn x₂ hx₂ z).mp
    (hz₂ ▸ List.getElem_mem hq₂)).1
  -- Step 2 recovery: I₁ = I₂, π₁ x₁ = π₂ x₂, y₁ = y₂, K₁ = K₂, q₁ = q₂, θ₁ = θ₂
  let L := betweenNexcpDesc g ℓ τ₁ z
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let I₁ := gammaIList π₁ g ℓ x₁
  let I₂ := gammaIList π₂ g ℓ x₂
  have hL_eq₁ := betweenNexcpDesc_eq_append π₁ hg hn hx₁ τ₁
    (gapLevelExcp_gammaStep3 π₁ hg hn hx₁) hz_lt₁
  have hL_eq₂ : betweenNexcpDesc g ℓ τ₁ z =
      (ℓ₀ :: I₂.map Fin.castSucc) ++
        (betweenNexcpDesc g ℓ τ₁ z).filter fun w ↦ decide (w.val < (π₂ x₂).val + 1 - g) := by
    rw [hτ_eq]
    exact betweenNexcpDesc_eq_append π₂ hg hn hx₂ τ₂
      (gapLevelExcp_gammaStep3 π₂ hg hn hx₂) hz_lt₂
  let nextPos (j : ℕ) : Fin (m + 1) := if h : j + 1 < L.length then L[j + 1] else z
  let P (j : ℕ) (hj : j < L.length) : Prop :=
    ℓ ≤ (τ₁ (L[j]'hj)).val + 1 ∧ (nextPos j).val + g ≤ (τ₁ (L[j]'hj)).val
  have hchar : ∀ (π : Perm (Fin m)) (x : Fin m) (hx : x ∈ prefixC π g ℓ)
      (hτ : τ₁ = gammaStep3 π g ℓ hg hn x hx)
      (hz_lt : z.val < (π x).val + 1 - g)
      (hL_eq : L = (ℓ₀ :: (gammaIList π g ℓ x).map Fin.castSucc) ++
        L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)),
      (∀ (j : ℕ) (hj : j < L.length), j < (gammaIList π g ℓ x).length → ¬ P j hj) ∧
      ∃ (hj : (gammaIList π g ℓ x).length < L.length),
        P (gammaIList π g ℓ x).length hj ∧
        τ₁ (L[(gammaIList π g ℓ x).length]'hj) = (π x).castSucc := by
    intro π x hx hτ hz_lt hL_eq
    let I := gammaIList π g ℓ x
    let Iext := ℓ₀ :: I.map Fin.castSucc
    have hL_ext : ∀ (r : ℕ) (hr : r < Iext.length), ∃ hL : r < L.length, L[r]'hL = Iext[r]'hr ∧
        τ₁ (L[r]'hL) = gammaStep2 π g ℓ hg hn x hx (Iext[r]'hr) := by
      intro r hr
      have hLr : r < L.length := by
        rw [hL_eq, List.length_append]; exact Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
      have hL_get : L[r]'hLr = Iext[r]'hr := by
        have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[r]?) hL_eq
        have hLr' : r < (Iext ++ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)).length := by
          rw [← hL_eq]; exact hLr
        rw [List.getElem?_eq_getElem hLr, List.getElem?_eq_getElem hLr', Option.some.injEq,
          List.getElem_append_left hr] at hopt
        exact hopt
      refine ⟨hLr, hL_get, ?_⟩
      have hnot_excp : L[r]'hLr ∉ τ₁.gGapLevelExcedanceLetterPos g ℓ :=
        ((mem_betweenNexcpDesc_iff g ℓ τ₁ z _).mp (List.getElem_mem hLr)).2.2
      have hnot_K : Iext[r]'hr ∉ gammaKList π g ℓ hg hn x hx := fun hm ↦ hnot_excp <| by
        rw [← hL_get] at hm
        rw [hτ, gapLevelExcp_gammaStep3 π hg hn hx]
        have := ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp hm).2
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at this ⊢; exact ⟨this.1, by omega⟩
      rw [hL_get, hτ]; exact gammaStep3_apply_of_notMem_K π hg hn hx hnot_K
    refine ⟨fun j hj hjI ↦ ?_, ?_⟩
    · have hj_ext : j < Iext.length := by
        dsimp only [Iext, I]; simp only [List.length_cons, List.length_map]; omega
      obtain ⟨_, hL_get, hτ_get⟩ := hL_ext j hj_ext
      have hnext_eq : nextPos j = (I[j]'hjI).castSucc := by
        have hj1_ext : j + 1 < Iext.length := by
          dsimp only [Iext, I]; simp only [List.length_cons, List.length_map]; omega
        have hj1_L : j + 1 < L.length := by
          rw [hL_eq, List.length_append]; exact Nat.lt_of_lt_of_le hj1_ext (Nat.le_add_right _ _)
        dsimp only [nextPos]; rw [dite_eq_left hj1_L]
        have := (hL_ext (j + 1) hj1_ext).2.1
        rw [this]; simp [Iext]
      have hθ_val := gammaStep2_apply_Iext_val π hg hn hx (r := j)
        (by simpa [Iext, I] using hj_ext)
      dsimp only at hθ_val
      rw [dite_eq_left hjI] at hθ_val
      dsimp only [P]
      rw [show τ₁ (L[j]'hj) = (π ((gammaIList π g ℓ x)[j]'hjI)).castSucc from
        hτ_get.trans hθ_val, hnext_eq]
      dsimp only [I]
      have hnotE := ((mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem hjI)).2.2
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hnotE
      rintro ⟨h1, h2⟩
      exact hnotE ⟨by simpa using h2, by simpa using h1⟩
    · have hj_ext : I.length < Iext.length := by simp [Iext]
      obtain ⟨hL_j, hL_get, hτ_get⟩ := hL_ext I.length hj_ext
      have hθ_val := gammaStep2_apply_Iext_val π hg hn hx (r := I.length)
        (by simp [I])
      dsimp only at hθ_val
      rw [dite_eq_right (lt_irrefl _)] at hθ_val
      have hτ_val : τ₁ (L[I.length]'hL_j) = (π x).castSucc := hτ_get.trans hθ_val
      have hnext_lt : (nextPos I.length).val < (π x).val + 1 - g := by
        dsimp only [nextPos]
        split_ifs with hlt
        · have hmem_lo : L[I.length + 1]'hlt ∈
              L.filter fun w ↦ decide (w.val < (π x).val + 1 - g) := by
            have hopt := congrArg (fun l : List (Fin (m + 1)) ↦ l[I.length + 1]?) hL_eq
            have hlt_app : I.length + 1 <
                (Iext ++ L.filter fun w ↦ decide (w.val < (π x).val + 1 - g)).length := by
              rw [← hL_eq]; exact hlt
            rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt_app, Option.some.injEq,
              List.getElem_append_right (by simp [Iext])] at hopt
            simp only [Iext, List.length_cons, List.length_map] at hopt
            rw [hopt]; exact List.getElem_mem _
          exact decide_eq_true_eq.mp (List.mem_filter.mp hmem_lo).2
        · exact hz_lt
      dsimp only [I] at hnext_lt
      have hxC := (mem_prefixC_iff π g ℓ x).mp hx
      have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
      refine ⟨hL_j, ⟨?_, ?_⟩, hτ_val⟩
      · rw [hτ_val, Fin.val_castSucc]; exact hxE.2
      · rw [hτ_val, Fin.val_castSucc]; omega
  obtain ⟨hneg₁, hL₁, hP₁, hτx₁⟩ := hchar π₁ x₁ hx₁ rfl hz_lt₁ hL_eq₁
  obtain ⟨hneg₂, hL₂, hP₂, hτx₂⟩ := hchar π₂ x₂ hx₂ hτ_eq hz_lt₂ hL_eq₂
  have hI_len : I₁.length = I₂.length := by
    rcases lt_trichotomy I₁.length I₂.length with hlt | heq | hgt
    · exact absurd hP₁ (hneg₂ I₁.length hL₁ hlt)
    · exact heq
    · exact absurd hP₂ (hneg₁ I₂.length hL₂ hgt)
  have hI_eq : I₁ = I₂ := by
    have hmap_eq : I₁.map Fin.castSucc = I₂.map Fin.castSucc := by
      have h1 : (L.take (I₁.length + 1)).tail = I₁.map Fin.castSucc := by
        have hlen₁ : (ℓ₀ :: I₁.map Fin.castSucc).length = I₁.length + 1 := by simp
        have htake : L.take (ℓ₀ :: I₁.map Fin.castSucc).length = ℓ₀ :: I₁.map Fin.castSucc := by
          dsimp only [L]
          have hL₁' := hL_eq₁
          dsimp only at hL₁'
          conv_lhs => rw [hL₁']
          exact List.take_left
        rw [← hlen₁, htake]; rfl
      have h2 : (L.take (I₂.length + 1)).tail = I₂.map Fin.castSucc := by
        have hlen₂ : (ℓ₀ :: I₂.map Fin.castSucc).length = I₂.length + 1 := by simp
        have htake : L.take (ℓ₀ :: I₂.map Fin.castSucc).length = ℓ₀ :: I₂.map Fin.castSucc := by
          dsimp only [L]
          conv_lhs => rw [hL_eq₂]
          exact List.take_left
        rw [← hlen₂, htake]; rfl
      rw [← h1, ← h2, hI_len]
    exact List.map_injective_iff.mpr (Fin.castSucc_injective m) hmap_eq
  have hπx_eq : π₁ x₁ = π₂ x₂ := by
    have h1 := hτx₁
    have h2 : τ₁ (L[I₁.length]'hL₁) = (π₂ x₂).castSucc := by
      have : L[I₁.length]'hL₁ = L[I₂.length]'hL₂ := by congr 1
      rw [this]; exact hτx₂
    exact Fin.castSucc_inj.mp (h1.symm.trans h2)
  have hK_eq : K₁ = K₂ := by
    dsimp only [K₁, K₂]
    rw [gammaKList_def, gammaKList_def, hπx_eq]
    have hE_eq : θ₁.gGapLevelExcedanceLetterPos g (g + ℓ) =
        θ₂.gGapLevelExcedanceLetterPos g (g + ℓ) := by
      dsimp only [θ₁, θ₂]
      rw [← gapLevelExcp_add_gammaStep3 π₁ hg hn hx₁,
        ← gapLevelExcp_add_gammaStep3 π₂ hg hn hx₂]
      exact congrArg (fun ρ ↦ ρ.gGapLevelExcedanceLetterPos g (g + ℓ)) hτ_eq
    change (Finset.univ.filter fun i : Fin (m + 1) ↦
        i.val < (π₂ x₂).val + 1 - g ∧
          i ∈ θ₁.gGapLevelExcedanceLetterPos g (g + ℓ)).sort (· ≤ ·) =
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        i.val < (π₂ x₂).val + 1 - g ∧
          i ∈ θ₂.gGapLevelExcedanceLetterPos g (g + ℓ)).sort (· ≤ ·)
    rw [hE_eq]
  have hq_eq : q₁ = q₂ := by
    have hlen_K : K₁.length = K₂.length := congrArg List.length hK_eq
    have hq₁_lt : q₁ < K₁.length :=
      List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₁ hg hn hx₁)
    have hq₂_lt : q₂ < K₁.length := hlen_K ▸
      List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₂ hg hn hx₂)
    have hz_get : K₁[K₁.length - 1 - q₁]'hq₁ = K₁[K₁.length - 1 - q₂]'(by omega) := by
      rw [← hz₁, hz₂]; simp_rw [hK_eq]
    have hidx_eq := (nodup_gammaKList π₁ g ℓ hg hn x₁ hx₁).getElem_inj_iff.mp hz_get
    omega
  have hP₃_eq : gammaStep3Perm π₁ g ℓ hg hn x₁ hx₁ = gammaStep3Perm π₂ g ℓ hg hn x₂ hx₂ := by
    ext a
    by_cases ha : a ∈ K₁
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
      have hq₁_lt : q₁ < K₁.length :=
        List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₁ hg hn hx₁)
      have hq₂_lt : q₂ < K₂.length :=
        List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π₂ hg hn hx₂)
      have hr₂ : r < K₂.length := hK_eq ▸ hr
      have hget_eq : K₁[r]'hr = K₂[r]'hr₂ := by simp_rw [hK_eq]
      rw [gammaStep3Perm_def, gammaStep3Perm_def,
        moveIdxPerm_apply_getElem K₁ (nodup_gammaKList π₁ g ℓ hg hn x₁ hx₁) hq₁_lt hq₁ hr,
        hget_eq,
        moveIdxPerm_apply_getElem K₂ (nodup_gammaKList π₂ g ℓ hg hn x₂ hx₂) hq₂_lt hq₂ hr₂]
      simp_rw [hK_eq, hq_eq]
    · have ha₂ : a ∉ K₂ := hK_eq ▸ ha
      rw [gammaStep3Perm_def, gammaStep3Perm_def,
        moveIdxPerm_apply_of_notMem _ _ _ _ ha,
        moveIdxPerm_apply_of_notMem _ _ _ _ ha₂]
  have hθ_eq : θ₁ = θ₂ := by
    have h1 : θ₁ * gammaStep3Perm π₁ g ℓ hg hn x₁ hx₁ =
        θ₂ * gammaStep3Perm π₂ g ℓ hg hn x₂ hx₂ := by
      dsimp only [θ₁, θ₂]; rw [← gammaStep3_def, ← gammaStep3_def]; exact hτ_eq
    rwa [hP₃_eq, mul_right_cancel_iff] at h1
  -- Step 3 recovery: J₁ = J₂, p₁ = p₂, x₁ = x₂, σ₁ = σ₂
  let J₁ := gammaJList π₁ g ℓ x₁
  let J₂ := gammaJList π₂ g ℓ x₂
  have hJ_eq : J₁ = J₂ := by
    have hmap_eq : J₁.map Fin.castSucc = J₂.map Fin.castSucc := by
      have hs₁ : (J₁.map Fin.castSucc).SortedLT := List.sortedLT_iff_pairwise.mpr
        ((sortedLT_gammaJList π₁ g ℓ x₁).pairwise.map _ fun a b hab ↦
          Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hs₂ : (J₂.map Fin.castSucc).SortedLT := List.sortedLT_iff_pairwise.mpr
        ((sortedLT_gammaJList π₂ g ℓ x₂).pairwise.map _ fun a b hab ↦
          Fin.castSucc_lt_castSucc_iff.mpr hab)
      refine hs₁.eq_of_mem_iff hs₂ fun w ↦ ?_
      rw [← gammaStep2_fact2 π₁ hg hn hx₁ w, ← gammaStep2_fact2 π₂ hg hn hx₂ w,
        show gammaStep2 π₁ g ℓ hg hn x₁ hx₁ = θ₁ from rfl,
        show gammaStep2 π₂ g ℓ hg hn x₂ hx₂ = θ₂ from rfl, hθ_eq, hπx_eq, het_eq]
    exact List.map_injective_iff.mpr (Fin.castSucc_injective m) hmap_eq
  let p₁ := J₁.idxOf x₁
  let p₂ := J₂.idxOf x₂
  have hp₁ : p₁ < J₁.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx₁)
  have hp₂ : p₂ < J₂.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx₂)
  have hp_eq : p₁ = p₂ := by
    have htgt₁ := gammaStep2_apply_J_target π₁ hg hn hx₁
    have htgt₂ := gammaStep2_apply_J_target π₂ hg hn hx₂
    dsimp only at htgt₁ htgt₂
    change θ₁ (J₁[J₁.length - 1 - p₁]'(by omega)).castSucc = minAddLevelLetter π₁ g ℓ at htgt₁
    change θ₂ (J₂[J₂.length - 1 - p₂]'(by omega)).castSucc = minAddLevelLetter π₂ g ℓ at htgt₂
    have hget_eq : (J₁[J₁.length - 1 - p₁]'(by omega)) =
        (J₁[J₁.length - 1 - p₂]'(by have := congrArg List.length hJ_eq; omega)) := by
      apply Fin.castSucc_inj.mp
      apply θ₁.injective
      rw [htgt₁, het_eq, ← htgt₂, hθ_eq]
      congr 2
      simp_rw [hJ_eq]
    have hidx := (nodup_gammaJList π₁ g ℓ x₁).getElem_inj_iff.mp hget_eq
    have := congrArg List.length hJ_eq
    omega
  have hx_eq : x₁ = x₂ := by
    have h1 : J₁[p₁]'hp₁ = x₁ := List.getElem_idxOf hp₁
    have h2 : J₂[p₂]'hp₂ = x₂ := List.getElem_idxOf hp₂
    rw [← h1, ← h2]
    simp_rw [hJ_eq, hp_eq]
  subst hx_eq
  have hP₂_eq : gammaStep2Perm π₁ g ℓ hg hn x₁ hx₁ = gammaStep2Perm π₂ g ℓ hg hn x₁ hx₂ := by
    have hL1_eq : gammaL1 π₁ g ℓ hg hn x₁ = gammaL1 π₂ g ℓ hg hn x₁ := by
      rw [gammaL1_def, gammaL1_def]
      change ℓ₀ :: (I₁.map Fin.castSucc ++ J₁.map Fin.castSucc) =
        ℓ₀ :: (I₂.map Fin.castSucc ++ J₂.map Fin.castSucc)
      rw [hI_eq, hJ_eq]
    have hL2_eq : gammaL2 π₁ g ℓ hg hn x₁ = gammaL2 π₂ g ℓ hg hn x₁ := by
      rw [gammaL2_def, gammaL2_def]
      dsimp only
      change I₁.map Fin.castSucc ++ [x₁.castSucc] ++
          (((J₁.map Fin.castSucc).eraseIdx (J₁.idxOf x₁)).insertIdx
            (J₁.length - 1 - J₁.idxOf x₁) ℓ₀) =
        I₂.map Fin.castSucc ++ [x₁.castSucc] ++
          (((J₂.map Fin.castSucc).eraseIdx (J₂.idxOf x₁)).insertIdx
            (J₂.length - 1 - J₂.idxOf x₁) ℓ₀)
      rw [hI_eq, hJ_eq]
    ext a
    rw [gammaStep2Perm_def, gammaStep2Perm_def]
    by_cases ha : a ∈ gammaL1 π₁ g ℓ hg hn x₁
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha
      have hr₂ : r < (gammaL1 π₂ g ℓ hg hn x₁).length := hL1_eq ▸ hr
      rw [permOfListPerm_apply_getElem _ _ (gammaL1_nodup π₁ hg hn hx₁)
          (gammaL1_perm_gammaL2 π₁ hg hn hx₁) hr,
        show (gammaL1 π₁ g ℓ hg hn x₁)[r]'hr = (gammaL1 π₂ g ℓ hg hn x₁)[r]'hr₂ from by
          simp_rw [hL1_eq],
        permOfListPerm_apply_getElem _ _ (gammaL1_nodup π₂ hg hn hx₂)
          (gammaL1_perm_gammaL2 π₂ hg hn hx₂) hr₂]
      simp_rw [hL2_eq]
    · have ha₂ : a ∉ gammaL1 π₂ g ℓ hg hn x₁ := hL1_eq ▸ ha
      rw [permOfListPerm_apply_of_notMem _ _ _ _ ha, permOfListPerm_apply_of_notMem _ _ _ _ ha₂]
  have hσ_eq : σ₁ = σ₂ := by
    have h1 : σ₁ * gammaStep2Perm π₁ g ℓ hg hn x₁ hx₁ =
        σ₂ * gammaStep2Perm π₂ g ℓ hg hn x₁ hx₂ := by
      dsimp only [σ₁, σ₂]; rw [← gammaStep2_def, ← gammaStep2_def]; exact hθ_eq
    rwa [hP₂_eq, mul_right_cancel_iff] at h1
  -- Step 4 recovery: π₁ = π₂ and c₁ = c₂
  have hExcl_eq : π₁.gGapLevelExcl g (g + ℓ) = π₂.gGapLevelExcl g (g + ℓ) := by
    have hθ_ex : θ₁.gGapLevelExcl g (g + ℓ) = θ₂.gGapLevelExcl g (g + ℓ) :=
      congrArg (fun ρ : Perm (Fin (m + 1)) ↦ ρ.gGapLevelExcl g (g + ℓ)) hθ_eq
    dsimp only [θ₁, θ₂] at hθ_ex
    rw [gammaStep2_fact5 π₁ hg hn hx₁, gammaStep2_fact5 π₂ hg hn hx₂] at hθ_ex
    ext v
    have hmem := congrArg (fun T : Finset (Fin (m + 1)) ↦ v.castSucc ∈ T) hθ_ex
    simpa [Fin.castSucc_ne_last] using hmem
  have hshift_eq : shiftAddLevelCycle π₁ g ℓ = shiftAddLevelCycle π₂ g ℓ := by
    rw [shiftAddLevelCycle_def, shiftAddLevelCycle_def, Perm.gapLevelLiuCycleList_def,
      Perm.gapLevelLiuCycleList_def, Perm.gapLevelLiuTail_def, Perm.gapLevelLiuTail_def,
      hExcl_eq]
  have hins_eq : Perm.insertMaxPerm ℓ₀ π₁ = Perm.insertMaxPerm ℓ₀ π₂ := by
    have h1 := hσ_eq
    dsimp only [σ₁, σ₂] at h1
    rw [gammaStep1_def, gammaStep1_def] at h1
    change shiftAddLevelCycle π₁ g ℓ * Perm.insertMaxPerm ℓ₀ π₁ =
      shiftAddLevelCycle π₂ g ℓ * Perm.insertMaxPerm ℓ₀ π₂ at h1
    rwa [hshift_eq, mul_left_cancel_iff] at h1
  have hπ_eq : π₁ = π₂ := Equiv.ext fun i ↦ by
    simpa only [Perm.insertMaxPerm_apply_succAbove, Fin.castSucc_inj] using
      DFunLike.congr_fun hins_eq (ℓ₀.succAbove i)
  subst hπ_eq
  exact Prod.ext rfl (hcx₁.symm.trans hcx₂)

end GammaProofs

end Papers.arxiv_2501_12083
